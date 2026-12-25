//! The command-line tool, and a witness that it reaches over HTTP.
//!
//! The same scenario runs twice: with [`LocalWitness`] behind a small server, and with `litewitness`,
//! which is written in Go. The second needs downloads: `cargo test -p tlog-publish -- --ignored`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use tempfile::TempDir;
use tlog_core::policy_witness::b64_decode;
use tlog_core::spec::Hash32;
use tlog_crypto::{format_vkey, MlDsa44Key};
use tlog_publish::{unix_time, HttpWitness, LocalWitness, Witness, WitnessError};
use verify_proof::{
    commitment_entry, hash_document, leaf_hash, proof_path, result_entry, verify_result, Policy,
    TlogProof,
};

const ORIGIN: &str = "example.com/lab";
const WITNESS: &str = "witness.example";

fn temp_dir() -> TempDir {
    tempfile::tempdir().expect("temp dir")
}

const TOOL: &str = env!("CARGO_BIN_EXE_tlog-publish");

fn tlog_publish(dir: &Path, args: &[&str]) -> Output {
    let mut command = Command::new(TOOL);
    command.current_dir(dir).args(args);
    command.output().expect("run tlog-publish")
}

/// Logs a document, with the files that [`new_log`] made.
fn commitment(document: &str) -> [&str; 9] {
    let files = ["--policy", "policy", "--key", "key", "--log", "log"];
    let [a, b, c, d, e, f] = files;
    ["commitment", a, b, c, d, e, f, "--commitment", document]
}

fn stdout(output: &Output) -> &str {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    std::str::from_utf8(&output.stdout).expect("UTF-8")
}

fn assert_fails(output: &Output, code: i32, why: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(code), "{stderr}");
    assert!(stderr.contains(why), "{stderr}");
}

/// Makes a key for the log, and a policy file that also names one witness.
fn new_log(dir: &Path, witness_vkey: &str, witness_url: &str) -> Policy {
    let key = ["--origin", ORIGIN, "--key", "key"];
    let output = tlog_publish(dir, &[&["new-key"], &key[..]].concat());
    let log_lines = stdout(&output).to_string();
    let output = tlog_publish(dir, &[&["public-key"], &key[..]].concat());
    assert_eq!(stdout(&output), log_lines);

    let policy = format!("{log_lines}witness w {witness_vkey} {witness_url}\nquorum w\n");
    fs::write(dir.join("policy"), &policy).expect("write");
    Policy::parse(policy.as_bytes()).expect("policy")
}

/// Logs a plan and a result, and checks them as a reader would.
fn publish_and_verify(dir: &Path, policy: &Policy) {
    let started = unix_time();
    let read = |name: &str| fs::read(dir.join(name)).expect("read");
    fs::write(dir.join("plan"), "Test 200 people.").expect("write");
    fs::write(dir.join("result"), "No effect.").expect("write");
    let plan = commitment("plan");
    let result = [&["result"], &plan[1..], &["--result", "result"]].concat();

    // The plan has no proof yet, so its result has nothing to refer to.
    assert_fails(&tlog_publish(dir, &result), 1, "plan.tlog-proof");
    stdout(&tlog_publish(dir, &plan));
    stdout(&tlog_publish(dir, &result));

    let load = |name: &str| {
        let path = dir.join(name);
        let hash = hash_document(&path).expect("document");
        (hash, TlogProof::read_for(&path).expect("proof"))
    };
    let ((plan_hash, plan_proof), (result_hash, result_proof)) = (load("plan"), load("result"));
    let (before, after) = verify_result(
        policy,
        (plan_hash, &plan_proof),
        (result_hash, &result_proof),
    )
    .expect("valid");
    assert_eq!((before.index, before.tree_size), (0, 1));
    assert_eq!((after.index, after.tree_size), (1, 2));
    assert!(started <= before.witnessed_at && before.witnessed_at <= after.witnessed_at);

    // Whoever can read the document can read its proof.
    let permissions = |name| fs::metadata(dir.join(name)).expect("file").permissions();
    assert_eq!(permissions("plan.tlog-proof"), permissions("plan"));

    // A proof is never replaced, and a document that changed under it is not logged either.
    let first_proof = read("plan.tlog-proof");
    fs::write(dir.join("plan"), "Test 100 people.").expect("write");
    assert_fails(&tlog_publish(dir, &plan), 1, "exists");
    fs::write(dir.join("plan"), "Test 200 people.").expect("write");
    assert_eq!(read("plan.tlog-proof"), first_proof);

    // If a proof was lost, the same entry gets a new one.
    fs::remove_file(dir.join("result.tlog-proof")).expect("remove");
    stdout(&tlog_publish(dir, &result));
    let (_, proof) = load("result");
    let result_again = verify_result(policy, (plan_hash, &plan_proof), (result_hash, &proof));
    let (_, again) = result_again.expect("valid");
    assert_eq!((again.index, again.tree_size), (1, 2));
}

fn listen() -> (TcpListener, String) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("listen");
    let address = listener.local_addr().expect("address").to_string();
    (listener, address)
}

/// The body of a request, or nothing if the client was killed before it had sent all of it.
fn read_request(stream: &mut impl BufRead) -> Option<String> {
    let mut head = String::new();
    while !head.ends_with("\r\n\r\n") {
        if stream.read_line(&mut head).ok()? == 0 {
            return None;
        }
    }
    assert!(
        head.starts_with("POST /w/add-checkpoint HTTP/1.1\r\n"),
        "{head}"
    );
    let head = head.to_lowercase();
    let length = head
        .lines()
        .find_map(|line| line.strip_prefix("content-length: "));
    let mut body = vec![0; length.and_then(|n| n.parse().ok()).expect("length")];
    stream.read_exact(&mut body).ok()?;
    Some(String::from_utf8(body).expect("UTF-8"))
}

/// Answers each request with the status and the reply that `answer` picks for its body.
fn serve(
    listener: TcpListener,
    mut answer: impl FnMut(&str) -> (&'static str, Vec<u8>) + Send + 'static,
) {
    thread::spawn(move || {
        for stream in listener.incoming() {
            let mut stream = BufReader::new(stream.expect("connection"));
            let Some(request) = read_request(&mut stream) else {
                continue;
            };
            let (status, reply) = answer(&request);
            let length = reply.len();
            let head =
                format!("HTTP/1.1 {status}\r\nContent-Length: {length}\r\nConnection: close");
            let response = [head.as_bytes(), b"\r\n\r\n", &reply].concat();
            // The client may hang up early, when the reply is too long for it.
            let _ = stream.get_mut().write_all(&response);
        }
    });
}

/// Reads an `add-checkpoint` request as the standard describes it, and lets `witness` decide.
fn add_checkpoint(witness: &mut LocalWitness, request: &str) -> (&'static str, Vec<u8>) {
    let (head, checkpoint) = request.split_once("\n\n").expect("blank line");
    let mut lines = head.lines();
    let old_size = lines.next().and_then(|line| line.strip_prefix("old "));
    let old_size = old_size.and_then(|n| n.parse().ok()).expect("old size");
    let proof: Vec<Hash32> = lines
        .map(|line| b64_decode(line.as_bytes()).expect("base64"))
        .map(|hash| Hash32(hash.try_into().expect("32 bytes")))
        .collect();
    match witness.add_checkpoint(old_size, &proof, checkpoint.as_bytes()) {
        Ok(signatures) => ("200 OK", signatures),
        Err(WitnessError::Conflict { size }) => ("409 Conflict", format!("{size}\n").into()),
        Err(error) => ("422 Unprocessable Entity", error.to_string().into()),
    }
}

fn witness_key() -> MlDsa44Key {
    MlDsa44Key::from_seed(WITNESS.into(), &[7; 32]).expect("key")
}

/// A new log, with a [`LocalWitness`] behind a small server. `intervene` gets the number of each
/// request, from 1, and can answer in place of the witness.
fn new_log_with_witness(
    dir: &Path,
    mut intervene: impl FnMut(u32) -> Option<(&'static str, Vec<u8>)> + Send + 'static,
) -> Policy {
    let (listener, address) = listen();
    let vkey = format_vkey(witness_key().verifier_key());
    let policy = new_log(dir, &vkey, &format!("http://{address}/w/"));
    let mut witness = LocalWitness::new(witness_key(), policy.origin(), policy.log_keys());
    let mut number = 0;
    serve(listener, move |request| {
        number += 1;
        intervene(number).unwrap_or_else(|| add_checkpoint(&mut witness, request))
    });
    policy
}

#[test]
fn publishes_with_a_witness_over_http() {
    let dir = temp_dir();
    let policy = new_log_with_witness(dir.path(), |_| None);
    publish_and_verify(dir.path(), &policy);
}

/// The index of a document in the log, by the proof next to it.
fn proven_index(policy: &Policy, document: &Path) -> u64 {
    let entry = commitment_entry(hash_document(document).expect("document"));
    let proof = TlogProof::read_for(document).expect("a whole proof");
    proof.verify(policy, &entry).expect("valid").index
}

// In the next two tests, the first request is about the log as it was, and the second about the log
// with the new entry.

#[test]
fn a_failure_after_the_entry_was_added_says_so() {
    let dir = temp_dir();
    let policy = new_log_with_witness(dir.path(), |request| {
        let fake = b"\x1b[2K\rOK entry 7\nOK entry 8".to_vec();
        (request == 2).then_some(("503 Service Unavailable", fake))
    });
    let document = dir.path().join("plan");
    fs::write(&document, "Test 200 people.").expect("write");
    let output = tlog_publish(dir.path(), &commitment("plan"));
    // The reply of a witness must not look like something that the tool says.
    let reply = r"503 Service Unavailable: \u{1b}[2K\rOK entry 7. The document is in the log now";
    assert_fails(&output, 1, reply);

    stdout(&tlog_publish(dir.path(), &commitment("plan")));
    assert_eq!(proven_index(&policy, &document), 0);
}

#[test]
fn a_document_that_changes_meanwhile_gets_no_proof() {
    let dir = temp_dir();
    let document = dir.path().join("plan");
    fs::write(&document, "Test 200 people.").expect("write");
    let edited = document.clone();
    let policy = new_log_with_witness(dir.path(), move |request| {
        if request == 2 {
            fs::write(&edited, "Test 100 people.").expect("write");
        }
        None
    });
    let output = tlog_publish(dir.path(), &commitment("plan"));
    assert_fails(&output, 1, "'plan' was changed in the meantime");
    assert!(!proof_path(&document).exists());

    stdout(&tlog_publish(dir.path(), &commitment("plan")));
    assert_eq!(proven_index(&policy, &document), 1);
}

#[cfg(unix)]
#[test]
fn a_dead_link_in_place_of_the_proof_is_noticed_before_logging() {
    let dir = temp_dir();
    new_log_with_witness(dir.path(), |_| None);
    fs::write(dir.path().join("plan"), "Test 200 people.").expect("write");
    let link = dir.path().join("plan.tlog-proof");
    std::os::unix::fs::symlink("nowhere", link).expect("link");
    let output = tlog_publish(dir.path(), &commitment("plan"));
    assert_fails(&output, 1, "'plan.tlog-proof' exists");
    assert!(!dir.path().join("log").exists());
}

/// Stops the tool at many moments of a run, and then runs the same command again.
#[test]
fn a_killed_command_can_be_run_again() {
    let dir = temp_dir();
    let policy = new_log_with_witness(dir.path(), |_| None);

    // Few kills below hit the moment between connecting and sending the whole request, and the
    // witness must get over those too.
    let url = policy.witnesses()[0].url.as_deref().expect("URL");
    let address = url.split('/').nth(2).expect("address");
    let head = "POST /w/add-checkpoint HTTP/1.1\r\nContent-Length: 100\r\n\r\n";
    for sent in ["", &head[..40], head] {
        let mut client = TcpStream::connect(address).expect("connect");
        client.write_all(sent.as_bytes()).expect("send");
    }

    let kills = 40;
    let mut whole_run = Duration::ZERO;
    for index in 0..kills + 2 {
        let name = format!("plan-{index}");
        let document = dir.path().join(&name);
        fs::write(&document, &name).expect("write");

        // The first two are left alone. One creates the log, and one shows how long the others take.
        if index >= 2 {
            let mut command = Command::new(TOOL);
            command.current_dir(dir.path()).args(commitment(&name));
            command.stdout(Stdio::null()).stderr(Stdio::null());
            let mut process = command.spawn().expect("start");
            thread::sleep(whole_run * (index - 2) / kills);
            process.kill().expect("kill");
            process.wait().expect("wait");
        }
        if !proof_path(&document).exists() {
            let started = Instant::now();
            stdout(&tlog_publish(dir.path(), &commitment(&name)));
            if index == 1 {
                whole_run = started.elapsed();
            }
        }

        // Nothing is lost, and nothing is logged twice.
        assert_eq!(proven_index(&policy, &document), u64::from(index));
    }
}

/// A limit on the size of files stops the tool in the middle of writing the proof, which is the
/// largest file that it writes here.
#[test]
fn half_a_proof_is_never_left_behind() {
    let dir = temp_dir();
    let policy = new_log_with_witness(dir.path(), |_| None);
    let document = dir.path().join("plan");
    fs::write(&document, "Test 200 people.").expect("write");
    let args = commitment("plan");

    let mut limited = Command::new("bash");
    limited.args(["-c", r#"ulimit -f 5; exec "$0" "$@""#, TOOL]);
    let output = limited.current_dir(dir.path()).args(args).output();
    assert!(!output.expect("run bash").status.success());
    assert!(!proof_path(&document).exists());

    stdout(&tlog_publish(dir.path(), &args));
    assert_eq!(proven_index(&policy, &document), 0);
}

#[test]
fn a_key_file_is_private_and_never_replaced() {
    let dir = temp_dir();
    let run = |command, key| tlog_publish(dir.path(), &[command, "--origin", ORIGIN, "--key", key]);
    stdout(&run("new-key", "key"));
    let path = dir.path().join("key");
    let seeds = fs::read(&path).expect("read");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&path).expect("metadata").permissions().mode();
        assert_eq!(mode & 0o777, 0o600);
    }
    assert_fails(&run("new-key", "key"), 1, "exists");
    assert_eq!(fs::read(&path).expect("read"), seeds);

    for damaged in [&seeds[..63], &[&seeds[..], b"\n"].concat()] {
        fs::write(dir.path().join("damaged"), damaged).expect("write");
        assert_fails(&run("public-key", "damaged"), 1, "is not a key file");
    }
}

#[test]
fn every_answer_but_a_signature_is_an_error() {
    let ask = |status, reply: Vec<u8>| {
        let (listener, address) = listen();
        serve(listener, move |_| (status, reply.clone()));
        let key = witness_key().verifier_key().clone();
        HttpWitness::new(key, &format!("http://{address}/w")).add_checkpoint(0, &[], b"")
    };
    assert_eq!(ask("200 OK", b"lines".to_vec()), Ok(b"lines".to_vec()));
    let conflict = ask("409 Conflict", b"12\n".to_vec());
    assert_eq!(conflict, Err(WitnessError::Conflict { size: 12 }));
    for status in ["400 Bad Request", "403 Forbidden", "404 Not Found"] {
        match ask(status, b"why\n".to_vec()) {
            Err(WitnessError::Refused(msg)) => assert!(msg.ends_with(&format!("{status}: why"))),
            other => panic!("{other:?}"),
        }
    }
    for (status, reply, why) in [
        ("409 Conflict", b"a dozen\n".to_vec(), "409"),
        ("500 Internal Server Error", Vec::new(), "500"),
        (
            "302 Found\r\nLocation: /w/add-checkpoint",
            Vec::new(),
            "302",
        ),
        ("200 OK", vec![b'\n'; 64 * 1024 + 1], "limit"),
    ] {
        match ask(status, reply) {
            Err(WitnessError::Unavailable(msg)) => assert!(msg.contains(why), "{msg}"),
            other => panic!("{other:?}"),
        }
    }
}

/// Processes that are stopped at the end of the test, also when it fails.
struct Running(Vec<Child>);

impl Drop for Running {
    fn drop(&mut self) {
        for process in &mut self.0 {
            let _ = process.kill();
            let _ = process.wait();
        }
    }
}

fn wait_until(what: &str, ready: impl Fn() -> bool) {
    for _ in 0..3000 {
        if ready() {
            return;
        }
        thread::sleep(Duration::from_millis(10));
    }
    panic!("{what} did not start within 30 seconds");
}

/// Asks Go's `torchwood` whether the proof of `document` is valid for `entry`.
fn go_verify(dir: &Path, document: &str, entry: &[u8]) -> Output {
    let mut go = Command::new("go")
        .args([
            "-C",
            concat!(env!("CARGO_MANIFEST_DIR"), "/../../interop/torchwood-gen"),
        ])
        .args(["run", ".", "--verify-proof"])
        .arg(dir.join(format!("{document}.tlog-proof")))
        .arg("--policy")
        .arg(dir.join("policy"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run go");
    go.stdin
        .take()
        .expect("stdin")
        .write_all(entry)
        .expect("write");
    go.wait_with_output().expect("wait for go")
}

#[test]
#[ignore = "needs Go 1.27+, and downloads litewitness"]
fn publishes_with_litewitness_and_go_accepts_the_proofs() {
    let dir = temp_dir();
    let mut install = Command::new("go");
    install.arg("install").env("GOBIN", dir.path().join("bin"));
    for name in ["litewitness", "liteagent", "witnessctl"] {
        install.arg(format!("filippo.io/torchwood/cmd/{name}@v0.11.0"));
    }
    stdout(&install.output().expect("run go"));
    let tool = |name: &str, args: &[&str]| {
        let mut command = Command::new(dir.path().join("bin").join(name));
        command.current_dir(dir.path()).args(args);
        command
    };
    let witnessctl = |args: &[&str]| tool("witnessctl", args).output().expect("run witnessctl");

    let new_key = [
        "gen-witness-key",
        "-name",
        WITNESS,
        "-key-file",
        "witness.pem",
    ];
    let output = witnessctl(&new_key);
    let vkey = stdout(&output).trim();
    let log = String::from_utf8_lossy(&output.stderr);
    let fingerprint = log
        .split_whitespace()
        .find(|word| word.starts_with("SHA256:"));
    let fingerprint = fingerprint.expect("fingerprint").trim_end_matches('.');

    // The port is free again when `listen` returns, so another program could take it. That is rare.
    let (_, address) = listen();
    let policy = new_log(dir.path(), vkey, &format!("http://{address}/"));
    let log = ["-db", "db", "-origin", ORIGIN];
    stdout(&witnessctl(&[&["add-log"], &log[..]].concat()));
    for key in policy.log_keys() {
        let key = format_vkey(key);
        stdout(&witnessctl(
            &[&["add-key"], &log[..], &["-key", &key]].concat(),
        ));
    }

    let mut running = Running(Vec::new());
    let agent = ["-listen", "agent", "-key-file", "witness.pem"];
    running
        .0
        .push(tool("liteagent", &agent).spawn().expect("start"));
    wait_until("liteagent", || dir.path().join("agent").exists());
    let keys = ["-name", WITNESS, "-key", fingerprint, "-ssh-agent", "agent"];
    let litewitness = [&["-db", "db", "-listen", &address], &keys[..]].concat();
    running
        .0
        .push(tool("litewitness", &litewitness).spawn().expect("start"));
    wait_until("litewitness", || TcpStream::connect(&address).is_ok());

    publish_and_verify(dir.path(), &policy);

    let hash = |name: &str| hash_document(&dir.path().join(name)).expect("document");
    let plan = commitment_entry(hash("plan"));
    let result = result_entry(hash("result"), leaf_hash(&plan).expect("entry"));
    stdout(&go_verify(dir.path(), "plan", &plan));
    stdout(&go_verify(dir.path(), "result", &result));
    let wrong = go_verify(dir.path(), "result", &plan);
    assert_fails(&wrong, 1, "inclusion proof verification failed");
}
