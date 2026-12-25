package main

import (
	"bytes"
	"crypto/ed25519"
	"crypto/mldsa"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"filippo.io/torchwood"
	"golang.org/x/crypto/cryptobyte"
	"golang.org/x/mod/sumdb/note"
	"golang.org/x/mod/sumdb/tlog"
)

type KeyVector struct {
	Role      string `json:"role"`
	Name      string `json:"name"`
	SigType   uint8  `json:"sig_type"`
	SeedHex   string `json:"seed_hex"`
	PubKeyHex string `json:"public_key_hex"`
	KeyIDHex  string `json:"key_id_hex"`
	VKey      string `json:"vkey"`
}

type CosigMessageVector struct {
	CosignerName       string `json:"cosigner_name"`
	KeyIDHex           string `json:"key_id_hex"`
	Timestamp          uint64 `json:"timestamp"`
	CosignedSubtreeHex string `json:"cosigned_subtree_hex"`
}

type CheckpointVector struct {
	Label         string               `json:"label"`
	Mode          string               `json:"mode"`
	Origin        string               `json:"origin"`
	TreeSize      uint64               `json:"tree_size"`
	RootHashHex   string               `json:"root_hash_hex"`
	RequiredRoles []string             `json:"required_roles"`
	CosigMessages []CosigMessageVector `json:"cosig_messages"`
	SignedNote    string               `json:"signed_note"`
}

type GoldenFile struct {
	TorchwoodVersion string             `json:"torchwood_version"`
	Origin           string             `json:"origin"`
	Keys             []KeyVector        `json:"keys"`
	Checkpoints      []CheckpointVector `json:"checkpoints"`
}

type multiStringFlag []string

func (m *multiStringFlag) String() string { return strings.Join(*m, ",") }
func (m *multiStringFlag) Set(v string) error {
	*m = append(*m, v)
	return nil
}

func makeSeed(start byte) [32]byte {
	var s [32]byte
	for i := range s {
		s[i] = start + byte(i)
	}
	return s
}

func buildCosignedSubtree(cosignerName string, ts uint64, origin string, treeSize uint64, rootHash tlog.Hash) ([]byte, error) {
	b := &cryptobyte.Builder{}
	b.AddBytes([]byte("subtree/v1\n\x00"))
	b.AddUint8LengthPrefixed(func(b *cryptobyte.Builder) {
		b.AddBytes([]byte(cosignerName))
	})
	b.AddUint64(ts)
	b.AddUint8LengthPrefixed(func(b *cryptobyte.Builder) {
		b.AddBytes([]byte(origin))
	})
	b.AddUint64(0)
	b.AddUint64(treeSize)
	b.AddBytes(rootHash[:])
	return b.Bytes()
}

func extractRawCosig(sig note.Signature) (uint64, []byte, error) {
	raw, err := base64.StdEncoding.DecodeString(sig.Base64)
	if err != nil {
		return 0, nil, err
	}
	if len(raw) != 4+8+mldsa.MLDSA44SignatureSize {
		return 0, nil, fmt.Errorf("unexpected cosig length %d", len(raw))
	}
	ts := binary.BigEndian.Uint64(raw[4:12])
	return ts, raw[12:], nil
}

func runGenerate(outPath string) error {
	const origin = "example.com/tlog-tiles-pq"
	const witnessName = "witness.example.com/pq-w1"

	edSeed := makeSeed(0x01)
	pqLogSeed := makeSeed(0x41)
	pqWitSeed := makeSeed(0x81)

	// 1. Ed25519 0x01 log key (via sumdb/note + torchwood.NewLogVerifier).
	edSkey, edVkey, err := note.GenerateKey(bytes.NewReader(edSeed[:]), origin)
	if err != nil {
		return fmt.Errorf("ed25519 GenerateKey: %w", err)
	}
	edSigner, err := note.NewSigner(edSkey)
	if err != nil {
		return fmt.Errorf("ed25519 NewSigner: %w", err)
	}
	edVerifier, err := torchwood.NewLogVerifier(edVkey)
	if err != nil {
		return fmt.Errorf("ed25519 NewLogVerifier: %w", err)
	}
	edPub := ed25519.NewKeyFromSeed(edSeed[:]).Public().(ed25519.PublicKey)

	// 2. ML-DSA-44 0x06 primary log key (same name as origin, distinct key_id).
	pqLogPriv, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), pqLogSeed[:])
	if err != nil {
		return fmt.Errorf("mldsa log keygen: %w", err)
	}
	pqLogSigner, err := torchwood.NewCosignatureSigner(origin, pqLogPriv)
	if err != nil {
		return fmt.Errorf("torchwood NewCosignatureSigner (log): %w", err)
	}
	pqLogVerifier := pqLogSigner.Verifier()
	pqLogPub := pqLogVerifier.PublicKey().(*mldsa.PublicKey)

	// 3. ML-DSA-44 0x06 witness cosigner key (distinct cosigner name).
	pqWitPriv, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), pqWitSeed[:])
	if err != nil {
		return fmt.Errorf("mldsa witness keygen: %w", err)
	}
	pqWitSigner, err := torchwood.NewCosignatureSigner(witnessName, pqWitPriv)
	if err != nil {
		return fmt.Errorf("torchwood NewCosignatureSigner (witness): %w", err)
	}
	pqWitVerifier := pqWitSigner.Verifier()
	pqWitPub := pqWitVerifier.PublicKey().(*mldsa.PublicKey)

	keys := []KeyVector{
		{
			Role:      "ed25519_log",
			Name:      edVerifier.Name(),
			SigType:   0x01,
			SeedHex:   hex.EncodeToString(edSeed[:]),
			PubKeyHex: hex.EncodeToString(edPub),
			KeyIDHex:  fmt.Sprintf("%08x", edVerifier.KeyHash()),
			VKey:      edVkey,
		},
		{
			Role:      "mldsa44_log",
			Name:      pqLogVerifier.Name(),
			SigType:   0x06,
			SeedHex:   hex.EncodeToString(pqLogSeed[:]),
			PubKeyHex: hex.EncodeToString(pqLogPub.Bytes()),
			KeyIDHex:  fmt.Sprintf("%08x", pqLogVerifier.KeyHash()),
			VKey:      pqLogVerifier.String(),
		},
		{
			Role:      "mldsa44_witness",
			Name:      pqWitVerifier.Name(),
			SigType:   0x06,
			SeedHex:   hex.EncodeToString(pqWitSeed[:]),
			PubKeyHex: hex.EncodeToString(pqWitPub.Bytes()),
			KeyIDHex:  fmt.Sprintf("%08x", pqWitVerifier.KeyHash()),
			VKey:      pqWitVerifier.String(),
		},
	}

	emptyRoot, err := tlog.TreeHash(0, nil)
	if err != nil {
		return fmt.Errorf("empty TreeHash: %w", err)
	}
	root1 := tlog.RecordHash([]byte("entry-0"))
	root256Sum := sha256.Sum256([]byte("golden-root-size-256"))
	root70000Sum := sha256.Sum256([]byte("golden-root-size-70000"))

	type treeCase struct {
		size uint64
		root tlog.Hash
	}
	cases := []treeCase{
		{size: 0, root: emptyRoot},
		{size: 1, root: root1},
		{size: 256, root: tlog.Hash(root256Sum)},
		{size: 70000, root: tlog.Hash(root70000Sum)},
	}

	mldsaByKeyHash := map[uint32]*mldsa.PublicKey{
		pqLogVerifier.KeyHash(): pqLogPub,
		pqWitVerifier.KeyHash(): pqWitPub,
	}

	signAndCheck := func(
		label, mode string,
		tc treeCase,
		roles []string,
		signers []note.Signer,
		verifiers []note.Verifier,
	) (CheckpointVector, error) {
		cp := torchwood.Checkpoint{
			Origin: origin,
			Tree:   tlog.Tree{N: int64(tc.size), Hash: tc.root},
		}
		signed, err := note.Sign(&note.Note{Text: cp.String()}, signers...)
		if err != nil {
			return CheckpointVector{}, fmt.Errorf("%s: note.Sign: %w", label, err)
		}

		policies := make([]torchwood.Policy, 0, 1+len(verifiers))
		policies = append(policies, torchwood.OriginPolicy(origin))
		for _, v := range verifiers {
			policies = append(policies, torchwood.SingleVerifierPolicy(v))
		}
		policy := torchwood.ThresholdPolicy(len(policies), policies...)
		verifiedCP, opened, err := torchwood.VerifyCheckpoint(signed, policy)
		if err != nil {
			return CheckpointVector{}, fmt.Errorf("%s: torchwood.VerifyCheckpoint: %w", label, err)
		}
		if verifiedCP.Origin != origin || uint64(verifiedCP.N) != tc.size || verifiedCP.Hash != tc.root {
			return CheckpointVector{}, fmt.Errorf("%s: verified checkpoint mismatch", label)
		}

		var cosigs []CosigMessageVector
		for _, sig := range opened.Sigs {
			pub, isMLDSA := mldsaByKeyHash[sig.Hash]
			if !isMLDSA {
				continue
			}
			tsFromTw, err := torchwood.CosignatureTimestamp(sig)
			if err != nil {
				return CheckpointVector{}, fmt.Errorf("%s: CosignatureTimestamp: %w", label, err)
			}
			ts, rawSig, err := extractRawCosig(sig)
			if err != nil {
				return CheckpointVector{}, fmt.Errorf("%s: extractRawCosig: %w", label, err)
			}
			if uint64(tsFromTw) != ts || ts == 0 {
				return CheckpointVector{}, fmt.Errorf("%s: invalid timestamp %d vs %d", label, tsFromTw, ts)
			}
			msgBytes, err := buildCosignedSubtree(sig.Name, ts, origin, tc.size, tc.root)
			if err != nil {
				return CheckpointVector{}, fmt.Errorf("%s: buildCosignedSubtree: %w", label, err)
			}
			// Independently confirm raw FIPS 204 ML-DSA-44 verification on the exact bytes!
			if err := mldsa.Verify(pub, msgBytes, rawSig, nil); err != nil {
				return CheckpointVector{}, fmt.Errorf("%s: mldsa.Verify on CosignedSubtree failed: %w", label, err)
			}
			cosigs = append(cosigs, CosigMessageVector{
				CosignerName:       sig.Name,
				KeyIDHex:           fmt.Sprintf("%08x", sig.Hash),
				Timestamp:          ts,
				CosignedSubtreeHex: hex.EncodeToString(msgBytes),
			})
		}

		return CheckpointVector{
			Label:         label,
			Mode:          mode,
			Origin:        origin,
			TreeSize:      tc.size,
			RootHashHex:   hex.EncodeToString(tc.root[:]),
			RequiredRoles: roles,
			CosigMessages: cosigs,
			SignedNote:    string(signed),
		}, nil
	}

	var checkpoints []CheckpointVector
	for _, tc := range cases {
		// Standalone 0x06 ML-DSA-44 checkpoint.
		vStandalone, err := signAndCheck(
			fmt.Sprintf("standalone_0x06_size_%d", tc.size),
			"standalone_0x06",
			tc,
			[]string{"mldsa44_log"},
			[]note.Signer{pqLogSigner},
			[]note.Verifier{pqLogVerifier},
		)
		if err != nil {
			return err
		}
		checkpoints = append(checkpoints, vStandalone)

		// Hybrid 0x01 Ed25519 + 0x06 ML-DSA-44 checkpoint.
		vHybrid, err := signAndCheck(
			fmt.Sprintf("hybrid_0x01_0x06_size_%d", tc.size),
			"hybrid_0x01_0x06",
			tc,
			[]string{"ed25519_log", "mldsa44_log"},
			[]note.Signer{edSigner, pqLogSigner},
			[]note.Verifier{edVerifier, pqLogVerifier},
		)
		if err != nil {
			return err
		}
		checkpoints = append(checkpoints, vHybrid)

		// Hybrid 0x01 Ed25519 + 0x06 log + 0x06 witness cosigner checkpoint.
		vWitness, err := signAndCheck(
			fmt.Sprintf("hybrid_with_witness_size_%d", tc.size),
			"hybrid_0x01_0x06_witness",
			tc,
			[]string{"ed25519_log", "mldsa44_log", "mldsa44_witness"},
			[]note.Signer{edSigner, pqLogSigner, pqWitSigner},
			[]note.Verifier{edVerifier, pqLogVerifier, pqWitVerifier},
		)
		if err != nil {
			return err
		}
		checkpoints = append(checkpoints, vWitness)
	}

	golden := GoldenFile{
		TorchwoodVersion: "v0.11.0",
		Origin:           origin,
		Keys:             keys,
		Checkpoints:      checkpoints,
	}

	encoded, err := json.MarshalIndent(golden, "", "  ")
	if err != nil {
		return err
	}
	encoded = append(encoded, '\n')

	if outPath == "" || outPath == "-" {
		_, err = os.Stdout.Write(encoded)
		return err
	}
	return os.WriteFile(outPath, encoded, 0o644)
}

type VerifiedSigReport struct {
	Name      string  `json:"name"`
	KeyIDHex  string  `json:"key_id_hex"`
	Timestamp *uint64 `json:"timestamp,omitempty"`
}

type VerifyReport struct {
	Origin      string              `json:"origin"`
	TreeSize    int64               `json:"tree_size"`
	RootHashHex string              `json:"root_hash_hex"`
	Signatures  []VerifiedSigReport `json:"signatures"`
}

// runVerifyProof checks a c2sp.org/tlog-proof@v1 file for the log entry on stdin, with the keys in a
// c2sp.org/tlog-policy file.
func runVerifyProof(proofPath, policyPath string) error {
	entry, err := io.ReadAll(os.Stdin)
	if err != nil {
		return fmt.Errorf("reading entry: %w", err)
	}
	policyBytes, err := os.ReadFile(policyPath)
	if err != nil {
		return err
	}
	policy, err := torchwood.ParsePolicy(policyBytes)
	if err != nil {
		return fmt.Errorf("torchwood.ParsePolicy failed: %w", err)
	}
	proof, err := os.ReadFile(proofPath)
	if err != nil {
		return err
	}
	if err := torchwood.VerifyProof(policy, tlog.RecordHash(entry), proof); err != nil {
		return fmt.Errorf("torchwood.VerifyProof failed: %w", err)
	}
	return nil
}

func runVerifyNote(notePath, origin string, vkeys []string) error {
	if origin == "" {
		return errors.New("--origin is required with --verify-note")
	}
	if len(vkeys) == 0 {
		return errors.New("at least one --vkey is required with --verify-note")
	}

	var noteBytes []byte
	var err error
	if notePath == "" || notePath == "-" {
		noteBytes, err = io.ReadAll(os.Stdin)
	} else {
		noteBytes, err = os.ReadFile(notePath)
	}
	if err != nil {
		return fmt.Errorf("reading note: %w", err)
	}

	policies := make([]torchwood.Policy, 0, 1+len(vkeys))
	policies = append(policies, torchwood.OriginPolicy(origin))
	isCosigKey := make(map[uint32]bool)
	for _, vk := range vkeys {
		v, err := torchwood.NewLogVerifier(vk)
		if err != nil {
			return fmt.Errorf("parsing vkey %q: %w", vk, err)
		}
		if _, ok := v.(*torchwood.CosignatureVerifier); ok {
			isCosigKey[v.KeyHash()] = true
		}
		policies = append(policies, torchwood.SingleVerifierPolicy(v))
	}
	policy := torchwood.ThresholdPolicy(len(policies), policies...)

	cp, opened, err := torchwood.VerifyCheckpoint(noteBytes, policy)
	if err != nil {
		return fmt.Errorf("torchwood.VerifyCheckpoint failed: %w", err)
	}

	report := VerifyReport{
		Origin:      cp.Origin,
		TreeSize:    cp.N,
		RootHashHex: hex.EncodeToString(cp.Hash[:]),
	}
	for _, sig := range opened.Sigs {
		entry := VerifiedSigReport{
			Name:     sig.Name,
			KeyIDHex: fmt.Sprintf("%08x", sig.Hash),
		}
		if isCosigKey[sig.Hash] {
			ts, err := torchwood.CosignatureTimestamp(sig)
			if err != nil {
				return fmt.Errorf("CosignatureTimestamp for %s: %w", sig.Name, err)
			}
			u := uint64(ts)
			entry.Timestamp = &u
		}
		report.Signatures = append(report.Signatures, entry)
	}

	out, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return err
	}
	out = append(out, '\n')
	_, err = os.Stdout.Write(out)
	return err
}

func main() {
	var (
		verifyMode bool
		outPath    string
		notePath   string
		origin     string
		vkeys      multiStringFlag
		proofPath  string
		policyPath string
	)
	flag.BoolVar(&verifyMode, "verify-note", false, "verify a signed checkpoint note using torchwood v0.11.0")
	flag.StringVar(&outPath, "out", "", "output JSON path when generating golden vectors (default stdout)")
	flag.StringVar(&notePath, "note", "-", "path to signed checkpoint note for --verify-note (default stdin)")
	flag.StringVar(&origin, "origin", "", "expected log origin for --verify-note")
	flag.Var(&vkeys, "vkey", "required verifier key string for --verify-note (repeatable)")
	flag.StringVar(&proofPath, "verify-proof", "", "path to a tlog-proof file to verify for the log entry on stdin")
	flag.StringVar(&policyPath, "policy", "", "path to the policy file for --verify-proof")
	flag.Parse()
	given := make(map[string]bool)
	flag.Visit(func(f *flag.Flag) { given[f.Name] = true })

	// Whoever asks for a check must never get the exit code of a successful generator run.
	var err error
	switch {
	case flag.NArg() > 0:
		err = fmt.Errorf("unexpected argument %q", flag.Arg(0))
	case verifyMode:
		err = runVerifyNote(notePath, origin, vkeys)
	case given["verify-proof"] || given["policy"]:
		err = runVerifyProof(proofPath, policyPath)
	default:
		err = runGenerate(outPath)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		os.Exit(1)
	}
}
