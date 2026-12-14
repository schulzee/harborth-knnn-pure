r"""Master standalone runner for the Harborth K_{n,n,n} pure-algebraic,
zero-computer, and exact-rational lower-bound verification bundle
(paper/paper_knnn_pure.tex, v2.0.0):

  Zero-Computer Pure-Mathematics Breakthroughs (Sections 6-11):
  - Section 6  (verify_klmn_local_interleaving_pure.py):
      Universal Local Interleaving Hankel Bound, 2-Block Kronecker Factorization,
      Tropical Alternating Full-Rank Theorem, Exact Zero-Deficit Harborth for
      even well-interleaved & odd alternating drawings, and Coupled 3-Axis Space.
  - Section 7  (verify_klmn_universal_pair_coalescing_pure.py):
      K_{1,2,2} Pyramid Parity, Pair-Coalescing Hankel Ranks, and Decoupled (s,d)
      Antipodal Identity: zero-computer liminf iocr/A >= 16/21 and
      liminf cr/A >= (27 - sqrt(165))/18 > 0.7863759 > 7/9.
  - Section 8  (verify_klmn_block_superadditivity_isotonic_pure.py):
      Universal Block-Superadditivity, One-Sided Pair-Coalescing, Exact Finite-r
      Ham-Sandwich Isotonic Theorem, and 10-Equation K_{2,2,2} Parity System:
      zero-computer liminf cr/A >= 427,001/540,000 > 0.7907425 > 7/9 and
      liminf iocr/A >= (15 - sqrt(33))/12 > 0.7712864.
  - Section 9  (verify_klmn_four_cut_k222_iocr_pure.py):
      6-Line Universal Four-Cut Matrix Inequality, 3-Line K_{2,2,2} Elimination,
      and Degree-4 Factorization: zero-computer
      liminf iocr/A >= 10,539,742,876,906/13,578,942,512,859 > 0.7761828.
  - Section 10 (verify_klmn_exact_cyclic_rank_pairing_dispersion_pure.py):
      Exact Cyclic Interleaving Rank, 4x2r Column-Pairing, and Pairing-Dispersion:
      zero-computer liminf iocr/A >= 109,464,343/140,625,000 > 973/1250 = 0.7784 > 7/9
      for low-variance / asymptotically degree-regular drawings.
  - Section 11 (verify_klmn_unconditional_iocr_seven_ninths_pure.py):
      LANDMARK UNCONDITIONAL UNRESTRICTED ZERO-COMPUTER BOUND:
      iocr(K_{n,n,n})/A(n,n,n) >= 389/500 - 11/(3(n-1)) for all n >= 4 (even & odd),
      liminf iocr/A >= 389/500 = 0.778000 > 7/9 for ALL arbitrary Z_2 drawings
      (explicitly > 7/9 for all n >= 16,502), certified by 3+21 exact rational SOS terms.

  Exact-Rational & F_2 Foundations (Sections 2-5, preserved from v1.0.1):
  - Sections 2-5 (verify_r8_k331_past_7_9.py):
      Quadruple exact-rational Bernstein/slab bounds (> 387/500, > 1549/2000,
      > 151/200, > 1481/2000), Phantom-Marginal 7/9 barrier & 3-line Goodman-Complement
      theorem, and exact F_2 Wu-Tutte structure on K_{3,3,1}, K_{3,4,1}, and K_{2,2,2}.

Usage:
    python3 -B -O -W error run_all_knnn_pure.py

Strictly verifies the SHA256SUMS manifest (requiring it to exist, be non-empty,
have zero duplicates, reject any non-.git file or directory symlink or stray
physical file in the bundle tree, and match the exact 12-file bundle inventory)
and executes all 7 pure-stdlib verifiers under `sys.executable -B -O -W error`
(zero SAT solvers, zero third-party packages, zero assert statements, zero floats),
checking exit code 0, byte-empty stderr, and exact anchored completion banners.
"""

import hashlib
import os
import re
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

STEPS = [
    (
        "Sec 6",
        "Local Interleaving Hankel, 2-Block/Tropical Exact Harborth, & 3-Axis Space",
        "verifiers/verify_klmn_local_interleaving_pure.py",
        1,
        r"ALL SECTIONS PASSED 100% \(\d+\.\d{3}s\)",
    ),
    (
        "Sec 7",
        "K_{1,2,2} Pyramid, Pair-Coalescing, & Antipodal cr/A > 0.7863759",
        "verifiers/verify_klmn_universal_pair_coalescing_pure.py",
        2,
        r"PASS: Theorem A \(16/21\), Theorem B \(>0\.7863759\), Corollary C finite-r/AM-GM, and odd averaging checked\.\n"
        r"ALL SECTIONS PASSED 100% \(\d+\.\d{3}s\)",
    ),
    (
        "Sec 8",
        "Block-Superadditivity, Ham-Sandwich cr/A > 0.7907425, & 10-Eq K_{2,2,2}",
        "verifiers/verify_klmn_block_superadditivity_isotonic_pure.py",
        2,
        r"PASS: 19/19 targeted negative-control faults cleanly rejected\.\n"
        r"=== ALL 5 SECTIONS PASSED EXACTLY IN \d+\.\d{3}s ===",
    ),
    (
        "Sec 9",
        "Four-Cut Matrix Inequality, K_{2,2,2} Elimination, & iocr/A > 0.7761828",
        "verifiers/verify_klmn_four_cut_k222_iocr_pure.py",
        2,
        r"PASS: 16/16 targeted negative-control faults cleanly rejected\.\n"
        r"=== ALL 4 SECTIONS PASSED EXACTLY IN \d+\.\d{3}s ===",
    ),
    (
        "Sec 10",
        "Exact Cyclic Rank, 4x2r Pairing, & Low-Variance iocr/A > 973/1250 > 7/9",
        "verifiers/verify_klmn_exact_cyclic_rank_pairing_dispersion_pure.py",
        2,
        r"PASS: 12/12 targeted negative examples cleanly rejected\.\n"
        r"ALL 6 SECTIONS PASSED \(12/12 targeted negative examples rejected\) in \d+\.\d{3}s!",
    ),
    (
        "Sec 11",
        "Unconditional Arbitrary-Drawing iocr/A >= 389/500 = 0.778000 > 7/9 (SOS)",
        "verifiers/verify_klmn_unconditional_iocr_seven_ninths_pure.py",
        3,
        r"\[PASS\] Section 4: Theorem 3 two-case closure \(C\* = 389/500 > 7/9, e2 = 54739/30000 < 11/6, strict > 7/9 for all n >= 16502, even & odd\)\.\n"
        r"\[PASS\] Section 5: 12/12 adversarial fault-injection tests rejected \(noQ=154881/200000 < 7/9, noC=2324233537/3000000000 < 7/9\)\.\n"
        r"ALL 5 SECTIONS PASSED EXACTLY \(ZERO FLOATS, ZERO ASSERTS, ZERO EXTERNAL DEPS\)\.",
    ),
    (
        "Sec 2-5",
        "v1.0.1 Exact F_2 K_{3,3,1}/K_{3,4,1}/K_{2,2,2}, Phantom/GC, & Quadruple Certs",
        "verifiers/verify_r8_k331_past_7_9.py",
        1,
        r"ALL ROUND 8 VERIFICATIONS PASSED CLEANLY IN \d+\.\d{3}s\.",
    ),
]

EXPECTED_FILES = frozenset(
    [
        "CITATION.cff",
        "README.md",
        "run_all_knnn_pure.py",
        "paper/paper_knnn_pure.tex",
        "paper/paper_knnn_pure.pdf",
    ]
    + [script for _, _, script, _, _ in STEPS]
)

EXPECTED_PHYSICAL_FILES = EXPECTED_FILES | frozenset(["SHA256SUMS"])

HEX_CHARS = frozenset("0123456789abcdef")


def fmt_ms(t0_ns):
    ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def collect_physical_files(root):
    physical = set()
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        kept_dirs = []
        for dname in dirnames:
            if dname == ".git":
                continue
            dpath = os.path.join(dirpath, dname)
            rel_d = os.path.relpath(dpath, root).replace("\\", "/")
            if os.path.islink(dpath):
                raise RuntimeError(f"Disallowed directory symlink in bundle tree: {rel_d}")
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in filenames:
            fpath = os.path.join(dirpath, fname)
            rel = os.path.relpath(fpath, root).replace("\\", "/")
            if os.path.islink(fpath):
                raise RuntimeError(f"Disallowed file symlink in bundle tree: {rel}")
            if not os.path.isfile(fpath):
                raise RuntimeError(f"Disallowed non-regular file in bundle tree: {rel}")
            physical.add(rel)
    return physical


def verify_sha256sums(base_dir=None, sums_path=None):
    root = SCRIPT_DIR if base_dir is None else base_dir
    manifest = os.path.join(root, "SHA256SUMS") if sums_path is None else sums_path
    if not os.path.isfile(manifest):
        raise RuntimeError(f"Required manifest SHA256SUMS is missing: {manifest}")

    seen = set()
    entries = []
    with open(manifest, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            if len(parts) != 2:
                raise RuntimeError(f"Malformed SHA256SUMS line {lineno}: {line}")
            expected_hex = parts[0].lower()
            rel_name = parts[1].lstrip("*")
            if len(expected_hex) != 64 or any(c not in HEX_CHARS for c in expected_hex):
                raise RuntimeError(f"Invalid SHA-256 digest on line {lineno}: {parts[0]}")
            if os.path.isabs(rel_name) or ".." in rel_name.replace("\\", "/").split("/"):
                raise RuntimeError(f"Unsafe path in SHA256SUMS line {lineno}: {rel_name}")
            if rel_name in seen:
                raise RuntimeError(f"Duplicate filename in SHA256SUMS line {lineno}: {rel_name}")
            seen.add(rel_name)
            entries.append((expected_hex, rel_name))

    if not entries:
        raise RuntimeError("SHA256SUMS manifest is empty (0 entries).")

    missing = sorted(EXPECTED_FILES - seen)
    extra = sorted(seen - EXPECTED_FILES)
    if missing or extra:
        msg_parts = []
        if missing:
            msg_parts.append(f"missing={missing}")
        if extra:
            msg_parts.append(f"extra={extra}")
        raise RuntimeError(
            "SHA256SUMS file set does not match expected bundle inventory: "
            + ", ".join(msg_parts)
        )

    physical = collect_physical_files(root)
    stray = sorted(physical - EXPECTED_PHYSICAL_FILES)
    missing_phys = sorted(EXPECTED_PHYSICAL_FILES - physical)
    if stray or missing_phys:
        msg_parts = []
        if stray:
            msg_parts.append(f"stray={stray}")
        if missing_phys:
            msg_parts.append(f"missing={missing_phys}")
        raise RuntimeError(
            "Physical bundle directory inventory mismatch: " + ", ".join(msg_parts)
        )

    for expected_hex, rel_name in entries:
        fpath = os.path.join(root, rel_name)
        if not os.path.isfile(fpath):
            raise RuntimeError(f"Missing bundle file listed in SHA256SUMS: {rel_name}")
        actual_hex = sha256_file(fpath)
        if actual_hex != expected_hex:
            raise RuntimeError(
                f"SHA-256 mismatch for {rel_name}: expected {expected_hex}, got {actual_hex}"
            )

    return len(entries)


def verify_completion_banner(script, stdout, tail_lines, banner_pattern):
    nonempty = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if len(nonempty) < tail_lines:
        raise RuntimeError(
            f"Too few output lines in {script}: got {len(nonempty)}, need at least {tail_lines}"
        )
    tail_block = "\n".join(nonempty[-tail_lines:])
    if re.fullmatch(banner_pattern, tail_block) is None:
        raise RuntimeError(
            f"Unexpected completion banner in {script}: got {tail_block!r}, "
            f"expected full match for {banner_pattern!r}"
        )
    return nonempty[-tail_lines]


def main():
    t_total = time.monotonic_ns()
    print("=" * 106, flush=True)
    print("MASTER VERIFICATION SUITE: Pure-Algebraic & Zero-Computer Bounds for K_{n,n,n} (v2.0.0)", flush=True)
    print(
        f"Python: {sys.version.split()[0]} | Flags: -B -O -W error | Pure stdlib int/Fraction, zero float, zero SAT",
        flush=True,
    )
    print("=" * 106, flush=True)

    sums_checked = verify_sha256sums()
    print(
        f"[SHA256SUMS] Verified exact {sums_checked}/{len(EXPECTED_FILES)} bundle file digests "
        f"(+ 0 stray files, 0 symlinks) OK.\n",
        flush=True,
    )

    results = []
    for idx, (label, desc, script, tail_lines, banner_pattern) in enumerate(STEPS, 1):
        script_path = os.path.join(SCRIPT_DIR, script)
        if not os.path.isfile(script_path):
            raise RuntimeError(f"Missing verifier script: {script}")

        script_sha = sha256_file(script_path)[:16]
        print(f"[{idx:02d}/{len(STEPS):02d}] Running {script} ({label}: {desc}) ...", flush=True)
        t0 = time.monotonic_ns()
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-W", "error", script_path],
            cwd=SCRIPT_DIR,
            capture_output=True,
            text=True,
        )
        elapsed_str = fmt_ms(t0)
        if proc.returncode != 0:
            print(proc.stdout, flush=True)
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"FAILED {script} with exit code {proc.returncode}")
        if proc.stderr != "":
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"Non-empty stderr / warning in {script}")

        verify_completion_banner(script, proc.stdout, tail_lines, banner_pattern)
        print(proc.stdout, flush=True)
        results.append((idx, label, os.path.basename(script), script_sha, elapsed_str))

    print("=" * 106, flush=True)
    print(f"{'#':>2}  {'Section':<8} {'Script':<58} {'SHA256[0:16]':<18} {'Time':>9}  Status", flush=True)
    print("-" * 106, flush=True)
    for idx, label, fname, sha16, elapsed_str in results:
        print(f"{idx:2d}  {label:<8} {fname:<58} {sha16:<18} {elapsed_str:>9}  PASS", flush=True)
    print("-" * 106, flush=True)
    print(
        f"ALL {len(results)}/{len(results)} VERIFIERS PASSED | Total runtime: {fmt_ms(t_total)}",
        flush=True,
    )
    print("Headline Bounds (paper/paper_knnn_pure.tex, v2.0.0; leading-term A(n,n,n) = (9/16) n^4):", flush=True)
    print("  [Zero-Computer, All Z_2 Drawings]  iocr(K_{n,n,n})/A >= 389/500 - 11/(3(n-1)) (n >= 4), liminf >= 0.778000 > 7/9", flush=True)
    print("  [Zero-Computer, Good Drawings]     liminf cr(K_{n,n,n})/A >= 427,001/540,000 > 0.7907425 > 7/9", flush=True)
    print("  [Zero-Computer, Low-Variance]      liminf iocr(K_{n,n,n})/A >= 109,464,343/140,625,000 > 973/1250 = 0.7784 > 7/9", flush=True)
    print("  [Zero-Computer, Exact Harborth]    iocr(D) >= H(l,m,n) (zero deficit) for even well-interleaved & odd alternating D", flush=True)
    print("  [v1.0.1 Exact-Rational Quadruple]  iocr > 387/500; cr > 1549/2000 (+Zar), > 151/200 (Balogh), > 1481/2000 (0-Flag)", flush=True)
    print("=" * 106, flush=True)


if __name__ == "__main__":
    main()
