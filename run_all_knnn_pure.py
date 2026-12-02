r"""Master standalone runner for the Harborth K_{n,n,n} pure-algebraic and
exact-rational lower-bound verification bundle (paper/paper_knnn_pure.tex):

  - Theorem 1.1 (Verifier Section 3 / Theorem 4.20): Quadruple exact-rational
    asymptotic lower bounds for K_{n,n,n} (zero SAT, zero internal flag algebras,
    zero IEEE-754 floats at runtime):
      (1) Arbitrary drawings liminf iocr/A (mod [SS] Thm 2): > 387/500   (0.774000)
      (2) Good drawings liminf cr/A (+ Ord. Zarankiewicz):   > 1549/2000 (0.774500)
      (3) Good drawings liminf cr/A (Zero-Zar + Balogh):     > 151/200   (0.755000)
      (4) Good drawings liminf cr/A (Zero-Zar + Zero-Flag):  > 1481/2000 (0.740500)
  - Theorem 1.2 (Verifier Section 2 / Theorem 4.19): Phantom-Marginal 7/9
    structural barrier and 3-line Goodman-Complement triangle theorem.
  - Theorem 1.3 (Verifier Section 1 / Theorem 4.18): 4,608-state double-crossing-
    invariant F_2 K_{3,3,1} theorem, weight-3 classification, K_{3,4,1} d_AB >= 4,
    and K_{2,2,2} coboundary double-crossing adversary.

Usage:
    python3 -B -O -W error run_all_knnn_pure.py

Strictly verifies the SHA256SUMS manifest (requiring it to exist, be non-empty,
have zero duplicate entries, and match the exact 5-file bundle inventory) and
executes the verbatim exact-rational/F_2 verifier under
`sys.executable -B -O -W error` (zero SAT solvers, zero third-party packages,
zero assert statements, zero floats, zero temporary files), checking exit code 0
and zero stderr warnings.
"""

import hashlib
import os
import subprocess
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

STEPS = [
    (
        "Thms 1.1-1.3",
        "Exact F_2 K_{3,3,1}/K_{3,4,1}/K_{2,2,2}, Phantom 7/9 + GC, & Quadruple Upgrade",
        "verifiers/verify_r8_k331_past_7_9.py",
    ),
]

EXPECTED_FILES = frozenset(
    [
        "README.md",
        "run_all_knnn_pure.py",
        "paper/paper_knnn_pure.tex",
        "paper/paper_knnn_pure.pdf",
    ]
    + [script for _, _, script in STEPS]
)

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


def main():
    t_total = time.monotonic_ns()
    print("=" * 98, flush=True)
    print("MASTER VERIFICATION SUITE: Pure-Algebraic & Exact-Rational Bounds for K_{n,n,n}", flush=True)
    print(
        f"Python: {sys.version.split()[0]} | Flags: -B -O -W error | Pure stdlib int/Fraction, zero float, zero SAT",
        flush=True,
    )
    print("=" * 98, flush=True)

    sums_checked = verify_sha256sums()
    print(
        f"[SHA256SUMS] Verified exact {sums_checked}/{len(EXPECTED_FILES)} bundle file digests OK.\n",
        flush=True,
    )

    results = []
    for idx, (label, desc, script) in enumerate(STEPS, 1):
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
        if proc.stderr.strip():
            print(proc.stderr, file=sys.stderr, flush=True)
            raise RuntimeError(f"Non-empty stderr / warning in {script}")

        print(proc.stdout, flush=True)
        results.append((idx, label, os.path.basename(script), script_sha, elapsed_str))

    print("=" * 98, flush=True)
    print(f"{'#':>2}  {'Result':<14} {'Script':<35} {'SHA256[0:16]':<18} {'Time':>10}  Status", flush=True)
    print("-" * 98, flush=True)
    for idx, label, fname, sha16, elapsed_str in results:
        print(f"{idx:2d}  {label:<14} {fname:<35} {sha16:<18} {elapsed_str:>10}  PASS", flush=True)
    print("-" * 98, flush=True)
    print(
        f"ALL {len(results)}/{len(results)} VERIFIERS PASSED | Total runtime: {fmt_ms(t_total)}",
        flush=True,
    )
    print("Certified Asymptotic Lower Bounds (paper/paper_knnn_pure.tex, Theorem 1.1):", flush=True)
    print("  (1) Arbitrary drawings liminf iocr(K_{n,n,n})/A (mod [SS] Thm 2): > 387/500   (0.774000)", flush=True)
    print("  (2) Good drawings liminf cr(K_{n,n,n})/A (+ Ord. Zarankiewicz):   > 1549/2000 (0.774500)", flush=True)
    print("  (3) Good drawings liminf cr(K_{n,n,n})/A (Zero-Zar + Balogh):     > 151/200   (0.755000)", flush=True)
    print("  (4) Good drawings liminf cr(K_{n,n,n})/A (Zero-Zar + Zero-Flag):  > 1481/2000 (0.740500)", flush=True)
    print("=" * 98, flush=True)


if __name__ == "__main__":
    main()
