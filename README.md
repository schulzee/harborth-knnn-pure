# Pure-Algebraic and Zero-Computer Lower Bounds for Harborth's Conjecture on $K_{n, n, n}$ (`harborth-knnn-pure`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24777721.svg)](https://doi.org/10.5281/zenodo.24777721)
[![Latest Release](https://img.shields.io/github/v/release/schulzee/harborth-knnn-pure)](https://github.com/schulzee/harborth-knnn-pure/releases/latest)

**Author:** Thomas Schulze  
**Release:** `v2.0.0` (December 2026)

Self-contained **zero-SAT, zero-internal-flag-algebra, zero-floating-point** verification bundle and standalone LaTeX preprint ([`paper/paper_knnn_pure.pdf`](paper/paper_knnn_pure.pdf) / [`paper/paper_knnn_pure.tex`](paper/paper_knnn_pure.tex)) upgrading `v1.0.1` with **six new zero-computer pure-mathematics breakthroughs** — led by an **unconditional, unrestricted, zero-computer proof breaking the $7/9$ barrier for the independent odd crossing number $\mathrm{iocr}(K_{n, n, n})$ over ALL arbitrary $\mathbb{Z}_2$ / generic immersed drawings** ($\liminf \mathrm{iocr}/A \ge 389/500 = 0.778000 > 7/9$, with explicit finite-$n$ bound $\mathrm{iocr}(K_{n,n,n})/A(n,n,n) \ge 389/500 - 11/(3(n-1))$ for every $n \ge 4$) and a **zero-computer good-drawing crossing number lower bound beyond $0.7907425$** ($\liminf \mathrm{cr}/A \ge 427{,}001/540{,}000$) — while preserving all `v1.0.1` exact-rational Bernstein/Goodman-Complement and $\mathbb{F}_2$ Wu--Tutte results intact.

> [!NOTE]
> **Subsequent Program Updates (2026-12-22):** The archived `v2.0.0` PDF, verifier bundle, and Zenodo record (`10.5281/zenodo.24777722`) remain unchanged. Subsequent `[2-ref]` zero-flag-algebra-SDP follow-ups (where `[2-ref]` denotes independent automated AI referee audits, strictly distinct from independent human peer review, which remains pending) substantially strengthen these bounds:
> - **Computer-free, zero-Zarankiewicz-input good-drawing $\mathrm{cr}$ / $\overline{\mathrm{cr}}$ (not $\mathrm{iocr}$):** balanced $\mathrm{cr}(K_{2r_0,2r_0,2r_0}) > 0.92796835\,H - O(r_0^3)$ and zero-error finite $\mathrm{cr}(K_{2r_0,2r_0,2r_0}) > 0.9163129\,H$ for every $r_0 \ge 2$.
> - **Exact-rational computer-certified good-drawing $\mathrm{cr}$ / $\overline{\mathrm{cr}}$ (zero flag-algebra SDP; conditional on open even–even Zarankiewicz `(EZ)` and stated manifest):** balanced $\liminf \mathrm{cr}/H > 0.93428980$ and uniform all-aspect-ratio & all-8-parity $\liminf \mathrm{cr}/H > 0.934051208133489438$ (with zero-error finite all-even bound).
> - **Exact-rational computer-certified arbitrary-drawing $\mathrm{iocr}$ (zero flag-algebra SDP, no goodness assumption):** zero-Zarankiewicz uniform all-aspect-ratio & all-8-parity $\liminf \mathrm{iocr}/H \ge 0.929741$, and balanced $\liminf \mathrm{iocr}/H > 0.93004265$ (uniform all-aspect $\liminf \mathrm{iocr}/H \ge 0.930038$) conditional on external unpublished `(CP)` (explicitly noting that `(CP)` over all $3 \le q \le s \le p$ with uniform $O((q+s+p)^3)$ error logically implies asymptotic $\mathrm{iocr}$ Zarankiewicz and exact `(EZ)` via twin-cloning).
>
> See the [Research Program Hub](https://github.com/schulzee/harborth-research) for current status.

---

## Headline Results (`v2.0.0` Zero-Computer Pure-Math Breakthroughs + `v1.0.1` Foundations)

Throughout the finite-$n$ and asymptotic zero-computer bounds below, let $A(n, n, n) := \frac{9}{16} n^4$ denote the leading-term Harborth benchmark (which agrees with Harborth's conjectured value $H(n, n, n) = \frac{9}{16} n^4 + O(n^3)$ up to $O(n^{-1})$ in all ratios). All six `v2.0.0` theorems use **zero computers, zero SAT solvers, zero flag-algebra SDPs, and zero unproved ordinary Zarankiewicz conjecture** (their asymptotic $K_{n,n,n}$ crossing-number corollaries depend solely on Schaefer and Štefankovič, 2026, `arXiv:2611.21516v1`, Lemma 3.1 / Corollary 3.1 / Theorem 2).

### Part I: New `v2.0.0` Zero-Computer Pure-Mathematics Breakthroughs (Sections 6--11)

| Section | Regime & Scope | Method (100% Zero-Computer Pure Math) | Exact Lower Bound | Decimal | Companion Pure-Stdlib Verifier |
|---|---|---|---|---:|---|
| **Sec. 11** | **ALL arbitrary $\mathbb{Z}_2$ drawings** ($\mathrm{iocr}$, **no variance/regularity restriction**, $\forall n \ge 4$ even & odd) | Two-Orientation Fubini Identities on $\Delta_7$, Exact Variance-Refined Four-Cut Inequality, & $3 + 21$ Elementary Rational SOS Terms (`0/330` neg. monomials on both branches) | $\mathrm{iocr}/A \ge \mathbf{\frac{389}{500}} - \frac{11}{3(n-1)}$ ($\liminf \ge \mathbf{389/500}$, explicit $> 7/9$ for all $n \ge 16{,}502$) | **`0.778000`** ($> 7/9$) | `verifiers/verify_klmn_unconditional_iocr_seven_ninths_pure.py` |
| **Sec. 8** | **ALL good drawings** ($\mathrm{cr}$, no adjacent crossings) | Universal Block-Superadditivity + Exact Finite-$r$ Ham-Sandwich Isotonic Cyclic Theorem ($c = 39/100$; optimal root $c^* \approx 0.389895$) | $\liminf \mathrm{cr}/A \ge \mathbf{\frac{427{,}001}{540{,}000}}$ (exact root $\approx 0.79074259$) | **`0.7907425+`** ($> 7/9$) | `verifiers/verify_klmn_block_superadditivity_isotonic_pure.py` |
| **Sec. 10** | **Low-variance / asymptotically degree-regular $\mathbb{Z}_2$ drawings** ($\limsup \Sigma_D \le 1/150$) | Exact Cyclic Interleaving Rank, $4 \times 2r$ Column-Pairing, & Cubic Pairing-Dispersion | $\liminf \mathrm{iocr}/A \ge \mathbf{\frac{109{,}464{,}343}{140{,}625{,}000}} > \frac{973}{1250}$ (when $\Sigma_D \to 0$) | **`0.7784131`** ($> 7/9$) | `verifiers/verify_klmn_exact_cyclic_rank_pairing_dispersion_pure.py` |
| **Sec. 9** | **ALL arbitrary $\mathbb{Z}_2$ drawings** ($\mathrm{iocr}$) | 6-Line Universal Four-Cut Matrix Inequality, 3-Line $K_{2,2,2}$ Elimination ($\mathrm{iocr}/A \ge \frac{4}{5} - \frac{4}{15}p_{000} + \frac{4}{45}p_{002} - \frac{20}{9n}$), & Degree-4 Factorization | $\liminf \mathrm{iocr}/A \ge \mathbf{\frac{10{,}539{,}742{,}876{,}906}{13{,}578{,}942{,}512{,}859}}$ | `0.7761828+` | `verifiers/verify_klmn_four_cut_k222_iocr_pure.py` |
| **Sec. 8** | **ALL arbitrary $\mathbb{Z}_2$ drawings** ($\mathrm{iocr}$) | One-Sided Pair-Coalescing + 10-Equation $K_{2,2,2}$ Parity System (Rank 9, 6-Type Pareto Frontier, 2-Block Rigidity) | $\liminf \mathrm{iocr}/A \ge \mathbf{\frac{15 - \sqrt{33}}{12}}$ | `0.7712864+` | `verifiers/verify_klmn_block_superadditivity_isotonic_pure.py` |
| **Sec. 7** | **Good drawings** ($\mathrm{cr}$) & **ALL drawings** ($\mathrm{iocr}$) | 3-Line $K_{1,2,2}$ Pyramid Parity, 6-Line Pair-Coalescing Hankel Rank, & Exact Decoupled $(s,d)$ Antipodal Identity | $\liminf \mathrm{cr}/A \ge \mathbf{\frac{27 - \sqrt{165}}{18}}$; $\liminf \mathrm{iocr}/A \ge \mathbf{\frac{16}{21}}$ | `0.7863759+` / `0.7619047+` | `verifiers/verify_klmn_universal_pair_coalescing_pure.py` |
| **Sec. 6** | **Even well-interleaved $K_{2r_1, 2r_2, 2r_3}$** & **odd alternating $K_{2r+1, 2r+1, 2r+1}$** | 3-Axis Local Interleaving Hankel Operator, 2-Block Kronecker Factorization, Tropical Alternating Full-Rank Theorem, & Coupled 3-Axis Space $S_{\mathrm{3\text{-}axis}}(2r,2r,2r)$ | $\mathrm{iocr}(D) \ge H(l, m, n)$ (**exact zero deficit**); $\dim S_{\mathrm{3\text{-}axis}} = H - 3(2r-2)(2r-1)$ | **`1.000000`** (exact) | `verifiers/verify_klmn_local_interleaving_pure.py` |

### Part II: Preserved `v1.0.1` Exact-Rational & $\mathbb{F}_2$ Foundations (Sections 2--5)

All four exact-rational 2D Bernstein / 4D slab bounds (Theorem 1.1), the Phantom-Marginal $7/9$ structural barrier and $3$-line Goodman-Complement triangle theorem (Theorem 1.2), and the exact $\mathbb{F}_2$ Wu--Tutte parity results on $K_{3,3,1}$, $K_{3,4,1}$, and $K_{2,2,2}$ (Theorem 1.3) remain preserved intact in Sections 2--5 and verified by the untouched `v1.0.1` verifier `verifiers/verify_r8_k331_past_7_9.py`:

| # | Regime (`v1.0.1` Theorem 1.1) | External Input | Certified Asymptotic Bound | Decimal | Leaves | Min. Margin |
|---:|---|---|---|---:|---:|---:|
| 1 | Arbitrary drawings $\liminf \mathrm{iocr}(K_{n,n,n})/A$ | Schaefer--Štefankovič (2026, Thm. 2) | $> \mathbf{387/500}$ | `0.774000` | `2,377` | `0.000000767` |
| 2 | Good drawings $\liminf \mathrm{cr}(K_{n,n,n})/A$ | $\mathrm{cr}(K_{n, 2n}) \ge Z(n, 2n) - o(n^4)$ for good drawings (follows from `[SS26]` Thm. 2 or Lem. 3.1 + Cor. 3.1) | $> \mathbf{1549/2000}$ | `0.774500` | `2,073` | `0.000000133` |
| 3 | Good drawings $\liminf \mathrm{cr}(K_{n,n,n})/A$ | Balogh--Layman--Lidický--Pfender--Salazar--Spiro--Volec `0.96936` (`arXiv:2610.25204v1`, Thm. 4; independent of `[SS26]`, external flag algebra) | $> \mathbf{151/200}$ | `0.755000` | `2,049` | `0.000000079` |
| 4 | Good drawings $\liminf \mathrm{cr}(K_{n,n,n})/A$ | **Zero flag algebras; without assuming Zarankiewicz as a black box** (self-contained Lemma 2.5(c), mod `[SS26]` Lem. 3.1 + Cor. 3.1) | $> \mathbf{1481/2000}$ | `0.740500` | `1,230` | `0.000000346` |

---

## Reproducing All 7 Verification Suites in One Command

Requirements: **Python 3.10+ standard library only** (all verifier mathematical arithmetic uses exact integers, fractions, and finite fields; no float literals or float conversions occur in the verifier source; zero SAT solvers, zero `numpy`/`scipy`, zero `assert` statements, zero division operators `/` or `//` in all six new `v2.0.0` verifiers, zero temporary files).

```bash
python3 -B -O -W error run_all_knnn_pure.py
```

This strictly verifies the `SHA256SUMS` integrity manifest (exact 12-file hashed inventory, non-empty, zero duplicates, rejecting any non-`.git` file/directory symlinks or stray physical files in the bundle tree) and runs all **7/7** pure-stdlib verifiers under `python3 -B -O -W error`, checking exit code `0`, byte-empty `stderr`, and exact anchored completion banners (typical total runtime: ~2 minutes: ~12 seconds for all six `v2.0.0` verifiers + ~1.5 minutes for the `v1.0.1` 2D Bernstein suite).

---

## Repository Structure

```text
harborth-knnn-pure/
├── paper/
│   ├── paper_knnn_pure.tex                                         # Self-contained LaTeX manuscript
│   └── paper_knnn_pure.pdf                                         # Compiled zero-warning PDF manuscript
├── verifiers/
│   ├── verify_klmn_local_interleaving_pure.py                      # Sec. 6: Local Interleaving Hankel & 3-Axis Space
│   ├── verify_klmn_universal_pair_coalescing_pure.py               # Sec. 7: K_{1,2,2} Pyramid, Coalescing, cr > 0.7863759
│   ├── verify_klmn_block_superadditivity_isotonic_pure.py          # Sec. 8: Block-Superadditivity, cr > 0.7907425, K_{2,2,2}
│   ├── verify_klmn_four_cut_k222_iocr_pure.py                      # Sec. 9: Four-Cut Matrix Inequality & iocr > 0.7761828
│   ├── verify_klmn_exact_cyclic_rank_pairing_dispersion_pure.py    # Sec. 10: Exact Cyclic Rank & Low-Var iocr > 973/1250
│   ├── verify_klmn_unconditional_iocr_seven_ninths_pure.py         # Sec. 11: Unconditional iocr >= 389/500 = 0.778000 > 7/9
│   └── verify_r8_k331_past_7_9.py                                  # Sec. 2-5: v1.0.1 Exact F_2, Phantom/GC, & Quadruple Certs
├── run_all_knnn_pure.py                                            # Fail-closed master runner (SHA256 + symlink + 7/7 banners)
├── CITATION.cff                                                    # Citation metadata (v2.0.0)
├── SHA256SUMS                                                      # SHA-256 manifest for all 12 other physical files
└── README.md
```

---

## Scope, Dependencies, & AI-Assistance Disclosure

- **External dependencies:** Every algebraic, combinatorial, matrix, and SOS structural theorem in Sections 6--11 (local Hankel rank bounds, 2-block Kronecker factorization, tropical alternating non-singularity, $S_{\mathrm{3\text{-}axis}}$ dimension, pair-coalescing, block-superadditivity, Ham-Sandwich isotonic inequality, 10-equation $K_{2,2,2}$ parity system, Four-Cut matrix inequality, exact cyclic rank, $4 \times 2r$ column-pairing, pairing-dispersion, Fubini identities, variance-refined four-cut inequality, and the $3 + 21$ exact rational SOS identities on $\Delta_7$) is **100% unconditional pure mathematics**. The crossing-number corollaries for $K_{n,n,n}$ in Sections 6--11 rely on Schaefer and Štefankovič (2026, `arXiv:2611.21516v1`, Lemma 3.1, Corollary 3.1, and Theorem 2: $\mathrm{iocr}(K_{a,b}) \ge Z(a,b)$). In Sections 2--5 (`v1.0.1`), Theorem 1.1(1)--(2) and (4) use `arXiv:2611.21516v1` as detailed in Remark 1.5, Theorem 1.1(3) bypasses `arXiv:2611.21516v1` using Balogh et al. (2026, `arXiv:2610.25204v1`, Theorem 4), and Theorems 1.2--1.3 are unconditional.
- **Normalization note:** In Sections 6--11, $A(n,n,n) := \frac{9}{16} n^4$ denotes the leading-term Harborth normalization so that finite-$n$ lower bounds such as $\mathrm{iocr}(K_{n,n,n})/A(n,n,n) \ge 389/500 - 11/(3(n-1))$ ($n \ge 4$) are exact without suppressed $O(n^{-1})$ denominators; asymptotically $H(n,n,n)/A(n,n,n) \to 1$.
- **Role of the 6 new verifiers vs. pure-math proofs:** The proofs in Sections 6--11 are complete, self-contained, human-readable zero-computer proofs (in particular, the $3 + 21$ rational SOS identities in Section 11 are explicit algebraic polynomial identities). The six new Python scripts provide exact-arithmetic (`int`/`Fraction`/$\mathbb{F}_{2^{16}}$) verification of those exact algebraic identities, rational constants, finite-instance checks, and targeted negative-control tests; `verify_r8_k331_past_7_9.py` formally certifies the exact-rational 2D Bernstein / 4D slab covers and $\mathbb{F}_2$ enumerations of Sections 2--5.
- **Origin & referee status:** This manuscript and its accompanying verification suite were developed with AI assistance and independently checked by automated referees; **no human mathematician has refereed this manuscript yet**. Independent human inspection of both the proofs and the exact rational verification suite is warmly encouraged.
