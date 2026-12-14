# Pure-Algebraic and Exact-Rational Lower Bounds for Harborth's Conjecture on $K_{n, n, n}$ (`harborth-knnn-pure`)

**Author:** Thomas Schulze  
**Release:** `v1.0.1` (December 2026)

Self-contained zero-SAT, zero-internal-flag-algebra, zero-floating-point verification bundle and standalone LaTeX preprint ([`paper/paper_knnn_pure.pdf`](paper/paper_knnn_pure.pdf) / [`paper/paper_knnn_pure.tex`](paper/paper_knnn_pure.tex)) establishing exact-rational asymptotic lower bounds for the independent odd crossing number $\mathrm{iocr}(K_{n, n, n})$ and ordinary crossing number $\mathrm{cr}(K_{n, n, n})$, proving the $7/9$ Phantom-Marginal structural barrier and $3$-line Goodman-Complement triangle theorem, and certifying exact $\mathbb{F}_2$ Wu--Tutte parity results on $K_{3, 3, 1}$, $K_{3, 4, 1}$, and $K_{2, 2, 2}$.

---

## Main Results

Let $A(n, n, n) = \frac{9}{16} n^4 + O(n^3)$ denote Harborth's asymptotic benchmark for the balanced complete tripartite graph $K_{n, n, n}$.

> **Theorem 1.1 (Quadruple Exact-Rational Asymptotic Lower Bounds for $K_{n, n, n}$).**  
> Using zero SAT solvers, zero internal flag algebras, and $100\%$ exact integer/rational (`int`/`Fraction`) 2D Bernstein and 4D breakpoint-slab certification (zero IEEE-754 floating-point values created at runtime):
>
> | # | Regime | External Input | Certified Asymptotic Bound | Decimal | Leaves | Min. Margin |
> |---:|---|---|---|---:|---:|---:|
> | 1 | Arbitrary drawings $\liminf \mathrm{iocr}(K_{n,n,n})/A$ | Schaefer--Štefankovič (2026, Thm. 2) | $> \mathbf{387/500}$ | `0.774000` | `2,377` | `0.000000767` |
> | 2 | Good drawings $\liminf \mathrm{cr}(K_{n,n,n})/A$ | $\mathrm{cr}(K_{n, 2n}) \ge Z(n, 2n) - o(n^4)$ for good drawings (follows from `[SS]` Thm. 2 since $\mathrm{cr} \ge \mathrm{iocr}$, and from `[SS]` Lem. 3.1 + Cor. 3.1 via Lem. 2.5(c) at $l = 0$) | $> \mathbf{1549/2000}$ | `0.774500` | `2,073` | `0.000000133` |
> | 3 | Good drawings $\liminf \mathrm{cr}(K_{n,n,n})/A$ | Balogh--Layman--Lidický--Pfender--Salazar--Spiro--Volec `0.96936` (`arXiv:2610.25204v1`, Thm. 4 + $K_{n,2n}$ averaging; independent of `[SS]`, external flag algebra) | $> \mathbf{151/200}$ | `0.755000` | `2,049` | `0.000000079` |
> | 4 | Good drawings $\liminf \mathrm{cr}(K_{n,n,n})/A$ | **Zero flag algebras; without assuming Zarankiewicz as a black box** (self-contained Lemma 2.5(c), mod `[SS]` Lemma 3.1 & Cor. 3.1) | $> \mathbf{1481/2000}$ | `0.740500` | `1,230` | `0.000000346` |
>
> *Dependency note (Remark 1.5):* Modulo Schaefer--Štefankovič (`[SS]`, `arXiv:2611.21516v1`), Regime (2) ($> 1549/2000$) holds for all good drawings and strictly dominates Regimes (3) and (4), which are retained as alternative routes using different external inputs.

> **Theorem 1.2 (Phantom-Marginal $7/9$ Structural Barrier & $3$-Line Goodman-Complement Triangle Theorem).**  
> 1. The $2$-point Phantom marginal distribution $\nu_p$ (mass $2p$ at $(1/2, 1/2)$, mass $1 - 2p$ at $(0, 0)$) satisfies $\mathbb{E}[\phi] = 0$ and $\mathbb{E}[\min(xy, p)] = p/2$ for all $p \in [1/4, 1/2]$, locking $m_{\min} \equiv 2$ and capping the decoupled single-side $\min(r_f r_g, p)$ triangle relaxation of our master local inequality (combining Lemmas 2.3(a), 2.4, and 2.5) at $7/9$ ($\mathrm{iocr}$ and $+\mathrm{Zar}$), $42601/56250 \approx 0.757351$ (Balogh et al.), and $2805656039041/3781926000000 \approx 0.741859$ (zero-flag polynomial averaging).
> 2. Using three independent auxiliary coin events $E_A, E_B, E_C$ and the $1$-line AM--GM corner linearization $U_A U_B + U_A U_C + U_B U_C - U_A U_B U_C \le (S_{\max}/3 - S_{\max}^2/27) S$ with $S \le S_{\max} = \mathrm{clamp}_{[0,3]}(3 - 2(p_1 + p_2 + p_3) + 3\bar{\mu})$ (valid for **all** arbitrary asymmetric $6$-tuples), the Goodman-Complement bound lifts Phantom $m$ from $2 \to 4268794/1953125 > 2.185622$ at $p = 52/125$ (and $2 \to 59/27 > 2.185185$ at $p = 5/12$) while staying exact on rank-$1$ cliques.

> **Theorem 1.3 (Exact $\mathbb{F}_2$ Wu--Tutte Structure on $K_{3, 3, 1}$, $K_{3, 4, 1}$, and $K_{2, 2, 2}$).**  
> - Across all $4{,}608$ single-odd-crossing states of $K_{3, 3, 1}$ with arbitrary double-crossing flags $r_{AB} \in \lbrace 0, 1 \rbrace^8$, we prove $d_{AB} \ge 2$ (histogram $\lbrace 2: 2016,\; 3: 2304,\; 4: 288 \rbrace$) and non-star $\sum_{(I,J) \ne (I^*,J^*)} d_{AB}(I, J, c) \ge 4$ (histogram $\lbrace 4: 2304,\; 5: 2304 \rbrace$), completely invariant to double-crossing density $\rho$.
> - Among all $\binom{18}{3} = 816$ weight-$3$ $AB \times AB$ patterns of $K_{3, 3, 1}$, only the $6$ pairwise-crossing $3$-edge perfect matchings admit $d_{AB} = 0$ at the level of the Wu--Tutte $\mathbb{F}_2$ system, while all $24 + 24$ rank-$1$ clique patterns force $d_{AB} \ge 1$.
> - On $K_{3, 4, 1}$, all $108$ valid $c_{AB}(K_{3, 4}) = 2$ patterns force $d_{AB} \ge 4$ in every drawing (attained by an $\mathbb{F}_2$-admissible parity vector).
> - On $K_{2, 2, 2}$ ($8$ double-crossing states), the minimum of $\mathrm{iocr}_{\mathrm{mix}}$ over $\mathbb{F}_2$-admissible parity vectors is $4 \cdot \mathbf{1}[r_{AB} \oplus r_{AC} \oplus r_{BC} = 1]$ (with the lower bound $4$ holding in every drawing by Lemma 2.2(a)(iii)), so coboundary assignments $r_{AB} = \alpha \oplus \beta$, $r_{AC} = \alpha \oplus \gamma$, $r_{BC} = \beta \oplus \gamma$ evade $K_{2, 2, 2}$ parity; by contrast, Theorem 1.3(1) forces $\liminf_{n \to \infty} C_{d_{AB}} / (n^4 / 16) \ge 2/3$ at $p_1 = 1/4$ (where $C_{d_{AB}}$ counts odd-crossing independent pairs in $E_{AB} \times (E_{AC} \cup E_{BC})$).

**Honest scope note:** All four certified thresholds in Theorem 1.1 remain strictly below $7/9 = 0.777777\dots$ globally; Remark 1.4 in the paper documents the exact asymmetric $3$-graphon obstruction ($S_A = S_B \approx 0.645$ paired with Phantom $S_C = 2p \approx 0.832$ at $\bar{\mu} \approx 0.125$) facing $1$D $\bar{\mu}$-stratified decoupled relaxations.

---

## Reproducing All Certificates in One Command

Requirements: **Python 3.10+ standard library only** (`fractions`, `heapq`, `itertools`, `math`, `time`; zero IEEE-754 floats at runtime, zero SAT solvers, zero `numpy`/`scipy`, zero `assert` statements, zero temporary files).

```bash
python3 -B -O -W error run_all_knnn_pure.py
```

This strictly verifies the `SHA256SUMS` integrity manifest (exact 5-file bundle inventory, non-empty, zero duplicates) and runs the verbatim verifier under `python3 -B -O -W error` (typical runtime: ~1–2 minutes).

---

## Repository Structure

```text
harborth-knnn-pure/
├── paper/
│   ├── paper_knnn_pure.tex          # Self-contained LaTeX manuscript (19 pages)
│   └── paper_knnn_pure.pdf          # Compiled PDF manuscript
├── verifiers/
│   └── verify_r8_k331_past_7_9.py   # Exact int/Fraction & F_2 verifier (zero float, zero SAT)
├── run_all_knnn_pure.py             # Master runner: verifies SHA256SUMS and runs verifier
├── SHA256SUMS                       # SHA-256 manifest for all 5 other files in the bundle
└── README.md
```

---

## Theorem-to-Verifier Label Cross-Reference

The verifier [`verifiers/verify_r8_k331_past_7_9.py`](verifiers/verify_r8_k331_past_7_9.py) is preserved verbatim; the table below gives the exact one-to-one mapping between labels in [`paper/paper_knnn_pure.tex`](paper/paper_knnn_pure.tex) and the section headers printed by the script:

| Paper Reference | Verifier Section / Label | Content |
|---|---|---|
| Theorem 1.1 | Section 3 (`Theorem 4.20`) | Quadruple exact-rational bounds (`26` kernels, `778` 2D Bernstein certs, `62,575` sub-boxes) |
| Theorem 1.2 | Section 2 (`Theorem 4.19`) | Phantom-Marginal $7/9$ barrier & $3$-line Goodman-Complement theorem |
| Theorem 1.3 | Section 1 (`Theorem 4.18`) | $4{,}608$-state $K_{3,3,1}$, weight-$3$ classification, $K_{3,4,1}$ $d_{AB} \ge 4$, $K_{2,2,2}$ coboundary |
| Lemma 2.3(b) | `zc_m_box_exact` (`Lemma 4.15b`) | Degree-excess, Loomis--Whitney, and linear-excess bounds |
| Lemma 2.5(c) | `Thm 2.2` ($c = 361/1000$) | Self-contained zero-flag polynomial-method averaging |

---

## Scope, Dependencies, & AI-Assistance Disclosure

- **External dependencies:** Regime (1) depends on Schaefer and Štefankovič (2026, `arXiv:2611.21516v1`, Theorem 2). Regime (2) assumes $\mathrm{cr}(K_{n, 2n}) \ge Z(n, 2n) - o(n^4)$ for good drawings, which follows from `arXiv:2611.21516v1` Theorem 2 (since $\mathrm{cr} \ge \mathrm{iocr}$) and also from `arXiv:2611.21516v1` Lemma 3.1 and Corollary 3.1 via the $l = 0$ case of Lemma 2.5(c), Step 2; thus modulo `arXiv:2611.21516v1`, Regime (2) strictly dominates Regimes (3) and (4) (Remark 1.5). Regime (3) is independent of `arXiv:2611.21516v1` and uses the external flag-algebra bound `0.96936` of Balogh, Layman, Lidický, Pfender, Salazar, Spiro, and Volec (2026, `arXiv:2610.25204v1`, Theorem 4, transferred to $K_{n, 2n}$ via Lemma 2.5(b)). Regime (4) uses zero flag algebras and does not assume Zarankiewicz's conjecture as a black box, relying on `arXiv:2611.21516v1` Lemma 3.1 and Corollary 3.1 via Lemma 2.5(c) (whose inputs already imply the bipartite Zarankiewicz bound for good drawings at $l = 0$). Theorems 1.2 and 1.3 are unconditional.
- **Exact arithmetic only:** Every verification check uses exact Python `int`, `Fraction`, and $\mathbb{F}_2$ bitmask arithmetic with zero IEEE-754 floating-point values created at runtime and zero SAT solvers.
- **Origin & referee status:** This manuscript and its accompanying verification suite were developed with AI assistance and independently checked by an automated referee; **no human mathematician has refereed this manuscript yet**. Independent human inspection of both the paper and the exact rational verifier is warmly encouraged.
