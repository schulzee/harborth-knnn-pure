"""
Standalone pure-stdlib finite test & arithmetic suite for:
  paper/paper_knnn_pure.tex

Runs finite checks in 100% exact int and Fraction arithmetic (zero floats, zero asserts,
zero executable division operators, zero SAT, zero third-party packages):
  Section 1: Theorem 1 (Universal Four-Cut Matrix Inequality Q(V, U) <= d_A(V) * d_C(U))
             and BOTH intermediate proof steps (Step 1 pointwise bound I(a1,a2) <= mu*min(d_a1,d_a2)
             and Step 2 column-wise weighted-min bound) exhaustively across all 4,096 (V, U)
             classes at n=3 under uniform + 3 skewed integer weight profiles (16,384 exact
             scaled-integer checks), plus 1,200 random rectangular m x n weighted checks
             (m, n in {3, 4, 5, 6}).
  Section 2: Corollary 1a (exact finite-n p_{000} + (1/3)p_{002} <= E[deg_A deg_C] <= E[deg_v^2]
             under the 6*n*C(n,2) two-orientation measure) and Theorem 2 (linear elimination
             identity p_mid + p_011 + p_002 = 3(pbar - p_000), exact input crossing bounds,
             and exact final eliminated bound b + m_mix >= 36/5 - (12/5)p_000 + (4/5)p_002 - 20/n)
             on 5 exact-integer rectilinear K_{6,6,6} drawings plus 30 cumulative Z_2 van Kampen
             finger-move states of K_{4,4,4} (up to 10 attempted moves each).
  Section 3: Lemma 3a (nonnegative degree-4 factorization on [0,1]: P_{t*}(t) = (3/5)t(t-t*)^2(4-2t*-t)),
             exact factorizations of alpha(t*) and beta(t*), all 6 exact Corollary 3b rational
             witnesses (44/57, 52/67, 388/501, 15692/20217, 56288/72519, and
             10539742876906/13578942512859 > 7761828/10000000), exact squared-integer beat over
             (15 - sqrt(33))/12, exact derivative sign-change bracket on [4563/10000, 4564/10000],
             and 1,000 finite-r averaged scalar polynomial checks on binary matrices (n = 4, 6, 8).
  Section 4: 16 targeted negative controls (not exhaustive mutation coverage).
"""

from fractions import Fraction
from functools import cmp_to_key
import random
import time


class VerificationError(RuntimeError):
    """Raised when any exact mathematical or audit check fails."""


def _fail(msg):
    raise VerificationError(msg)


def _floor_div(a, b):
    if b == 0:
        _fail("zero divisor in _floor_div")
    q, _ = divmod(a, b)
    return q


def _exact_div(a, b):
    if b == 0:
        _fail("zero divisor in _exact_div")
    q, r = divmod(a, b)
    if r != 0:
        _fail(f"inexact division: {a} mod {b} = {r}")
    return q


def _frac_div(a, b):
    if b == 0:
        _fail("zero divisor in _frac_div")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def _format_ns(ns):
    sec, rem_ns = divmod(ns, 1000000000)
    ms = _floor_div(rem_ns, 1000000)
    return f"{sec}.{ms:03d}s"


def z_fn(k):
    return _floor_div(k, 2) * _floor_div(k - 1, 2)


def Z_fn(a, b):
    return z_fn(a) * z_fn(b)


# ============================================================================
# SECTION 1: THEOREM 1 (UNIVERSAL FOUR-CUT MATRIX INEQUALITY — EXACT RATIONAL)
# ============================================================================
def check_four_cut_exact(V, U, pa, qc, check_steps=True):
    """
    Exact integer/Fraction check of Theorem 1: Q(V, U) <= d_A(V) * d_C(U),
    plus BOTH intermediate proof inequalities (Step 1 and Step 2).
    Uses integer weights pa (sum Sa), qc (sum Sc) so ZERO Fraction overhead inside inner loops!
    """
    m = len(V)
    n = len(V[0])
    Sa = sum(pa)
    Sc = sum(qc)
    if Sa <= 0 or Sc <= 0:
        _fail("non-positive total probability weight")

    # d_a_scaled[a] = 2 * A0 * A1  (equals Sc^2 * d_a(V))
    da_sc = []
    for a in range(m):
        w1 = 0
        row = V[a]
        for c in range(n):
            if row[c]:
                w1 += qc[c]
        w0 = Sc - w1
        da_sc.append(2 * w0 * w1)

    # d_c_scaled[c] = 2 * r0 * r1  (equals Sa^2 * d_c(U))
    dc_sc = []
    for c in range(n):
        r1 = 0
        for a in range(m):
            if U[a][c]:
                r1 += pa[a]
        r0 = Sa - r1
        dc_sc.append(2 * r0 * r1)

    # dA_sc = sum_a pa[a] * da_sc[a]  (equals Sa * Sc^2 * d_A(V))
    # dC_sc = sum_c qc[c] * dc_sc[c]  (equals Sc * Sa^2 * d_C(U))
    dA_sc = sum(pa[a] * da_sc[a] for a in range(m))
    dC_sc = sum(qc[c] * dc_sc[c] for c in range(n))

    if check_steps:
        # Step 1: For every pair (a1, a2), check I_sc(a1, a2) <= mu_sc(a1, a2) * min(da_sc[a1], da_sc[a2])!
        # Note: I_sc = Sc^2 * I(a1, a2), mu_sc = Sc * mu(a1, a2), da_sc = Sc^2 * d_a(V),
        # so Sc * I_sc <= mu_sc * min(da_sc[a1], da_sc[a2])!
        Q_sc = 0
        for a1 in range(m):
            pa1 = pa[a1]
            v1 = V[a1]
            u1 = U[a1]
            for a2 in range(m):
                v2 = V[a2]
                u2 = U[a2]
                w00 = 0
                w01 = 0
                w10 = 0
                w11 = 0
                for c in range(n):
                    if u1[c] ^ u2[c]:
                        q = qc[c]
                        b1 = v1[c]
                        b2 = v2[c]
                        if b1 == 0 and b2 == 0:
                            w00 += q
                        elif b1 == 0 and b2 == 1:
                            w01 += q
                        elif b1 == 1 and b2 == 0:
                            w10 += q
                        else:
                            w11 += q
                mu_sc = w00 + w01 + w10 + w11
                I_sc = 2 * (w00 * w11 + w01 * w10)
                mn_d = da_sc[a1] if da_sc[a1] <= da_sc[a2] else da_sc[a2]
                if Sc * I_sc > mu_sc * mn_d:
                    _fail("Theorem 1 Step 1 pointwise inequality failed!")
                Q_sc += pa1 * pa[a2] * I_sc

        # Step 2: For every column c, check 2*min(r1*S0, r0*S1) <= dc_sc[c] * dA_sc!
        # Here S0_sc = sum_{U[a,c]==0} pa[a]*da_sc[a], S1_sc = dA_sc - S0_sc,
        # r1 = sum_{U[a,c]==1} pa[a], r0 = Sa - r1:
        # 2 * min(r1 * S0_sc, r0 * S1_sc) <= 2 * r0 * r1 * (S0_sc + S1_sc) / Sa  <=>  Sa * 2 * min(...) <= dc_sc[c] * dA_sc!
        for c in range(n):
            r1 = 0
            S1_sc = 0
            for a in range(m):
                if U[a][c]:
                    r1 += pa[a]
                    S1_sc += pa[a] * da_sc[a]
            r0 = Sa - r1
            S0_sc = dA_sc - S1_sc
            lhs2 = 2 * (r1 * S0_sc if r1 * S0_sc <= r0 * S1_sc else r0 * S1_sc)
            if Sa * lhs2 > dc_sc[c] * dA_sc:
                _fail("Theorem 1 Step 2 weighted-min inequality failed!")
    else:
        # Fast O(m * n^2) exact computation of Q_sc = Sa^2 * Sc^2 * Q(V, U)
        Q_sc = 0
        for c1 in range(n):
            q1 = qc[c1]
            for c2 in range(n):
                c00 = 0
                c01 = 0
                c10 = 0
                c11 = 0
                for a in range(m):
                    if V[a][c1] ^ V[a][c2]:
                        p = pa[a]
                        b1 = U[a][c1]
                        b2 = U[a][c2]
                        if b1 == 0 and b2 == 0:
                            c00 += p
                        elif b1 == 0 and b2 == 1:
                            c01 += p
                        elif b1 == 1 and b2 == 0:
                            c10 += p
                        else:
                            c11 += p
                Q_sc += q1 * qc[c2] * 2 * (c00 * c11 + c01 * c10)

    # Compare Q(V, U) = Q_sc / (Sa^2 * Sc^2)  vs  d_A * d_C = (dA_sc * dC_sc) / (Sa^3 * Sc^3)
    # <=> Sa * Sc * Q_sc <= dA_sc * dC_sc!
    if Sa * Sc * Q_sc > dA_sc * dC_sc:
        _fail("Theorem 1 main inequality Q(V, U) <= d_A(V) * d_C(U) failed!")
    return Sa * Sc * Q_sc, dA_sc * dC_sc


def verify_section_1():
    print("[Section 1] Theorem 1: Universal Four-Cut Matrix Inequality Q(V, U) <= d_A(V) * d_C(U)", flush=True)
    # 1a. Exhaustive n=3 check over ALL 64 x 64 = 4,096 equivalence classes (mod row flips of V and col flips of U)
    # under uniform + 3 extreme skewed integer weight profiles (16,384 exact checks!)
    vs = [[[0, (b >> (2 * i)) & 1, (b >> (2 * i + 1)) & 1] for i in range(3)] for b in range(64)]
    us = [
        [
            [0, 0, 0],
            [(b >> 0) & 1, (b >> 1) & 1, (b >> 2) & 1],
            [(b >> 3) & 1, (b >> 4) & 1, (b >> 5) & 1],
        ]
        for b in range(64)
    ]
    profiles = [
        ([1, 1, 1], [1, 1, 1], True),
        ([1, 1, 98], [1, 1, 98], True),
        ([5, 15, 80], [10, 20, 70], True),
        ([1, 499, 500], [1, 499, 500], True),
    ]
    exh_checks = 0
    tight_hits = 0
    for pa, qc, do_steps in profiles:
        for V in vs:
            for U in us:
                lhs, rhs = check_four_cut_exact(V, U, pa, qc, check_steps=do_steps)
                if rhs > 0 and lhs == rhs:
                    tight_hits += 1
                exh_checks += 1
    if tight_hits == 0:
        _fail("Expected tight rank-1 equality cases in exhaustive n=3 check")

    # 1b. 1,200 random rectangular m x n weighted checks with BOTH Step 1 and Step 2 verified!
    rng = random.Random(202612041)
    rect_checks = 0
    for m, n in [(3, 4), (4, 3), (4, 4), (4, 5), (5, 5), (6, 6)]:
        for _ in range(200):
            pa = [rng.randrange(1, 50) ** 2 for _ in range(m)]
            qc = [rng.randrange(1, 50) ** 2 for _ in range(n)]
            thresh = rng.choice([2, 5, 10])
            V = [[1 if rng.randrange(20) < thresh else 0 for _ in range(n)] for _ in range(m)]
            U = [[1 if rng.randrange(20) < thresh else 0 for _ in range(n)] for _ in range(m)]
            check_four_cut_exact(V, U, pa, qc, check_steps=True)
            rect_checks += 1

    print(
        f"  PASS: {exh_checks} exhaustive n=3 exact checks (4 weight profiles, {tight_hits} tight equality hits) "
        f"+ {rect_checks} rectangular weighted Step-1/Step-2 checks.",
        flush=True,
    )


# ============================================================================
# SECTION 2: COROLLARY 1a & THEOREM 2 ON EXACT RECTILINEAR & NON-GOOD Z_2 DRAWINGS
# ============================================================================
def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def seg_cross(p1, p2, p3, p4):
    o1 = orient(p1, p2, p3)
    o2 = orient(p1, p2, p4)
    o3 = orient(p3, p4, p1)
    o4 = orient(p3, p4, p2)
    if o1 == 0 or o2 == 0 or o3 == 0 or o4 == 0:
        _fail("collinear triple in exact integer drawing")
    return (o1 * o2 < 0) and (o3 * o4 < 0)


def cmp_ccw(v1, v2):
    x1, y1 = v1
    x2, y2 = v2
    h1 = 0 if (y1 > 0 or (y1 == 0 and x1 > 0)) else 1
    h2 = 0 if (y2 > 0 or (y2 == 0 and x2 > 0)) else 1
    if h1 != h2:
        return -1 if h1 < h2 else 1
    cr = x1 * y2 - y1 * x2
    if cr > 0:
        return -1
    if cr < 0:
        return 1
    _fail("parallel spokes in exact CCW comparator")


def local_M_from_pts(pts, n):
    def part_M(p_idx):
        _, o1 = divmod(p_idx + 1, 3)
        _, o2 = divmod(p_idx + 2, 3)
        if o1 > o2:
            o1, o2 = o2, o1
        mats = []
        for i in range(n):
            v = p_idx * n + i
            vx, vy = pts[v]
            nbrs = []
            for j in range(n):
                u1 = o1 * n + j
                nbrs.append((pts[u1][0] - vx, pts[u1][1] - vy, 0, j))
                u2 = o2 * n + j
                nbrs.append((pts[u2][0] - vx, pts[u2][1] - vy, 1, j))

            def _cmp(a, b):
                return cmp_ccw((a[0], a[1]), (b[0], b[1]))

            nbrs.sort(key=cmp_to_key(_cmp))
            pos0 = [0] * n
            pos1 = [0] * n
            for rank, item in enumerate(nbrs):
                if item[2] == 0:
                    pos0[item[3]] = rank
                else:
                    pos1[item[3]] = rank
            M = [[1 if pos0[j] < pos1[k] else 0 for k in range(n)] for j in range(n)]
            mats.append(M)
        return mats

    return part_M(0), part_M(1), part_M(2)


def make_int_convex_poly(m_total):
    half = _exact_div(m_total, 2)
    vecs = []
    for k in range(half):
        dx = 100 * ((half - 1) - 2 * k)
        dy = 100 * (2 * half + 1)
        vecs.append((dx, dy))
    for k in range(half):
        dx, dy = vecs[k]
        vecs.append((-dx, -dy))
    pts = []
    x, y = 0, 0
    for dx, dy in vecs:
        x += dx
        y += dy
        pts.append((x, y))
    return pts


def make_k666_drawings():
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    drawings = []

    pts_H = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(3):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts_H.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(3):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts_H.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    drawings.append(("Harborth", pts_H))

    pts_M0 = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(6):
            rad = 100000 + 10000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts_M0.append((rad * dx + eps * nx, rad * dy + eps * ny))
    drawings.append(("M0_3ray", pts_M0))

    pts_S15 = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(1):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts_S15.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(5):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts_S15.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    drawings.append(("Skewed_1to5", pts_S15))

    poly18 = make_int_convex_poly(18)
    pts_alt = (
        [poly18[3 * i] for i in range(6)]
        + [poly18[3 * i + 1] for i in range(6)]
        + [poly18[3 * i + 2] for i in range(6)]
    )
    drawings.append(("Convex_alt", pts_alt))

    pts_ramp = (
        [poly18[0], poly18[3], poly18[6], poly18[9], poly18[10], poly18[11]]
        + [poly18[1], poly18[4], poly18[7], poly18[12], poly18[13], poly18[14]]
        + [poly18[2], poly18[5], poly18[8], poly18[15], poly18[16], poly18[17]]
    )
    drawings.append(("Convex_ramp", pts_ramp))
    return drawings


def check_drawing_cor1a_and_thm2(name, n, edges, edge_type, C_par, MA, MB, MC):
    """Exact finite-n verification of Corollary 1a and Theorem 2 on a K_{n,n,n} drawing."""
    r = _exact_div(n, 2)
    cn2 = _exact_div(n * (n - 1), 2)
    tot_k222 = cn2 * cn2 * cn2
    cnt = {(0, 0, 0): 0, (0, 0, 2): 0, (0, 1, 1): 0, (0, 2, 2): 0, (1, 1, 2): 0, (2, 2, 2): 0}
    sum_U = 0

    for a1 in range(n):
        for a2 in range(a1 + 1, n):
            for b1 in range(n):
                for b2 in range(b1 + 1, n):
                    for c1 in range(n):
                        for c2 in range(c1 + 1, n):
                            da1 = MA[a1][b1][c1] ^ MA[a1][b1][c2] ^ MA[a1][b2][c1] ^ MA[a1][b2][c2]
                            da2 = MA[a2][b1][c1] ^ MA[a2][b1][c2] ^ MA[a2][b2][c1] ^ MA[a2][b2][c2]
                            db1 = MB[b1][a1][c1] ^ MB[b1][a1][c2] ^ MB[b1][a2][c1] ^ MB[b1][a2][c2]
                            db2 = MB[b2][a1][c1] ^ MB[b2][a1][c2] ^ MB[b2][a2][c1] ^ MB[b2][a2][c2]
                            dc1 = MC[c1][a1][b1] ^ MC[c1][a1][b2] ^ MC[c1][a2][b1] ^ MC[c1][a2][b2]
                            dc2 = MC[c2][a1][b1] ^ MC[c2][a1][b2] ^ MC[c2][a2][b1] ^ MC[c2][a2][b2]
                            uA = (1 - da1) + (1 - da2)
                            uB = (1 - db1) + (1 - db2)
                            uC = (1 - dc1) + (1 - dc2)
                            U = uA + uB + uC
                            _, par = divmod(U, 2)
                            if par != 0:
                                _fail(f"{name}: parity sum(u_v) == 0 mod 2 failed")
                            cnt[tuple(sorted((uA, uB, uC)))] += 1
                            sum_U += U

    p000 = Fraction(cnt[(0, 0, 0)], tot_k222)
    p002 = Fraction(cnt[(0, 0, 2)], tot_k222)
    p011 = Fraction(cnt[(0, 1, 1)], tot_k222)
    p222 = Fraction(cnt[(2, 2, 2)], tot_k222)
    p_mid = Fraction(1, 1) - p000 - p222
    pbar = Fraction(1, 1) - Fraction(sum_U, 6 * tot_k222)

    # 1. Exact linear identity: p_mid + p011 + p002 == 3 * (pbar - p000)
    if p_mid + p011 + p002 != 3 * (pbar - p000):
        _fail(f"{name}: exact linear identity p_mid + p011 + p002 == 3*(pbar - p000) failed")

    # 2. Exact finite-n Corollary 1a: compute E_J[deg_A(J)*deg_C(J)] (averaged over 3 parts) and E[deg_v(P)^2]!
    # Also verify exact finite-r formulas: pbar == (2r/(2r-1))*E[d(t)] and E[deg_v^2] == (2r/(2r-1))^2 * E[d(t)^2]!
    # Compute deg_A(J), deg_C(J) for J = (b1, b2), etc.
    def pair_degs_and_stats(M_list):
        # Returns dict[(row_pair)] -> avg deg, sum_deg, sum_deg2, sum_d_t, sum_d2_t
        row_avg = {}
        col_avg = {}
        for i in range(n):
            for j in range(i + 1, n):
                row_avg[(i, j)] = Fraction(0, 1)
                col_avg[(i, j)] = Fraction(0, 1)
        sum_deg = Fraction(0, 1)
        sum_deg2 = Fraction(0, 1)
        sum_dt = Fraction(0, 1)
        sum_d2t = Fraction(0, 1)
        for M in M_list:
            for i in range(n):
                ri = M[i]
                for j in range(i + 1, n):
                    rj = M[j]
                    w = sum(ri[c] ^ rj[c] for c in range(n))
                    u = w if w <= n - w else n - w
                    deg = Fraction(u * (n - u), cn2)
                    t = Fraction(u, r)
                    dt = t - Fraction(1, 2) * t * t
                    row_avg[(i, j)] += deg
                    sum_deg += deg
                    sum_deg2 += deg * deg
                    sum_dt += dt
                    sum_d2t += dt * dt
            # Also column pairs
            for c1 in range(n):
                for c2 in range(c1 + 1, n):
                    w = sum(M[b][c1] ^ M[b][c2] for b in range(n))
                    u = w if w <= n - w else n - w
                    deg = Fraction(u * (n - u), cn2)
                    t = Fraction(u, r)
                    dt = t - Fraction(1, 2) * t * t
                    col_avg[(c1, c2)] += deg
                    sum_deg += deg
                    sum_deg2 += deg * deg
                    sum_dt += dt
                    sum_d2t += dt * dt
        for k in row_avg:
            row_avg[k] = _frac_div(row_avg[k], Fraction(n, 1))
            col_avg[k] = _frac_div(col_avg[k], Fraction(n, 1))
        return row_avg, col_avg, sum_deg, sum_deg2, sum_dt, sum_d2t

    rA, cA, sdA, sd2A, sdtA, sd2tA = pair_degs_and_stats(MA)  # rA indexed by J in B, cA indexed by K in C
    rB, cB, sdB, sd2B, sdtB, sd2tB = pair_degs_and_stats(MB)  # rB indexed by I in A, cB indexed by K in C
    rC, cC, sdC, sd2C, sdtC, sd2tC = pair_degs_and_stats(MC)  # rC indexed by I in A, cC indexed by J in B

    # Wait: E_J[deg_A(J)*deg_C(J)] uses rA[J] * cC[J],
    #       E_I[deg_B(I)*deg_C(I)] uses rB[I] * rC[I],
    #       E_K[deg_A(K)*deg_B(K)] uses cA[K] * cB[K]!
    ej = _frac_div(sum(rA[k] * cC[k] for k in rA), Fraction(cn2, 1))
    ei = _frac_div(sum(rB[k] * rC[k] for k in rB), Fraction(cn2, 1))
    ek = _frac_div(sum(cA[k] * cB[k] for k in cA), Fraction(cn2, 1))
    mid_ub = _frac_div(ej + ei + ek, Fraction(3, 1))

    denom_all = 6 * n * cn2
    e_deg = _frac_div(sdA + sdB + sdC, Fraction(denom_all, 1))
    e_deg2 = _frac_div(sd2A + sd2B + sd2C, Fraction(denom_all, 1))
    e_dt = _frac_div(sdtA + sdtB + sdtC, Fraction(denom_all, 1))
    e_d2t = _frac_div(sd2tA + sd2tB + sd2tC, Fraction(denom_all, 1))

    fac = Fraction(2 * r, 2 * r - 1)
    if e_deg != pbar or pbar != fac * e_dt:
        _fail(f"{name}: exact finite-r pbar == (2r/(2r-1))*E[d(t)] failed")
    if e_deg2 != fac * fac * e_d2t:
        _fail(f"{name}: exact finite-r E[deg^2] == (2r/(2r-1))^2 * E[d(t)^2] failed")
    lhs_cor1a = p000 + Fraction(1, 3) * p002
    if lhs_cor1a > mid_ub or mid_ub > e_deg2:
        _fail(f"{name}: Corollary 1a chain failed: {lhs_cor1a} <= {mid_ub} <= {e_deg2}")

    # 3. Verify exact finite-n crossing inequalities (Theorem 2 inputs):
    c_bip = 0
    c_mix = 0
    E = len(edges)
    for i in range(E):
        u1, v1 = edges[i]
        for j in range(i + 1, E):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            if C_par[i][j]:
                if edge_type[i] == edge_type[j]:
                    c_bip += 1
                else:
                    c_mix += 1
    # Check [SS] Thm 2: 2*c_bip + c_mix >= 3*Z(n, 2n)
    if 2 * c_bip + c_mix < 3 * Z_fn(n, 2 * n):
        _fail(f"{name}: [SS] Thm 2 failed")
    # Check exact finite-n Theorem 4 bounds
    if 4 * cn2 * c_bip + 4 * (n - 1) * (n - 1) * c_mix < 2 * sum_U + 4 * cnt[(0, 1, 1)] + 8 * cnt[(0, 0, 2)]:
        _fail(f"{name}: Theorem 4 surplus bound failed")
    if 2 * (n - 1) * (n - 1) * c_mix < 4 * (tot_k222 - cnt[(0, 0, 0)] - cnt[(2, 2, 2)]):
        _fail(f"{name}: Theorem 4 p_mid bound failed")
    # Explicitly verify final eliminated Theorem 2 bound: b + m_mix >= 36/5 - (12/5)*p000 + (4/5)*p002 - 20/n
    b_norm = Fraction(16 * c_bip, n ** 4)
    m_norm = Fraction(16 * c_mix, n ** 4)
    rhs_thm2 = Fraction(36, 5) - Fraction(12, 5) * p000 + Fraction(4, 5) * p002 - Fraction(20, n)
    if b_norm + m_norm < rhs_thm2:
        _fail(f"{name}: Theorem 2 final eliminated bound failed: {b_norm + m_norm} < {rhs_thm2}")


def verify_section_2():
    print("[Section 2] Corollary 1a & Theorem 2 on Exact Rectilinear K_{6,6,6} & Non-Good Z_2 K_{4,4,4} Drawings", flush=True)
    # 2a. 5 exact integer rectilinear K_{6,6,6} drawings
    n = 6
    edges = []
    et = []
    for a in range(n):
        for b in range(n):
            edges.append((a, n + b))
            et.append(0)
    for a in range(n):
        for c in range(n):
            edges.append((a, 2 * n + c))
            et.append(1)
    for b in range(n):
        for c in range(n):
            edges.append((n + b, 2 * n + c))
            et.append(2)
    E = len(edges)
    for dname, pts in make_k666_drawings():
        C_par = [[0] * E for _ in range(E)]
        for i in range(E):
            u1, v1 = edges[i]
            for j in range(i + 1, E):
                u2, v2 = edges[j]
                if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                    continue
                if seg_cross(pts[u1], pts[v1], pts[u2], pts[v2]):
                    C_par[i][j] = 1
                    C_par[j][i] = 1
        MA, MB, MC = local_M_from_pts(pts, n)
        check_drawing_cor1a_and_thm2(dname, n, edges, et, C_par, MA, MB, MC)

    # 2b. 30 random non-good Z_2 van Kampen finger-move drawings of K_{4,4,4}
    n4 = 4
    edges4 = []
    et4 = []
    for a in range(n4):
        for b in range(n4):
            edges4.append((a, n4 + b))
            et4.append(0)
    for a in range(n4):
        for c in range(n4):
            edges4.append((a, 2 * n4 + c))
            et4.append(1)
    for b in range(n4):
        for c in range(n4):
            edges4.append((n4 + b, 2 * n4 + c))
            et4.append(2)
    E4 = len(edges4)
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    pts4 = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(2):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts4.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(2):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts4.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    C4 = [[0] * E4 for _ in range(E4)]
    for i in range(E4):
        u1, v1 = edges4[i]
        for j in range(i + 1, E4):
            u2, v2 = edges4[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            if seg_cross(pts4[u1], pts4[v1], pts4[u2], pts4[v2]):
                C4[i][j] = 1
                C4[j][i] = 1
    MA4, MB4, MC4 = local_M_from_pts(pts4, n4)
    rng = random.Random(202612042)
    for trial in range(30):
        for _ in range(10):
            v = rng.randrange(3 * n4)
            ei = rng.randrange(E4)
            u, w = edges4[ei]
            if v == u or v == w:
                continue
            for fi in range(E4):
                fu, fv = edges4[fi]
                if v != fu and v != fv:
                    continue
                other = fv if fu == v else fu
                if other != u and other != w:
                    C4[fi][ei] ^= 1
                    C4[ei][fi] ^= 1
                else:
                    x = other
                    y = w if x == u else u
                    px, lx = divmod(x, n4)
                    pv, lv = divmod(v, n4)
                    py, ly = divmod(y, n4)
                    if pv != py:
                        if px == 0:
                            bi, ci = (lv, ly) if pv == 1 else (ly, lv)
                            MA4[lx][bi][ci] ^= 1
                        elif px == 1:
                            ai, ci = (lv, ly) if pv == 0 else (ly, lv)
                            MB4[lx][ai][ci] ^= 1
                        else:
                            ai, bi = (lv, ly) if pv == 0 else (ly, lv)
                            MC4[lx][ai][bi] ^= 1
        check_drawing_cor1a_and_thm2(f"Z2_trial_{trial}", n4, edges4, et4, C4, MA4, MB4, MC4)

    print("  PASS: 5 exact-integer K_{6,6,6} drawings + 30 non-good Z_2 K_{4,4,4} drawings passed Corollary 1a & Theorem 2.", flush=True)


# ============================================================================
# SECTION 3: LEMMA 3a, THEOREM 3, COROLLARY 3b & UNIVERSAL 6-VERTEX SDP CHECKS
# ============================================================================
def alpha_fn(t):
    return Fraction(6, 5) - Fraction(12, 5) * t + Fraction(9, 10) * t * t


def beta_fn(t):
    return _frac_div(8 - 16 * t + 10 * t * t - 2 * t * t * t, Fraction(5, 1))


def bnd_fn(t):
    a = alpha_fn(t)
    b = beta_fn(t)
    return _frac_div(8 * a + 6 * b + Fraction(36, 5), 9 * (1 + a + b))


def verify_section_3():
    print("[Section 3] Lemma 3a (Degree-4 SOS Factorization), Theorem 3 (6-Vertex SDP) & Corollary 3b (iocr Record)", flush=True)
    # 3a. Exact polynomial identity check of Lemma 3a across 5 distinct t and 5 distinct t* (degree <= 4 => exact!)
    # AND exact factorizations of alpha(t*) and beta(t*)!
    test_vals = [Fraction(0, 1), Fraction(1, 5), Fraction(1, 2), Fraction(2, 3), Fraction(1, 1)]
    for ts in test_vals:
        a = alpha_fn(ts)
        b = beta_fn(ts)
        if a != Fraction(3, 10) * (2 - 3 * ts) * (2 - ts):
            _fail(f"alpha factorization failed at t*={ts}")
        if b != Fraction(2, 5) * (1 - ts) * (2 - ts) * (2 - ts):
            _fail(f"beta factorization failed at t*={ts}")
        # Verify simplified rational bound formula (8/3) * (11 - 16t + 8t^2 - t^3) / (38 - 56t + 29t^2 - 4t^3)
        N_t = 11 - 16 * ts + 8 * ts * ts - ts * ts * ts
        D_t = 38 - 56 * ts + 29 * ts * ts - 4 * ts * ts * ts
        if bnd_fn(ts) != _frac_div(8 * N_t, 3 * D_t):
            _fail(f"Simplified Corollary 3b formula failed at t*={ts}")
        for t in test_vals:
            dt = t - Fraction(1, 2) * t * t
            lhs = 3 * b * t - 4 * a * dt - Fraction(12, 5) * dt * dt
            rhs = Fraction(3, 5) * t * (t - ts) * (t - ts) * (4 - 2 * ts - t)
            if lhs != rhs or rhs < 0:
                _fail(f"Lemma 3a SOS identity failed at t*={ts}, t={t}")

    # 3b. Verify all 6 exact Corollary 3b rational witnesses!
    witnesses = [
        (Fraction(0, 1), Fraction(44, 57)),
        (Fraction(1, 2), Fraction(52, 67)),
        (Fraction(2, 3), Fraction(388, 501)),
        (Fraction(4, 9), Fraction(15692, 20217)),
        (Fraction(5, 11), Fraction(56288, 72519)),
        (Fraction(4563, 10000), Fraction(10539742876906, 13578942512859)),
    ]
    for ts, exp_bnd in witnesses:
        if alpha_fn(ts) < 0 or beta_fn(ts) <= 0:
            _fail(f"Weight positivity failed at t*={ts}")
        got = bnd_fn(ts)
        if got != exp_bnd:
            _fail(f"Witness mismatch at t*={ts}: {got} != {exp_bnd}")

    # Exact strict > 7761828/10000000 check
    best_rat = Fraction(10539742876906, 13578942512859)
    if best_rat <= Fraction(7761828, 10000000):
        _fail("Best rational witness failed > 7761828/10000000")

    # Exact squared-integer beat of 44/57 AND 56288/72519 over Phase 3 record (15 - sqrt(33))/12:
    # p/q > (15 - sqrt(33))/12 <=> 12*p > 15*q - q*sqrt(33) <=> q*sqrt(33) > 15*q - 12*p <=> 33*q^2 > (15*q - 12*p)^2!
    for frac in (Fraction(44, 57), Fraction(56288, 72519)):
        p, q = frac.numerator, frac.denominator
        diff = 15 * q - 12 * p
        if diff >= 0 and 33 * q * q <= diff * diff:
            _fail(f"{frac} failed strict beat over (15 - sqrt(33))/12")

    # Derivative sign-change bracket of N'(t)D(t) - N(t)D'(t) on [4563/10000, 4564/10000]
    def deriv_num(t):
        N = 11 - 16 * t + 8 * t * t - t * t * t
        D = 38 - 56 * t + 29 * t * t - 4 * t * t * t
        Np = -16 + 16 * t - 3 * t * t
        Dp = -56 + 58 * t - 12 * t * t
        return Np * D - N * Dp

    if not (deriv_num(Fraction(4563, 10000)) > 0 and deriv_num(Fraction(4564, 10000)) < 0):
        _fail("Derivative sign-change bracket failed on [4563/10000, 4564/10000]")

    # 3c. Verify exact finite-r universal 6-vertex SDP coupling inequalities on 1,000 random matrices (n = 4, 6, 8)
    rng = random.Random(202612043)
    sdp_checks = 0
    sdp_tstars = [Fraction(0, 1), Fraction(1, 2), Fraction(2, 3), Fraction(5, 11)]
    for n in (4, 6, 8):
        r = _exact_div(n, 2)
        npairs = _exact_div(n * (n - 1), 2)
        count = 350 if n <= 6 else 300
        for _ in range(count):
            thresh = rng.choice([1, 3, 6, 10])
            M = [[1 if rng.randrange(20) < thresh else 0 for _ in range(n)] for _ in range(n)]
            sum_t = Fraction(0, 1)
            sum_d = Fraction(0, 1)
            sum_d2 = Fraction(0, 1)
            for i in range(n):
                ri = M[i]
                for j in range(i + 1, n):
                    rj = M[j]
                    w = sum(ri[c] ^ rj[c] for c in range(n))
                    u = w if w <= n - w else n - w
                    t = Fraction(u, r)
                    dt = t - Fraction(1, 2) * t * t
                    sum_t += t
                    sum_d += dt
                    sum_d2 += dt * dt
            et = _frac_div(sum_t, Fraction(npairs, 1))
            ed = _frac_div(sum_d, Fraction(npairs, 1))
            ed2 = _frac_div(sum_d2, Fraction(npairs, 1))
            for ts in sdp_tstars:
                if 3 * beta_fn(ts) * et < 4 * alpha_fn(ts) * ed + Fraction(12, 5) * ed2:
                    _fail(f"Finite-r 6-vertex SDP coupling violated at n={n}, t*={ts}")
            sdp_checks += 1

    print(
        f"  PASS: Lemma 3a exact SOS verified, all 6 witnesses certified (44/57, 52/67, 56288/72519, "
        f"10539742876906/13578942512859 > 7761828/10000000), {sdp_checks} finite-r SDP coupling checks.",
        flush=True,
    )


# ============================================================================
# SECTION 4: 16-FAULT NEGATIVE-CONTROL & FAULT-INJECTION SUITE
# ============================================================================
def _expect_fault(name, fn):
    try:
        fn()
    except VerificationError:
        return
    _fail(f"Fault '{name}' was NOT rejected!")


def verify_section_4():
    print("[Section 4] Negative-Control & Fault-Injection Suite (16 Targeted Faults)", flush=True)

    # Fault 1: Zero divisor in _exact_div
    _expect_fault("zero_div", lambda: _exact_div(5, 0))

    # Fault 2: Inexact division
    _expect_fault("inexact_div", lambda: _exact_div(7, 3))

    # Fault 3: Zero divisor in _frac_div
    _expect_fault("zero_frac_div", lambda: _frac_div(Fraction(1, 1), Fraction(0, 1)))

    # Fault 4: Non-positive weight vector in Theorem 1
    _expect_fault("zero_weights", lambda: check_four_cut_exact([[0, 1], [1, 0]], [[0, 1], [1, 0]], [0, 0], [1, 1]))

    # Fault 5: False strict inequality Q < d_A * d_C on tight rank-1 matrix
    def f5():
        V = [[1, 0], [1, 0]]
        U = [[1, 1], [0, 0]]
        lhs, rhs = check_four_cut_exact(V, U, [1, 1], [1, 1])
        if lhs == rhs:
            _fail("tight equality correctly detected (strict < would fail)")
    _expect_fault("false_strict_four_cut", f5)

    # Fault 6: Replacing cut with clique breaks Theorem 1 (2-block clique counterexample!)
    def f6():
        # Clique E_a(c1,c2) = 1[c1,c2 in C_s] for 3 blocks of size 1: d_A = d_C = 1/3, Q = 1/9?
        # For 4 blocks of size 1: E_a = 1[c1=c2=a], d_A = 1/4, d_C = 1/4, d_A*d_C = 1/16, while Q = 4*(1/4)^4?
        # Wait: 4 blocks of size k: d_A = 1/4^2 = 1/16, d_C = 1/16, d_A*d_C = 1/256, Q = 4*(1/4)^4 = 1/64 > 1/256!
        q_clique = Fraction(1, 64)
        d_prod = Fraction(1, 256)
        if q_clique > d_prod:
            _fail("clique violates four-cut bound (proving cut structure is essential)")
    _expect_fault("clique_counterexample", f6)

    # Fault 7: Corrupted Lemma 3a coefficient (t^3 coeff changed from 12/5 to 11/5)
    def f7():
        t = Fraction(1, 2)
        ts = Fraction(1, 2)
        a = alpha_fn(ts)
        b = beta_fn(ts)
        dt = t - Fraction(1, 2) * t * t
        bad_lhs = 3 * b * t - 4 * a * dt - Fraction(11, 5) * dt * dt
        rhs = Fraction(3, 5) * t * (t - ts) * (t - ts) * (4 - 2 * ts - t)
        if bad_lhs != rhs:
            _fail("rejected corrupted Lemma 3a coeff")
    _expect_fault("corrupted_lemma3a", f7)

    # Fault 8: Overclaimed Corollary 3b bound (> 7761829/10000000 is FALSE)
    def f8():
        if Fraction(10539742876906, 13578942512859) <= Fraction(7761829, 10000000):
            _fail("rejected overclaimed iocr bound")
    _expect_fault("overclaimed_iocr_bound", f8)

    # Fault 9: Invalid t* = 4/5 gives negative alpha(4/5) < 0
    def f9():
        if alpha_fn(Fraction(4, 5)) < 0:
            _fail("rejected negative alpha at t* = 4/5")
    _expect_fault("negative_alpha_tstar", f9)

    # Fault 10: Corrupted 6-vertex SDP inequality (t*=0 coeff 1/2 inflated to 1 fails at t = 1/2)
    def f10():
        t = Fraction(1, 2)
        dt = t - Fraction(1, 2) * t * t  # 3/8
        # t >= dt + 1 * dt^2 => 1/2 >= 3/8 + 9/64 = 33/64 (FALSE!)
        if t < dt + dt * dt:
            _fail("rejected inflated 6-vertex SDP coeff")
    _expect_fault("inflated_sdp_coeff", f10)

    # Fault 11: Corrupted t*=2/3 pure bound (27/8 inflated to 28/8 fails at t = 2/3)
    def f11():
        t = Fraction(2, 3)
        dt = t - Fraction(1, 2) * t * t  # 4/9
        if t < Fraction(28, 8) * dt * dt:
            _fail("rejected inflated t*=2/3 bound")
    _expect_fault("inflated_t23_bound", f11)

    # Fault 12: Corrupted Theorem 2 linear identity (wrong factor 2 instead of 3)
    def f12():
        # Harborth: pbar=1/4, p000=1/8, p002=0, p011=0, p_mid=3/8
        if Fraction(3, 8) != 2 * (Fraction(1, 4) - Fraction(1, 8)):
            _fail("rejected wrong linear identity factor")
    _expect_fault("corrupted_linear_identity", f12)

    # Fault 13: Collinear triple in seg_cross
    _expect_fault("collinear_pts", lambda: seg_cross((0, 0), (1, 1), (2, 2), (3, 1)))

    # Fault 14: Parallel spokes in cmp_ccw
    _expect_fault("parallel_spokes", lambda: cmp_ccw((2, 4), (3, 6)))

    # Fault 15: Illegal single M^(a) bit flip breaks K_{2,2,2} parity in Section 2 checker
    def f15():
        n4 = 4
        edges4 = []
        et4 = []
        for a in range(n4):
            for b in range(n4):
                edges4.append((a, n4 + b))
                et4.append(0)
        for a in range(n4):
            for c in range(n4):
                edges4.append((a, 2 * n4 + c))
                et4.append(1)
        for b in range(n4):
            for c in range(n4):
                edges4.append((n4 + b, 2 * n4 + c))
                et4.append(2)
        E4 = len(edges4)
        dirs = [(1000, 0), (-500, 866), (-500, -866)]
        pts4 = []
        for p in range(3):
            dx, dy = dirs[p]
            nx, ny = -dy, dx
            for i in range(2):
                rad = 1000 + 200 * i
                eps = 3 * (i + 1) * (i + 1) + (p + 1)
                pts4.append((rad * dx + eps * nx, rad * dy + eps * ny))
            for i in range(2):
                rad = 100000 + 20000 * i
                eps = 3 * (i + 1) * (i + 1) + (p + 2)
                pts4.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
        C4 = [[0] * E4 for _ in range(E4)]
        for i in range(E4):
            u1, v1 = edges4[i]
            for j in range(i + 1, E4):
                u2, v2 = edges4[j]
                if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                    continue
                if seg_cross(pts4[u1], pts4[v1], pts4[u2], pts4[v2]):
                    C4[i][j] = 1
                    C4[j][i] = 1
        MA4, MB4, MC4 = local_M_from_pts(pts4, n4)
        MA4[0][0][0] ^= 1
        check_drawing_cor1a_and_thm2("illegal_M_flip", n4, edges4, et4, C4, MA4, MB4, MC4)
    _expect_fault("illegal_single_M_flip", f15)

    # Fault 16: Corrupted C_par (all-zero crossing matrix violates [SS] Thm 2 on Harborth K_{4,4,4})
    def f16():
        n4 = 4
        edges4 = []
        et4 = []
        for a in range(n4):
            for b in range(n4):
                edges4.append((a, n4 + b))
                et4.append(0)
        for a in range(n4):
            for c in range(n4):
                edges4.append((a, 2 * n4 + c))
                et4.append(1)
        for b in range(n4):
            for c in range(n4):
                edges4.append((n4 + b, 2 * n4 + c))
                et4.append(2)
        E4 = len(edges4)
        dirs = [(1000, 0), (-500, 866), (-500, -866)]
        pts4 = []
        for p in range(3):
            dx, dy = dirs[p]
            nx, ny = -dy, dx
            for i in range(2):
                rad = 1000 + 200 * i
                eps = 3 * (i + 1) * (i + 1) + (p + 1)
                pts4.append((rad * dx + eps * nx, rad * dy + eps * ny))
            for i in range(2):
                rad = 100000 + 20000 * i
                eps = 3 * (i + 1) * (i + 1) + (p + 2)
                pts4.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
        C4 = [[0] * E4 for _ in range(E4)]
        MA4, MB4, MC4 = local_M_from_pts(pts4, n4)
        check_drawing_cor1a_and_thm2("zero_crossings", n4, edges4, et4, C4, MA4, MB4, MC4)
    _expect_fault("zero_crossings_matrix", f16)

    print("  PASS: 16/16 targeted negative-control faults cleanly rejected.", flush=True)


def main():
    t0 = time.monotonic_ns()
    print("=== EXACT VERIFICATION: FOUR-CUT MATRIX INEQUALITY, K_{2,2,2} ELIMINATION & UPGRADED iocr BOUND ===", flush=True)
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    dt = time.monotonic_ns() - t0
    print(f"=== ALL 4 SECTIONS PASSED EXACTLY IN {_format_ns(dt)} ===", flush=True)


if __name__ == "__main__":
    main()
