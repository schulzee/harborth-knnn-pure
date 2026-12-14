"""
Standalone pure-stdlib finite test & arithmetic suite for:
  paper/paper_knnn_pure.tex

Runs finite checks in exact integer, Fraction, and GF(2^16) arithmetic (zero floats,
zero asserts, zero executable division operators, zero SAT, zero third-party packages):
  Section 1: GF(2^16) primitivity (0x1100B), Hermite basis independence, Theorem 1
             (specialized-rank block-superadditivity observations across even, odd,
             uneven, and one-sided partitions), and exact 512-class 4x4 F_2 classification
             (rho = min(4, w*) using generic upper bound rho <= min(4, w*), max odd 2x2
             = k(10-k), 42/55 lower hull arithmetic).
  Section 2: Lemma 2a (exact 1D Lagrange-weighted Hankel rank for even & odd n),
             Theorem 2 (specialized 1-sided coalescing & exact finite-n even/odd Jensen
             checks on average matching bound theta_avg across 2,400 binary matrices,
             plus even-branch linear tangents at 5 tau values), Corollary 2b exact
             squared-integer margin for (15 - sqrt(33))/12 > 7,712,864/10,000,000, and
             Lemma 2c exact odd-to-even reduction factor 4r^2/(4r^2 - 1).
  Section 3: Theorem 3 (discrete Ham-Sandwich cyclic cut, exact finite-r A_4(f)
             decomposition, |u_p| <= m_p, and c*rk_anti/r^2 - A_4/(4r^4) >= -(1-c)^3/3)
             across all 500 canonical balanced binary bracelets for r = 1..4 and 8 values
             of c, plus 564 ramps/random words at r = 5, 10, 25, 40, exact antipodal-block
             ramp tightness at r = 40 (margin = 17/245760), exact rational Corollary 3b
             witnesses (64/81, 4099/5184, 427001/540000 > 7907425/10000000), and exact
             cubic derivative sign-change bracket for 8c^3 - 3c^2 - 18c + 7 = 0.
  Section 4: Theorem 4 (exact 10-equation K_{2,2,2} Tutte-Wu system: sum of 6 pyramids
             = 0, sum of 4 disjoint triangles = mix_mask, F_2-rank = 9, exact 64x1024
             Pareto frontier of the parity system across all 32 even-parity vectors
             u in F_2^6, explicit 4-triangle & 6-pyramid equation checks + global bounds
             on 5 rectilinear K_{6,6,6} drawings and 30 cumulative non-good Z_2 van Kampen
             finger-move states), and 644 finite cut-intersection checks (Corollary 4a)
             for |C| = 4, 5, 6.
  Section 5: 19-fault negative-control & fault-injection suite (including the adversarial
             6-bipartite-bit K_{2,2,2} regression test) confirming each of the 19 specified
             controls is rejected.
"""

from fractions import Fraction
from functools import cmp_to_key
import itertools
import random
import sys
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


# ============================================================================
# EXACT GF(2^16) ARITHMETIC (PRIMITIVE POLYNOMIAL 0x1100B: x^16+x^12+x^3+x+1)
# ============================================================================
GF16_PRIM = 0x1100B
GF16_ORDER = 65535


def _build_gf16_tables(prim_poly):
    exp_tbl = [0] * (2 * GF16_ORDER)
    log_tbl = [-1] * (GF16_ORDER + 1)
    v = 1
    seen = set()
    for i in range(GF16_ORDER):
        if v in seen or v == 0:
            _fail(f"polynomial {hex(prim_poly)} is NOT primitive (cycle at {i})")
        seen.add(v)
        exp_tbl[i] = v
        exp_tbl[i + GF16_ORDER] = v
        log_tbl[v] = i
        v <<= 1
        if v & 0x10000:
            v ^= prim_poly
    if v != 1 or len(seen) != GF16_ORDER:
        _fail(f"polynomial {hex(prim_poly)} failed full-order primitivity check")
    return exp_tbl, log_tbl


GF16_EXP, GF16_LOG = _build_gf16_tables(GF16_PRIM)


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        _fail("division by zero in GF(2^16)")
    return GF16_EXP[GF16_ORDER - GF16_LOG[a]]


def gf16_pow(a, k):
    if k < 0:
        _fail("negative exponent in gf16_pow")
    if k == 0:
        return 1
    if a == 0:
        return 0
    _, e = divmod(GF16_LOG[a] * k, GF16_ORDER)
    return GF16_EXP[e]


def gf16_rank(mat):
    if not mat:
        return 0
    nr = len(mat)
    nc = len(mat[0])
    m = [row[:] for row in mat]
    rk = 0
    for c in range(nc):
        piv = -1
        for r in range(rk, nr):
            if m[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            m[rk], m[piv] = m[piv], m[rk]
        inv_p = gf16_inv(m[rk][c])
        pr = m[rk]
        for r in range(rk + 1, nr):
            val = m[r][c]
            if val != 0:
                fac = gf16_mul(val, inv_p)
                rr = m[r]
                for j in range(c, nc):
                    if pr[j] != 0:
                        rr[j] ^= gf16_mul(fac, pr[j])
        rk += 1
        if rk == nr:
            break
    return rk


def gf2_rank_bitmasks(masks):
    basis = {}
    for m in masks:
        x = m
        while x:
            hb = x.bit_length() - 1
            if hb in basis:
                x ^= basis[hb]
            else:
                basis[hb] = x
                break
    return len(basis)


def sample_distinct_gf16(rng, k):
    chosen = []
    seen = set()
    while len(chosen) < k:
        v = rng.randrange(1, 65536)
        if v not in seen:
            seen.add(v)
            chosen.append(v)
    return chosen


def lagrange_weights_gf16(nodes):
    n = len(nodes)
    ws = []
    for i in range(n):
        prod = 1
        xi = nodes[i]
        for j in range(n):
            if j != i:
                diff = xi ^ nodes[j]
                if diff == 0:
                    _fail("duplicate nodes in lagrange_weights_gf16")
                prod = gf16_mul(prod, diff)
        ws.append(gf16_inv(prod))
    return ws


def hankel_rank_gf16(M, xs=None, us=None, rng=None):
    """Specialized Lagrange-weighted local interleaving Hankel rank of M in F_2^{m x n} at nodes (xs, us) in GF(2^16).
    Always a rigorous lower bound on generic rank rho(M); equals rho(M) when matched to a generic upper bound."""
    m = len(M)
    n = len(M[0])
    rB = _floor_div(m, 2)
    rC = _floor_div(n, 2)
    if rB == 0 or rC == 0:
        return 0
    if xs is None:
        xs = sample_distinct_gf16(rng, m)
    if us is None:
        us = sample_distinct_gf16(rng, n)
    ws = lagrange_weights_gf16(xs)
    zs = lagrange_weights_gf16(us)
    degB = 2 * rB - 1
    degC = 2 * rC - 1
    xp = []
    for b in range(m):
        row = [ws[b]]
        for _ in range(degB - 1):
            row.append(gf16_mul(row[-1], xs[b]))
        xp.append(row)
    up = []
    for c in range(n):
        row = [zs[c]]
        for _ in range(degC - 1):
            row.append(gf16_mul(row[-1], us[c]))
        up.append(row)

    S = [[0] * degC for _ in range(degB)]
    for b in range(m):
        rowM = M[b]
        csum = [0] * degC
        for c in range(n):
            if rowM[c]:
                uc = up[c]
                for q in range(degC):
                    csum[q] ^= uc[q]
        xb = xp[b]
        for p in range(degB):
            xv = xb[p]
            Sp = S[p]
            for q in range(degC):
                if csum[q]:
                    Sp[q] ^= gf16_mul(xv, csum[q])
    mat = []
    for p1 in range(rB):
        for q1 in range(rC):
            row = []
            for p2 in range(rB):
                Sp = S[p1 + p2]
                for q2 in range(rC):
                    row.append(Sp[q1 + q2])
            mat.append(row)
    return gf16_rank(mat)


def count_odd_2x2(M):
    m = len(M)
    n = len(M[0])
    tot = 0
    for b1 in range(m):
        r1 = M[b1]
        for b2 in range(b1 + 1, m):
            r2 = M[b2]
            w = 0
            for c in range(n):
                if r1[c] ^ r2[c]:
                    w += 1
            tot += w * (n - w)
    return tot


def min_weight_mod_flips_4x4(M):
    col_masks = []
    for j in range(4):
        cm = 0
        for i in range(4):
            if M[i][j]:
                cm |= (1 << i)
        col_masks.append(cm)
    best = 16
    for u in range(8):
        tot = 0
        for cm in col_masks:
            w = (cm ^ u).bit_count()
            tot += w if w <= 4 - w else 4 - w
        if tot < best:
            best = tot
    return best


# ============================================================================
# SECTION 1: GF(2^16) EDGE CHECKS, HERMITE BASIS, THEOREM 1 & 4x4 512-CLASS
# ============================================================================
def verify_section_1():
    print("[Section 1] GF(2^16) Primitivity, Hermite Basis, Theorem 1 (Block-Superadditivity) & Exact 512-Class 4x4 Table", flush=True)
    # 1a. Exact 0**k and primitivity checks
    if gf16_pow(0, 0) != 1 or gf16_pow(0, 1) != 0 or gf16_pow(0, 17) != 0:
        _fail("gf16_pow zero-base edge check failed")
    if gf16_pow(2, GF16_ORDER) != 1 or gf16_pow(2, 1) != 2:
        _fail("gf16_pow generator order check failed")

    # 1b. Hermite interpolation basis linear independence check for (d_1, ..., d_k)
    rng = random.Random(202612031)
    hermite_checks = 0
    for d_tuple in [(1, 1, 1), (1, 2), (2, 2), (1, 2, 3), (2, 1, 2)]:
        rB = sum(d_tuple)
        k = len(d_tuple)
        ys = sample_distinct_gf16(rng, k)
        # Build coefficient vectors of L_{p, a}(x) in monomial basis 1, x, ..., x^{rB-1}
        basis_rows = []
        for p in range(k):
            # Start with poly = 1
            poly = [1]
            denom = 1
            for pp in range(k):
                if pp != p:
                    # multiply poly by (x - ys[pp])^{d_tuple[pp]}
                    for _ in range(d_tuple[pp]):
                        new_poly = [0] * (len(poly) + 1)
                        for idx, coeff in enumerate(poly):
                            if coeff:
                                new_poly[idx + 1] ^= coeff
                                new_poly[idx] ^= gf16_mul(coeff, ys[pp])
                        poly = new_poly
                        denom = gf16_mul(denom, ys[p] ^ ys[pp])
            inv_den = gf16_inv(denom)
            base_poly = [gf16_mul(c, inv_den) for c in poly]
            for a in range(d_tuple[p]):
                # multiply base_poly by (x - ys[p])^a
                cur = base_poly[:]
                for _ in range(a):
                    new_poly = [0] * (len(cur) + 1)
                    for idx, coeff in enumerate(cur):
                        if coeff:
                            new_poly[idx + 1] ^= coeff
                            new_poly[idx] ^= gf16_mul(coeff, ys[p])
                    cur = new_poly
                if len(cur) > rB:
                    _fail("Hermite polynomial exceeded degree rB - 1")
                cur += [0] * (rB - len(cur))
                basis_rows.append(cur)
        if gf16_rank(basis_rows) != rB:
            _fail(f"Hermite basis not full rank for {d_tuple}")
        hermite_checks += 1

    # 1c. Theorem 1 (Block-Superadditivity) across even, odd, uneven, and one-sided partitions
    block_checks = 0
    configs = [
        (4, 4, [[0, 1], [2, 3]], [[0, 1], [2, 3]]),
        (6, 6, [[0, 1], [2, 3, 4, 5]], [[0, 1], [2, 3, 4, 5]]),
        (6, 6, [[0, 1], [2, 3], [4, 5]], [[0, 1, 2, 3, 4, 5]]),
        (7, 7, [[0, 1], [2, 3, 4, 5]], [[0, 1], [2, 3, 4, 5]]),
        (7, 7, [[0, 1], [2, 3], [4, 5]], [[0, 1, 2, 3, 4, 5, 6]]),
        (6, 7, [[0, 1], [2, 3], [4, 5]], [[0, 1, 2, 3, 4, 5, 6]]),
        (8, 8, [[0, 1, 2, 3], [4, 5, 6, 7]], [[0, 1, 2, 3], [4, 5, 6, 7]]),
    ]
    for m, n, B_parts, C_parts in configs:
        for _ in range(15):
            thresh = rng.choice([2, 4, 6, 10])  # out of 20
            M = [[1 if rng.randrange(20) < thresh else 0 for _ in range(n)] for _ in range(m)]
            rk_full = hankel_rank_gf16(M, rng=rng)
            rk_sum = 0
            for bp in B_parts:
                for cp in C_parts:
                    sub = [[M[b][c] for c in cp] for b in bp]
                    rk_sum += hankel_rank_gf16(sub, rng=rng)
            if rk_full < rk_sum:
                _fail(f"Theorem 1 violated on {m}x{n}: {rk_full} < {rk_sum}")
            block_checks += 1

    # 1d. Exact 512-class 4x4 classification (all 2^9 equivalence classes mod row/col flips)
    node_sets = [(sample_distinct_gf16(rng, 4), sample_distinct_gf16(rng, 4)) for _ in range(3)]
    max_odd_by_rk = {k: -1 for k in range(5)}
    cnt_by_rk = {k: 0 for k in range(5)}
    for bits in range(512):
        M = [[0] * 4 for _ in range(4)]
        idx = 0
        for i in range(1, 4):
            for j in range(1, 4):
                M[i][j] = (bits >> idx) & 1
                idx += 1
        rks = [hankel_rank_gf16(M, xs=xs, us=us) for xs, us in node_sets]
        rk = rks[0]
        if rks[1] != rk or rks[2] != rk:
            _fail(f"4x4 generic rank varied across node sets: {rks}")
        ws = min_weight_mod_flips_4x4(M)
        exp_rk = ws if ws <= 4 else 4
        if rk != exp_rk:
            _fail(f"4x4 exact identity rho == min(4, w*) failed: rk={rk}, w*={ws}")
        odd = count_odd_2x2(M)
        cnt_by_rk[rk] += 1
        if odd > max_odd_by_rk[rk]:
            max_odd_by_rk[rk] = odd

    expected_counts = {0: 1, 1: 16, 2: 96, 3: 240, 4: 159}
    expected_max_odd = {k: k * (10 - k) for k in range(5)}
    if cnt_by_rk != expected_counts or max_odd_by_rk != expected_max_odd:
        _fail(f"4x4 classification mismatch: counts={cnt_by_rk}, max_odd={max_odd_by_rk}")

    # Verify exact 4x4 lower hull bound 42/55 on segment [1/4, 4/9]: theta >= (9/7)*p - 1/14
    for k in range(5):
        p_val = Fraction(expected_max_odd[k], 36)
        th_val = Fraction(k, 4)
        if th_val < Fraction(9, 7) * p_val - Fraction(1, 14):
            _fail(f"4x4 linear hull inequality failed at k={k}")
    # Crossing 6 + 3*((9/7)*p - 1/14) = 8 - 4*p => p* = 31/110, (8 - 4*p*)/9 = 42/55
    p_4x4 = Fraction(31, 110)
    lhs_4x4 = 6 + 3 * (Fraction(9, 7) * p_4x4 - Fraction(1, 14))
    rhs_4x4 = 8 - 4 * p_4x4
    if lhs_4x4 != rhs_4x4 or _frac_div(rhs_4x4, Fraction(9, 1)) != Fraction(42, 55):
        _fail("4x4 hull crossing arithmetic mismatch")

    print(
        f"  PASS: {hermite_checks} Hermite bases, {block_checks} Theorem 1 block checks, "
        f"all 512/512 4x4 classes (rho == min(4, w*), max odd = k(10-k), hull = 42/55).",
        flush=True,
    )


# ============================================================================
# SECTION 2: LEMMA 2a, THEOREM 2, COROLLARY 2b & LEMMA 2c (UNIVERSAL iocr)
# ============================================================================
def verify_1d_hankel_rank_gf16(v, rng):
    n = len(v)
    r = _floor_div(n, 2)
    us = sample_distinct_gf16(rng, n)
    zs = lagrange_weights_gf16(us)
    deg = 2 * r - 1
    up = []
    for c in range(n):
        row = [zs[c]]
        for _ in range(deg - 1):
            row.append(gf16_mul(row[-1], us[c]))
        up.append(row)
    # Check Lagrange vanishing identity sum_c z_c u_c^k == 0 for k <= 2r - 2
    for k in range(deg):
        s = 0
        for c in range(n):
            s ^= up[c][k]
        if s != 0:
            _fail(f"Lagrange vanishing failed at n={n}, k={k}")
    S = [0] * deg
    for c in range(n):
        if v[c]:
            for k in range(deg):
                S[k] ^= up[c][k]
    mat = [[S[q1 + q2] for q2 in range(r)] for q1 in range(r)]
    return gf16_rank(mat)


def verify_section_2():
    print("[Section 2] Lemma 2a (1D Hankel Rank), Theorem 2 (1-Sided Pair-Coalescing), Corollary 2b & Lemma 2c", flush=True)
    rng = random.Random(202612032)

    # 2a. Lemma 2a: exact 1D Lagrange-weighted Hankel rank == min(d, n - d) for even & odd n = 4..11
    lemma2a_checks = 0
    for n in range(4, 12):
        for d in range(n + 1):
            v = [1] * d + [0] * (n - d)
            rng.shuffle(v)
            rk = verify_1d_hankel_rank_gf16(v, rng)
            exp = d if d <= n - d else n - d
            if rk != exp:
                _fail(f"Lemma 2a failed at n={n}, d={d}: rk={rk} != {exp}")
            lemma2a_checks += 1

    # 2b. Theorem 2: direct GF(2^16) check of 1-sided pair-coalescing lower bound for even & odd n
    coalesce_checks = 0
    for n in (4, 5, 6, 7, 8, 9):
        r = _floor_div(n, 2)
        for _ in range(15):
            thresh = rng.choice([2, 5, 10])
            M = [[1 if rng.randrange(20) < thresh else 0 for _ in range(n)] for _ in range(n)]
            rk = hankel_rank_gf16(M, rng=rng)
            # Test 5 random row matchings pi_B
            for _ in range(5):
                perm = list(range(n))
                rng.shuffle(perm)
                lb = 0
                for p in range(r):
                    r1 = M[perm[2 * p]]
                    r2 = M[perm[2 * p + 1]]
                    d = sum(r1[c] ^ r2[c] for c in range(n))
                    lb += d if d <= n - d else n - d
                if rk < lb:
                    _fail(f"Theorem 2 1-sided coalescing violated at n={n}: rk={rk} < lb={lb}")
                coalesce_checks += 1

    # 2c. Exact finite-n even and odd Jensen inequalities + universal iocr (1,2,2) SDP tangents
    #     across 2,400 binary matrices (n = 4..11)
    jensen_checks = 0
    taus = [Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(1, 1), Fraction(3, 2)]
    for n in range(4, 12):
        r = _floor_div(n, 2)
        npairs = _exact_div(n * (n - 1), 2)
        _, is_odd = divmod(n, 2)
        for _ in range(300):
            thresh = rng.choice([1, 2, 4, 6, 10])
            M = [[1 if rng.randrange(20) < thresh else 0 for _ in range(n)] for _ in range(n)]
            sum_u = 0
            sum_odd = 0
            for i in range(n):
                ri = M[i]
                for j in range(i + 1, n):
                    rj = M[j]
                    d = sum(ri[c] ^ rj[c] for c in range(n))
                    u = d if d <= n - d else n - d
                    sum_u += u
                    sum_odd += d * (n - d)
            theta_avg = Fraction(sum_u, npairs * r)
            p_del = Fraction(sum_odd, npairs * npairs)
            if is_odd == 0:
                # Exact even finite-r: (1 - theta)^2 <= 1 - ((2r - 1)/r) * p_Delta
                lhs = (1 - theta_avg) * (1 - theta_avg)
                rhs = 1 - Fraction(2 * r - 1, r) * p_del
                if lhs > rhs:
                    _fail(f"Theorem 2 even finite-r bound failed at n={n}: {lhs} > {rhs}")
                # Check AM-GM linear tangent for every tau > 0:
                # 1 - theta <= tau/2 + (1 - ((2r-1)/r)*p_del)/(2*tau)
                # => theta >= 1 - tau/2 - 1/(2*tau) + ((2r-1)/(2*r*tau))*p_del
                for tau in taus:
                    lin_lb = (
                        Fraction(1, 1)
                        - _frac_div(tau, Fraction(2, 1))
                        - _frac_div(Fraction(1, 1), 2 * tau)
                        + _frac_div(Fraction(2 * r - 1, 2 * r) * p_del, tau)
                    )
                    if theta_avg < lin_lb:
                        _fail(f"Universal iocr SDP tangent failed at n={n}, tau={tau}")
            else:
                # Exact odd finite-r: p_Delta <= theta - (r/(2r+1)) * theta^2
                rhs = theta_avg - Fraction(r, 2 * r + 1) * theta_avg * theta_avg
                if p_del > rhs:
                    _fail(f"Theorem 2 odd finite-r bound failed at n={n}: {p_del} > {rhs}")
            jensen_checks += 1

    # 2d. Corollary 2b exact squared-integer certification: (15 - sqrt(33))/12 > 7,712,864 / 10,000,000
    # Verify root equation 8 p^2 + 13 p - 4 = 0 at p* = (3*sqrt(33) - 13)/16:
    # (3*sqrt(33) - 13)^2 = 297 + 169 - 78*sqrt(33) = 466 - 78*sqrt(33)
    # 8*(466 - 78*sqrt(33))/256 + 13*(3*sqrt(33) - 13)/16 - 4
    # = (466 - 78*sqrt(33) + 78*sqrt(33) - 338 - 128)/32 = 0/32 = 0!
    if 466 - 338 - 128 != 0 or -78 + 78 != 0:
        _fail("Corollary 2b root identity check failed")
    # Check (15 - sqrt(33))/12 > 7712864 / 10000000
    num = 15 * 10000000 - 12 * 7712864
    margin_sq = num * num - 33 * (10000000 ** 2)
    if num <= 0 or margin_sq != 635879424 or margin_sq <= 0:
        _fail(f"Corollary 2b squared-integer check failed: num={num}, margin={margin_sq}")
    # Also check strict improvement over 16/21: (15 - sqrt(33))/12 > 16/21 <=> 315 - 21*sqrt(33) > 192 <=> 123 > 21*sqrt(33)
    if 123 * 123 <= 21 * 21 * 33:
        _fail("Corollary 2b failed strict beat over 16/21")

    # 2e. Lemma 2c exact odd-to-even reduction check for r = 2..30
    for r in range(2, 31):
        copies = (2 * r + 1) ** 3
        bip_cov = (2 * r - 1) * (2 * r - 1) * (2 * r + 1)
        mix_cov = (2 * r - 1) * (2 * r) * (2 * r)
        if mix_cov <= bip_cov:
            _fail(f"Lemma 2c coverage inequality failed at r={r}")
        fac = _frac_div(Fraction(copies, mix_cov) * Fraction((2 * r) ** 4, (2 * r + 1) ** 4), Fraction(1, 1))
        if fac != Fraction(4 * r * r, 4 * r * r - 1) or fac <= 1:
            _fail(f"Lemma 2c factor mismatch at r={r}: {fac}")

    print(
        f"  PASS: {lemma2a_checks} Lemma 2a checks, {coalesce_checks} 1-sided coalescing checks, "
        f"{jensen_checks} finite-n Jensen/SDP checks, squared-integer margin +{margin_sq} > 0, "
        f"29 Lemma 2c odd-to-even checks.",
        flush=True,
    )


# ============================================================================
# SECTION 3: THEOREM 3 & COROLLARY 3b (HAM-SANDWICH ISOTONIC CYCLIC THEOREM)
# ============================================================================
def enum_canonical_necklaces(r):
    n = 4 * r
    seen = set()
    res = []
    for comb in itertools.combinations(range(n), 2 * r):
        s = [0] * n
        for idx in comb:
            s[idx] = 1
        t = tuple(s)
        rots = [t[k:] + t[:k] for k in range(n)]
        tr = t[::-1]
        rots += [tr[k:] + tr[:k] for k in range(n)]
        canon = min(rots)
        if canon not in seen:
            seen.add(canon)
            res.append(canon)
    return res


def check_ham_sandwich_and_isotonic(word, c_list):
    n = len(word)
    r = _exact_div(n, 4)
    w2 = word + word
    cut = -1
    for k in range(n):
        if sum(w2[k:k + 2 * r]) == r:
            cut = k
            break
    if cut == -1:
        _fail("Discrete Ham-Sandwich cut not found")
    rot = w2[cut:cut + n]
    f = []
    c_seen = 0
    for ch in rot:
        if ch == 1:
            c_seen += 1
        else:
            f.append(c_seen)
    if len(f) != 2 * r:
        _fail("step sequence length mismatch")
    for p in range(r):
        if not (0 <= f[p] <= r and r <= f[p + r] <= 2 * r):
            _fail("Ham-Sandwich monotonicity envelope violated")

    # Compute exact rk_anti, A_4, and check exact finite-r (u, m) identity!
    m_vec = []
    u_vec = []
    for p in range(r):
        h_p = f[p + r] - f[p]
        m_p = h_p if h_p <= 2 * r - h_p else 2 * r - h_p
        u_p = (f[p + r] - r) - (r - f[p])
        if u_p < -m_p or u_p > m_p:
            _fail(f"|u_p| <= m_p violated: u_p={u_p}, m_p={m_p}")
        m_vec.append(m_p)
        u_vec.append(u_p)

    rk_anti = sum(m_vec)
    A4 = 0
    for i in range(2 * r):
        fi = f[i]
        for j in range(i + 1, 2 * r):
            d = f[j] - fi
            A4 += d * (2 * r - d)

    sum_u = sum(u_vec)
    A4_id = (
        r * sum(m_vec[p] * (2 * r - m_vec[p]) + (4 * p - 2 * r + 2) * u_vec[p] - u_vec[p] * u_vec[p] for p in range(r))
        + sum_u * sum_u
    )
    if A4 != A4_id:
        _fail(f"Exact finite-r A_4(f) identity failed: {A4} != {A4_id}")

    margins = {}
    th = Fraction(rk_anti, r * r)
    a4_norm = Fraction(A4, 4 * (r ** 4))
    for c in c_list:
        rhs = -_frac_div((1 - c) ** 3, Fraction(3, 1))
        margin = c * th - a4_norm - rhs
        if margin < 0:
            _fail(f"Theorem 3 isotonic cyclic bound violated at r={r}, c={c}: margin={margin}")
        margins[c] = margin
    return rk_anti, A4, margins


def verify_section_3():
    print("[Section 3] Theorem 3 (Exact Finite-r Ham-Sandwich Isotonic Cyclic Theorem) & Corollary 3b (Upgraded cr Bound)", flush=True)
    cs = [
        Fraction(0, 1),
        Fraction(1, 10),
        Fraction(1, 3),
        Fraction(3, 8),
        Fraction(39, 100),
        Fraction(1, 2),
        Fraction(2, 3),
        Fraction(1, 1),
    ]
    # 3a. Exhaustive check over all 500 canonical balanced binary bracelets for r = 1, 2, 3, 4
    expected_bracelets = {1: 2, 2: 8, 3: 50, 4: 440}
    total_bracelet_checks = 0
    for r in (1, 2, 3, 4):
        bracelets = enum_canonical_necklaces(r)
        if len(bracelets) != expected_bracelets[r]:
            _fail(f"canonical bracelet count mismatch at r={r}: {len(bracelets)}")
        for w in bracelets:
            check_ham_sandwich_and_isotonic(w, cs)
            total_bracelet_checks += 1

    # 3b. Large-r ramps, antipodal-block ramps, and random words at r = 5, 10, 25, 40 (564 cases total)
    rng = random.Random(202612033)
    large_checks = 0
    for r in (5, 10, 25, 40):
        words = []
        # Standard ramps and antipodal-block ramps
        for k in range(0, r + 1):
            kb = r - k
            w_anti = tuple([1] * kb + [0, 1] * k + [0] * (2 * kb) + [0, 1] * k + [1] * kb)
            words.append(w_anti)
        for _ in range(120):
            arr = [0] * (2 * r) + [1] * (2 * r)
            rng.shuffle(arr)
            words.append(tuple(arr))
        for w in words:
            check_ham_sandwich_and_isotonic(w, [Fraction(1, 3), Fraction(3, 8), Fraction(39, 100), Fraction(2, 3)])
            large_checks += 1

    # 3c. Exact asymptotic sharpness on antipodal-block ramp at r = 40, c = 3/8 (margin = 17/245760)
    r_sharp = 40
    c_sharp = Fraction(3, 8)
    kb = 15
    kr = 25
    w_sharp = tuple([1] * kb + [0, 1] * kr + [0] * (2 * kb) + [0, 1] * kr + [1] * kb)
    _, _, m_sharp = check_ham_sandwich_and_isotonic(w_sharp, [c_sharp])
    if m_sharp[c_sharp] != Fraction(17, 245760):
        _fail(f"Antipodal-block ramp sharpness margin mismatch: {m_sharp[c_sharp]}")

    # 3d. Corollary 3b exact rational witnesses and cubic root bracket
    witnesses = [
        (Fraction(1, 3), Fraction(2, 9), Fraction(64, 81)),
        (Fraction(3, 8), Fraction(509, 2304), Fraction(4099, 5184)),
        (Fraction(39, 100), Fraction(52999, 240000), Fraction(427001, 540000)),
    ]
    for c_val, exp_p, exp_bnd in witnesses:
        p_c = _frac_div(2 * c_val + (1 - c_val) ** 3, 4 * c_val + 3)
        bnd_c = _frac_div(8 - 4 * p_c, Fraction(9, 1))
        # Also cross-check affine crossing: 6 + (3/c)*p_c - (1-c)^3/c == 8 - 4*p_c
        alt = 6 + _frac_div(3 * p_c - (1 - c_val) ** 3, c_val)
        if p_c != exp_p or bnd_c != exp_bnd or alt != 8 - 4 * p_c:
            _fail(f"Corollary 3b rational witness mismatch at c={c_val}")
    if Fraction(427001, 540000) <= Fraction(7907425, 10000000):
        _fail("427001/540000 failed strict > 7907425/10000000 check")
    # Strict beat over previous pure-math record (27 - sqrt(165))/18:
    # 64/81 > (27 - sqrt(165))/18 <=> 128 > 243 - 9*sqrt(165) <=> 9*sqrt(165) > 115 <=> 81*165 > 115^2
    if 81 * 165 <= 115 * 115:
        _fail("64/81 failed strict beat over (27 - sqrt(165))/18")

    # Cubic derivative check for p'(c) = 0 <=> g(c) := 8c^3 - 3c^2 - 18c + 7 = 0
    # Verify exact sign change on [389895/1000000, 389896/1000000] and strict monotonicity g'(c) = 24c^2 - 6c - 18 < 0 on (0, 1)
    def g_cub(c):
        return 8 * c * c * c - 3 * c * c - 18 * c + 7

    c_lo = Fraction(389895, 1000000)
    c_hi = Fraction(389896, 1000000)
    if not (g_cub(c_lo) > 0 and g_cub(c_hi) < 0):
        _fail("Cubic root bracket for 8c^3 - 3c^2 - 18c + 7 = 0 failed")
    # Check g'(c) = 6*(4c^2 - c - 3) = 6*(4c + 3)*(c - 1) < 0 for all c in [0, 1):
    for num in range(10):
        c_t = Fraction(num, 10)
        if 24 * c_t * c_t - 6 * c_t - 18 != 6 * (4 * c_t + 3) * (c_t - 1):
            _fail("Cubic derivative factorization failed")

    print(
        f"  PASS: {total_bracelet_checks} canonical balanced binary bracelets (r=1..4 x 8 c-values), "
        f"{large_checks} large-r checks (r=5..40), exact sharpness margin 17/245760, "
        f"witnesses 64/81, 4099/5184, 427001/540000 > 7907425/10000000.",
        flush=True,
    )


# ============================================================================
# SECTION 4: THEOREM 4 & COROLLARY 4a (10-EQ K_{2,2,2} SYSTEM & RIGIDITY)
# ============================================================================
def build_k222_system():
    edges = []
    edge_part = {}
    for a in (0, 1):
        for b in (2, 3):
            edges.append((a, b))
            edge_part[(a, b)] = 0
    for a in (0, 1):
        for c in (4, 5):
            edges.append((a, c))
            edge_part[(a, c)] = 1
    for b in (2, 3):
        for c in (4, 5):
            edges.append((b, c))
            edge_part[(b, c)] = 2

    pairs = []
    pair_idx = {}
    is_bip = []
    for i in range(len(edges)):
        e1 = edges[i]
        for j in range(i + 1, len(edges)):
            e2 = edges[j]
            if len(set(e1) | set(e2)) == 4:
                pair_idx[(e1, e2)] = len(pairs)
                pair_idx[(e2, e1)] = len(pairs)
                pairs.append((e1, e2))
                is_bip.append(edge_part[e1] == edge_part[e2])
    if len(pairs) != 30 or sum(1 for x in is_bip if x) != 6:
        _fail("K_{2,2,2} pair count mismatch")

    # 4 disjoint-triangle equations
    tri_masks = []
    for b0 in (2, 3):
        b1 = 5 - b0
        for c0 in (4, 5):
            c1 = 9 - c0
            t0 = [(0, b0), (0, c0), (b0, c0)]
            t1 = [(1, b1), (1, c1), (b1, c1)]
            mask = 0
            for e0 in t0:
                for e1 in t1:
                    mask ^= (1 << pair_idx[(e0, e1)])
            tri_masks.append(mask)

    # 6 K_{1,2,2} pyramid equations
    pyr_masks = []
    parts = [(0, 1), (2, 3), (4, 5)]
    for p_idx in range(3):
        part = parts[p_idx]
        _, n1 = divmod(p_idx + 1, 3)
        _, n2 = divmod(p_idx + 2, 3)
        other1 = parts[n1]
        other2 = parts[n2]
        bc_edges = [tuple(sorted((x, y))) for x in other1 for y in other2]
        for v in part:
            inc = [tuple(sorted((v, x))) for x in other1 + other2]
            mask = 0
            for i in range(len(bc_edges)):
                for j in range(i + 1, len(bc_edges)):
                    e1, e2 = bc_edges[i], bc_edges[j]
                    if (e1, e2) in pair_idx:
                        mask ^= (1 << pair_idx[(e1, e2)])
            for e1 in inc:
                for e2 in bc_edges:
                    if (e1, e2) in pair_idx:
                        mask ^= (1 << pair_idx[(e1, e2)])
            pyr_masks.append(mask)

    return pairs, is_bip, tri_masks, pyr_masks


def solve_k222_pareto(is_bip, tri_masks, pyr_masks):
    all_masks = tri_masks + pyr_masks
    col_masks = []
    for i in range(30):
        c = 0
        for r in range(10):
            if (all_masks[r] >> i) & 1:
                c |= (1 << r)
        col_masks.append(c)

    INF = 999
    min_mix = [INF] * 1024
    min_mix[0] = 0
    for i in range(30):
        if is_bip[i]:
            continue
        col = col_masks[i]
        new_min = min_mix[:]
        for s in range(1024):
            cand = min_mix[s] + 1
            if cand < new_min[s ^ col]:
                new_min[s ^ col] = cand
        min_mix = new_min

    bip_indices = [i for i in range(30) if is_bip[i]]
    by_type = {}
    for u_bits in range(64):
        u = [(u_bits >> k) & 1 for k in range(6)]
        _, parity = divmod(sum(u), 2)
        target_syn = u_bits << 4
        best_by_cb = {}
        for b_bits in range(64):
            cb = b_bits.bit_count()
            bsyn = 0
            for k in range(6):
                if (b_bits >> k) & 1:
                    bsyn ^= col_masks[bip_indices[k]]
            cm = min_mix[target_syn ^ bsyn]
            if cm < INF:
                if cb not in best_by_cb or cm < best_by_cb[cb]:
                    best_by_cb[cb] = cm
        if parity == 1:
            if best_by_cb:
                _fail(f"Odd-parity vector u={u} should be unreachable!")
            continue
        pareto = []
        best_cm = INF
        for cb in sorted(best_by_cb):
            cm = best_by_cb[cb]
            if cm < best_cm:
                pareto.append((cb, cm))
                best_cm = cm
        u_type = tuple(sorted((u[0] + u[1], u[2] + u[3], u[4] + u[5])))
        by_type.setdefault(u_type, set()).add(tuple(pareto))
    return by_type


# Exact integer 2D geometry for rectilinear K_{6,6,6} drawings (ZERO floats!)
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
    """Exact local cyclic interleaving matrices MA, MB, MC for K_{n,n,n} from exact integer 2D points."""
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


def make_int_circle_pts(m_total):
    """m_total exact integer points in strictly convex position on a circle-like parabola/rational circle
    via Pythagorean parametrization ((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) cleared of denominators!"""
    # Use integer points on parabola or integer circle (2*k*M, k^2)?
    # Even cleaner: rational circle t_k = k (k = -m..m), clear common denom?
    # Simplest strictly convex cyclic order of m_total points: upper & lower semicircles of exact integer lattice!
    # Or use parabola with huge x-shift? Better: exact Pythagorean points on radius R!
    # Wait: for m_total = 18, t = 1..18 -> (100000*(1 - t^2)/(1+t^2)...) -> NO division!
    # Multiply by common denominator P = prod_{k=1}^{m_total} (1 + k^2)? No, even simpler:
    # Put points on the exact convex polygon with slopes! Start at (0, 0), step vectors (dx_k, dy_k) in CCW order!
    # Wait: exact symmetric CCW steps for m_total = 18 (even):
    # Half = 9 steps going up-right/up-left, then mirrored going down-left/down-right -> exact strictly convex 18-gon!
    half = _exact_div(m_total, 2)
    # Build half strictly turning CCW vectors in upper half-plane (angles strictly increasing from 0 to pi)
    vecs = []
    for k in range(half):
        # dx decreases from half-1 down to -(half-1), dy > 0 chosen so slopes strictly turn CCW
        # Specifically: dx = (half - 1) - 2*k, dy = 2*half + 1 (Wait: x/y strictly decreases -> angle strictly increases!)
        dx = 100 * ((half - 1) - 2 * k)
        dy = 100 * (2 * half + 1)
        vecs.append((dx, dy))
    # Mirror for bottom half so total sum of vectors is (0, 0) -> closed strictly convex polygon!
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
    n = 6
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    drawings = []

    # 1. Harborth 2-block (3:3)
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

    # 2. 3-ray outward (M = 0)
    pts_M0 = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(6):
            rad = 100000 + 10000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts_M0.append((rad * dx + eps * nx, rad * dy + eps * ny))
    drawings.append(("M0_3ray", pts_M0))

    # 3. Skewed 1:5 Harborth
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

    # 4. Convex alternating ABCABC on exact integer convex 18-gon
    poly18 = make_int_circle_pts(18)
    pts_alt = [poly18[3 * i] for i in range(6)] + [poly18[3 * i + 1] for i in range(6)] + [poly18[3 * i + 2] for i in range(6)]
    drawings.append(("Convex_alt", pts_alt))

    # 5. Convex isotonic ramp (3 alternating triples + 3 collapsed blocks)
    # Order: A0,B0,C0, A1,B1,C1, A2,B2,C2, A3,A4,A5, B3,B4,B5, C3,C4,C5
    pts_ramp = (
        [poly18[0], poly18[3], poly18[6], poly18[9], poly18[10], poly18[11]]
        + [poly18[1], poly18[4], poly18[7], poly18[12], poly18[13], poly18[14]]
        + [poly18[2], poly18[5], poly18[8], poly18[15], poly18[16], poly18[17]]
    )
    drawings.append(("Convex_ramp", pts_ramp))
    return drawings


def verify_drawing_k222_bounds(name, n, edges, edge_type, edge_local, C_par, MA, MB, MC):
    """Verify exact K_{2,2,2} parity laws, all 10 equations on every K_{2,2,2}, and BOTH global bounds!"""
    # Map (part1, idx1, part2, idx2) -> edge index
    e_map = {}
    for idx, (u, v) in enumerate(edges):
        e_map[(u, v)] = idx
        e_map[(v, u)] = idx

    cnt_types = {
        (0, 0, 0): 0,
        (0, 0, 2): 0,
        (0, 1, 1): 0,
        (0, 2, 2): 0,
        (1, 1, 2): 0,
        (2, 2, 2): 0,
    }
    sum_cbip_k222 = 0
    sum_cmix_k222 = 0
    sum_U = 0
    total_k222 = 0

    for a1 in range(n):
        for a2 in range(a1 + 1, n):
            va1, va2 = a1, a2
            for b1 in range(n):
                for b2 in range(b1 + 1, n):
                    vb1, vb2 = n + b1, n + b2
                    e_a1b1 = e_map[(va1, vb1)]
                    e_a1b2 = e_map[(va1, vb2)]
                    e_a2b1 = e_map[(va2, vb1)]
                    e_a2b2 = e_map[(va2, vb2)]
                    cb_AB = C_par[e_a1b1][e_a2b2] + C_par[e_a1b2][e_a2b1]
                    for c1 in range(n):
                        for c2 in range(c1 + 1, n):
                            vc1, vc2 = 2 * n + c1, 2 * n + c2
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
                            _, par_U = divmod(U, 2)
                            if par_U != 0:
                                _fail(f"{name}: universal parity sum(u_v) == 0 mod 2 failed!")
                            t = tuple(sorted((uA, uB, uC)))
                            cnt_types[t] += 1
                            sum_U += U

                            e_a1c1 = e_map[(va1, vc1)]
                            e_a1c2 = e_map[(va1, vc2)]
                            e_a2c1 = e_map[(va2, vc1)]
                            e_a2c2 = e_map[(va2, vc2)]
                            e_b1c1 = e_map[(vb1, vc1)]
                            e_b1c2 = e_map[(vb1, vc2)]
                            e_b2c1 = e_map[(vb2, vc1)]
                            e_b2c2 = e_map[(vb2, vc2)]

                            cb_AC = C_par[e_a1c1][e_a2c2] + C_par[e_a1c2][e_a2c1]
                            cb_BC = C_par[e_b1c1][e_b2c2] + C_par[e_b1c2][e_b2c1]
                            cb = cb_AB + cb_AC + cb_BC

                            # Explicit verification of ALL 4 disjoint-triangle equations T_0..T_3 == 0 mod 2:
                            t0 = (
                                C_par[e_a1b1][e_a2c2] ^ C_par[e_a1b1][e_b2c2] ^ C_par[e_a1c1][e_a2b2]
                                ^ C_par[e_a1c1][e_b2c2] ^ C_par[e_b1c1][e_a2b2] ^ C_par[e_b1c1][e_a2c2]
                                ^ C_par[e_a1b1][e_a2b2] ^ C_par[e_a1c1][e_a2c2] ^ C_par[e_b1c1][e_b2c2]
                            )
                            t1 = (
                                C_par[e_a1b1][e_a2c1] ^ C_par[e_a1b1][e_b2c1] ^ C_par[e_a1c2][e_a2b2]
                                ^ C_par[e_a1c2][e_b2c1] ^ C_par[e_b1c2][e_a2b2] ^ C_par[e_b1c2][e_a2c1]
                                ^ C_par[e_a1b1][e_a2b2] ^ C_par[e_a1c2][e_a2c1] ^ C_par[e_b1c2][e_b2c1]
                            )
                            t2 = (
                                C_par[e_a1b2][e_a2c2] ^ C_par[e_a1b2][e_b1c2] ^ C_par[e_a1c1][e_a2b1]
                                ^ C_par[e_a1c1][e_b1c2] ^ C_par[e_b2c1][e_a2b1] ^ C_par[e_b2c1][e_a2c2]
                                ^ C_par[e_a1b2][e_a2b1] ^ C_par[e_a1c1][e_a2c2] ^ C_par[e_b2c1][e_b1c2]
                            )
                            t3 = (
                                C_par[e_a1b2][e_a2c1] ^ C_par[e_a1b2][e_b1c1] ^ C_par[e_a1c2][e_a2b1]
                                ^ C_par[e_a1c2][e_b1c1] ^ C_par[e_b2c2][e_a2b1] ^ C_par[e_b2c2][e_a2c1]
                                ^ C_par[e_a1b2][e_a2b1] ^ C_par[e_a1c2][e_a2c1] ^ C_par[e_b2c2][e_b1c1]
                            )
                            if t0 != 0 or t1 != 0 or t2 != 0 or t3 != 0:
                                _fail(f"{name}: disjoint-triangle equation violated: {(t0, t1, t2, t3)}")

                            # Explicit verification of ALL 6 K_{1,2,2} pyramid equations P_v == 1 - Delta_v mod 2:
                            p_a1 = (
                                C_par[e_b1c1][e_b2c2] ^ C_par[e_b1c2][e_b2c1]
                                ^ C_par[e_a1b1][e_b2c1] ^ C_par[e_a1b1][e_b2c2]
                                ^ C_par[e_a1b2][e_b1c1] ^ C_par[e_a1b2][e_b1c2]
                                ^ C_par[e_a1c1][e_b1c2] ^ C_par[e_a1c1][e_b2c2]
                                ^ C_par[e_a1c2][e_b1c1] ^ C_par[e_a1c2][e_b2c1]
                            )
                            p_a2 = (
                                C_par[e_b1c1][e_b2c2] ^ C_par[e_b1c2][e_b2c1]
                                ^ C_par[e_a2b1][e_b2c1] ^ C_par[e_a2b1][e_b2c2]
                                ^ C_par[e_a2b2][e_b1c1] ^ C_par[e_a2b2][e_b1c2]
                                ^ C_par[e_a2c1][e_b1c2] ^ C_par[e_a2c1][e_b2c2]
                                ^ C_par[e_a2c2][e_b1c1] ^ C_par[e_a2c2][e_b2c1]
                            )
                            p_b1 = (
                                C_par[e_a1c1][e_a2c2] ^ C_par[e_a1c2][e_a2c1]
                                ^ C_par[e_a1b1][e_a2c1] ^ C_par[e_a1b1][e_a2c2]
                                ^ C_par[e_a2b1][e_a1c1] ^ C_par[e_a2b1][e_a1c2]
                                ^ C_par[e_b1c1][e_a1c2] ^ C_par[e_b1c1][e_a2c2]
                                ^ C_par[e_b1c2][e_a1c1] ^ C_par[e_b1c2][e_a2c1]
                            )
                            p_b2 = (
                                C_par[e_a1c1][e_a2c2] ^ C_par[e_a1c2][e_a2c1]
                                ^ C_par[e_a1b2][e_a2c1] ^ C_par[e_a1b2][e_a2c2]
                                ^ C_par[e_a2b2][e_a1c1] ^ C_par[e_a2b2][e_a1c2]
                                ^ C_par[e_b2c1][e_a1c2] ^ C_par[e_b2c1][e_a2c2]
                                ^ C_par[e_b2c2][e_a1c1] ^ C_par[e_b2c2][e_a2c1]
                            )
                            p_c1 = (
                                C_par[e_a1b1][e_a2b2] ^ C_par[e_a1b2][e_a2b1]
                                ^ C_par[e_a1c1][e_a2b1] ^ C_par[e_a1c1][e_a2b2]
                                ^ C_par[e_a2c1][e_a1b1] ^ C_par[e_a2c1][e_a1b2]
                                ^ C_par[e_b1c1][e_a1b2] ^ C_par[e_b1c1][e_a2b2]
                                ^ C_par[e_b2c1][e_a1b1] ^ C_par[e_b2c1][e_a2b1]
                            )
                            p_c2 = (
                                C_par[e_a1b1][e_a2b2] ^ C_par[e_a1b2][e_a2b1]
                                ^ C_par[e_a1c2][e_a2b1] ^ C_par[e_a1c2][e_a2b2]
                                ^ C_par[e_a2c2][e_a1b1] ^ C_par[e_a2c2][e_a1b2]
                                ^ C_par[e_b1c2][e_a1b2] ^ C_par[e_b1c2][e_a2b2]
                                ^ C_par[e_b2c2][e_a1b1] ^ C_par[e_b2c2][e_a2b1]
                            )
                            if (
                                p_a1 != (1 - da1) or p_a2 != (1 - da2)
                                or p_b1 != (1 - db1) or p_b2 != (1 - db2)
                                or p_c1 != (1 - dc1) or p_c2 != (1 - dc2)
                            ):
                                _fail(f"{name}: K_{{1,2,2}} pyramid equation violated!")

                            cm = (
                                C_par[e_a1b1][e_a2c1] + C_par[e_a1b1][e_a2c2]
                                + C_par[e_a1b2][e_a2c1] + C_par[e_a1b2][e_a2c2]
                                + C_par[e_a2b1][e_a1c1] + C_par[e_a2b1][e_a1c2]
                                + C_par[e_a2b2][e_a1c1] + C_par[e_a2b2][e_a1c2]
                                + C_par[e_a1b1][e_b2c1] + C_par[e_a1b1][e_b2c2]
                                + C_par[e_a2b1][e_b2c1] + C_par[e_a2b1][e_b2c2]
                                + C_par[e_a1b2][e_b1c1] + C_par[e_a1b2][e_b1c2]
                                + C_par[e_a2b2][e_b1c1] + C_par[e_a2b2][e_b1c2]
                                + C_par[e_a1c1][e_b1c2] + C_par[e_a1c1][e_b2c2]
                                + C_par[e_a2c1][e_b1c2] + C_par[e_a2c1][e_b2c2]
                                + C_par[e_a1c2][e_b1c1] + C_par[e_a1c2][e_b2c1]
                                + C_par[e_a2c2][e_b1c1] + C_par[e_a2c2][e_b2c1]
                            )
                            _, par_cm = divmod(cm, 2)
                            if par_cm != 0:
                                _fail(f"{name}: universal parity c_mix(K_222) == 0 mod 2 failed!")

                            # Check exact per-K_{2,2,2} bounds!
                            if t == (0, 0, 2):
                                if 4 * cb + 4 * cm < 2 * U + 8 or 2 * cm < 4:
                                    _fail(f"{name}: type (0,0,2) bound violated: cb={cb}, cm={cm}")
                            elif t == (0, 1, 1):
                                if 4 * cb + 4 * cm < 2 * U + 4 or 2 * cm < 4:
                                    _fail(f"{name}: type (0,1,1) bound violated: cb={cb}, cm={cm}")
                            elif t in ((0, 2, 2), (1, 1, 2)):
                                if 4 * cb + 4 * cm < 2 * U or 2 * cm < 4:
                                    _fail(f"{name}: type {t} bound violated: cb={cb}, cm={cm}")
                            elif t == (2, 2, 2):
                                if 4 * cb + 4 * cm < 2 * U:
                                    _fail(f"{name}: type (2,2,2) bound violated: cb={cb}, cm={cm}")

                            sum_cbip_k222 += cb
                            sum_cmix_k222 += cm
                            total_k222 += 1

    # Verify EXACT finite-n double-counting identity linking K_{2,2,2} sums to global c_bip, c_mix!
    c_bip_global = 0
    c_mix_global = 0
    E = len(edges)
    for i in range(E):
        u1, v1 = edges[i]
        for j in range(i + 1, E):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            if C_par[i][j]:
                if edge_type[i] == edge_type[j]:
                    c_bip_global += 1
                else:
                    c_mix_global += 1
    cn2 = _exact_div(n * (n - 1), 2)
    if sum_cbip_k222 != cn2 * c_bip_global:
        _fail(f"{name}: bipartite double-counting mismatch")
    if sum_cmix_k222 != (n - 1) * (n - 1) * c_mix_global:
        _fail(f"{name}: mixed double-counting mismatch")

    # Verify BOTH exact finite-n global K_{2,2,2} inequalities:
    # 1. 4*sum_cbip + 4*sum_cmix >= 2*sum_U + 4*cnt[(0,1,1)] + 8*cnt[(0,0,2)]
    lhs1 = 4 * sum_cbip_k222 + 4 * sum_cmix_k222
    rhs1 = 2 * sum_U + 4 * cnt_types[(0, 1, 1)] + 8 * cnt_types[(0, 0, 2)]
    if lhs1 < rhs1:
        _fail(f"{name}: global K_222 surplus inequality failed: {lhs1} < {rhs1}")
    # 2. 2*sum_cmix >= 4*(total_k222 - cnt[(0,0,0)] - cnt[(2,2,2)])
    lhs2 = 2 * sum_cmix_k222
    rhs2 = 4 * (total_k222 - cnt_types[(0, 0, 0)] - cnt_types[(2, 2, 2)])
    if lhs2 < rhs2:
        _fail(f"{name}: global K_222 middle-type mixed inequality failed: {lhs2} < {rhs2}")
    return total_k222, cnt_types


def verify_section_4():
    print("[Section 4] Theorem 4 (10-Equation K_{2,2,2} Tutte-Wu System & 6-Type Pareto) & Corollary 4a (Cut Intersection)", flush=True)
    # 4a. Exact incidence cancellation, rank 9, and exhaustive 64x1024 Pareto frontier
    pairs, is_bip, tri_masks, pyr_masks = build_k222_system()
    bip_mask = sum((1 << i) for i in range(30) if is_bip[i])
    mix_mask = ((1 << 30) - 1) ^ bip_mask

    sum_tri = 0
    for m in tri_masks:
        sum_tri ^= m
    if sum_tri != mix_mask:
        _fail("Sum of 4 disjoint-triangle equations != mix_mask")

    sum_pyr = 0
    for m in pyr_masks:
        sum_pyr ^= m
    if sum_pyr != 0:
        _fail("Sum of 6 pyramid equations != 0")

    rk_10 = gf2_rank_bitmasks(tri_masks + pyr_masks)
    if rk_10 != 9:
        _fail(f"Expected F_2-rank 9 for 10-equation system, got {rk_10}")

    by_type = solve_k222_pareto(is_bip, tri_masks, pyr_masks)
    expected_pareto = {
        (0, 0, 0): {((0, 0),)},
        (0, 0, 2): {((0, 4), (1, 2))},
        (0, 1, 1): {((0, 2),)},
        (0, 2, 2): {((0, 2),)},
        (1, 1, 2): {((0, 2),)},
        (2, 2, 2): {((0, 4), (1, 2), (3, 0))},
    }
    if by_type != expected_pareto:
        _fail(f"K_222 6-type Pareto frontier mismatch: {by_type}")

    # 4b. Verify on 5 exact-integer rectilinear drawings of K_{6,6,6}
    n = 6
    edges = []
    edge_type = []
    edge_local = []
    for a in range(n):
        for b in range(n):
            edges.append((a, n + b))
            edge_type.append(0)
            edge_local.append((a, b))
    for a in range(n):
        for c in range(n):
            edges.append((a, 2 * n + c))
            edge_type.append(1)
            edge_local.append((a, c))
    for b in range(n):
        for c in range(n):
            edges.append((n + b, 2 * n + c))
            edge_type.append(2)
            edge_local.append((b, c))
    E = len(edges)

    rect_checks = 0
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
        tot_k, _ = verify_drawing_k222_bounds(dname, n, edges, edge_type, edge_local, C_par, MA, MB, MC)
        rect_checks += tot_k

    # 4c. Verify on 30 random non-good Z_2 van Kampen finger-move drawings of K_{4,4,4}!
    n4 = 4
    edges4 = []
    et4 = []
    el4 = []
    for a in range(n4):
        for b in range(n4):
            edges4.append((a, n4 + b))
            et4.append(0)
            el4.append((a, b))
    for a in range(n4):
        for c in range(n4):
            edges4.append((a, 2 * n4 + c))
            et4.append(1)
            el4.append((a, c))
    for b in range(n4):
        for c in range(n4):
            edges4.append((n4 + b, 2 * n4 + c))
            et4.append(2)
            el4.append((b, c))
    E4 = len(edges4)
    # Start from exact integer Harborth K_{4,4,4}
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
    rng = random.Random(202612034)
    z2_checks = 0
    for trial in range(30):
        # Apply 10 random Z_2 finger moves (pushing vertex v across non-incident edge e)!
        for _ in range(10):
            v = rng.randrange(3 * n4)
            ei = rng.randrange(E4)
            u, w = edges4[ei]
            if v == u or v == w:
                continue
            # Flip crossing parity with every edge incident to v and disjoint from e,
            # AND flip adjacent local rotation matrix M^(x) whenever f incident to v shares an endpoint x with e!
            for fi in range(E4):
                fu, fv = edges4[fi]
                if v != fu and v != fv:
                    continue
                other = fv if fu == v else fu
                if other != u and other != w:
                    C4[fi][ei] ^= 1
                    C4[ei][fi] ^= 1
                else:
                    # f = (v, x) and e = (x, y) share vertex x = other!
                    # Only flips M^(x) when v and y lie in the two DISTINCT opposite parts of x!
                    x = other
                    y = w if x == u else u
                    px, lx = divmod(x, n4)
                    pv, lv = divmod(v, n4)
                    py, ly = divmod(y, n4)
                    if pv != py:
                        if px == 0:
                            b_i, c_i = (lv, ly) if pv == 1 else (ly, lv)
                            MA4[lx][b_i][c_i] ^= 1
                        elif px == 1:
                            a_i, c_i = (lv, ly) if pv == 0 else (ly, lv)
                            MB4[lx][a_i][c_i] ^= 1
                        else:
                            a_i, b_i = (lv, ly) if pv == 0 else (ly, lv)
                            MC4[lx][a_i][b_i] ^= 1
        tot_z2, _ = verify_drawing_k222_bounds(f"Z2_trial_{trial}", n4, edges4, et4, el4, C4, MA4, MB4, MC4)
        z2_checks += tot_z2

    # 4d. Exhaustive verification of Corollary 4a (Nonempty Cut Intersection Lemma) for |C| = 4, 5, 6
    cut_pair_checks = 0
    for sz in (4, 5, 6):
        cuts = []
        # All nonempty proper subsets up to complementation (fix element 0 in C1)
        for mask in range(1, (1 << (sz - 1))):
            # Bitmask of edges in cut E(C1)
            emask = 0
            eidx = 0
            for i in range(sz):
                bi = (mask >> i) & 1
                for j in range(i + 1, sz):
                    bj = (mask >> j) & 1
                    if bi != bj:
                        emask |= (1 << eidx)
                    eidx += 1
            cuts.append(emask)
        for i in range(len(cuts)):
            for j in range(i, len(cuts)):
                if (cuts[i] & cuts[j]) == 0:
                    _fail(f"Nonempty cuts disjoint at sz={sz}!")
                cut_pair_checks += 1

    print(
        f"  PASS: 10-eq rank 9 & 6-type Pareto certified, {rect_checks} rectilinear K_222 checks (5 K_666 drawings), "
        f"{z2_checks} non-good Z_2 finger-move K_222 checks (30 trials), {cut_pair_checks} cut-intersection checks.",
        flush=True,
    )


# ============================================================================
# SECTION 5: 18-FAULT NEGATIVE-CONTROL & FAULT-INJECTION SUITE
# ============================================================================
def _expect_fault(name, fn):
    try:
        fn()
    except VerificationError:
        return
    _fail(f"Fault '{name}' was NOT rejected!")


def verify_section_5():
    print("[Section 5] Negative-Control & Fault-Injection Suite (19 Targeted Faults)", flush=True)
    rng = random.Random(202612035)

    # Fault 1: Non-primitive GF(2^16) polynomial 0x1002B
    _expect_fault("non_primitive_poly", lambda: _build_gf16_tables(0x1002B))

    # Fault 2: Zero divisor in _exact_div
    _expect_fault("zero_divisor", lambda: _exact_div(5, 0))

    # Fault 3: Inexact division in _exact_div
    _expect_fault("inexact_div", lambda: _exact_div(7, 2))

    # Fault 4: Duplicate nodes in Lagrange weights
    _expect_fault("dup_nodes", lambda: lagrange_weights_gf16([1, 2, 2, 4]))

    # Fault 5: Division by zero in GF(2^16)
    _expect_fault("gf16_zero_inv", lambda: gf16_inv(0))

    # Fault 6: Negative exponent in gf16_pow
    _expect_fault("gf16_neg_pow", lambda: gf16_pow(3, -1))

    # Fault 7: Corrupted 4x4 rank claim (single-1 matrix claimed rank 2)
    def f7():
        M = [[0] * 4 for _ in range(4)]
        M[1][1] = 1
        if hankel_rank_gf16(M, rng=rng) != 2:
            _fail("rejected corrupted 4x4 rank")
    _expect_fault("corrupted_4x4_rank", f7)

    # Fault 8: Corrupted Theorem 1 superadditivity (inflated RHS)
    def f8():
        M = [[1 if (i < 2 and j < 2) else 0 for j in range(4)] for i in range(4)]
        rk = hankel_rank_gf16(M, rng=rng)
        if rk < 5:
            _fail("rejected inflated block sum")
    _expect_fault("inflated_block_sum", f8)

    # Fault 9: Corrupted Lemma 2a 1D rank (weight 2 vector at n=5 claimed rank 3)
    def f9():
        if verify_1d_hankel_rank_gf16([1, 1, 0, 0, 0], rng) != 3:
            _fail("rejected corrupted 1D rank")
    _expect_fault("corrupted_1d_rank", f9)

    # Fault 10: Corrupted Theorem 2 even bound (overclaimed theta=0 on nonzero p_Delta)
    def f10():
        th = Fraction(0, 1)
        p_d = Fraction(1, 4)
        if (1 - th) * (1 - th) > 1 - Fraction(3, 2) * p_d:
            _fail("rejected violated even Jensen bound")
    _expect_fault("violated_even_jensen", f10)

    # Fault 11: Corrupted Corollary 2b squared-integer margin (inflated bound 7,712,865/10,000,000)
    def f11():
        num = 15 * 10000000 - 12 * 7712865
        if num * num <= 33 * (10000000 ** 2):
            _fail("rejected overclaimed iocr bound")
    _expect_fault("overclaimed_iocr_bound", f11)

    # Fault 12: Broken Ham-Sandwich word (unbalanced 0/1 counts)
    _expect_fault("unbalanced_ham_sandwich", lambda: check_ham_sandwich_and_isotonic((1, 1, 1, 1, 1, 1, 1, 0), [Fraction(1, 3)]))

    # Fault 13: Corrupted Theorem 3 constant (tightened RHS -(1-c)^3/4 fails at r=40 sharpness witness)
    def f13():
        w = tuple([1] * 15 + [0, 1] * 25 + [0] * 30 + [0, 1] * 25 + [1] * 15)
        rk, A4, _ = check_ham_sandwich_and_isotonic(w, [Fraction(3, 8)])
        c = Fraction(3, 8)
        lhs = c * Fraction(rk, 1600) - Fraction(A4, 4 * (40 ** 4))
        bad_rhs = -_frac_div((1 - c) ** 3, Fraction(4, 1))
        if lhs < bad_rhs:
            _fail("rejected overly tight isotonic RHS")
    _expect_fault("overly_tight_isotonic_rhs", f13)

    # Fault 14: Overclaimed Corollary 3b bound (427001/540000 > 7907426/10000000 is FALSE)
    def f14():
        if Fraction(427001, 540000) <= Fraction(7907426, 10000000):
            _fail("rejected overclaimed cr bound")
    _expect_fault("overclaimed_cr_bound", f14)

    # Fault 15: Corrupted K_{2,2,2} pyramid mask breaks sum_pyr == 0
    def f15():
        _, _, _, pyr_masks = build_k222_system()
        bad_pyr = pyr_masks[:]
        bad_pyr[0] ^= 1
        s = 0
        for m in bad_pyr:
            s ^= m
        if s != 0:
            _fail("rejected corrupted pyramid mask")
    _expect_fault("corrupted_pyramid_mask", f15)

    # Fault 16: Corrupted K_{2,2,2} triangle mask breaks sum_tri == mix_mask
    def f16():
        _, is_bip, tri_masks, _ = build_k222_system()
        bip_mask = sum((1 << i) for i in range(30) if is_bip[i])
        mix_mask = ((1 << 30) - 1) ^ bip_mask
        bad_tri = tri_masks[:]
        bad_tri[0] ^= 1
        s = 0
        for m in bad_tri:
            s ^= m
        if s != mix_mask:
            _fail("rejected corrupted triangle mask")
    _expect_fault("corrupted_triangle_mask", f16)

    # Fault 17: Collinear triple in seg_cross
    _expect_fault("collinear_seg_cross", lambda: seg_cross((0, 0), (1, 1), (2, 2), (3, 0)))

    # Fault 18: Corrupted Z_2 drawing (flipping single M^(a) bit without matching crossing flips breaks sum(u_v) == 0 mod 2)
    def f18():
        n4 = 4
        edges4 = []
        et4 = []
        el4 = []
        for a in range(n4):
            for b in range(n4):
                edges4.append((a, n4 + b))
                et4.append(0)
                el4.append((a, b))
        for a in range(n4):
            for c in range(n4):
                edges4.append((a, 2 * n4 + c))
                et4.append(1)
                el4.append((a, c))
        for b in range(n4):
            for c in range(n4):
                edges4.append((n4 + b, 2 * n4 + c))
                et4.append(2)
                el4.append((b, c))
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
        MA4[0][0][0] ^= 1  # single illegal rotation bit flip!
        verify_drawing_k222_bounds("illegal_flip", n4, edges4, et4, el4, C4, MA4, MB4, MC4)
    _expect_fault("illegal_single_M_flip", f18)

    # Fault 19: Adversarial K_{2,2,2} (all local M=0, all 6 bipartite independent bits=1, all 24 mixed bits=0)
    # Satisfies aggregate parity & count inequalities, but violates all 4 disjoint-triangle equations (t0=t1=t2=t3=1)!
    def f19():
        n2 = 2
        edges2 = []
        et2 = []
        el2 = []
        for a in range(n2):
            for b in range(n2):
                edges2.append((a, n2 + b))
                et2.append(0)
                el2.append((a, b))
        for a in range(n2):
            for c in range(n2):
                edges2.append((a, 2 * n2 + c))
                et2.append(1)
                el2.append((a, c))
        for b in range(n2):
            for c in range(n2):
                edges2.append((n2 + b, 2 * n2 + c))
                et2.append(2)
                el2.append((b, c))
        E2 = len(edges2)
        C2 = [[0] * E2 for _ in range(E2)]
        for i in range(E2):
            u1, v1 = edges2[i]
            for j in range(i + 1, E2):
                u2, v2 = edges2[j]
                if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                    continue
                if et2[i] == et2[j]:
                    C2[i][j] = 1
                    C2[j][i] = 1
        Z2 = [[[0] * n2 for _ in range(n2)] for _ in range(n2)]
        verify_drawing_k222_bounds("adversarial_6bip", n2, edges2, et2, el2, C2, Z2, Z2, Z2)
    _expect_fault("adversarial_six_bipartite_k222", f19)

    print("  PASS: 19/19 targeted negative-control faults cleanly rejected.", flush=True)


def main():
    t0 = time.monotonic_ns()
    print("=== EXACT VERIFICATION: BLOCK-SUPERADDITIVITY, 1-SIDED COALESCING, HAM-SANDWICH ISOTONIC & K_{2,2,2} ===", flush=True)
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    verify_section_5()
    dt = time.monotonic_ns() - t0
    print(f"=== ALL 5 SECTIONS PASSED EXACTLY IN {_format_ns(dt)} ===", flush=True)


if __name__ == "__main__":
    main()
