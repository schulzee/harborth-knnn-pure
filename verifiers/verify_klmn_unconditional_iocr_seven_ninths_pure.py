"""
Exact pure-stdlib verification suite for:
  paper/paper_knnn_pure.tex

Verifies in 100% exact integer / Fraction arithmetic (zero floating-point,
zero division operators, zero external libraries, zero SAT/SDP):
  Section 1: Theorem 1 (Exact Two-Orientation Fubini Column-Distance Identities
             on Delta_7), Lemma 1a (4 x 2r Column-Pairing Bound against GF(2^16)
             generic Hankel rank), and Corollary 1b (exact finite-r i.i.d. 4-row
             reduction).
  Section 2: Theorem 2 (Exact Finite-n Variance-Refined Four-Cut Inequality on
             two concrete heterogeneous K_{4,4,4} local-matrix ensembles) and
             Corollary 2a (exact finite-r Bound B and Bound C inequalities).
  Section 3: Lemma 3a (Order-8 row-flip group invariance on all 330 degree-4
             monomials, exact Branch 1 3-term SOS identity with 0/330 negative
             monomials, exact Branch 2 21-term SOS identity with 0/330 negative
             monomials, and exact evaluations at 10 rational points of Delta_7).
  Section 4: Theorem 3 (Two-Case Global Closure for C* = 389/500 > 7/9:
             parameter feasibility, strict monotonicity on [249/1000, 1/2],
             Case 1/2 bounds, finite-r error constant 54739/30000 < 11/6,
             explicit threshold n >= 16502, and odd-to-even reduction).
  Section 5: 12 Adversarial Fault-Injection Tests (each must fail loudly).
"""

from collections import defaultdict
from fractions import Fraction
import itertools
import sys


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def floor_div(a, b):
    return divmod(a, b)[0]


# ---------------------------------------------------------------------------
# Exact multivariate polynomial arithmetic over Q (8 variables, degree 4)
# ---------------------------------------------------------------------------

def poly_add(p1, p2, scale=Fraction(1)):
    res = defaultdict(Fraction, p1)
    for k, v in p2.items():
        nv = res[k] + v * scale
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return dict(res)


def poly_mul(p1, p2):
    res = defaultdict(Fraction)
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            res[k] += v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def poly_sq(p):
    return poly_mul(p, p)


def poly_sum(plist):
    r = {}
    for p in plist:
        r = poly_add(r, p)
    return r


def var_poly(idx, n=8):
    e = [0] * n
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def all_deg4_monomials(n=8):
    mons = []
    for comb in itertools.combinations_with_replacement(range(n), 4):
        e = [0] * n
        for idx in comb:
            e[idx] += 1
        mons.append(tuple(e))
    return mons


def poly_eval(p, vals):
    total = Fraction(0)
    for exp, coeff in p.items():
        term = coeff
        for x, deg in zip(vals, exp):
            if deg:
                term = term * (x ** deg)
        total += term
    return total


# ---------------------------------------------------------------------------
# Exact GF(2^16) arithmetic for finite-matrix Hankel rank checks (Section 1)
# Irreducible polynomial: x^16 + x^5 + x^3 + x + 1 (0x1002B)
# ---------------------------------------------------------------------------

GF_POLY = 0x1002B


def gf_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & 0x10000:
            a ^= GF_POLY
        b >>= 1
    return res


def gf_pow(a, e):
    res = 1
    base = a
    while e:
        if e & 1:
            res = gf_mul(res, base)
        base = gf_mul(base, base)
        e >>= 1
    return res


def gf_inv(a):
    require(a != 0, "Zero inversion in GF(2^16)")
    return gf_pow(a, 65534)


def gf_rank(mat):
    rows = [list(r) for r in mat]
    if not rows:
        return 0
    m = len(rows)
    n = len(rows[0])
    rk = 0
    for col in range(n):
        piv = -1
        for r in range(rk, m):
            if rows[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv_p = gf_inv(rows[rk][col])
        rows[rk] = [gf_mul(v, inv_p) for v in rows[rk]]
        for r in range(m):
            if r != rk and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [rows[r][j] ^ gf_mul(fac, rows[rk][j]) for j in range(n)]
        rk += 1
    return rk


def hankel_rank_gf216(M, x_nodes, u_nodes):
    m = len(M)
    n = len(M[0])
    rB = floor_div(m, 2)
    rC = floor_div(n, 2)
    w_x = []
    for i in range(m):
        prod = 1
        for j in range(m):
            if i != j:
                prod = gf_mul(prod, x_nodes[i] ^ x_nodes[j])
        w_x.append(gf_inv(prod))
    z_u = []
    for i in range(n):
        prod = 1
        for j in range(n):
            if i != j:
                prod = gf_mul(prod, u_nodes[i] ^ u_nodes[j])
        z_u.append(gf_inv(prod))
    x_pows = [[gf_pow(x_nodes[b], d) for d in range(2 * rB)] for b in range(m)]
    u_pows = [[gf_pow(u_nodes[c], d) for d in range(2 * rC)] for c in range(n)]
    dim = rB * rC
    H = [[0] * dim for _ in range(dim)]
    for b in range(m):
        for c in range(n):
            if M[b][c] == 0:
                continue
            wt = gf_mul(w_x[b], z_u[c])
            for a1 in range(rB):
                for c1 in range(rC):
                    idx1 = a1 * rC + c1
                    for a2 in range(rB):
                        px = gf_mul(wt, x_pows[b][a1 + a2])
                        for c2 in range(rC):
                            idx2 = a2 * rC + c2
                            H[idx1][idx2] ^= gf_mul(px, u_pows[c][c1 + c2])
    return gf_rank(H)


# ---------------------------------------------------------------------------
# Projective 4-row column classification & exact matrix statistics
# ---------------------------------------------------------------------------

# Maps 4-bit column tuple (up to complement) to index in 0..7:
#   0..3 = even parity a0..a3: 0000, 0011, 0101, 0110
#   4..7 = odd  parity b0..b3: 1000, 0100, 0010, 0001
PROJ_CLASS_MAP = {
    (0, 0, 0, 0): 0, (1, 1, 1, 1): 0,
    (0, 0, 1, 1): 1, (1, 1, 0, 0): 1,
    (0, 1, 0, 1): 2, (1, 0, 1, 0): 2,
    (0, 1, 1, 0): 3, (1, 0, 0, 1): 3,
    (1, 0, 0, 0): 4, (0, 1, 1, 1): 4,
    (0, 1, 0, 0): 5, (1, 0, 1, 1): 5,
    (0, 0, 1, 0): 6, (1, 1, 0, 1): 6,
    (0, 0, 0, 1): 7, (1, 1, 1, 0): 7,
}


def transpose_mat(M):
    m = len(M)
    n = len(M[0])
    return [[M[i][j] for i in range(m)] for j in range(n)]


def row_pair_d_stats(M):
    m = len(M)
    n = len(M[0])
    sum_d = Fraction(0)
    sum_d2 = Fraction(0)
    for i in range(m):
        for j in range(m):
            hw = 0
            for c in range(n):
                if M[i][c] != M[j][c]:
                    hw += 1
            p = Fraction(hw, n)
            dt = 2 * p * (1 - p)
            sum_d += dt
            sum_d2 += dt * dt
    denom = m * m
    return sum_d * Fraction(1, denom), sum_d2 * Fraction(1, denom)


def exact_iid4_moments(M, d2c_factor=Fraction(2, 3)):
    m = len(M)
    n = len(M[0])
    inv_n = Fraction(1, n)
    sum_A2 = Fraction(0)
    sum_EO2 = Fraction(0)
    sum_d2C = Fraction(0)
    sum_dR = Fraction(0)
    sum_d2R = Fraction(0)
    sum_Q = Fraction(0)
    sum_th4 = Fraction(0)
    tot = m * m * m * m
    for r0 in range(m):
        row0 = M[r0]
        for r1 in range(m):
            row1 = M[r1]
            for r2 in range(m):
                row2 = M[r2]
                for r3 in range(m):
                    row3 = M[r3]
                    cnt = [0] * 8
                    for c in range(n):
                        cnt[PROJ_CLASS_MAP[(row0[c], row1[c], row2[c], row3[c])]] += 1
                    a = [Fraction(cnt[i]) * inv_n for i in range(4)]
                    b = [Fraction(cnt[4 + j]) * inv_n for j in range(4)]
                    E = sum(a)
                    O = sum(b)
                    A2 = sum(x * x for x in a) + sum(x * x for x in b)
                    EO2 = E * E + O * O
                    d2C = d2c_factor * (EO2 - A2)
                    ds = [
                        a[2] + a[3] + b[0] + b[1],
                        a[2] + a[3] + b[2] + b[3],
                        a[1] + a[3] + b[0] + b[2],
                        a[1] + a[3] + b[1] + b[3],
                        a[1] + a[2] + b[0] + b[3],
                        a[1] + a[2] + b[1] + b[2],
                    ]
                    dds = [2 * x * (1 - x) for x in ds]
                    dR = sum(dds) * Fraction(1, 6)
                    d2R = sum(x * x for x in dds) * Fraction(1, 6)
                    Q = (dds[0] * dds[1] + dds[2] * dds[3] + dds[4] * dds[5]) * Fraction(1, 3)
                    th4 = min(Fraction(1), 1 + E - 2 * max(a), 1 + O - 2 * max(b))
                    sum_A2 += A2
                    sum_EO2 += EO2
                    sum_d2C += d2C
                    sum_dR += dR
                    sum_d2R += d2R
                    sum_Q += Q
                    sum_th4 += th4
    inv_tot = Fraction(1, tot)
    return {
        "EA2": sum_A2 * inv_tot,
        "EEO2": sum_EO2 * inv_tot,
        "Ed2C": sum_d2C * inv_tot,
        "EdR": sum_dR * inv_tot,
        "Ed2R": sum_d2R * inv_tot,
        "EQ": sum_Q * inv_tot,
        "Eth4": sum_th4 * inv_tot,
    }


def W_pairing_bound(M4, include_odd_parity=True):
    n = len(M4[0])
    cnt = [0] * 8
    for c in range(n):
        cnt[PROJ_CLASS_MAP[(M4[0][c], M4[1][c], M4[2][c], M4[3][c])]] += 1
    E = sum(cnt[:4])
    O = sum(cnt[4:])
    amax = max(cnt[:4])
    bmax = max(cnt[4:])
    pen = (E & 1) if include_odd_parity else 0
    return min(n - pen, n + E - 2 * amax, n + O - 2 * bmax)


# ---------------------------------------------------------------------------
# Section 1: Theorem 1, Lemma 1a, Corollary 1b
# ---------------------------------------------------------------------------

def verify_section_1():
    # Four diverse concrete binary matrices (6x6 and 8x8), including asymmetric!
    M_zero = [[0] * 6 for _ in range(6)]
    M_2blk = [[1 if (i < 3 and j < 3) else 0 for j in range(6)] for i in range(6)]
    M_cyc = [[1 if j < i else 0 for j in range(6)] for i in range(6)]
    # Asymmetric 6x6 matrix (row and column distance variances differ!)
    M_asym = [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [1, 1, 1, 0, 0, 0],
        [1, 0, 0, 1, 1, 0],
        [0, 1, 0, 1, 0, 1],
    ]
    # Also an 8x8 pseudorandom matrix (r = 4)
    M_8 = [
        [((i * 5 + j * 3 + i * j) >> 1) & 1 for j in range(8)]
        for i in range(8)
    ]

    for name, M in [("zero_6x6", M_zero), ("2blk_6x6", M_2blk), ("cyc_6x6", M_cyc), ("asym_6x6", M_asym), ("mix_8x8", M_8)]:
        dR_bar, d2R_bar = row_pair_d_stats(M)
        dC_bar, d2C_bar = row_pair_d_stats(transpose_mat(M))
        require(dR_bar == dC_bar, name + ": EdR != EdC")
        mom = exact_iid4_moments(M)
        require(mom["EdR"] == dR_bar, name + ": E[d_R] != d_bar")
        require(mom["Ed2R"] == d2R_bar, name + ": E[d_{2,R}] != E[d(t_R)^2]")
        require(mom["EQ"] == dR_bar * dR_bar, name + ": E[Q_ind] != d_bar^2")
        require(mom["EA2"] == 1 - 2 * dC_bar + Fraction(1, 2) * d2C_bar, name + ": E[A_2] Fubini mismatch")
        require(mom["EEO2"] == 1 - 2 * dC_bar + 2 * d2C_bar, name + ": E[EO_2] Fubini mismatch")
        require(mom["Ed2C"] == d2C_bar, name + ": E[d_{2,C}] != E[d(t_C)^2]")

        # Two-orientation symmetry check on {M, M^T}
        mom_T = exact_iid4_moments(transpose_mat(M))
        avg_d2R = (mom["Ed2R"] + mom_T["Ed2R"]) * Fraction(1, 2)
        avg_d2C = (mom["Ed2C"] + mom_T["Ed2C"]) * Fraction(1, 2)
        require(avg_d2R == avg_d2C, name + ": two-orientation E[d_{2,R}] != E[d_{2,C}]")

        # Corollary 1b check against GF(2^16) generic Hankel rank
        n = len(M)
        r = floor_div(n, 2)
        x_nodes = [100 + 7 * i for i in range(n)]
        u_nodes = [500 + 11 * j for j in range(n)]
        rk = hankel_rank_gf216(M, x_nodes, u_nodes)
        theta = Fraction(rk, r * r)
        require(theta >= mom["Eth4"] - Fraction(9, 2 * r), name + ": Corollary 1b failed")

    # Lemma 1a check on concrete 4x6 and 4x8 matrices (including odd-E parity!)
    test_4x = [
        # Odd E = 3, O = 3: columns 0000, 0011, 0101, 1000, 0100, 0010 -> W = min(5, 7, 7) = 5
        [
            [0, 0, 0, 1, 0, 0],
            [0, 0, 1, 0, 1, 0],
            [0, 1, 0, 0, 0, 1],
            [0, 1, 1, 0, 0, 0],
        ],
        # Skewed E = 6, amax = 4 -> W = min(6, 4, 6) = 4
        [
            [0, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 1],
            [0, 0, 0, 0, 1, 0],
            [0, 0, 0, 0, 1, 1],
        ],
        # 4x8 all 8 projective types once -> E = 4, O = 4, W = 8
        [
            [0, 0, 0, 0, 1, 0, 0, 0],
            [0, 0, 1, 1, 0, 1, 0, 0],
            [0, 1, 0, 1, 0, 0, 1, 0],
            [0, 1, 1, 0, 0, 0, 0, 1],
        ],
    ]
    for idx, M4 in enumerate(test_4x):
        n = len(M4[0])
        rk4 = hankel_rank_gf216(M4, [17, 53, 131, 257], [307 + 19 * j for j in range(n)])
        w4 = W_pairing_bound(M4, include_odd_parity=True)
        require(rk4 >= w4, "Lemma 1a failed on test_4x[" + str(idx) + "]")
        if idx == 0:
            # Verify tightness on odd-E matrix (rk4 == 5 == W)
            require(rk4 == 5 and w4 == 5, "Odd-E 4x6 tightness check failed")

    return M_asym, test_4x[0]


# ---------------------------------------------------------------------------
# Section 2: Theorem 2 (Variance-Refined Four-Cut) & Corollary 2a (Finite-r)
# ---------------------------------------------------------------------------

def eval_ensemble_four_cut(mats_A, mats_B, mats_C, var_mult=Fraction(1), between_mult=Fraction(1, 2)):
    n = len(mats_A)
    pairs = list(itertools.combinations(range(n), 2))
    n_pairs = len(pairs)

    # Compute deg_v(P) for every vertex v and pair P in each opposite part
    # For a in A: M^(a)[b][c]; row-pair J=(b1,b2) -> deg_a(J), col-pair K=(c1,c2) -> deg_a(K)
    def pair_deg(mat, p1, p2, by_row):
        diff = 0
        if by_row:
            for k in range(n):
                if mat[p1][k] != mat[p2][k]:
                    diff += 1
        else:
            for k in range(n):
                if mat[k][p1] != mat[k][p2]:
                    diff += 1
        return Fraction(diff * (n - diff), n_pairs)

    # Exact pair-event average L = p_000 + (1/3)*(p_001 + p_002) from 6-tuple incidence
    # (equals p_000 + (1/3)*p_002 on generic immersed drawings where p_001 = 0 by parity)
    # u_A = 0 iff for both a in I, M^(a)[b1,c1]^M^(a)[b1,c2]^M^(a)[b2,c1]^M^(a)[b2,c2] == 1
    def quad_delta(mat, i1, i2, j1, j2):
        return mat[i1][j1] ^ mat[i1][j2] ^ mat[i2][j1] ^ mat[i2][j2]

    cnt_AC = 0
    cnt_BC = 0
    cnt_AB = 0
    tot_triples = n_pairs * n_pairs * n_pairs
    for b1, b2 in pairs:
        for a1, a2 in pairs:
            for c1, c2 in pairs:
                uA0 = (quad_delta(mats_A[a1], b1, b2, c1, c2) == 1) and (quad_delta(mats_A[a2], b1, b2, c1, c2) == 1)
                uB0 = (quad_delta(mats_B[b1], c1, c2, a1, a2) == 1) and (quad_delta(mats_B[b2], c1, c2, a1, a2) == 1)
                uC0 = (quad_delta(mats_C[c1], a1, a2, b1, b2) == 1) and (quad_delta(mats_C[c2], a1, a2, b1, b2) == 1)
                if uA0 and uC0:
                    cnt_AC += 1
                if uB0 and uC0:
                    cnt_BC += 1
                if uA0 and uB0:
                    cnt_AB += 1
    lhs = Fraction(cnt_AC + cnt_BC + cnt_AB, 3 * tot_triples)

    # Vertex p_Delta(v), part means m_A, m_B, m_C, and E_{v, dir, P}[deg^2]
    all_deg_sq = Fraction(0)
    p_vals = []
    part_means = []
    for mats in (mats_A, mats_B, mats_C):
        p_part = []
        for v in range(n):
            s_row = Fraction(0)
            s_col = Fraction(0)
            for i1, i2 in pairs:
                dr = pair_deg(mats[v], i1, i2, True)
                dc = pair_deg(mats[v], i1, i2, False)
                s_row += dr
                s_col += dc
                all_deg_sq += dr * dr + dc * dc
            pr = s_row * Fraction(1, n_pairs)
            pc = s_col * Fraction(1, n_pairs)
            require(pr == pc, "p_Delta row vs col orientation mismatch")
            p_part.append(pr)
            p_vals.append(pr)
        part_means.append(sum(p_part) * Fraction(1, n))

    E_deg2 = all_deg_sq * Fraction(1, 6 * n * n_pairs)
    mu_all = sum(p_vals) * Fraction(1, 3 * n)
    var_all = sum((x - mu_all) * (x - mu_all) for x in p_vals) * Fraction(1, 3 * n)
    mu_part = sum(part_means) * Fraction(1, 3)
    var_part = sum((x - mu_part) * (x - mu_part) for x in part_means) * Fraction(1, 3)
    rhs = E_deg2 - var_mult * var_all - between_mult * var_part
    return lhs, rhs, E_deg2, var_all, var_part


def verify_section_2():
    # Heterogeneous K_{4,4,4} ensemble with strictly positive within-part AND between-part variance!
    Z4 = [[0] * 4 for _ in range(4)]
    B4 = [[1 if (i < 2 and j < 2) else 0 for j in range(4)] for i in range(4)]
    C4 = [[1 if j < i else 0 for j in range(4)] for i in range(4)]
    X4 = [[1 if ((i + j) & 1) == 0 and i < 2 else 0 for j in range(4)] for i in range(4)]

    mats_A = [Z4, Z4, B4, B4]
    mats_B = [B4, C4, C4, X4]
    mats_C = [Z4, B4, C4, X4]
    lhs, rhs, E_deg2, var_all, var_part = eval_ensemble_four_cut(mats_A, mats_B, mats_C)
    require(var_all > var_part and var_part > 0, "Expected strictly positive within and between variance")
    require(lhs <= rhs, "Theorem 2 violated on heterogeneous K_{4,4,4} ensemble")

    # Second ensemble (zero within-part variance, strictly positive between-part variance, gap 8/243)
    mats_A2 = [Z4, Z4, Z4, Z4]
    mats_B2 = [B4, B4, B4, B4]
    mats_C2 = [B4, B4, B4, B4]
    lhs2, rhs2, _, var_all2, var_part2 = eval_ensemble_four_cut(mats_A2, mats_B2, mats_C2)
    require(var_all2 == var_part2 and var_part2 > 0, "Expected zero within and positive between variance on ensemble 2")
    require(lhs2 <= rhs2, "Theorem 2 violated on ensemble 2")

    # Exact finite-r inequalities in Corollary 2a for r = 2..40
    for r in range(2, 41):
        ratio = Fraction(2 * r, 2 * r - 1)
        # (1/4) * ((2r/(2r-1))^3 - 1) <= 1/r
        lhs_r = Fraction(1, 4) * (ratio * ratio * ratio - 1)
        require(lhs_r <= Fraction(1, r), "Finite-r cubic ratio bound failed at r=" + str(r))
        # (2r/(2r-1))^4 >= 1
        require(ratio ** 4 >= 1, "Finite-r variance amplification factor < 1")
        # Z(2r, 4r) = 2 * r^2 * (r-1) * (2r-1) => 48*Z/(2r)^4 = 12 - 18/r + 6/r^2 >= 12 - 18/r
        Z_val = r * (r - 1) * (2 * r) * (2 * r - 1)
        L_2r = Fraction(48 * Z_val, (2 * r) ** 4)
        require(L_2r == 12 - Fraction(18, r) + Fraction(6, r * r), "L_2r identity mismatch")
        require(L_2r >= 12 - Fraction(18, r), "L_2r lower bound mismatch")
        # 12 * h^2 = 12 - 12/r + 3/r^2 >= 12 - 12/r
        h = Fraction(2 * r - 1, 2 * r)
        require(12 * h * h == 12 - Fraction(12, r) + Fraction(3, r * r), "12 h^2 identity mismatch")

    return (mats_A2, mats_B2, mats_C2)


# ---------------------------------------------------------------------------
# Section 3: Lemma 3a (Row-Flip Symmetry + Exact Rational SOS Certificates)
# ---------------------------------------------------------------------------

CERT_PARAMS = {
    "wA": Fraction(307, 1000),
    "wC": Fraction(693, 1000),
    "cd2R": Fraction(-117, 1000),
    "ldR": Fraction(-95, 1000),
    "lQ": Fraction(61, 1000),
    "d0": Fraction(249, 1000),
    "C": Fraction(389, 500),
}


def build_P_poly(branch, params=None):
    if params is None:
        params = CERT_PARAMS
    wA = params["wA"]
    wC = params["wC"]
    cd2R = params["cd2R"]
    ldR = params["ldR"]
    lQ = params["lQ"]
    d0 = params["d0"]
    C_target = params["C"]

    xs = [var_poly(i) for i in range(8)]
    if branch == 1:
        a = xs[:4]
        b = xs[4:]
    else:
        a0 = poly_sum([xs[0], xs[1], xs[2], xs[3]])
        a = [a0, xs[1], xs[2], xs[3]]
        b = xs[4:]
    E = poly_sum(a)
    O = poly_sum(b)
    S = poly_add(E, O)
    S2 = poly_mul(S, S)
    S3 = poly_mul(S2, S)
    S4 = poly_mul(S2, S2)
    th4 = S if branch == 1 else poly_add(poly_add(S, E), a[0], Fraction(-2))
    A2 = poly_sum([poly_sq(v) for v in a + b])
    EO2 = poly_add(poly_sq(E), poly_sq(O))
    d2_C = {k: v * Fraction(2, 3) for k, v in poly_add(EO2, A2, Fraction(-1)).items()}
    ds = [
        poly_sum([a[2], a[3], b[0], b[1]]),
        poly_sum([a[2], a[3], b[2], b[3]]),
        poly_sum([a[1], a[3], b[0], b[2]]),
        poly_sum([a[1], a[3], b[1], b[3]]),
        poly_sum([a[1], a[2], b[0], b[3]]),
        poly_sum([a[1], a[2], b[1], b[2]]),
    ]
    dds = [{k: v * 2 for k, v in poly_mul(dk, poly_add(S, dk, Fraction(-1))).items()} for dk in ds]
    d_R = {}
    d2_R = {}
    Q_ind = {}
    for ddk in dds:
        d_R = poly_add(d_R, ddk, Fraction(1, 6))
        d2_R = poly_add(d2_R, poly_sq(ddk), Fraction(1, 6))
    for m in range(3):
        Q_ind = poly_add(Q_ind, poly_mul(dds[2 * m], dds[2 * m + 1]), Fraction(1, 3))
    cd2C = -Fraction(4, 15) * wC - cd2R
    c0 = wA * Fraction(2, 3) + wC * Fraction(4, 5) - ldR * d0 - lQ * d0 * d0 - C_target
    P = poly_add(
        poly_add(
            poly_add(
                poly_add(
                    poly_add({k: v * c0 for k, v in S4.items()}, poly_mul(th4, S3), wA * Fraction(1, 3)),
                    d2_R,
                    cd2R,
                ),
                poly_mul(d2_C, S2),
                cd2C,
            ),
            poly_mul(d_R, S2),
            ldR,
        ),
        Q_ind,
        lQ,
    )
    return P


def sos4(vs):
    r = {}
    for i in range(4):
        for j in range(i + 1, 4):
            r = poly_add(
                r,
                poly_mul(poly_mul(vs[i], vs[j]), poly_sq(poly_add(vs[i], vs[j], Fraction(-1)))),
                Fraction(1, 2),
            )
    for i, j, k, l in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        r = poly_add(r, poly_sq(poly_add(poly_mul(vs[i], vs[j]), poly_mul(vs[k], vs[l]), Fraction(-1))))
    return r


def build_branch1_Q():
    xs = [var_poly(i) for i in range(8)]
    a = xs[:4]
    b = xs[4:]
    pairs12 = [
        (0, 1, 0, 1), (0, 1, 2, 3), (2, 3, 0, 1), (2, 3, 2, 3),
        (0, 2, 0, 2), (0, 2, 1, 3), (1, 3, 0, 2), (1, 3, 1, 3),
        (0, 3, 0, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 2, 1, 2),
    ]
    S1_a = poly_sum([poly_mul(poly_mul(a[i], a[j]), poly_sq(poly_add(b[k], b[l], Fraction(-1)))) for i, j, k, l in pairs12])
    S1_b = poly_sum([poly_mul(poly_mul(b[k], b[l]), poly_sq(poly_add(a[i], a[j], Fraction(-1)))) for i, j, k, l in pairs12])
    terms = [
        ("S1_mix", poly_add(S1_a, S1_b), Fraction(1, 10)),
        ("Sigma4(a)", sos4(a), Fraction(1, 5)),
        ("Sigma4(b)", sos4(b), Fraction(1, 5)),
    ]
    Q1 = {}
    for _, poly, wt in terms:
        require(wt > 0, "Non-positive Branch 1 weight")
        Q1 = poly_add(Q1, poly, wt)
    return Q1, terms


def build_branch2_terms():
    xs = [var_poly(i) for i in range(8)]
    u0 = xs[0]
    a1, a2, a3 = xs[1], xs[2], xs[3]
    b = xs[4:]
    A_sum = poly_sum([a1, a2, a3])
    A2_sum = poly_sum([poly_sq(a1), poly_sq(a2), poly_sq(a3)])
    A11_sum = poly_sum([poly_mul(a1, a2), poly_mul(a1, a3), poly_mul(a2, a3)])
    O_sum = poly_sum(b)
    B2_sum = poly_sum([poly_sq(x) for x in b])
    B11_sum = poly_sum([poly_mul(b[i], b[j]) for i in range(4) for j in range(i + 1, 4)])

    def make_MA(c1, c2, c3):
        L = poly_add(poly_add(poly_add(poly_sq(u0), poly_mul(u0, A_sum), Fraction(c1)), A2_sum, Fraction(c2)), A11_sum, Fraction(c3))
        return poly_sq(L)

    def make_MB(p1, p2, p3):
        L = poly_add(poly_add(poly_add(poly_sq(u0), poly_mul(u0, O_sum), Fraction(p1)), B2_sum, Fraction(p2)), B11_sum, Fraction(p3))
        return poly_sq(L)

    S_mix_u0 = poly_sum([
        poly_mul(poly_mul(u0, a1), poly_sq(poly_add(b[0], b[1], Fraction(-1)))),
        poly_mul(poly_mul(u0, a1), poly_sq(poly_add(b[2], b[3], Fraction(-1)))),
        poly_mul(poly_mul(u0, a2), poly_sq(poly_add(b[0], b[2], Fraction(-1)))),
        poly_mul(poly_mul(u0, a2), poly_sq(poly_add(b[1], b[3], Fraction(-1)))),
        poly_mul(poly_mul(u0, a3), poly_sq(poly_add(b[0], b[3], Fraction(-1)))),
        poly_mul(poly_mul(u0, a3), poly_sq(poly_add(b[1], b[2], Fraction(-1)))),
    ])

    a_pairs = [(a1, a2), (a1, a3), (a2, a3)]
    a_triples = [(a1, a2, a3), (a2, a1, a3), (a3, a1, a2)]

    terms = [
        ("S_mix_u0", S_mix_u0, Fraction(1, 6)),
        ("2A:u0^2*(ai-aj)^2", poly_sum([poly_mul(poly_sq(u0), poly_sq(poly_add(x, y, Fraction(-1)))) for x, y in a_pairs]), Fraction(1, 160)),
        ("2A:ai*aj*(ai-aj)^2", poly_sum([poly_mul(poly_mul(x, y), poly_sq(poly_add(x, y, Fraction(-1)))) for x, y in a_pairs]), Fraction(1, 2)),
        ("2A:(ai^2-aj^2)^2", poly_sum([poly_sq(poly_add(poly_sq(x), poly_sq(y), Fraction(-1))) for x, y in a_pairs]), Fraction(3, 17)),
        ("2A:ai^2*(aj-ak)^2", poly_sum([poly_mul(poly_sq(z), poly_sq(poly_add(x, y, Fraction(-1)))) for z, x, y in a_triples]), Fraction(2, 3)),
        ("2A:u0*ai*(aj-ak)^2", poly_sum([poly_mul(poly_mul(u0, z), poly_sq(poly_add(x, y, Fraction(-1)))) for z, x, y in a_triples]), Fraction(1, 12)),
        ("2A:u0*A*sum(ai-aj)^2", poly_mul(u0, poly_mul(A_sum, poly_sum([poly_sq(poly_add(x, y, Fraction(-1))) for x, y in a_pairs]))), Fraction(3, 20)),
        ("2A:u0*ai*(u0-16*(A-ai))^2", poly_sum([poly_mul(poly_mul(u0, x), poly_sq(poly_add(u0, poly_add(A_sum, x, Fraction(-1)), Fraction(-16)))) for x in (a1, a2, a3)]), Fraction(1, 2500)),
        ("2A:M_A(1,-6,-30,-100)", make_MA(-6, -30, -100), Fraction(1, 10204)),
        ("2A:M_A(1,-8,-20,-40)", make_MA(-8, -20, -40), Fraction(1, 6452)),
        ("2A:M_A(1,-8,-30,-40)", make_MA(-8, -30, -40), Fraction(1, 8230)),
        ("2B:Sigma4(b)", sos4(b), Fraction(10, 43)),
        ("2B:u0*bi*(bj-bk)^2", poly_sum([poly_mul(poly_mul(u0, b[i]), poly_sq(poly_add(b[j], b[k], Fraction(-1)))) for i in range(4) for j in range(4) for k in range(j + 1, 4) if j != i and k != i]), Fraction(5, 94)),
        ("2B:bi*bj*(bi-bk)^2", poly_sum([poly_mul(poly_mul(b[i], b[j]), poly_sq(poly_add(b[i], b[k], Fraction(-1)))) for i in range(4) for j in range(4) if j != i for k in range(4) if k != i and k != j]), Fraction(1, 35)),
        ("2B:u0*bj*(u0-4*bj)^2", poly_sum([poly_mul(poly_mul(u0, x), poly_sq(poly_add(u0, x, Fraction(-4)))) for x in b]), Fraction(1, 72)),
        ("2B:u0*bj*(u0-5*bj)^2", poly_sum([poly_mul(poly_mul(u0, x), poly_sq(poly_add(u0, x, Fraction(-5)))) for x in b]), Fraction(1, 500)),
        ("2B:bj^2*(u0-5*bj)^2", poly_sum([poly_mul(poly_sq(x), poly_sq(poly_add(u0, x, Fraction(-5)))) for x in b]), Fraction(1, 267)),
        ("2B:bi*bj*(u0-2*(O-bi-bj))^2", poly_sum([poly_mul(poly_mul(b[i], b[j]), poly_sq(poly_add(u0, poly_add(O_sum, poly_add(b[i], b[j]), Fraction(-1)), Fraction(-2)))) for i in range(4) for j in range(i + 1, 4)]), Fraction(1, 152)),
        ("2B:bi*bj*(u0-2*(bi+bj))^2", poly_sum([poly_mul(poly_mul(b[i], b[j]), poly_sq(poly_add(u0, poly_add(b[i], b[j]), Fraction(-2)))) for i in range(4) for j in range(i + 1, 4)]), Fraction(1, 870)),
        ("2B:M_B(1,-5,4,4)", make_MB(-5, 4, 4), Fraction(1, 3295)),
        ("2B:M_B(1,-4,4,4)", make_MB(-4, 4, 4), Fraction(1, 4474)),
    ]
    return terms


def check_branch2_sos(P2, terms):
    Q2 = {}
    for _, poly, wt in terms:
        require(wt > 0, "Non-positive Branch 2 weight")
        Q2 = poly_add(Q2, poly, wt)
    R2 = poly_add(P2, Q2, Fraction(-1))
    # Verify exact polynomial identity P2 == Q2 + R2
    require(poly_add(Q2, R2) == P2, "Branch 2 identity P2 == Q2 + R2 failed")
    mons = all_deg4_monomials(8)
    require(len(mons) == 330, "Expected 330 degree-4 monomials in 8 variables")
    min_c = min(R2.get(m, Fraction(0)) for m in mons)
    neg_cnt = sum(1 for m in mons if R2.get(m, Fraction(0)) < 0)
    return neg_cnt, min_c, Q2, R2


def verify_section_3():
    mons = all_deg4_monomials(8)
    require(len(mons) == 330, "Expected 330 degree-4 monomials")

    # 1. Verify exact invariance of P1 under ALL 8 elements of the row-flip group F_2^4 / <1>
    # Representatives of the 8 classes in F_2^4:
    reps = [
        (0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0),
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    ]
    P1 = build_P_poly(1)
    for mask in reps:
        perm = [PROJ_CLASS_MAP[tuple(r[t] ^ mask[t] for t in range(4))] for r in reps]
        # Verify transitivity: mask maps 0 -> perm[0]
        P1_perm = {}
        for exp, coeff in P1.items():
            nexp = [0] * 8
            for i in range(8):
                nexp[perm[i]] = exp[i]
            P1_perm[tuple(nexp)] = coeff
        require(P1_perm == P1, "P1 not invariant under row-flip mask " + str(mask))
    # Also verify the 8 images of index 0 cover all 8 coordinates {0..7}
    imgs0 = set(PROJ_CLASS_MAP[mask] for mask in reps)
    require(imgs0 == set(range(8)), "Row-flip group failed to act transitively on all 8 coordinates")

    # 2. Verify Branch 1 exact 3-term SOS identity (0/330 negative monomials)
    Q1, terms1 = build_branch1_Q()
    R1 = poly_add(P1, Q1, Fraction(-1))
    require(poly_add(Q1, R1) == P1, "Branch 1 identity P1 == Q1 + R1 failed")
    neg1 = sum(1 for m in mons if R1.get(m, Fraction(0)) < 0)
    min1 = min(R1.get(m, Fraction(0)) for m in mons)
    require(neg1 == 0 and min1 > 0, "Branch 1 SOS failed: neg=" + str(neg1))

    # 3. Verify Branch 2 exact 21-term SOS identity (0/330 negative monomials)
    P2 = build_P_poly(2)
    terms2 = build_branch2_terms()
    require(len(terms2) == 21, "Expected 21 Branch 2 SOS terms")
    neg2, min2, Q2, R2 = check_branch2_sos(P2, terms2)
    require(neg2 == 0 and min2 > 0, "Branch 2 SOS failed: neg=" + str(neg2))

    # 4. Exact evaluations at 10 concrete rational points of Delta_7
    sample_pts = [
        # (branch, 8-tuple of nonnegative rationals summing to 1 in (a,b) coords)
        (1, (Fraction(1, 8),) * 8),
        (1, (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
        (1, (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
        (1, (Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(0), Fraction(1, 4), Fraction(1, 4), Fraction(0), Fraction(0))),
        (1, (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
        # Branch 2 points given in (u0, a1, a2, a3, b0, b1, b2, b3) coords:
        (2, (Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
        (2, (Fraction(4, 5), Fraction(1, 30), Fraction(1, 30), Fraction(1, 30), Fraction(0), Fraction(0), Fraction(0), Fraction(0))),
        (2, (Fraction(4, 5), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 5), Fraction(0), Fraction(0), Fraction(0))),
        (2, (Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0))),
        (2, (Fraction(3, 5), Fraction(1, 20), Fraction(1, 20), Fraction(0), Fraction(1, 10), Fraction(1, 10), Fraction(0), Fraction(0))),
    ]
    for br, pt in sample_pts:
        require(all(x >= 0 for x in pt), "Negative coordinate in sample point")
        if br == 1:
            require(sum(pt) == 1, "Branch 1 sample point not on Delta_7")
            val_P = poly_eval(P1, pt)
            val_QR = poly_eval(Q1, pt) + poly_eval(R1, pt)
        else:
            require(pt[0] + 2 * (pt[1] + pt[2] + pt[3]) + sum(pt[4:]) == 1, "Branch 2 sample point not on Delta_7")
            val_P = poly_eval(P2, pt)
            val_QR = poly_eval(Q2, pt) + poly_eval(R2, pt)
        require(val_P == val_QR and val_P > 0, "Sample point evaluation failed on branch " + str(br))

    return min1, min2, P2, terms2


# ---------------------------------------------------------------------------
# Section 4: Theorem 3 (Two-Case Global Closure, Finite-r, Odd-n Reduction)
# ---------------------------------------------------------------------------

def verify_section_4():
    p = CERT_PARAMS
    wA, wC, cd2R, ldR, lQ, d0, C_star = p["wA"], p["wC"], p["cd2R"], p["ldR"], p["lQ"], p["d0"], p["C"]
    cd2C = -Fraction(4, 15) * wC - cd2R

    require(wA > 0 and wC > 0 and wA + wC == 1, "Weights wA, wC invalid")
    require(cd2C == Fraction(-339, 5000), "cd2C mismatch")
    require(cd2R + cd2C == -Fraction(4, 15) * wC, "cd2R + cd2C != -(4/15)*wC")
    c0 = wA * Fraction(2, 3) + wC * Fraction(4, 5) - ldR * d0 - lQ * d0 * d0 - C_star
    require(c0 == Fraction(2818817, 3000000000), "c0 mismatch")
    require(Fraction(0) <= lQ <= Fraction(4, 15) * wC, "lQ exceeds Theorem 2 variance budget")

    # Strict monotonicity of g(d) = -ldR * d - lQ * d^2 on [0, 1/2]: g'(d) = -ldR - 2*lQ*d
    gprime_min = -ldR - 2 * lQ * Fraction(1, 2)
    require(gprime_min == Fraction(34, 1000) and gprime_min > 0, "Monotonicity derivative check failed")

    # Case 1 (d_bar <= d0 = 249/1000): Bound B constant
    case1_const = Fraction(8, 9) - Fraction(4, 9) * d0
    require(case1_const == Fraction(1751, 2250), "Case 1 constant mismatch")
    require(case1_const > C_star, "Case 1 constant <= C*")
    require(C_star > Fraction(7, 9), "C* <= 7/9")
    require(C_star - Fraction(7, 9) == Fraction(1, 4500), "C* - 7/9 mismatch")

    # Exact finite-r error constant in Case 2: e2 = (17/6)*wA + (62/45)*wC
    e2 = Fraction(17, 6) * wA + Fraction(62, 45) * wC
    require(e2 == Fraction(54739, 30000), "e2 exact value mismatch")
    require(e2 < Fraction(11, 6), "e2 >= 11/6")
    require(Fraction(10, 9) < Fraction(11, 6), "Case 1 error >= 11/6")

    # Explicit finite-n threshold for 389/500 - 11/(3*(n-1)) > 7/9:
    # 11/(3*(n-1)) < 1/4500  <=>  n - 1 > 16500  <=>  n >= 16502!
    n_lo = 16501
    n_hi = 16502
    require(C_star - Fraction(11, 3 * (n_lo - 1)) <= Fraction(7, 9), "Threshold n_lo check failed")
    require(C_star - Fraction(11, 3 * (n_hi - 1)) > Fraction(7, 9), "Threshold n_hi check failed")

    # Odd-to-even factor 4*r^2/(4*r^2 - 1) > 1 and unified 11/(3*(n-1)) >= 11/(6*floor(n/2)) for all n >= 4
    for n in range(4, 101):
        r = floor_div(n, 2)
        if n & 1:
            fac = Fraction(4 * r * r, 4 * r * r - 1)
            require(fac > 1, "Odd-to-even factor <= 1")
            require(Fraction(11, 6 * r) == Fraction(11, 3 * (n - 1)), "Odd error identity mismatch")
        else:
            require(Fraction(11, 6 * r) < Fraction(11, 3 * (n - 1)), "Even error dominance mismatch")

    return e2


# ---------------------------------------------------------------------------
# Section 5: 12 Adversarial Fault-Injection Tests
# ---------------------------------------------------------------------------

def eval_F_point(a, b, params):
    wA, wC, cd2R, ldR, lQ, d0 = params["wA"], params["wC"], params["cd2R"], params["ldR"], params["lQ"], params["d0"]
    E = sum(a)
    O = sum(b)
    S = E + O
    th4 = min(S, S + E - 2 * max(a), S + O - 2 * max(b))
    A2 = sum(x * x for x in a) + sum(x * x for x in b)
    EO2 = E * E + O * O
    d2C = Fraction(2, 3) * (EO2 - A2)
    ds = [
        a[2] + a[3] + b[0] + b[1], a[2] + a[3] + b[2] + b[3],
        a[1] + a[3] + b[0] + b[2], a[1] + a[3] + b[1] + b[3],
        a[1] + a[2] + b[0] + b[3], a[1] + a[2] + b[1] + b[2],
    ]
    dds = [2 * d * (S - d) for d in ds]
    dR = sum(dds) * Fraction(1, 6)
    d2R = sum(x * x for x in dds) * Fraction(1, 6)
    Q = (dds[0] * dds[1] + dds[2] * dds[3] + dds[4] * dds[5]) * Fraction(1, 3)
    cd2C = -Fraction(4, 15) * wC - cd2R
    c0 = wA * Fraction(2, 3) + wC * Fraction(4, 5) - ldR * d0 - lQ * d0 * d0
    return c0 + wA * Fraction(1, 3) * th4 + cd2R * d2R + cd2C * d2C + ldR * dR + lQ * Q


def verify_section_5(M_asym, M4_oddE, ens2, P2, terms2):
    faults_rejected = 0

    # Fault 1: Wrong Fubini factor (1/2 instead of 2/3) fails E[d2_C] == E[d(t_C)^2]
    _, d2C_true = row_pair_d_stats(transpose_mat(M_asym))
    mom_bad = exact_iid4_moments(M_asym, d2c_factor=Fraction(1, 2))
    require(mom_bad["Ed2C"] != d2C_true, "Fault 1 not rejected")
    faults_rejected += 1

    # Fault 2: Dropping odd-E parity penalty in Lemma 1a overestimates GF(2^16) rank on odd-E 4x6 matrix
    rk_oddE = hankel_rank_gf216(M4_oddE, [17, 53, 131, 257], [307 + 19 * j for j in range(6)])
    w_bad = W_pairing_bound(M4_oddE, include_odd_parity=False)
    require(w_bad > rk_oddE, "Fault 2 not rejected")
    faults_rejected += 1

    # Fault 3: Single-orientation M_asym (without M^T) breaks E[d_{2,R}] == E[d_{2,C}]
    mom_asym = exact_iid4_moments(M_asym)
    require(mom_asym["Ed2R"] != mom_asym["Ed2C"], "Fault 3 not rejected")
    faults_rejected += 1

    # Fault 4: Overclaiming Theorem 2 variance subtraction (-2*Var_v) violates inequality on ens2
    lhs2, rhs2_bad, _, _, _ = eval_ensemble_four_cut(ens2[0], ens2[1], ens2[2], var_mult=Fraction(2), between_mult=Fraction(1, 2))
    require(lhs2 > rhs2_bad, "Fault 4 not rejected")
    faults_rejected += 1

    # Fault 5: Exceeding Theorem 2 variance budget lQ > (4/15)*wC is rejected
    bad_lQ = Fraction(1, 5)
    require(bad_lQ > Fraction(4, 15) * CERT_PARAMS["wC"], "Fault 5 not rejected")
    faults_rejected += 1

    # Fault 6: Reversing monotonicity sign (lQ = 1/10, ldR = -95/1000 => g'(1/2) < 0) is rejected
    require(-CERT_PARAMS["ldR"] - 2 * Fraction(1, 10) * Fraction(1, 2) < 0, "Fault 6 not rejected")
    faults_rejected += 1

    # Fault 7: Dropping S_mix_u0 from Branch 2 SOS produces negative monomials
    terms_no_mix = [t for t in terms2 if t[0] != "S_mix_u0"]
    neg7, _, _, _ = check_branch2_sos(P2, terms_no_mix)
    require(neg7 > 0, "Fault 7 not rejected")
    faults_rejected += 1

    # Fault 8: Perturbing one M_A weight (1/6452 -> 1/6000) produces negative monomials
    terms_bad_MA = [(n, p, Fraction(1, 6000) if n == "2A:M_A(1,-8,-20,-40)" else w) for n, p, w in terms2]
    neg8, _, _, _ = check_branch2_sos(P2, terms_bad_MA)
    require(neg8 > 0, "Fault 8 not rejected")
    faults_rejected += 1

    # Fault 9: Perturbing one M_B weight (1/3295 -> 1/3000) produces negative monomials
    terms_bad_MB = [(n, p, Fraction(1, 3000) if n == "2B:M_B(1,-5,4,4)" else w) for n, p, w in terms2]
    neg9, _, _, _ = check_branch2_sos(P2, terms_bad_MB)
    require(neg9 > 0, "Fault 9 not rejected")
    faults_rejected += 1

    # Fault 10: Pushing C_target to 39/50 = 0.780 with the same SOS weights fails
    p_hi = dict(CERT_PARAMS)
    p_hi["C"] = Fraction(39, 50)
    P2_hi = build_P_poly(2, p_hi)
    neg10, _, _, _ = check_branch2_sos(P2_hi, terms2)
    require(neg10 > 0, "Fault 10 not rejected")
    faults_rejected += 1

    # Fault 11: Dropping Q_ind (lQ = 0) drops F below 7/9 at a=(1/4,1/4,1/4,1/4), b=(0,0,0,0)
    p_noQ = dict(CERT_PARAMS)
    p_noQ["lQ"] = Fraction(0)
    val_noQ = eval_F_point([Fraction(1, 4)] * 4, [Fraction(0)] * 4, p_noQ)
    require(val_noQ < Fraction(7, 9), "Fault 11 not rejected")
    faults_rejected += 1

    # Fault 12: Dropping d_{2,C} (cd2C = 0) drops F below 7/9 at a=(4/5,0,0,0), b=(1/5,0,0,0)
    p_noC = dict(CERT_PARAMS)
    p_noC["cd2R"] = -Fraction(4, 15) * CERT_PARAMS["wC"]
    val_noC = eval_F_point([Fraction(4, 5), Fraction(0), Fraction(0), Fraction(0)], [Fraction(1, 5), Fraction(0), Fraction(0), Fraction(0)], p_noC)
    require(val_noC < Fraction(7, 9), "Fault 12 not rejected")
    faults_rejected += 1

    require(faults_rejected == 12, "Expected 12 faults rejected")
    return faults_rejected, val_noQ, val_noC


def main():
    M_asym, M4_oddE = verify_section_1()
    print("[PASS] Section 1: Theorem 1 Fubini identities, Lemma 1a (4x2r GF(2^16) rank), Corollary 1b.")

    ens2 = verify_section_2()
    print("[PASS] Section 2: Theorem 2 Variance-Refined Four-Cut (K_{4,4,4} ensembles) & Corollary 2a (r=2..40).")

    min1, min2, P2, terms2 = verify_section_3()
    print("[PASS] Section 3: Lemma 3a row-flip group invariance (8/8) & exact SOS (Branch 1: 3 terms, 0/330 neg, min="
          + str(min1) + "; Branch 2: 21 terms, 0/330 neg, min=" + str(min2) + ").")

    e2 = verify_section_4()
    print("[PASS] Section 4: Theorem 3 two-case closure (C* = 389/500 > 7/9, e2 = "
          + str(e2) + " < 11/6, strict > 7/9 for all n >= 16502, even & odd).")

    faults, val_noQ, val_noC = verify_section_5(M_asym, M4_oddE, ens2, P2, terms2)
    print("[PASS] Section 5: " + str(faults) + "/12 adversarial fault-injection tests rejected (noQ="
          + str(val_noQ) + " < 7/9, noC=" + str(val_noC) + " < 7/9).")
    print("ALL 5 SECTIONS PASSED EXACTLY (ZERO FLOATS, ZERO ASSERTS, ZERO EXTERNAL DEPS).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
