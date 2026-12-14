"""Standalone exact stdlib verification suite for:
  paper/paper_knnn_pure.tex

Pure Python standard library only. Zero floating-point literals or float() calls,
zero '/' or '//' division operators, zero assert statements, zero SAT solvers.
"""

from fractions import Fraction
import itertools
import random
import time


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Exact arithmetic over GF(2^16) with primitive polynomial x^16 + x^12 + x^3 + x + 1
# ---------------------------------------------------------------------------
GF_POLY = 0x1100B


def gf_mul(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & 0x10000:
            a ^= GF_POLY
    return res


def gf_pow(a, e):
    res = 1
    while e:
        if e & 1:
            res = gf_mul(res, a)
        a = gf_mul(a, a)
        e >>= 1
    return res


def gf_inv(a):
    check(a != 0, "Zero inversion in GF(2^16)")
    return gf_pow(a, 0xFFFE)


def gf_matrix_rank(mat):
    if not mat:
        return 0
    rows = [list(r) for r in mat]
    nrows = len(rows)
    ncols = len(rows[0])
    rank = 0
    for col in range(ncols):
        piv = -1
        for r in range(rank, nrows):
            if rows[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv_p = gf_inv(rows[rank][col])
        pr = rows[rank]
        for r in range(rank + 1, nrows):
            val = rows[r][col]
            if val:
                fac = gf_mul(val, inv_p)
                rr = rows[r]
                for c in range(col, ncols):
                    rr[c] ^= gf_mul(fac, pr[c])
        rank += 1
    return rank


def build_hankel_gf2(M, seed=12345):
    m = len(M)
    n = len(M[0])
    r1 = m >> 1
    c1 = (n + 1) >> 1
    r2 = (m + 1) >> 1
    c2 = n >> 1
    rng = random.Random(seed)
    xs = rng.sample(range(1, 65535), m)
    us = rng.sample(range(1, 65535), n)
    betas = []
    for i in range(m):
        p = 1
        for j in range(m):
            if i != j:
                p = gf_mul(p, xs[i] ^ xs[j])
        betas.append(gf_inv(p))
    gammas = []
    for i in range(n):
        p = 1
        for j in range(n):
            if i != j:
                p = gf_mul(p, us[i] ^ us[j])
        gammas.append(gf_inv(p))
    max_x = r1 + r2 - 1
    max_u = c1 + c2 - 1
    xpow = [[1] * max_x for _ in range(m)]
    upow = [[1] * max_u for _ in range(n)]
    for i in range(m):
        for d in range(1, max_x):
            xpow[i][d] = gf_mul(xpow[i][d - 1], xs[i])
    for i in range(n):
        for d in range(1, max_u):
            upow[i][d] = gf_mul(upow[i][d - 1], us[i])
    S = [[0] * max_u for _ in range(max_x)]
    for b in range(m):
        T = [0] * max_u
        row = M[b]
        for c in range(n):
            if row[c]:
                gc = gammas[c]
                uc = upow[c]
                for q in range(max_u):
                    T[q] ^= gf_mul(gc, uc[q])
        bb = betas[b]
        xb = xpow[b]
        for p in range(max_x):
            bx = gf_mul(bb, xb[p])
            Sp = S[p]
            for q in range(max_u):
                Sp[q] ^= gf_mul(bx, T[q])
    H = [
        [S[i + k][j + l] for k in range(r2) for l in range(c2)]
        for i in range(r1)
        for j in range(c1)
    ]
    return H, xs, us, r1, c1, r2, c2


def hankel_rank_gf2(M, seed=12345):
    H, _, _, _, _, _, _ = build_hankel_gf2(M, seed=seed)
    return gf_matrix_rank(H)


def gf_poly_from_roots(roots):
    poly = [1]
    for rt in roots:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] ^= gf_mul(c, rt)
            nxt[i + 1] ^= c
        poly = nxt
    return poly


# ---------------------------------------------------------------------------
# Section 1: Theorem 1 Exact Cyclic Interleaving Rank + Kernel Basis Check
# ---------------------------------------------------------------------------
def word_to_matrix_and_f(w):
    B = [i for i, ch in enumerate(w) if ch == "B"]
    C = [i for i, ch in enumerate(w) if ch == "C"]
    f = [sum(1 for c in C if c < b) for b in B]
    M = [[1 if b < c else 0 for c in C] for b in B]
    return M, f, B, C


def cyclic_rank_formula_even_m(m, n, f):
    rB = m >> 1
    c2 = n >> 1
    fext = f + [x + n for x in f]
    total = 0
    for i in range(rB):
        d = fext[i + rB] - fext[i]
        total += min(c2, d, n - d)
    return total


def cyclic_rank_formula_general(m, n, f):
    r1 = m >> 1
    c1 = (n + 1) >> 1
    r2 = (m + 1) >> 1
    c2 = n >> 1
    fext = f + [x + n for x in f]
    kL = sum(max(0, c1 - (fext[i + r2] - fext[i])) for i in range(m))
    kR = sum(max(0, c2 - (fext[i + r1] - fext[i])) for i in range(m))
    return min(r1 * c1 - kL, r2 * c2 - kR)


def verify_section_1():
    print("[Section 1] Verifying Theorem 1 (Exact Cyclic Interleaving Rank & Kernel Basis)...")
    # 1a. Exhaustive rooted cyclic words at (6, 6) = 462 words + explicit kernel basis check!
    cnt_66 = 0
    kernel_checked = 0
    for rest in itertools.combinations(range(1, 12), 5):
        w = ["C"] * 12
        w[0] = "B"
        for idx in rest:
            w[idx] = "B"
        M, f, B, C = word_to_matrix_and_f(w)
        H, xs, us, r1, c1, r2, c2 = build_hankel_gf2(M, seed=1000 + cnt_66)
        rk = gf_matrix_rank(H)
        pred = cyclic_rank_formula_even_m(6, 6, f)
        check(rk == pred, f"(6,6) mismatch: rk={rk}, pred={pred}, f={f}")
        # Explicitly build the Theorem 1 kernel polynomials G_{i,j} and check H * v == 0 and full rank!
        rB = 3
        fext = f + [x + 6 for x in f]
        kvecs = []
        for i in range(rB):
            di = fext[i + rB] - fext[i]
            dstar = min(di, 6 - di)
            if dstar < 3:
                iota = i if di == dstar else i + rB
                S_i = set(divmod(iota + t, 6)[1] for t in range(rB + 1))
                Sbar_i = [b for b in range(6) if b not in S_i]
                check(len(Sbar_i) == rB - 1, "Bad Sbar_i size")
                # C-arc strictly between B_{iota} and B_{iota+rB} along cyclic arc S_i
                b_start = B[iota]
                b_end = B[divmod(iota + rB, 6)[1]]
                Tbar_i = []
                for c_idx, c_pos in enumerate(C):
                    if b_start < b_end:
                        if b_start < c_pos < b_end:
                            Tbar_i.append(c_idx)
                    else:
                        if c_pos > b_start or c_pos < b_end:
                            Tbar_i.append(c_idx)
                check(len(Tbar_i) == dstar, f"Bad Tbar_i size: {len(Tbar_i)} vs {dstar}")
                P_poly = gf_poly_from_roots([xs[b] for b in Sbar_i])
                Q_poly = gf_poly_from_roots([us[c] for c in Tbar_i])
                for j in range(3 - dstar):
                    vec = [0] * (r2 * c2)
                    for px, pc in enumerate(P_poly):
                        for qx, qc in enumerate(Q_poly):
                            vec[px * c2 + (qx + j)] ^= gf_mul(pc, qc)
                    # Check H * vec == 0 at these specialized GF(2^16) nodes
                    for hrow in H:
                        acc = 0
                        for a_v, b_v in zip(hrow, vec):
                            if a_v and b_v:
                                acc ^= gf_mul(a_v, b_v)
                        check(acc == 0, "Kernel polynomial G_{i,j} not in ker(H)!")
                    kvecs.append(vec)
        check(len(kvecs) == 9 - pred, "Kernel vector count mismatch")
        if kvecs:
            check(gf_matrix_rank(kvecs) == len(kvecs), "Kernel basis not linearly independent!")
        kernel_checked += 1
        cnt_66 += 1
    check(cnt_66 == 462, "Expected 462 words at (6,6)")

    # 1b. Exhaustive rooted cyclic words at (4,6)=84, (6,4)=126, (4,5)=56
    rect_counts = {}
    for m, n, expected_cnt in [(4, 6, 84), (6, 4, 126), (4, 5, 56)]:
        cnt = 0
        for rest in itertools.combinations(range(1, m + n), m - 1):
            w = ["C"] * (m + n)
            w[0] = "B"
            for idx in rest:
                w[idx] = "B"
            M, f, _, _ = word_to_matrix_and_f(w)
            rk = hankel_rank_gf2(M, seed=2000 + cnt)
            pred = cyclic_rank_formula_even_m(m, n, f)
            pred_gen = cyclic_rank_formula_general(m, n, f)
            check(rk == pred and rk == pred_gen, f"({m},{n}) mismatch: rk={rk}, pred={pred}, gen={pred_gen}")
            cnt += 1
        check(cnt == expected_cnt, f"Unexpected count for ({m},{n}): {cnt}")
        rect_counts[(m, n)] = cnt

    # 1c. Deterministic random words at (8,8), (8,7), (6,7)
    rng = random.Random(20261203)
    for m, n in [(8, 8), (8, 7), (6, 7)]:
        for t in range(30):
            w = ["B"] * m + ["C"] * n
            rng.shuffle(w)
            M, f, _, _ = word_to_matrix_and_f(w)
            rk = hankel_rank_gf2(M, seed=3000 + m * 100 + t)
            pred = cyclic_rank_formula_even_m(m, n, f)
            check(rk == pred, f"Random ({m},{n}) mismatch: rk={rk}, pred={pred}")

    # 1d. Remark: Exhaustive rooted cyclic words at odd-odd (5, 5) = 126 words
    cnt_55 = 0
    for rest in itertools.combinations(range(1, 10), 4):
        w = ["C"] * 10
        w[0] = "B"
        for idx in rest:
            w[idx] = "B"
        M, f, _, _ = word_to_matrix_and_f(w)
        rk = hankel_rank_gf2(M, seed=5000 + cnt_55)
        pred_gen = cyclic_rank_formula_general(5, 5, f)
        check(rk == pred_gen, f"(5,5) mismatch: rk={rk}, pred_gen={pred_gen}")
        cnt_55 += 1
    check(cnt_55 == 126, "Expected 126 words at (5,5)")

    print(
        f"  PASS: (6,6) {cnt_66}/462 exact+kernel, (4,6) 84/84, (6,4) 126/126, "
        f"(4,5) 56/56, random (8,8)/(8,7)/(6,7) 90/90, Remark (5,5) {cnt_55}/126."
    )


# ---------------------------------------------------------------------------
# Section 2: Theorem 2 Exact 4 x 2r Column-Pairing & 3-Pairing Domination
# ---------------------------------------------------------------------------
# Map 4-bit column (r0, r1, r2, r3) to (parity, class_idx 0..3)
# Even: 0000/1111 -> 0, 0011/1100 -> 1, 0101/1010 -> 2, 0110/1001 -> 3
# Odd : 1000/0111 -> 0, 0100/1011 -> 1, 0010/1101 -> 2, 0001/1110 -> 3
COL_CLASS = {
    (0, 0, 0, 0): (0, 0), (1, 1, 1, 1): (0, 0),
    (0, 0, 1, 1): (0, 1), (1, 1, 0, 0): (0, 1),
    (0, 1, 0, 1): (0, 2), (1, 0, 1, 0): (0, 2),
    (0, 1, 1, 0): (0, 3), (1, 0, 0, 1): (0, 3),
    (1, 0, 0, 0): (1, 0), (0, 1, 1, 1): (1, 0),
    (0, 1, 0, 0): (1, 1), (1, 0, 1, 1): (1, 1),
    (0, 0, 1, 0): (1, 2), (1, 1, 0, 1): (1, 2),
    (0, 0, 0, 1): (1, 3), (1, 1, 1, 0): (1, 3),
}


def greedy_pair_within(counts):
    arr = list(counts)
    pairs = 0
    while True:
        arr.sort(reverse=True)
        if arr[1] == 0:
            break
        arr[0] -= 1
        arr[1] -= 1
        pairs += 1
    return pairs, sum(arr)


def theorem2_W_from_counts(a_cnts, b_cnts):
    E = sum(a_cnts)
    O = sum(b_cnts)
    two_r = E + O
    a_max = max(a_cnts)
    b_max = max(b_cnts)
    return min(two_r - (E & 1), two_r + E - 2 * a_max, two_r + O - 2 * b_max)


def exact_max_matching_W(a_cnts, b_cnts):
    # Independent recursive maximum-weight perfect matching oracle over the 8 projective
    # column classes (4 even: 0..3, 4 odd: 4..7) with pair weight:
    #   2 for distinct classes of same parity, 1 for opposite parity, 0 for same class.
    memo = {}

    def solve(state):
        if state in memo:
            return memo[state]
        first = -1
        for i in range(8):
            if state[i] > 0:
                first = i
                break
        if first == -1:
            return 0
        best = -1
        lst = list(state)
        lst[first] -= 1
        p1 = 0 if first < 4 else 1
        for j in range(first, 8):
            if lst[j] > 0:
                lst[j] -= 1
                p2 = 0 if j < 4 else 1
                if first == j:
                    w = 0
                elif p1 == p2:
                    w = 2
                else:
                    w = 1
                val = w + solve(tuple(lst))
                if val > best:
                    best = val
                lst[j] += 1
        memo[state] = best
        return best

    return solve(tuple(a_cnts) + tuple(b_cnts))


def row_t_frac(row_a, row_b):
    two_r = len(row_a)
    r = two_r >> 1
    dh = sum(1 for x, y in zip(row_a, row_b) if x != y)
    return Fraction(min(dh, two_r - dh), r)


def verify_section_2():
    print("[Section 2] Verifying Theorem 2 (4 x 2r Column-Pairing & 3-Pairing Domination)...")
    rng = random.Random(2026222)

    # 2a. Verify greedy == formula == independent recursive max-matching on 500 random compositions (r in 1..4)
    for idx in range(500):
        r = [1, 2, 3, 4][divmod(idx, 4)[1]]
        two_r = 2 * r
        cnts = [0] * 8
        for _ in range(two_r):
            cnts[rng.randrange(8)] += 1
        a_cnts = cnts[:4]
        b_cnts = cnts[4:]
        mE, remE = greedy_pair_within(a_cnts)
        mO, remO = greedy_pair_within(b_cnts)
        w_greedy = 2 * mE + 2 * mO + min(remE, remO)
        w_formula = theorem2_W_from_counts(a_cnts, b_cnts)
        w_exact = exact_max_matching_W(a_cnts, b_cnts)
        check(
            w_greedy == w_formula and w_formula == w_exact,
            f"Matching mismatch: greedy={w_greedy}, formula={w_formula}, exact={w_exact}",
        )

    # 2b. Verify rho_GF(M_4) >= W(M_4) and exact zero-error theta_4 >= W/(2r) >= max(X1, X2, X3) on 200 4 x 2r matrices
    for idx in range(200):
        r = [2, 3, 4][divmod(idx, 3)[1]]
        two_r = 2 * r
        # Vary bit density across trials
        thresh = [1, 2, 3, 4, 5][divmod(idx, 5)[1]]
        M4 = [
            [1 if rng.randrange(10) < thresh else 0 for _ in range(two_r)]
            for _ in range(4)
        ]
        a_cnts = [0, 0, 0, 0]
        b_cnts = [0, 0, 0, 0]
        for c in range(two_r):
            par, cls = COL_CLASS[(M4[0][c], M4[1][c], M4[2][c], M4[3][c])]
            if par == 0:
                a_cnts[cls] += 1
            else:
                b_cnts[cls] += 1
        W = theorem2_W_from_counts(a_cnts, b_cnts)
        rk = hankel_rank_gf2(M4, seed=7000 + idx)
        check(rk >= W, f"Theorem 2 rank fail: rk={rk} < W={W}")
        theta4 = Fraction(rk, two_r)
        t01 = row_t_frac(M4[0], M4[1])
        t23 = row_t_frac(M4[2], M4[3])
        t02 = row_t_frac(M4[0], M4[2])
        t13 = row_t_frac(M4[1], M4[3])
        t03 = row_t_frac(M4[0], M4[3])
        t12 = row_t_frac(M4[1], M4[2])
        X1 = (t01 + t23) * Fraction(1, 2)
        X2 = (t02 + t13) * Fraction(1, 2)
        X3 = (t03 + t12) * Fraction(1, 2)
        mx = max(X1, X2, X3)
        check(
            theta4 >= mx,
            f"3-Pairing domination fail: theta4={theta4} < max={mx}",
        )
        # Also verify the stronger exact zero-error inequality W/(2r) >= max(X1, X2, X3)
        check(
            Fraction(W, two_r) >= mx,
            f"Intermediate domination fail: W/(2r)={Fraction(W, two_r)} < mx={mx}",
        )

    print("  PASS: 500/500 greedy==formula==exact max-matching; 200/200 4x2r GF(2^16) & 3-pairing domination checks.")


# ---------------------------------------------------------------------------
# Section 3: Theorem 3 Pairing-Dispersion & Matched-Pair Column-Overlap
# ---------------------------------------------------------------------------
def build_test_square_matrices(n, rng):
    r = n >> 1
    mats = []
    # 1. Zero matrix
    mats.append([[0] * n for _ in range(n)])
    # 2. Identity matrix
    mats.append([[1 if i == j else 0 for j in range(n)] for i in range(n)])
    # 3. Balanced 2-block matrix (Harborth local)
    mats.append([[1 if (i < r) ^ (j < r) else 0 for j in range(n)] for i in range(n)])
    # 4. Circulant band matrix (regular)
    mats.append([[1 if divmod(j - i, n)[1] < r else 0 for j in range(n)] for i in range(n)])
    # 5. Star-like matrix (half zero rows, half random sparse)
    star = [[0] * n for _ in range(r)]
    for _ in range(r):
        star.append([1 if rng.randrange(5) == 0 else 0 for _ in range(n)])
    mats.append(star)
    # 6. Random matrices across densities
    for t in range(19):
        thresh = [1, 2, 3, 4, 5][divmod(t, 5)[1]]
        mats.append([[1 if rng.randrange(10) < thresh else 0 for _ in range(n)] for _ in range(n)])
    return mats


def check_theorem3_on_matrix(M, seed):
    n = len(M)
    r = n >> 1
    rk = hankel_rank_gf2(M, seed=seed)
    theta = Fraction(rk, r * r)

    # Precompute exact integer u(x, y) = r * t(x, y) in {0..r}, and t(x, y) as Fraction
    umat = [
        [min(sum(1 for a_v, b_v in zip(M[i], M[j]) if a_v != b_v), n - sum(1 for a_v, b_v in zip(M[i], M[j]) if a_v != b_v)) for j in range(n)]
        for i in range(n)
    ]
    tmat = [[Fraction(umat[i][j], r) for j in range(n)] for i in range(n)]
    n2 = n * n
    u = sum(tmat[i][j] for i in range(n) for j in range(n)) * Fraction(1, n2)
    Et2 = sum(tmat[i][j] * tmat[i][j] for i in range(n) for j in range(n)) * Fraction(1, n2)
    Et3 = sum(tmat[i][j] * tmat[i][j] * tmat[i][j] for i in range(n) for j in range(n)) * Fraction(1, n2)
    D = [sum(tmat[i][j] for j in range(n)) * Fraction(1, n) for i in range(n)]
    D2 = [sum(tmat[i][j] * tmat[i][j] for j in range(n)) * Fraction(1, n) for i in range(n)]
    ED2 = sum(D[i] * D[i] for i in range(n)) * Fraction(1, n)
    var_t = Et2 - u * u
    var_D = ED2 - u * u

    # Exact brute-force i.i.d. 4-tuple expectations in exact integer arithmetic (2r*X1 = u01 + u23)
    n4 = n2 * n2
    sum_sq_diff_int = 0
    sum_cub_int = 0
    sum_max_int = 0
    for x0 in range(n):
        u0 = umat[x0]
        for x1 in range(n):
            u01 = u0[x1]
            u1 = umat[x1]
            for x2 in range(n):
                u02 = u0[x2]
                u12 = u1[x2]
                u2 = umat[x2]
                for x3 in range(n):
                    s1 = u01 + u2[x3]
                    s2 = u02 + u1[x3]
                    s3 = u0[x3] + u12
                    diff = s1 - s2
                    sq = diff * diff
                    sum_sq_diff_int += sq
                    sum_cub_int += (s1 + s2) * sq
                    mx_s = s1 if s1 >= s2 else s2
                    if s3 > mx_s:
                        mx_s = s3
                    sum_max_int += mx_s
    two_r = 2 * r
    E_sq = Fraction(sum_sq_diff_int, n4 * two_r * two_r)
    E_cub = Fraction(sum_cub_int, n4 * two_r * two_r * two_r)
    E_max = Fraction(sum_max_int, n4 * two_r)

    # Part (a): Exact Additive-Residual Identity
    res_sq = sum(
        (tmat[i][j] - (D[i] + D[j] - u)) * (tmat[i][j] - (D[i] + D[j] - u))
        for i in range(n)
        for j in range(n)
    ) * Fraction(1, n2)
    check(E_sq == var_t - 2 * var_D, f"Thm 3(a) identity 1 fail: {E_sq} vs {var_t - 2 * var_D}")
    check(E_sq == res_sq, f"Thm 3(a) identity 2 fail: {E_sq} vs {res_sq}")

    # Exact cubic expansion identity
    ED2D = sum(D2[i] * D[i] for i in range(n)) * Fraction(1, n)
    EDtD = sum(D[i] * tmat[i][j] * D[j] for i in range(n) for j in range(n)) * Fraction(1, n2)
    E_cub_formula = Fraction(1, 2) * Et3 + Fraction(3, 2) * u * Et2 - ED2D - EDtD
    check(E_cub == E_cub_formula, f"Cubic expansion fail: {E_cub} vs {E_cub_formula}")

    # Step 1 finite-r bound: theta >= E_max - 4/r
    check(theta >= E_max - Fraction(4, r), f"Step 1 bound fail: {theta} vs {E_max - Fraction(4, r)}")

    # Part (b): Quadratic Pairing-Dispersion
    quad_rhs = u + Fraction(1, 2) * var_t - var_D - Fraction(4, r)
    check(theta >= quad_rhs, f"Thm 3(b) fail: {theta} < {quad_rhs}")

    # Part (c): Cubic Pairing-Dispersion (exact check without sqrt: gap = cub_base - theta <= sqrt(var_D))
    cub_base = u + 2 * var_t - (Et3 + u * Et2 - 2 * u * u * u) - 6 * var_D - Fraction(4, r)
    if cub_base > theta:
        deficit = cub_base - theta
        check(deficit * deficit <= var_D, f"Thm 3(c) fail: deficit^2={deficit * deficit} > var_D={var_D}")

    # Part (d): Matched-Pair Column-Overlap on canonicalized matching {(2i, 2i+1)}
    zs = []
    ts_match = []
    for i in range(r):
        ra = M[2 * i]
        rb = M[2 * i + 1]
        z = [1 if ra[c] != rb[c] else 0 for c in range(n)]
        if sum(z) > r:
            z = [1 - v for v in z]
        zs.append(z)
        ts_match.append(Fraction(sum(z), r))
    th2 = sum(ts_match) * Fraction(1, r)
    all_ov = Fraction(0)
    dist_ov = Fraction(0)
    for i in range(r):
        for j in range(r):
            ov = Fraction(sum(zs[i][c] * zs[j][c] for c in range(n)), n)
            all_ov += ov
            if i != j:
                dist_ov += ov
    E_all_ov = all_ov * Fraction(1, r * r)
    E_dist_ov = dist_ov * Fraction(1, r * (r - 1))
    check(E_all_ov >= Fraction(1, 4) * th2 * th2, "Thm 3(d) all-pairs overlap fail")
    check(E_dist_ov >= Fraction(1, 4) * th2 * th2 - Fraction(1, 2 * r), "Thm 3(d) distinct-pairs overlap fail")


def verify_section_3():
    print("[Section 3] Verifying Theorem 3 (Pairing-Dispersion & Matched-Pair Column-Overlap)...")
    rng = random.Random(2026333)
    m6 = build_test_square_matrices(6, rng)
    m8 = build_test_square_matrices(8, rng)
    for idx, M in enumerate(m6):
        check_theorem3_on_matrix(M, seed=9000 + idx)
    for idx, M in enumerate(m8):
        check_theorem3_on_matrix(M, seed=9500 + idx)
    print(f"  PASS: {len(m6)} 6x6 (odd r=3) + {len(m8)} 8x8 (even r=4) matrices passed ALL Theorem 3(a)-(d) checks.")


# ---------------------------------------------------------------------------
# Section 4: Lemma 4a, Theorem 4 & Corollary 4b Exact Rational Certificate
# ---------------------------------------------------------------------------
def verify_section_4():
    print("[Section 4] Verifying Lemma 4a, Theorem 4 & Corollary 4b Exact Rational Certificate...")
    wA = Fraction(2, 9)
    wC = Fraction(7, 9)
    t0 = Fraction(21, 50)
    K = Fraction(7, 135)
    M_val = Fraction(303, 175)
    lam = Fraction(4949, 312500)
    uL = Fraction(29, 100)
    uR = Fraction(17, 50)
    ct = Fraction(13, 112500)

    # 4a. Check exact polynomial identity F(t, u) - c0(u) == K*t*(t-t0)^2*(M-t) + (ct + (2/27)*(uR-u))*t^2
    # Check symbolically by comparing coefficients of t^0..t^4 for both u=uL and u=uR (linear in u -> exact for all u!)
    for u in [uL, uR]:
        lhs_coeffs = [
            Fraction(0),
            lam,
            wA * (2 - u) * Fraction(1, 3) - wC * Fraction(4, 15),
            wC * Fraction(4, 15) - wA * Fraction(1, 3),
            -wC * Fraction(1, 15),
        ]
        # K*t*(t^2 - 2*t0*t + t0^2)*(M - t) = K*(M*t0^2*t - (2*M*t0 + t0^2)*t^2 + (M + 2*t0)*t^3 - t^4)
        rhs_coeffs = [
            Fraction(0),
            K * M_val * t0 * t0,
            -K * (2 * M_val * t0 + t0 * t0) + ct + Fraction(2, 27) * (uR - u),
            K * (M_val + 2 * t0),
            -K,
        ]
        check(lhs_coeffs == rhs_coeffs, f"Lemma 4a coeff mismatch at u={u}: {lhs_coeffs} vs {rhs_coeffs}")
    check(M_val > 1, "M must exceed 1")
    check(ct > 0, "ct must be positive")

    # 4b. Check c0(u) formula and c0'(u) = (4/9)*(u - 1/3)^2 + 224131/25312500 > 0
    check(Fraction(2, 81) - lam == Fraction(224131, 25312500), "c0'(u) constant mismatch")
    check(Fraction(224131, 25312500) > 0, "c0'(u) constant not positive")

    def c0(u):
        return (
            wA * (Fraction(2, 3) + (u - 2 * u * u + 2 * u * u * u) * Fraction(1, 3))
            + wC * Fraction(4, 5)
            - lam * u
        )

    c0_expanded = (
        Fraction(104, 135)
        + (Fraction(2, 27) - lam) * uL
        - Fraction(4, 27) * uL * uL
        + Fraction(4, 27) * uL * uL * uL
    )
    c0_uL = c0(uL)
    check(c0_uL == c0_expanded, "c0(uL) expansion mismatch")
    check(c0_uL == Fraction(109464343, 140625000), f"c0(uL) exact mismatch: {c0_uL}")

    # 4c. Check Case 1, Case 2, Case 3 constants and margins over 973/1250 and 7/9
    A_uR = Fraction(2, 3) + uR * Fraction(1, 3)
    B_uL = Fraction(8, 9) - Fraction(4, 9) * (uL - uL * uL * Fraction(1, 2))
    check(A_uR == Fraction(39, 50), "Case 1 constant mismatch")
    check(B_uL == Fraction(35041, 45000), "Case 2 constant mismatch")
    check(A_uR > c0_uL and B_uL > c0_uL, "Case 1/2 must exceed Case 3")
    check(c0_uL - Fraction(973, 1250) == Fraction(1843, 140625000), "Margin over 973/1250 mismatch")
    check(c0_uL - Fraction(7, 9) == Fraction(9927, 15625000), "Margin over 7/9 mismatch")
    check(Fraction(973, 1250) - Fraction(7, 9) == Fraction(7, 11250), "973/1250 - 7/9 mismatch")

    # 4d. Check Sigma_D = 1/150 threshold strictly > 7/9
    s150 = Fraction(1, 150)
    bound_s150 = c0_uL - Fraction(4, 9) * s150 * s150 - Fraction(4, 45) * s150
    check(bound_s150 > Fraction(7, 9), f"Sigma_D=1/150 bound failed: {bound_s150}")

    # 4e. Check finite-r inequalities for r = 2..50 and exact error coefficients
    for r in range(2, 51):
        f2 = Fraction(2 * r, 2 * r - 1)
        check(f2 * f2 - 1 <= Fraction(2, r), f"((2r)/(2r-1))^2 - 1 <= 2/r failed at r={r}")
        check(f2 * f2 * f2 - 1 <= Fraction(4, r), f"((2r)/(2r-1))^3 - 1 <= 4/r failed at r={r}")
    e3 = Fraction(2, 9) * Fraction(8, 3) + Fraction(7, 9) * Fraction(62, 45)
    check(e3 == Fraction(674, 405), "e3 mismatch")
    check(Fraction(4, 3) < e3 and Fraction(14, 9) < e3 and e3 < 2, "Finite-r error ordering mismatch")
    e_odd_extra = Fraction(4, 9) * (Fraction(7, 4) + Fraction(49, 32)) + Fraction(7, 45)
    check(e_odd_extra == Fraction(581, 360), "Odd extra error mismatch")
    check(e3 + e_odd_extra == Fraction(10621, 3240), "Total odd error mismatch")
    check(Fraction(10621, 3240) < 4, "Total odd error must be < 4")

    # 4f. Concrete odd-to-even Sigma_D perturbation test on (5,5) and (7,7) random matrix ensembles
    rng = random.Random(2026444)
    for n_odd in [5, 7]:
        r = n_odd >> 1
        # Simulate 6*n_odd local matrices
        n_mats = 6 * n_odd
        mats = [
            [[1 if rng.randrange(4) == 0 else 0 for _ in range(n_odd)] for _ in range(n_odd)]
            for _ in range(n_mats)
        ]
        # Compute D_ell(x) on odd size n_odd
        vals_odd = []
        for M in mats:
            for x in range(n_odd):
                acc = Fraction(0)
                for y in range(n_odd):
                    dh = sum(1 for a_v, b_v in zip(M[x], M[y]) if a_v != b_v)
                    acc += Fraction(min(dh, n_odd - dh), r)
                vals_odd.append(acc * Fraction(1, n_odd))
        mean_odd = sum(vals_odd) * Fraction(1, len(vals_odd))
        var_odd = sum((v - mean_odd) * (v - mean_odd) for v in vals_odd) * Fraction(1, len(vals_odd))

        # Delete last matrix of each 3-part slice (6*(n_odd-1) matrices) and last row & col of each matrix
        vals_even = []
        for M in mats[: 6 * (n_odd - 1)]:
            M2 = [row[: n_odd - 1] for row in M[: n_odd - 1]]
            for x in range(n_odd - 1):
                acc = Fraction(0)
                for y in range(n_odd - 1):
                    dh = sum(1 for a_v, b_v in zip(M2[x], M2[y]) if a_v != b_v)
                    acc += Fraction(min(dh, (n_odd - 1) - dh), r)
                vals_even.append(acc * Fraction(1, n_odd - 1))
        mean_even = sum(vals_even) * Fraction(1, len(vals_even))
        var_even = sum((v - mean_even) * (v - mean_even) for v in vals_even) * Fraction(1, len(vals_even))
        # Verify sqrt(var_even) <= sqrt(var_odd) + 7/(4r) without floats:
        # If var_even > var_odd, need var_even - var_odd - (7/(4r))^2 <= 2*(7/(4r))*sqrt(var_odd)
        delta = Fraction(7, 4 * r)
        lhs = var_even - var_odd - delta * delta
        if lhs > 0:
            check(lhs * lhs <= 4 * delta * delta * var_odd, f"Odd-to-even SD perturbation failed at n={n_odd}")

    print("  PASS: Exact Lemma 4a factorization, Case 1/2/3 rational bounds > 973/1250 > 7/9, r=2..50 & odd-n checks.")


# ---------------------------------------------------------------------------
# Section 5: Proposition 5 Exact Rational Hypercube-Star Diagnosis
# ---------------------------------------------------------------------------
def verify_section_5():
    print("[Section 5] Verifying Proposition 5 (Exact Rational Hypercube-Star Diagnosis)...")
    s = Fraction(49, 100)
    d = Fraction(37, 100)
    p = d * Fraction(1, 2)
    tCC = Fraction(0)
    tCL = d
    tLL = 2 * d - d * d
    tmat = [[tCC, tCL], [tCL, tLL]]
    wts = [1 - s, s]

    u = sum(wts[i] * wts[j] * tmat[i][j] for i in range(2) for j in range(2))
    Et2 = sum(wts[i] * wts[j] * tmat[i][j] * tmat[i][j] for i in range(2) for j in range(2))
    Et3 = sum(wts[i] * wts[j] * (tmat[i][j] ** 3) for i in range(2) for j in range(2))
    D = [sum(wts[j] * tmat[i][j] for j in range(2)) for i in range(2)]
    D2 = [sum(wts[j] * tmat[i][j] * tmat[i][j] for j in range(2)) for i in range(2)]
    ED2 = sum(wts[i] * D[i] * D[i] for i in range(2))
    var_t = Et2 - u * u
    var_D = ED2 - u * u
    e_sq = var_t - 2 * var_D
    check(e_sq == s * s * (1 - s) * (1 - s) * (d ** 4), "Hypercube-Star e_sq identity mismatch")

    e_cub = (
        Fraction(1, 2) * Et3
        + Fraction(3, 2) * u * Et2
        - sum(wts[i] * D2[i] * D[i] for i in range(2))
        - sum(wts[i] * wts[j] * D[i] * tmat[i][j] * D[j] for i in range(2) for j in range(2))
    )
    Ed = sum(
        wts[i] * wts[j] * (tmat[i][j] - tmat[i][j] * tmat[i][j] * Fraction(1, 2))
        for i in range(2)
        for j in range(2)
    )
    Ed2 = sum(
        wts[i] * wts[j] * ((tmat[i][j] - tmat[i][j] * tmat[i][j] * Fraction(1, 2)) ** 2)
        for i in range(2)
        for j in range(2)
    )

    A_quad = Fraction(2, 3) + (u + Fraction(1, 2) * e_sq) * Fraction(1, 3)
    A_cub = Fraction(2, 3) + (u + 2 * e_sq - 2 * e_cub) * Fraction(1, 3)
    B = Fraction(8, 9) - Fraction(4, 9) * Ed
    C = Fraction(4, 5) - Fraction(4, 15) * Ed2
    check(max(A_quad, A_cub, B, C) == B and B < Fraction(7, 9), "Hypercube-Star moment-relaxed barrier fail")

    # Unrelaxed 3-pairing expectation E[max(X1, X2, X3)]
    Emax = (
        4 * ((1 - s) ** 3) * s * (d * Fraction(1, 2))
        + 6 * ((1 - s) ** 2) * (s ** 2) * d
        + 4 * (1 - s) * (s ** 3) * ((d + tLL) * Fraction(1, 2))
        + (s ** 4) * tLL
    )
    check(Emax - u == s * s * (1 - s) * (1 - s) * d * d, "Hypercube-Star L1 gap identity mismatch")
    A_3p = Fraction(2, 3) + Emax * Fraction(1, 3)
    check(A_3p > Fraction(7, 9), "Hypercube-Star unrelaxed 3-pairing must exceed 7/9")

    # Unrelaxed Theorem 2 theta_4
    th4_3 = 1 - ((1 - p) ** 3) + 3 * p * p * (1 - p)
    a0_4 = ((1 - p) ** 4) + (p ** 4)
    E_4 = (1 + ((1 - 2 * p) ** 4)) * Fraction(1, 2)
    th4_4 = 1 + E_4 - 2 * a0_4
    check(th4_4 - tLL == 4 * p * p * (1 - p) * (1 - p), "Hypercube-Star 4-leaf 2*a1 surplus identity mismatch")
    check(th4_3 > (d + tLL) * Fraction(1, 2), "Hypercube-Star 3-leaf surplus fail")
    Eth4 = (
        4 * ((1 - s) ** 3) * s * (d * Fraction(1, 2))
        + 6 * ((1 - s) ** 2) * (s ** 2) * d
        + 4 * (1 - s) * (s ** 3) * th4_3
        + (s ** 4) * th4_4
    )
    A_4 = Fraction(2, 3) + Eth4 * Fraction(1, 3)
    check(A_4 > A_3p and A_4 > Fraction(7, 9), "Hypercube-Star unrelaxed theta_4 must exceed A_3p > 7/9")

    # Transpose orientation (M^T) and full two-orientation measure averaging M and M^T
    T_col = 4 * s * p * (1 - p)
    check(T_col == Fraction(295519, 1000000), f"Transpose T mismatch: {T_col}")
    sigma_both_sq = Fraction(1, 2) * var_D + Fraction(1, 4) * (u - T_col) * (u - T_col)
    check(
        sigma_both_sq == Fraction(470320220283039, 40000000000000000),
        f"Two-orientation variance mismatch: {sigma_both_sq}",
    )
    dT = T_col - T_col * T_col * Fraction(1, 2)
    Ed2_both = Fraction(1, 2) * Ed2 + Fraction(1, 2) * dT * dT
    C_both = Fraction(4, 5) - Fraction(4, 15) * Ed2_both
    check(
        C_both == Fraction(23394075180425529487821679, 30000000000000000000000000),
        f"Two-orientation Bound C mismatch: {C_both}",
    )
    check(
        C_both - Fraction(7, 9) == Fraction(182225541276588463465037, 90000000000000000000000000),
        "Two-orientation Bound C margin mismatch",
    )
    check(C_both > Fraction(7, 9), "Two-orientation Bound C must exceed 7/9")

    print(
        "  PASS: Hypercube-Star(49/100, 37/100) one-orientation separation (<7/9 vs L1/theta_4 >7/9) "
        "& two-orientation transpose C_both (>7/9) verified."
    )


# ---------------------------------------------------------------------------
# Section 6: 12 Targeted Negative Examples (every invalid claim must be rejected)
# ---------------------------------------------------------------------------
def verify_section_6():
    print("[Section 6] Running 12 targeted negative examples (every invalid claim must be rejected)...")
    faults_rejected = 0

    # Fault 1: Naive best_m = min_m sum d_cyc(f_i, m) overestimates rank on BBCCBBCCBBCC
    w_f1 = list("BBCCBBCCBBCC")
    M_f1, f_f1, _, _ = word_to_matrix_and_f(w_f1)
    rk_f1 = hankel_rank_gf2(M_f1, seed=111)
    best_m = min(sum(min(abs(fi - m), 6 - abs(fi - m)) for fi in f_f1) for m in range(6))
    check(rk_f1 == 6 and best_m == 8 and rk_f1 != best_m, "Fault 1 not rejected")
    faults_rejected += 1

    # Fault 2: Dropping -1[E odd] in Theorem 2 fails for a=(1,1,1,0), b=(1,1,1,0) (2r=6)
    a2, b2 = [1, 1, 1, 0], [1, 1, 1, 0]
    w_exact2 = exact_max_matching_W(a2, b2)
    w_buggy2 = min(6, 6 + 3 - 2, 6 + 3 - 2)
    check(w_exact2 == 5 and w_buggy2 == 6 and w_exact2 < w_buggy2, "Fault 2 not rejected")
    faults_rejected += 1

    # Fault 3: Dropping -1/(2r) from Theorem 3(d) distinct-pair overlap E_{i!=j}[a2+a3] >= th2^2/4 fails at r=2
    # Take disjoint supports z^(0)=(1,1,0,0), z^(1)=(0,0,1,1): th2=1, all-pairs overlap=1/4, distinct-pairs overlap=0 < 1/4!
    z0_f3 = [1, 1, 0, 0]
    z1_f3 = [0, 0, 1, 1]
    th2_f3 = Fraction(1)
    dist_ov_f3 = Fraction(sum(z0_f3[c] * z1_f3[c] for c in range(4)), 4)
    check(dist_ov_f3 == 0 and dist_ov_f3 < Fraction(1, 4) * th2_f3 * th2_f3, "Fault 3 not rejected")
    check(dist_ov_f3 == Fraction(1, 4) * th2_f3 * th2_f3 - Fraction(1, 4), "Fault 3 sharpness check")
    faults_rejected += 1

    # Fault 4: Wrong-sign linearization -u^2 >= -2*u0*u + u0^2 fails at u=0, u0=1
    u_f4, u0_f4 = Fraction(0), Fraction(1)
    check(-(u_f4 * u_f4) < -2 * u0_f4 * u_f4 + u0_f4 * u0_f4, "Fault 4 not rejected")
    faults_rejected += 1

    # Example 5: Intermediate moment check — dropping -Var(D) from u + (1/2)*Var(t) - Var(D) overestimates
    # E[max(X1,X2,X3)] = u on the exact additive Star metric (where E[(X1-X2)^2] = 0 but Var(D) > 0)
    s5 = Fraction(1, 2)
    t5 = [[Fraction(0), Fraction(1, 4)], [Fraction(1, 4), Fraction(1, 2)]]
    u5 = Fraction(1, 4)
    Et2_5 = Fraction(1, 4) * Fraction(0) + Fraction(1, 2) * Fraction(1, 16) + Fraction(1, 4) * Fraction(1, 4)
    D5 = [Fraction(1, 8), Fraction(3, 8)]
    var_t5 = Et2_5 - u5 * u5
    var_D5 = Fraction(1, 2) * (D5[0] - u5) ** 2 + Fraction(1, 2) * (D5[1] - u5) ** 2
    check(var_t5 - 2 * var_D5 == 0 and u5 + Fraction(1, 2) * var_t5 > u5, "Example 5 not rejected")
    faults_rejected += 1

    # Example 6: Realizable symmetric 3-type kernel (weights 1/4, 1/4, 1/2) showing E_in > 6*Var(D)
    # when the linear -sigma_in covariance term is omitted from Cubic Pairing-Dispersion
    eps6 = Fraction(1, 100)
    w6 = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
    t6 = [
        [Fraction(0), Fraction(1), Fraction(1, 2) - eps6],
        [Fraction(1), Fraction(0), Fraction(1, 2) - eps6],
        [Fraction(1, 2) - eps6, Fraction(1, 2) - eps6, Fraction(1, 2) + 2 * eps6],
    ]
    for i in range(3):
        for j in range(3):
            check(t6[i][j] == t6[j][i] and 0 <= t6[i][j] <= 1, "Example 6 kernel invalid")
    u6 = sum(w6[i] * w6[j] * t6[i][j] for i in range(3) for j in range(3))
    D6 = [sum(w6[j] * t6[i][j] for j in range(3)) for i in range(3)]
    D2_6 = [sum(w6[j] * t6[i][j] * t6[i][j] for j in range(3)) for i in range(3)]
    Delta6 = [D6[i] - u6 for i in range(3)]
    varD_6 = sum(w6[i] * Delta6[i] * Delta6[i] for i in range(3))
    ED2_6 = sum(w6[i] * D2_6[i] for i in range(3))
    cov_6 = sum(w6[i] * (D2_6[i] - ED2_6) * Delta6[i] for i in range(3))
    quad_6 = sum(w6[i] * w6[j] * Delta6[i] * t6[i][j] * Delta6[j] for i in range(3) for j in range(3))
    E_in_6 = (4 - 4 * u6) * varD_6 - 2 * cov_6 - 2 * quad_6
    check(varD_6 > 0 and cov_6 < 0 and E_in_6 > 6 * varD_6, "Example 6 not rejected")
    faults_rejected += 1

    # Fault 7: Claiming theta_4(M_4) == max(X1, X2, X3) always fails on 4x8 matrix with a=(5,1,1,1), b=(0,0,0,0),
    # where all pairwise t_ij = 1/2 (so max(X1,X2,X3) = 1/2), while exact GF(2^16) rank is 6 (theta_4 = 3/4 > 1/2)!
    cols7 = [
        (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
        (0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0),
    ]
    M_f7 = [[cols7[c][r_i] for c in range(8)] for r_i in range(4)]
    W_f7 = theorem2_W_from_counts([5, 1, 1, 1], [0, 0, 0, 0])
    rk_f7 = hankel_rank_gf2(M_f7, seed=777)
    mx_f7 = max(
        (row_t_frac(M_f7[0], M_f7[1]) + row_t_frac(M_f7[2], M_f7[3])) * Fraction(1, 2),
        (row_t_frac(M_f7[0], M_f7[2]) + row_t_frac(M_f7[1], M_f7[3])) * Fraction(1, 2),
        (row_t_frac(M_f7[0], M_f7[3]) + row_t_frac(M_f7[1], M_f7[2])) * Fraction(1, 2),
    )
    check(rk_f7 == 6 and W_f7 == 6 and mx_f7 == Fraction(1, 2) and Fraction(rk_f7, 8) > mx_f7, "Fault 7 not rejected")
    faults_rejected += 1

    # Fault 8: Perturbing Lemma 4a's double root t0 from 21/50 to 2/5 breaks c_t >= 0
    K = Fraction(7, 135)
    t0_bad = Fraction(2, 5)
    M_bad = Fraction(18, 7) - 2 * t0_bad
    c2_uR = Fraction(-19, 225)
    ct_bad = c2_uR + K * (2 * M_bad * t0_bad + t0_bad * t0_bad)
    check(ct_bad < 0, "Fault 8 not rejected")
    faults_rejected += 1

    # Fault 9: Reducing lambda by 1/10000 breaks F(t0, uR) >= c0(uR)
    lam_bad = Fraction(4949, 312500) - Fraction(1, 10000)
    t0 = Fraction(21, 50)
    uR = Fraction(17, 50)
    diff_f9 = t0 * (lam_bad + c2_uR * t0 + Fraction(2, 15) * t0 * t0 - K * (t0 ** 3))
    check(diff_f9 < 0, "Fault 9 not rejected")
    faults_rejected += 1

    # Fault 10: Overclaiming Case 3 constant as 701/900 fails at u = 29/100
    c0_uL = Fraction(109464343, 140625000)
    check(c0_uL < Fraction(701, 900), "Fault 10 not rejected")
    faults_rejected += 1

    # Fault 11: Exceeding Sigma_D threshold at 7/1000 drops Theorem 4 bound below 7/9
    s_bad = Fraction(7, 1000)
    bound_bad = c0_uL - Fraction(4, 9) * s_bad * s_bad - Fraction(4, 45) * s_bad
    check(bound_bad < Fraction(7, 9), "Fault 11 not rejected")
    faults_rejected += 1

    # Example 12: Claiming Hypercube-Star(49/100, 37/100) exceeds 7/9 in the one-orientation moment relaxation is FALSE
    s12, d12 = Fraction(49, 100), Fraction(37, 100)
    tLL12 = 2 * d12 - d12 * d12
    Ed12 = 2 * s12 * (1 - s12) * (d12 - d12 * d12 * Fraction(1, 2)) + s12 * s12 * (tLL12 - tLL12 * tLL12 * Fraction(1, 2))
    B12 = Fraction(8, 9) - Fraction(4, 9) * Ed12
    check(B12 < Fraction(7, 9), "Example 12 not rejected")
    faults_rejected += 1

    check(faults_rejected == 12, "Expected 12 negative examples rejected")
    print(f"  PASS: {faults_rejected}/12 targeted negative examples cleanly rejected.")


def main():
    t0_ns = time.monotonic_ns()
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    verify_section_5()
    verify_section_6()
    elapsed_ns = time.monotonic_ns() - t0_ns
    sec, rem_ns = divmod(elapsed_ns, 1_000_000_000)
    ms, _ = divmod(rem_ns, 1_000_000)
    print(f"\nALL 6 SECTIONS PASSED (12/12 targeted negative examples rejected) in {sec}.{ms:03d}s!")


if __name__ == "__main__":
    main()
