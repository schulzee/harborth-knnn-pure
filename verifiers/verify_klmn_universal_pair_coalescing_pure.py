#!/usr/bin/env python3
"""
Standalone Pure-Stdlib Finite Test Suite for
paper/paper_knnn_pure.tex:
  - Lemma 1: 3-Line K_{1,2,2} Pyramid Parity Lemma (64 local Z_2 states + 3 families at n=4,5,6 + 30 Z_2 switches)
  - Lemma 2: 6-Line Pair-Coalescing Hankel Rank Lemma (512 XOR-normalized n=4 reps, 16 n=5 & 50 n=6 bracelets in GF16/F_p, 200 random n=5..8 in GF16)
  - Lemma 3: Exact Finite-r Decoupled (s, d) Antipodal Inequality (498 exhaustive bracelets r=2,3,4 + 2010 seqs r=5,10,25)
  - Sections 4-5: Selected arithmetic checks for Theorem A (16/21), Theorem B (>0.7863759), Corollary C (incl. k=2,4,8,16 finite-r regression), and odd averaging

Hygiene guarantees:
  - 100% Python stdlib only (no external packages, no SAT solvers).
  - Zero `assert` statements (explicit `RuntimeError` guards).
  - Zero `/` or `//` division operators (uses `divmod` and exact integers).
  - Zero floating-point literals or `float()`/`math` calls (`time.monotonic_ns()`).
  - Runs cleanly under `python3 -B -O -W error`.
"""
from functools import cmp_to_key
import itertools
import random
import time


def _fail(msg):
    raise RuntimeError("VERIFICATION FAILED: " + msg)


def _div_exact(a, b):
    if b == 0:
        _fail("division by zero")
    q, r = divmod(a, b)
    if r != 0:
        _fail("inexact integer division")
    return q


def _floor_div(a, b):
    if b == 0:
        _fail("division by zero")
    q, _ = divmod(a, b)
    return q


def _ceil_div(a, b):
    if b <= 0:
        _fail("non-positive divisor in ceil_div")
    q, r = divmod(a, b)
    return q if r == 0 else q + 1


# ============================================================================
# 0. EXACT GF(2^16) AND F_p ARITHMETIC
# ============================================================================
GF16_POLY = 0x1100B  # x^16 + x^12 + x^3 + x + 1 (primitive over F_2)
GF16_ORDER = 65535
PRIME_P = 1000000007


def _build_gf16():
    exp = [0] * (2 * GF16_ORDER)
    log = [0] * 65536
    x = 1
    seen = set()
    for i in range(GF16_ORDER):
        if x in seen:
            _fail("GF(2^16) polynomial not primitive")
        seen.add(x)
        exp[i] = x
        exp[i + GF16_ORDER] = x
        log[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    if x != 1:
        _fail("GF(2^16) generator order mismatch")
    for d in (3, 5, 17, 257):
        if exp[_div_exact(GF16_ORDER, d)] == 1:
            _fail("GF(2^16) proper sub-order")
    return exp, log


GF16_EXP, GF16_LOG = _build_gf16()


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        _fail("GF(2^16) inv(0)")
    return GF16_EXP[GF16_ORDER - GF16_LOG[a]]


def gf16_pow(a, k):
    if k < 0:
        if a == 0:
            _fail("GF(2^16) negative power of 0")
        return gf16_pow(gf16_inv(a), -k)
    if k == 0:
        return 1
    if a == 0:
        return 0
    _, rem = divmod(GF16_LOG[a] * k, GF16_ORDER)
    return GF16_EXP[rem]


def lagrange_gf16(nodes):
    n = len(nodes)
    out = []
    for i in range(n):
        pr = 1
        xi = nodes[i]
        for j in range(n):
            if j != i:
                d = xi ^ nodes[j]
                if d == 0:
                    _fail("duplicate GF16 node")
                pr = gf16_mul(pr, d)
        out.append(gf16_inv(pr))
    return out


def lagrange_fp(nodes):
    n = len(nodes)
    out = []
    for i in range(n):
        pr = 1
        xi = nodes[i]
        for j in range(n):
            if j != i:
                _, d = divmod(xi - nodes[j], PRIME_P)
                if d == 0:
                    _fail("duplicate F_p node")
                _, pr = divmod(pr * d, PRIME_P)
        out.append(pow(pr, PRIME_P - 2, PRIME_P))
    return out


def rank_gf16(rows):
    if not rows:
        return 0
    m = [r[:] for r in rows]
    nr = len(m)
    nc = len(m[0])
    rk = 0
    for c in range(nc):
        piv = -1
        for r in range(rk, nr):
            if m[r][c]:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            m[rk], m[piv] = m[piv], m[rk]
        ip = gf16_inv(m[rk][c])
        pr = m[rk]
        for j in range(c, nc):
            if pr[j]:
                pr[j] = gf16_mul(pr[j], ip)
        for r in range(rk + 1, nr):
            fac = m[r][c]
            if fac:
                rr = m[r]
                for j in range(c, nc):
                    if pr[j]:
                        rr[j] ^= gf16_mul(fac, pr[j])
        rk += 1
        if rk == nr:
            break
    return rk


def rank_fp(rows):
    if not rows:
        return 0
    m = [r[:] for r in rows]
    nr = len(m)
    nc = len(m[0])
    rk = 0
    for c in range(nc):
        piv = -1
        for r in range(rk, nr):
            if m[r][c]:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            m[rk], m[piv] = m[piv], m[rk]
        ip = pow(m[rk][c], PRIME_P - 2, PRIME_P)
        pr = m[rk]
        for j in range(c, nc):
            if pr[j]:
                _, pr[j] = divmod(pr[j] * ip, PRIME_P)
        for r in range(rk + 1, nr):
            fac = m[r][c]
            if fac:
                rr = m[r]
                for j in range(c, nc):
                    if pr[j]:
                        _, rr[j] = divmod(rr[j] - fac * pr[j], PRIME_P)
        rk += 1
        if rk == nr:
            break
    return rk


def sample_distinct_ints(rng, lo, hi, k):
    chosen = []
    seen = set()
    while len(chosen) < k:
        v = rng.randrange(lo, hi)
        if v not in seen:
            seen.add(v)
            chosen.append(v)
    return chosen


def count_A4(M, m, n):
    tot = 0
    for b1 in range(m):
        r1 = M[b1]
        for b2 in range(b1 + 1, m):
            r2 = M[b2]
            d = 0
            for c in range(n):
                if r1[c] != r2[c]:
                    d += 1
            tot += d * (n - d)
    return tot


def build_hankel_sym_gf16(m, n, M, xB, uC):
    rB = _floor_div(m, 2)
    rC = _floor_div(n, 2)
    lB = lagrange_gf16(xB)
    lC = lagrange_gf16(uC)
    pB = [[gf16_pow(xB[b], k) for k in range(2 * rB)] for b in range(m)]
    pC = [[gf16_pow(uC[c], k) for k in range(2 * rC)] for c in range(n)]
    dim = rB * rC
    H = [[0] * dim for _ in range(dim)]
    for i in range(rB):
        for j in range(rC):
            rid = i * rC + j
            for k in range(rB):
                for l in range(rC):
                    cid = k * rC + l
                    s = 0
                    for b in range(m):
                        lb = lB[b]
                        pb = pB[b][i + k]
                        mb = M[b]
                        for c in range(n):
                            if mb[c]:
                                s ^= gf16_mul(gf16_mul(lb, lC[c]), gf16_mul(pb, pC[c][j + l]))
                    H[rid][cid] = s
    return H


def build_hankel_sym_fp(m, n, M, xB, uC):
    rB = _floor_div(m, 2)
    rC = _floor_div(n, 2)
    lB = lagrange_fp(xB)
    lC = lagrange_fp(uC)
    pB = [[pow(xB[b], k, PRIME_P) for k in range(2 * rB)] for b in range(m)]
    pC = [[pow(uC[c], k, PRIME_P) for k in range(2 * rC)] for c in range(n)]
    dim = rB * rC
    H = [[0] * dim for _ in range(dim)]
    for i in range(rB):
        for j in range(rC):
            rid = i * rC + j
            for k in range(rB):
                for l in range(rC):
                    cid = k * rC + l
                    s = 0
                    for b in range(m):
                        lb = lB[b]
                        pb = pB[b][i + k]
                        mb = M[b]
                        for c in range(n):
                            if mb[c]:
                                _, t = divmod(lb * lC[c], PRIME_P)
                                _, t = divmod(t * pb, PRIME_P)
                                _, t = divmod(t * pC[c][j + l], PRIME_P)
                                _, s = divmod(s + t, PRIME_P)
                    H[rid][cid] = s
    return H


def enum_necklaces(m, n):
    seen = set()
    res = []
    for comb in itertools.combinations(range(m + n), m):
        s = [1] * (m + n)
        for idx in comb:
            s[idx] = 0
        t = tuple(s)
        rots = [t[k:] + t[:k] for k in range(m + n)]
        tr = t[::-1]
        rots += [tr[k:] + tr[:k] for k in range(m + n)]
        c = min(rots)
        if c not in seen:
            seen.add(c)
            res.append(c)
    return res


# ============================================================================
# EXACT INTEGER GEOMETRY FOR SECTION 1 DRAWING CHECKS
# ============================================================================
def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def seg_cross(p1, p2, p3, p4):
    o1 = orient(p1, p2, p3)
    o2 = orient(p1, p2, p4)
    o3 = orient(p3, p4, p1)
    o4 = orient(p3, p4, p2)
    if o1 == 0 or o2 == 0 or o3 == 0 or o4 == 0:
        _fail("collinear vertices")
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
    _fail("parallel spokes")


def rot_from_pts(V, parts, pts):
    rots = []
    for v in range(V):
        vx, vy = pts[v]
        nbrs = [(pts[u][0] - vx, pts[u][1] - vy, u) for u in range(V) if parts[u] != parts[v]]

        def _c(a, b):
            return cmp_ccw((a[0], a[1]), (b[0], b[1]))

        nbrs.sort(key=cmp_to_key(_c))
        rots.append([item[2] for item in nbrs])
    return rots


def make_int_harborth(n):
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    pts = []
    h1 = _ceil_div(n, 2)
    h2 = n - h1
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(h1):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(h2):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    return pts


def make_int_M0(n):
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    pts = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for j in range(n):
            rad = 100000 + 10000 * j
            eps = 3 * (j + 1) * (j + 1) + (p + 1)
            pts.append((rad * dx + eps * nx, rad * dy + eps * ny))
    return pts


def make_int_nested(n):
    h1 = _floor_div(n, 2)
    h2 = n - h1
    pts = []
    for i in range(h1):
        pts.append((13 * (i + 1) + 5, 1000000 + 100000 * i))
    for i in range(h2):
        pts.append((-17 * (i + 1) - 7, -1000000 - 100000 * i))
    for i in range(h1):
        pts.append((1000000 + 100000 * i, 19 * (i + 1) + 11))
    for i in range(h2):
        pts.append((-1000000 - 100000 * i, -23 * (i + 1) - 13))
    for i in range(h1):
        rad = 100 + 10 * i
        pts.append((100 * rad - 3 * i - 1, 17 * rad + 5 * i + 2))
    for i in range(h2):
        rad = 100 + 10 * i
        pts.append((-100 * rad + 3 * i + 2, -17 * rad - 5 * i - 1))
    return pts


# ============================================================================
# SECTION 1: LEMMA 1 (64 LOCAL Z_2 STATES + EXACT DRAWINGS + 30 Z_2 SWITCHES)
# ============================================================================
def verify_section_1():
    print("[Section 1] Lemma 1: K_{1,2,2} Pyramid Parity (All 64 Local States + Drawings + Z_2 Switches)", flush=True)
    # 1a. Exhaustive verification over all 2^6 = 64 binary tournaments on 4 spokes {b1, b2, c1, c2} at a!
    # 6 pairs: (b1,b2), (c1,c2), (b1,c1), (b1,c2), (b2,c1), (b2,c2) with R(y,x) = 1 ^ R(x,y)
    for mask in range(64):
        rb = (mask >> 0) & 1
        rc = (mask >> 1) & 1
        m11 = (mask >> 2) & 1
        m12 = (mask >> 3) & 1
        m21 = (mask >> 4) & 1
        m22 = (mask >> 5) & 1
        # S1 = R(b1,b2) + R(c1,c2) + R(b1,c2) + R(c1,b2)
        s1 = rb ^ rc ^ m12 ^ (1 ^ m21)
        # S2 = R(b1,b2) + R(c2,c1) + R(b1,c1) + R(c2,b2)
        s2 = rb ^ (1 ^ rc) ^ m11 ^ (1 ^ m22)
        delta = m11 ^ m12 ^ m21 ^ m22
        if (s1 ^ s2) != (1 ^ delta):
            _fail(f"S1 ^ S2 != 1 ^ delta at mask={mask}")
        # Verify I1 and I2 disjointness (each has 5 unordered independent edge pairs, total 10 distinct)
    i1 = {("b1c1", "b2c2"), ("ab1", "b2c2"), ("ab2", "b1c1"), ("ac1", "b2c2"), ("ac2", "b1c1")}
    i2 = {("b1c2", "b2c1"), ("ab1", "b2c1"), ("ab2", "b1c2"), ("ac2", "b2c1"), ("ac1", "b1c2")}
    if len(i1) != 5 or len(i2) != 5 or len(i1 & i2) != 0:
        _fail("I1 and I2 are not disjoint 5-sets")

    # 1b. Exact check on Harborth, M=0, Nested_6ray at n=4, 5, 6!
    checks = 0
    for n in (4, 5, 6):
        V = 3 * n
        parts = [0] * n + [1] * n + [2] * n
        edges = [(u, v) for u in range(V) for v in range(u + 1, V) if parts[u] != parts[v]]
        et = [0 if (parts[u], parts[v]) == (0, 1) else (1 if (parts[u], parts[v]) == (0, 2) else 2) for u, v in edges]
        for dname, pts in [("Harborth", make_int_harborth(n)), ("M=0", make_int_M0(n)), ("Nested", make_int_nested(n))]:
            cb = [0, 0, 0]
            cm = [0, 0, 0]
            for i in range(len(edges)):
                u1, v1 = edges[i]
                for j in range(i + 1, len(edges)):
                    u2, v2 = edges[j]
                    if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                        continue
                    if seg_cross(pts[u1], pts[v1], pts[u2], pts[v2]):
                        if et[i] == et[j]:
                            cb[et[i]] += 1
                        else:
                            t1, t2 = (et[i], et[j]) if et[i] < et[j] else (et[j], et[i])
                            if (t1, t2) == (0, 1):
                                cm[0] += 1
                            elif (t1, t2) == (0, 2):
                                cm[1] += 1
                            else:
                                cm[2] += 1
            rots = rot_from_pts(V, parts, pts)
            cn2 = _floor_div(n * (n - 1), 2)
            cn2_sq = cn2 * cn2
            opp_b = [2, 1, 0]
            opp_m = [(1, 2), (0, 2), (0, 1)]
            for pv in range(3):
                o0, o1 = [p for p in (0, 1, 2) if p != pv]
                rhs = 0
                for idx_v in range(n):
                    pos0 = [0] * n
                    pos1 = [0] * n
                    for pos, u in enumerate(rots[pv * n + idx_v]):
                        if parts[u] == o0:
                            pos0[u - o0 * n] = pos
                        elif parts[u] == o1:
                            pos1[u - o1 * n] = pos
                    M = [[1 if pos0[i] < pos1[j] else 0 for j in range(n)] for i in range(n)]
                    rhs += cn2_sq - count_A4(M, n, n)
                lhs = n * cb[opp_b[pv]] + (n - 1) * (cm[opp_m[pv][0]] + cm[opp_m[pv][1]])
                if lhs < rhs:
                    _fail(f"Lemma 1 violated on n={n} {dname} part {pv}: {lhs} < {rhs}")
                checks += 1

    # 1c. 30 adversarial random Z_2 edge-vertex switch drawings of K_{5,5,5} with non-transitive adjacent crossings!
    n = 5
    V = 3 * n
    parts = [0] * n + [1] * n + [2] * n
    edges = [(u, v) for u in range(V) for v in range(u + 1, V) if parts[u] != parts[v]]
    edge_idx = {e: idx for idx, e in enumerate(edges)}
    pts = make_int_harborth(n)
    # Full independent crossing parity matrix + adjacent M_A[a][b][c]
    ind_par = {}
    for i in range(len(edges)):
        u1, v1 = edges[i]
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            if u1 == u2 or u1 == v2 or v1 == u2 or v1 == v2:
                continue
            ind_par[(i, j)] = 1 if seg_cross(pts[u1], pts[v1], pts[u2], pts[v2]) else 0
    rots = rot_from_pts(V, parts, pts)
    M_A = []
    for a in range(n):
        posB = [0] * n
        posC = [0] * n
        for pos, u in enumerate(rots[a]):
            if parts[u] == 1:
                posB[u - n] = pos
            elif parts[u] == 2:
                posC[u - 2 * n] = pos
        M_A.append([[1 if posB[b] < posC[c] else 0 for c in range(n)] for b in range(n)])

    rng = random.Random(20262001)
    cn2 = _floor_div(n * (n - 1), 2)
    cn2_sq = cn2 * cn2
    for trial in range(30):
        for _ in range(15):
            v = rng.randrange(V)
            ei = rng.randrange(len(edges))
            u, w = edges[ei]
            if v == u or v == w:
                continue
            # Flip R_D(ei, f) for every edge f incident to v
            for fi, (x, y) in enumerate(edges):
                if x != v and y != v:
                    continue
                if u != x and u != y and w != x and w != y:
                    key = (ei, fi) if ei < fi else (fi, ei)
                    ind_par[key] ^= 1
                else:
                    # Adjacent pair: check if shared vertex is in A and one edge is AB, other is AC
                    sh = u if (u == x or u == y) else w
                    if parts[sh] == 0:
                        o1 = w if u == sh else u
                        o2 = y if x == sh else x
                        if parts[o1] == 1 and parts[o2] == 2:
                            M_A[sh][o1 - n][o2 - 2 * n] ^= 1
                        elif parts[o1] == 2 and parts[o2] == 1:
                            M_A[sh][o2 - n][o1 - 2 * n] ^= 1
        # Count c(BC,BC), c(AB,BC), c(AC,BC)
        c_bc = 0
        c_ab_bc = 0
        c_ac_bc = 0
        for (i, j), val in ind_par.items():
            if not val:
                continue
            p1 = (parts[edges[i][0]], parts[edges[i][1]])
            p2 = (parts[edges[j][0]], parts[edges[j][1]])
            if p1 == (1, 2) and p2 == (1, 2):
                c_bc += 1
            elif (p1 == (0, 1) and p2 == (1, 2)) or (p2 == (0, 1) and p1 == (1, 2)):
                c_ab_bc += 1
            elif (p1 == (0, 2) and p2 == (1, 2)) or (p2 == (0, 2) and p1 == (1, 2)):
                c_ac_bc += 1
        rhs = sum(cn2_sq - count_A4(M_A[a], n, n) for a in range(n))
        lhs = n * c_bc + (n - 1) * (c_ab_bc + c_ac_bc)
        if lhs < rhs:
            _fail(f"Lemma 1 Z_2 switch violation on trial {trial}: {lhs} < {rhs}")
        checks += 1
    print(f"  PASS: All 64 local Z_2 states + {checks} drawing & Z_2-switch checks.", flush=True)


# ============================================================================
# SECTION 2: LEMMA 2 (PAIR-COALESCING HANKEL RANK — EVEN & ODD, GF16 & F_p)
# ============================================================================
def all_matchings_of_size(n, r):
    """Generate all matchings of r disjoint pairs from {0, ..., n-1} (n = 2r or 2r+1)."""
    if n == 2 * r:
        def rec(rem):
            if not rem:
                yield []
                return
            a = rem[0]
            for idx in range(1, len(rem)):
                b = rem[idx]
                rest = rem[1:idx] + rem[idx + 1:]
                for sub in rec(rest):
                    yield [(a, b)] + sub
        yield from rec(list(range(n)))
    else:
        for skip in range(n):
            base = [i for i in range(n) if i != skip]
            def rec2(rem):
                if not rem:
                    yield []
                    return
                a = rem[0]
                for idx in range(1, len(rem)):
                    b = rem[idx]
                    rest = rem[1:idx] + rem[idx + 1:]
                    for sub in rec2(rest):
                        yield [(a, b)] + sub
            yield from rec2(base)


def max_matching_delta(M, n):
    r = _floor_div(n, 2)
    ms = list(all_matchings_of_size(n, r))
    best = 0
    for mB in ms:
        rx = [[M[a][c] ^ M[b][c] for c in range(n)] for (a, b) in mB]
        w = [[0] * n for _ in range(n)]
        for c1 in range(n):
            for c2 in range(c1 + 1, n):
                s = sum(1 for row in rx if row[c1] != row[c2])
                w[c1][c2] = s
                w[c2][c1] = s
        for mC in ms:
            val = sum(w[c1][c2] for (c1, c2) in mC)
            if val > best:
                best = val
    return best


def verify_section_2():
    print("[Section 2] Lemma 2: Pair-Coalescing Hankel Rank (512 n=4 reps, n=5,6 bracelets, 200 random n=5..8 in GF16)", flush=True)
    rng = random.Random(20262002)
    tot_checks = 0

    # 2a. All 512 XOR-normalized 4x4 representatives (both GF16 and F_p; XOR normalization preserves char-2 H)
    x16 = sample_distinct_ints(rng, 1, 65536, 4)
    u16 = sample_distinct_ints(rng, 1, 65536, 4)
    xp = sample_distinct_ints(rng, 1, PRIME_P, 4)
    up = sample_distinct_ints(rng, 1, PRIME_P, 4)
    cn2_4 = 6
    den_4 = 36
    for mask in range(512):
        M = [[0] * 4 for _ in range(4)]
        for i in range(3):
            for j in range(3):
                if (mask >> (3 * i + j)) & 1:
                    M[i][j] = 1
        rk2 = rank_gf16(build_hankel_sym_gf16(4, 4, M, x16, u16))
        rkp = rank_fp(build_hankel_sym_fp(4, 4, M, xp, up))
        rm = max_matching_delta(M, 4)
        a4 = count_A4(M, 4, 4)
        avg_lb = _ceil_div(4 * a4, den_4)
        if rm < avg_lb or rk2 < rm or rkp < rm:
            _fail(f"Lemma 2 failed at n=4 mask={mask}: rk2={rk2}, rkp={rkp}, rm={rm}, avg={avg_lb}")
        tot_checks += 1

    # 2b. All 16 binary bracelets at odd n = 5 (unpaired-node coalescing) and all 50 binary bracelets at n = 6!
    for n in (5, 6):
        r = _floor_div(n, 2)
        x16 = sample_distinct_ints(rng, 1, 65536, n)
        u16 = sample_distinct_ints(rng, 1, 65536, n)
        xp = sample_distinct_ints(rng, 1, PRIME_P, n)
        up = sample_distinct_ints(rng, 1, PRIME_P, n)
        cn2 = _floor_div(n * (n - 1), 2)
        den = cn2 * cn2
        necks = enum_necklaces(n, n)
        for nk in necks:
            bp = [i for i, ch in enumerate(nk) if ch == 0]
            cp = [i for i, ch in enumerate(nk) if ch == 1]
            M = [[1 if bp[b] < cp[c] else 0 for c in range(n)] for b in range(n)]
            rk2 = rank_gf16(build_hankel_sym_gf16(n, n, M, x16, u16))
            rkp = rank_fp(build_hankel_sym_fp(n, n, M, xp, up))
            rm = max_matching_delta(M, n)
            a4 = count_A4(M, n, n)
            avg_lb = _ceil_div(r * r * a4, den)
            if rm < avg_lb or rk2 < rm or rkp < rm:
                _fail(f"Lemma 2 failed at n={n}: rk2={rk2}, rkp={rkp}, rm={rm}, avg={avg_lb}")
            tot_checks += 1

    # 2c. 200 random binary matrices across n = 5, 6, 7, 8 in GF(2^16) (random matching bound + direct rank)
    for n in (5, 6, 7, 8):
        r = _floor_div(n, 2)
        x16 = sample_distinct_ints(rng, 1, 65536, n)
        u16 = sample_distinct_ints(rng, 1, 65536, n)
        cn2 = _floor_div(n * (n - 1), 2)
        den = cn2 * cn2
        for _ in range(50):
            M = [[rng.randrange(2) for _ in range(n)] for _ in range(n)]
            rk2 = rank_gf16(build_hankel_sym_gf16(n, n, M, x16, u16))
            a4 = count_A4(M, n, n)
            avg_lb = _ceil_div(r * r * a4, den)
            if rk2 < avg_lb:
                _fail(f"Lemma 2 random matrix failed at n={n}: rk2={rk2} < avg_lb={avg_lb}")
            # Also test 5 explicit random matchings directly!
            for _ in range(5):
                pb = list(range(n))
                pc = list(range(n))
                rng.shuffle(pb)
                rng.shuffle(pc)
                cnt = 0
                for p in range(r):
                    b1, b2 = pb[2 * p], pb[2 * p + 1]
                    for q in range(r):
                        c1, c2 = pc[2 * q], pc[2 * q + 1]
                        if (M[b1][c1] ^ M[b1][c2] ^ M[b2][c1] ^ M[b2][c2]) == 1:
                            cnt += 1
                if rk2 < cnt:
                    _fail(f"Lemma 2 explicit matching failed at n={n}: rk2={rk2} < cnt={cnt}")
            tot_checks += 1
    print(f"  PASS: {tot_checks} exact GF(2^16) & F_p Pair-Coalescing rank checks.", flush=True)


# ============================================================================
# SECTION 3: LEMMA 3 (EXACT FINITE-r DECOUPLED (s, d) ANTIPODAL INEQUALITY)
# ============================================================================
def verify_section_3():
    print("[Section 3] Lemma 3: Exact Finite-r Decoupled (s, d) Antipodal Inequality (498 bracelets r=2,3,4 + 2010 seqs)", flush=True)
    # 3a. Exhaustive over ALL canonical binary bracelets at r = 2 (8), r = 3 (50), r = 4 (440)!
    for r in (2, 3, 4):
        n = 2 * r
        necks = enum_necklaces(n, n)
        min_gap = 10 ** 18
        for nk in necks:
            prefC = [0] * (2 * n + 1)
            for i, ch in enumerate(nk):
                prefC[i + 1] = prefC[i] + (1 if ch == 1 else 0)
            f = [prefC[i] for i, ch in enumerate(nk) if ch == 0]
            # Verify formula (1): closed-form rk_anti equals direct counting over (p, q)!
            bp = [i for i, ch in enumerate(nk) if ch == 0]
            cp = [i for i, ch in enumerate(nk) if ch == 1]
            M = [[1 if bp[b] < cp[c] else 0 for c in range(n)] for b in range(n)]
            direct_rka = 0
            for p in range(r):
                for q in range(r):
                    if (M[p][q] ^ M[p][q + r] ^ M[p + r][q] ^ M[p + r][q + r]) == 1:
                        direct_rka += 1
            formula_rka = sum(min(f[p + r] - f[p], n - (f[p + r] - f[p])) for p in range(r))
            if direct_rka != formula_rka:
                _fail(f"Antipodal rank formula mismatch at r={r}: {direct_rka} != {formula_rka}")
            a4 = count_A4(M, n, n)
            a4_f = sum((f[j] - f[i]) * (n - (f[j] - f[i])) for i in range(n) for j in range(i + 1, n))
            if a4 != a4_f:
                _fail(f"A4 formula mismatch at r={r}")
            gap = (4 * (r ** 4) - r * r) - 3 * ((r * r - formula_rka) ** 2) - 3 * a4
            if gap < 0:
                _fail(f"Lemma 3 violated at r={r}: gap={gap}")
            if gap < min_gap:
                min_gap = gap
        if min_gap != 0:
            _fail(f"Expected exact tightness min_gap == 0 at r={r}, got {min_gap}")
        print(f"  r={r} (n={n}, ALL {len(necks):3d} bracelets): PASS! min_gap = {min_gap} (exact tight!)", flush=True)

    # 3b. 2010 random & extremal monotone sequences at r = 5, 10, 25!
    rng = random.Random(20262003)
    for r in (5, 10, 25):
        n = 2 * r
        # Include alternating f_i = i (gap == 0!) and Harborth f = [0]*r + [r]*r
        seqs = [
            list(range(n)),
            [0] * r + [r] * r,
            [0] * n,
        ]
        for _ in range(667):
            seqs.append(sorted(rng.randrange(0, n + 1) for _ in range(n)))
        min_gap = 10 ** 18
        for f in seqs:
            rka = sum(min(f[p + r] - f[p], n - (f[p + r] - f[p])) for p in range(r))
            a4 = sum((f[j] - f[i]) * (n - (f[j] - f[i])) for i in range(n) for j in range(i + 1, n))
            gap = (4 * (r ** 4) - r * r) - 3 * ((r * r - rka) ** 2) - 3 * a4
            if gap < 0:
                _fail(f"Lemma 3 violated at r={r}: gap={gap}")
            if gap < min_gap:
                min_gap = gap
        if min_gap != 0:
            _fail(f"Expected exact tightness min_gap == 0 at r={r}, got {min_gap}")
    print("  PASS: Exact finite-r Lemma 3 checked across 498 exhaustive bracelets + 2010 large sequences (min_gap=0).", flush=True)


# ============================================================================
# SECTION 4 & 5: EXACT INTEGER CERTIFICATION OF THEOREMS A, B, COROLLARY C & AVERAGING
# ============================================================================
def verify_sections_4_5():
    print("[Section 4 & 5] Exact Pure-Integer Certification of Theorem A (16/21), Theorem B (>0.7863759), Corollary C & Odd Averaging", flush=True)
    # Theorem A exact check: (3*(8 - 4p) + 4*(6 + 3p)) / (7 * 9) == 48 / 63 == 16 / 21
    if 48 * 21 != 63 * 16:
        _fail("Theorem A rational identity failed")

    # Theorem B exact check:
    # Crossing point of f1(t) = 6 + 3t and f2(t) = 20/3 + (1 - t)^2:
    # 3 t^2 - 15 t + 5 = 0 -> t* = (15 - sqrt(165)) / 6, f1(t*) = (27 - sqrt(165)) / 2,
    # bound = (27 - sqrt(165)) / 18.
    # Verify exact integer witness: (27 - sqrt(165)) / 18 > 7863759 / 10000000
    # <=> 27 * 10^7 - 18 * 7863759 > 10^7 * sqrt(165)
    lhs_int = 27 * 10000000 - 18 * 7863759
    if lhs_int <= 0:
        _fail("Theorem B sign check failed")
    margin_sq = lhs_int * lhs_int - 165 * (10000000 ** 2)
    if margin_sq != 3137666244 or margin_sq <= 0:
        _fail(f"Theorem B exact squared margin mismatch: {margin_sq}")
    # Also check upper digit: (27 - sqrt(165)) / 18 < 7863760 / 10000000
    lhs_hi = 27 * 10000000 - 18 * 7863760
    if lhs_hi * lhs_hi >= 165 * (10000000 ** 2):
        _fail("Theorem B upper digit check failed")
    print(f"  Theorem B certified: 0.7863759 < (27 - sqrt(165))/18 < 0.7863760 (exact sq margin = +{margin_sq})", flush=True)

    # Corollary C exact AM-GM check: for every rational u = a/b >= 0 and tau = p/q > 0,
    # (1/(2 tau) + 2 tau u)^2 - 4 u = (1/(2 tau) - 2 tau u)^2 >= 0!
    for u_num in range(0, 34):
        # u = u_num / 100 in [0, 0.33]
        for tau_num in (1, 2, 3, 5, 10, 20):
            # tau = tau_num / 4
            # Check (4 / (2 * tau_num) + 2 * tau_num * u_num / 400)^2 >= 4 * u_num / 100
            # Multiply through by (200 * tau_num)^2:
            A = 400 + tau_num * tau_num * u_num
            B_sq = 1600 * tau_num * tau_num * u_num
            diff = A * A - B_sq
            expected = (400 - tau_num * tau_num * u_num) ** 2
            if diff != expected or diff < 0:
                _fail("Corollary C AM-GM identity failed")

    # Corollary C finite-r counterfamily regression test (k = 2, 4, 8, 16; r = k^2; f_i = i - floor(i/(2k))):
    # Verifies exact p_Delta > 1/3 numerators (176, 12032, 782336, 50266112) with 1 - theta_anti = 1/(2k),
    # and certifies the repaired exact finite-r bound (1 - theta_anti)^2 <= U_r(p_Delta) >= 0 in integers!
    expected_nums = {2: 176, 4: 12032, 8: 782336, 16: 50266112}
    for k in (2, 4, 8, 16):
        r = k * k
        n = 2 * r
        f = [i - _floor_div(i, 2 * k) for i in range(n)]
        rka = sum(min(f[p + r] - f[p], n - (f[p + r] - f[p])) for p in range(r))
        deficit = r * r - rka
        if 2 * deficit != k * k * k:
            _fail(f"Corollary C counterfamily deficit mismatch at k={k}: {deficit}")
        # O(n) exact sum for A4(f) = sum_{0<=i<j<n} (f_j - f_i)*(n - (f_j - f_i))
        # = n * sum_j (2j - n + 1) f_j - (n * sum_j f_j^2 - (sum_j f_j)^2)
        s_lin = sum((2 * j - n + 1) * f[j] for j in range(n))
        s_f = sum(f)
        s_f2 = sum(val * val for val in f)
        a4 = n * s_lin - (n * s_f2 - s_f * s_f)
        cn2 = r * (2 * r - 1)
        excess_num = 3 * a4 - cn2 * cn2
        if excess_num != expected_nums[k] or excess_num != 3 * (k ** 6) - (k ** 4) or excess_num <= 0:
            _fail(f"Corollary C counterfamily excess mismatch at k={k}: {excess_num}")
        # Repaired exact finite-r bound: 3 * (r^2 - rka)^2 <= (4 r^4 - r^2) - 3 * A4 and 3 * A4 <= 4 r^4 - r^2
        u_num = (4 * (r ** 4) - r * r) - 3 * a4
        if u_num < 0 or 3 * deficit * deficit > u_num:
            _fail(f"Corollary C repaired finite-r bound failed at k={k}")
    print("  Corollary C regression passed: k=2,4,8,16 exact numerators & repaired (1-theta)^2 <= U_r(p) verified.", flush=True)

    # Section 5: Odd-to-even subdrawing averaging inequality for odd n = 2r + 1 >= 5:
    # (n - 2)(n - 1)^2 >= (n - 2)^2 * n  <=>  (n - 2) * ((n - 1)^2 - n(n - 2)) = (n - 2) * 1 > 0!
    for n in range(5, 101, 2):
        diff = (n - 2) * (n - 1) * (n - 1) - (n - 2) * (n - 2) * n
        if diff != n - 2 or diff <= 0:
            _fail(f"Odd-to-even averaging inequality failed at n={n}")
    print("  PASS: Theorem A (16/21), Theorem B (>0.7863759), Corollary C finite-r/AM-GM, and odd averaging checked.", flush=True)


def main():
    t0 = time.monotonic_ns()
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_sections_4_5()
    elapsed_ms = _floor_div(time.monotonic_ns() - t0, 1000000)
    sec, ms = divmod(elapsed_ms, 1000)
    print(f"ALL SECTIONS PASSED 100% ({sec}.{ms:03d}s)", flush=True)


if __name__ == "__main__":
    main()
