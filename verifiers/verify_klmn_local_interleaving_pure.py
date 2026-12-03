#!/usr/bin/env python3
"""
Standalone Pure-Stdlib Algebraic & Combinatorial Verifier for
Theorems 1-4 and Proposition 5 (Local Interleaving Hankel Bounds,
Exact Well-Interleaved Harborth Theorems, Tropical Alternating Proof,
and Coupled 3-Axis Space S_{3-axis}(2r, 2r, 2r)).

Hygiene guarantees:
  - 100% Python stdlib only (no external packages, no SAT solvers).
  - Zero `assert` statements (explicit `RuntimeError` guards).
  - Zero `/` or `//` division operators (uses `divmod` and exact integers).
  - Zero floating-point literals or `float()`/`math` calls (`time.monotonic_ns()`
    and exact integer/rational geometry throughout).
  - Runs cleanly under `python3 -B -O -W error`.
"""
from functools import cmp_to_key
import itertools
import random
import sys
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
# 0. EXACT GF(2^16) AND F_p ARITHMETIC (PRIMITIVITY & ZERO-POWER CHECKED)
# ============================================================================
GF16_POLY = 0x1100B  # x^16 + x^12 + x^3 + x + 1 (primitive over F_2)
GF16_ORDER = 65535
PRIME_P = 1000000007


def _build_gf16_tables():
    exp = [0] * (2 * GF16_ORDER)
    log = [0] * 65536
    x = 1
    seen = set()
    for i in range(GF16_ORDER):
        if x in seen:
            _fail("GF(2^16) polynomial is not primitive")
        seen.add(x)
        exp[i] = x
        exp[i + GF16_ORDER] = x
        log[x] = i
        x <<= 1
        if x & 0x10000:
            x ^= GF16_POLY
    if x != 1:
        _fail("GF(2^16) generator did not return to 1 at 65535")
    # Verify irreducible / primitive order via maximal proper divisors of 65535 = 3*5*17*257
    for d in (3, 5, 17, 257):
        q = _div_exact(GF16_ORDER, d)
        if exp[q] == 1:
            _fail("GF(2^16) generator has proper sub-order")
    return exp, log


GF16_EXP, GF16_LOG = _build_gf16_tables()


def gf16_mul(a, b):
    if a == 0 or b == 0:
        return 0
    return GF16_EXP[GF16_LOG[a] + GF16_LOG[b]]


def gf16_inv(a):
    if a == 0:
        _fail("GF(2^16) inversion of zero")
    return GF16_EXP[GF16_ORDER - GF16_LOG[a]]


def gf16_pow(a, k):
    if k < 0:
        if a == 0:
            _fail("GF(2^16) negative power of zero")
        return gf16_pow(gf16_inv(a), -k)
    if k == 0:
        return 1
    if a == 0:
        return 0
    _, rem = divmod(GF16_LOG[a] * k, GF16_ORDER)
    return GF16_EXP[rem]


def gf16_sqrt(a):
    if a == 0:
        return 0
    return gf16_pow(a, 1 << 15)


def lagrange_gf16(nodes):
    n = len(nodes)
    out = []
    for i in range(n):
        prod = 1
        xi = nodes[i]
        for j in range(n):
            if j != i:
                diff = xi ^ nodes[j]
                if diff == 0:
                    _fail("duplicate GF(2^16) node in Lagrange weights")
                prod = gf16_mul(prod, diff)
        out.append(gf16_inv(prod))
    return out


def lagrange_fp(nodes):
    n = len(nodes)
    out = []
    for i in range(n):
        prod = 1
        xi = nodes[i]
        for j in range(n):
            if j != i:
                _, diff = divmod(xi - nodes[j], PRIME_P)
                if diff == 0:
                    _fail("duplicate F_p node in Lagrange weights")
                _, prod = divmod(prod * diff, PRIME_P)
        out.append(pow(prod, PRIME_P - 2, PRIME_P))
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
        inv_p = gf16_inv(m[rk][c])
        pr = m[rk]
        for j in range(c, nc):
            if pr[j]:
                pr[j] = gf16_mul(pr[j], inv_p)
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


def nullspace_left_gf16(rows):
    nr = len(rows)
    nc = len(rows[0]) if nr else 0
    aug = [rows[i][:] + [1 if j == i else 0 for j in range(nr)] for i in range(nr)]
    rk = 0
    for c in range(nc):
        piv = -1
        for r in range(rk, nr):
            if aug[r][c]:
                piv = r
                break
        if piv == -1:
            continue
        if piv != rk:
            aug[rk], aug[piv] = aug[piv], aug[rk]
        inv_p = gf16_inv(aug[rk][c])
        pr = aug[rk]
        for j in range(c, nc + nr):
            if pr[j]:
                pr[j] = gf16_mul(pr[j], inv_p)
        for r in range(nr):
            if r != rk and aug[r][c]:
                fac = aug[r][c]
                rr = aug[r]
                for j in range(c, nc + nr):
                    if pr[j]:
                        rr[j] ^= gf16_mul(fac, pr[j])
        rk += 1
    return [aug[r][nc:] for r in range(rk, nr)]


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
        inv_p = pow(m[rk][c], PRIME_P - 2, PRIME_P)
        pr = m[rk]
        for j in range(c, nc):
            if pr[j]:
                _, pr[j] = divmod(pr[j] * inv_p, PRIME_P)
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
    if k > hi - lo:
        _fail("sample size exceeds range")
    chosen = []
    seen = set()
    while len(chosen) < k:
        v = rng.randrange(lo, hi)
        if v not in seen:
            seen.add(v)
            chosen.append(v)
    return chosen


def z_fn(k):
    return _floor_div(k, 2) * _floor_div(k - 1, 2)


def Z_fn(a, b):
    return z_fn(a) * z_fn(b)


def H_fn(l, m, n):
    return (
        Z_fn(l, m) + Z_fn(l, n) + Z_fn(m, n)
        + z_fn(l) * _floor_div(m * n, 2)
        + z_fn(m) * _floor_div(l * n, 2)
        + z_fn(n) * _floor_div(l * m, 2)
    )


# ============================================================================
# 1. EXACT INTEGER RECTILINEAR & EXACT INTEGER-GEODESIC CYLINDER DRAWINGS
# ============================================================================
def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def seg_cross(p1, p2, p3, p4):
    o1 = orient(p1, p2, p3)
    o2 = orient(p1, p2, p4)
    o3 = orient(p3, p4, p1)
    o4 = orient(p3, p4, p2)
    if o1 == 0 or o2 == 0 or o3 == 0 or o4 == 0:
        _fail("collinear vertices in rectilinear drawing")
    return (o1 * o2 < 0) and (o3 * o4 < 0)


def cmp_ccw_vectors(v1, v2):
    """Exact integer CCW cyclic comparator on nonzero 2D integer vectors."""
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


def rot_from_int_pts(V, parts, pts):
    rots = []
    for v in range(V):
        vx, vy = pts[v]
        nbrs = [(pts[u][0] - vx, pts[u][1] - vy, u) for u in range(V) if parts[u] != parts[v]]

        def _cmp(a, b):
            return cmp_ccw_vectors((a[0], a[1]), (b[0], b[1]))

        nbrs.sort(key=cmp_to_key(_cmp))
        rots.append([item[2] for item in nbrs])
    return rots


def make_int_harborth(l, m, n):
    """Exact integer rectilinear 6-ray Harborth drawing of K_{l,m,n} (exact cr = H(l,m,n))."""
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    sizes = [l, m, n]
    pts = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        sz = sizes[p]
        h1 = _ceil_div(sz, 2)
        h2 = sz - h1
        # Near ray (r ~ 100..900) and far opposite ray (r ~ 10000..30000), tiny quadratic perturbation
        for i in range(h1):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(h2):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    return pts


def make_int_skewed_2to1(n):
    """Exact integer rectilinear 6-ray drawing with 2:1 ray split."""
    dirs = [(1000, 0), (-500, 866), (-500, -866)]
    k = _floor_div(2 * n, 3)
    pts = []
    for p in range(3):
        dx, dy = dirs[p]
        nx, ny = -dy, dx
        for i in range(k):
            rad = 1000 + 200 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 1)
            pts.append((rad * dx + eps * nx, rad * dy + eps * ny))
        for i in range(n - k):
            rad = 100000 + 20000 * i
            eps = 3 * (i + 1) * (i + 1) + (p + 2)
            pts.append((-rad * dx + eps * nx, -rad * dy + eps * ny))
    return pts


def make_int_sepA(n):
    """Exact integer rectilinear drawing with A separated (c(AB, AC) = 0)."""
    pts = []
    h1 = _floor_div(n, 2)
    h2 = n - h1
    # A on y-axis (split h1 up, h2 down)
    for i in range(h1):
        pts.append((17 * (i + 1) + 3, 10000 + 1000 * i))
    for i in range(h2):
        pts.append((-19 * (i + 1) - 5, -10000 - 1000 * i))
    # B on x < 0 ray
    for i in range(n):
        pts.append((-10000 - 1000 * i, 23 * (i + 1) * (1 if (i & 1) == 0 else -1) + 7))
    # C on x > 0 ray
    for i in range(n):
        pts.append((10000 + 1000 * i, 29 * (i + 1) * (1 if (i & 1) == 0 else -1) + 11))
    return pts


def make_int_M0(n):
    """Exact integer rectilinear 3-cluster drawing with c_mix = 0 (3 outward radial rays at 120 deg)."""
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


def make_int_nested_6ray(n):
    """Exact integer Nested 6-Ray drawing: |C| << |A|, |B| so rkH(A)=rkH(B)=0, rkH(C)=r^2!"""
    h1 = _floor_div(n, 2)
    h2 = n - h1
    pts = []
    # A on y-axis (|y| ~ 10^6)
    for i in range(h1):
        pts.append((13 * (i + 1) + 5, 1000000 + 100000 * i))
    for i in range(h2):
        pts.append((-17 * (i + 1) - 7, -1000000 - 100000 * i))
    # B on x-axis (|x| ~ 10^6)
    for i in range(h1):
        pts.append((1000000 + 100000 * i, 19 * (i + 1) + 11))
    for i in range(h2):
        pts.append((-1000000 - 100000 * i, -23 * (i + 1) - 13))
    # C on tilted line (dx=100, dy=17) close to origin (|r| ~ 10000)
    for i in range(h1):
        rad = 100 + 10 * i
        pts.append((100 * rad - 3 * i - 1, 17 * rad + 5 * i + 2))
    for i in range(h2):
        rad = 100 + 10 * i
        pts.append((-100 * rad + 3 * i + 2, -17 * rad - 5 * i - 1))
    return pts


# Exact integer radial-angular geodesic cylinder model (ZERO floats!)
# Period is PER = 360000 (so half-period is 180000).
PER = 360000
HALF_PER = 180000


def int_dtheta(th1, th2):
    _, d = divmod(th2 - th1, PER)
    if d == HALF_PER:
        _fail("antipodal vertices in integer geodesic cylinder")
    if d > HALF_PER:
        d -= PER
    return d


def make_int_2sided_cylinder(n):
    """Exact integer Prop P2-4 2-sided interleaved geodesic cylinder drawing of K_{n,n,n}."""
    half = _floor_div(n, 2)
    r_vals = [0] * (3 * n)
    th_vals = [0] * (3 * n)
    # A on equator r = 100; B split r=45/220; C split r=55/180
    for i in range(n):
        r_vals[i] = 100
        _, th_vals[i] = divmod(_floor_div(PER * i, n) + 173 + 31 * i, PER)
    for i in range(half):
        r_vals[n + i] = 45
        _, th_vals[n + i] = divmod(_floor_div(PER * i, half) + 1109 + 47 * i, PER)
        r_vals[2 * n + i] = 55
        _, th_vals[2 * n + i] = divmod(_floor_div(PER * i, half) + _floor_div(PER, 2 * half) + 2113 + 53 * i, PER)
    rem = n - half
    for i in range(rem):
        r_vals[n + half + i] = 220
        _, th_vals[n + half + i] = divmod(_floor_div(PER * i, rem) + 3307 + 61 * i, PER)
        r_vals[2 * n + half + i] = 180
        _, th_vals[2 * n + half + i] = divmod(_floor_div(PER * i, rem) + _floor_div(PER, 2 * rem) + 4519 + 67 * i, PER)
    return r_vals, th_vals


def geodesic_cross_int(r_vals, th_vals, u1, v1, u2, v2):
    """Exact integer crossing count of two radial-angular geodesics (zero floats!)."""
    r1a, r1b = r_vals[u1], r_vals[v1]
    r2a, r2b = r_vals[u2], r_vals[v2]
    th1a = th_vals[u1]
    d1 = int_dtheta(th1a, th_vals[v1])
    th2a = th_vals[u2]
    d2 = int_dtheta(th2a, th_vals[v2])
    dr1 = r1b - r1a
    dr2 = r2b - r2a
    det = -dr1 * d2 + dr2 * d1
    if det == 0:
        _fail("parallel geodesics in integer cylinder")
    rhs1 = r2a - r1a
    cnt = 0
    for k in (-2, -1, 0, 1, 2):
        rhs2 = (th2a - th1a) + PER * k
        ns = -rhs1 * d2 + dr2 * rhs2
        nt = dr1 * rhs2 - d1 * rhs1
        if det > 0:
            if 0 < ns < det and 0 < nt < det:
                cnt += 1
            elif (ns == 0 or ns == det) and 0 <= nt <= det:
                _fail("boundary coincidence in geodesic crossing")
        else:
            if det < ns < 0 and det < nt < 0:
                cnt += 1
            elif (ns == 0 or ns == det) and det <= nt <= 0:
                _fail("boundary coincidence in geodesic crossing")
    return cnt


def geodesic_rots_int(V, parts, r_vals, th_vals):
    """Exact integer CCW tangent comparator on geodesic spokes (dr, r_v * dtheta)."""
    rots = []
    for v in range(V):
        rv, thv = r_vals[v], th_vals[v]
        nbrs = []
        for u in range(V):
            if parts[u] != parts[v]:
                dr = r_vals[u] - rv
                dt = int_dtheta(thv, th_vals[u])
                # In local (e_r, e_theta) frame, tangent is (dr, rv * dt) (scaled angular unit > 0 preserves CCW!)
                nbrs.append((dr, rv * dt, u))

        def _cmp(a, b):
            return cmp_ccw_vectors((a[0], a[1]), (b[0], b[1]))

        nbrs.sort(key=cmp_to_key(_cmp))
        rots.append([item[2] for item in nbrs])
    return rots


def build_graph(l, m, n):
    V = l + m + n
    parts = [0] * l + [1] * m + [2] * n
    offsets = [0, l, l + m]
    sizes = [l, m, n]
    edges = [(u, v) for u in range(V) for v in range(u + 1, V) if parts[u] != parts[v]]
    E = len(edges)
    edge_type = []
    edge_local = []
    for u, v in edges:
        pu, pv = parts[u], parts[v]
        if (pu, pv) == (0, 1):
            edge_type.append(0)
            edge_local.append((u - offsets[0], v - offsets[1]))
        elif (pu, pv) == (0, 2):
            edge_type.append(1)
            edge_local.append((u - offsets[0], v - offsets[2]))
        else:
            edge_type.append(2)
            edge_local.append((u - offsets[1], v - offsets[2]))
    ind_pairs = []
    for i in range(E):
        u1, v1 = edges[i]
        for j in range(i + 1, E):
            u2, v2 = edges[j]
            if u1 != u2 and u1 != v2 and v1 != u2 and v1 != v2:
                ind_pairs.append((i, j))
    return V, parts, offsets, sizes, edges, edge_type, edge_local, ind_pairs


def eval_drawing_data(l, m, n, geom_kind, geom_obj):
    V, parts, offsets, sizes, edges, edge_type, edge_local, ind_pairs = build_graph(l, m, n)
    cb = [0, 0, 0]
    cm = [0, 0, 0]
    cross_pairs_by_mix = [[], [], []]  # 0:(AB,AC), 1:(AB,BC), 2:(AC,BC)
    if geom_kind == "pts":
        pts = geom_obj
        for i, j in ind_pairs:
            u1, v1 = edges[i]
            u2, v2 = edges[j]
            if seg_cross(pts[u1], pts[v1], pts[u2], pts[v2]):
                t1, t2 = edge_type[i], edge_type[j]
                if t1 == t2:
                    cb[t1] += 1
                else:
                    if t1 > t2:
                        i, j = j, i
                        t1, t2 = t2, t1
                    if (t1, t2) == (0, 1):
                        cm[0] += 1
                        a1, b1 = edge_local[i]
                        a2, c2 = edge_local[j]
                        cross_pairs_by_mix[0].append((a1, b1, a2, c2))
                    elif (t1, t2) == (0, 2):
                        cm[1] += 1
                        a1, b1 = edge_local[i]
                        b2, c2 = edge_local[j]
                        cross_pairs_by_mix[1].append((b1, a1, b2, c2))
                    else:
                        cm[2] += 1
                        a1, c1 = edge_local[i]
                        b2, c2 = edge_local[j]
                        cross_pairs_by_mix[2].append((c1, a1, c2, b2))
        rots = rot_from_int_pts(V, parts, pts)
    elif geom_kind == "geodesic":
        r_vals, th_vals = geom_obj
        for i, j in ind_pairs:
            u1, v1 = edges[i]
            u2, v2 = edges[j]
            c = geodesic_cross_int(r_vals, th_vals, u1, v1, u2, v2)
            if c & 1:
                t1, t2 = edge_type[i], edge_type[j]
                if t1 == t2:
                    cb[t1] += 1
                else:
                    if t1 > t2:
                        i, j = j, i
                        t1, t2 = t2, t1
                    if (t1, t2) == (0, 1):
                        cm[0] += 1
                        a1, b1 = edge_local[i]
                        a2, c2 = edge_local[j]
                        cross_pairs_by_mix[0].append((a1, b1, a2, c2))
                    elif (t1, t2) == (0, 2):
                        cm[1] += 1
                        a1, b1 = edge_local[i]
                        b2, c2 = edge_local[j]
                        cross_pairs_by_mix[1].append((b1, a1, b2, c2))
                    else:
                        cm[2] += 1
                        a1, c1 = edge_local[i]
                        b2, c2 = edge_local[j]
                        cross_pairs_by_mix[2].append((c1, a1, c2, b2))
        rots = geodesic_rots_int(V, parts, r_vals, th_vals)
    else:
        _fail("unknown geom_kind")
    return V, parts, offsets, sizes, cb, cm, cross_pairs_by_mix, rots


def local_M_from_rot(rot_v, pv, parts, offsets, sizes):
    other = [p for p in (0, 1, 2) if p != pv]
    p0, p1 = other
    s0, s1 = sizes[p0], sizes[p1]
    pos0 = [0] * s0
    pos1 = [0] * s1
    for idx, u in enumerate(rot_v):
        pu = parts[u]
        if pu == p0:
            pos0[u - offsets[p0]] = idx
        elif pu == p1:
            pos1[u - offsets[p1]] = idx
    return [[1 if pos0[i] < pos1[j] else 0 for j in range(s1)] for i in range(s0)]


def build_hankel_asym_gf16(m, n, M, xB, uC):
    """Exact H^{(1)}(M) of size (floor(m/2)*ceil(n/2)) x (ceil(m/2)*floor(n/2)) over GF(2^16)."""
    dB1 = _floor_div(m, 2) - 1
    dC1 = _ceil_div(n, 2) - 1
    dB2 = _ceil_div(m, 2) - 1
    dC2 = _floor_div(n, 2) - 1
    lB = lagrange_gf16(xB)
    lC = lagrange_gf16(uC)
    pB = [[gf16_pow(xB[b], k) for k in range(m - 1)] for b in range(m)]
    pC = [[gf16_pow(uC[c], k) for k in range(n - 1)] for c in range(n)]
    nr = (dB1 + 1) * (dC1 + 1)
    nc = (dB2 + 1) * (dC2 + 1)
    H = [[0] * nc for _ in range(nr)]
    for i in range(dB1 + 1):
        for j in range(dC1 + 1):
            rid = i * (dC1 + 1) + j
            for k in range(dB2 + 1):
                for l in range(dC2 + 1):
                    cid = k * (dC2 + 1) + l
                    s = 0
                    for b in range(m):
                        lb = lB[b]
                        pb_ik = pB[b][i + k]
                        mb = M[b]
                        for c in range(n):
                            if mb[c]:
                                s ^= gf16_mul(gf16_mul(lb, lC[c]), gf16_mul(pb_ik, pC[c][j + l]))
                    H[rid][cid] = s
    return H


def build_hankel_asym_fp(m, n, M, xB, uC):
    dB1 = _floor_div(m, 2) - 1
    dC1 = _ceil_div(n, 2) - 1
    dB2 = _ceil_div(m, 2) - 1
    dC2 = _floor_div(n, 2) - 1
    lB = lagrange_fp(xB)
    lC = lagrange_fp(uC)
    pB = [[pow(xB[b], k, PRIME_P) for k in range(m - 1)] for b in range(m)]
    pC = [[pow(uC[c], k, PRIME_P) for k in range(n - 1)] for c in range(n)]
    nr = (dB1 + 1) * (dC1 + 1)
    nc = (dB2 + 1) * (dC2 + 1)
    H = [[0] * nc for _ in range(nr)]
    for i in range(dB1 + 1):
        for j in range(dC1 + 1):
            rid = i * (dC1 + 1) + j
            for k in range(dB2 + 1):
                for l in range(dC2 + 1):
                    cid = k * (dC2 + 1) + l
                    s = 0
                    for b in range(m):
                        lb = lB[b]
                        pb_ik = pB[b][i + k]
                        mb = M[b]
                        for c in range(n):
                            if mb[c]:
                                _, term = divmod(lb * lC[c], PRIME_P)
                                _, term = divmod(term * pb_ik, PRIME_P)
                                _, term = divmod(term * pC[c][j + l], PRIME_P)
                                _, s = divmod(s + term, PRIME_P)
                    H[rid][cid] = s
    return H


def odd_order_stat_bound(l, rhos):
    """Exact odd-l Theorem 1 order-statistic lower bound on c_D^{iocr}(AB, AC)."""
    if (l & 1) == 0:
        _fail("odd_order_stat_bound requires odd l")
    s = _floor_div(l, 2)
    sr = sorted(rhos, reverse=True)
    tot = 0
    for j in range(1, 2 * s):
        tot += _ceil_div(2 * s - j, 2) * sr[j - 1]
    return 2 * tot


def even_order_stat_bound_num_den(l, rhos):
    """Exact even-l delete-one Theorem 1 order-statistic bound as (num, den) = (sum, s-1)."""
    if (l & 1) != 0 or l < 4:
        _fail("even_order_stat_bound requires even l >= 4")
    s = _div_exact(l, 2)
    num = 0
    for drop in range(l):
        sub = [rhos[i] for i in range(l) if i != drop]
        num += odd_order_stat_bound(l - 1, sub)
    return num, 2 * (s - 1)


# ============================================================================
# SECTION 1: THEOREM 1 VERIFICATION (ORTHOGONALITY + ORDER-STATISTIC + SWITCHES)
# ============================================================================
def verify_section_1():
    print("[Section 1] Theorem 1: Orthogonality, Order-Statistic & Unified Bounds + Z_2-Switch Stress", flush=True)
    rng = random.Random(20261001)
    checks = 0

    # 1a. Direct verification of W_1 perp_gamma W_2 AND exact dim(W_1)+dim(W_2) <= c(AB,AC) on odd K_{5,5,5}
    for n in (3, 5):
        s = _floor_div(n, 2)
        dB1 = _floor_div(n, 2) - 1
        dC1 = _ceil_div(n, 2) - 1
        dB2 = _ceil_div(n, 2) - 1
        dC2 = _floor_div(n, 2) - 1
        axes = [sample_distinct_ints(rng, 1, 65536, n) for _ in range(3)]
        tA, xB, uC = axes
        lA, lB, lC = lagrange_gf16(tA), lagrange_gf16(xB), lagrange_gf16(uC)
        pA = [[gf16_pow(tA[i], k) for k in range(n)] for i in range(n)]
        pB = [[gf16_pow(xB[i], k) for k in range(n)] for i in range(n)]
        pC = [[gf16_pow(uC[i], k) for k in range(n)] for i in range(n)]

        for dname, gkind, gobj in [
            ("Harborth", "pts", make_int_harborth(n, n, n)),
            ("2sided_cyl", "geodesic", make_int_2sided_cylinder(n)),
            ("skewed_2to1", "pts", make_int_skewed_2to1(n)),
            ("Nested_6ray", "pts", make_int_nested_6ray(n)),
            ("sepA", "pts", make_int_sepA(n)),
            ("M=0", "pts", make_int_M0(n)),
        ]:
            V, parts, offsets, sizes, cb, cm, cp_mix, rots = eval_drawing_data(n, n, n, gkind, gobj)
            T = cp_mix[0]
            if len(T) != cm[0]:
                _fail("crossing pair count mismatch")
            # Build E_1 (V_1 -> K^T) and E_2 (V_2 -> K^T) and verify <E_1(P), E_2(Q)>_gamma == 0 identically!
            gam = [
                gf16_mul(gf16_mul(gf16_mul(lA[a1], lB[b1]), gf16_mul(lA[a2], lC[c2])), tA[a1] ^ tA[a2])
                for (a1, b1, a2, c2) in T
            ]
            rows1 = []
            for i0 in range(s):
                for i1 in range(s):
                    for jb in range(dB1 + 1):
                        for jc in range(dC1 + 1):
                            rows1.append([
                                gf16_mul(gf16_mul(pA[a1][i0], pA[a2][i1]), gf16_mul(pB[b1][jb], pC[c2][jc]))
                                for (a1, b1, a2, c2) in T
                            ])
            rows2 = []
            for i0 in range(s):
                for i1 in range(s):
                    for jb in range(dB2 + 1):
                        for jc in range(dC2 + 1):
                            rows2.append([
                                gf16_mul(gf16_mul(pA[a2][i0], pA[a1][i1]), gf16_mul(pB[b1][jb], pC[c2][jc]))
                                for (a1, b1, a2, c2) in T
                            ])
            for r1 in rows1:
                for r2 in rows2:
                    acc = 0
                    for idx in range(len(T)):
                        acc ^= gf16_mul(gam[idx], gf16_mul(r1[idx], r2[idx]))
                    if acc != 0:
                        _fail(f"Orthogonality failed on K_{{{n},{n},{n}}} {dname}")
            rk1 = rank_gf16(rows1)
            rk2 = rank_gf16(rows2)
            if rk1 + rk2 > len(T):
                _fail(f"Dimension bound failed on K_{{{n},{n},{n}}} {dname}")
            # Verify local Hankel bound against rk1, rk2, AND cm[0]!
            rhos = []
            for a in range(n):
                Ma = local_M_from_rot(rots[a], 0, parts, offsets, sizes)
                Ha = build_hankel_asym_gf16(n, n, Ma, xB, uC)
                rhos.append(rank_gf16(Ha))
            b_ord = odd_order_stat_bound(n, rhos)
            half_ord = _div_exact(b_ord, 2)
            if rk1 < half_ord or rk2 < half_ord or cm[0] < b_ord:
                _fail(f"Theorem 1 order-statistic bound violated on K_{{{n},{n},{n}}} {dname}")
            checks += 1

    # 1b. Exact check on K_{4,4,4}, K_{5,5,5}, K_{6,6,6}, K_{7,7,7} across all 6 families
    for n in (4, 5, 6, 7):
        axes = [sample_distinct_ints(rng, 1, 65536, n) for _ in range(3)]
        drawings = [
            ("Harborth", "pts", make_int_harborth(n, n, n)),
            ("2sided_cyl", "geodesic", make_int_2sided_cylinder(n)),
            ("skewed_2to1", "pts", make_int_skewed_2to1(n)),
            ("Nested_6ray", "pts", make_int_nested_6ray(n)),
            ("sepA", "pts", make_int_sepA(n)),
            ("M=0", "pts", make_int_M0(n)),
        ]
        for dname, gkind, gobj in drawings:
            V, parts, offsets, sizes, cb, cm, _, rots = eval_drawing_data(n, n, n, gkind, gobj)
            part_bounds = []
            for pv in range(3):
                o0, o1 = [p for p in (0, 1, 2) if p != pv]
                rhos = []
                for idx_v in range(sizes[pv]):
                    v = offsets[pv] + idx_v
                    Mv = local_M_from_rot(rots[v], pv, parts, offsets, sizes)
                    Hv = build_hankel_asym_gf16(sizes[o0], sizes[o1], Mv, axes[o0], axes[o1])
                    rhos.append(rank_gf16(Hv))
                if (n & 1) == 1:
                    bo = odd_order_stat_bound(n, rhos)
                    if cm[pv] < bo:
                        _fail(f"Odd bound violated on K_{{{n},{n},{n}}} {dname} part {pv}")
                    if n * cm[pv] < 2 * z_fn(n) * sum(rhos):
                        _fail(f"Avg bound violated on K_{{{n},{n},{n}}} {dname} part {pv}")
                    part_bounds.append(bo)
                else:
                    num, den = even_order_stat_bound_num_den(n, rhos)
                    if cm[pv] * den < num:
                        _fail(f"Even order-stat bound violated on K_{{{n},{n},{n}}} {dname} part {pv}")
                    if n * cm[pv] < 2 * z_fn(n) * sum(rhos):
                        _fail(f"Even avg bound violated on K_{{{n},{n},{n}}} {dname} part {pv}")
                    part_bounds.append(_ceil_div(num, den))
            # Check exact zero-deficit Harborth on even Harborth drawings and exact M=0 zero-mix!
            if dname == "M=0" and sum(cm) != 0:
                _fail(f"M=0 drawing had nonzero mixed crossings {cm} at n={n}")
            if (n & 1) == 0 and dname == "Harborth":
                tot_bound = 3 * Z_fn(n, n) + sum(part_bounds)
                if tot_bound != H_fn(n, n, n) or (sum(cb) + sum(cm)) != H_fn(n, n, n):
                    _fail(f"Even Harborth zero-deficit check failed at n={n}")
            if n in (6, 7):
                print(
                    f"  K_{{{n},{n},{n}}} {dname:11s}: cr={sum(cb)+sum(cm):4d} (bip={sum(cb):3d}, mix={cm}) | M1_ord={part_bounds}",
                    flush=True,
                )
            checks += 1

    # 1c. Adversarial Z_2 edge-vertex switch drawings (arbitrary non-transitive adjacent crossings!)
    # Starting from Harborth K_{5,5,5}, apply 30 random vertex-edge finger moves (which flip both
    # independent crossing parities and adjacent crossing parities at vertex v simultaneously!).
    n = 5
    V, parts, offsets, sizes, edges, edge_type, edge_local, ind_pairs = build_graph(n, n, n)
    pts_H = make_int_harborth(n, n, n)
    # Build exact R_D(e, f) matrix for independent pairs AND adjacent pairs at A!
    # An edge-vertex switch of vertex v across edge e = (u, w) (v not in {u, w}):
    #   - flips R_D(e, f) for every edge f incident to v!
    #   - If f is independent of e, flips the independent crossing parity cr(e, f) mod 2.
    #   - If f shares an endpoint u or w with e, flips the adjacent crossing parity I(e, f) mod 2
    #     (which flips BOTH R_D(e, f) and R_D(f, e), preserving R_D(e, f) + R_D(f, e) = 1!).
    rots_H = rot_from_int_pts(V, parts, pts_H)
    # Represent c_AB_AC[(a1, b1, a2, c2)] and M_A[a][b][c]
    ab_ac_par = {}
    for a1 in range(n):
        for b1 in range(n):
            for a2 in range(n):
                if a2 == a1:
                    continue
                for c2 in range(n):
                    ab_ac_par[(a1, b1, a2, c2)] = 1 if seg_cross(pts_H[a1], pts_H[n + b1], pts_H[a2], pts_H[2 * n + c2]) else 0
    M_A = [local_M_from_rot(rots_H[a], 0, parts, offsets, sizes) for a in range(n)]
    axes = [sample_distinct_ints(rng, 1, 65536, n) for _ in range(3)]
    for trial in range(30):
        # Apply 12 random finger moves (vertex v across edge e not incident to v)
        for _ in range(12):
            v = rng.randrange(V)
            e_idx = rng.randrange(len(edges))
            u, w = edges[e_idx]
            if v == u or v == w:
                continue
            et = edge_type[e_idx]
            pv = parts[v]
            # Only edges of type AB (0) or AC (1) interact with AB x AC and M_A!
            if et == 0:
                # e = (a_e, b_e) in AB
                a_e, b_e = edge_local[e_idx]
                if pv == 0:
                    # v = a_v in A (a_v != a_e): incident edges f in AC are (a_v, c) -> independent of e!
                    a_v = v
                    for c in range(n):
                        ab_ac_par[(a_e, b_e, a_v, c)] ^= 1
                elif pv == 2:
                    # v = c_v in C: incident edges f in AC are (a, c_v).
                    # For a != a_e: independent of e -> flips ab_ac_par[(a_e, b_e, a, c_v)].
                    # For a == a_e: adjacent to e at a_e -> flips M_A[a_e][b_e][c_v]!
                    c_v = v - 2 * n
                    for a in range(n):
                        if a != a_e:
                            ab_ac_par[(a_e, b_e, a, c_v)] ^= 1
                        else:
                            M_A[a_e][b_e][c_v] ^= 1
            elif et == 1:
                # e = (a_e, c_e) in AC
                a_e, c_e = edge_local[e_idx]
                if pv == 0:
                    a_v = v
                    for b in range(n):
                        ab_ac_par[(a_v, b, a_e, c_e)] ^= 1
                elif pv == 1:
                    b_v = v - n
                    for a in range(n):
                        if a != a_e:
                            ab_ac_par[(a, b_v, a_e, c_e)] ^= 1
                        else:
                            M_A[a_e][b_v][c_e] ^= 1
        c_mix_A = sum(ab_ac_par.values())
        rhos = [rank_gf16(build_hankel_asym_gf16(n, n, M_A[a], axes[1], axes[2])) for a in range(n)]
        bo = odd_order_stat_bound(n, rhos)
        if c_mix_A < bo:
            _fail(f"Z_2 switch trial {trial}: c_mix_A={c_mix_A} < bo={bo}")
        checks += 1
    print(f"  PASS: {checks} exact orthogonality, order-statistic, even-zero-deficit, and Z_2-switch checks.", flush=True)


# ============================================================================
# SECTION 2: THEOREM 2 (2-BLOCK KRONECKER IDENTITY & CYCLIC/FLIP INVARIANCE)
# ============================================================================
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


def verify_section_2():
    print("[Section 2] Theorem 2: 2-Block Kronecker Factorization & Cyclic/Flip Invariance", flush=True)
    rng = random.Random(20261002)
    kron_checks = 0
    for m, n in [(4, 4), (4, 5), (5, 5), (5, 6), (6, 6), (6, 7), (7, 7)]:
        rB = _floor_div(m, 2)
        rC = _floor_div(n, 2)
        xB = sample_distinct_ints(rng, 1, 65536, m)
        uC = sample_distinct_ints(rng, 1, 65536, n)
        lB = lagrange_gf16(xB)
        lC = lagrange_gf16(uC)
        pB = [[gf16_pow(xB[b], k) for k in range(2 * rB)] for b in range(m)]
        pC = [[gf16_pow(uC[c], k) for k in range(2 * rC)] for c in range(n)]
        for kB in range(m + 1):
            for kC in range(n + 1):
                # 2-block cyclic order B^{kB} C^{kC} B^{m-kB} C^{n-kC}
                seq = [0] * kB + [1] * kC + [0] * (m - kB) + [1] * (n - kC)
                bpos = [i for i, ch in enumerate(seq) if ch == 0]
                cpos = [i for i, ch in enumerate(seq) if ch == 1]
                M = [[1 if bpos[b] < cpos[c] else 0 for c in range(n)] for b in range(m)]
                # Build symmetric H_a (rB*rC x rB*rC)
                H = [[0] * (rB * rC) for _ in range(rB * rC)]
                for i in range(rB):
                    for j in range(rC):
                        rid = i * rC + j
                        for k in range(rB):
                            for l in range(rC):
                                cid = k * rC + l
                                s = 0
                                for b in range(m):
                                    for c in range(n):
                                        if M[b][c]:
                                            s ^= gf16_mul(gf16_mul(lB[b], lC[c]), gf16_mul(pB[b][i + k], pC[c][j + l]))
                                H[rid][cid] = s
                # Build exact Kronecker factors H_{B_2} (b >= kB) and H_{C_2} (c >= kC)
                HB2 = [[0] * rB for _ in range(rB)]
                for i in range(rB):
                    for k in range(rB):
                        s = 0
                        for b in range(kB, m):
                            s ^= gf16_mul(lB[b], pB[b][i + k])
                        HB2[i][k] = s
                HC2 = [[0] * rC for _ in range(rC)]
                for j in range(rC):
                    for l in range(rC):
                        s = 0
                        for c in range(kC, n):
                            s ^= gf16_mul(lC[c], pC[c][j + l])
                        HC2[j][l] = s
                # Entry-by-entry Kronecker equality check!
                for i in range(rB):
                    for j in range(rC):
                        for k in range(rB):
                            for l in range(rC):
                                if H[i * rC + j][k * rC + l] != gf16_mul(HB2[i][k], HC2[j][l]):
                                    _fail(f"Kronecker mismatch at m={m},n={n},kB={kB},kC={kC}")
                rk = rank_gf16(H)
                expected = min(kB, m - kB) * min(kC, n - kC)
                if rk != expected:
                    _fail(f"2-block rank mismatch at m={m},n={n},kB={kB},kC={kC}: got {rk} != {expected}")
                kron_checks += 1

    # Cyclic-cut invariance, row/col-flip invariance, and char-2 vs odd-characteristic F_p equality across ALL binary bracelet representatives (n=4,5,6)
    inv_checks = 0
    for n in (4, 5, 6):
        xB16 = sample_distinct_ints(rng, 1, 65536, n)
        uC16 = sample_distinct_ints(rng, 1, 65536, n)
        xBp = sample_distinct_ints(rng, 1, PRIME_P, n)
        uCp = sample_distinct_ints(rng, 1, PRIME_P, n)
        necks = enum_necklaces(n, n)
        for nk in necks:
            bp0 = [i for i, ch in enumerate(nk) if ch == 0]
            cp0 = [i for i, ch in enumerate(nk) if ch == 1]
            M0 = [[1 if bp0[b] < cp0[c] else 0 for c in range(n)] for b in range(n)]
            H0 = build_hankel_asym_gf16(n, n, M0, xB16, uC16)
            rk0 = rank_gf16(H0)
            # Check complement 1 ^ M0 gives IDENTICAL matrix!
            M_comp = [[1 ^ M0[b][c] for c in range(n)] for b in range(n)]
            if build_hankel_asym_gf16(n, n, M_comp, xB16, uC16) != H0:
                _fail("Complement invariance failed")
            # Check random row/col flip gives IDENTICAL matrix!
            rf = [rng.randrange(2) for _ in range(n)]
            cf = [rng.randrange(2) for _ in range(n)]
            M_fl = [[M0[b][c] ^ rf[b] ^ cf[c] for c in range(n)] for b in range(n)]
            if build_hankel_asym_gf16(n, n, M_fl, xB16, uC16) != H0:
                _fail("Row/col flip invariance failed")
            # Check cyclic shift invariance (preserving vertex labels!)
            sh = rng.randrange(1, 2 * n)
            nk_sh = nk[sh:] + nk[:sh]
            # Keep same vertex labels!
            lab_b = [i for i, ch in enumerate(nk) if ch == 0]
            lab_c = [i for i, ch in enumerate(nk) if ch == 1]
            pos_sh = {}
            for idx in range(2 * n):
                _, new_pos = divmod(idx - sh, 2 * n)
                pos_sh[idx] = new_pos
            M_sh = [[1 if pos_sh[lab_b[b]] < pos_sh[lab_c[c]] else 0 for c in range(n)] for b in range(n)]
            if build_hankel_asym_gf16(n, n, M_sh, xB16, uC16) != H0:
                _fail("Cyclic-cut invariance failed")
            # Check odd-characteristic F_p rank matches char-2 rank!
            Hp = build_hankel_asym_fp(n, n, M0, xBp, uCp)
            if rank_fp(Hp) != rk0:
                _fail(f"Char-2 vs F_p rank differed at n={n}")
            inv_checks += 1
    print(f"  PASS: {kron_checks} exact Kronecker identities & {inv_checks} binary bracelet invariance/F_p checks.", flush=True)


# ============================================================================
# SECTION 3: THEOREM 3 (TROPICAL LOWER-TRIANGULAR PROOF FOR ALTERNATING M_<)
# ============================================================================
def verify_section_3():
    print("[Section 3] Theorem 3: Tropical Lower-Triangular Proof & Full Rank of Alternating H^{(1)}(M_<)", flush=True)
    # 3a. Exact tropical exponent-dominance certification for n = 3..18
    for n in range(3, 19):
        d1 = _floor_div(n, 2) - 1
        d2 = _ceil_div(n, 2) - 1
        x_exp = [2 * i * i for i in range(n)]
        u_exp = [2 * i * i + 1 for i in range(n)]
        lx = [-sum(max(x_exp[i], x_exp[j]) for j in range(n) if j != i) for i in range(n)]
        lu = [-sum(max(u_exp[i], u_exp[j]) for j in range(n) if j != i) for i in range(n)]
        # Verify closed-form g_k(i) and G(k) = sum_{q=0}^k 2 q^2
        S_n = sum(x_exp)
        G = [sum(2 * q * q for q in range(k + 1)) for k in range(n)]
        for i in range(n):
            phi_i = sum(2 * q * q for q in range(i + 1)) - 2 * i * i * i
            if lx[i] != -S_n + phi_i:
                _fail(f"L_x formula mismatch at n={n}, i={i}")
            if lu[i] != lx[i] - (n - 1):
                _fail(f"L_u formula mismatch at n={n}, i={i}")
        idx = [(a, b) for a in range(d1 + 1) for b in range(d2 + 1)]
        N = len(idx)
        for ri, (a, b) in enumerate(idx):
            for ci, (d, c) in enumerate(idx):
                k1 = a + c
                k2 = b + d
                pot_sum = G[a + b] + G[d + c] + b + d - 2 * S_n - (n - 1)
                vals = []
                for j in range(1, n):
                    pre = [lx[i] + x_exp[i] * k1 for i in range(j)]
                    suf = [lx[i] + x_exp[i] * k1 for i in range(j, n)]
                    mp, ms = max(pre), max(suf)
                    if j <= k1:
                        if not (mp < ms and pre.count(mp) == 1):
                            _fail(f"prefix unique max failed at n={n}, j={j}, k1={k1}")
                        ex_f = mp
                    elif j == k1 + 1:
                        if not (mp == ms and pre.count(mp) == 1 and suf.count(ms) == 1):
                            _fail(f"peak prefix/suffix unique max failed at n={n}, j={j}, k1={k1}")
                        ex_f = ms
                    else:
                        if not (ms < mp and suf.count(ms) == 1):
                            _fail(f"suffix unique max failed at n={n}, j={j}, k1={k1}")
                        ex_f = ms
                    vals.append(lu[j] + u_exp[j] * k2 + ex_f)
                mx = max(vals)
                if ri == ci:
                    if mx != pot_sum or vals.count(mx) != 1:
                        _fail(f"Diagonal uniqueness failed at n={n}, (a,b)=({a},{b})")
                elif (b - a) <= (c - d):
                    if mx >= pot_sum:
                        _fail(f"Strict upper bound failed at n={n}, ({a},{b}), ({d},{c})")
                else:
                    if mx > pot_sum:
                        _fail(f"Weak lower bound failed at n={n}, ({a},{b}), ({d},{c})")

    # 3b. Direct GF(2^16) and F_p full-rank verification of H^{(1)}(M_<) for n = 3..10
    rng = random.Random(20261003)
    for n in range(3, 11):
        M_lt = [[1 if i < j else 0 for j in range(n)] for i in range(n)]
        exp_rk = _floor_div(n, 2) * _ceil_div(n, 2)
        x16 = sample_distinct_ints(rng, 1, 65536, n)
        u16 = sample_distinct_ints(rng, 1, 65536, n)
        xp = sample_distinct_ints(rng, 1, PRIME_P, n)
        up = sample_distinct_ints(rng, 1, PRIME_P, n)
        if rank_gf16(build_hankel_asym_gf16(n, n, M_lt, x16, u16)) != exp_rk:
            _fail(f"GF(2^16) alternating rank failed at n={n}")
        if rank_fp(build_hankel_asym_fp(n, n, M_lt, xp, up)) != exp_rk:
            _fail(f"F_p alternating rank failed at n={n}")
    print("  PASS: Tropical lower-triangular dominance (n=3..18) & direct GF(2^16)/F_p full rank (n=3..10).", flush=True)


# ============================================================================
# SECTION 4: THEOREM 4 (COUPLED 3-AXIS SPACE S_{3-axis}(2r, 2r, 2r))
# ============================================================================
def build_3axis_space(r):
    db1 = db2 = ds1 = ds2 = df1 = r - 1
    df2 = r
    block_degs = [
        (db1, db1, db2, db2),
        (db1, db1, db2, db2),
        (db1, db1, db2, db2),
        (ds1, df1, ds2, df2),
        (ds1, df1, ds2, df2),
        (df1, ds1, ds2, df2),
        (ds1, df1, df2, ds2),
        (df1, ds1, df2, ds2),
        (df1, ds1, df2, ds2),
    ]
    vidx = {}
    inv = []
    nv = 0
    for b, (d0, d1, d2, d3) in enumerate(block_degs):
        for i0 in range(d0 + 1):
            for i1 in range(d1 + 1):
                for i2 in range(d2 + 1):
                    for i3 in range(d3 + 1):
                        vidx[(b, i0, i1, i2, i3)] = nv
                        inv.append((b, i0, i1, i2, i3))
                        nv += 1
    parent = list(range(nv + 1))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    def add_eq(k1, k2):
        union(vidx.get(k1, nv), vidx.get(k2, nv))

    for i0 in range(r + 1):
        for i1 in range(r + 1):
            for i2 in range(r + 1):
                add_eq((0, i0, i1, i2, db2), (3, i0, i1, i2, df2))
                add_eq((0, i0, db1, i1, i2), (4, i0, df1, i1, i2))
                add_eq((0, i0, i1, db2, i2), (5, i0, i1, i2, df2))
                add_eq((0, db1, i0, i1, i2), (6, i0, df1, i1, i2))
                add_eq((1, i0, i1, i2, db2), (4, i0, i1, i2, df2))
                add_eq((1, i0, db1, i1, i2), (3, i0, df1, i1, i2))
                add_eq((1, i0, i1, db2, i2), (7, i0, i1, df2, i2))
                add_eq((1, db1, i0, i1, i2), (8, df1, i0, i1, i2))
                add_eq((2, i0, i1, i2, db2), (6, i0, i1, df2, i2))
                add_eq((2, i0, db1, i1, i2), (5, df1, i0, i1, i2))
                add_eq((2, i0, i1, db2, i2), (8, i0, i1, df2, i2))
                add_eq((2, db1, i0, i1, i2), (7, df1, i0, i1, i2))
                add_eq((3, i0, i1, ds2, i2), (5, i0, i1, ds2, i2))
                add_eq((4, ds1, i0, i1, i2), (6, ds1, i0, i1, i2))
                add_eq((4, i0, i1, ds2, i2), (7, i0, i1, i2, ds2))
                add_eq((3, ds1, i0, i1, i2), (8, i0, ds1, i1, i2))
                add_eq((6, i0, i1, i2, ds2), (8, i0, i1, i2, ds2))
                add_eq((5, i0, ds1, i1, i2), (7, i0, ds1, i1, i2))
    z = find(nv)
    groups = {}
    for i in range(nv):
        ri = find(i)
        if ri != z:
            groups.setdefault(ri, []).append(inv[i])
    sol_by_b = []
    hist = {}
    for elems in groups.values():
        sz = len(elems)
        hist[sz] = hist.get(sz, 0) + 1
        by_b = [[] for _ in range(9)]
        for b, i0, i1, i2, i3 in elems:
            by_b[b].append((i0, i1, i2, i3))
        sol_by_b.append(by_b)
    return sol_by_b, hist


def verify_section_4():
    print("[Section 4] Theorem 4: S_{3-axis}(2r,2r,2r) Dimension Partition, Isotropy & Cylinder/Nested Ranks", flush=True)
    # 4a. Exact class-size counts and dimension formula for r = 2..7
    for r in range(2, 8):
        sol_by_b, hist = build_3axis_space(r)
        dim = len(sol_by_b)
        exp_dim = H_fn(2 * r, 2 * r, 2 * r) - 3 * (2 * r - 2) * (2 * r - 1)
        exp_hist = {
            1: 3 * (r - 1) ** 3 * (3 * r - 1),
            2: 3 * (r - 1) ** 2 * (6 * r - 5),
            3: 6 * (r - 1) ** 2,
        }
        if dim != exp_dim or hist != exp_hist:
            _fail(f"S_3axis dimension/partition mismatch at r={r}: {dim} vs {exp_dim}, {hist} vs {exp_hist}")

    # 4b. Exact boundary cancellation (d z_f = 0) & universal isotropy G_D = 0 & exact evaluation ranks on K_{4,4,4} and K_{6,6,6}!
    rng = random.Random(20261004)
    for r in (2, 3):
        n = 2 * r
        sol_by_b, _ = build_3axis_space(r)
        dim = len(sol_by_b)
        V, parts, offsets, sizes, edges, edge_type, edge_local, ind_pairs = build_graph(n, n, n)
        tA = sample_distinct_ints(rng, 1, 65536, n)
        xB = sample_distinct_ints(rng, 1, 65536, n)
        uC = sample_distinct_ints(rng, 1, 65536, n)
        lA, lB, lC = lagrange_gf16(tA), lagrange_gf16(xB), lagrange_gf16(uC)
        pA = [[gf16_pow(tA[i], k) for k in range(r + 1)] for i in range(n)]
        pB = [[gf16_pow(xB[i], k) for k in range(r + 1)] for i in range(n)]
        pC = [[gf16_pow(uC[i], k) for k in range(r + 1)] for i in range(n)]
        BM = {(0, 0): 0, (1, 1): 1, (2, 2): 2, (0, 1): 3, (1, 0): 4, (0, 2): 5, (2, 0): 6, (1, 2): 7, (2, 1): 8}

        def eval_basis_on_ordered_pair(e_idx, f_idx):
            et1 = edge_type[e_idx]
            a1, b1 = edge_local[e_idx]
            et2 = edge_type[f_idx]
            a2, b2 = edge_local[f_idx]
            bid = BM[(et1, et2)]
            le = gf16_mul(lA[a1], lB[b1]) if et1 == 0 else (gf16_mul(lA[a1], lC[b1]) if et1 == 1 else gf16_mul(lB[a1], lC[b1]))
            if bid == 0:
                wsym = gf16_sqrt(gf16_mul(tA[a1] ^ tA[a2], xB[b1] ^ xB[b2]))
                pws = (pA[a1], pB[b1], pA[a2], pB[b2])
            elif bid == 1:
                wsym = gf16_sqrt(gf16_mul(tA[a1] ^ tA[a2], uC[b1] ^ uC[b2]))
                pws = (pA[a1], pC[b1], pA[a2], pC[b2])
            elif bid == 2:
                wsym = gf16_sqrt(gf16_mul(xB[a1] ^ xB[a2], uC[b1] ^ uC[b2]))
                pws = (pB[a1], pC[b1], pB[a2], pC[b2])
            elif bid == 3:
                wsym = gf16_sqrt(tA[a1] ^ tA[a2])
                pws = (pA[a1], pB[b1], pA[a2], pC[b2])
            elif bid == 4:
                wsym = gf16_sqrt(tA[a1] ^ tA[a2])
                pws = (pA[a1], pC[b1], pA[a2], pB[b2])
            elif bid == 5:
                wsym = gf16_sqrt(xB[b1] ^ xB[a2])
                pws = (pA[a1], pB[b1], pB[a2], pC[b2])
            elif bid == 6:
                wsym = gf16_sqrt(xB[a1] ^ xB[b2])
                pws = (pB[a1], pC[b1], pA[a2], pB[b2])
            elif bid == 7:
                wsym = gf16_sqrt(uC[b1] ^ uC[b2])
                pws = (pA[a1], pC[b1], pB[a2], pC[b2])
            else:
                wsym = gf16_sqrt(uC[b1] ^ uC[b2])
                pws = (pB[a1], pC[b1], pA[a2], pC[b2])
            wt = gf16_mul(le, wsym)
            vec = []
            for by_b in sol_by_b:
                val = 0
                for i0, i1, i2, i3 in by_b[bid]:
                    val ^= gf16_mul(gf16_mul(pws[0][i0], pws[1][i1]), gf16_mul(pws[2][i2], pws[3][i3]))
                vec.append(gf16_mul(val, wt))
            return vec

        # At r=2, exhaustively verify boundary condition sum_{f in delta(w), f cap e = empty} H_{P,Q}(e,f) = 0
        # for ALL basis pairs (P, Q) across ALL edges e and ALL vertices w not in e!
        if r == 2:
            inc = [[] for _ in range(V)]
            for ei, (u, v) in enumerate(edges):
                inc[u].append(ei)
                inc[v].append(ei)
            for ei in range(len(edges)):
                u1, v1 = edges[ei]
                # Precompute eval on all f disjoint from ei
                v_ef = {}
                v_fe = {}
                for w in range(V):
                    if w == u1 or w == v1:
                        continue
                    f_list = [fi for fi in inc[w] if u1 not in edges[fi] and v1 not in edges[fi]]
                    for fi in f_list:
                        if fi not in v_ef:
                            v_ef[fi] = eval_basis_on_ordered_pair(ei, fi)
                            v_fe[fi] = eval_basis_on_ordered_pair(fi, ei)
                    # Check all 42x42 basis pairs!
                    for p in range(dim):
                        for q in range(dim):
                            acc = 0
                            for fi in f_list:
                                acc ^= gf16_mul(v_ef[fi][p], v_fe[fi][q])
                            if acc != 0:
                                _fail(f"Boundary check failed at r=2, e={ei}, w={w}, p={p}, q={q}")

        # Evaluate S_{3-axis} on Harborth, 2-sided cylinder, skewed 2:1, Nested 6-ray, sepA, M=0!
        for dname, gkind, gobj, expect_full in [
            ("Harborth", "pts", make_int_harborth(n, n, n), True),
            ("2sided_cyl", "geodesic", make_int_2sided_cylinder(n), True),
            ("skewed_2to1", "pts", make_int_skewed_2to1(n), True),
            ("Nested_6ray", "pts", make_int_nested_6ray(n), True),
            ("sepA", "pts", make_int_sepA(n), False),
            ("M=0", "pts", make_int_M0(n), False),
        ]:
            # Collect crossing pairs
            T_pairs = []
            if gkind == "pts":
                for i, j in ind_pairs:
                    if seg_cross(gobj[edges[i][0]], gobj[edges[i][1]], gobj[edges[j][0]], gobj[edges[j][1]]):
                        T_pairs.append((i, j))
            else:
                r_vals, th_vals = gobj
                for i, j in ind_pairs:
                    if geodesic_cross_int(r_vals, th_vals, edges[i][0], edges[i][1], edges[j][0], edges[j][1]) & 1:
                        T_pairs.append((i, j))
            E_cols = []
            for i, j in T_pairs:
                E_cols.append(eval_basis_on_ordered_pair(i, j))
                E_cols.append(eval_basis_on_ordered_pair(j, i))
            E_mat = [[E_cols[c][p] for c in range(len(E_cols))] for p in range(dim)]
            # Verify exact isotropy G_D = 0 on ALL drawings (sparse exact inner loop over nonzero support)!
            nT = len(T_pairs)
            EXP = GF16_EXP
            LOG = GF16_LOG
            nz_rows = []
            for p in range(dim):
                rp = E_mat[p]
                nz = []
                for t in range(nT):
                    a0 = rp[2 * t]
                    a1 = rp[2 * t + 1]
                    if a0 or a1:
                        nz.append((t, LOG[a0] if a0 else -1, LOG[a1] if a1 else -1))
                nz_rows.append(nz)
            for p in range(dim):
                nzp = nz_rows[p]
                if not nzp:
                    continue
                for q in range(p + 1, dim):
                    rq = E_mat[q]
                    s = 0
                    for t, la0, la1 in nzp:
                        b0 = rq[2 * t]
                        b1 = rq[2 * t + 1]
                        if la0 >= 0 and b1:
                            s ^= EXP[la0 + LOG[b1]]
                        if la1 >= 0 and b0:
                            s ^= EXP[la1 + LOG[b0]]
                    if s != 0:
                        _fail(f"Isotropy G_D != 0 on K_{{{n},{n},{n}}} {dname}")
            rkE = rank_gf16(E_mat)
            if expect_full and rkE != dim:
                _fail(f"Expected full rank {dim} on K_{{{n},{n},{n}}} {dname}, got {rkE}")
            print(f"  S_{{3-axis}} K_{{{n},{n},{n}}} {dname:11s} (cr={nT:3d}): rkE={rkE:3d}/{dim}, G_D=0", flush=True)
    print("  PASS: Exact dimension partition (r=2..7), exhaustive r=2 boundary check, universal isotropy & full ranks.", flush=True)


# ============================================================================
# SECTION 5: LOCAL COUPLED DETECTOR L_a BIPARTITE RIGIDITY (ALL NECKLACES + NON-TRANSITIVE)
# ============================================================================
def build_local_4block_basis(r):
    degs = [(r - 1, r - 1), (r - 1, r - 1), (r - 1, r), (r - 1, r)]
    vidx = {}
    inv = []
    nv = 0
    for b, (d0, d1) in enumerate(degs):
        for i in range(d0 + 1):
            for j in range(d1 + 1):
                vidx[(b, i, j)] = nv
                inv.append((b, i, j))
                nv += 1
    parent = list(range(nv + 1))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    def add_eq(k1, k2):
        union(vidx.get(k1, nv), vidx.get(k2, nv))

    for k in range(r + 1):
        add_eq((0, k, r - 1), (2, k, r))
        add_eq((0, r - 1, k), (3, r - 1, k))
        add_eq((1, k, r - 1), (3, k, r))
        add_eq((1, r - 1, k), (2, r - 1, k))
    z = find(nv)
    groups = {}
    for i in range(nv):
        ri = find(i)
        if ri != z:
            groups.setdefault(ri, []).append(inv[i])
    sols = []
    for elems in groups.values():
        by_b = [[] for _ in range(4)]
        for b, i, j in elems:
            by_b[b].append((i, j))
        sols.append(by_b)
    return sols


def verify_section_5():
    print("[Section 5] Local Coupled Detector L_a: Finite Bipartite Rigidity Checks (All Binary Bracelets + Sampled Non-Transitive)", flush=True)
    rng = random.Random(20261005)
    for r in (2, 3):
        n = 2 * r
        sols = build_local_4block_basis(r)
        dim = len(sols)
        if dim != 2 * (r * r - 1) + 2 * r * (r - 1):
            _fail(f"dim_loc formula mismatch at r={r}")
        xB = sample_distinct_ints(rng, 1, 65536, n)
        uC = sample_distinct_ints(rng, 1, 65536, n)
        lB = lagrange_gf16(xB)
        lC = lagrange_gf16(uC)
        pB = [[gf16_pow(xB[i], k) for k in range(r + 1)] for i in range(n)]
        pC = [[gf16_pow(uC[i], k) for k in range(r + 1)] for i in range(n)]

        # Pre-evaluate basis vectors
        ev = [[], [], [], []]
        for by_b in sols:
            for b_id, (pa, pb) in enumerate([(pB, pB), (pC, pC), (pB, pC), (pC, pB)]):
                arr = [[0] * n for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        if b_id < 2 and i == j:
                            continue
                        s = 0
                        for d0, d1 in by_b[b_id]:
                            s ^= gf16_mul(pa[i][d0], pb[j][d1])
                        arr[i][j] = s
                ev[b_id].append(arr)

        def check_case(LB, LC, M, expect_full):
            wBB = [[gf16_mul(gf16_mul(lB[i], lB[j]), xB[i] ^ xB[j]) if (i != j and LB[i][j]) else 0 for j in range(n)] for i in range(n)]
            wCC = [[gf16_mul(gf16_mul(lC[i], lC[j]), uC[i] ^ uC[j]) if (i != j and LC[i][j]) else 0 for j in range(n)] for i in range(n)]
            wBC = [[gf16_mul(lB[i], lC[j]) if M[i][j] else 0 for j in range(n)] for i in range(n)]
            wCB = [[gf16_mul(lB[i], lC[j]) if (1 ^ M[i][j]) else 0 for j in range(n)] for i in range(n)]
            L = [[0] * dim for _ in range(dim)]
            for p in range(dim):
                p0, p1, p2, p3 = ev[0][p], ev[1][p], ev[2][p], ev[3][p]
                for q in range(dim):
                    q0, q1, q2, q3 = ev[0][q], ev[1][q], ev[2][q], ev[3][q]
                    s = 0
                    for i in range(n):
                        for j in range(n):
                            if wBB[i][j]:
                                s ^= gf16_mul(wBB[i][j], gf16_mul(p0[i][j], q0[j][i]))
                            if wCC[i][j]:
                                s ^= gf16_mul(wCC[i][j], gf16_mul(p1[i][j], q1[j][i]))
                            if wBC[i][j]:
                                s ^= gf16_mul(wBC[i][j], gf16_mul(p2[i][j], q3[j][i]))
                            if wCB[i][j]:
                                s ^= gf16_mul(wCB[i][j], gf16_mul(p3[j][i], q2[i][j]))
                    L[p][q] = s
            ns = nullspace_left_gf16(L)
            if expect_full and len(ns) != 0:
                _fail(f"Expected full local rank at r={r}, got ker={len(ns)}")
            for vec in ns:
                b01 = {}
                for p, coeff in enumerate(vec):
                    if coeff:
                        for bid in (0, 1):
                            for mon in sols[p][bid]:
                                b01[(bid, mon)] = b01.get((bid, mon), 0) ^ coeff
                if any(v != 0 for v in b01.values()):
                    _fail(f"Bipartite rigidity violated at r={r}")

        necks = enum_necklaces(n, n)
        LB_tr = [[1 if i < j else 0 for j in range(n)] for i in range(n)]
        for nk in necks:
            bp = [i for i, ch in enumerate(nk) if ch == 0]
            cp = [i for i, ch in enumerate(nk) if ch == 1]
            M = [[1 if bp[i] < cp[j] else 0 for j in range(n)] for i in range(n)]
            rkH = rank_gf16(build_hankel_asym_gf16(n, n, M, xB, uC))
            check_case(LB_tr, LB_tr, M, expect_full=(rkH == r * r))
        # 20 random non-transitive tournaments on Harborth M (expect full) AND M=0 (expect bip-rigid)!
        seq_H = [0] * r + [1] * r + [0] * r + [1] * r
        bpH = [i for i, ch in enumerate(seq_H) if ch == 0]
        cpH = [i for i, ch in enumerate(seq_H) if ch == 1]
        M_H = [[1 if bpH[i] < cpH[j] else 0 for j in range(n)] for i in range(n)]
        M_0 = [[0] * n for _ in range(n)]
        for _ in range(20):
            LB = [[0] * n for _ in range(n)]
            LC = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    b1 = rng.randrange(2)
                    LB[i][j] = b1
                    LB[j][i] = 1 ^ b1
                    b2 = rng.randrange(2)
                    LC[i][j] = b2
                    LC[j][i] = 1 ^ b2
            check_case(LB, LC, M_H, expect_full=True)
            check_case(LB, LC, M_0, expect_full=False)
        print(f"  r={r} (dim_loc={dim}): {len(necks)}/{len(necks)} binary bracelets + 20/20 sampled non-transitive tournament pairs PASS.", flush=True)


def main():
    t0 = time.monotonic_ns()
    verify_section_1()
    verify_section_2()
    verify_section_3()
    verify_section_4()
    verify_section_5()
    elapsed_ms = _floor_div(time.monotonic_ns() - t0, 1000000)
    sec, ms = divmod(elapsed_ms, 1000)
    print(f"ALL SECTIONS PASSED 100% ({sec}.{ms:03d}s)", flush=True)


if __name__ == "__main__":
    main()
