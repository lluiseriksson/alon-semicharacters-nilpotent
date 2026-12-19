#!/usr/bin/env python3
"""Exact zero-float verification of Theorems 1.1-1.4 for Alon's semicharacter conjecture.

Author: Lluis Eriksson
Uses only exact integer arithmetic and SymPy ZZ Smith Normal Form (invariant_factors).
Zero floats, zero randomness, zero external data dependencies.
"""
import itertools
import json
import math
import os
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import invariant_factors


def l_part(n, l):
    res = 1
    while n % l == 0:
        res *= l
        n //= l
    return res


def group_order_elem(g, mul, e):
    cur = g
    o = 1
    while cur != e:
        cur = mul(cur, g)
        o += 1
    return o


def group_inv_map(elems, mul, e):
    inv = {}
    for a in elems:
        for b in elems:
            if mul(a, b) == e:
                inv[a] = b
                break
        assert a in inv
    return inv


def verify_group_axioms(elems, mul, e, check_full=True):
    eset = set(elems)
    assert len(eset) == len(elems), "duplicate elements"
    assert e in eset
    for a in elems:
        assert mul(e, a) == a and mul(a, e) == a
    inv = group_inv_map(elems, mul, e)
    for a in elems:
        assert mul(inv[a], a) == e
    if check_full:
        for a in elems:
            for b in elems:
                ab = mul(a, b)
                assert ab in eset
                for c in elems:
                    assert mul(ab, c) == mul(a, mul(b, c))
    return inv


def semichar_l_part_snf(elems, mul, e, l, use_elim=True):
    """Exact invariant factors and order of widehat(G)[l^inf] ~= widehat(G[l^inf])."""
    ord_map = {}
    A = []
    for g in elems:
        o = group_order_elem(g, mul, e)
        t = o
        while t % l == 0:
            t //= l
        if t == 1:
            A.append(g)
            ord_map[g] = o
    nonid = sorted([g for g in A if g != e], key=lambda g: -ord_map[g])
    in_cyc = set()
    max_cycs = []
    for g in nonid:
        if g in in_cyc:
            continue
        cyc = []
        cur = g
        while cur != e:
            cyc.append(cur)
            in_cyc.add(cur)
            cur = mul(cur, g)
        max_cycs.append((g, ord_map[g], cyc))
    nvars = len(max_cycs)
    elem_to_var = {}
    rels = set()

    def add_rel(d):
        d = {k: v for k, v in d.items() if v}
        if not d:
            return
        t = tuple(sorted(d.items()))
        if t[0][1] < 0:
            t = tuple((k, -v) for k, v in t)
        rels.add(t)

    for vi, (_gen, o, cyc) in enumerate(max_cycs):
        add_rel({vi: o})
        for k, h in enumerate(cyc, 1):
            if h not in elem_to_var:
                elem_to_var[h] = (vi, k)
            else:
                v0, k0 = elem_to_var[h]
                add_rel({vi: k, v0: -k0})
    for i, a in enumerate(nonid):
        va, ka = elem_to_var[a]
        for j in range(i, len(nonid)):
            b = nonid[j]
            if mul(a, b) == mul(b, a):
                vb, kb = elem_to_var[b]
                if va == vb:
                    continue
                ab = mul(a, b)
                d = {va: ka, vb: kb}
                if ab != e:
                    vc, kc = elem_to_var[ab]
                    d[vc] = d.get(vc, 0) - kc
                add_rel(d)

    rows = [dict(r) for r in rels]
    elim = set()
    if use_elim:
        while True:
            best = None
            for ir, r in enumerate(rows):
                if len(r) <= 10:
                    for k, v in r.items():
                        if abs(v) == 1:
                            if best is None or len(r) < best[0]:
                                best = (len(r), ir, k, v)
                            break
            if best is None:
                break
            _, ir, var, coef = best
            piv = rows.pop(ir)
            sub = {j: -v * coef for j, v in piv.items() if j != var}
            elim.add(var)
            new_rows = []
            seen = set()
            for r in rows:
                if var in r:
                    c = r[var]
                    nr = {j: v for j, v in r.items() if j != var}
                    for j, sv in sub.items():
                        nv = nr.get(j, 0) + c * sv
                        if nv:
                            nr[j] = nv
                        elif j in nr:
                            del nr[j]
                else:
                    nr = r
                if nr:
                    t = tuple(sorted(nr.items()))
                    if t[0][1] < 0:
                        t = tuple((k, -v) for k, v in t)
                    if t not in seen:
                        seen.add(t)
                        new_rows.append(nr)
            rows = new_rows
    rem_vars = sorted({k for r in rows for k in r})
    free = set(range(nvars)) - elim - set(rem_vars)
    assert not free, "unexpected free variable"
    M = Matrix([[r.get(v, 0) for v in rem_vars] for r in rows])
    invs_all = [abs(int(x)) for x in invariant_factors(M, domain=ZZ)]
    assert all(x != 0 for x in invs_all)
    invs = sorted([x for x in invs_all if x != 1])
    order = 1
    for x in invs:
        order *= x
    gl = l_part(len(elems), l)
    assert order % gl == 0
    return {
        "l": l,
        "group_order": len(elems),
        "g_l": gl,
        "a_size": len(A),
        "semichar_l_order": order,
        "inv_factors": invs,
        "divides": (order % gl == 0),
        "ratio_int": order // gl,
    }


def semichar_class2_snf(V_mods, Z_mods, B_fn):
    """Exact invariant factors of Gamma(G) for class-2 central extension G = V x_B Z."""
    V = list(itertools.product(*[range(m) for m in V_mods]))
    zero_v = (0,) * len(V_mods)
    add_v = lambda u, v: tuple((u[i] + v[i]) % V_mods[i] for i in range(len(V_mods)))
    n_v = len(V) - 1
    Z_dim = len(Z_mods)
    vidx = {v: i for i, v in enumerate(V[1:])}
    nvars = n_v + Z_dim
    rows = [{n_v + k: Z_mods[k]} for k in range(Z_dim)]
    for i in range(1, len(V)):
        u = V[i]
        w = add_v(u, u)
        b = B_fn(u, u)
        d = {vidx[u]: 2}
        if w != zero_v:
            d[vidx[w]] = d.get(vidx[w], 0) - 1
        for k in range(Z_dim):
            bk = b[k] % Z_mods[k]
            if bk:
                d[n_v + k] = d.get(n_v + k, 0) + bk
        if d:
            rows.append(d)
        for j in range(i + 1, len(V)):
            v = V[j]
            b1 = B_fn(u, v)
            b2 = B_fn(v, u)
            if b1 == b2:
                w = add_v(u, v)
                d = {vidx[u]: 1, vidx[v]: 1}
                if w != zero_v:
                    d[vidx[w]] = d.get(vidx[w], 0) - 1
                for k in range(Z_dim):
                    bk = b1[k] % Z_mods[k]
                    if bk:
                        d[n_v + k] = d.get(n_v + k, 0) + bk
                if d:
                    rows.append(d)
    elim = set()
    while True:
        best = None
        for ir, r in enumerate(rows):
            if len(r) <= 12:
                for k, v in r.items():
                    if abs(v) == 1:
                        if best is None or len(r) < best[0]:
                            best = (len(r), ir, k, v)
                        break
        if best is None:
            break
        _, ir, var, coef = best
        piv = rows.pop(ir)
        sub = {j: -v * coef for j, v in piv.items() if j != var}
        elim.add(var)
        new_rows = []
        seen = set()
        for r in rows:
            if var in r:
                c = r[var]
                nr = {j: v for j, v in r.items() if j != var}
                for j, sv in sub.items():
                    nv = nr.get(j, 0) + c * sv
                    if nv:
                        nr[j] = nv
                    elif j in nr:
                        del nr[j]
            else:
                nr = r
            if nr:
                t = tuple(sorted(nr.items()))
                if t[0][1] < 0:
                    t = tuple((k, -v) for k, v in t)
                if t not in seen:
                    seen.add(t)
                    new_rows.append(nr)
        rows = new_rows
    rem_vars = sorted({k for r in rows for k in r})
    assert not (set(range(nvars)) - elim - set(rem_vars))
    M = Matrix([[r.get(v, 0) for v in rem_vars] for r in rows])
    invs_all = [abs(int(x)) for x in invariant_factors(M, domain=ZZ)]
    assert all(x != 0 for x in invs_all)
    invs = sorted([x for x in invs_all if x != 1])
    order = 1
    for x in invs:
        order *= x
    ordG = 1
    for m in V_mods:
        ordG *= m
    for m in Z_mods:
        ordG *= m
    assert order % ordG == 0
    return {"group_order": ordG, "semichar_order": order, "inv_factors": invs, "ratio_int": order // ordG}


def verify_thm11_cocycle(elems, mul, inv, e, gens_orders, Z_list, lam_mod, lam_fn):
    d = len(gens_orders)
    L = 1
    for _, m in gens_orders:
        L = math.lcm(L, m)
    MOD = L * lam_mod

    def gpow(x, k):
        res = e
        for _ in range(k):
            res = mul(res, x)
        return res

    def comm(a, b):
        return mul(mul(inv[a], inv[b]), mul(a, b))

    decomp = {}
    for u in itertools.product(*[range(m) for _, m in gens_orders]):
        pref = e
        for i in range(d):
            pref = mul(pref, gpow(gens_orders[i][0], u[i]))
        for z in Z_list:
            g = mul(pref, z)
            assert g not in decomp
            decomp[g] = (u, z)
    assert len(decomp) == len(elems)

    def B_val(u, v):
        res = e
        for i in range(d):
            for j in range(i):
                c = comm(gens_orders[i][0], gens_orders[j][0])
                res = mul(res, gpow(c, u[i] * v[j]))
        return res

    alphas = [(2 * lam_fn(gpow(x, m)) * (L // m)) % MOD for x, m in gens_orders]

    def phi(g):
        u, z = decomp[g]
        return (sum(alphas[i] * u[i] for i in range(d)) + L * (2 * lam_fn(z) - lam_fn(B_val(u, u)))) % MOD

    comm_pairs = 0
    noncomm_pairs = 0
    for g in elems:
        for h in elems:
            diff = (phi(mul(g, h)) - phi(g) - phi(h)) % MOD
            if mul(g, h) == mul(h, g):
                assert diff == 0
                comm_pairs += 1
            else:
                assert diff == (L * lam_fn(comm(g, h))) % MOD
                noncomm_pairs += 1
    return {"pairs_checked": len(elems) ** 2, "comm_pairs": comm_pairs, "noncomm_pairs": noncomm_pairs, "mod": MOD}


def verify_baer_circle(elems, mul, inv, e):
    n = len(elems)
    assert n % 2 == 1
    half = (n + 1) // 2

    def gpow(x, k):
        res = e
        for _ in range(k):
            res = mul(res, x)
        return res

    def comm(a, b):
        return mul(mul(inv[a], inv[b]), mul(a, b))

    def circ(a, b):
        return mul(mul(a, b), gpow(comm(b, a), half))

    for a in elems:
        assert circ(e, a) == a and circ(a, e) == a
        assert circ(a, inv[a]) == e
        for b in elems:
            ab = circ(a, b)
            assert ab == circ(b, a)
            if mul(a, b) == mul(b, a):
                assert ab == mul(a, b)
            for c in elems:
                assert circ(ab, c) == circ(a, circ(b, c))
    return {"order": n, "half": half, "abelian_verified": True}


def make_D8():
    elems = [(r, s) for r in range(4) for s in range(2)]
    mul = lambda a, b: ((a[0] + (-b[0] if a[1] else b[0])) % 4, a[1] ^ b[1])
    return elems, mul, (0, 0), [((1, 0), 2), ((0, 1), 2)], [(0, 0), (2, 0)], (lambda z: z[0] // 2), (2, 0)


def make_Q8():
    tbl = [
        [(0, 0), (0, 1), (0, 2), (0, 3)],
        [(0, 1), (1, 0), (0, 3), (1, 2)],
        [(0, 2), (1, 3), (1, 0), (0, 1)],
        [(0, 3), (0, 2), (1, 1), (1, 0)],
    ]
    elems = [(s, b) for s in range(2) for b in range(4)]
    mul = lambda a, b: (a[0] ^ b[0] ^ tbl[a[1]][b[1]][0], tbl[a[1]][b[1]][1])
    return elems, mul, (0, 0), [((0, 1), 2), ((0, 2), 2)], [(0, 0), (1, 0)], (lambda z: z[0]), (1, 0)


def central_prod_2(A, mA, eA, zA, B, mB, eB, zB):
    rep = {}
    elems = []
    for a in A:
        for b in B:
            c = min((a, b), (mA(a, zA), mB(b, zB)))
            if c not in rep:
                rep[c] = c
                elems.append(c)
            rep[(a, b)] = c
    mul = lambda x, y: rep[(mA(x[0], y[0]), mB(x[1], y[1]))]
    return elems, mul, rep[(eA, eB)], rep, rep[(zA, eB)]


def make_extraspecial_2(m, minus=False):
    V = list(itertools.product([0, 1], repeat=2 * m))
    elems = [(u, z) for u in V for z in (0, 1)]

    def b_fn(u, v):
        s = sum(u[i] * v[m + i] for i in range(m))
        if minus:
            s += u[0] * v[0] + u[m] * v[m]
        return s & 1

    mul = lambda a, c: (tuple(a[0][i] ^ c[0][i] for i in range(2 * m)), (a[1] ^ c[1] ^ b_fn(a[0], c[0])) & 1)
    e = ((0,) * (2 * m), 0)
    gens = [(tuple(1 if j == i else 0 for j in range(2 * m)), 0) for i in range(2 * m)]
    gens_orders = [(g, 2) for g in gens]
    Z = [((0,) * (2 * m), 0), ((0,) * (2 * m), 1)]
    return elems, mul, e, gens_orders, Z, b_fn


def make_extraspecial_odd_1plus2(p, minus=False):
    elems = list(itertools.product(range(p), repeat=3))
    if not minus:
        mul = lambda a, b: ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2] + a[1] * b[0]) % p)
    else:
        def mul(a, b):
            na = a[0] + b[0]
            nz = a[2] + b[2] + a[1] * b[0]
            if na >= p:
                na -= p
                nz += 1
            return (na, (a[1] + b[1]) % p, nz % p)
    return elems, mul, (0, 0, 0), [((1, 0, 0), p), ((0, 1, 0), p)], [(0, 0, z) for z in range(p)]


def make_nonsplit_64():
    elems = [(u0, u1, z) for u0 in range(4) for u1 in range(4) for z in range(4)]

    def mul(a, b):
        u0, u1, z1 = a
        v0, v1, z2 = b
        nu0 = u0 + v0
        nu1 = u1 + v1
        nz = z1 + z2 + u1 * v0
        if nu0 >= 4:
            nu0 -= 4
            nz += 2
        if nu1 >= 4:
            nu1 -= 4
            nz += 1
        return (nu0, nu1, nz % 4)

    return elems, mul, (0, 0, 0), [((1, 0, 0), 4), ((0, 1, 0), 4)], [(0, 0, z) for z in range(4)]


def make_U_mod_p(n, p):
    coords = n * (n - 1) // 2
    mats = []
    for vals in itertools.product(range(p), repeat=coords):
        M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        idx = 0
        for i in range(n):
            for j in range(i + 1, n):
                M[i][j] = vals[idx]
                idx += 1
        mats.append(tuple(tuple(r) for r in M))
    id_m = tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))
    mul = lambda A, B: tuple(tuple(sum(A[i][k] * B[k][j] for k in range(i, j + 1)) % p for j in range(n)) for i in range(n))
    return mats, mul, id_m


def f4_mul(x, y):
    r = 0
    for i in range(2):
        if (y >> i) & 1:
            r ^= x << i
    if (r >> 2) & 1:
        r ^= 0b111
    return r


def make_sylow2_sp4_f4():
    J = [[1 if i + j == 3 else 0 for j in range(4)] for i in range(4)]
    mmul = lambda A, B: tuple(
        tuple(f4_mul(A[i][0], B[0][j]) ^ f4_mul(A[i][1], B[1][j]) ^ f4_mul(A[i][2], B[2][j]) ^ f4_mul(A[i][3], B[3][j]) for j in range(4))
        for i in range(4)
    )
    mats = []
    for a, b, c, d in itertools.product(range(4), repeat=4):
        A = ((1, a, b, c), (0, 1, d, b ^ f4_mul(a, d)), (0, 0, 1, a), (0, 0, 0, 1))
        ok = True
        for i in range(4):
            for j in range(4):
                s = 0
                for k in range(4):
                    s ^= f4_mul(A[k][i], A[3 - k][j])
                if s != J[i][j]:
                    ok = False
        if ok:
            mats.append(A)
    assert len(mats) == 256
    return mats, mmul, ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def make_sylow3_sp4_f3():
    J = [[0, 0, 0, 1], [0, 0, 1, 0], [0, 2, 0, 0], [2, 0, 0, 0]]
    mmul = lambda A, B: tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4)) % 3 for j in range(4)) for i in range(4))
    mats = []
    for a, b, c, d, ee, f in itertools.product(range(3), repeat=6):
        A = ((1, a, b, c), (0, 1, d, ee), (0, 0, 1, f), (0, 0, 0, 1))
        ok = all(sum(A[k][i] * J[k][ll] * A[ll][j] for k in range(4) for ll in range(4)) % 3 == J[i][j] for i in range(4) for j in range(4))
        if ok:
            mats.append(A)
    assert len(mats) == 81
    return mats, mmul, ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))


def make_gl3_f2():
    mats = []
    for r0, r1, r2 in itertools.product(range(1, 8), repeat=3):
        if r0 == r1 or r0 == r2 or r1 == r2 or (r0 ^ r1) == r2:
            continue
        mats.append(tuple(tuple((r >> (2 - c)) & 1 for c in range(3)) for r in (r0, r1, r2)))
    mul = lambda A, B: tuple(tuple((A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]) & 1 for j in range(3)) for i in range(3))
    return mats, mul, ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def make_sl2_p(p):
    sl = [(a, b, c, d) for a, b, c, d in itertools.product(range(p), repeat=4) if (a * d - b * c) % p == 1]
    mul = lambda A, B: ((A[0] * B[0] + A[1] * B[2]) % p, (A[0] * B[1] + A[1] * B[3]) % p, (A[2] * B[0] + A[3] * B[2]) % p, (A[2] * B[1] + A[3] * B[3]) % p)
    return sl, mul, (1, 0, 0, 1)


def make_sl2_f8():
    poly = 0b1011

    def fm(x, y):
        r = 0
        for i in range(3):
            if (y >> i) & 1:
                r ^= x << i
        for i in range(4, 2, -1):
            if (r >> i) & 1:
                r ^= poly << (i - 3)
        return r

    sl = [(a, b, c, d) for a, b, c, d in itertools.product(range(8), repeat=4) if (fm(a, d) ^ fm(b, c)) == 1]
    mul = lambda A, B: (fm(A[0], B[0]) ^ fm(A[1], B[2]), fm(A[0], B[1]) ^ fm(A[1], B[3]), fm(A[2], B[0]) ^ fm(A[3], B[2]), fm(A[2], B[1]) ^ fm(A[3], B[3]))
    return sl, mul, (1, 0, 0, 1)


def make_wreath(B, mB, eB, k):
    elems = [(tuple(f), r) for f in itertools.product(B, repeat=k) for r in range(k)]
    mul = lambda x, y: (tuple(mB(x[0][i], y[0][(i - x[1]) % k]) for i in range(k)), (x[1] + y[1]) % k)
    return elems, mul, ((eB,) * k, 0)


def check_char2_b_identity(b_fn, m):
    V = list(itertools.product([0, 1], repeat=2 * m))
    om = lambda x, y: (b_fn(x, y) ^ b_fn(y, x)) & 1
    add = lambda x, y: tuple(x[i] ^ y[i] for i in range(2 * m))
    cnt = 0
    for u, v, ee, f in itertools.product(V, repeat=4):
        if om(u, v) == 1 and om(ee, f) == 1 and om(u, ee) == 0 and om(u, f) == 0 and om(v, ee) == 0 and om(v, f) == 0:
            cnt += 1
            assert om(add(u, ee), add(v, f)) == 0
            assert om(add(u, v), add(ee, f)) == 0
            rhs = (b_fn(add(u, v), add(ee, f)) ^ b_fn(add(u, ee), add(v, f)) ^ b_fn(u, ee) ^ b_fn(v, f)) & 1
            exp = (b_fn(u, v) ^ b_fn(ee, f)) & 1
            assert rhs == exp
    return cnt


def subgroup_closure(gens, mul, e):
    sub = {e}
    frontier = [e]
    while frontier:
        cur = frontier.pop()
        for g in gens:
            nxt = mul(cur, g)
            if nxt not in sub:
                sub.add(nxt)
                frontier.append(nxt)
    return frozenset(sub)


def lower_central_series_orders(elems, mul, inv, e):
    def comm(a, b):
        return mul(mul(inv[a], inv[b]), mul(a, b))

    cur = frozenset(elems)
    orders = [len(cur)]
    while len(cur) > 1:
        gens = set()
        for g in elems:
            for h in cur:
                c = comm(g, h)
                if c != e:
                    gens.add(c)
        if not gens:
            nxt = frozenset({e})
        else:
            nxt = subgroup_closure(list(gens), mul, e)
        orders.append(len(nxt))
        if len(nxt) == len(cur):
            break
        cur = nxt
    nilp_class = len(orders) - 1 if orders[-1] == 1 else -1
    return {"lcs_orders": orders, "nilpotency_class": nilp_class}


def sylow_intersection_stats(elems, mul, inv, e, l):
    syl_ord = l_part(len(elems), l)
    l_elems = []
    for g in elems:
        o = group_order_elem(g, mul, e)
        t = o
        while t % l == 0:
            t //= l
        if t == 1:
            l_elems.append(g)
    # Find one Sylow l-subgroup deterministically by growing an l-subgroup via normalizer
    def normalizer_l(sub):
        res = []
        for g in l_elems:
            gi = inv[g]
            if all(mul(mul(g, h), gi) in sub for h in sub):
                res.append(g)
        return res

    S = frozenset({e})
    while len(S) < syl_ord:
        norm = normalizer_l(S)
        added = False
        for g in norm:
            if g not in S:
                cand = subgroup_closure(list(S) + [g], mul, e)
                if len(cand) > len(S) and l_part(len(cand), l) == len(cand):
                    S = cand
                    added = True
                    break
        assert added, "failed to extend Sylow subgroup"
    # Generate all conjugates of S in G
    syls = {S}
    queue = [S]
    while queue:
        cur = queue.pop()
        for g in elems:
            gi = inv[g]
            conj = frozenset(mul(mul(g, h), gi) for h in cur)
            if conj not in syls:
                syls.add(conj)
                queue.append(conj)
    syl_list = sorted(syls, key=lambda s: tuple(sorted(s)))
    n_syl = len(syl_list)
    hist = {}
    nontrivial_all_central = True
    nontrivial_all_noncentral_both = True
    common_inter = None
    uniform_inter = True
    for i in range(n_syl):
        for j in range(i + 1, n_syl):
            inter = syl_list[i] & syl_list[j]
            k = len(inter)
            hist[str(k)] = hist.get(str(k), 0) + 1
            if common_inter is None:
                common_inter = inter
            elif inter != common_inter:
                uniform_inter = False
            if k > 1:
                c_i = all(mul(x, y) == mul(y, x) for x in inter for y in syl_list[i])
                c_j = all(mul(x, y) == mul(y, x) for x in inter for y in syl_list[j])
                if not (c_i and c_j):
                    nontrivial_all_central = False
                if c_i or c_j:
                    nontrivial_all_noncentral_both = False
    return {
        "l": l,
        "group_order": len(elems),
        "sylow_order": syl_ord,
        "sylow_count": n_syl,
        "pair_count": n_syl * (n_syl - 1) // 2,
        "inter_size_hist": dict(sorted(hist.items(), key=lambda kv: int(kv[0]))),
        "uniform_intersection": uniform_inter,
        "common_inter_order": len(common_inter) if uniform_inter and common_inter is not None else None,
        "nontrivial_inter_central": nontrivial_all_central,
        "nontrivial_inter_all_noncentral_both": nontrivial_all_noncentral_both,
    }


def main():
    cert = {
        "author": "Lluis Eriksson",
        "thm11_cocycle": {},
        "thm12_baer": {},
        "thm13_extraspecial": {},
        "lcs_checks": {},
        "sylow_checks": {},
        "snf_table": {},
    }

    D8, mD, eD, gD, ZD, lD, zD = make_D8()
    invD = verify_group_axioms(D8, mD, eD, True)
    cert["thm11_cocycle"]["D8"] = verify_thm11_cocycle(D8, mD, invD, eD, gD, ZD, 2, lD)

    Q8, mQ, eQ, gQ, ZQ, lQ, zQ = make_Q8()
    invQ = verify_group_axioms(Q8, mQ, eQ, True)
    cert["thm11_cocycle"]["Q8"] = verify_thm11_cocycle(Q8, mQ, invQ, eQ, gQ, ZQ, 2, lQ)

    C4 = [0, 1, 2, 3]
    mC4 = lambda a, b: (a + b) % 4
    E16, m16, e16, rep16, _ = central_prod_2(C4, mC4, 0, 2, Q8, mQ, eQ, zQ)
    inv16 = verify_group_axioms(E16, m16, e16, True)
    Z16 = [rep16[(a, (0, 0))] for a in C4]
    lmap16 = {rep16[(a, (0, 0))]: a for a in C4}
    cert["thm11_cocycle"]["C4_o_Q8"] = verify_thm11_cocycle(
        E16, m16, inv16, e16, [(rep16[(0, (0, 1))], 2), (rep16[(0, (0, 2))], 2)], Z16, 4, lambda z: lmap16[z]
    )

    P32p, m32p, e32p, g32p, Z32p, b32p = make_extraspecial_2(2, False)
    inv32p = verify_group_axioms(P32p, m32p, e32p, False)
    cert["thm11_cocycle"]["2_+^{1+4}"] = verify_thm11_cocycle(P32p, m32p, inv32p, e32p, g32p, Z32p, 2, lambda z: z[1])

    P32m, m32m, e32m, g32m, Z32m, b32m = make_extraspecial_2(2, True)
    inv32m = verify_group_axioms(P32m, m32m, e32m, False)
    cert["thm11_cocycle"]["2_-^{1+4}"] = verify_thm11_cocycle(P32m, m32m, inv32m, e32m, g32m, Z32m, 2, lambda z: z[1])

    E64ns, m64ns, e64ns, g64ns, Z64ns = make_nonsplit_64()
    inv64ns = verify_group_axioms(E64ns, m64ns, e64ns, False)
    cert["thm11_cocycle"]["nonsplit_64"] = verify_thm11_cocycle(E64ns, m64ns, inv64ns, e64ns, g64ns, Z64ns, 4, lambda z: z[2])

    for p, minus in [(3, False), (3, True), (5, False)]:
        Ep, mp, ep, gp, Zp = make_extraspecial_odd_1plus2(p, minus)
        invp = verify_group_axioms(Ep, mp, ep, p == 3)
        name = f"{p}_{'-' if minus else '+'}^{{1+2}}"
        cert["thm12_baer"][name] = verify_baer_circle(Ep, mp, invp, ep)
        if p == 3:
            cert["thm11_cocycle"][name] = verify_thm11_cocycle(Ep, mp, invp, ep, gp, Zp, p, lambda z: z[2])

    cert["thm13_extraspecial"]["orth_pairs_2_+^{1+4}"] = check_char2_b_identity(b32p, 2)
    cert["thm13_extraspecial"]["orth_pairs_2_-^{1+4}"] = check_char2_b_identity(b32m, 2)

    cert["snf_table"]["D8_l2"] = semichar_l_part_snf(D8, mD, eD, 2)
    cert["snf_table"]["Q8_l2"] = semichar_l_part_snf(Q8, mQ, eQ, 2)
    cert["snf_table"]["C4_o_Q8_l2"] = semichar_l_part_snf(E16, m16, e16, 2)
    cert["snf_table"]["2_+^{1+4}_l2"] = semichar_l_part_snf(P32p, m32p, e32p, 2)
    cert["snf_table"]["2_-^{1+4}_l2"] = semichar_l_part_snf(P32m, m32m, e32m, 2)
    cert["snf_table"]["nonsplit_64_l2"] = semichar_l_part_snf(E64ns, m64ns, e64ns, 2)

    E3p, m3p, e3p, _, _ = make_extraspecial_odd_1plus2(3, False)
    E3m, m3m, e3m, _, _ = make_extraspecial_odd_1plus2(3, True)
    cert["snf_table"]["3_+^{1+2}_l3"] = semichar_l_part_snf(E3p, m3p, e3p, 3)
    cert["snf_table"]["3_-^{1+2}_l3"] = semichar_l_part_snf(E3m, m3m, e3m, 3)

    E64c, m64c, e64c, _, _ = central_prod_2(C4, mC4, 0, 2, P32p, m32p, e32p, ((0, 0, 0, 0), 1))
    cert["snf_table"]["C4_o_2_+^{1+4}_l2"] = semichar_l_part_snf(E64c, m64c, e64c, 2)
    cert["snf_table"]["3_+^{1+4}"] = semichar_class2_snf(
        [3, 3, 3, 3], [3], lambda u, v: ((u[0] * v[2] - u[2] * v[0] + u[1] * v[3] - u[3] * v[1]) % 3,)
    )
    cert["snf_table"]["3_-^{1+4}"] = semichar_class2_snf(
        [3, 3, 3, 3], [3], lambda u, v: ((u[1] * v[0] + u[3] * v[2] + (1 if u[0] + v[0] >= 3 else 0)) % 3,)
    )

    cert["snf_table"]["Z4^4_bilin_Z2"] = semichar_class2_snf(
        [4, 4, 4, 4], [2], lambda u, v: ((u[0] * v[2] + u[1] * v[3]) % 2,)
    )
    cert["snf_table"]["Z4^4_bilin_Z4"] = semichar_class2_snf(
        [4, 4, 4, 4], [4], lambda u, v: ((u[0] * v[2] + u[1] * v[3]) % 4,)
    )
    cert["snf_table"]["Z4^4_symp_Z4"] = semichar_class2_snf(
        [4, 4, 4, 4], [4], lambda u, v: ((u[0] * v[2] - u[2] * v[0] + u[1] * v[3] - u[3] * v[1]) % 4,)
    )

    U4_2, mU4_2, eU4_2 = make_U_mod_p(4, 2)
    invU4_2 = group_inv_map(U4_2, mU4_2, eU4_2)
    cert["lcs_checks"]["U4_F2"] = lower_central_series_orders(U4_2, mU4_2, invU4_2, eU4_2)
    cert["snf_table"]["U4_F2_l2"] = semichar_l_part_snf(U4_2, mU4_2, eU4_2, 2)
    Sp4_3, mSp4_3, eSp4_3 = make_sylow3_sp4_f3()
    invSp4_3 = group_inv_map(Sp4_3, mSp4_3, eSp4_3)
    cert["lcs_checks"]["USp4_F3"] = lower_central_series_orders(Sp4_3, mSp4_3, invSp4_3, eSp4_3)
    cert["snf_table"]["USp4_F3_l3"] = semichar_l_part_snf(Sp4_3, mSp4_3, eSp4_3, 3)
    Sp4_4, mSp4_4, eSp4_4 = make_sylow2_sp4_f4()
    invSp4_4 = group_inv_map(Sp4_4, mSp4_4, eSp4_4)
    cert["lcs_checks"]["USp4_F4"] = lower_central_series_orders(Sp4_4, mSp4_4, invSp4_4, eSp4_4)
    cert["snf_table"]["USp4_F4_l2"] = semichar_l_part_snf(Sp4_4, mSp4_4, eSp4_4, 2)
    W24, mW24, eW24 = make_wreath([0, 1], lambda a, b: a ^ b, 0, 4)
    cert["snf_table"]["C2_wr_C4_l2"] = semichar_l_part_snf(W24, mW24, eW24, 2)
    W33, mW33, eW33 = make_wreath([0, 1, 2], lambda a, b: (a + b) % 3, 0, 3)
    cert["snf_table"]["C3_wr_C3_l3"] = semichar_l_part_snf(W33, mW33, eW33, 3)

    GL32, mGL32, eGL32 = make_gl3_f2()
    invGL32 = group_inv_map(GL32, mGL32, eGL32)
    for l in [2, 3, 7]:
        cert["sylow_checks"][f"GL3_F2_l{l}"] = sylow_intersection_stats(GL32, mGL32, invGL32, eGL32, l)
        cert["snf_table"][f"GL3_F2_l{l}"] = semichar_l_part_snf(GL32, mGL32, eGL32, l)
    for p in [5, 7]:
        SLp, mSLp, eSLp = make_sl2_p(p)
        if p == 5:
            invSL5 = group_inv_map(SLp, mSLp, eSLp)
            cert["sylow_checks"]["SL2_F5_l2"] = sylow_intersection_stats(SLp, mSLp, invSL5, eSLp, 2)
        cert["snf_table"][f"SL2_F{p}_l2"] = semichar_l_part_snf(SLp, mSLp, eSLp, 2)
    SL8, mSL8, eSL8 = make_sl2_f8()
    invSL8 = group_inv_map(SL8, mSL8, eSL8)
    cert["sylow_checks"]["SL2_F8_l2"] = sylow_intersection_stats(SL8, mSL8, invSL8, eSL8, 2)
    cert["snf_table"]["SL2_F8_l2"] = semichar_l_part_snf(SL8, mSL8, eSL8, 2)

    os.makedirs("data", exist_ok=True)
    with open("data/certificates.json", "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("VERIFY_ZERO_FLOAT_OK")
    for k, v in cert["snf_table"].items():
        ord_g = v.get("g_l", v.get("group_order"))
        ord_h = v.get("semichar_l_order", v.get("semichar_order"))
        print(f"  {k:22s}: |G|_l={ord_g:<6d} |G_hat|_l={ord_h:<18d} ratio={v['ratio_int']} invs_len={len(v['inv_factors'])}")


if __name__ == "__main__":
    main()
