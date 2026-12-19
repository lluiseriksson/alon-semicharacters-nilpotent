#!/usr/bin/env python3
"""Independent 50-digit mpmath verification of complex-valued semicharacters (Theorem 1.1)."""
import itertools
import mpmath as mp

mp.mp.dps = 50


def root_of_unity(k, m):
    return mp.exp(2j * mp.pi * k / m)


def check_complex_thm11(elems, mul, inv, e, gens_orders, Z_list, lam_mod, lam_fn, name):
    d = len(gens_orders)
    L = 1
    for _, m in gens_orders:
        L = mp.math.lcm(L, m) if hasattr(mp, "math") else __import__("math").lcm(L, m)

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
            decomp[g] = (u, z)

    def B_val(u, v):
        res = e
        for i in range(d):
            for j in range(i):
                c = comm(gens_orders[i][0], gens_orders[j][0])
                res = mul(res, gpow(c, u[i] * v[j]))
        return res

    alphas = [root_of_unity(2 * lam_fn(gpow(x, m)), m * lam_mod) for x, m in gens_orders]

    def f(g):
        u, z = decomp[g]
        prod_a = mp.mpc(1)
        for i in range(d):
            prod_a *= alphas[i] ** u[i]
        lam_z = root_of_unity(lam_fn(z), lam_mod)
        lam_buu = root_of_unity(lam_fn(B_val(u, u)), lam_mod)
        return prod_a * (lam_z ** 2) / lam_buu

    max_err_comm = mp.mpf(0)
    max_err_coc = mp.mpf(0)
    for g in elems:
        fg = f(g)
        for h in elems:
            fgh = f(mul(g, h))
            fh = f(h)
            if mul(g, h) == mul(h, g):
                err = abs(fgh - fg * fh)
                if err > max_err_comm:
                    max_err_comm = err
            else:
                lc = root_of_unity(lam_fn(comm(g, h)), lam_mod)
                err = abs(fgh - fg * fh * lc)
                if err > max_err_coc:
                    max_err_coc = err
    tol = mp.mpf("1e-45")
    assert max_err_comm < tol, f"{name}: comm err {max_err_comm}"
    assert max_err_coc < tol, f"{name}: coc err {max_err_coc}"
    print(f"  HP50 {name:20s}: max_comm_err={mp.nstr(max_err_comm, 4)}, max_coc_err={mp.nstr(max_err_coc, 4)}")


def main():
    import sys
    sys.path.insert(0, "scripts")
    import verify_zero_float as vzf

    print("50-digit mpmath complex verification (tol=1e-45):")
    for label, builder in [
        ("D8", vzf.make_D8),
        ("Q8", vzf.make_Q8),
    ]:
        elems, mul, e, gens, Z, lam_fn, _ = builder()
        inv = vzf.group_inv_map(elems, mul, e)
        check_complex_thm11(elems, mul, inv, e, gens, Z, 2, lam_fn, label)

    P32p, m32p, e32p, g32p, Z32p, _ = vzf.make_extraspecial_2(2, False)
    inv32p = vzf.group_inv_map(P32p, m32p, e32p)
    check_complex_thm11(P32p, m32p, inv32p, e32p, g32p, Z32p, 2, lambda z: z[1], "2_+^{1+4}")

    P32m, m32m, e32m, g32m, Z32m, _ = vzf.make_extraspecial_2(2, True)
    inv32m = vzf.group_inv_map(P32m, m32m, e32m)
    check_complex_thm11(P32m, m32m, inv32m, e32m, g32m, Z32m, 2, lambda z: z[1], "2_-^{1+4}")

    E64, m64, e64, g64, Z64 = vzf.make_nonsplit_64()
    inv64 = vzf.group_inv_map(E64, m64, e64)
    check_complex_thm11(E64, m64, inv64, e64, g64, Z64, 4, lambda z: z[2], "nonsplit_64")

    E3m, m3m, e3m, g3m, Z3m = vzf.make_extraspecial_odd_1plus2(3, True)
    inv3m = vzf.group_inv_map(E3m, m3m, e3m)
    check_complex_thm11(E3m, m3m, inv3m, e3m, g3m, Z3m, 3, lambda z: z[2], "3_-^{1+2}")

    print("HP_CHECK_OK")


if __name__ == "__main__":
    main()
