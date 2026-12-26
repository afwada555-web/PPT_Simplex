#!/usr/bin/env python3
"""四粒子の Young 対角状態を二粒子に縮めると Werner 状態になることの検算（有理数・整数）。

本文 prop:reduce-to-werner と 付録 app:n2-details に対応する。
  * Tr_34 Omega_lambda = rho(p),  p = 0, 1/3, 1/2, 2/3
  * Tr_34 (Omega_lambda^{T_1}) = rho_iso((1-2p)/3)
  * どの二粒子を残しても同じ、Tr(S rho(w)) = 6(1-2p(w))
  * 二粒子の Werner / isotropic の部分転置の固有値（d = 2..5）
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import sympy as sp

D = 3
WORDS = list(product(range(D), repeat=4))
CHI = {"4": (1, 1, 1, 1, 1), "31": (3, 1, 0, -1, -1), "22": (2, 0, -1, 2, 0), "211": (3, -1, 0, -1, 1)}
TYPES = {(1, 1, 1, 1): 0, (1, 1, 2): 1, (1, 3): 2, (2, 2): 3, (4,): 4}
P = {"4": F(0), "31": F(1, 3), "22": F(1, 2), "211": F(2, 3)}


def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        n, j = 0, i
        while j not in seen:
            seen.add(j)
            j = p[j]
            n += 1
        if n:
            out.append(n)
    return TYPES[tuple(sorted(out))]


def projector(lam):
    """24 P_lambda / f^lambda を {(行, 列): 整数} で返す。"""
    m = {}
    for p in permutations(range(4)):
        c = CHI[lam][cycle_type(p)]
        if c:
            for x in WORDS:
                y = [0] * 4
                for i in range(4):
                    y[p[i]] = x[i]
                m[tuple(y), x] = m.get((tuple(y), x), 0) + c
    return m


def reduce_pair(m, i, j, transpose=False):
    """粒子 i, j を残して部分トレース。transpose=True なら先に粒子 i を部分転置する。"""
    rest = [k for k in range(4) if k not in (i, j)]
    out = {}
    for (y, x), c in m.items():
        if all(x[k] == y[k] for k in rest):
            key = ((x[i], y[j]), (y[i], x[j])) if transpose else ((y[i], y[j]), (x[i], x[j]))
            out[key] = out.get(key, 0) + c
    return out


def werner(a, b, iso=False):
    """aI + bF、iso=True なら aI + b|s><s|。"""
    pairs = list(product(range(D), repeat=2))
    out = {}
    for u in pairs:
        for v in pairs:
            second = (u[0] == u[1] and v[0] == v[1]) if iso else (u == v[::-1])
            c = a * (u == v) + b * second
            if c:
                out[u, v] = c
    return out


def main():
    for lam, p in P.items():
        m = projector(lam)
        tr = sum(c for (y, x), c in m.items() if x == y)
        a, b = (1 + p) / 12, (1 - 3 * p) / 12
        for i, j in combinations(range(4), 2):
            r = {k: F(c, tr) for k, c in reduce_pair(m, i, j).items() if c}
            assert r == werner(a, b)
            t = {k: F(c, tr) for k, c in reduce_pair(m, i, j, True).items() if c}
            assert t == werner(a, b, iso=True)
        r = (1 - 2 * p) / 3
        assert a == (1 - r) / 8 and a + 3 * b == r
        print(f"Omega_[{lam}]: p = {p}, r = {r}  OK")
    swap = {"4": 6, "31": 2, "22": 0, "211": -2}
    assert all(swap[k] == 6 * (1 - 2 * P[k]) for k in P)
    w = dict(zip(P, (F(7, 115), F(48, 115), F(24, 115), F(36, 115))))
    p2 = sum(w[k] * P[k] for k in P)
    assert p2 == F(52, 115) and F(4, 9) < p2 < F(1, 2) and 6 * (1 - 2 * p2) == F(66, 115)
    print("V2: p = 52/115, 4/9 < p < 1/2, swap = 66/115  OK")

    p, r = sp.symbols("p r")
    for d in range(2, 6):
        eye = sp.eye(d * d)
        flip = sp.Matrix(d * d, d * d, lambda u, v: int(divmod(u, d) == divmod(v, d)[::-1]))
        ss = sp.Matrix(d * d, d * d, lambda u, v: int(u % (d + 1) == 0 and v % (d + 1) == 0))
        rho = (1 - p) / sp.Integer(d * (d + 1)) * (eye + flip) + p / sp.Integer(d * (d - 1)) * (eye - flip)
        pt = lambda m: sp.Matrix(d * d, d * d, lambda u, v: m[(v // d) * d + u % d, (u // d) * d + v % d])
        iso = r * ss / d + (1 - r) / sp.Integer(d * d - 1) * (eye - ss / d)
        assert (pt(rho) - iso.subs(r, (1 - 2 * p) / d)).applyfunc(sp.expand) == sp.zeros(d * d)
        assert (pt(iso).subs(r, (1 - 2 * p) / d) - rho).applyfunc(sp.expand) == sp.zeros(d * d)
        back = (1 + d * r) / (d * (d + 1)) * (eye + flip) / 2 + (1 - d * r) / (d * (d - 1)) * (eye - flip) / 2
        assert (pt(iso) - back).applyfunc(sp.expand) == sp.zeros(d * d)
    print("d = 2..5: Werner と isotropic の対応  OK")


if __name__ == "__main__":
    main()
