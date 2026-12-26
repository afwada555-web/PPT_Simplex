#!/usr/bin/env python3
"""拡張稿の (E1) の手証明に現れる等式と数値の検算（有理数と sympy。近似値は使わない）。

  1. 三段階の表：f, delta, ell の計算
  2. V（条件 (a),(b),(c)）= ran Pi：Pi の全列が三条件を満たし、次元がともに 54
  3. 1|3：y_p の F と L、四つの三角形の面積
  4. 2|2：A, B による表示、C の公式、4*kappa
  5. mu_*：四つの重み、ブロックの対角和と行列式、二粒子に縮めた p_ij
"""
import json
import pathlib
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, lcm
import sympy as sp

f, delta, ell = (16, -14, -7, 5), (2, -5, -7), (29, -18, 21, -32)
WORDS = list(product(range(3), repeat=4))
PERMS = list(permutations(range(4)))
PAIRS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
ONE = {(0, 1, 2, 3): F(1)}


def mul(p, q):
    return tuple(p[q[i]] for i in range(4))


def sgn(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


def alg(a, b):
    r = {}
    for p, x in a.items():
        for q, y in b.items():
            r[mul(p, q)] = r.get(mul(p, q), 0) + x * y
    return {k: v for k, v in r.items() if v}


def add(*terms):
    r = {}
    for c, a in terms:
        for k, v in a.items():
            r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}


def cycles(p):
    seen, out = set(), []
    for i in range(4):
        n, j = 0, i
        while j not in seen:
            seen.add(j)
            j = p[j]
            n += 1
        if n:
            out.append(n)
    return tuple(sorted(out))


KEYS = [(1, 1, 1, 1), (1, 1, 2), (1, 3), (2, 2), (4,)]
CHI = {"4": (1, 1, 1, 1, 1), "31": (3, 1, 0, -1, -1), "22": (2, 0, -1, 2, 0), "211": (3, -1, 0, -1, 1)}
DIM = {"4": 15, "31": 15, "22": 6, "211": 3}
Z = {k: {p: F(c[0] * c[KEYS.index(cycles(p))], 24) for p in PERMS if c[KEYS.index(cycles(p))]} for k, c in CHI.items()}


def act(a, v):
    r = {}
    for x, c in v.items():
        for p, d in a.items():
            y = [0] * 4
            for i in range(4):
                y[p[i]] = x[i]
            r[tuple(y)] = r.get(tuple(y), 0) + c * d
    return {k: c for k, c in r.items() if c}


def eps(i, j, k):
    return (j - i) * (k - j) * (k - i) // 2 if len({i, j, k}) == 3 else 0


def read_F(v):
    r = [[F(0)] * 3 for _ in range(4)]
    for x, c in v.items():
        for a in range(4):
            r[a][x[a]] += (-1) ** a * eps(*(x[i] for i in range(4) if i != a)) * c
    return r


def read_D(v, pr):
    (a, b), (c, d) = pr
    m = [[F(0)] * 3 for _ in range(3)]
    for x, co in v.items():
        for s in range(3):
            for t in range(3):
                m[s][t] += F(eps(s, x[a], x[b]) * eps(t, x[c], x[d]) + eps(t, x[a], x[b]) * eps(s, x[c], x[d]), 2) * co
    return m


def primitive(v):
    m = 1
    for x in v:
        m = lcm(m, F(x).denominator)
    v = [int(x * m) for x in v]
    g = 0
    for x in v:
        g = gcd(g, x)
    return tuple(x // g for x in v)


def pair_index(a, b, c, d):
    """D_{ab|cd} = sign * delta-type component k."""
    for k, (P, Q) in enumerate(PAIRS):
        for X, Y in (((a, b), (c, d)), ((c, d), (a, b))):
            if set(X) == set(P):
                return k, (1 if X == P else -1) * (1 if Y == Q else -1)
    raise ValueError


S_, T_, U_ = (1, 2, 3, 0), (1, 2, 0, 3), (0, 2, 3, 1)
STEPS = [(U_, F(1, 2)), (T_, F(1, 3)), (S_, F(1, 2))]


def check_table():
    x, y, z = (1, -1, 0, 0), (0, 1, 1), (1, 0, 0, -1)
    for p, c in STEPS:
        inv = tuple(p.index(i) for i in range(4))
        x = primitive([x[b] + c * sgn(p) * x[inv[b]] for b in range(4)])
        new = [F(v) for v in y]
        for k, ((a, b), (e, d)) in enumerate(PAIRS):
            j, s = pair_index(p[a], p[b], p[e], p[d])
            new[j] += c * s * y[k]
        y = primitive(new)
        m = sp.Matrix(4, 4, lambda i, j: int(i == j) + sp.Rational(c.numerator, c.denominator) * int(j == p[i]))
        z = primitive([F(int(v.p), int(v.q)) for v in m.LUsolve(sp.Matrix(z))])
        print("  ", x, y, z)
    assert x == f and y in (delta, tuple(-v for v in delta)) and z == ell


def sub(s, anti):
    return {p: F(sgn(p) if anti else 1) for p in PERMS if all(p[i] == i for i in range(4) if i not in s)}


def scale(c, a):
    return {k: c * v for k, v in a.items()}


def build_pi():
    e31 = scale(F(1, 8), alg(sub({0, 1, 2}, 0), sub({0, 3}, 1)))
    e22 = scale(F(1, 12), alg(alg(sub({0, 1}, 0), sub({2, 3}, 0)), alg(sub({0, 2}, 1), sub({1, 3}, 1))))
    e211 = scale(F(1, 8), alg(sub({0, 1}, 0), sub({0, 2, 3}, 1)))
    g, gi = ONE, ONE
    for p, c in STEPS:
        fac = add((1, ONE), (c, {p: F(1)}))
        q, k = p, 1
        while q != (0, 1, 2, 3):
            q, k = mul(q, p), k + 1
        inv, q = {}, (0, 1, 2, 3)
        for j in range(k):
            inv[q] = (-c) ** j / (1 - (-c) ** k)
            q = mul(q, p)
        assert alg(inv, fac) == ONE
        g, gi = alg(fac, g), alg(gi, inv)
    assert alg(g, gi) == ONE
    conj = lambda e: alg(alg(g, e), gi)
    pi = add((1, Z["4"]), (1, Z["31"]), (-1, conj(e31)), (1, conj(e22)), (1, conj(e211)))
    assert alg(pi, pi) == pi
    den = 1
    for v in pi.values():
        den = lcm(den, v.denominator)
    assert den == 30240
    assert sum(c * 3 ** len(cycles(p)) for p, c in pi.items()) == 54
    return pi


def check_space(pi):
    for x in WORDS:
        v = act(pi, {x: F(1)})
        fv = read_F(v)
        assert all(f[b] * fv[a][i] == f[a] * fv[b][i] for a, b in combinations(range(4), 2) for i in range(3))
        dv = [read_D(v, pr) for pr in PAIRS]
        assert all(delta[b] * dv[a][i][j] == delta[a] * dv[b][i][j]
                   for a, b in combinations(range(3), 2) for i in range(3) for j in range(3))
        # Pi は同じ回転と可換なので、U = I の場合だけで条件 (c) が従う
        assert sum(ell[p] * v.get(tuple(int(i == p) for i in range(4)), 0) for p in range(4)) == 0
        # 読み取りは決まった型だけを見る
        for k in ("4", "31", "22"):
            assert not any(any(r) for r in read_F(act(Z[k], {x: F(1)})))
        for k in ("4", "31", "211"):
            assert not any(any(r) for pr in PAIRS for r in read_D(act(Z[k], {x: F(1)}), pr))


def check_13():
    out = []
    for a in range(4):
        for p, q, r in permutations([i for i in range(4) if i != a]):
            if sgn((a, p, q, r)) < 0:
                continue
            w1, w2 = [0] * 4, [0] * 4
            w1[q], w1[r], w2[q], w2[r] = 1, 2, 2, 1
            fv = read_F({tuple(w1): F(1), tuple(w2): F(-1)})
            assert [fv[b][0] for b in (a, p, q, r)] == [2, -2, 0, 0]
            area = ell[p] * (f[q] - f[r]) + ell[q] * (f[r] - f[p]) + ell[r] * (f[p] - f[q])
        out.append(area)
    assert out == [839, 1315, -1313, -841] and all(f)
    print("   三角形の面積（2 倍）:", out)


def check_22():
    A, B = sp.Matrix(3, 3, sp.symbols("a:9")), sp.Matrix(3, 3, sp.symbols("b:9"))
    k = sp.Matrix([sum(eps(i, j, l) * A[j, l] for j in range(3) for l in range(3)) for i in range(3)])
    kp = sp.Matrix([sum(eps(i, j, l) * B[j, l] for j in range(3) for l in range(3)) for i in range(3)])
    v = {x: A[x[0], x[1]] * B[x[2], x[3]] for x in WORDS}
    zero = lambda m: m.applyfunc(sp.expand) == sp.zeros(*m.shape)
    fv = [sp.Matrix(r) for r in sym_F(v)]
    for got, want in zip(fv, (A * kp, -A.T * kp, B * k, -B.T * k)):
        assert zero(got - want)
    assert zero(fv[0] + fv[1] - kp.cross(k))
    S, Sp = (A + A.T) / 2, (B + B.T) / 2
    H = (k * kp.T + kp * k.T) / 2
    C = sp.Matrix(3, 3, lambda s, u: sum(eps(s, i, a) * eps(u, j, b) * S[i, j] * Sp[a, b]
                                         for i, a in permutations(range(3), 2) for j, b in permutations(range(3), 2)))
    D = [sym_D(v, pr) for pr in PAIRS]
    assert zero(D[0] - H) and zero(D[1] - C - H / 2) and zero(D[2] - C + H / 2)
    z = [sp.Matrix(sp.symbols(f"z{i}_:3")) for i in range(4)]
    s1, s2 = sp.symbols("s:6"), sp.symbols("t:6")
    sym = lambda s: sp.Matrix([[s[0], s[1], s[2]], [s[1], s[3], s[4]], [s[2], s[4], s[5]]])
    X, Y = sym(s1), sym(s2)
    CC = sp.Matrix(3, 3, lambda s, u: sum(eps(s, i, a) * eps(u, j, b) * X[i, j] * Y[a, b]
                                          for i, a in permutations(range(3), 2) for j, b in permutations(range(3), 2)))
    d = lambda p, M, q: (p.T * M * q)[0]
    lhs = d(z[0].cross(z[1]), CC, z[2].cross(z[3]))
    rhs = (d(z[0], X, z[2]) * d(z[1], Y, z[3]) - d(z[0], X, z[3]) * d(z[1], Y, z[2])
           - d(z[1], X, z[2]) * d(z[0], Y, z[3]) + d(z[1], X, z[3]) * d(z[0], Y, z[2]))
    assert sp.expand(lhs - rhs) == 0
    res = []
    for o in ((0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2)):
        assert sgn(o) == 1
        g = [f[i] for i in o]
        e = []
        for q in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
            j, s = pair_index(*(o[i] for i in q))
            e.append(s * delta[j])
        h = g[0] + g[1]
        assert h and g[0] - g[1] and e[0]
        res.append(F(e[1] + e[2], e[0]) * h * h - (g[0] - g[1]) * (g[2] - g[3]))
    assert res == [336, F(-1456, 5), -112]
    print("   4*kappa:", [str(x) for x in res])


def sym_F(v):
    r = [[0] * 3 for _ in range(4)]
    for x, c in v.items():
        for a in range(4):
            r[a][x[a]] += (-1) ** a * eps(*(x[i] for i in range(4) if i != a)) * c
    return r


def sym_D(v, pr):
    (a, b), (c, d) = pr
    m = sp.zeros(3)
    for x, co in v.items():
        for s in range(3):
            for t in range(3):
                w = eps(s, x[a], x[b]) * eps(t, x[c], x[d]) + eps(t, x[a], x[b]) * eps(s, x[c], x[d])
                if w:
                    m[s, t] += sp.Rational(w, 2) * co
    return m


def check_mu(pi):
    c = json.loads((pathlib.Path(__file__).parent / "sigma_exact_counterexample_compact.json").read_text())["c_r"]
    c = [F(x) for x in (c.values() if isinstance(c, dict) else c)]
    mu, k, seen = {}, 0, set()
    for p in PERMS:
        q = tuple(p.index(i) for i in range(4))
        if p in seen:
            continue
        seen |= {p, q}
        if p == q:
            mu[p] = mu.get(p, 0) + c[k]
            k += 1
        else:
            mu[p] = mu.get(p, 0) + c[k] / 2
            mu[q] = mu.get(q, 0) + c[k] / 2
            assert c[k + 1] == 0
            k += 2
    assert k == 24
    tr = lambda a: sum(x * 3 ** len(cycles(p)) for p, x in a.items())
    # d=3 では符号つきの和が 0 になる。その成分を除いて (I-Pi) mu = 0 を確かめる
    r = add((1, mu), (-1, alg(pi, mu)))
    t = r.get((0, 1, 2, 3), 0)
    assert all(r.get(p, 0) == t * sgn(p) for p in PERMS)
    mu2 = alg(mu, mu)
    w = {k: tr(alg(Z[k], mu)) for k in Z}
    assert list(w.values()) == [F(1489004487, 2285032960), F(717000577, 2285032960),
                                F(196134549, 5712582400), F(1435191, 5712582400)] and sum(w.values()) == 1
    e1 = {k: w[k] / DIM[k] for k in w}
    e2 = {k: (e1[k] ** 2 - tr(alg(Z[k], mu2)) / DIM[k]) / 2 for k in w}
    assert e2["31"] == F(346978404840667, 5874047581822156800) and not (e2["4"] or e2["22"] or e2["211"])
    ps = []
    for i, j in combinations(range(4), 2):
        t = list(range(4))
        t[i], t[j] = j, i
        ps.append((1 - tr(alg({tuple(t): F(1)}, mu))) / 2)
    assert all(0 < p < F(1, 2) for p in ps)
    print("   p_ij:", [round(float(p), 3) for p in ps])


def main():
    print("1. 三段階の表"); check_table()
    pi = build_pi()
    check_space(pi); print("2. V = ran Pi（次元 54）  OK")
    print("3. 1|3"); check_13()
    print("4. 2|2"); check_22()
    print("5. mu_*"); check_mu(pi)
    print("ALL OK")


if __name__ == "__main__":
    main()
