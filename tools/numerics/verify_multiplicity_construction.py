"""重複度のある場合の反例の直接の作り方（prop:direct-counterexample）を有理数で確かめる。

1. 図形 mu ごとに、二つの自由な区間を選ぶすべての組について、四つの多項式の関係、
   四つの端での値、積状態の重みとの対応、足し合わせた行列 S が正であることを調べる。
2. n=5, d=3, mu=[3,1] の例を 243 次の行列で組み立て、状態と 1|2345 の部分転置が
   半正定値であることを消去法で確かめる。右側の重複度空間は [3,1] の三次元の表現である。
3. 四つの qutrit の例に雑音を入れたときの二つの境界を確かめる。
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import lcm, prod

import sympy as s

if not __debug__:
    raise SystemExit("-O を付けずに実行してください。")


def setup(mu):
    l = [v - i for i, v in enumerate(mu, 1)]
    delta = [prod(a - b for b in l if b != a) for a in l]
    ends = [(l[j + 1], l[j] - 1) for j in range(len(l) - 1)]
    return l, delta, ends, [j for j, (lo, hi) in enumerate(ends) if lo < hi]


def square(ends, lower, upper):
    """四隅の係数と根。添字 (0,0),(1,0),(0,1),(1,1)。"""
    (a, A), (b, B) = ends[lower], ends[upper]
    assert a < A < b < B
    return {(0, 0): (B - A, a, b), (1, 0): (B - a, A, b),
            (0, 1): (b - A, a, B), (1, 1): (b - a, A, B)}, (a, A, b, B)


def Y(c, x):
    return c[0] * (x - c[1]) * (x - c[2])


def scalar_checks(mu):
    l, delta, ends, free = setup(mu)
    count = 0
    for upper, lower in combinations(free, 2):
        corner, (a, A, b, B) = square(ends, lower, upper)
        for x in range(-9, 10):
            assert Y(corner[0, 0], x) + Y(corner[1, 1], x) == Y(corner[1, 0], x) + Y(corner[0, 1], x)
        # Z(a), -Z(A), -Z(b), Z(B) は E, I-E, F, I-F の正の倍数。
        y = lambda ij, x: Y(corner[ij], x)
        assert y((0, 0), a) == y((0, 1), a) == 0 < y((1, 0), a) == y((1, 1), a)
        assert y((1, 0), A) == y((1, 1), A) == 0 > y((0, 0), A) == y((0, 1), A)
        assert y((0, 0), b) == y((1, 0), b) == 0 > y((0, 1), b) == y((1, 1), b)
        assert y((0, 1), B) == y((1, 1), B) == 0 < y((0, 0), B) == y((1, 0), B)
        coeff = s.Matrix([[c[0], -c[0] * (c[1] + c[2]), c[0] * c[1] * c[2]]
                          for c in (corner[0, 0], corner[1, 0], corner[0, 1])])
        assert coeff.det() != 0
        rest = [j for j in range(len(ends)) if j not in (upper, lower)]
        for roots in product(*[sorted(set(ends[j])) for j in rest]):
            H = lambda x: prod(x - r for r in roots)
            for c in corner.values():
                p = [Q(H(x) * Y(c, x), d) for x, d in zip(l, delta)]
                pt = [Q(H(x - 1) * Y(c, x - 1), d) for x, d in zip(l, delta)]
                assert min(p) >= 0 and min(pt) >= 0 and sum(p) == sum(pt) == c[0] > 0
            count += 1
    return len(free), count


for mu in [(2, 1, 0), (3, 1, 0), (5, 2, 0), (2, 1, 1, 0), (4, 3, 2, 0), (3, 3, 1, 0), (8, 6, 4, 2, 1, 0)]:
    print("mu", mu, "(段差, 調べた四角形の数)", scalar_checks(mu))


# ---- 2. n=5 の例 ----------------------------------------------------------
def mult(p, q):
    return tuple(p[i] for i in q)


def cyc(p):
    seen, out = set(), []
    for i in range(len(p)):
        if i not in seen:
            n = 0
            while i not in seen:
                seen.add(i); i = p[i]; n += 1
            out.append(n)
    return tuple(sorted(out, reverse=True))


def character(lam, p):
    """Frobenius の公式（三変数）。"""
    lam = tuple(lam) + (0,) * (3 - len(lam))
    poly = {(0, 0, 0): 1}
    def times(f, g):
        h = defaultdict(int)
        for a, x in f.items():
            for b, y in g.items():
                h[tuple(i + j for i, j in zip(a, b))] += x * y
        return h
    e = lambda i, k=1: tuple(k if j == i else 0 for j in range(3))
    for i, j in combinations(range(3), 2):
        poly = times(poly, {e(i): 1, e(j): -1})
    for k in cyc(p):
        poly = times(poly, {e(i, k): 1 for i in range(3)})
    return poly.get(tuple(v + r for v, r in zip(lam, (2, 1, 0))), 0)


def algebra(f, g):
    h = defaultdict(Q)
    for p, x in f.items():
        for q, y in g.items():
            h[mult(p, q)] += x * y
    return {p: x for p, x in h.items() if x}


def combine(*terms):
    h = defaultdict(Q)
    for c, f in terms:
        for p, x in f.items():
            h[p] += Q(c) * x
    return {p: x for p, x in h.items() if x}


def psd_rank(M):
    """対称な有理行列を割り算なしで消去する。負の対角、または 0 の対角に 0 でない行があれば失敗。"""
    den = lcm(*[v.denominator for r in M for v in r])
    M = [[int(v * den) for v in r] for r in M]
    n, used, last, rank = len(M), set(), 1, 0
    while True:
        k = next((i for i in range(n) if i not in used and M[i][i]), None)
        live = [i for i in range(n) if i not in used]
        assert all(M[i][i] >= 0 for i in live)
        if k is None:
            assert not any(M[i][j] for i in live for j in live)
            return rank
        piv = M[k][k]
        for i in live:
            if i != k:
                f = M[i][k]
                for j in live:
                    if j != k:
                        v, r = divmod(piv * M[i][j] - f * M[k][j], last)
                        assert r == 0
                        M[i][j] = v
        used.add(k); last = piv; rank += 1


def blocks(f, n, cut):
    """群環の元を (C^3)^{⊗n} に作用させ、部分転置のあと閉じたブロックごとに調べる。"""
    words = list(product(range(3), repeat=n))
    key = lambda w: tuple(sum((-1 if i in cut else 1) * (v == c) for i, v in enumerate(w)) for c in range(3))
    groups = defaultdict(list)
    for w in words:
        groups[key(w)].append(w)
    entry = defaultdict(Q)
    for p, x in f.items():
        for w in words:
            r = tuple(w[p[i]] for i in range(n))
            a = tuple(w[i] if i in cut else r[i] for i in range(n))
            b = tuple(r[i] if i in cut else w[i] for i in range(n))
            entry[a, b] += x
    assert all(key(a) == key(b) for (a, b), x in entry.items() if x)
    total = 0
    for g in groups.values():
        M = [[entry.get((a, b), Q(0)) for b in g] for a in g]
        assert all(M[i][j] == M[j][i] for i in range(len(g)) for j in range(i))
        total += psd_rank(M)
    return total, sum(entry.get((w, w), Q(0)) for w in words)


def isotype(lam, n, offset=0):
    """offset 番目以降の n - offset 粒子に作用する中心射影。"""
    m = n - offset
    one = tuple(range(m))
    f = character(lam, one)
    fact = prod(range(1, m + 1))
    return {tuple(range(offset)) + tuple(offset + i for i in p): Q(f * character(lam, p), fact)
            for p in permutations(range(m)) if character(lam, p)}


def dim_u3(lam):
    a, b, c = tuple(lam) + (0,) * (3 - len(lam))
    return (a - b + 1) * (a - c + 2) * (b - c + 1) // 2


def example(mu, sE, sF):
    """E, F を右側の隣接互換の固有値 +1 への射影として、状態を群環の中で作る。"""
    n = sum(mu) + 1
    one = tuple(range(n))
    l, delta, ends, free = setup(tuple(mu) + (0,) * (3 - len(mu)))
    corner, _ = square(ends, free[1], free[0])
    e = isotype(mu, n, 1)
    swap = lambda k: tuple(k + 1 if i == k else k if i == k + 1 else i for i in range(n))
    E, F = [algebra(e, {one: Q(1, 2), swap(k): Q(1, 2)}) for k in (sE, sF)]
    for P in (E, F):
        assert algebra(P, P) == P
    assert algebra(E, F) != algebra(F, E)
    rho = {}
    m = character(mu, tuple(range(n - 1)))
    for i, (x, d) in enumerate(zip(l, delta)):
        y = {ij: Y(c, x) for ij, c in corner.items()}
        X = combine((Q(y[0, 0], d), e), (Q(y[1, 0] - y[0, 0], d), E), (Q(y[0, 1] - y[0, 0], d), F))
        lam = [v + (j == i) for j, v in enumerate(tuple(mu) + (0,) * (3 - len(mu)))]
        if sorted(lam, reverse=True) != lam:
            assert not X
            continue
        # D_i は U_mu の側で作用し、重複度空間では恒等。階数は dim U_lam（重複度空間を除く）。
        rho = combine((1, rho), (Q(1, dim_u3(lam)), algebra(isotype([v for v in lam if v], n), X)))
    return n, rho, m


for mu, e, f in [((2, 1), 2, 1), ((3, 1), 1, 2)]:
    n, rho, m = example(mu, e, f)
    (r0, t0), (r1, t1) = blocks(rho, n, ()), blocks(rho, n, (0,))
    assert t0 == t1 > 0
    print(f"n={n}, mu={mu}, m={m}: 状態の階数 {r0}, 部分転置の階数 {r1}, どちらも半正定値。E と F は可換でない。")

# ---- 3. 雑音の境界 --------------------------------------------------------
eta = s.symbols("eta", positive=True)
I = s.eye(2)
P = s.Matrix([[1, 0], [0, 0]])
R = s.Matrix([[1, s.sqrt(3)], [s.sqrt(3), 3]]) / 4
assert P * R * P == P / 4
bloch = lambda M: s.Matrix([2 * M[0, 1], M[0, 0] - M[1, 1]])
n1, n2 = bloch(R), bloch(P)
assert n1.dot(n1) == n2.dot(n2) == 1 and n1.dot(n2) == -s.Rational(1, 2)
bound = 2 / ((n1 + n2).norm() + (n1 - n2).norm())
assert s.simplify(bound - (s.sqrt(3) - 1)) == 0
# 境界での四つの行列を書き、和と半正定値性を確かめる。
g = (n1 + n2).norm() * bound / 2
sig = lambda v: s.Matrix([[v[1], v[0]], [v[0], -v[1]]])
G11, G00 = [(g * I + t * bound * sig(n1 + n2) / 2) / 2 for t in (1, -1)]
G10, G01 = [((1 - g) * I + t * bound * sig(n1 - n2) / 2) / 2 for t in (1, -1)]
E, F = [bound * M + (1 - bound) * I / 2 for M in (R, P)]
zero = s.zeros(2)
assert (G11 + G10 - E).applyfunc(s.simplify) == zero == (G11 + G01 - F).applyfunc(s.simplify)
assert (G00 + G01 + G10 + G11 - I).applyfunc(s.simplify) == zero
for G in (G00, G01, G10, G11):
    assert s.simplify(G.det()) == 0 and G.trace() > 0
print("雑音の境界", s.radsimp(bound))

# ---- 4. I/81 を混ぜたときの境界 ------------------------------------------
lam, S = s.symbols("lambda S", positive=True)
X = [s.Rational(k, 81) for k in (15, 6, 3)]
T = 3 * sum(X) + 6 * X[1] - 4 * X[2]
assert T == s.Rational(32, 27) and 8 * X[2] / T == s.Rational(1, 4) and 12 * X[1] / T == s.Rational(3, 4)
weight = s.Rational(3, 2) * (1 - S) / (s.Rational(3, 2) * (1 - S) + T * S)
assert s.simplify(weight - 81 * (1 - S) / (81 - 17 * S)) == 0
lam0 = 2 * s.sqrt(3) - 1 - s.sqrt(10 - 4 * s.sqrt(3))
s0 = 81 * (1 - lam0) / (81 - 17 * lam0)
assert abs((weight.subs(S, s0) - lam0).evalf(40)) < s.Float("1e-35")
beta = (1 - lam) / 2
gap = (1 - s.sqrt(3) * lam / 2) ** 2 - beta**2 - lam**2 / 4
quad = lam**2 - (4 * s.sqrt(3) - 2) * lam + 3
assert s.expand(4 * gap - quad) == 0
roots = s.solve(quad, lam)
assert any(abs((r - lam0).evalf(40)) < s.Float("1e-35") for r in roots) and max(r.evalf() for r in roots) > 1

# 境界式を使わず、G の三成分を動かして四つの行列の最小固有値を最大にする（浮動小数）。
def margin(l):
    import math
    e = ((1 + l) / 2, 0.0, l)                      # トレースの半分は (1-beta)/2。ベクトルは |0> への射影の向き
    f = ((1 + l) / 2, l * math.sqrt(3) / 2, l / 2)  # 60 度の向き
    low = lambda t, x, y: (t - math.hypot(x, y)) / 2
    def value(g):
        t, x, y = g
        return min(low(t, x, y), low(e[0] - t, e[1] - x, e[2] - y), low(f[0] - t, f[1] - x, f[2] - y),
                   low(2 - e[0] - f[0] + t, x - e[1] - f[1], y - e[2] - f[2]))
    g, step = [0.5, 0.2, 0.3], 0.25
    best = value(g)
    dirs = [v for v in product((-1, 0, 1), repeat=3) if any(v)]
    while step > 1e-9:
        cand = max((value([a + step * b for a, b in zip(g, v)]), v) for v in dirs)
        if cand[0] > best:
            best, g = cand[0], [a + step * b for a, b in zip(g, cand[1])]
        else:
            step /= 2
    return best


edge = float(lam0)
assert margin(edge - 1e-3) > 0 > margin(edge + 1e-3)
print("I/81 の割合の境界", s.N(s0, 6), "(lambda_0 =", s.N(lam0, 6), ")")
print("PASS")
