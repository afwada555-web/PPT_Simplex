#!/usr/bin/env python3
"""errata/errata_zenodo.tex の数値と反例の検証 (numpy のみ)。

有理数演算: 1, 2, 5, 6a, 8 の行列要素。浮動小数: 3, 4, 6b, 7, 9。
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import numpy as np

LAMS = [(4,), (3, 1), (2, 2), (2, 1, 1)]
DIM = [1, 3, 2, 3]                     # f^lambda
CHI = {(1, 1, 1, 1): (1, 3, 2, 3), (2, 1, 1): (1, 1, 0, -1), (2, 2): (1, -1, 2, -1),
       (3, 1): (1, 0, -1, 0), (4,): (1, -1, 0, 1)}
RANK = [15, 45, 12, 9]


def ok(name, cond):
    print(("PASS " if cond else "FAIL ") + name)
    if not cond:
        raise SystemExit(1)


def cycle_type(s):
    seen, out = set(), []
    for i in range(len(s)):
        n = 0
        while i not in seen:
            seen.add(i); i = s[i]; n += 1
        if n:
            out.append(n)
    return tuple(sorted(out, reverse=True))


def perm_op(s, d=3):
    n = len(s)
    U = np.zeros((d**n, d**n))
    for x in product(range(d), repeat=n):
        y = [x[s[i]] for i in range(n)]
        U[int(''.join(map(str, y)), d), int(''.join(map(str, x)), d)] = 1
    return U


def pt(M, d, n, X):
    T = M.reshape([d] * (2 * n))
    ax = list(range(2 * n))
    for i in X:
        ax[i], ax[n + i] = ax[n + i], ax[i]
    return T.transpose(ax).reshape(d**n, d**n)


def ineqs(w):
    a, b, c, _ = w
    f = [-15*c + 4*b + 24*a, 3*c - 2*b + 6*a, 5*c + 2*b + 2*a, 5*c + 2*b + 2*a - 2,
         c + 2*b + a - 1, -c - 4*b - 4*a + 4, -5*c - 4*b - 5*a + 5]
    g = [-b + 9*a, b + a, Q(5, 4)*c + Q(2, 3)*b + Q(1, 2)*a - Q(1, 2), -7*c + 8*b + 2*a - 2,
         -c - b - a + 1, -5*c - 8*b - 10*a + 10]
    return f, g


VERT = [(Q(1, 20), Q(9, 20), Q(1, 5), Q(3, 10)), (Q(7, 115), Q(48, 115), Q(24, 115), Q(36, 115)),
        (Q(1, 14), Q(9, 14), Q(2, 7), Q(0)), (Q(3, 23), Q(12, 23), Q(8, 23), Q(0)),
        (Q(1, 4), Q(3, 4), Q(0), Q(0)), (Q(1), Q(0), Q(0), Q(0))]

P = [np.zeros((81, 81)) for _ in LAMS]
for s in permutations(range(4)):
    U, ch = perm_op(s), CHI[cycle_type(s)]
    for i in range(4):
        P[i] += DIM[i] * ch[i] / 24 * U
ok("0  Young 射影子の階数 15,45,12,9", [round(np.trace(p)) for p in P] == RANK)


def rho(w):
    return sum(float(x) / r * p for x, r, p in zip(w, RANK, P))


# 1. Werner 状態の PPT の境界は w1 = 1/2
good = True
for d in range(2, 10):
    # rho = w0 P+/dim + w1 P-/dim, P± = (1±F)/2, F^T = d|phi+><phi+|
    ev = lambda w1: (1 - w1) / Q(d*(d+1), 2) * Q(1 + d, 2) + w1 / Q(d*(d-1), 2) * Q(1 - d, 2)
    good &= ev(Q(1, 2)) == 0 and ev(Q(1, 2) - Q(1, 99)) > 0 and ev(Q(1, 2) + Q(1, 99)) < 0
ok("1  Werner: 部分転置の phi+ 固有値 = (1-2 w1)/d, 境界 w1=1/2 (d=2..9)", good)
print("     印刷値 d/(d^2-1):", ", ".join(f"d={d}: {Q(d, d*d-1)}" for d in (2, 3, 4)))

# 2. 重心 (1/4,1/4,1/4,1/4)
f, g = ineqs([Q(1, 4)] * 4)
ok("2a 重心: g4 = -5/4 だけが負", g[3] == Q(-5, 4) and min(f + g[:3] + g[4:]) >= 0)
mins = lambda w: [np.linalg.eigvalsh(pt(rho(w), 3, 4, X))[0] for X in ((0,), (0, 1), (0, 2))]
m = mins([.25] * 4)
print("     81x81 の部分転置の最小固有値 (1|234, 12|34, 13|24):", np.round(m, 6))
ok("2b 重心: 1|234 で NPT", m[0] < -1e-6 and min(m[1:]) > -1e-12)

# 3. V2: 全カット PPT, 交換演算子の和の期待値 66/115 < 2/3
swaps = sum(perm_op(tuple(j if k == i else i if k == j else k for k in range(4)))
            for i, j in combinations(range(4), 2))
f, g = ineqs(VERT[1])
ok("3a V2: f1=f4=g4=0, 他は非負, 81x81 でも全カット PPT",
   f[0] == f[3] == g[3] == 0 and min(f + g) >= 0 and min(mins(VERT[1])) > -1e-12)
ok("3b V2: Tr(S rho) = 66/115 < 2/3", abs(np.trace(swaps @ rho(VERT[1])) - 66/115) < 1e-12 and Q(66, 115) < Q(2, 3))
ok("3c Omega_{211} は NPT (PPPT は単体全体より小さい)", min(mins((0, 0, 0, 1))) < -1e-6)

# 4. 固有値の種類の数
w = np.array([.31, .37, .19, .13])
kinds = [len(np.unique(np.round(np.linalg.eigvalsh(pt(rho(w), 3, 4, X)), 10))) for X in ((0, 1), (0,))]
ok(f"4  81 個の固有値の種類: 12|34 で {kinds[0]}, 1|234 で {kinds[1]}", kinds == [7, 6])

# 5. PPPT の体積比 (単体の体積を 1 とする)
V3 = [v[:3] for v in VERT]
det3 = lambda a, b, c: (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
c0 = tuple(sum(v[i] for v in V3) / 6 for i in range(3))
facets = set()
for t in combinations(range(6), 3):
    a, b, c = (V3[i] for i in t)
    s = [det3(sub(b, a), sub(c, a), sub(p, a)) for p in V3]
    if any(s) and (all(x >= 0 for x in s) or all(x <= 0 for x in s)):
        facets.add(frozenset(i for i in range(6) if s[i] == 0))
vol = Q(0)
for F in facets:
    F = sorted(F)
    a = V3[F[0]]
    if len(F) == 3:
        tri = [tuple(F)]
    else:                                  # 四角形: 辺で隣り合わない頂点を対角に選ぶ
        assert len(F) == 4
        nb = [j for j in F[1:] if any(j in G and F[0] in G and G != frozenset(F) for G in facets)]
        far = next(j for j in F[1:] if j not in nb)
        tri = [(F[0], far, j) for j in nb]
    vol += sum(abs(det3(*(sub(V3[i], c0) for i in t))) for t in tri)
rng = np.random.default_rng(0)


def frac(W):
    a, b, c = W[:, 0], W[:, 1], W[:, 2]
    A = np.array([-15*c+4*b+24*a, 3*c-2*b+6*a, 5*c+2*b+2*a-2, c+2*b+a-1, -c-4*b-4*a+4, -5*c-4*b-5*a+5,
                  9*a-b, 1.25*c+2*b/3+.5*a-.5, 8*b-7*c+2*a-2, 10-5*c-8*b-10*a])
    return (A >= 0).all(0).mean()


N = 10**6
u = rng.random((N, 4))
p1, p2 = frac(rng.dirichlet([1] * 4, N)), frac(u / u.sum(1, keepdims=True))
print(f"     体積比 {vol} = {float(vol):.5f}; 一様標本 {p1:.4f}; 一様乱数を和で割った標本 {p2:.4f}")
ok("5  体積比は約 9.2%, 印刷値 7.1% は和で割った標本の値に近い", abs(p1 - float(vol)) < 2e-3 and abs(p2 - .071) < 3e-3)

# 6. 平均した Gram 行列は qutrit の Gram 行列とは限らない / 1/19 の値
G = np.array([[1, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], dtype=int)   # e0,e0,e1,e2
avg = [[Q(0)] * 4 for _ in range(4)]
for h in permutations((0, 2, 3)):
    s = (h[0], 1, h[1], h[2])
    for i in range(4):
        for j in range(4):
            avg[i][j] += Q(int(G[s[i], s[j]]), 6)
r, s_ = avg[0][1], avg[0][2]
detG = -(s_ - 1)**2 * (3*r*r - 2*s_ - 1)
ok(f"6a 平均後の (r,s)=({r},{s_}) で det = {detG} != 0 (階数 4)", detG == Q(2, 3)
   and abs(np.linalg.det(np.array(avg, dtype=float)) - 2/3) < 1e-12)
W = sum(c / 1 * p for c, p in zip((1/19, -1, 1, 1), P))
T4 = W.reshape([3] * 8)
best = -9
for _ in range(60):                        # 一つずつ最適化する反復
    v = [x / np.linalg.norm(x) for x in rng.normal(size=(4, 3)) + 1j * rng.normal(size=(4, 3))]
    for _ in range(150):
        for k in range(4):
            o = [i for i in range(4) if i != k]
            t = T4.transpose(o + [k] + [4 + i for i in o] + [4 + k])
            M = np.einsum('abcxdefy,a,b,c,d,e,f->xy', t, *[v[i].conj() for i in o], *[v[i] for i in o], optimize=True)
            e, z = np.linalg.eigh(M)
            v[k] = z[:, -1]
    best = max(best, e[-1])
l2 = sum(c * x for c, x in zip((Q(1, 19), -1, 1, 1), VERT[1]))
print(f"     積状態での最大値 {best:.10f} (1/19 = {1/19:.10f}), V2 での値 {l2}")
ok("6b 1/19 は数値的に一致し, V2 はそれを超える", abs(best - 1/19) < 1e-8 and l2 > Q(1, 19))

# 7. 部分転置は積を逆順にしない。S_2 不変な状態でも rho^T と F^T は可換でない
F2 = np.array([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])
r0 = np.diag([1, 0, 0, 0])
A, B = pt(r0, 2, 2, (0,)), pt(F2, 2, 2, (0,))
ok("7a |00><00| は S_2 不変, しかし [rho^T, F^T] != 0", (F2 @ r0 == r0 @ F2).all() and (A @ B != B @ A).any())
ok("7b (F F)^T != F^T F^T", (pt(F2 @ F2, 2, 2, (0,)) != B @ B).any())
R = rng.normal(size=(81, 81)); R = R @ R.T
R = sum(perm_op(s) @ R @ perm_op(s).T for s in permutations(range(4))) / 24
RT = pt(R, 3, 4, (0, 1))
com = lambda s: np.abs(RT @ pt(perm_op(s), 3, 4, (0, 1)) - pt(perm_op(s), 3, 4, (0, 1)) @ RT).max()
ok("7c S_4 不変な乱数状態: K の元とは可換, カットをまたぐ交換とは非可換",
   com((1, 0, 2, 3)) < 1e-8 and com((0, 1, 3, 2)) < 1e-8 and com((0, 2, 1, 3)) > 1e-3)
# U^{(x)n} 不変な rho では rho^T が mixed 作用 conj(U)^p (x) U^q と可換
O = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))[0]
mix = np.kron(np.kron(O.conj(), O.conj()), np.kron(O, O))
Z = pt(sum(rng.normal() * perm_op(s) for s in permutations(range(4))), 3, 4, (0, 1))
ok("7d U^{(x)4} 不変な作用素の部分転置は mixed 作用と可換", np.abs(mix @ Z - Z @ mix).max() < 1e-10)

# 8. n=2, d=2 (重複度はすべて 1) でも S_2 不変状態の PPT 条件は 2 次式
def state(a, b, c, z):
    return np.array([[a, 0, 0, z], [0, c, 0, 0], [0, 0, c, 0], [np.conj(z), 0, 0, b]])


good = True
for th in np.linspace(0, 2 * np.pi, 13):
    for rad, sign in ((.199, 1), (.201, -1)):
        S = state(.3, .3, .2, rad * np.exp(1j * th))
        good &= np.abs(F2 @ S - S @ F2).max() < 1e-15 and np.linalg.eigvalsh(S)[0] > 0
        good &= np.sign(np.linalg.eigvalsh(pt(S, 2, 2, (0,)))[0]) == sign
ok("8  2 量子ビットの族: PPT <=> |z| <= c (円板)", good)

# 9. 訂正後のブロックの大きさ (p=q=3, d=3)
dims = {(3,): (1, 10), (2, 1): (2, 8), (1, 1, 1): (1, 1)}          # f^alpha, dim W_alpha
tot = sum(dims[a][0] * dims[b][0] * dims[a][1] * dims[b][1] for a in dims for b in dims)
ok("9a S_3 x S_3 の分解: 次元の和 = 729", tot == 3**6)
print("     ブロックの大きさ dim W_alpha * dim W_beta:", sorted({dims[a][1]*dims[b][1] for a in dims for b in dims}))


def su3(p, q):                              # 最高重み (p,q) の既約指標の重み多重度
    from collections import Counter
    h = lambda k: Counter((a, b, k-a-b) for a in range(k+1) for b in range(k+1-a))
    def mul(x, y, sg):
        out = Counter()
        for u_, m_ in x.items():
            for v_, n_ in y.items():
                out[(u_[0]+sg*v_[0], u_[1]+sg*v_[1], u_[2]+sg*v_[2])] += m_ * n_
        return out
    c = mul(h(p), h(q), -1)
    if p and q:
        c.subtract(mul(h(p-1), h(q-1), -1))
    return c


def mult(chi, hw):                          # Weyl の分子を掛けて最高重みの係数を読む
    tot = 0
    for s in permutations(range(3)):
        sg = round(np.linalg.det(np.eye(3)[list(s)]))
        rho_ = (2, 1, 0)
        tot += sg * chi.get(tuple(hw[i] + rho_[i] - rho_[s[i]] for i in range(3)), 0)
    return tot


from collections import Counter
ad, prod_ = su3(1, 1), Counter()
for u_, m_ in ad.items():
    for v_, n_ in ad.items():
        prod_[tuple(x + y for x, y in zip(u_, v_))] += m_ * n_
ok("9b W_{21} (x) conj(W_{21}) は随伴表現を 2 重に含む (d=3)", mult(prod_, (1, 0, -1)) == 2 and mult(prod_, (0, 0, 0)) == 1)
fund = Counter({(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1})
chi6 = Counter({(0, 0, 0): 1})
for sg in (1, 1, 1, -1, -1, -1):
    new = Counter()
    for u_, m_ in chi6.items():
        for v_ in fund:
            new[tuple(x + sg * y for x, y in zip(u_, v_))] += m_
    chi6 = new
HW = [((3, 0, -3), 64), ((3, -1, -2), 35), ((2, 1, -3), 35), ((2, 0, -2), 27), ((2, -1, -1), 10),
      ((1, 1, -2), 10), ((1, 0, -1), 8), ((0, 0, 0), 1)]
dd = [mult(chi6, h) for h, _ in HW]
ok(f"9c dim Delta_b = {dd}, sum dim Delta_b dim W_b = 729", sum(x * k for x, (_, k) in zip(dd, HW)) == 729)

# 10. B9: 13|24 は 12|34 とユニタリ共役で、f3 と f4 の固有空間は 27 次元と 1 次元
w = (.09, .37, .49, .05)
R = perm_op((0, 2, 1, 3))
A, B = pt(rho(w), 3, 4, (0, 1)), pt(rho(w), 3, 4, (0, 2))
ev = np.linalg.eigvalsh(B)
f = [float(x) for x in ineqs(w)[0]]
ok("10a rho^{T13} = U(23) rho^{T12} U(23)^T", np.allclose(R @ A @ R.T, B))
ok("10b f3/180 の重複度 27, f4/18 の重複度 1",
   (np.isclose(ev, f[2] / 180).sum(), np.isclose(ev, f[3] / 18).sum()) == (27, 1))

# 11. B11: (U rho U^+)^{T_X} = U rho^{T_X} U^+ は pi が X を保たないとき成り立たない
v = np.array([1, 1j]) / np.sqrt(2)
r2 = np.kron(np.outer(v, v.conj()), np.diag([1., 0.]))
F2 = perm_op((1, 0), 2)
lhs = pt(F2 @ r2 @ F2.T, 2, 2, (0,))
ok("11  反例: X の転置では不成立, pi(X) の転置では成立",
   not np.allclose(lhs, F2 @ pt(r2, 2, 2, (0,)) @ F2.T)
   and np.allclose(pt(F2 @ r2 @ F2.T, 2, 2, (1,)), F2 @ pt(r2, 2, 2, (0,)) @ F2.T))

# 12. B12-B15 (v13)
v2 = [x / 115 for x in (7, 48, 24, 36)]
S = sum(perm_op(tuple(j if k == i else i if k == j else k for k in range(4))) for i in range(4) for j in range(i))
ok("12a B12: Tr(S rho(V2)) = 6w4+2w31-2w211 = 66/115",
   np.isclose(np.trace(S @ rho(v2)), 66 / 115) and np.isclose(6 * v2[0] + 2 * v2[1] - 2 * v2[3], 66 / 115))
e = np.zeros((81, 81)); e[1, 1] = 1        # |0001><0001|
ok("12b B13: |0001><0001| は rho(V5) と異なる", not np.allclose(e, rho((.25, .75, 0, 0))))
z = np.exp(1j * np.array([.3, .5, -.1, -.7]))
ok("12c B14: 積が 1 のスカラーの組は恒等作用素に移る", np.isclose(z.prod(), 1) and not np.allclose(z, 1))
P4 = list(permutations(range(4)))
sg = {p: round(np.linalg.det(np.eye(4)[list(p)])) for p in P4}
ok("12d B15: sum sgn(pi) U_pi = 0 で、pi と逆元の符号は等しい",
   not sum(sg[p] * perm_op(p) for p in P4).any()
   and all(sg[p] == sg[tuple(p.index(i) for i in range(4))] for p in P4))
print("すべて一致")
