"""三つの qutrit で、Young 重みを固定したまま GME が始まる点 p=5/6（prop:three-qutrits）を確かめる。

sqrt(-3) を記号で扱い、近似値は使わない。p は文字のまま計算する。
"""
from itertools import permutations, product

import sympy as s

if not __debug__:
    raise SystemExit("-O を付けずに実行してください。")
R = s.Rational
p, x = s.symbols("p x", real=True)
z = (-1 + s.sqrt(3) * s.I) / 2
words = list(product(range(3), repeat=3))
at = {w: i for i, w in enumerate(words)}


def mat(f):
    """語 w を語 f(w) に移す行列。"""
    return s.SparseMatrix(27, 27, {(at[f(w)], i): 1 for i, w in enumerate(words)})


def simp(M):
    return M.applyfunc(lambda v: s.expand(v))


one = s.SparseMatrix(s.eye(27))
T = mat(lambda w: (w[2], w[0], w[1]))
F12, F13, F23 = (mat(lambda w: (w[1], w[0], w[2])), mat(lambda w: (w[2], w[1], w[0])),
                 mat(lambda w: (w[0], w[2], w[1])))
F = F12 + F13 + F23
S, A = (one + T + T.T + F) / 6, (one + T + T.T - F) / 6
Jp, Jm = (one + z * T + s.conjugate(z) * T.T) / 3, (one + s.conjugate(z) * T + z * T.T) / 3
proj = [S, A, Jp, Jm]
for i, P in enumerate(proj):
    for j, K in enumerate(proj):
        assert simp(P * K - (P if i == j else 0 * P)) == s.zeros(27)
assert [s.expand(P.trace()) for P in proj] == [10, 1, 8, 8]

weight = [R(24, 40), R(2, 40), (7 + 6 * p) / 40, (7 - 6 * p) / 40]
rho = simp(sum((w * P / t for w, P, t in zip(weight, proj, [10, 1, 8, 8])), 0 * one))
assert s.expand(rho.trace()) == 1 and s.expand(weight[2] + weight[3]) == R(7, 20)

# (1) witness W = J_- - A。第一粒子を |0> にした 9 次の行列。
W = Jm - A
assert s.expand((W * rho).trace()) == (5 - 6 * p) / 40
assert simp(T * W * T.T - W) == s.zeros(27)
C = simp(6 * W[:9, :9])
pair = list(product(range(3), repeat=2))
for i, (a, b) in enumerate(pair):
    for j, (c, d) in enumerate(pair):
        if (0 in (a, b)) and (a, b) != (0, 0):
            i0 = a + b
            want = {(a, b): 2, (b, a): s.expand(2 * (s.conjugate(z) if a == 0 else z))}.get((c, d), 0)
        elif (a, b) == (0, 0):
            want = 0
        else:
            want = ((a, b) == (c, d)) + ((a, b) == (d, c))
        assert s.expand(C[i, j] - want) == 0
print("witness: 三種類のブロックが本文の形に一致する。Tr(W rho) = (5-6p)/40")

# (2) 部分転置。
def pt(M, k):
    D = {}
    for i, a in enumerate(words):
        for j, b in enumerate(words):
            u = a[:k] + (b[k],) + a[k + 1:]
            v = b[:k] + (a[k],) + b[k + 1:]
            D[i, j] = M[at[u], at[v]]
    return s.SparseMatrix(27, 27, D)


al, be = R(79, 2400), R(4, 2400)
ga = (R(53, 2) + 15 * s.sqrt(3) * s.I * p) / 2400
assert simp(rho - (al * one + be * F + ga * T + s.conjugate(ga) * T.T)) == s.zeros(27)
X12, X13 = pt(F12, 0), pt(F13, 0)
L = pt(rho, 0)
assert simp(L - (al * one + be * F23 + be * (X12 + X13) + ga * X12 * F23 + s.conjugate(ga) * X13 * F23)) == s.zeros(27)
phi = s.SparseMatrix(27, 3, {(at[i, i, k], k): 1 for i in range(3) for k in range(3)})
psi = F23 * phi
M = s.Matrix([[al + 3 * be + ga, 2 * be + 3 * ga],
              [2 * be + 3 * s.conjugate(ga), al + 3 * be + s.conjugate(ga)]])
assert simp(L * phi - phi * M[0, 0] - psi * M[1, 0]) == s.zeros(27, 3)
assert simp(L * psi - phi * M[0, 1] - psi * M[1, 1]) == s.zeros(27, 3)
assert s.expand(M.trace()) == R(47, 480) and s.expand(M.det() - (41 - 36 * p**2) / 38400) == 0
span = phi.row_join(psi)
assert span.rank() == 6
null = s.Matrix.hstack(*s.Matrix(span.T).nullspace())
assert null.shape[1] == 21
sym, anti = (s.eye(27) + F23) * null, (s.eye(27) - F23) * null
assert sym.rank() == 15 and anti.rank() == 6
assert simp(L * sym - R(83, 2400) * sym) == s.zeros(27, 21)
assert simp(L * anti - R(1, 32) * anti) == s.zeros(27, 21)
for k in (1, 2):  # 巡回の入れ替えで、三つの部分転置は同じ固有値をもつ
    G = T ** k
    assert simp(pt(rho, k) - G * L * G.T) == s.zeros(27)
print("部分転置: 1/32 が 6 個, 83/2400 が 15 個, 残り 6 個は和 47/480, 積 (41-36p^2)/38400")

# (3) 積状態の混合。
def weights(v):
    v = s.Matrix(v)
    assert s.simplify((v.H * v)[0]) == 1
    return s.Matrix([s.simplify((v.H * P * v)[0]) for P in proj])


e = [s.Matrix([int(i == j) for i in range(3)]) for j in range(3)]
kron = lambda *v: s.kronecker_product(*v)
a1, a2 = (-e[0] + s.sqrt(3) * e[1]) / 2, (-e[0] - s.sqrt(3) * e[1]) / 2
v012, v000, star = weights(kron(e[0], e[1], e[2])), weights(kron(*[e[0]] * 3)), weights(kron(e[0], a1, a2))
assert list(v012) == [R(1, 6), R(1, 6), R(1, 3), R(1, 3)] and list(star) == [R(1, 4), 0, R(3, 8), R(3, 8)]
assert list(R(3, 10) * v012 + R(1, 2) * v000 + R(1, 5) * star) == [w.subs(p, 0) for w in weight]
bell = weights((kron(e[0], e[1], e[2]) - kron(e[0], e[2], e[1])) / s.sqrt(2))
phase = weights((kron(e[0], e[1], e[0]) - z**2 * kron(e[0], e[0], e[1])) / s.sqrt(2))
print("biseparable の部品", list(bell), list(phase))
assert list(R(3, 20) * bell + R(1, 2) * phase + R(7, 20) * v000) == [w.subs(p, R(5, 6)) for w in weight]
print("p=0 は完全分離可能な三つの平均、p=5/6 は biseparable な三つの平均の混合に一致する")
print("PASS")
