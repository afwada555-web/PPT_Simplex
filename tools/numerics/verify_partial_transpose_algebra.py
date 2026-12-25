"""部分転置と walled-Brauer 代数に関する TeX の記述の検証（numpy のみ、数秒）。

対象: sections/wb/block_a_foundations.tex (lem:mixed-symmetry, rem:pt-not-antihom),
      sections/algebra.tex, sections/wb/block_b_center_polytope.tex (thm:delta-into-delta-B),
      sections/sigma/verdict.tex (thm:sigma-bisep-lower-bound),
      textbook/chapters/04_ppt_lmi.tex, 09_conjecture.tex。
"""
from fractions import Fraction as Q
from functools import reduce
from itertools import permutations
import sys

import numpy as np

D, N = 3, 4
S4 = list(permutations(range(N)))
FAILED = []


def check(name, ok):
    print(("PASS" if ok else "FAIL"), name)
    if not ok:
        FAILED.append(name)


def kron(*a):
    return reduce(np.kron, a)


def perm_op(s, d=D, n=N):
    """粒子 i を位置 s[i] へ移す置換行列。"""
    idx = np.arange(d**n).reshape((d,) * n)
    inv = np.argsort(s)
    U = np.zeros((d**n, d**n))
    U[np.arange(d**n), idx.transpose(inv).ravel().argsort()] = 1
    return U


def pt(M, X, d=D, n=N):
    T = M.reshape((d,) * (2 * n))
    ax = list(range(2 * n))
    for i in X:
        ax[i], ax[n + i] = ax[n + i], ax[i]
    return T.transpose(ax).reshape(d**n, d**n)


def cycle_type(s):
    seen, out = set(), []
    for i in range(len(s)):
        c, j = 0, i
        while j not in seen:
            seen.add(j)
            j = s[j]
            c += 1
        if c:
            out.append(c)
    return tuple(sorted(out, reverse=True))


CHI = {  # 共役類 (1^4),(2,1,1),(2,2),(3,1),(4)
    "4": (1, {(1, 1, 1, 1): 1, (2, 1, 1): 1, (2, 2): 1, (3, 1): 1, (4,): 1}),
    "31": (3, {(1, 1, 1, 1): 3, (2, 1, 1): 1, (2, 2): -1, (3, 1): 0, (4,): -1}),
    "22": (2, {(1, 1, 1, 1): 2, (2, 1, 1): 0, (2, 2): 2, (3, 1): -1, (4,): 0}),
    "211": (3, {(1, 1, 1, 1): 3, (2, 1, 1): -1, (2, 2): -1, (3, 1): 0, (4,): 1}),
}
U = {s: perm_op(s) for s in S4}
P = {k: f / 24 * sum(c[cycle_type(s)] * U[s] for s in S4) for k, (f, c) in CHI.items()}
OM = {k: p / np.trace(p) for k, p in P.items()}
close = lambda a, b: np.abs(a - b).max() < 1e-9
comm = lambda a, b: close(a @ b, b @ a)
rank = lambda ms: np.linalg.matrix_rank(np.array([m.ravel() for m in ms]), tol=1e-8)


def generated_dim(gens):
    basis = [np.eye(len(gens[0]))] + gens
    r = rank(basis)
    while True:
        new = [a @ b for a in basis for b in gens]
        A = np.array([m.ravel() / max(1, np.linalg.norm(m)) for m in basis + new])
        _, sv, vh = np.linalg.svd(A, full_matrices=False)
        r2 = int((sv > 1e-8).sum())
        if r2 == r:
            return r
        r, basis = r2, [v.reshape(gens[0].shape) for v in vh[:r2]]


check("Tr P = 15,45,12,9", [round(np.trace(P[k])) for k in P] == [15, 45, 12, 9])
rng = np.random.default_rng(0)
g = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))[0]
X12, X1 = (0, 1), (0,)

# lem:mixed-symmetry と局所規則
A, B, M = kron(g, g), kron(g, g), rng.normal(size=(81, 81))
I9 = np.eye(9)
check("局所規則 ((A⊗B)M)^T = (1⊗B)M^T(A^t⊗1)",
      close(pt(kron(A, B) @ M, X12), kron(I9, B) @ pt(M, X12) @ kron(A.T, I9)))
check("局所規則 (M(A⊗B))^T = (A^t⊗1)M^T(1⊗B)",
      close(pt(M @ kron(A, B), X12), kron(A.T, I9) @ pt(M, X12) @ kron(I9, B)))
g4 = kron(g, g, g, g)
for X in (X12, X1):
    mix = kron(*[g.conj() if i in X else g for i in range(4)])
    check(f"U_pi^T_X は混合作用と可換 X={X}", all(comm(pt(U[s], X), mix) for s in S4))
check("U_(13)^T12 は U^{⊗4} と可換でない", not comm(pt(U[(2, 1, 0, 3)], X12), g4))
F = perm_op((1, 0), 2, 2)
M0 = np.diag([1.0, 0, 0, 0])
check("反例: (MF)^T1 ≠ F^T1 M^T1",
      not close(pt(M0 @ F, (0,), 2, 2), pt(F, (0,), 2, 2) @ pt(M0, (0,), 2, 2)))

# B_X = span{U_pi^T_X} と A_X = alg<Omega^T_X>
for X, dim in ((X12, 7), (X1, 6)):
    span = [pt(U[s], X) for s in S4]
    om = [pt(OM[k], X) for k in OM]
    check(f"dim B_X = 23, 非可換 X={X}",
          rank(span) == 23 and not all(comm(a, b) for a in span for b in span))
    check(f"A_X 可換, dim A_X = {dim} X={X}",
          all(comm(a, b) for a in om for b in om) and generated_dim(om) == dim)


# thm:delta-into-delta-B, rem:face-meaning
def f(w4, w31, w22):
    return [-15*w22 + 4*w31 + 24*w4, 3*w22 - 2*w31 + 6*w4, 5*w22 + 2*w31 + 2*w4,
            5*w22 + 2*w31 + 2*w4 - 2, w22 + 2*w31 + w4 - 1, -w22 - 4*w31 - 4*w4 + 4,
            -5*w22 - 4*w31 - 5*w4 + 5]


def c(w4, w31, w22):
    return [(5*w22 + 2*w31 + 2*w4) / Q(180), (5 - 5*w22 - 4*w31 - 5*w4) / Q(90),
            (w31 + w4) / Q(60), (13*w22 + 2*w31 + 10*w4 - 4) / Q(72)]


z, o = Q(0), Q(1)
check("(0,0,1,0): c = 1/36,0,0,1/8", c(z, z, o) == [Q(1, 36), 0, 0, Q(1, 8)])
check("(0,0,1,0): 最小固有値 -1/24",
      abs(np.linalg.eigvalsh(pt(OM["22"], X12))[0] + 1 / 24) < 1e-9)
check("c_0(211) = -1/18, c_0(31) = -1/36", (c(z, z, z)[3], c(z, o, z)[3]) == (Q(-1, 18), Q(-1, 36)))
t = Q(1, 3)
check("(0,0,1/3,2/3): f4 = -1/3, c_0 = 1/216", (f(z, z, t)[3], c(z, z, t)[3]) == (Q(-1, 3), Q(1, 216)))
K = np.array([[float(x) for x in c(*v)] for v in ((o, z, z), (z, o, z), (z, z, o), (z, z, z))])
check("rank K = 4", np.linalg.matrix_rank(K) == 4)

# 中心射影子を直接作り、c_alpha の式と対称性を確かめる
S2 = lambda s: (np.eye(9) + s * perm_op((1, 0), 3, 2)) / 2
low = kron(I9, I9) * 0
for s in ((2, 1, 0, 3), (3, 1, 2, 0), (0, 2, 1, 3), (0, 3, 2, 1)):
    low = low + pt(U[s], X12)
ev, vec = np.linalg.eigh(low)
top = vec[:, ev < 1e-9] @ vec[:, ev < 1e-9].T  # 縮約がすべて消える部分
P_s_s, P_s_a, P_a_s = (kron(S2(a), S2(b)) @ top for a, b in ((1, 1), (-1, 1), (1, -1)))
check("トレース 27,10,10", [round(np.trace(p)) for p in (P_s_s, P_s_a, P_a_s)] == [27, 10, 10])
w = (Q(1, 10), Q(1, 2), Q(1, 10))
rho = sum(float(x) * OM[k] for x, k in zip((*w, 1 - sum(w)), OM))
r = pt(rho, X12)
cs = [np.trace(r @ p) / np.trace(p) for p in (P_s_s, P_s_a, P_a_s)]
check("c_22, c_211 = c_112 が式と一致",
      np.allclose(cs, [float(c(*w)[0]), float(c(*w)[1]), float(c(*w)[1])]))

# sigma-アトム |A>_12 |A>_34 : 重み (0,0,1,0)、13|24 で NPT
a = np.zeros(9)
a[1], a[3] = 1, -1
psi = np.kron(a, a) / 2
Pp = np.outer(psi, psi)
check("|A>|A> の重み (0,0,1,0)", np.allclose([np.trace(P[k] @ Pp) for k in P], [0, 0, 1, 0]))
sv = np.array([U[s].ravel() for s in S4])
coef = np.linalg.pinv(sv @ sv.T) @ (sv @ Pp.ravel())
atom = (coef @ sv).reshape(81, 81)  # U(3)-twirl = span{U_pi} への HS 射影
lo = {X: np.linalg.eigvalsh(pt(atom, X))[0] for X in ((), (0, 1), (0, 2))}
print("   アトムの最小固有値:", {k: round(float(v), 6) for k, v in lo.items()})
check("アトムは 12|34 で PPT、13|24 で NPT", lo[()] > -1e-9 and lo[(0, 1)] > -1e-9 and lo[(0, 2)] < -1e-6)

print("失敗:", len(FAILED))
sys.exit(bool(FAILED))
