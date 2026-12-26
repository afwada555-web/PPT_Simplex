"""An exact 4-qutrit example on the right-hand [21] isotypic component.
No matrix of unitary Clebsch-Gordan coefficients is needed.
"""

from itertools import permutations, product
from math import lcm

import sympy as s
from verify_six_ppt import check_psd
from verify_young_fs import R, chi, cycles

if not __debug__:
    raise SystemExit("Run without -O.")
basis = list(product(range(3), repeat=4))
index = {w: i for i, w in enumerate(basis)}


def op(p):
    return s.SparseMatrix(
        81, 81, {(i, index[tuple(w[k] for k in p)]): 1 for i, w in enumerate(basis)}
    )


I = s.SparseMatrix(s.eye(81))
Z = op((0, 2, 3, 1))
E = (2 * I - Z - Z.T) / 3
P = E * (I + op((0, 2, 1, 3))) / 2
Q = E * (I + op((0, 1, 3, 2))) / 2
for T in E, P, Q:
    assert T.T == T and T * T == T
assert (E.trace(), P.trace(), Q.trace()) == (48, 24, 24)
assert P * Q * P == P / 4 and P * Q != Q * P
S = (E - P / 2 + Q / 2) / 3
c = P / 12
h = Q / 8
b = S - c - h
assert 3 * S - 6 * c - 4 * h == E - P and 3 * (S + 2 * c - 4 * h) == E - Q
L = list(permutations(range(4)))


def isotype(i):
    return sum((op(p) * chi[cycles(p)][i] for p in L), s.SparseMatrix(81, 81, {})) * R(
        [1, 3, 2, 3, 1][i], 24
    )


T0, T1, T2 = [isotype(i) * E for i in range(1, 4)]
assert T0 + T1 + T2 == E and [M.trace() for M in [T0, T1, T2]] == [30, 12, 6]
rho = R(3, 2) * (T0 * b / 15 + T1 * c / 6 + T2 * h / 3)
assert rho.trace() == 1 and rho.T == rho
den = lcm(*[int(x.q) for x in rho.values()])
K = (den * rho).tolist()


def check(cut):
    M = [
        [
            int(
                K[index[tuple(y[j] if j in cut else x[j] for j in range(4))]][
                    index[tuple(x[j] if j in cut else y[j] for j in range(4))]
                ]
            )
            for y in basis
        ]
        for x in basis
    ]
    return check_psd(M)


print("Denominator", den)
assert check(()) == check((0,)) == 39
print("Both ranks are 39.")
print("Noncommuting projection marginals: verified P Q P = P/4.")
print("PASS: PSD and PPT across 1 | 234. See the manuscript for nonseparability.")
