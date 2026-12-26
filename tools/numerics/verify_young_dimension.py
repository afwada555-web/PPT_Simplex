"""Dimension dependence of the four-party fully PPT cone, d>=2.
Checks algebraic identities for symbolic d and enumerates the rays at sample dimensions.
"""

import sympy as s
from verify_young_fs import R, normalize, rays, simplify_vec

if not __debug__:
    raise SystemExit("Run without -O")
d = s.Symbol("d", integer=True, positive=True)
# Rows in order (a,b,c,h,e)
H = s.Matrix(
    [
        [0, 0, 0, 0, 1],
        [0, 0, 0, 1, -9],
        [0, 0, 3, -2, 6],
        [0, 6, -9, -2, 0],
        [6, -2, 3, 0, 0],
        [12 * (d - 1), 4, -3 * (d + 2), 0, 0],
    ]
)
V = s.Matrix(
    [
        [1, 9, 4, 6, 0],
        [3 * d - 2, 24 * (d - 1), 12 * (d - 1), 18 * (d - 1), 0],
        [1, 9, 4, 0, 0],
        [d, 6 * (d - 1), 4 * (d - 1), 0, 0],
        [1, 3, 0, 0, 0],
        [1, 0, 0, 0, 0],
        [1, 9, 4, 9, 1],
    ]
)
assert ((d + 2) * H.row(4) + H.row(5)).applyfunc(s.expand) == 2 * d * s.Matrix(
    [[9, -1, 0, 0, 0]]
)
inc = (H * V.T).applyfunc(s.factor)


def nonneg(expr):
    z = s.Symbol("z", nonnegative=True)
    return all(c >= 0 for c in s.Poly(expr.subs(d, z + 3), z).all_coeffs())


assert all(nonneg(e) for e in inc)
assert inc[1:, -1] == s.zeros(5, 1)
print("Symbolic unnormalized facet values over d>=3, columns V1,...,V6,F7")
print(inc)
b = s.symbols("b")
assert s.solve(s.Eq((2 * b - 3) / 6, (3 * (d + 2) - 4 * b) / (12 * (d - 1))), b) == [
    R(9, 4)
]
w = V.row(3) / sum(V.row(3))
mom = (w * s.Matrix([1, R(1, 3), 0, -R(1, 3), -1]))[0]
assert s.factor(mom - (3 * d - 2) / (11 * d - 10)) == 0
# Other class moments at V4(d) and the old 1/19 witness.
for col, goal in [
    ([1, 0, -R(1, 2), 0, 1], (3 * mom - 1) / 2),
    ([1, -R(1, 3), 1, -R(1, 3), 1], mom),
    ([1, -R(1, 3), 0, R(1, 3), -1], (3 * mom - 1) / 2),
]:
    assert s.factor((w * s.Matrix(col))[0] - goal) == 0
theta = s.Symbol("theta")
L = s.Matrix([R(1, 19), -1, 1, 1, theta])
assert (
    s.ones(5, 1) - 19 * L
    == 10 * s.Matrix([0, 2, -3, -1, 3])
    + 4 * H.row(2).T
    + (-53 - 19 * theta) * H.row(0).T
)
gap = V * (s.ones(5, 1) - 19 * L.subs(theta, -R(53, 19)))
assert all(nonneg(x) for j, x in enumerate(gap) if j != 1)
assert s.factor(gap[1] + 60 * (d - 1)) == 0
assert (
    s.factor((V.row(1) * L)[0] / sum(V.row(1)) - (117 * d - 116) / (19 * (57 * d - 56)))
    == 0
)
assert ((V.row(1) * L)[0] / sum(V.row(1))).subs(d, 3) == R(47, 437)
for k in [2, 3, 4, 5, 6, 7, 11, 20, 101, 1000]:
    A = H.subs(d, k)
    T = V.subs(d, k)
    if k == 2:
        A, T = A[2:, :3], T[2:6, :3]
    if k == 3:
        A, T = A[1:, :4], T[:6, :4]
    W = normalize(rays(A))
    assert sorted(W.tolist()) == sorted(normalize(T).tolist())
    assert sorted(rays(W).tolist()) == sorted(
        [list(simplify_vec(s.Matrix(row))) for row in A.tolist()]
    )
    print(k, "vertices", W.rows, "facets", A.rows)
print(
    "PASS: algebraic identities and selected dimensions. See the proof for general d."
)
