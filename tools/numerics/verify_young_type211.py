"""Exact character check for the (2,1,1)-separable face at w4=0, n=4,d=3.
Requires Python 3.10+ and SymPy. Run without -O.
"""

from itertools import permutations, product

import sympy as s
from verify_young_fs import chi, cycles

if not __debug__:
    raise SystemExit("Do not use -O")
a, b, t, z = s.symbols("a b t z", real=True)
I = s.eye(3)
e, f, g = I[:, 0], I[:, 1], I[:, 2]
tensor = s.kronecker_product


def wedge(l, r):
    return tensor(l, r) - tensor(r, l)


X = s.Matrix.hstack(
    *(
        tensor(wedge(l, r), a * e + b * f, a * e - b * f)
        for l, r in [(e, f), (e, g), (f, g)]
    )
)
words = list(product(range(3), repeat=4))
M = [s.zeros(3, 3) for _ in range(5)]
for p in permutations(range(4)):
    ixs = [words.index(tuple(w[i] for i in p)) for w in words]
    T = X.T * X[ixs, :]
    for j, c in enumerate(chi[cycles(p)]):
        M[j] += c * T
u = a**2
v = b**2
S = u + v
C = s.diag(2 * u * v, u * v, u * v)
D = s.diag(0, v * S - v**2 / 2, u * S - u**2 / 2)
B = S**2 * I - C - D
for m, coeff, E in zip(M, (1, 3, 2, 3, 1), (s.zeros(3), B, C, D, s.zeros(3))):
    assert (m * coeff / 48 - E).applyfunc(s.expand) == s.zeros(3)
value = z - z**2 / 2 + t * z * (1 - z)
winner = (1 + t) / (1 + 2 * t)
support = (1 + t) ** 2 / (2 * (1 + 2 * t))
assert s.factor(support - value - (1 + 2 * t) * (z - winner) ** 2 / 2) == 0
assert s.factor(s.diff(support, t, 2) - (1 + 2 * t) ** -3) == 0
assert s.factor(support - t / 2 - (1 + t - t**2) / (2 * (1 + 2 * t))) == 0
print(
    "PASS: exact weight forms (complex coefficients allowed); supporting function identities verified."
)

# Rico et al., arXiv:2511.13822v1 Table I: W2 if read as 9 (b-h).
# On the antisymmetric part, b-h = 1-3q+2q^2 for the second family.
assert (
    s.expand(1 - 3 * z + 2 * z * z - 2 * (z - s.Rational(3, 4)) ** 2 + s.Rational(1, 8))
    == 0
)
x = a * e + b * f
y = a * e - b * f
psi = tensor(wedge(e, g), x, y).subs({a: s.Rational(1, 2), b: s.sqrt(3) / 2}) / s.sqrt(
    2
)
assert psi.dot(psi) == 1
out = s.zeros(5, 1)
for p in permutations(range(4)):
    ixs = [words.index(tuple(w[i] for i in p)) for w in words]
    out += s.Matrix(chi[cycles(p)]) * psi.dot(psi[ixs, :])
out = (s.diag(1, 3, 2, 3, 1) * out / 24).applyfunc(s.simplify)
assert out == s.Matrix([0, 11, 6, 15, 0]) / 32
print(
    "Example for the printed coefficients W2:",
    tuple(out),
    "value",
    9 * (out[1] - out[3]),
)
