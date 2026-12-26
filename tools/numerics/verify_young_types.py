"""Check four-body type hulls, quadratic contractions and the orbit bound."""

from itertools import permutations, product

import sympy as s
from verify_young_fs import R, chi, cycles, normalize, rays

if not __debug__:
    raise SystemExit("Run without -O.")


def aa(x, y):
    return 0, 0, (1 + y + 2 * x) / 3, (1 - y) / 2, (1 + y - 4 * x) / 6


def hulls(d):
    r = 2 * (d // 2)
    k = R(r - 2, 2 * (r + 1))
    m = min(d + 1, 5)
    a, b, c, h, e = [s.eye(5).row(i) for i in range(5)]
    left, right = [a, b, (b + c) / 2], [a, b, c]
    if d >= 3:
        left.append(h)
        right.extend([(b + h) / 2, (c + h) / 2])
    if d >= 4:
        left.append((3 * h + e) / 4)
        for x, y in [(0, 0), (R(1, 4), 0), (R(1, 2), 1), (R(1, r), 1)]:
            v = s.Matrix([aa(s.Integer(1) * x, s.Integer(y))])
            assert sum(v) == 1 and min(v) >= 0 and v[4] <= v[3] / 3 + k * v[2]
            right.append(v)
        assert right[-1][4] == k * right[-1][2]

    def vertices(rows):
        V = s.Matrix.vstack(*rows)[:, :m]
        return sorted(normalize(rays(rays(V))).tolist())

    def from_planes(rows):
        H = s.Matrix.vstack(a, b, c, h, e, *rows)[:, :m]
        return sorted(normalize(rays(H)).tolist())

    assert vertices(left) == from_planes([b - c, h - 3 * e])
    assert vertices(left + right) == from_planes([h / 3 + k * c - e])
    if d <= 3:
        assert vertices(right) == from_planes([b + c - h])
    print("PASS: mixed types at d =", d)


def quadratic():
    # n=4,d=2. Compress the last two factors for every character.
    a, b, z = s.symbols("a b z", real=True)
    v = s.Matrix([a, b])
    p = s.kronecker_product(v, s.Matrix([a, -b]))
    mat = s.kronecker_product(s.eye(4), p)
    words = list(product(range(2), repeat=4))
    K = [s.zeros(4) for _ in range(3)]
    for perm in permutations(range(4)):
        ix = [words.index(tuple(w[j] for j in perm)) for w in words]
        for i, f in enumerate((1, 3, 2)):
            K[i] += R(f * chi[cycles(perm)][i], 24) * mat.T * mat[ix, :]
    for k in K:
        for x in k:
            assert all(
                u % 2 == v % 2 == 0 and u + v == 4
                for u, v in s.Poly(x, a, b).monoms()
                if x.expand() != 0
            )
    K = [
        k.applyfunc(lambda x: x.expand().subs({a**2: z, b**2: 1 - z}).expand())
        for k in K
    ]
    assert sum(K, s.zeros(4)) == s.eye(4)
    assert all(s.degree(x, z) <= 2 for k in K for x in k)

    # Noncommuting positive matrix weights. Test the pseudoinverse on singular M1.
    X = s.Matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]])
    X /= s.sqrt((X.T * X).trace())
    D = s.diag(0, R(1, 3), 1)
    W = D * X
    M = X.T * W
    T = W * M.pinv() * W.T
    assert T == D and T * X == W and M.rank() == 2
    assert (X.T * X) * M != M * (X.T * X)


def orbit():
    t, z = s.symbols("t z")
    # alpha I + beta Swap with fixed trace and swap moment.
    alpha, beta = s.Matrix([[9, 3], [3, 9]]).inv() * s.Matrix([1, t])
    f = 3 * alpha + z * beta
    assert s.expand(f - (3 - t) / 8 - (3 * t - 1) * z / 24) == 0
    assert max(abs((9 * beta).subs(t, v)) for v in [1, R(1, 3), 0, -R(1, 3)]) == R(3, 4)
    assert f.subs({t: 1, z: 0}) == R(1, 4)
    assert f.subs({t: 1, z: 9}) == 1


if __name__ == "__main__":
    for dimension in [2, 3, 4, 5, 6, 7, 10, 21]:
        hulls(dimension)
    quadratic()
    orbit()
    print("PASS: sample contractions, singular moment construction and orbit formula.")
