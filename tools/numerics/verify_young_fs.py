"""Exact checks for the four-particle comparison. Python 3 and SymPy."""

import sympy as s

if not __debug__:
    raise SystemExit("Run without -O to enable all checks.")
from itertools import combinations, permutations
from math import gcd, lcm

R = s.Rational


def cycles(p):
    todo = set(range(len(p)))
    cc = []
    while todo:
        a = min(todo)
        b = 0
        while a in todo:
            todo.remove(a)
            b += 1
            a = p[a]
        cc.append(b)
    return tuple(sorted(cc, reverse=True))


chi = {
    (1, 1, 1, 1): [1, 3, 2, 3, 1],
    (2, 1, 1): [1, 1, 0, -1, -1],
    (2, 2): [1, -1, 2, -1, 1],
    (3, 1): [1, 0, -1, 0, 1],
    (4,): [1, -1, 0, 1, -1],
}


def weights(G):
    f = s.diag(1, 3, 2, 3, 1)
    u = s.zeros(5, 1)
    for p in permutations(range(4)):
        u += s.Matrix(chi[cycles(p)]) * s.prod(G[i, p[i]] for i in range(4))
    return (f * u / 24).applyfunc(s.simplify)


def gram():
    J = s.ones
    I = s.eye
    C = s.Matrix([[0, 1, 1, -1], [-1, 0, 1, 1], [-1, -1, 0, -1], [1, -1, 1, 0]])
    assert C * C.T == 3 * I(4)
    return [
        J(4),
        s.diag(J(3), I(1)),
        s.diag(J(2), J(2)),
        I(4) + s.I * C / s.sqrt(3),
        s.diag((3 * I(3) - J(3)) / 2, I(1)),
        (4 * I(4) - J(4)) / 3,
        I(4),
    ]


def simplify_vec(v):
    v = v * lcm(*(int(x.q) for x in v))
    return v / gcd(*[abs(int(x)) for x in v])


def rays(A):
    # candidates for the extreme rays of {z: A z>=0}, up to positive scale
    assert A.rank() == A.cols
    ans = set()
    for ix in combinations(range(A.rows), A.cols - 1):
        ker = A[list(ix), :].nullspace()
        if len(ker) != 1:
            continue
        z = simplify_vec(ker[0])
        if max(A * z) <= 0:
            z = -z
        if min(A * z) >= 0:
            ans.add(tuple(z))
    return s.Matrix(sorted(ans))


def normalize(a):
    return s.Matrix([list(s.Matrix(row) / sum(row)) for row in a.tolist()])


if __name__ == "__main__":
    ws = []
    for G in gram():
        w = weights(G)
        assert G.is_hermitian and all(
            s.simplify(G.extract(L, L).det()) >= 0
            for k in range(1, 5)
            for L in combinations(range(4), k)
        )
        assert s.simplify(24 * w[4] - G.det()) == 0 and sum(w) == 1 and min(w) >= 0
        ws.append(list(w))
        print(
            "rank", G.rank(), "weights", tuple(w), "primitive", tuple(simplify_vec(w))
        )
    expected = normalize(
        s.Matrix(
            [
                [1, 0, 0, 0, 0],
                [1, 3, 0, 0, 0],
                [1, 3, 2, 0, 0],
                [1, 6, 2, 0, 0],
                [2, 15, 6, 9, 0],
                [5, 36, 16, 24, 0],
                [1, 9, 4, 9, 1],
            ]
        )
    )
    assert [G.rank() for G in gram()] == [1, 2, 2, 2, 3, 3, 4]
    assert s.Matrix(ws) == expected
    facets = {
        2: [[0, 0, 1], [0, 2, -3], [2, 0, -1], [6, -2, 3]],
        3: [
            [0, 0, 0, 1],
            [0, 0, 3, -2],
            [0, 2, -3, -1],
            [6, -2, 3, 0],
            [8, 0, -4, 1],
            [12, -1, -3, 1],
        ],
        4: [
            [0, 0, 0, 0, 1],
            [0, 0, 0, 1, -9],
            [0, 0, 3, -2, 6],
            [0, 2, -3, -1, 3],
            [6, -2, 3, 0, 0],
            [8, 0, -4, 1, -1],
            [12, -1, -3, 1, 0],
        ],
    }
    for d in [2, 3, 4]:
        W = s.Matrix(ws[: {2: 4, 3: 6, 4: 7}[d]])[:, : {2: 3, 3: 4, 4: 5}[d]]
        H = rays(W)
        assert H == s.Matrix(facets[d])
        print("d", d, "facets", H)
        V = normalize(rays(H))
        assert sorted(V.tolist()) == sorted(W.tolist())
        if d != 3:
            continue
        T = normalize(
            s.Matrix(
                [
                    [1, 9, 4, 6],
                    [7, 48, 24, 36],
                    [1, 9, 4, 0],
                    [3, 12, 8, 0],
                    [1, 3, 0, 0],
                    [1, 0, 0, 0],
                ]
            )
        )
        assert T * H[4, :].T == s.Matrix(
            [-R(1, 10), -R(4, 115), -R(4, 7), -R(8, 23), 2, 8]
        )
        assert T[4:, :] == W[[1, 0], :]
        print("PPT normals", rays(T))
        print("PPT vertices × FS normals", T * H.T)
        print("Swaps", T * s.Matrix([6, 2, 0, -2]))
        print("FS vertices × swaps", W * s.Matrix([6, 2, 0, -2]))
        print(
            "PPT vertices vs FS", [(i + 1, min(T.row(i) * H.T) >= 0) for i in range(6)]
        )
