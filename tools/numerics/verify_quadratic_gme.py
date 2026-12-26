"""Exact second proof for the rational example and two Hilbert-Schmidt balls.

Only c_r is read from the original certificate. All matrices, including the
orthogonal range projector, are reconstructed. Run directly without -O.
"""

import json
from itertools import combinations_with_replacement, permutations, product
from math import lcm
from pathlib import Path

import sympy as s
from sympy.polys.matrices import DomainMatrix
from verify_six_ppt import check_psd
from verify_young_fs import chi, cycles, gram, weights

if not __debug__:
    raise SystemExit("Run without -O.")

Q = s.Rational
WORDS = list(product(range(3), repeat=4))
IX = {w: i for i, w in enumerate(WORDS)}
CUTS = [(0,), (1,), (2,), (3,), (0, 1), (0, 2), (0, 3)]
GROUP = list(permutations(range(4)))


def swap(cut, i, j):
    x, y = WORDS[i], WORDS[j]
    return (
        IX[tuple(y[k] if k in cut else x[k] for k in range(4))],
        IX[tuple(x[k] if k in cut else y[k] for k in range(4))],
    )


def build():
    data = Path(__file__).with_name("sigma_exact_counterexample_compact.json")
    coeff = list(map(Q, json.loads(data.read_text())["c_r"]))
    ops = {
        p: s.SparseMatrix(
            81, 81, {(i, IX[tuple(w[j] for j in p)]): 1 for i, w in enumerate(WORDS)}
        )
        for p in GROUP
    }
    basis = []
    for p, u in ops.items():
        inv = tuple(p.index(i) for i in range(4))
        if inv == p:
            basis.append(u)
        if p < inv:
            basis.extend([(u + u.T) / 2, s.I * (u - u.T) / 2])
    assert len(coeff) == len(basis) == 24
    rho = sum((c * u for c, u in zip(coeff, basis)), s.zeros(81))
    assert rho.T == rho and rho.trace() == 1 and all(v.is_Rational for v in rho)
    den = lcm(*(int(v.q) for v in rho))
    a = den * rho
    assert all(x.is_Integer for x in a)
    for cut in [()] + CUTS:
        pt = [[int(a[swap(cut, i, j)]) for j in range(81)] for i in range(81)]
        assert check_psd(pt) == (81 if cut else 54)
        if cut:
            # Each PT still dominates 10^-9 times the identity.
            shifted = [
                [10**9 * z - den * (i == j) for j, z in enumerate(row)]
                for i, row in enumerate(pt)
            ]
            assert check_psd(shifted) == 81
    proj = [
        sum((ops[p] * chi[cycles(p)][i] for p in GROUP), s.zeros(81)) * Q(f, 24)
        for i, f in enumerate([1, 3, 2, 3])
    ]
    return rho, proj


def content(w):
    return tuple(w.count(j) for j in range(3))


def pairs(indices):
    return [
        (i, j)
        for i, j in combinations_with_replacement(range(len(indices)), 2)
        if content(WORDS[indices[i]] + WORDS[indices[j]]) == (4, 2, 2)
    ]


def certificate(B, pivots, Y, cut, bound):
    minors = []
    for i, j in pairs(range(81)):
        k, l = sorted(swap(cut, i, j))
        if (i, j) < (k, l):
            minors.append((i, j, k, l))
    # Restrict 2 E_q to ran B. Entries outside the selected content vanish.
    cols = pairs(pivots)
    A = s.Matrix(
        [
            [
                B[i, a] * B[j, b]
                + B[i, b] * B[j, a]
                - B[k, a] * B[l, b]
                - B[k, b] * B[l, a]
                for a, b in cols
            ]
            for i, j, k, l in minors
        ]
    )
    Z = B.T * Y * B
    y = s.Matrix([2 * Z[a, b] for a, b in cols])
    t = s.Matrix([Y[i, j] - Y[k, l] for i, j, k, l in minors])
    keep = list(DomainMatrix.from_Matrix(A).rref_den()[2])
    assert len(cols) == 90
    assert (len(minors), len(keep)) == ((75, 62) if len(cut) == 1 else (92, 73))
    E = A[:, keep]
    rhs = (y - A.T * t)[keep, :]
    aug = DomainMatrix.from_Matrix((E.T * E).row_join(rhs))
    sol, den, piv = aug.rref_den()
    assert list(piv) == list(range(len(keep)))
    c = t + E * (sol.to_Matrix()[:, -1] / s.sympify(den))
    assert A.T * c == y
    # Check the full rational matrix identity, independently of column selection.
    D = Y.copy()
    for v, (i, j, k, l) in zip(c, minors):
        D[i, j] -= v / 2
        D[j, i] -= v / 2
        D[k, l] += v / 2
        D[l, k] += v / 2
    assert D.T == D and B.T * D * B == s.zeros(54)
    norm2 = sum(v * v for v in D)
    assert norm2 < bound
    print(
        "cut", "".join(str(i + 1) for i in cut), "residual squared", norm2, "<", bound
    )


def main():
    rho, proj = build()
    rows, pi = rho.rref()
    B = rows[: len(pi), :].T
    R = B * (B.T * B).inv() * B.T
    assert R == R.T == R * R and R * rho == rho and R.trace() == 54
    ranks = [int(P.trace()) for P in proj]
    assert ranks == [15, 45, 12, 9]
    assert [s.trace(R * P) for P in proj] == [15, 30, 6, 3]
    T = R * proj[3]
    assert T.T == T == T * T
    ids = [i for i, w in enumerate(WORDS) if content(w) == (2, 1, 1)]
    x = (proj[3] * rho)[ids, :].rref()[0][0, :].T
    Y = x * x.T / x.dot(x)
    assert T * Y == Y and Y.trace() == 1
    for cut, bound in zip(CUTS, (7, 4, 4, 7, 7, 5, 17)):
        certificate(B, pi, Y, cut, bound)

    w = s.Matrix([s.trace(P * rho) for P in proj])
    F = s.Matrix.hstack(*(weights(gram()[j])[:4, :] for j in (0, 1, 2, 4)))
    alpha = s.Matrix([9376467401, 5989371300, 1756599795, 15308704]) / 17137747200
    assert F * alpha == w and sum(alpha) == 1
    residual = F.inv() * (w - s.Matrix(ranks) / 81000)
    assert min(residual) > 0 and sum(residual) == Q(999, 1000)
    print("FS residual", tuple(residual))
    tau = sum((z * P / r for z, P, r in zip(w, proj, ranks)), s.zeros(81))
    h = w[3]
    assert h == Q(1435191, 5712582400)
    assert s.trace(T * tau) == h / 3 and s.trace(T * rho) == h
    assert 1 - s.trace(R * tau) == w[1] / 3 + w[2] / 2 + 2 * h / 3
    eta, radius = Q(1, 10**8), Q(1, 10**13)
    center = (1 - eta) * rho + eta * tau
    k = 10**5
    W = k * (s.eye(81) - R) + Q(34, 4 * k) * s.eye(81) - T
    assert eta / 81000 > radius and (6 * k + 2) * radius + s.trace(W * center) < 0
    assert 2 * Q(1, 10**7) ** 2 < Q(1, 81000 * 81) ** 2
    noise = Q(1, 10**9)
    assert (1 - noise) * s.trace(W * rho) + noise * (k + Q(34, 4 * k)) < 0
    assert (1 - noise) * noise - noise / 2 > 0
    print("GME witness at center", s.trace(W * center))
    print("PASS: all seven rational identities and both ball estimates.")


if __name__ == "__main__":
    main()
