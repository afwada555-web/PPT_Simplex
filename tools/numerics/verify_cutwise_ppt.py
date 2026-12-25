#!/usr/bin/env python3
"""Checks for sections/bisep/cutwise_ppt.tex: PPT versus separability across one bipartition.

A1 (floating)  weights of e_d x phi_nu in C^d x U_mu and in its partial transpose against
               the interlacing formulas p_i = Q(l_i)/prod, p'_i = Q(l_i - 1)/prod
A2 (rational)  the PPT polytope of C^d x U_mu has exactly the vertices p(nu),
               nu_j in {mu_(j+1), mu_j}
B1 (integers)  Young weights of the product vectors used for the cut 2|2, n = 4
B2 (floating)  the partial-transpose conditions in the coordinates (x, y), d = 2,...,5
B3 (rational)  d = 3: the block conditions of both cuts define a polytope with exactly the
               vertices V1,...,V6; d = 5: w = (4,0,8,0,1)/13 is PPT across 2|2 with x < 1/(d-1)
C  (integers)  five qubits, w = (3,8,20)/31: both partial transposes are annihilated by a
               polynomial with nonnegative simple roots, and the spin-3/2 part of the
               2|3 partial transpose vanishes in the block Sym^2 x Sym^3
D  (floating)  n = 6, d = 3: the block [2,1] x [2,1] of the cut 3|3 does not commute, and
               its condition cuts the region allowed by all other blocks along a curve

A2, B1, B3 and C are exact.  A1, B2 and D are floating-point checks; D is an observation
and no theorem in the text depends on it.
"""
import sys
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod

import numpy as np

from verify_column_criterion import character, class_sum, cycle_type, partitions, projector

RNG = np.random.default_rng(1)


def pad(mu, d):
    return tuple(mu) + (0,) * (d - len(mu))


def strip(lam):
    return tuple(x for x in lam if x)


def is_partition(lam):
    return all(a >= b for a, b in zip(lam, lam[1:]))


def specht_dim(lam):
    return character(lam, (1,) * sum(lam))


def unitary_dim(lam, d):
    l = [x + d - 1 - i for i, x in enumerate(pad(lam, d))]
    num = prod(l[i] - l[j] for i in range(d) for j in range(i + 1, d))
    return num // prod(j - i for i in range(d) for j in range(i + 1, d))


def partial_transpose(X, da, db):
    return X.reshape(da, db, da, db).transpose(2, 1, 0, 3).reshape(da * db, da * db)


def basis(P):
    w, V = np.linalg.eigh(P)
    return V[:, w > 0.5]


def interlacing_weights(mu, nu, d):
    """p_i and p'_i for the product vector e_d x phi_nu (exact)."""
    mu = pad(mu, d)
    l = [mu[i] - (i + 1) for i in range(d)]
    m = [nu[j] - (j + 1) - 1 for j in range(d - 1)]
    den = [prod(l[i] - l[j] for j in range(d) if j != i) for i in range(d)]
    Q = lambda x: prod(x - r for r in m)
    return ([F(Q(l[i]), den[i]) for i in range(d)], [F(Q(l[i] - 1), den[i]) for i in range(d)])


# ---------------------------------------------------------------- A: cut 1|n-1
def check_interlacing_formula():
    worst = 0.0
    for n, d in [(3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3)]:
        P = {lam: projector(lam, n, d) for lam in partitions(n) if len(lam) <= d}
        for mu in partitions(n - 1):
            if len(mu) > d:
                continue
            Pmu, m = projector(mu, n - 1, d), pad(mu, d)
            V = basis(Pmu)
            for nu in product(*[range(m[j + 1], m[j] + 1) for j in range(d - 1)]):
                s, ed = sum(nu), np.eye(d)[:, -1:]
                B = basis(projector(strip(nu), s, d - 1)) if s else np.ones((1, 1))
                E = np.ones((1, 1))
                for _ in range(s):
                    E = np.kron(E, np.eye(d)[:, :d - 1])
                B = E @ B
                for _ in range(n - 1 - s):
                    B = np.kron(B, ed)
                u, sv, _ = np.linalg.svd(Pmu @ B, full_matrices=False)
                assert sv[0] > 1e-9
                psi = np.kron(ed[:, 0], u[:, 0])
                p, q = interlacing_weights(mu, nu, d)
                state, spectrum = 0.0, []
                for i in range(d):
                    lam = tuple(x + (j == i) for j, x in enumerate(m))
                    if is_partition(lam):
                        w = psi @ P[strip(lam)] @ psi
                        worst = max(worst, abs(w - float(p[i])))
                        X = np.kron(np.eye(d), V)
                        X = X.T @ P[strip(lam)] @ X
                        state = state + float(p[i]) * X / np.trace(X)
                    else:
                        assert p[i] == 0
                    kap = tuple(x - (j == i) for j, x in enumerate(m))
                    if is_partition(kap):
                        mult = specht_dim(mu)
                        k = unitary_dim(tuple(x + 1 for x in kap), d) * mult
                        spectrum += [float(q[i]) / k] * k
                    else:
                        assert q[i] == 0
                ev = np.linalg.eigvalsh(partial_transpose(state, d, V.shape[1]))
                worst = max(worst, np.abs(ev - np.sort(spectrum)).max())
    assert worst < 1e-10, worst
    print(f"A1 ok: interlacing formulas for p and p', max error {worst:.1e}")


def solve(M, b):
    """Gaussian elimination over Q; None if singular."""
    n = len(M)
    A = [[F(x) for x in row] + [F(y)] for row, y in zip(M, b)]
    for c in range(n):
        r = next((r for r in range(c, n) if A[r][c]), None)
        if r is None:
            return None
        A[c], A[r] = A[r], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [row[-1] for row in A]


def dual_matrix(mu, d):
    """p' as a linear function of p, by Lagrange interpolation at l_1,...,l_d."""
    l = [x - (i + 1) for i, x in enumerate(pad(mu, d))]
    den = [prod(l[i] - l[j] for j in range(d) if j != i) for i in range(d)]
    return [[F(prod(l[i] - 1 - l[j] for j in range(d) if j != k), den[i]) for k in range(d)]
            for i in range(d)]


def check_polytope():
    count = 0
    for d in (2, 3, 4):
        for size in range(1, 7):
            for mu in partitions(size):
                if len(mu) > d:
                    continue
                m = pad(mu, d)
                free = [i for i in range(d) if i == 0 or m[i - 1] > m[i]]
                M = dual_matrix(mu, d)
                rows = [[F(i == k) for k in free] for i in free]
                rows += [[M[i][k] for k in free] for i in range(d)]
                rows = [r for r in rows if any(r)]
                found = set()
                for c in combinations(rows, len(free) - 1):
                    p = solve([[1] * len(free)] + list(c), [1] + [0] * (len(free) - 1))
                    if p and all(sum(a * b for a, b in zip(r, p)) >= 0 for r in rows):
                        found.add(tuple(p))
                corners = set()
                for nu in product(*[{m[j + 1], m[j]} for j in range(d - 1)]):
                    p, q = interlacing_weights(mu, nu, d)
                    assert all(sum(M[i][k] * p[k] for k in range(d)) == q[i] for i in range(d))
                    corners.add(tuple(p[i] for i in free))
                assert found == corners, (d, mu)
                count += 1
    print(f"A2 ok: PPT vertices = product vertices for {count} pairs (mu, d), |mu| <= 6, d <= 4")


# ---------------------------------------------------------------- B: n = 4, cut 2|2
LAMS4 = [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]


def tensor(d, terms):
    v = np.zeros((d, d), dtype=np.int64)
    for i, j, c in terms:
        v[i, j] += c
    return v.ravel()


def weights4(a, b, d):
    v = np.kron(a, b)
    out = []
    for lam in LAMS4:
        s = specht_dim(lam) * int(v @ class_sum(lam, v[:, None], 4, d)[:, 0])
        out.append(F(s, 24 * int(v @ v)))
    return out


def sym_block(x, y):
    return [(1 + y + 4 * x) / 6, (1 - y) / 2, (1 + y - 2 * x) / 3, F(0), F(0)]


def alt_block(x, y):
    return [F(0), F(0), (1 + y + 2 * x) / 3, (1 - y) / 2, (1 + y - 4 * x) / 6]


def check_product_vectors():
    for d in (2, 3, 4, 5):
        e = lambda i: tensor(d, [(i, i, 1)])
        S = lambda i, j: tensor(d, [(i, j, 1), (j, i, 1)])
        A = lambda i, j: tensor(d, [(i, j, 1), (j, i, -1)])
        om = tensor(d, [(i, i, 1) for i in range(d)])
        table = [(e(0), e(0), sym_block(F(1), F(1))), (om, om, sym_block(F(1, d), F(1))),
                 (e(0), S(0, 1), sym_block(F(1, 2), F(0))), (e(0), e(1), sym_block(F(0), F(0))),
                 (e(0), A(0, 1), [F(0), F(1), F(0), F(0), F(0)]),
                 (A(0, 1), A(0, 1), alt_block(F(1, 2), F(1)))]
        if d >= 3:
            table += [(e(0), A(1, 2), [F(0), F(1, 2), F(0), F(1, 2), F(0)]),
                      (A(0, 1), A(0, 2), alt_block(F(1, 4), F(0)))]
        if d >= 4:
            table += [(A(0, 1), A(2, 3), alt_block(F(0), F(0)))]
        if d % 2 == 0:
            J = tensor(d, [t for i in range(0, d, 2) for t in ((i, i + 1, 1), (i + 1, i, -1))])
            table += [(J, J, alt_block(F(1, d), F(1)))]
        for a, b, w in table:
            assert weights4(a, b, d) == w, (d, w)
    print("B1 ok: Young weights of the product vectors for the cut 2|2, d = 2,...,5")


def pair_basis(d, sign):
    cols = []
    for i in range(d):
        for j in range(i if sign > 0 else i + 1, d):
            v = tensor(d, [(i, j, 1), (j, i, sign)]).astype(float)
            cols.append(v / np.linalg.norm(v))
    return np.array(cols).T


def dual_values(sa, sb, x, y, d, t=1):
    """Weights of the partial transpose on the trivial, adjoint and remaining component.

    x and y belong to a block of trace t; the values are linear in (t, x, y).
    """
    if sa != sb:
        a = 4 * x / d
        return [a, t - a]
    D = F(d * (d + sa), 2)
    c = F(d + 2 * sa, 4)
    a = (x - y / d) / c if c else F(0)
    return [y / D, a, t - y / D - a]


def check_dual_conditions():
    worst = 0.0
    for d in (2, 3, 4, 5):
        for sa, sb in ((1, 1), (1, -1), (-1, -1)):
            U, V = pair_basis(d, sa), pair_basis(d, sb)
            r, s = U.shape[1], V.shape[1]
            I = np.kron(U, V)
            comp = {lam: I.T @ (specht_dim(lam) / 24 * class_sum(lam, I, 4, d))
                    for lam in LAMS4 if len(lam) <= d}
            comp = {lam: X for lam, X in comp.items() if np.trace(X) > 1e-6}
            for _ in range(3):
                p = {lam: float(q) for lam, q in zip(comp, RNG.dirichlet(np.ones(len(comp))))}
                g = lambda *lam: p.get(lam, 0.0)
                if sa != sb:
                    x, y = (g(3, 1) - g(2, 1, 1)) / 2, None
                else:
                    y = 1 - 2 * (g(3, 1) if sa > 0 else g(2, 1, 1))
                    x = g(4) - g(2, 2) / 2 if sa > 0 else g(2, 2) / 2 - g(1, 1, 1, 1)
                rho = sum(p[lam] * X / np.trace(X) for lam, X in comp.items())
                ev = np.linalg.eigvalsh(partial_transpose(rho, r, s))
                adj = d * d - 1 if r * s > 1 else 0
                dims = [adj, r * s - adj] if sa != sb else [1, adj, r * s - 1 - adj]
                pred = []
                for v, k in zip(dual_values(sa, sb, x, y, d), dims):
                    if k > 0:
                        pred += [float(v) / k] * k
                    else:
                        assert abs(v) < 1e-12
                worst = max(worst, np.abs(np.sort(pred) - ev).max())
    assert worst < 1e-10, worst
    print(f"B2 ok: partial-transpose weights in (x, y), d = 2,...,5, max error {worst:.1e}")


def cut22_blocks(w, d):
    """(signs, x, y, trace) for the three blocks of the cut 2|2, linear in w."""
    u = [F(a) / specht_dim(lam) for a, lam in zip(w, LAMS4)]
    return [((1, 1), u[0] - u[2] / 2, u[0] - u[1] + u[2], u[0] + u[1] + u[2]),
            ((1, -1), (u[1] - u[3]) / 2, F(0), u[1] + u[3]),
            ((-1, -1), u[2] / 2 - u[4], u[2] - u[3] + u[4], u[2] + u[3] + u[4])]


def values22(w, d):
    return [v for (sa, sb), x, y, t in cut22_blocks(w, d) for v in dual_values(sa, sb, x, y, d, t)]


def values13(w, d):
    weight = {lam: F(a) / specht_dim(lam) for a, lam in zip(w, LAMS4)}
    out = []
    for mu in partitions(3):
        if len(mu) > d:
            continue
        m = pad(mu, d)
        p = [weight.get(strip(tuple(x + (j == i) for j, x in enumerate(m))), F(0))
             if i == 0 or m[i - 1] > m[i] else F(0) for i in range(d)]
        out += [sum(a * b for a, b in zip(row, p)) for row in dual_matrix(mu, d)]
    return out


def ppt_vertices(d):
    """Vertices of the region of weights that are PPT across all cuts of n = 4."""
    m = min(d + 1, 5)
    unit = [[int(i == j) for j in range(5)] for i in range(m)]
    rows = set()
    for r in zip(*[values13(e, d) + values22(e, d) + e[:m] for e in unit]):
        s = sum(map(abs, r))
        if s:
            rows.add(tuple(F(a) / s for a in r))
    found = set()
    for c in combinations(sorted(rows), m - 1):
        w = solve([[1] * m] + [list(r) for r in c], [1] + [0] * (m - 1))
        if w and all(sum(a * b for a, b in zip(r, w)) >= 0 for r in rows):
            found.add(tuple(w))
    return found


def check_vertices():
    found = ppt_vertices(3)
    V = {(F(1, 20), F(9, 20), F(1, 5), F(3, 10)), (F(7, 115), F(48, 115), F(24, 115), F(36, 115)),
         (F(1, 14), F(9, 14), F(2, 7), F(0)), (F(3, 23), F(12, 23), F(8, 23), F(0)),
         (F(1, 4), F(3, 4), F(0), F(0)), (F(1), F(0), F(0), F(0))}
    assert found == V, found
    w, d = [F(a, 13) for a in (4, 0, 8, 0, 1)], 5
    assert min(values22(w, d)) >= 0 > min(values13(w, d))
    x, y, t = cut22_blocks(w, d)[-1][1:]
    assert y == t and x / t == F(1, 5) < F(1, d - 1)
    for d in (4, 5, 6):
        full = ppt_vertices(d)
        assert len(full) == 7
        for v in full:
            assert 9 * v[4] <= v[3]
            x, y, t = cut22_blocks(v, d)[-1][1:]
            assert t == 0 or (x / t, y / t) in {(F(0), F(0)), (F(1, 4), F(0)), (F(1, 2), F(1))}
    print("B3 ok: d=3, the block conditions of both cuts have exactly the vertices V1,...,V6;\n"
          "       d=5, (4,0,8,0,1)/13 is PPT for 2|2 with x=1/5 < 1/4 at y=1;\n"
          "       d=4,5,6, all cuts PPT: 7 vertices, antisymmetric blocks at product points")


# ---------------------------------------------------------------- C: five qubits
def check_five_qubits():
    n, d, lams, w = 5, 2, [(5,), (4, 1), (3, 2)], (3, 8, 20)
    # rho = sum_lambda w_lambda chi_lambda-sum / (31 * 120 * dim U_lambda); common factor 12
    rho = sum(a * (12 // unitary_dim(lam, d)) * class_sum(lam, np.eye(32, dtype=np.int64), n, d)
              for a, lam in zip(w, lams)).astype(object)
    assert np.trace(rho) == 31 * 120 * 12
    roots = {1: (0, 720, 2160, 2880), 2: (0, 720, 1080, 1800, 2160, 2880)}
    for k, rs in roots.items():
        X = partial_transpose(rho, 2 ** k, 2 ** (n - k))
        assert (X == X.T).all()
        Z = np.eye(32, dtype=np.int64).astype(object)
        for r in rs:
            Z = Z.dot(X - r * np.eye(32, dtype=np.int64).astype(object))
        assert not Z.any(), k
    # block Sym^2 x Sym^3: isotypic weights (1/3, 2/9, 4/9); partial transpose has rank 6
    u = [F(a, specht_dim(lam)) for a, lam in zip(w, lams)]
    assert [x / sum(u) for x in u] == [F(1, 3), F(2, 9), F(4, 9)]
    S2 = np.array([[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 1]], dtype=np.int64).T
    S3 = np.zeros((8, 4), dtype=np.int64)
    for i in range(8):
        S3[i, bin(i).count("1")] = 1
    I = np.kron(S2, S3).astype(object)
    X = I.T.dot(partial_transpose(rho, 4, 8)).dot(I)
    # The first transvectant phi_x chi_y - phi_y chi_x projects Sym^2 x Sym^3 to spin 3/2.
    # The conjugate of Sym^2 is identified with Sym^2 by e_1 -> y, e_2 -> -x.
    J = np.zeros((4, 12), dtype=np.int64)
    bin2, bin3 = (1, 2, 1), (1, 3, 3, 1)
    for i in range(3):
        for j in range(4):
            # the i-th column of S2 (sum of the words with i letters e_2) becomes
            # (-1)^i binomial(2,i) x^i y^(2-i); the j-th column of S3 is
            # binomial(3,j) x^(3-j) y^j
            pi, qi = i, 2 - i                      # exponents of x and y in phi
            pj, qj = 3 - j, j
            c = (-1) ** i * bin2[i] * bin3[j] * (pi * qj - qi * pj)
            if c:
                J[qi + qj - 1, i * 4 + j] += c
    G = [bin2[i] * bin3[j] for i in range(3) for j in range(4)]
    # density eigenvalues 5/36, 0, 1/12 of the partial transpose for J = 5/2, 3/2, 1/2
    u, v = F(-1, 36), F(1, 36)
    tq = [(F(3, 2), F(1, 2)), (F(-1), F(-2)), (F(-5, 2), F(5, 2))]
    assert [F(1, 12) + u * a + v * b for a, b in tq] == [F(1, 18), F(1, 18), F(2, 9)]
    assert [F(1, 12) - u * a + v * b for a, b in tq] == [F(5, 36), F(0), F(1, 12)]
    # columns of S2 x S3 have squared norms G, so the spin-3/2 subspace is spanned by
    # G^{-1} J^T, and the component vanishes iff X annihilates it
    N = np.array([[F(int(J[r, c]), G[c]) for r in range(4)] for c in range(12)], dtype=object)
    assert np.linalg.matrix_rank(J.astype(float)) == 4
    assert not X.dot(N).any()
    a, b = np.array([0, 0, 0, 1]), np.eye(8, dtype=np.int64)[0]
    v = np.kron(a, b)
    ws = [F(specht_dim(lam) * int(v @ class_sum(lam, v[:, None], n, d)[:, 0]), 120)
          for lam in lams]
    assert ws == [F(1, 10), F(2, 5), F(1, 2)]
    print("C ok: five qubits, (3,8,20)/31 is PPT for 1|4 and 2|3; the spin-3/2 part of the "
          "2|3 partial transpose vanishes; block weights (1/3,2/9,4/9) != (1/10,2/5,1/2)")


# ---------------------------------------------------------------- D: n = 6, d = 3
def one_copy(mu, k, d):
    """Isometry onto one copy of U_mu in (C^d)^{x k} (joint Jucys-Murphy eigenspace)."""
    U = basis(projector(mu, k, d))
    if k == 1:
        return U
    J = 0
    for b in range(1, k):
        for a in range(b):
            p = list(range(k))
            p[a], p[b] = b, a
            t = np.eye(d ** k).reshape((d,) * k + (-1,)).transpose(p + [k])
            J = J + 3.7 ** b * t.reshape(d ** k, -1)
    w, V = np.linalg.eigh(U.T @ J @ U)
    return U @ V[:, np.abs(w - w[0]) < 1e-7]


def check_six_qutrits():
    n, d = 6, 3
    lams = [lam for lam in partitions(n) if len(lam) <= d]
    norm = [factorial(n) * unitary_dim(lam, d) for lam in lams]
    blocks = []
    for k in (1, 2, 3):
        for m1 in partitions(k):
            for m2 in partitions(n - k):
                if len(m2) > d or (2 * k == n and m2 > m1):
                    continue
                U, V = one_copy(m1, k, d), one_copy(m2, n - k, d)
                I = np.kron(U, V)
                t = I.reshape((d,) * n + (-1,))
                acc = {}
                for p in permutations(range(n)):
                    c = cycle_type(p)
                    acc[c] = acc.get(c, 0) + t.transpose(p + (n,))
                acc = {c: I.T @ T.reshape(d ** n, -1) for c, T in acc.items()}
                Xs = [partial_transpose(sum(character(lam, c) * T for c, T in acc.items()) / q,
                                        U.shape[1], V.shape[1]) for lam, q in zip(lams, norm)]
                comm = max(np.abs(a @ b - b @ a).max() for a in Xs for b in Xs)
                blocks.append(((k, m1, m2), comm, np.array(Xs)))
    bad = [b for b in blocks if b[1] > 1e-9]
    assert [b[0] for b in bad] == [(3, (2, 1), (2, 1))]
    Y = bad[0][2]
    others = [b[2] for b in blocks if b[1] <= 1e-9]
    low = lambda Xs, w: np.linalg.eigvalsh(np.tensordot(w, Xs, 1))[0]
    w = np.array([2, 15, 27, 20, 10, 64, 7]) / 145
    rest, val = min(low(X, w) for X in others), low(Y, w)
    assert rest > -1e-12 and val < -1e-5, (rest, val)

    # boundary points near w on rays from the maximally mixed state
    centre = np.array([specht_dim(l) * unitary_dim(l, d) for l in lams]) / d ** n

    def boundary(direction):
        lo, hi = 0.0, 2.0
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if low(Y, centre + mid * direction) > 0 else (lo, mid)
        pt = centre + lo * direction
        return pt, min(pt.min(), min(low(X, pt) for X in others))

    best = None
    for _ in range(400):
        v = RNG.normal(size=len(lams))
        v -= v.mean()
        u = w - centre
        v *= 0.05 * np.linalg.norm(u) / np.linalg.norm(v)
        pts = [boundary(u + s * v) for s in (-1, 0, 1)]
        if min(m for _, m in pts) > 1e-7:
            chords = np.array([pts[1][0] - pts[0][0], pts[2][0] - pts[0][0]])
            sv = np.linalg.svd(chords)[1]
            best = max(best or 0, sv[1] / sv[0])
            if best > 1e-3:
                break
    assert best and best > 1e-3, best
    print(f"D ok: n=6, d=3, only the block [2,1]x[2,1] of 3|3 has noncommuting partial "
          f"transposes (max commutator {bad[0][1]:.1e});\n      it excludes (2,15,27,20,10,64,7)/145 "
          f"(min eigenvalue {val:.1e}) allowed by the other blocks; bent boundary, "
          f"ratio {best:.1e}")


if __name__ == "__main__":
    check_interlacing_formula()
    check_polytope()
    check_product_vectors()
    check_dual_conditions()
    check_vertices()
    check_five_qubits()
    check_six_qutrits()
    sys.exit(0)
