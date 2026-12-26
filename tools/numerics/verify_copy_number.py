"""Exact checks for the number of copies needed for GME activation.

points : weights of the product vectors used for the interior condition, and the two inclusions,
two    : the product decomposition of Omega_[31]^{(x)2} (moments of permutation operators),
three  : rational witness for Omega_[31]^{(x)3} on four qubits (exact LDL^T).
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path
import json
import sys

import numpy as np
import sympy as sp

if not __debug__:
    raise SystemExit("Run without -O.")

DATA = Path(__file__).with_name("activation_three_copy_witness.json")
PERMS = list(permutations(range(4)))
PID = {q: i for i, q in enumerate(PERMS)}
INV = [PID[tuple(q.index(i) for i in range(4))] for q in PERMS]
CHI = {(1, 1, 1, 1): (1, 3, 2, 3), (2, 1, 1): (1, 1, 0, -1), (2, 2): (1, -1, 2, -1),
       (3, 1): (1, 0, -1, 0), (4,): (1, -1, 0, 1)}
CUTS = ((0,), (0, 1))


def cycle_type(q):
    left, out = set(range(4)), []
    while left:
        j, n = min(left), 0
        while j in left:
            left.remove(j)
            j, n = q[j], n + 1
        out.append(n)
    return tuple(sorted(out, reverse=True))


def compose(a, b):
    return PID[tuple(PERMS[a][PERMS[b][i]] for i in range(4))]


def unitaries(d):
    words = list(product(range(d), repeat=4))
    pos = {x: i for i, x in enumerate(words)}
    out = []
    for q in PERMS:
        m = np.zeros((d ** 4, d ** 4), np.int64)
        for j, x in enumerate(words):
            y = [0] * 4
            for k in range(4):
                y[q[k]] = x[k]
            m[pos[tuple(y)], j] = 1
        out.append(m)
    return out


def ket(terms, d=3):
    """Integer vector from {word: coefficient}."""
    v = np.zeros(d ** 4, np.int64)
    for word, c in terms.items():
        v[int(word, d)] += c
    return v


# ---------------------------------------------------------------- weights of product vectors
def weights(v, us):
    m = [int(v @ u @ v) for u in us]
    n = int(v @ v)
    return tuple(sum(F(CHI[cycle_type(q)][k] * CHI[(1, 1, 1, 1)][k] * t, 24 * n)
                     for q, t in zip(PERMS, m)) for k in range(4))


def check_points():
    us = unitaries(3)
    half = F(1, 2)
    a = {"01": 1, "10": -1}

    def join(x, y):
        return {p + q: c * e for p, c in x.items() for q, e in y.items()}

    table = [  # vectors that are products across 12|34
        (join(a, {"02": 1, "20": -1}), (0, 0, half, half)), (join(a, {"22": 1}), (0, half, 0, half)),
        (join(a, a), (0, 0, 1, 0)), (join(a, {"00": 1}), (0, 1, 0, 0)), ({"0000": 1}, (1, 0, 0, 0)),
        # products across 123|4
        (join(a, {"01": 1}), (0, half, half, 0)),
        ({"0120": 1, "1200": 1, "2010": 1, "1020": -1, "0210": -1, "2100": -1}, (0, 0, 0, 1))]
    for terms, w in table:
        assert weights(ket(terms), us) == w
    print("points: 7 product vectors have the stated weights")


# ---------------------------------------------------------------- two copies of Omega_[31]
def check_two():
    us = unitaries(3)
    p, q = ket({"0100": 1, "0010": -1}), ket({"0100": 1, "0010": 1, "0001": -2})
    e, f = ket({"0100": 1, "1000": -1}), ket({"0001": 1, "0010": -1})
    # (weight, squared norm, list of (coefficient, squared scale, first copy, second copy))
    # p/sqrt2 and q/sqrt6 are unit vectors; pp/2 +- qq/6 and (pq-qp)/sqrt12 have squared norm 2
    terms = [(F(1, 6), F(4), [(F(1), e, f)]),
             (F(1, 4), F(24), [(F(1), p, q), (F(-1), q, p)]),
             (F(1, 6), F(2), [(F(1, 2), p, p), (F(1, 6), q, q)]),
             (F(5, 12), F(2), [(F(1, 2), p, p), (F(-1, 6), q, q)])]
    assert sum(t[0] for t in terms) == 1
    names = {id(v): v for t in terms for x in t[2] for v in x[1:]}
    mom = {(i, j): [int(v @ u @ w) for u in us] for i, v in names.items() for j, w in names.items()}
    m = [[F(0)] * 24 for _ in range(24)]
    for w, n, vec in terms:
        norm = sum(a * b * mom[id(x), id(y)][0] * mom[id(s), id(t)][0] for a, x, s in vec for b, y, t in vec)
        assert norm == n
        for a, x, s in vec:
            for b, y, t in vec:
                for i, j in product(range(24), repeat=2):
                    m[i][j] += w / n * a * b * mom[id(x), id(y)][i] * mom[id(s), id(t)][j]
    conj = [[compose(compose(g, s), INV[g]) for s in range(24)] for g in range(24)]
    target = [F(CHI[cycle_type(s)][1], 3) for s in PERMS]
    for i, j in product(range(24), repeat=2):
        # Tr(Omega U_s) = chi(s)/f
        assert sum(m[c[i]][c[j]] for c in conj) / 24 == target[i] * target[j]
    print("two copies: product decomposition of Omega_[31]^(x)2 holds")


# ---------------------------------------------------------------- three copies of Omega_[31]
def tetrahedral():
    """[31] as signed permutation matrices: S4 permutes four vertices of a cube."""
    vert = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    out = []
    for q in PERMS:
        m = sum(np.outer(vert[q[i]], vert[i]) for i in range(4))
        assert not np.any(m % 4)
        out.append(m // 4)
    assert all(np.array_equal(out[a] @ out[b], out[compose(a, b)]) for a in range(24) for b in range(24))
    assert all(int(np.trace(m)) == CHI[cycle_type(q)][1] for q, m in zip(PERMS, out))
    return out


def partial_transpose(x, cut, d=2):
    axes = list(range(8))
    for i in cut:
        axes[i], axes[4 + i] = axes[4 + i], axes[i]
    return x.reshape((d,) * 8).transpose(axes).reshape(d ** 4, d ** 4)


def highest_weights(cut):
    """Integer bases of the SU(2) highest-weight spaces, factors in `cut` being dualised."""
    words = list(product(range(2), repeat=4))
    r = np.zeros((16, 16), np.int64)
    for j, x in enumerate(words):
        for k in range(4):
            y, a = list(x), (0 if k in cut else 1)
            if x[k] == a:
                y[k] = 1 - a
                r[words.index(tuple(y)), j] += -1 if k in cut else 1
    out = []
    for z in (0, 2, 4):
        ix = [j for j, x in enumerate(words)
              if sum((1 - 2 * x[k]) * (-1 if k in cut else 1) for k in range(4)) == z]
        rows = []
        for v in sp.Matrix(r[:, ix]).nullspace():
            v = v * sp.ilcm(1, *[t.q for t in v])
            rows.append([int(t) for t in v])
        b = np.zeros((len(rows), 16), np.int64)
        b[:, ix] = rows
        out.append(b)
    assert [len(b) for b in out] == [2, 3, 1]
    return out


def block_maps(cut):
    """T[i,j] = V (E_ij)^{T_M} V^t for the 24-fold matrix units E_ij = sum_g R(g)_ij U_g."""
    us, rs = unitaries(2), tetrahedral()
    e = np.array([[sum(int(r[i, j]) * u for r, u in zip(rs, us)) for j in range(3)] for i in range(3)])
    assert np.array_equal(e[0, 1] @ e[1, 2], 8 * e[0, 2]) and not np.any(e[0, 1] @ e[0, 2])
    return [np.array([[v @ partial_transpose(e[i, j], cut) @ v.T for j in range(3)] for i in range(3)])
            for v in highest_weights(cut)]


def pull_back(ts, q):
    """Sum over the orders of the copies of <q, T(x)T(x)T> as a 27 x 27 matrix."""
    s = [t.shape[2] for t in ts]
    x = np.asarray(q).reshape(s + s)
    for c, t in enumerate(ts):          # contract the axes of copy c, append (i,j)
        x = np.tensordot(x, t.astype(x.dtype), axes=([0, 3 - c], [2, 3]))
    x = x.transpose(0, 2, 4, 1, 3, 5)
    return sum(x.transpose(list(o) + [3 + k for k in o]) for o in permutations(range(3))).reshape(27, 27)


def invariant_basis():
    """Signed orbit sums of symmetric matrix units on (R^3)^{(x)3} under S4 and the copies."""
    acts = []
    for r in tetrahedral():
        m = np.kron(np.kron(r, r), r)
        for o in permutations(range(3)):
            acts.append(m[np.arange(27).reshape(3, 3, 3).transpose(o).ravel()])
    acts = [(np.abs(m).argmax(0), m.sum(0)) for m in acts]
    seen, out = set(), []
    for a, b in product(range(27), repeat=2):
        if (a, b) not in seen:
            m = np.zeros((27, 27), np.int64)
            for p, s in acts:
                for x, y in ((a, b), (b, a)):
                    m[p[x], p[y]] += s[x] * s[y]
                    seen.add((int(p[x]), int(p[y])))
            if m.any():
                out.append(m // np.gcd.reduce(np.abs(m[m != 0])))
    return out


LABELS = list(combinations_with_replacement(range(3), 3))


def positive_definite(m):
    m = [list(map(F, r)) for r in m]
    n = len(m)
    assert all(m[i][j] == m[j][i] for i in range(n) for j in range(i))
    for k in range(n):
        if m[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            c = m[i][k] / m[k][k]
            if c:
                for j in range(k, n):
                    m[i][j] -= c * m[k][j]
    return True


def symmetric(flat, n):
    m = np.zeros((n, n), dtype=object)
    m[np.triu_indices(n)] = flat
    return m + np.triu(m, 1).T


def check_three():
    data = json.loads(DATA.read_text())
    basis = invariant_basis()
    assert len(basis) == len(data["W"])
    w = sum(int(c) * b.astype(object) for c, b in zip(data["W"], basis))
    for cut in CUTS:
        maps, rest = block_maps(cut), w.copy()
        for lab, flat in data["Q"]["".join(str(i + 1) for i in cut)].items():
            ts = [maps[int(c)] for c in lab]
            q = symmetric([int(t) for t in flat], int(np.prod([t.shape[2] for t in ts])))
            assert positive_definite(q)
            rest = rest - pull_back(ts, q)
        assert positive_definite(rest)
    trace = sum(int(w[i, i]) for i in range(27))
    assert trace < 0
    print(f"three copies: Tr W = {trace} < 0, so Omega_[31]^(x)3 is not a PPT mixture")


if __name__ == "__main__":
    for name in sys.argv[1:] or ["points", "two", "three"]:
        {"points": check_points, "two": check_two, "three": check_three}[name]()
    print("OK")
