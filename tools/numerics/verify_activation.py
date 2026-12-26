"""Exact checks for the multi-copy activation section.

1. regions and volumes (rational arithmetic),
2. rational two-copy witnesses for Omega_[22] and Omega_[211] (exact LDL^T).
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import math
import sys

import numpy as np
import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise SystemExit("Run without -O.")

DATA = Path(__file__).with_name("activation_two_copy_witness.json")
PERMS = list(permutations(range(4)))
PID = {q: i for i, q in enumerate(PERMS)}
INV = [PID[tuple(int(t) for t in np.argsort(q))] for q in PERMS]
WORDS = list(product(range(3), repeat=4))
POS = {x: i for i, x in enumerate(WORDS)}
SHAPES = ("[4]", "[31]", "[22]", "[211]")
CUTS = ((0,), (0, 1))


def unitary(q):
    m = np.zeros((81, 81), np.int64)
    for j, x in enumerate(WORDS):
        y = [0] * 4
        for k in range(4):
            y[q[k]] = x[k]
        m[POS[tuple(y)], j] = 1
    return m


US = [unitary(q) for q in PERMS]
CONJ = [[PID[tuple(g[q[g.index(i)]] for i in range(4))] for q in PERMS] for g in PERMS]


def cycle_type(q):
    left, out = set(range(4)), []
    while left:
        i = j = min(left)
        n = 0
        while j in left:
            left.remove(j)
            j, n = q[j], n + 1
        out.append(n)
    return tuple(sorted(out, reverse=True))


CHI = {(1, 1, 1, 1): (1, 3, 2, 3), (2, 1, 1): (1, 1, 0, -1), (2, 2): (1, -1, 2, -1),
       (3, 1): (1, 0, -1, 0), (4,): (1, -1, 0, 1)}
F_DIM, TRACE = (1, 3, 2, 3), (15, 45, 12, 9)


def coefficients(w):
    """rho(w) = sum_pi c_pi U_pi."""
    return [sum(w[k] * F(F_DIM[k] * CHI[cycle_type(q)][k], 24 * TRACE[k]) for k in range(4))
            for q in PERMS]


def partial_transpose(x, cut):
    axes = list(range(8))
    for i in cut:
        axes[i], axes[4 + i] = axes[4 + i], axes[i]
    return x.reshape((3,) * 8).transpose(axes).reshape(81, 81)


# ---------------------------------------------------------------- 1. regions and volumes
F_IN = [(24, 4, -15, 0), (6, -2, 3, 0), (2, 2, 5, 0), (0, 0, 3, -2), (0, 1, 0, -1), (0, 0, 3, 4), (0, 1, 0, 5)]
G_IN = [(9, -1, 0, 0), (1, 1, 0, 0), (0, 2, 9, -6), (0, 6, -9, -2), (0, 0, 0, 1), (0, 2, 5, 10)]
AXES = [tuple(int(i == j) for j in range(4)) for i in range(4)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(m):
    return F(*sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in map(F, r)] for r in m])
             .det().as_numer_denom())


def vertices(h):
    out = set()
    for t in combinations(h, 3):
        v = [(-1) ** j * det([[r[k] for k in range(4) if k != j] for r in t]) for j in range(4)]
        if sum(v):
            v = tuple(x / sum(v) for x in v)
            if all(dot(a, v) >= 0 for a in h):
                out.add(v)
    return sorted(out)


def volume(rows):
    """Volume relative to the simplex: cones from one vertex over the fanned facets."""
    h = list(dict.fromkeys(rows + AXES))
    vs = vertices(h)
    apex, total, seen = vs[0], F(0), set()
    for a in h:
        face = [v for v in vs if dot(a, v) == 0]
        if len(face) < 3 or apex in face or frozenset(face) in seen:
            continue
        seen.add(frozenset(face))
        x = np.array([[float(t) for t in v[:3]] for v in face])
        x -= x.mean(0)
        q = x @ np.linalg.svd(x)[2][:2].T
        face = [face[i] for i in np.argsort(np.arctan2(q[:, 1], q[:, 0]))]
        for i in range(1, len(face) - 1):
            total += abs(det([apex, face[0], face[i], face[i + 1]]))
    return total, vs


def check_regions():
    v22, x22 = volume(F_IN)
    v13, x13 = volume(G_IN)
    both, xall = volume(F_IN + G_IN)
    act = 1 - v22 - v13 + both
    assert (v22, v13, both) == (F(279, 1300), F(4023, 23920), F(34101, 370300))
    assert act == F(13657789, 19255600)
    assert len(xall) == 6
    short22 = [F_IN[i] for i in (0, 1, 3, 4)]
    short13 = [G_IN[i] for i in (0, 2, 3)]
    assert vertices(list(dict.fromkeys(short22 + AXES))) == x22
    assert vertices(list(dict.fromkeys(short13 + AXES))) == x13
    for k, w in enumerate(AXES):
        npt = min(dot(a, w) for a in F_IN) < 0 and min(dot(a, w) for a in G_IN) < 0
        assert npt == (k > 0)
    print(f"regions: activatable fraction {act} = {float(act):.4f}")


# ---------------------------------------------------------------- 2. two-copy witnesses
def integer_kernel(m):
    n = DomainMatrix([[QQ(int(x)) for x in r] for r in m], m.shape, QQ).nullspace()
    rows = []
    for r in n.to_Matrix().tolist():
        q = math.lcm(1, *[int(x.q) for x in r])
        rows.append([int(x * q) for x in r])
    return np.array(rows, dtype=object)


def highest_weight_spaces(cut):
    """Integer bases of the highest-weight spaces of U(3); factors in `cut` are dualised."""
    raising = []
    for a in (0, 1):
        r = np.zeros((81, 81), np.int64)
        for j, x in enumerate(WORDS):
            for k in range(4):
                y = list(x)
                if k in cut and x[k] == a:
                    y[k] = a + 1
                    r[POS[tuple(y)], j] -= 1
                if k not in cut and x[k] == a + 1:
                    y[k] = a
                    r[POS[tuple(y)], j] += 1
        raising.append(r)
    r = np.vstack(raising)
    weights = {}
    for j, x in enumerate(WORDS):
        t = tuple(sum((-1 if k in cut else 1) for k in range(4) if x[k] == a) for a in range(3))
        weights.setdefault(t, []).append(j)
    out, total, square = [], 0, 0
    for t, ix in sorted(weights.items()):
        if t[0] >= t[1] >= t[2]:
            n = integer_kernel(r[:, ix])
            if n.size:
                b = np.zeros((len(n), 81), np.int64)
                b[:, ix] = n.astype(np.int64)
                out.append(b)
                p, q = t[0] - t[1], t[1] - t[2]
                total += len(n) * (p + 1) * (q + 1) * (p + q + 2) // 2
                square += len(n) ** 2
    assert (total, square) == (81, 23)
    return out


def pair_orbits(cut=None):
    """Orbits on pairs (pi, sigma) under conjugation, exchange of the copies, and inversion."""
    group = range(24) if cut is None else [
        i for i, g in enumerate(PERMS)
        if {g[k] for k in cut} in (set(cut), set(range(4)) - set(cut))]
    seen, out = set(), []
    for a, b in product(range(24), repeat=2):
        if (a, b) not in seen:
            o = {(CONJ[g][x], CONJ[g][y]) for g in group
                 for x, y in ((a, b), (b, a), (INV[a], INV[b]), (INV[b], INV[a]))}
            seen |= o
            out.append(sorted(o))
    return out


def block_forms(cut, orbits):
    """Forms <q_a (x) q'_a', X^{T} q_b (x) q'_b'> for X = sum over an orbit of U_pi (x) U_sigma."""
    one = [np.array([q @ partial_transpose(u, cut) @ q.T for u in US]) for q in highest_weight_spaces(cut)]
    return [np.array([sum(np.kron(x[a], y[b]) for a, b in o) for o in orbits])
            for i, x in enumerate(one) for y in one[i:]]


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


def pair_moments(w):
    c = coefficients(w)
    gram = np.array([[int(np.sum(a * b)) for b in US] for a in US])
    return [sum(int(gram[INV[i], j]) * c[j] for j in range(24)) for i in range(24)]


def check_witnesses():
    data = json.loads(DATA.read_text())
    full = pair_orbits()
    sub = {cut: pair_orbits(cut) for cut in CUTS}
    index = {pair: i for i, o in enumerate(full) for pair in o}
    forms = {cut: (block_forms((), sub[cut]), block_forms(cut, sub[cut])) for cut in CUTS}
    trace = [int(np.trace(u)) for u in US]
    for shape, item in data["witnesses"].items():
        den, x = item["denominator"], item["W"]
        assert len(x) == len(full)
        for cut in CUTS:
            y = item["P"]["".join(str(i + 1) for i in cut)]
            assert len(y) == len(sub[cut])
            rest = [x[index[o[0]]] - t for o, t in zip(sub[cut], y)]
            for blocks, coef in zip(forms[cut], (y, rest)):
                for b in blocks:
                    assert positive_definite(np.tensordot(np.array(coef, dtype=object), b.astype(object), 1).tolist())
        m = pair_moments(AXES[SHAPES.index(shape)])
        value = sum(t * m[a] * m[b] for t, o in zip(x, full) for a, b in o) / den
        tr = F(sum(t * trace[a] * trace[b] for t, o in zip(x, full) for a, b in o), den)
        assert value == F(item["value"]) and value < 0 < tr
        print(f"Omega_{shape} x2: Tr W rho = {value}, Tr W = {tr}")


if __name__ == "__main__":
    todo = sys.argv[1:] or ["regions", "witnesses"]
    for name in todo:
        {"regions": check_regions, "witnesses": check_witnesses}[name]()
    print("OK")
