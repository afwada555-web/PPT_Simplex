#!/usr/bin/env python3
"""Integer check of prop:finite-product-decomposition (sections/bisep/unified_proof.tex).

Each unnormalized Young projector P_lambda on (C^3)^{x4} equals a positive rational
combination of T(|psi><psi|), psi an integer product vector across a cut and T the average
over the 125 phase matrices D(a)^{x4}, D(a) = diag(z^{a_k}), z = exp(2 pi i/5).

The vectors are generated here from the formulas in the TeX statement; the list in
lean_ppt/Ppt/YoungBisepCert.lean is not read.  Only the standard library is used and all
arithmetic is on Python integers.
"""
from itertools import permutations, product

IDX = list(product(range(3), repeat=4))
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
ONE = (1, 1, 1)
PAIRS = [(0, 1), (0, 2), (1, 2)]
CUTS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        n = 0
        while i not in seen:
            seen.add(i)
            i, n = p[i], n + 1
        if n:
            out.append(n)
    return tuple(sorted(out, reverse=True))


# (f^lambda, character by cycle type)
CHAR = {
    "4": (1, {(1, 1, 1, 1): 1, (2, 1, 1): 1, (2, 2): 1, (3, 1): 1, (4,): 1}),
    "31": (3, {(1, 1, 1, 1): 3, (2, 1, 1): 1, (2, 2): -1, (3, 1): 0, (4,): -1}),
    "22": (2, {(1, 1, 1, 1): 2, (2, 1, 1): 0, (2, 2): 2, (3, 1): -1, (4,): 0}),
    "211": (3, {(1, 1, 1, 1): 3, (2, 1, 1): -1, (2, 2): -1, (3, 1): 0, (4,): 1}),
}
RANK = {"4": 15, "31": 45, "22": 12, "211": 9}


def projector24(shape):
    """24 * P_lambda as a sparse integer matrix."""
    f, chi = CHAR[shape]
    m = {}
    for p in permutations(range(4)):
        c = f * chi[cycle_type(p)]
        for i in IDX:
            key = (tuple(i[p[k]] for k in range(4)), i)
            m[key] = m.get(key, 0) + c
    return {k: v for k, v in m.items() if v}


def tensor(*vs):
    return {i: v for i in product(range(3), repeat=len(vs))
            if (v := eval_product(vs, i))}


def eval_product(vs, i):
    r = 1
    for v, k in zip(vs, i):
        r *= v[k]
    return r


def wedge(w, v):
    return {(x, y): w[x] * v[y] - v[x] * w[y] for x in range(3) for y in range(3)
            if w[x] * v[y] != v[x] * w[y]}


def place(f, X, g, Y):
    out = {}
    for x, a in f.items():
        for y, b in g.items():
            i = [0] * 4
            for pos, s in list(zip(X, x)) + list(zip(Y, y)):
                i[pos] = s
            out[tuple(i)] = a * b
    return out


def certificate(shape):
    """(denominator, [(coefficient, product vector)])."""
    out = []
    if shape == "4":
        fam = [(108, e) for e in E] + [(27, add(E[a], E[b])) for a, b in PAIRS]
        fam += [(12, ONE)] + [(1, add(ONE, e)) for e in E]
        return 432, [(c, tensor(v, v, v, v)) for c, v in fam]
    if shape == "31":
        fam = [(1, ONE, e) for e in E] + [(3, e, ONE) for e in E]
        for a, b in PAIRS:
            c = 3 - a - b
            fam += [(1, add(E[a], E[b]), E[c]), (2, add(E[a], E[b]), E[a])]
        for c, w, v in fam:
            for X, Y in CUTS:
                for P, Q in ((X, Y), (Y, X)):
                    out.append((c, place(wedge(w, v), P, tensor(w, w), Q)))
        return 32, out
    if shape == "22":
        for e in E:
            for X, Y in CUTS:
                out.append((1, place(wedge(ONE, e), X, wedge(ONE, e), Y)))
        return 12, out
    eps = {p: sign(p) for p in permutations(range(3))}
    for k in range(4):
        rest = tuple(j for j in range(4) if j != k)
        for a in range(3):
            out.append((1, place({(a,): 1}, (k,), eps, rest)))
    return 8, out


def occ(i):
    return tuple(i.count(k) for k in range(3))


def torus_sum(atoms):
    """sum_A c_A T(|psi_A><psi_A|): T keeps entries with equal occupation numbers.

    T multiplies entry (i, j) by prod_k (1/5) sum_a z^{a (occ_k(i) - occ_k(j))}, which is 1
    if all differences vanish and 0 otherwise, because |occ_k(i) - occ_k(j)| <= 4 < 5.
    """
    m = {}
    for c, psi in atoms:
        for i, x in psi.items():
            for j, y in psi.items():
                if occ(i) == occ(j):
                    m[i, j] = m.get((i, j), 0) + c * x * y
    return {k: v for k, v in m.items() if v}


def main():
    for shape in CHAR:
        den, atoms = certificate(shape)
        lhs = {k: den * v for k, v in projector24(shape).items()}
        rhs = {k: 24 * v for k, v in torus_sum(atoms).items()}
        assert lhs == rhs, shape
        trace = sum(c * sum(x * x for x in psi.values()) for c, psi in atoms)
        assert trace == den * RANK[shape], shape
        print(f"[{shape}] {len(atoms)} product vectors, denominator {den}, "
              f"rank {RANK[shape]}: identity holds on all 81x81 entries")
    print("PASS")


if __name__ == "__main__":
    main()
