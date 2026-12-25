#!/usr/bin/env python3
"""Checks for thm:column-criterion (sections/bisep/column_criterion.tex).

Statement: the normalized Young projector Omega_lambda on (C^d)^{x n} is a mixture of pure
states that factorize over blocks of sizes pi  <=>  the columns of lambda can be grouped
into blocks with sums pi.

A  (integers)  the column vector psi_lambda satisfies P_lambda psi_lambda = psi_lambda
B  (integers)  depth = number of rows, separability number = number of columns, and
               "every lambda with at most d rows has two columns" <=> d < n
C  (floating)  alternating maximization of <psi|P_lambda|psi> over type-pi product vectors:
               the maximum reaches 1 exactly for the pi allowed by the criterion
D  (floating)  n = 3: P_[2,1] - 2 P_[1,1,1] is nonnegative on states that factorize as 1|2,
               (necessity of 2 w_111 <= w_21), and e_0 x (e_1 ^ e_2) has weights
               (0, 2/3, 1/3), the third vertex of that region (sufficiency)

C is a local search.  It gives lower bounds on the maxima, so for the excluded pi it is
evidence and not a proof; the proof is in the TeX file.
"""
import sys
from functools import lru_cache
from itertools import permutations
from math import factorial

import numpy as np

EXACT = [(2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 3)]
SEARCH = [(3, 2), (3, 3), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3)]
RESTARTS, SWEEPS = 8, 150


def partitions(n, largest=None):
    largest = largest or n
    if n == 0:
        yield ()
        return
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def conjugate(lam):
    return tuple(sum(x > i for x in lam) for i in range(lam[0]))


def groups_into(cols, blocks):
    """Can the numbers in cols be divided into groups whose sums are blocks?"""
    if not cols:
        return all(b == 0 for b in blocks)
    return any(groups_into(cols[1:], blocks[:i] + (b - cols[0],) + blocks[i + 1:])
               for i, b in enumerate(blocks) if b >= cols[0])


@lru_cache(None)
def character(lam, mu):
    """Murnaghan--Nakayama rule in terms of first-column hook lengths."""
    if not mu:
        return 1
    length = len(lam)
    beta = [lam[i] + length - 1 - i for i in range(length)]
    total = 0
    for x in beta:
        y = x - mu[0]
        if y >= 0 and y not in beta:
            sign = (-1) ** sum(y < z < x for z in beta)
            new = sorted([z for z in beta if z != x] + [y], reverse=True)
            shape = tuple(v for v in (new[j] - (length - 1 - j) for j in range(length)) if v)
            total += sign * character(shape, mu[1:])
    return total


def cycle_type(p):
    seen, out = set(), []
    for i in range(len(p)):
        c = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            c += 1
        if c:
            out.append(c)
    return tuple(sorted(out, reverse=True))


def class_sum(lam, vectors, n, d):
    """sum_p chi_lambda(p) U(p) applied to an array of shape (d^n, k)."""
    t = vectors.reshape((d,) * n + (-1,))
    out = np.zeros_like(t)
    for p in permutations(range(n)):
        c = character(lam, cycle_type(p))
        if c:
            out = out + c * np.transpose(t, p + (n,))
    return out.reshape(vectors.shape)


def epsilon(k, d):
    """Unnormalized e_1 ^ ... ^ e_k with integer entries."""
    t = np.zeros((d,) * k, dtype=np.int64)
    for p in permutations(range(k)):
        t[p] = (-1) ** sum(p[i] > p[j] for i in range(k) for j in range(i + 1, k))
    return t.ravel()


def check_column_vectors():
    for n, d in EXACT:
        for lam in partitions(n):
            if len(lam) > d:
                continue
            psi = np.ones(1, dtype=np.int64)
            for c in conjugate(lam):
                psi = np.kron(psi, epsilon(c, d))
            dim = character(lam, (1,) * n)
            lhs = dim * class_sum(lam, psi[:, None], n, d)[:, 0]
            assert (lhs == factorial(n) * psi).all(), (n, d, lam)
    print("A ok: P_lambda psi_lambda = psi_lambda for (n,d) in", EXACT)


def check_corollaries(nmax=9):
    for n in range(2, nmax + 1):
        lams = list(partitions(n))
        for lam in lams:
            allowed = [pi for pi in lams if groups_into(conjugate(lam), pi)]
            assert min(pi[0] for pi in allowed) == len(lam)
            assert max(len(pi) for pi in allowed) == lam[0]
        for d in range(1, nmax + 2):
            bisep = all(any(len(pi) == 2 and groups_into(conjugate(lam), pi) for pi in lams)
                        for lam in lams if len(lam) <= d)
            assert bisep == (d < n), (n, d)
    print(f"B ok: depth, separability number and d < n for n = 2..{nmax}")


def projector(lam, n, d):
    dim = character(lam, (1,) * n)
    return dim / factorial(n) * class_sum(lam, np.eye(d ** n), n, d)


def max_overlap(P, pi, d, rng):
    best = 0.0
    for _ in range(RESTARTS):
        phi = [rng.normal(size=d ** k) + 1j * rng.normal(size=d ** k) for k in pi]
        phi = [x / np.linalg.norm(x) for x in phi]
        old = 0.0
        for _ in range(SWEEPS):
            for j in range(len(pi)):
                A = np.ones((1, 1))
                for i, x in enumerate(phi):
                    A = np.kron(A, np.eye(d ** pi[i]) if i == j else x[:, None])
                w, V = np.linalg.eigh(A.conj().T @ (P @ A))
                phi[j] = V[:, -1]
            if w[-1] - old < 1e-11:
                break
            old = w[-1]
        best = max(best, w[-1])
    return best


def check_search():
    rng = np.random.default_rng(0)
    for n, d in SEARCH:
        gap = 1.0
        for lam in partitions(n):
            if len(lam) > d:
                continue
            P = projector(lam, n, d)
            for pi in partitions(n):
                if len(pi) == 1:
                    continue
                best = max_overlap(P, pi, d, rng)
                allowed = groups_into(conjugate(lam), pi)
                assert (best > 1 - 1e-7) == allowed, (n, d, lam, pi, best)
                if not allowed:
                    gap = min(gap, 1 - best)
        print(f"C ok: (n,d)=({n},{d}), smallest gap over excluded types {gap:.4f}")


def check_three_parties():
    for d in (3, 4):
        W = projector((2, 1), 3, d) - 2 * projector((1, 1, 1), 3, d)
        A = np.kron(np.eye(d)[:, :1], np.eye(d * d))      # U^{x3} moves the 1st factor to e_0
        low = np.linalg.eigvalsh(A.T @ W @ A)[0]
        assert abs(low) < 1e-10, (d, low)
        psi = np.zeros((d, d, d))
        psi[0, 1, 2], psi[0, 2, 1] = 2 ** -0.5, -(2 ** -0.5)
        psi = psi.ravel()
        w = [psi @ projector(lam, 3, d) @ psi for lam in ((3,), (2, 1), (1, 1, 1))]
        assert np.allclose(w, [0, 2 / 3, 1 / 3], atol=1e-12), (d, w)
        print(f"D ok: d={d}, min over 1|2 product states = {low:.1e}, "
              "third vertex (0, 2/3, 1/3)")


if __name__ == "__main__":
    check_column_vectors()
    check_corollaries()
    check_search()
    check_three_parties()
    sys.exit(0)
