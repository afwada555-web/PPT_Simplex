"""Verify a nonpolyhedral two-parameter cone section for six qutrits.

This is a self-contained check with integers only, using Python >=3.10.
Use normal Python, not -O. See the manuscript for the proof after these identities.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product

if not __debug__:
    raise SystemExit("Assertions are essential. Do not run with -O.")
N = 6
lam = [(6, 0, 0), (5, 1, 0), (4, 2, 0), (4, 1, 1), (3, 3, 0), (3, 2, 1), (2, 2, 2)]
v = [2, 15, 27, 20, 10, 64, 7]


def gl_dim(p):
    a, b, c = p
    return (a - b + 1) * (a - c + 2) * (b - c + 1) // 2


def cycles(perm):
    unseen = set(range(len(perm)))
    key = []
    while unseen:
        i = min(unseen)
        c = 0
        while i in unseen:
            unseen.remove(i)
            i = perm[i]
            c += 1
        key.append(c)
    return tuple(sorted(key, reverse=True))


@lru_cache(None)
def character(p, cyc):
    # Frobenius coefficient: [x^(p+delta)] Delta(x) prod_{l in cyc} sum_i x_i^l.
    delta = (2, 1, 0)
    coeff = Counter()
    for perm in permutations(range(3)):
        sign = (-1) ** (3 - len(cycles(perm)))
        coeff[tuple(delta[i] for i in perm)] += sign
    for l in cyc:
        nxt = Counter()
        for m, y in coeff.items():
            for j in range(3):
                e = list(m)
                e[j] += l
                nxt[tuple(e)] += y
        coeff = nxt
    return coeff[tuple(x + y for x, y in zip(p, delta))]


@lru_cache(None)
def coeffs(cyc):
    h = [character(p, cyc) for p in lam]
    # A0=504 A, B0=18 B for A=20 sum(v_i Omega_i), B=400 Omega_[411].
    assert all(14 * x % gl_dim(p) == 0 for p, x in zip(lam, v))
    return sum((14 * x // gl_dim(p)) * z for p, x, z in zip(lam, v, h)), h[3]


def matrices():
    words = list(product(range(3), repeat=N))
    ix = {a: i for i, a in enumerate(words)}
    M = [[0] * 729 for _ in words]
    D = [[0] * 729 for _ in words]
    for p in permutations(range(N)):
        c, d = coeffs(cycles(p))
        for i, w in enumerate(words):
            j = ix[tuple(w[a] for a in p)]
            M[i][j] += c
            D[i][j] += d
    assert trace(M) == 504 * 2900 and trace(D) == 18 * 400
    assert sum(x * x for row in D for x in row) == (18 * 40) ** 2
    return words, M, D


def trace(A):
    return sum(r[i] for i, r in enumerate(A))


def lin(A, B, c=1, d=1):
    return [[c * x + d * y for x, y in zip(r, s)] for r, s in zip(A, B)]


def mul(A, B):
    # Unbounded integers throughout, including accumulation.
    bt = list(zip(*B))
    return [[sum(map(int.__mul__, r, c)) for c in bt] for r in A]


def check_psd(M):
    # Symmetric fraction-free Schur complements. A zero pivot needs a zero row.
    T = [r[:] for r in M]
    n = len(T)
    assert T == list(map(list, zip(*T)))
    prev = 1
    rank = 0
    for k in range(n):
        a = T[k][k]
        assert a >= 0
        if a == 0:
            assert not any(T[k][k:])
            continue
        rank += 1
        for i in range(k + 1, n):
            x = T[i][k]
            for j in range(i, n):
                w, r = divmod(a * T[i][j] - x * T[k][j], prev)
                assert r == 0
                T[i][j] = T[j][i] = w
        prev = a
    return rank


def pt_blocks(words, M, D, k):
    # Color differences split the computational basis into orthogonal blocks.
    blocks = defaultdict(list)
    for i, w in enumerate(words):
        label = tuple(w[k:].count(j) - w[:k].count(j) for j in range(3))
        blocks[label].append(i)
    b = 3 ** (N - k)
    for i in range(729):
        for j in range(729):
            if M[i][j] or D[i][j]:
                assert sorted(words[i]) == sorted(words[j])
    for inds in blocks.values():
        # Position i = alpha*b + beta. PT swaps alpha and gamma.
        def restrict(T, inds=inds):
            return [
                [T[(j // b) * b + i % b][(i // b) * b + j % b] for j in inds]
                for i in inds
            ]

        yield restrict(M), restrict(D)


def check():
    words, M, D = matrices()
    for k in (1, 2, 3):
        sizes = []
        rank = trP = trA = trH = 0
        for A, B in pt_blocks(words, M, D, k):
            n = len(A)
            sizes.append(n)
            if k < 3:
                rank += check_psd(A)
                continue
            I = [[int(i == j) for j in range(n)] for i in range(n)]
            H = lin(B, I, 1, -18)
            C = lin(mul(A, H), mul(H, A), 1, -1)
            assert all(x % 2016 == 0 for r in C for x in r)
            C = [[x // 2016 for x in r] for r in C]
            P = mul(list(map(list, zip(*C))), C)  # 405 times the orthogonal projection
            assert mul(P, P) == lin(P, P, 405, 0)
            PA, PH = mul(P, A), mul(P, H)
            assert PA == mul(A, P) and PH == mul(H, P)
            assert mul(PA, A) == lin(P, P, 504**2, 0)
            assert mul(PH, H) == lin(P, P, 6 * 18**2, 0)
            assert lin(mul(PA, H), mul(PH, A)) == lin(P, P, 2 * 504 * 18, 0)
            trP += trace(P)
            trA += trace(PA)
            trH += trace(PH)
            # A_original + projection >= 0 after multiplication by 504*405.
            rank += check_psd(lin(A, P, 405, 504))
        assert sum(sizes) == 729
        assert (len(sizes), max(sizes), rank) == [
            (33, 80, 681),
            (36, 80, 621),
            (37, 93, 656),
        ][k - 1]
        print(
            "cut",
            k,
            "|",
            6 - k,
            "blocks",
            len(sizes),
            "max size",
            max(sizes),
            "PSD verified, rank",
            rank,
        )
        if k == 3:
            assert (trP, trA, trH) == (405 * 64, 0, 0)
            print("Projection rank", trP // 405, "both restricted traces vanish.")
    print("PASS: all identities and PSD checks. No numerical eigenvalue tests.")


if __name__ == "__main__":
    check()
