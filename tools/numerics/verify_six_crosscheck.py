"""Independent checks on the six-qutrit matrices (SymPy, exact integers).

Use contents and the sum of transpositions plus 31 times the sum of
3-cycles. This step does not use the character formula. Then test PSD by
the signs of det(t I + H), without using any Schur-complement pivots.
"""

from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from sympy import Matrix
from sympy.polys.matrices import DomainMatrix
from verify_six_ppt import lam, lin, matrices, mul, pt_blocks, v

if not __debug__:
    raise SystemExit("Run without -O.")


def dimensions(shape):
    boxes = [(i, j) for i, row in enumerate(shape) for j in range(row)]
    hooks = prod(shape[i] - j + sum(m > j for m in shape[i + 1 :]) for i, j in boxes)
    contents = [j - i for i, j in boxes]
    degree = factorial(6) // hooks
    gl = prod(3 + c for c in contents) // hooks
    return degree * gl, sum(contents) + 31 * (sum(c * c for c in contents) - 15)


def crosscheck(words, a, b):
    dim, nodes = zip(*(dimensions(p) for p in lam))
    assert sum(dim) == 729 and len(set(nodes)) == len(lam)
    ix = {w: i for i, w in enumerate(words)}
    # For each multiset of six letters, one word suffices by S6 equivariance.
    for root in combinations_with_replacement(range(3), 6):
        indices = [i for i, w in enumerate(words) if tuple(sorted(w)) == root]
        n = len(indices)
        local = {i: k for k, i in enumerate(indices)}
        op = [[0] * n for _ in indices]
        for k, i in enumerate(indices):
            for length, weight in ((2, 1), (3, 31)):
                for sites in combinations(range(6), length):
                    for r in range(1, length):
                        w = list(words[i])
                        for j, pos in enumerate(sites):
                            w[pos] = words[i][sites[(j + r) % length]]
                        op[k][local[ix[tuple(w)]]] += weight
        Z = Matrix(op)
        eye = Matrix.eye(n)
        for mat, scores in (
            (a, [504 * 20 * x for x in v]),
            (b, [0, 0, 0, 7200, 0, 0, 0]),
        ):
            out = Matrix.zeros(n, 1)
            for i, val in enumerate(scores):
                if not val:
                    continue
                col = eye[:, 0]
                for j, other in enumerate(nodes):
                    if i != j:
                        col = (Z * col - other * col) / (nodes[i] - other)
                out += val * col / dim[i]
            assert list(out) == [mat[i][indices[0]] for i in indices]


def main():
    words, a, b = matrices()
    crosscheck(words, a, b)
    print("PASS: both matrices from independent central interpolation.")
    for cut, expected in enumerate((681, 621, 656), 1):
        rank = 0
        for A, B in pt_blocks(words, a, b, cut):
            if cut == 3:
                # 504 M and 18 B_3. The identity term drops from the commutator.
                C = lin(mul(A, B), mul(B, A), 1, -1)
                # Check a positive multiple of M + C_phys^* C_phys/20.
                A = lin(A, mul(list(zip(*C)), C), 20 * 504 * 18**2, 1)
            H = Matrix(A)
            assert H == H.T
            poly = DomainMatrix.from_Matrix(-H).charpoly()
            assert all(x >= 0 for x in poly)
            rank += max(i for i, x in enumerate(poly) if x)
        assert rank == expected
        print("PASS: characteristic polynomials for cut", cut, "rank", rank)


if __name__ == "__main__":
    main()
