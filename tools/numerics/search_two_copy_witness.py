"""Search for two-copy witnesses with a symmetry-reduced semidefinite program (needs cvxpy).

    python3 search_two_copy_witness.py            write activation_two_copy_witness.json
    python3 search_two_copy_witness.py sample N   fraction of random activatable weights detected

W = P_M + Q_M^{T_M} with P_M, Q_M >= 0 for both cut types; such W is nonnegative on every mixture
of states that are PPT for one cut.  The output is rounded to rationals and is checked without
floating point by verify_activation.py.
"""
import json
import sys
from fractions import Fraction as F

import cvxpy as cp
import numpy as np

import verify_activation as A

FULL = A.pair_orbits()
SUB = {c: A.pair_orbits(c) for c in A.CUTS}
INDEX = {p: i for i, o in enumerate(FULL) for p in o}
LIFT = {c: np.eye(len(FULL))[[INDEX[o[0]] for o in SUB[c]]] for c in A.CUTS}


def scaled(cut, orbits):
    """Block forms in orthonormal coordinates."""
    qs = A.highest_weight_spaces(cut)
    inv = [np.linalg.inv(np.linalg.cholesky((q @ q.T).astype(float))) for q in qs]
    pairs = [np.kron(inv[i], inv[j]) for i in range(len(qs)) for j in range(i, len(qs))]
    return [np.array([l @ t @ l.T for t in b]) for l, b in zip(pairs, A.block_forms(cut, orbits))]


def operator_space(blocks, n):
    s = np.hstack([b.reshape(n, -1) for b in blocks])
    u, sv, _ = np.linalg.svd(s, full_matrices=False)
    return u[:, sv > 1e-9 * sv[0]]


BLOCKS = {c: (scaled((), SUB[c]), scaled(c, SUB[c])) for c in A.CUTS}
SPACE = operator_space(scaled((), FULL), len(FULL))
SUBSPACE = {c: operator_space(BLOCKS[c][0], len(SUB[c])) for c in A.CUTS}
TRACE = np.array([sum(np.trace(A.US[a]) * np.trace(A.US[b]) for a, b in o) for o in FULL], float)


def problem(margin):
    target = cp.Parameter(len(FULL))
    x = SPACE @ cp.Variable(SPACE.shape[1])
    ys, cons = {}, [(TRACE / 6561) @ x == 1]
    for c in A.CUTS:
        ys[c] = y = SUBSPACE[c] @ cp.Variable(SUBSPACE[c].shape[1])
        for blocks, v in zip(BLOCKS[c], (y, LIFT[c] @ x - y)):
            for b in blocks:
                m = b.shape[1]
                z = cp.reshape(b.reshape(len(b), -1).T @ v, (m, m), order="C")
                cons.append((z + z.T) / 2 >> margin * np.eye(m))
    return cp.Problem(cp.Minimize(target @ x), cons), target, x, ys


def objective(w):
    m = A.pair_moments(w)
    return np.array([float(sum(m[a] * m[b] for a, b in o)) for o in FULL]) / 6561


def main():
    den, out = 5000, {}
    prob, target, x, ys = problem(0.02)
    for shape in ("[22]", "[211]"):
        w = A.AXES[A.SHAPES.index(shape)]
        target.value = objective(w)
        prob.solve(solver=cp.CLARABEL)
        xi = [round(float(t) * den) for t in x.value]
        m = A.pair_moments(w)
        value = sum(t * m[a] * m[b] for t, o in zip(xi, FULL) for a, b in o) / den
        out[shape] = {"denominator": den, "W": xi, "value": str(value),
                      "P": {"".join(str(i + 1) for i in c): [round(float(t) * den) for t in ys[c].value]
                            for c in A.CUTS}}
    A.DATA.write_text(json.dumps({
        "description": "W = sum_o W_o/den sum_{(pi,sigma) in o} U_pi (x) U_sigma; orbits as in pair_orbits()",
        "witnesses": out}, indent=1) + "\n")


def sample(n):
    prob, target, _, _ = problem(0.0)
    rng, active, found, failed = np.random.default_rng(1), 0, 0, 0
    for w in rng.dirichlet([1] * 4, n):
        if min(A.dot(a, w) for a in A.F_IN) < 0 and min(A.dot(a, w) for a in A.G_IN) < 0:
            active += 1
            target.value = objective([F(float(t)) for t in w])
            try:
                prob.solve(solver=cp.CLARABEL)
                found += prob.value < -1e-6
            except cp.error.SolverError:
                failed += 1
    print(f"{n} weights, {active} activatable, {found} detected with two copies, {failed} solver failures")


if __name__ == "__main__":
    sample(int(sys.argv[2])) if sys.argv[1:2] == ["sample"] else main()
