"""Floating-point search for activation_three_copy_witness.json (needs cvxpy); checked by verify_copy_number.py."""
import json
import cvxpy as cp
import numpy as np
import verify_copy_number as V

MARGIN, SCALE = 1e-3, 10 ** 5
basis = V.invariant_basis()
x = cp.Variable(len(basis))
w = cp.reshape(np.array([b.ravel() for b in basis]).T @ x, (27, 27), order="C")
cons, qs, size = [w + np.eye(27) >> 0], {}, 0
for cut in V.CUTS:
    maps, total, key = V.block_maps(cut), 0, "".join(str(i + 1) for i in cut)
    qs[key] = {}
    for lab in V.LABELS:
        ts = [maps[c] for c in lab]
        n = int(np.prod([t.shape[2] for t in ts]))
        rows = []
        for i, j in zip(*np.triu_indices(n)):
            e = np.zeros((n, n), np.int64)
            e[i, j] = e[j, i] = 1
            rows.append(V.pull_back(ts, e).ravel())
        rows = np.array(rows)
        s = np.abs(rows).max()
        if not s:
            continue
        q = cp.Variable((n, n), symmetric=True) if n > 1 else cp.Variable((1, 1))
        cons.append(q - MARGIN * np.eye(n) >> 0)
        iu = np.triu_indices(n)
        total = total + (rows / s).T @ cp.hstack([q[i, j] for i, j in zip(*iu)])
        qs[key]["".join(map(str, lab))] = (q, s, iu)
    p = w - cp.reshape(total, (27, 27), order="C")
    cons.append((p + p.T) / 2 - MARGIN * np.eye(27) >> 0)
prob = cp.Problem(cp.Minimize(cp.trace(w)), cons)
prob.solve(solver=cp.CLARABEL)
print(prob.status, "Tr W / 27 =", prob.value / 27)
L = SCALE * int(np.lcm.reduce([int(s) for d in qs.values() for _, s, _ in d.values()]))
out = {"note": "Omega_[31]^(x)3 on four qubits; W in the signed orbit basis, Q upper triangles",
       "W": [int(round(t * SCALE)) * (L // SCALE) for t in x.value],
       "Q": {k: {lab: [int(round(q.value[i, j] * SCALE)) * (L // SCALE) // int(s) for i, j in zip(*iu)]
                 for lab, (q, s, iu) in d.items()} for k, d in qs.items()}}
V.DATA.write_text(json.dumps(out, separators=(",", ":")) + "\n")
