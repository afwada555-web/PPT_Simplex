# Symbolic verification of Young-sector witnesses

This directory is **purely symbolic**.  All arithmetic is performed with
`sympy` rationals or exact algebraic numbers.  Any float encountered during
parsing or evaluation triggers an immediate error.

## Workflow

1. Run the numerical exploration layer (e.g. `explore_numeric/find_witness_numeric.py`)
   to produce `explore_numeric/hints/witness_hint.json` and
   `explore_numeric/results/candidate_points_numeric.csv`.
2. Run `PYTHONPATH=src python -m verify_symbolic.rationalize_witness` to promote
   the numerical witness coefficients into exact rationals.  The script aborts
   if any entry cannot be rationalized cleanly.
3. Run `PYTHONPATH=src python -m verify_symbolic.verify_symbolic_witness` to
   perform the exact checks:
   - prove the rational witness is non-negative on a conservative separable
     region; and
   - certify a strictly negative value on a PPT-consistent point supplied by the
     numerical stage.

Only after both scripts succeed do we obtain a mathematically decisive witness
for PPT entanglement.  The numerical hints alone **never** constitute evidence.
