# Lean 4 formalization

Lean 4.9.1 / Mathlib v4.9.1.

## Main statements

| Statement | Declaration | File |
|---|---|---|
| Every real convex combination of the four normalized Young projectors on (C^3)^{⊗4} is biseparable | `young_simplex_bisep` | `Ppt/QI4QutritYoungBisep.lean` |
| The same for weights satisfying the PPT inequalities | `pppt_state_biseparable4₃_young` | `Ppt/QI4QutritYoungBisep.lean` |
| Each normalized Young projector is biseparable | `youngProjector_bisep` | `Ppt/YoungBisepCert.lean` |
| Idempotency, symmetry and trace of the Young projectors | `youngProjectorRawRat_idempotent`, … | `Ppt/YoungAlgebra.lean` |
| PPT polytope ⊂ convex hull of six atom weights | `pppt_subset_bisep` | `Ppt/Bisep.lean` |
| Six vertices, swap value 66/115 | | `Ppt/Vertices.lean`, `Ppt/Witness.lean` |

`Biseparable4₃` is the convex hull of the states separable across one of the seven
bipartitions of four qutrits.

Not formalized: that the inequalities `f_i, g_j ≥ 0` are equivalent to positivity of the
partial transposes, the full-separability bound `Tr(S ρ) ≥ 2/3`, and the Haar twirl.

## Build

```bash
lake exe cache get
```

```bash
lake build
```

`Ppt/AxiomAudit.lean` is part of the build. It fails if a declaration depends on an axiom
other than `propext`, `Classical.choice` and `Quot.sound`, so `sorry` and `native_decide`
are rejected. New modules must be imported from `Ppt.lean`; otherwise they are not checked.
