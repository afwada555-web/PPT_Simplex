import Lean

/-!
# `kernel_decide`

Kernel-only evaluation of decidable propositions.  The proof term is
`of_decide_eq_true (Eq.refl true)`; the elaborator does not evaluate the instance, the kernel
does when the declaration is added.  No axiom is involved, in contrast to `native_decide`,
which adds `Lean.ofReduceBool`.
-/

namespace Ppt

/-- `kernel_decide` closes a decidable goal by letting the kernel alone evaluate the
`Decidable` instance.  Unlike `native_decide` it adds no axiom. -/
elab "kernel_decide" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let p ← Lean.instantiateMVars (← g.getType)
    let inst ← Lean.Meta.synthInstance (Lean.mkApp (Lean.mkConst ``Decidable) p)
    let rfl' := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.levelOne])
      (Lean.mkConst ``Bool) (Lean.mkConst ``true)
    g.assign (Lean.mkApp3 (Lean.mkConst ``of_decide_eq_true) p inst rfl')

end Ppt
