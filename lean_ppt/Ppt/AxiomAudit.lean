import Ppt.QI4QutritYoungBisep
import Ppt.Witness
import Ppt.BrauerPolytope
import Ppt.SigmaPPT
import Ppt.SpectrahedronExt
import Ppt.TexGen

/-!
# Axiom audit

The build fails if a declaration of this library depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.  In particular `sorry` (`sorryAx`) and `native_decide`
(`Lean.ofReduceBool`) are rejected.
-/

open Lean Elab Command

/-- Auxiliary constants written by the code generator (`_cstage1`, `_spec_3`, `_elambda_1`, …).
They are not part of any proof and are skipped. -/
private def isCompilerAux : Name → Bool
  | .str p s =>
      ["_cstage", "_spec", "_elambda", "_lambda", "_rarg", "_closed", "_boxed", "_at",
        "_unsafe_rec", "_neutral"].any (·.isPrefixOf s) || isCompilerAux p
  | .num p _ => isCompilerAux p
  | .anonymous => false

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut st : CollectAxioms.State := {}
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`Ppt).isPrefixOf env.header.moduleNames[i.toNat]! && !isCompilerAux c then
        n := n + 1
        st := ((CollectAxioms.collect c).run env).run st |>.2
  let bad := st.axioms.toList.filter (fun a => !allowed.contains a)
  if n = 0 then throwError "axiom audit: no declaration found"
  unless bad.isEmpty do throwError "axiom audit: forbidden axioms {bad}"
  logInfo m!"axiom audit: {n} declarations, axioms {st.axioms.toList}"

#print axioms Ppt.young_simplex_bisep
#print axioms Ppt.pppt_state_biseparable4₃_young
