import Ppt.QI4QutritCacheHeavy

namespace Ppt

open scoped BigOperators

/-! ## Young-model biseparability: projector → state → polytope

**Main result**: every Young-diagonal state `ρ(w) = Σ w_λ Ω_λ`, `w ∈ Δ`, is biseparable
(`stateOfWeight4₃_young_bisep`).  The PPT condition is not used.

1. **Projectors**: each `Ω_λ` is a finite convex combination of product states
   (`youngProjector_bisep`, `YoungBisepCert.lean`).
2. **States**: `ρ(w)` is a convex combination of the `Ω_λ`.
3. **PPT polytope**: `PPPT ⊂ Δ`, hence `ρ(PPPT) ⊂ BISEP`.

The statements concern `81 × 81` complex matrices and the predicate `Biseparable4₃`
(convex hull of states separable across some bipartition), not only weight vectors. -/

/-- `ρ(Δ) ⊂ BISEP` for real weights: every convex combination of the four normalized Young
projectors is biseparable. -/
theorem young_simplex_bisep (w4 w31 w22 w211 : ℝ)
    (h4 : 0 ≤ w4) (h31 : 0 ≤ w31) (h22 : 0 ≤ w22) (h211 : 0 ≤ w211)
    (hsum : w4 + w31 + w22 + w211 = 1) :
    Biseparable4₃ (w4 • youngProjector YoungShape4.y4 + w31 • youngProjector YoungShape4.y31 +
      w22 • youngProjector YoungShape4.y22 + w211 • youngProjector YoungShape4.y211) :=
  biseparable4₃_convex4 _ _ _ _ _ _ _ _ h4 h31 h22 h211 hsum (youngProjector_bisep _)
    (youngProjector_bisep _) (youngProjector_bisep _) (youngProjector_bisep _)

/-- The same statement for the rational `Weight` structure. -/
theorem stateOfWeight4₃_young_bisep (w : Weight)
    (hsum : Weight.sum w = 1) (hn : Weight.nonneg w) :
    Biseparable4₃ (stateOfWeight4₃_young w) := by
  unfold stateOfWeight4₃_young
  apply young_simplex_bisep
  · exact_mod_cast hn.1
  · exact_mod_cast hn.2.1
  · exact_mod_cast hn.2.2.1
  · exact_mod_cast hn.2.2.2
  · have h := hsum; simp [Weight.sum] at h; exact_mod_cast h

/-- PPPT implies biseparable for the Young-projector model. -/
theorem pppt_state_biseparable4₃_young (w : Weight) (h : pppt w) :
    Biseparable4₃ (stateOfWeight4₃_young w) :=
  stateOfWeight4₃_young_bisep w h.1 h.2.1

end Ppt
