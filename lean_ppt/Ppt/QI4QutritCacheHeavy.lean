import Ppt.QI4QutritCacheHeavy1
import Ppt.QI4QutritCacheHeavy2
import Ppt.YoungAlgebra
import Ppt.YoungBisepCert

namespace Ppt

open scoped BigOperators ComplexOrder Matrix

/-! ## Heavy Cached Computations for QI4Qutrit

Vertex decompositions into atom weights, and the operator-level properties of the Young
projectors derived from `YoungAlgebra` (idempotency, symmetry, trace) and `YoungBisepCert`
(biseparability). -/

set_option maxHeartbeats 800000

@[simp] lemma card_S4_nat : Fintype.card S4 = 24 := by
  simpa [S4] using (Fintype.card_perm (α := Fin 4))

@[simp] lemma card_S4_rat : (Fintype.card S4 : Rat) = 24 := by
  exact_mod_cast card_S4_nat

/-! ### Vertex decompositions into atom convex combinations -/

lemma wV1_young_decomp :
    wV1 = ((26 : Rat) / 35) • w_e01_antisym02 + ((9 : Rat) / 35) • w_e01_phi_diag := by
  ext <;> norm_num [wV1, w_e01_antisym02, w_e01_phi_diag]

lemma wV2_young_decomp :
    wV2 =
      ((3 : Rat) / 115) • w_e00_e00 +
      ((128 : Rat) / 161) • w_e01_antisym02 +
      ((144 : Rat) / 805) • w_e01_phi_diag := by
  ext <;> norm_num [wV2, w_e00_e00, w_e01_antisym02, w_e01_phi_diag]

lemma wV3_young_decomp :
    wV3 =
      ((27 : Rat) / 49) • w_e00_antisym01 +
      ((9 : Rat) / 49) • w_sym01_phi_diag +
      ((13 : Rat) / 49) • w_antisym01_antisym01 := by
  ext <;> norm_num [wV3, w_e00_antisym01, w_sym01_phi_diag, w_antisym01_antisym01]

lemma wV4_young_decomp :
    wV4 =
      ((14 : Rat) / 161) • w_e00_e01 +
      ((102 : Rat) / 161) • w_e01_antisym01 +
      ((45 : Rat) / 161) • w_sym01_phi_diag := by
  ext <;> norm_num [wV4, w_e00_e01, w_e01_antisym01, w_sym01_phi_diag]

lemma wV5_young_decomp :
    wV5 = ((1 : Rat) / 4) • w_e00_e00 + ((3 : Rat) / 4) • w_e00_antisym01 := by
  ext <;> norm_num [wV5, w_e00_e00, w_e00_antisym01]

lemma wV6_young_decomp : wV6 = w_e00_e00 := by
  ext <;> norm_num [wV6, w_e00_e00]

/-! ### Derived Young Projector Properties -/

lemma youngProjectorRaw_idempotent (s : YoungShape4) :
    youngProjectorRaw s * youngProjectorRaw s = youngProjectorRaw s := by
  have hmap :=
    congrArg (fun M => M.map (Rat.castHom ℂ)) (youngProjectorRawRat_idempotent s)
  calc
    youngProjectorRaw s * youngProjectorRaw s
        = (youngProjectorRawRat s).map (Rat.castHom ℂ) *
            (youngProjectorRawRat s).map (Rat.castHom ℂ) := rfl
    _ = (youngProjectorRawRat s * youngProjectorRawRat s).map (Rat.castHom ℂ) := by
            simpa using
              (Matrix.map_mul (L := youngProjectorRawRat s)
                (M := youngProjectorRawRat s) (f := Rat.castHom ℂ)).symm
    _ = (youngProjectorRawRat s).map (Rat.castHom ℂ) := by
            simpa using hmap
    _ = youngProjectorRaw s := rfl

lemma youngProjectorRaw_isHermitian (s : YoungShape4) :
    (youngProjectorRaw s).IsHermitian := by
  classical
  have htrans : (youngProjectorRawRat s)ᵀ = youngProjectorRawRat s :=
    youngProjectorRawRat_transpose s
  have hsemiconj : Function.Semiconj (Rat.castHom ℂ) star star := by
    intro x
    simp
  calc
    (youngProjectorRaw s)ᴴ
        = (youngProjectorRawRat s)ᴴ.map (Rat.castHom ℂ) := by
            simpa [youngProjectorRaw] using
              (Matrix.conjTranspose_map (A := youngProjectorRawRat s)
                (f := Rat.castHom ℂ) hsemiconj).symm
    _ = (youngProjectorRawRat s)ᵀ.map (Rat.castHom ℂ) := by
            simp
    _ = (youngProjectorRawRat s).map (Rat.castHom ℂ) := by
            simpa [htrans]
    _ = youngProjectorRaw s := rfl

lemma youngProjectorTraceRat_pos (s : YoungShape4) : 0 < (youngProjectorTraceRat s : ℝ) := by
  cases s <;> norm_num [youngProjectorTraceRat]

lemma youngProjector_isDensity (s : YoungShape4) : IsDensity (youngProjector s) := by
  have hherm_raw : (youngProjectorRaw s).IsHermitian := youngProjectorRaw_isHermitian s
  have hidem_raw : youngProjectorRaw s * youngProjectorRaw s = youngProjectorRaw s :=
    youngProjectorRaw_idempotent s
  have hpsd_raw : (youngProjectorRaw s).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (A := youngProjectorRaw s)
    have hherm_raw_eq : (youngProjectorRaw s)ᴴ = youngProjectorRaw s := by
      simpa [Matrix.IsHermitian] using hherm_raw
    have hEq : (youngProjectorRaw s)ᴴ * youngProjectorRaw s = youngProjectorRaw s := by
      simpa [hherm_raw_eq] using hidem_raw
    simpa [hEq] using h
  have hpos : 0 < (youngProjectorTraceRat s : ℝ) := youngProjectorTraceRat_pos s
  have hnonneg : 0 <= (1 : ℝ) / (youngProjectorTraceRat s : ℝ) :=
    le_of_lt (one_div_pos.mpr hpos)
  have hherm :
      (youngProjector s).IsHermitian :=
    isHermitian_smul_real ((1 : ℝ) / (youngProjectorTraceRat s : ℝ)) hherm_raw
  have hpsd :
      (youngProjector s).PosSemidef :=
    posSemidef_smul_real ((1 : ℝ) / (youngProjectorTraceRat s : ℝ)) hnonneg hpsd_raw
  have htrace : Matrix.trace (youngProjector s) = 1 := by
    cases s <;> simp [youngProjector, youngProjectorTraceRat, trace_youngProjectorRaw,
      Matrix.trace_smul]
  exact ⟨hherm, hpsd, htrace⟩

lemma youngProjector_isHermitian (s : YoungShape4) :
    (youngProjector s).IsHermitian := (youngProjector_isDensity s).1

lemma youngProjector_posSemidef (s : YoungShape4) :
    (youngProjector s).PosSemidef := (youngProjector_isDensity s).2.1

lemma youngProjector_trace (s : YoungShape4) :
    Matrix.trace (youngProjector s) = 1 := (youngProjector_isDensity s).2.2

/-! ### Bundled properties for Young projectors -/

structure YoungProjectorProps (s : YoungShape4) : Prop where
  raw_idempotent : youngProjectorRaw s * youngProjectorRaw s = youngProjectorRaw s
  raw_isHermitian : (youngProjectorRaw s).IsHermitian
  isHermitian : (youngProjector s).IsHermitian
  posSemidef : (youngProjector s).PosSemidef
  trace_one : Matrix.trace (youngProjector s) = 1

lemma youngProjectorProps (s : YoungShape4) : YoungProjectorProps s := by
  refine ⟨youngProjectorRaw_idempotent s, youngProjectorRaw_isHermitian s, ?_, ?_, ?_⟩
  · exact youngProjector_isHermitian s
  · exact youngProjector_posSemidef s
  · exact youngProjector_trace s

lemma isDensity_sum4 {n : Type*} [Fintype n]
    (a b c d : ℝ) (rho1 rho2 rho3 rho4 : Matrix n n ℂ)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hd : 0 <= d)
    (hsum : a + b + c + d = 1)
    (h1 : IsDensity rho1) (h2 : IsDensity rho2)
    (h3 : IsDensity rho3) (h4 : IsDensity rho4) :
    IsDensity (a • rho1 + b • rho2 + c • rho3 + d • rho4) := by
  classical
  obtain ⟨hh1, hp1, ht1⟩ := h1
  obtain ⟨hh2, hp2, ht2⟩ := h2
  obtain ⟨hh3, hp3, ht3⟩ := h3
  obtain ⟨hh4, hp4, ht4⟩ := h4
  have hherm : (a • rho1 + b • rho2 + c • rho3 + d • rho4).IsHermitian :=
    (((isHermitian_smul_real a hh1).add (isHermitian_smul_real b hh2)).add
      (isHermitian_smul_real c hh3)).add (isHermitian_smul_real d hh4)
  refine ⟨hherm, ⟨hherm, ?_⟩, ?_⟩
  · intro x
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
      Matrix.dotProduct_add, Matrix.dotProduct_smul]
    exact add_nonneg (add_nonneg (add_nonneg
      (smul_nonneg ha (hp1.2 x)) (smul_nonneg hb (hp2.2 x)))
      (smul_nonneg hc (hp3.2 x))) (smul_nonneg hd (hp4.2 x))
  · simp only [map_add, Matrix.trace_add, Matrix.trace_smul, ht1, ht2, ht3, ht4]
    rw [← add_smul, ← add_smul, ← add_smul, hsum, one_smul]

lemma stateOfWeight4₃_young_isDensity
    (w : Weight) (hsum : Weight.sum w = 1) (hn : Weight.nonneg w) :
    IsDensity (stateOfWeight4₃_young w) := by
  unfold stateOfWeight4₃_young
  apply isDensity_sum4
  · exact_mod_cast hn.1
  · exact_mod_cast hn.2.1
  · exact_mod_cast hn.2.2.1
  · exact_mod_cast hn.2.2.2
  · have h := hsum; simp [Weight.sum] at h; exact_mod_cast h
  all_goals exact youngProjector_isDensity _

/-! ### Young projector biseparability

Each normalized Young projector `Ω_λ` is a finite convex combination of product states
(`youngProjectorRaw_eq_cert`, `youngProjector_bisep` in `YoungBisepCert.lean`).  The average over
the diagonal torus of `U(3)` is replaced by a sum over fifth roots of unity, so neither Haar
integration nor Schur–Weyl duality is used. -/

lemma youngProjector_bisep_y4 : Biseparable4₃ (youngProjector YoungShape4.y4) :=
  youngProjector_bisep _
lemma youngProjector_bisep_y31 : Biseparable4₃ (youngProjector YoungShape4.y31) :=
  youngProjector_bisep _
lemma youngProjector_bisep_y22 : Biseparable4₃ (youngProjector YoungShape4.y22) :=
  youngProjector_bisep _
lemma youngProjector_bisep_y211 : Biseparable4₃ (youngProjector YoungShape4.y211) :=
  youngProjector_bisep _

end Ppt
