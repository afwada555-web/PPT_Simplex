import Ppt.QI4Qutrit

/-!
# The biseparable cone and finite phase averages

* `BisepCone ρ`: `ρ` is a nonnegative multiple of a biseparable state.
* `bisepCone_vecMulVec`: `|ψ⟩⟨ψ|` lies in the cone when `ψ` is a product vector across a cut.
* `phase_average`: averaging over `u = diag(ζ^{k₀}, ζ^{k₁}, ζ^{k₂})`, `ζ = e^{2πi/5}`,
  `k ∈ (ℤ/5)³`, acting as `u^{⊗4}`, keeps the matrix entries whose row and column indices have
  equal occupation numbers and annihilates the others.  This finite sum replaces the integral
  over the diagonal torus of `U(3)`.
-/

namespace Ppt

open scoped BigOperators ComplexOrder Matrix
open Kronecker

noncomputable section

/-! ### Biseparable states are density matrices -/

lemma biseparable4₃_isDensity (rho : QState4₃) (h : Biseparable4₃ rho) : IsDensity rho := by
  induction h with
  | sep p rho hsep =>
      have hden := @separableGen_isDensity (Left₃ p) (Right₃ p) (instFintypeLeft₃ p)
        (instFintypeRight₃ p) (instDecidableEqLeft₃ p) (instDecidableEqRight₃ p) _ hsep
      have := @isDensity_reindex _ _
        (@instFintypeProd _ _ (instFintypeLeft₃ p) (instFintypeRight₃ p)) _
        (equivOfPartition₃ p).symm _ hden
      simpa [reindexToPartition₃] using this
  | convex a b rho1 rho2 ha hb hsum _ _ ih1 ih2 =>
      exact isDensity_convex a b rho1 rho2 ha hb hsum ih1 ih2

/-! ### The cone -/

/-- Nonnegative multiples of biseparable states. -/
def BisepCone (rho : QState4₃) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∃ rho' : QState4₃, Biseparable4₃ rho' ∧ rho = t • rho'

lemma bisepCone_of_bisep {rho : QState4₃} (h : Biseparable4₃ rho) : BisepCone rho :=
  ⟨1, zero_le_one, rho, h, (one_smul ℝ rho).symm⟩

lemma bisepCone_zero : BisepCone 0 :=
  ⟨0, le_rfl, diagPure (0, 0, 0, 0),
    Biseparable4₃.sep _ _ (diagPure_separable_p12_34 0 0 0 0), (zero_smul ℝ _).symm⟩

lemma bisepCone_smul {rho : QState4₃} (a : ℝ) (ha : 0 ≤ a) (h : BisepCone rho) :
    BisepCone (a • rho) := by
  obtain ⟨t, ht, r, hr, rfl⟩ := h
  exact ⟨a * t, mul_nonneg ha ht, r, hr, smul_smul a t r⟩

lemma bisepCone_add {rho1 rho2 : QState4₃} (h1 : BisepCone rho1) (h2 : BisepCone rho2) :
    BisepCone (rho1 + rho2) := by
  obtain ⟨s, hs, r1, hr1, rfl⟩ := h1
  obtain ⟨t, ht, r2, hr2, rfl⟩ := h2
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | hpos
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simpa [hs0, ht0] using bisepCone_zero
  · have hne : s + t ≠ 0 := ne_of_gt hpos
    refine ⟨s + t, hpos.le, (s / (s + t)) • r1 + (t / (s + t)) • r2,
      Biseparable4₃.convex _ _ _ _ (div_nonneg hs hpos.le) (div_nonneg ht hpos.le)
        (by field_simp) hr1 hr2, ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]

lemma bisepCone_sum {ι : Type*} (s : Finset ι) (f : ι → QState4₃)
    (h : ∀ i ∈ s, BisepCone (f i)) : BisepCone (∑ i in s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bisepCone_zero
  | insert ha ih =>
      rw [Finset.sum_insert ha]
      exact bisepCone_add (h _ (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma bisepCone_list_sum (l : List QState4₃) (h : ∀ r ∈ l, BisepCone r) : BisepCone l.sum := by
  induction l with
  | nil => simpa using bisepCone_zero
  | cons a l ih =>
      rw [List.sum_cons]
      exact bisepCone_add (h a (List.mem_cons_self _ _))
        (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- A trace-one element of the cone is a biseparable state. -/
lemma biseparable_of_cone {rho : QState4₃} (h : BisepCone rho) (htr : Matrix.trace rho = 1) :
    Biseparable4₃ rho := by
  obtain ⟨t, _, r, hr, rfl⟩ := h
  have h1 := (biseparable4₃_isDensity r hr).2.2
  rw [Matrix.trace_smul, h1] at htr
  have ht : t = 1 := by
    have : (t : ℂ) = 1 := by simpa using htr
    exact_mod_cast this
  simpa [ht] using hr

/-! ### Pure product vectors -/

/-- `|v⟩⟨v|`. -/
def ketBra {n : Type*} (v : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec v (star v)

lemma ketBra_apply {n : Type*} (v : n → ℂ) (i j : n) : ketBra v i j = v i * star (v j) := rfl

lemma ketBra_posSemidef {n : Type*} [Fintype n] (v : n → ℂ) : (ketBra v).PosSemidef := by
  have hA : ketBra v = (Matrix.of fun i (_ : Fin 1) => v i) *
      (Matrix.of fun i (_ : Fin 1) => v i)ᴴ := by
    ext i j; simp [ketBra_apply, Matrix.mul_apply]
  rw [hA]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma trace_ketBra {n : Type*} [Fintype n] (v : n → ℂ) :
    Matrix.trace (ketBra v) = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp [Matrix.trace, ketBra_apply, Complex.mul_conj]

lemma normSq_sum_pos {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    0 < ∑ i, Complex.normSq (v i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.2 hi⟩

lemma ketBra_normalized_isDensity {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    IsDensity ((∑ i, Complex.normSq (v i))⁻¹ • ketBra v) := by
  have hpos := normSq_sum_pos hv
  have hpsd := posSemidef_smul_real _ (inv_nonneg.2 hpos.le) (ketBra_posSemidef v)
  refine ⟨hpsd.1, hpsd, ?_⟩
  rw [Matrix.trace_smul, trace_ketBra, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel hpos.ne', Complex.ofReal_one]

/-- The 4-qutrit vector `F ⊗ G` across the cut `p`. -/
def cutProd (p : Bipartition4₃) (F : Left₃ p → ℂ) (G : Right₃ p → ℂ) : Idx4₃ → ℂ :=
  fun i => F (equivOfPartition₃ p i).1 * G (equivOfPartition₃ p i).2

/-- `|F⊗G⟩⟨F⊗G|` is a nonnegative multiple of a product state (nonzero factors). -/
lemma ketBra_prod_eq {α β : Type*} [Fintype α] [Fintype β] {F : α → ℂ} {G : β → ℂ}
    (hF : F ≠ 0) (hG : G ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ rho : Matrix (α × β) (α × β) ℂ, SeparableStateGen rho ∧
      ketBra (fun x : α × β => F x.1 * G x.2) = t • rho := by
  have hf := normSq_sum_pos hF
  have hg := normSq_sum_pos hG
  refine ⟨(∑ i, Complex.normSq (F i)) * ∑ i, Complex.normSq (G i),
    mul_nonneg hf.le hg.le, _, SeparableStateGen.prod _ _ (ketBra_normalized_isDensity hF)
        (ketBra_normalized_isDensity hG), ?_⟩
  ext i j
  have hf' : ((∑ i, Complex.normSq (F i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hg' : ((∑ i, Complex.normSq (G i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [ketBra_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Complex.real_smul, star_mul', Complex.ofReal_mul, Complex.ofReal_inv]
  generalize ((∑ i, Complex.normSq (F i) : ℝ) : ℂ) = x at hf' ⊢
  generalize ((∑ i, Complex.normSq (G i) : ℝ) : ℂ) = y at hg' ⊢
  field_simp
  ring

/-- `|F⊗G⟩⟨F⊗G|` lies in the biseparable cone. -/
theorem bisepCone_cutProd (p : Bipartition4₃) (F : Left₃ p → ℂ) (G : Right₃ p → ℂ) :
    BisepCone (ketBra (cutProd p F G)) := by
  rcases eq_or_ne F 0 with hF | hF
  · have : ketBra (cutProd p F G) = 0 := by
      ext i j; simp [ketBra_apply, cutProd, hF]
    rw [this]; exact bisepCone_zero
  rcases eq_or_ne G 0 with hG | hG
  · have : ketBra (cutProd p F G) = 0 := by
      ext i j; simp [ketBra_apply, cutProd, hG]
    rw [this]; exact bisepCone_zero
  obtain ⟨t, ht, r, hr, h⟩ := @ketBra_prod_eq (Left₃ p) (Right₃ p) (instFintypeLeft₃ p)
    (instFintypeRight₃ p) F G hF hG
  refine ⟨t, ht, _, Biseparable4₃.sep p _ (separableAcross_of_unindex_gen p r hr), ?_⟩
  ext i j
  have := congrFun (congrFun h (equivOfPartition₃ p i)) (equivOfPartition₃ p j)
  simpa [ketBra_apply, cutProd, unindexFromPartition₃] using this

/-! ### Finite phase averages -/

/-- Occupation number of level `a` in the index `i`. -/
def occ (a : Fin 3) (i : Idx4₃) : ℕ :=
  (if i.1 = a then 1 else 0) + (if i.2.1 = a then 1 else 0) +
    (if i.2.2.1 = a then 1 else 0) + (if i.2.2.2 = a then 1 else 0)

lemma occ_le (a : Fin 3) (i : Idx4₃) : occ a i ≤ 4 := by
  unfold occ; split_ifs <;> norm_num

/-- `ζ = e^{2πi/5}`. -/
def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))

lemma zeta5_prim : IsPrimitiveRoot zeta5 5 := Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- The phase `ζ^{k_a}` on level `a`. -/
def lvl (k : Fin 3 → Fin 5) (a : Fin 3) : ℂ := zeta5 ^ (k a : ℕ)

/-- Phase of `u_k^{⊗4}` on the basis vector `i`. -/
def phase4 (k : Fin 3 → Fin 5) (i : Idx4₃) : ℂ :=
  lvl k i.1 * lvl k i.2.1 * lvl k i.2.2.1 * lvl k i.2.2.2

def phaseL (k : Fin 3 → Fin 5) : (p : Bipartition4₃) → Left₃ p → ℂ
  | Bipartition4₃.p1_234 => fun x => lvl k x
  | Bipartition4₃.p2_134 => fun x => lvl k x
  | Bipartition4₃.p3_124 => fun x => lvl k x
  | Bipartition4₃.p4_123 => fun x => lvl k x
  | Bipartition4₃.p12_34 => fun x => lvl k x.1 * lvl k x.2
  | Bipartition4₃.p13_24 => fun x => lvl k x.1 * lvl k x.2
  | Bipartition4₃.p14_23 => fun x => lvl k x.1 * lvl k x.2

def phaseR (k : Fin 3 → Fin 5) : (p : Bipartition4₃) → Right₃ p → ℂ
  | Bipartition4₃.p1_234 => fun x => lvl k x.1 * lvl k x.2.1 * lvl k x.2.2
  | Bipartition4₃.p2_134 => fun x => lvl k x.1 * lvl k x.2.1 * lvl k x.2.2
  | Bipartition4₃.p3_124 => fun x => lvl k x.1 * lvl k x.2.1 * lvl k x.2.2
  | Bipartition4₃.p4_123 => fun x => lvl k x.1 * lvl k x.2.1 * lvl k x.2.2
  | Bipartition4₃.p12_34 => fun x => lvl k x.1 * lvl k x.2
  | Bipartition4₃.p13_24 => fun x => lvl k x.1 * lvl k x.2
  | Bipartition4₃.p14_23 => fun x => lvl k x.1 * lvl k x.2

lemma phase_split (k : Fin 3 → Fin 5) (p : Bipartition4₃) (i : Idx4₃) :
    phaseL k p (equivOfPartition₃ p i).1 * phaseR k p (equivOfPartition₃ p i).2 =
      phase4 k i := by
  cases p <;> simp only [phaseL, phaseR, phase4, equivOfPartition₃, Equiv.coe_fn_mk] <;> ring

lemma lvl_eq_prod (k : Fin 3 → Fin 5) (x : Fin 3) :
    lvl k x = ∏ a : Fin 3, (zeta5 ^ (if x = a then 1 else 0)) ^ (k a : ℕ) := by
  fin_cases x <;> simp [Fin.prod_univ_three, lvl]

lemma phase4_eq_prod (k : Fin 3 → Fin 5) (i : Idx4₃) :
    phase4 k i = ∏ a : Fin 3, (zeta5 ^ occ a i) ^ (k a : ℕ) := by
  simp only [phase4, lvl_eq_prod, ← Finset.prod_mul_distrib, ← mul_pow, ← pow_add, occ]

lemma sum_phase_one (m n : ℕ) (hm : m ≤ 4) (hn : n ≤ 4) :
    ∑ r : Fin 5, (zeta5 ^ m) ^ (r : ℕ) * star ((zeta5 ^ n) ^ (r : ℕ)) =
      if m = n then 5 else 0 := by
  have hz : zeta5 ≠ 0 := zeta5_prim.ne_zero (by norm_num)
  have hnorm : Complex.abs zeta5 = 1 := by
    simpa using zeta5_prim.norm'_eq_one (by norm_num)
  have hstar : star zeta5 = zeta5⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_abs, hnorm]; simp
  have hterm : ∀ r : Fin 5, (zeta5 ^ m) ^ (r : ℕ) * star ((zeta5 ^ n) ^ (r : ℕ)) =
      (zeta5 ^ m * (zeta5 ^ n)⁻¹) ^ (r : ℕ) := by
    intro r
    rw [star_pow, star_pow, hstar, mul_pow, inv_pow]
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun r => (zeta5 ^ m * (zeta5 ^ n)⁻¹) ^ r) 5]
  split_ifs with h
  · subst h
    simp [mul_inv_cancel (pow_ne_zero m hz)]
  · have hne : zeta5 ^ m * (zeta5 ^ n)⁻¹ ≠ 1 := by
      intro h1
      have h2 : zeta5 ^ m = zeta5 ^ n := by
        have := mul_inv_eq_one₀ (pow_ne_zero n hz) |>.1 h1
        exact this
      exact h (zeta5_prim.pow_inj (by omega) (by omega) h2)
    have h5 : (zeta5 ^ m * (zeta5 ^ n)⁻¹) ^ 5 = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm n, pow_mul, pow_mul,
        zeta5_prim.pow_eq_one]
      simp
    rw [geom_sum_eq hne, h5]
    simp

/-- `i` and `j` have the same occupation numbers. -/
def sameOcc (i j : Idx4₃) : Prop := ∀ a : Fin 3, occ a i = occ a j

instance (i j : Idx4₃) : Decidable (sameOcc i j) := by unfold sameOcc; infer_instance

theorem phase_average (i j : Idx4₃) :
    ∑ k : Fin 3 → Fin 5, phase4 k i * star (phase4 k j) = if sameOcc i j then 125 else 0 := by
  have h : ∀ k : Fin 3 → Fin 5, phase4 k i * star (phase4 k j) =
      ∏ a : Fin 3, ((zeta5 ^ occ a i) ^ (k a : ℕ) * star ((zeta5 ^ occ a j) ^ (k a : ℕ))) := by
    intro k
    rw [phase4_eq_prod, phase4_eq_prod, star_prod, Finset.prod_mul_distrib]
  simp only [h]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset (Fin 5)))
    (fun a r => (zeta5 ^ occ a i) ^ (r : ℕ) * star ((zeta5 ^ occ a j) ^ (r : ℕ)))]
  simp only [sum_phase_one _ _ (occ_le _ i) (occ_le _ j)]
  by_cases hs : sameOcc i j
  · rw [if_pos hs, Finset.prod_congr rfl fun a _ => if_pos (hs a)]
    norm_num
  · rw [if_neg hs]
    obtain ⟨a, ha⟩ := not_forall.1 hs
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

/-- The torus average of `|F⊗G⟩⟨F⊗G|` lies in the biseparable cone. -/
theorem bisepCone_torus (p : Bipartition4₃) (F : Left₃ p → ℂ) (G : Right₃ p → ℂ) :
    BisepCone (Matrix.of fun i j =>
      if sameOcc i j then cutProd p F G i * star (cutProd p F G j) else 0) := by
  have h : (Matrix.of fun i j =>
      if sameOcc i j then cutProd p F G i * star (cutProd p F G j) else 0) =
      (1 / 125 : ℝ) • ∑ k : Fin 3 → Fin 5,
        ketBra (cutProd p (fun x => phaseL k p x * F x) (fun y => phaseR k p y * G y)) := by
    ext i j
    have hk : ∀ k : Fin 3 → Fin 5,
        ketBra (cutProd p (fun x => phaseL k p x * F x) (fun y => phaseR k p y * G y)) i j =
          (phase4 k i * star (phase4 k j)) * (cutProd p F G i * star (cutProd p F G j)) := by
      intro k
      rw [ketBra_apply, ← phase_split k p i, ← phase_split k p j]
      simp only [cutProd, star_mul']
      ring
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp only [hk, ← Finset.sum_mul, phase_average, Matrix.of_apply]
    split_ifs
    · rw [Complex.real_smul]; push_cast; ring
    · simp
  rw [h]
  exact bisepCone_smul _ (by norm_num) (bisepCone_sum _ _ fun k _ => bisepCone_cutProd p _ _)

end

end Ppt
