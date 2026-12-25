import Ppt.QI4Qutrit

/-!
# Group-algebra facts for the Young projectors

`youngProjectorRawRat s = (f^s / 24) Σ_σ χ_s(σ) U_σ` is idempotent, symmetric and has trace
`15, 45, 12, 9`.  The proofs reduce to finite integer identities on `S₄` (character
convolution) and on index pairs.  They are checked by the Lean kernel (`kernel_decide`);
`native_decide` is not used, so no compiler axiom enters.
-/

namespace Ppt

open scoped BigOperators Matrix

/-- Explicit enumeration of `S₄`. -/
def S4list : List S4 := [
  ⟨(fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3), (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3), by decide, by decide⟩,
  ⟨(fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2), (fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2), by decide, by decide⟩,
  ⟨(fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3), (fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3), by decide, by decide⟩,
  ⟨(fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1), (fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2), by decide, by decide⟩,
  ⟨(fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2), (fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1), by decide, by decide⟩,
  ⟨(fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1), (fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1), by decide, by decide⟩,
  ⟨(fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3), (fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3), by decide, by decide⟩,
  ⟨(fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2), (fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2), by decide, by decide⟩,
  ⟨(fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3), (fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3), by decide, by decide⟩,
  ⟨(fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0), (fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2), by decide, by decide⟩,
  ⟨(fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2), (fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1), by decide, by decide⟩,
  ⟨(fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0), (fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1), by decide, by decide⟩,
  ⟨(fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3), (fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3), by decide, by decide⟩,
  ⟨(fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1), (fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2), by decide, by decide⟩,
  ⟨(fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3), (fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3), by decide, by decide⟩,
  ⟨(fun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0), (fun | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2), by decide, by decide⟩,
  ⟨(fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1), (fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1), by decide, by decide⟩,
  ⟨(fun | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0), (fun | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1), by decide, by decide⟩,
  ⟨(fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2), (fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0), by decide, by decide⟩,
  ⟨(fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1), (fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0), by decide, by decide⟩,
  ⟨(fun | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2), (fun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0), by decide, by decide⟩,
  ⟨(fun | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0), (fun | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0), by decide, by decide⟩,
  ⟨(fun | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1), (fun | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0), by decide, by decide⟩,
  ⟨(fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0), (fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0), by decide, by decide⟩]

lemma S4list_nodup : S4list.Nodup := by kernel_decide

lemma S4list_toFinset : S4list.toFinset = (Finset.univ : Finset S4) := by kernel_decide

lemma sum_S4_eq_list {M : Type*} [AddCommMonoid M] (F : S4 → M) :
    ∑ σ : S4, F σ = (S4list.map F).sum := by
  rw [← S4list_toFinset, List.sum_toFinset _ S4list_nodup]

lemma forall_S4_iff (p : S4 → Prop) : (∀ σ, p σ) ↔ ∀ σ ∈ S4list, p σ := by
  constructor
  · intro h σ _; exact h σ
  · intro h σ
    apply h
    have : σ ∈ S4list.toFinset := by rw [S4list_toFinset]; exact Finset.mem_univ σ
    simpa using this

/-! ### Class-sum form equals character-sum form -/

lemma charValTag_cycleTagS4 (s : YoungShape4) (σ : S4) :
    charValTag s (cycleTagS4 σ) = (charVal s σ : ℚ) := by
  unfold charVal
  cases s <;> cases cycleTagS4 σ <;> simp [charValTag]

lemma classSumRat_combination (s : YoungShape4) :
    charValTag s CycleTag.c1 • classSumRat_c1 + charValTag s CycleTag.c2 • classSumRat_c2 +
      charValTag s CycleTag.c22 • classSumRat_c22 + charValTag s CycleTag.c3 • classSumRat_c3 +
      charValTag s CycleTag.c4 • classSumRat_c4 =
      ∑ σ : S4, (charVal s σ : ℚ) • permMatrixRat σ := by
  have key : ∀ t : CycleTag, charValTag s t • classSumRat t =
      ∑ σ : S4, if cycleTagS4 σ = t then (charVal s σ : ℚ) • permMatrixRat σ else 0 := by
    intro t
    rw [classSumRat, classSet, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [← charValTag_cycleTagS4, h]
    · rfl
  simp only [classSumRat_c1, classSumRat_c2, classSumRat_c22, classSumRat_c3, classSumRat_c4, key]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  cases cycleTagS4 σ <;> simp

lemma youngProjectorRawRat_eq (s : YoungShape4) :
    youngProjectorRawRat s =
      (irrepDim s / 24) • ∑ σ : S4, (charVal s σ : ℚ) • permMatrixRat σ := by
  have hc : (Fintype.card S4 : ℚ) = 24 := by
    have : Fintype.card S4 = 24 := by simp [S4, Fintype.card_perm]; rfl
    exact_mod_cast this
  rw [youngProjectorRawRat, classSumRat_combination, hc]

/-! ### Permutation matrices form a (anti)representation -/

lemma permuteIdx4₃_mul (σ τ : S4) (i : Idx4₃) :
    permuteIdx4₃ (σ * τ) i = permuteIdx4₃ σ (permuteIdx4₃ τ i) := by
  simp [permuteIdx4₃, permuteFun, idx4₃_equiv, idx4₃_get_mk, mul_inv_rev]

lemma permMatrixRat_apply (σ : S4) (i j : Idx4₃) :
    permMatrixRat σ i j = if permuteIdx4₃ σ i = j then 1 else 0 := by
  simp [permMatrixRat, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

lemma permMatrixRat_mul (σ τ : S4) :
    permMatrixRat σ * permMatrixRat τ = permMatrixRat (τ * σ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (permuteIdx4₃ σ i)]
  · simp [permMatrixRat_apply, permuteIdx4₃_mul]
  · intro k _ hk
    simp [permMatrixRat_apply, Ne.symm hk]
  · simp

/-! ### Idempotency via the character convolution identity -/

/-- Integer dimension of the `S₄` irrep. -/
def irrepDimZ : YoungShape4 → ℤ
  | YoungShape4.y4 => 1
  | YoungShape4.y31 => 3
  | YoungShape4.y22 => 2
  | YoungShape4.y211 => 3

lemma irrepDim_eq (s : YoungShape4) : irrepDim s = (irrepDimZ s : ℚ) := by
  cases s <;> simp [irrepDim, irrepDimZ]

/-- `f^λ (χ_λ * χ_λ) = 24 χ_λ` on `S₄` (finite integer check). -/
lemma char_convolution_list : ∀ s : YoungShape4, ∀ ρ ∈ S4list,
    irrepDimZ s * (S4list.map fun σ => charVal s σ * charVal s (ρ * σ⁻¹)).sum =
      24 * charVal s ρ := by
  kernel_decide

lemma char_convolution (s : YoungShape4) (ρ : S4) :
    irrepDimZ s * ∑ σ : S4, charVal s σ * charVal s (ρ * σ⁻¹) = 24 * charVal s ρ := by
  rw [sum_S4_eq_list]
  exact (forall_S4_iff _).2 (char_convolution_list s) ρ

theorem youngProjectorRawRat_idempotent (s : YoungShape4) :
    youngProjectorRawRat s * youngProjectorRawRat s = youngProjectorRawRat s := by
  have hconv : (∑ σ : S4, (charVal s σ : ℚ) • permMatrixRat σ) *
      (∑ σ : S4, (charVal s σ : ℚ) • permMatrixRat σ) =
      ∑ ρ : S4, ((∑ σ : S4, charVal s σ * charVal s (ρ * σ⁻¹) : ℤ) : ℚ) • permMatrixRat ρ := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, permMatrixRat_mul, smul_smul]
    push_cast
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ)
      (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
    simp [mul_comm]
  rw [youngProjectorRawRat_eq, Matrix.smul_mul, Matrix.mul_smul, hconv, smul_smul,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  have h : (irrepDimZ s : ℚ) * ((∑ σ : S4, charVal s σ * charVal s (ρ * σ⁻¹) : ℤ) : ℚ) =
      24 * (charVal s ρ : ℚ) := by exact_mod_cast char_convolution s ρ
  rw [irrepDim_eq]
  linear_combination ((irrepDimZ s : ℚ) / 576) * h

/-! ### Integer entry formula -/

/-- `24 · P_λ(i,j)` as an integer. -/
def youngEntryZ (s : YoungShape4) (i j : Idx4₃) : ℤ :=
  irrepDimZ s * (S4list.map fun σ => if permuteIdx4₃ σ i = j then charVal s σ else 0).sum

lemma youngProjectorRawRat_apply (s : YoungShape4) (i j : Idx4₃) :
    youngProjectorRawRat s i j = (youngEntryZ s i j : ℚ) / 24 := by
  have h : (S4list.map fun σ => if permuteIdx4₃ σ i = j then charVal s σ else 0).sum =
      ∑ σ : S4, if permuteIdx4₃ σ i = j then charVal s σ else 0 := (sum_S4_eq_list _).symm
  rw [youngProjectorRawRat_eq, youngEntryZ, h, irrepDim_eq, Matrix.smul_apply, Matrix.sum_apply]
  push_cast
  simp only [Matrix.smul_apply, permMatrixRat_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  ring

/-! ### Symmetry and trace -/

lemma permMatrixRat_transpose (σ : S4) : (permMatrixRat σ)ᵀ = permMatrixRat σ⁻¹ := by
  ext i j
  have h : permuteIdx4₃ σ j = i ↔ permuteIdx4₃ σ⁻¹ i = j := by
    constructor
    · rintro rfl; rw [← permuteIdx4₃_mul]; simp [permuteIdx4₃, permuteFun]
    · rintro rfl; rw [← permuteIdx4₃_mul]; simp [permuteIdx4₃, permuteFun]
  simp only [Matrix.transpose_apply, permMatrixRat_apply, h]

lemma charVal_inv (s : YoungShape4) (σ : S4) : charVal s σ⁻¹ = charVal s σ := by
  have h : ∀ s : YoungShape4, ∀ σ ∈ S4list, charVal s σ⁻¹ = charVal s σ := by kernel_decide
  exact (forall_S4_iff _).2 (h s) σ

theorem youngProjectorRawRat_transpose (s : YoungShape4) :
    (youngProjectorRawRat s)ᵀ = youngProjectorRawRat s := by
  rw [youngProjectorRawRat_eq, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv S4) _ _ fun σ => ?_
  simp [Matrix.transpose_smul, permMatrixRat_transpose, charVal_inv]

lemma youngEntryZ_trace : ∀ s : YoungShape4,
    ∑ i : Idx4₃, youngEntryZ s i i =
      24 * (match s with
        | YoungShape4.y4 => 15 | YoungShape4.y31 => 45
        | YoungShape4.y22 => 12 | YoungShape4.y211 => 9) := by
  kernel_decide

theorem trace_youngProjectorRawRat (s : YoungShape4) :
    Matrix.trace (youngProjectorRawRat s) = youngProjectorTraceRat s := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (youngEntryZ_trace s)
  simp only [Matrix.trace, Matrix.diag_apply, youngProjectorRawRat_apply, ← Finset.sum_div]
  push_cast at h
  rw [h]
  cases s <;> norm_num [youngProjectorTraceRat]

/-! ### Young weights -/

/-- `Tr(P_λ ρ)` as a sum over `S₄`. -/
def weightCalc (s : YoungShape4) (rho : Matrix Idx4₃ Idx4₃ ℚ) : ℚ :=
  irrepDim s / 24 *
    (S4list.map fun σ => (charVal s σ : ℚ) * ∑ i : Idx4₃, rho (permuteIdx4₃ σ i) i).sum

lemma trace_youngProjectorRawRat_mul (s : YoungShape4) (rho : Matrix Idx4₃ Idx4₃ ℚ) :
    Matrix.trace (youngProjectorRawRat s * rho) = weightCalc s rho := by
  have h : ∀ σ : S4, Matrix.trace (permMatrixRat σ * rho) =
      ∑ i : Idx4₃, rho (permuteIdx4₃ σ i) i := by
    intro σ
    simp [Matrix.trace, Matrix.mul_apply, permMatrixRat_apply]
  rw [weightCalc, ← sum_S4_eq_list, youngProjectorRawRat_eq, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul]
  simp only [Matrix.smul_mul, Matrix.trace_smul, h, smul_eq_mul]

end Ppt
