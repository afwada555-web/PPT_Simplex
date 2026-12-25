import Mathlib
import Mathlib.Data.Matrix.Kronecker
import Ppt.Basic
import Ppt.Atoms
import Ppt.Bisep

namespace Ppt

open scoped BigOperators
open scoped ComplexOrder
open scoped Matrix

/-! ## Basic Quantum State Definitions -/

abbrev QState1 := Matrix (Fin 2) (Fin 2) ℂ
abbrev QState := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Idx4 := Fin 2 × Fin 2 × Fin 2 × Fin 2
abbrev QState4 := Matrix Idx4 Idx4 ℂ

abbrev IsDiag1 (rho : QState1) : Prop := rho.IsDiag
abbrev IsYoungDiagonal (rho : QState) : Prop := rho.IsDiag

/-- Density matrices: Hermitian + PSD + trace 1. -/
def IsDensity {n : Type*} [Fintype n] (rho : Matrix n n ℂ) : Prop := by
  classical
  exact rho.IsHermitian ∧ rho.PosSemidef ∧ Matrix.trace rho = 1

abbrev IsDensity1 (rho : QState1) : Prop := IsDensity rho

/-- Young-diagonal entries (as real numbers) corresponding to a weight. -/
def weightDiag (w : Weight) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => (w.w4 : ℝ)
  | (0, 1) => (w.w31 : ℝ)
  | (1, 0) => (w.w22 : ℝ)
  | (1, 1) => (w.w211 : ℝ)

@[simp] lemma weightDiag_00 (w : Weight) : weightDiag w (0, 0) = (w.w4 : ℝ) := rfl
@[simp] lemma weightDiag_01 (w : Weight) : weightDiag w (0, 1) = (w.w31 : ℝ) := rfl
@[simp] lemma weightDiag_10 (w : Weight) : weightDiag w (1, 0) = (w.w22 : ℝ) := rfl
@[simp] lemma weightDiag_11 (w : Weight) : weightDiag w (1, 1) = (w.w211 : ℝ) := rfl

/-- Density matrix associated to a weight (diagonal in the Young basis). -/
def stateOfWeight (w : Weight) : QState :=
  Matrix.diagonal (fun i => (weightDiag w i : ℂ))

lemma sum_fin2x2 {α} [AddCommMonoid α] (f : Fin 2 × Fin 2 → α) :
    (∑ i, f i) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  classical
  simp [Fin.sum_univ_two, add_assoc, add_left_comm, add_comm]

lemma trace_stateOfWeight (w : Weight) :
    Matrix.trace (stateOfWeight w) = ((Weight.sum w : ℝ) : ℂ) := by
  classical
  simp [Matrix.trace, stateOfWeight, weightDiag, Weight.sum, sum_fin2x2, Matrix.diagonal, add_assoc]

lemma stateOfWeight_isYoungDiagonal (w : Weight) : IsYoungDiagonal (stateOfWeight w) := by
  simp [IsYoungDiagonal, stateOfWeight]

@[simp] lemma weightDiag_affine (a b : Rat) (w1 w2 : Weight) (i : Fin 2 × Fin 2) :
    weightDiag (a • w1 + b • w2) i =
      (a : ℝ) * weightDiag w1 i + (b : ℝ) * weightDiag w2 i := by
  cases i with
  | mk i j =>
      fin_cases i <;> fin_cases j <;>
        simp [weightDiag, add_w4, add_w31, add_w22, add_w211, smul_w4, smul_w31, smul_w22,
          smul_w211, mul_add, add_mul]

lemma stateOfWeight_affine_real (a b : Rat) (w1 w2 : Weight) :
    stateOfWeight (a • w1 + b • w2) =
      (a : ℝ) • stateOfWeight w1 + (b : ℝ) • stateOfWeight w2 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [stateOfWeight, Matrix.diagonal, weightDiag_affine, mul_add, add_mul]
  · simp [stateOfWeight, Matrix.diagonal, h]

lemma stateOfWeight_isDensity (w : Weight) (hsum : Weight.sum w = 1) (hn : Weight.nonneg w) :
    IsDensity (stateOfWeight w) := by
  classical
  rcases hn with ⟨hw4, hw31, hw22, hw211⟩
  have hw4' : 0 ≤ (w.w4 : ℝ) := by exact_mod_cast hw4
  have hw31' : 0 ≤ (w.w31 : ℝ) := by exact_mod_cast hw31
  have hw22' : 0 ≤ (w.w22 : ℝ) := by exact_mod_cast hw22
  have hw211' : 0 ≤ (w.w211 : ℝ) := by exact_mod_cast hw211
  have hnonneg : ∀ i : Fin 2 × Fin 2, 0 ≤ (weightDiag w i : ℂ) := by
    intro i
    cases i with
    | mk i j =>
        fin_cases i <;> fin_cases j
        · exact (RCLike.ofReal_nonneg (K := ℂ)).2 hw4'
        · exact (RCLike.ofReal_nonneg (K := ℂ)).2 hw31'
        · exact (RCLike.ofReal_nonneg (K := ℂ)).2 hw22'
        · exact (RCLike.ofReal_nonneg (K := ℂ)).2 hw211'
  have hpsd : (stateOfWeight w).PosSemidef := by
    have hpsd' : Matrix.PosSemidef (Matrix.diagonal fun i => (weightDiag w i : ℂ)) :=
      (Matrix.posSemidef_diagonal_iff).2 hnonneg
    simpa [stateOfWeight] using hpsd'
  have hsum' : (Weight.sum w : ℝ) = 1 := by
    exact_mod_cast hsum
  have htrace : Matrix.trace (stateOfWeight w) = 1 := by
    simp [trace_stateOfWeight, hsum']
  exact ⟨hpsd.1, hpsd, htrace⟩

lemma isHermitian_smul_real {n : Type*} [Fintype n]
    (a : ℝ) {rho : Matrix n n ℂ} (h : rho.IsHermitian) :
    (a • rho).IsHermitian := by
  -- `conjTranspose` scales by `star`, which is the identity on real scalars.
  dsimp [Matrix.IsHermitian] at h ⊢
  simp [Matrix.conjTranspose_smul, h]

lemma isDensity_convex {n : Type*} [Fintype n]
    (a b : ℝ) (rho1 rho2 : Matrix n n ℂ)
    (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
    (h1 : IsDensity rho1) (h2 : IsDensity rho2) :
    IsDensity (a • rho1 + b • rho2) := by
  classical
  rcases h1 with ⟨hherm1, hpsd1, htr1⟩
  rcases h2 with ⟨hherm2, hpsd2, htr2⟩
  have hherm : (a • rho1 + b • rho2).IsHermitian :=
    Matrix.IsHermitian.add (isHermitian_smul_real a hherm1) (isHermitian_smul_real b hherm2)
  have hpsd : (a • rho1 + b • rho2).PosSemidef := by
    refine ⟨hherm, ?quad⟩
    intro x
    have hx1 : 0 <= Matrix.dotProduct (star x) (rho1 *ᵥ x) := hpsd1.2 x
    have hx2 : 0 <= Matrix.dotProduct (star x) (rho2 *ᵥ x) := hpsd2.2 x
    have hx1' : 0 <= a • Matrix.dotProduct (star x) (rho1 *ᵥ x) := by
      exact smul_nonneg ha hx1
    have hx2' : 0 <= b • Matrix.dotProduct (star x) (rho2 *ᵥ x) := by
      exact smul_nonneg hb hx2
    have hlin :
        Matrix.dotProduct (star x) ((a • rho1 + b • rho2) *ᵥ x)
          = a • Matrix.dotProduct (star x) (rho1 *ᵥ x) +
            b • Matrix.dotProduct (star x) (rho2 *ᵥ x) := by
      calc
        Matrix.dotProduct (star x) ((a • rho1 + b • rho2) *ᵥ x)
            = Matrix.dotProduct (star x) (a • (rho1 *ᵥ x) + b • (rho2 *ᵥ x)) := by
                simp [Matrix.add_mulVec, Matrix.smul_mulVec_assoc]
        _ = a • Matrix.dotProduct (star x) (rho1 *ᵥ x) + b • Matrix.dotProduct (star x) (rho2 *ᵥ x) := by
                simp [Matrix.dotProduct_add, Matrix.dotProduct_smul]
    -- apply nonnegativity after rewriting
    simpa [hlin] using add_nonneg hx1' hx2'
  have htrace : Matrix.trace (a • rho1 + b • rho2) = 1 := by
    calc
      Matrix.trace (a • rho1 + b • rho2)
          = Matrix.trace (a • rho1) + Matrix.trace (b • rho2) := by
              simp [Matrix.trace_add]
      _ = a • Matrix.trace rho1 + b • Matrix.trace rho2 := by
              simp [Matrix.trace_smul]
      _ = a • (1 : ℂ) + b • (1 : ℂ) := by simp [htr1, htr2]
      _ = (a + b) • (1 : ℂ) := by
              simp [add_smul]
      _ = 1 := by
              simp [hsum]
  exact ⟨hpsd.1, hpsd, htrace⟩

/-- Diagonal 2x2 density matrix with real entries. -/
def diag2 (a b : ℝ) : QState1 := Matrix.diagonal ![(a : ℂ), (b : ℂ)]

lemma diag2_isDiag (a b : ℝ) : IsDiag1 (diag2 a b) := by
  simp [IsDiag1, diag2]

lemma diag2_isDensity (a b : ℝ) (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1) :
    IsDensity1 (diag2 a b) := by
  classical
  have hpsd : (diag2 a b).PosSemidef := by
    have hnonneg : ∀ i : Fin 2, 0 <= ((![ (a : ℂ), (b : ℂ) ] : Fin 2 → ℂ) i) := by
      intro i
      fin_cases i
      · exact (RCLike.ofReal_nonneg (K := ℂ)).2 ha
      · exact (RCLike.ofReal_nonneg (K := ℂ)).2 hb
    have hpsd' : Matrix.PosSemidef (Matrix.diagonal ![(a : ℂ), (b : ℂ)]) :=
      (Matrix.posSemidef_diagonal_iff).2 hnonneg
    simpa [diag2] using hpsd'
  have htrace : Matrix.trace (diag2 a b) = 1 := by
    have hsum' : (a : ℂ) + (b : ℂ) = 1 := by
      exact_mod_cast hsum
    simpa [diag2, Matrix.trace, Fin.sum_univ_two] using hsum'
  exact ⟨hpsd.1, hpsd, htrace⟩

/-! ## Quantum Biseparable Definitions -/

open Kronecker

noncomputable section

/-- Tensor-product (Kronecker) of two 2x2 states. -/
def prodState (rhoA rhoB : QState1) : QState := rhoA ⊗ₖ rhoB

lemma conjTranspose_kronecker {l m n p : Type*}
    (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext i j
  simp [Matrix.kronecker_apply, Matrix.conjTranspose_apply, mul_comm, mul_left_comm, mul_assoc]

lemma posSemidef_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {rhoA : Matrix α α ℂ} {rhoB : Matrix β β ℂ}
    (hA : rhoA.PosSemidef) (hB : rhoB.PosSemidef) :
    (rhoA ⊗ₖ rhoB).PosSemidef := by
  classical
  rcases (Matrix.posSemidef_iff_eq_transpose_mul_self).1 hA with ⟨A, rfl⟩
  rcases (Matrix.posSemidef_iff_eq_transpose_mul_self).1 hB with ⟨B, rfl⟩
  refine (Matrix.posSemidef_iff_eq_transpose_mul_self).2 ?_
  refine ⟨A ⊗ₖ B, ?_⟩
  have hconj : Aᴴ ⊗ₖ Bᴴ = (A ⊗ₖ B)ᴴ := by
    simp [conjTranspose_kronecker]
  calc
    (Aᴴ * A) ⊗ₖ (Bᴴ * B)
        = (Aᴴ ⊗ₖ Bᴴ) * (A ⊗ₖ B) := by
            simpa using (Matrix.mul_kronecker_mul Aᴴ A Bᴴ B)
    _ = (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) := by
            simp [hconj]

lemma isDensity_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (rhoA : Matrix α α ℂ) (rhoB : Matrix β β ℂ)
    (hA : IsDensity rhoA) (hB : IsDensity rhoB) :
    IsDensity (rhoA ⊗ₖ rhoB) := by
  rcases hA with ⟨_, hpsdA, htrA⟩
  rcases hB with ⟨_, hpsdB, htrB⟩
  have hpsd : (rhoA ⊗ₖ rhoB).PosSemidef := posSemidef_kronecker hpsdA hpsdB
  have htrace : Matrix.trace (rhoA ⊗ₖ rhoB) = 1 := by
    calc
      Matrix.trace (rhoA ⊗ₖ rhoB)
          = Matrix.trace rhoA * Matrix.trace rhoB := by
              simpa using (Matrix.trace_kronecker rhoA rhoB)
      _ = 1 := by simp [htrA, htrB]
  exact ⟨hpsd.1, hpsd, htrace⟩

lemma prodState_isDensity (rhoA rhoB : QState1) (hA : IsDensity rhoA) (hB : IsDensity rhoB) :
    IsDensity (prodState rhoA rhoB) := by
  simpa [prodState] using (isDensity_kronecker rhoA rhoB hA hB)

/-- Quantum state associated to an atom (explicit tensor-product diagonal form). -/
noncomputable def atomState : Atom → QState
  | Atom.psi0 => prodState (diag2 1 0) (diag2 1 0)
  | Atom.psi22 => prodState (diag2 0 1) (diag2 1 0)
  | Atom.psimix => prodState (diag2 (4 / 7) (3 / 7)) (diag2 0 1)
  | Atom.product12Cross34 => prodState (diag2 1 0) (diag2 (1 / 2) (1 / 2))
  | Atom.antisym12Sym34 => prodState (diag2 1 0) (diag2 0 1)
  | Atom.basis0001 => prodState (diag2 1 0) (diag2 (1 / 4) (3 / 4))

/--
Separable states for a fixed bipartition: convex hull of product density matrices.

This is the *bipartite separable* notion (fixed split), not the multipartite
"biseparable" notion (union over bipartitions).
-/
inductive SeparableStateGen {α β : Type*} [Fintype α] [Fintype β] :
    Matrix (α × β) (α × β) ℂ → Prop
  | prod (rhoA : Matrix α α ℂ) (rhoB : Matrix β β ℂ)
      (hA : IsDensity rhoA) (hB : IsDensity rhoB) :
      SeparableStateGen (rhoA ⊗ₖ rhoB)
  | convex (a b : ℝ) (rho1 rho2 : Matrix (α × β) (α × β) ℂ)
      (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
      (h1 : SeparableStateGen rho1) (h2 : SeparableStateGen rho2) :
      SeparableStateGen (a • rho1 + b • rho2)

/-- Preferred name: separable states for the fixed 2|2 split. -/
abbrev SeparableState : QState → Prop :=
  SeparableStateGen (α := Fin 2) (β := Fin 2)

/-- Backwards-compatible name (historical). -/
@[deprecated SeparableState (since := "2025-01-01")]
abbrev BiseparableState : QState → Prop := SeparableState

macro "diag2_density_tactic" : tactic =>
  `(tactic| (exact diag2_isDensity _ _ (by norm_num) (by norm_num) (by norm_num)))

lemma atomState_separable (a : Atom) : SeparableState (atomState a) := by
  cases a <;> refine SeparableStateGen.prod _ _ ?_ ?_ <;> diag2_density_tactic

@[deprecated atomState_separable (since := "2025-01-01")]
lemma atomState_bisep (a : Atom) : BiseparableState (atomState a) :=
  atomState_separable a

set_option maxHeartbeats 600000
lemma atomState_eq_stateOfWeight (a : Atom) : atomState a = stateOfWeight (atomWeight a) := by
  cases a <;>
    ext i j <;>
    cases i with
    | mk i1 i2 =>
        cases j with
        | mk j1 j2 =>
            fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
              simp [atomState, prodState, diag2, stateOfWeight, weightDiag, atomWeight,
                Matrix.diagonal_kronecker_diagonal, Matrix.diagonal]

lemma separableGen_isDensity {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (rho : Matrix (α × β) (α × β) ℂ) (h : SeparableStateGen (α := α) (β := β) rho) :
    IsDensity rho := by
  induction h with
  | prod rhoA rhoB hA hB =>
      exact isDensity_kronecker rhoA rhoB hA hB
  | convex a b rho1 rho2 ha hb hsum _ _ ih1 ih2 =>
      exact isDensity_convex a b rho1 rho2 ha hb hsum ih1 ih2

lemma separableState_isDensity (rho : QState) (h : SeparableState rho) : IsDensity rho :=
  separableGen_isDensity rho h

@[deprecated separableState_isDensity (since := "2025-01-01")]
lemma biseparableState_isDensity (rho : QState) (h : BiseparableState rho) : IsDensity rho :=
  separableState_isDensity rho h

lemma biseparableWeight_to_sepState (w : Weight) (h : BiseparableWeight w) :
    SeparableState (stateOfWeight w) := by
  induction h with
  | atom a =>
      have h' : SeparableState (atomState a) := atomState_separable a
      simpa [atomState_eq_stateOfWeight a] using h'
  | convex a b w1 w2 ha hb hsum _ _ ih1 ih2 =>
      have hlin :
          stateOfWeight (a • w1 + b • w2) =
            (a : ℝ) • stateOfWeight w1 + (b : ℝ) • stateOfWeight w2 :=
        stateOfWeight_affine_real a b w1 w2
      have ha' : 0 <= (a : ℝ) := by exact_mod_cast ha
      have hb' : 0 <= (b : ℝ) := by exact_mod_cast hb
      have hsum' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hsum
      simpa [hlin] using
        (SeparableStateGen.convex (α := Fin 2) (β := Fin 2)
          (a : ℝ) (b : ℝ) (stateOfWeight w1) (stateOfWeight w2) ha' hb' hsum' ih1 ih2)

@[deprecated biseparableWeight_to_sepState (since := "2025-01-01")]
lemma biseparableWeight_to_state (w : Weight) (h : BiseparableWeight w) :
    BiseparableState (stateOfWeight w) :=
  biseparableWeight_to_sepState w h

/-- PPPT weights yield separable quantum states via the representation map. -/
theorem pppt_subset_sep_state (w : Weight) (h : pppt w) :
    SeparableState (stateOfWeight w) :=
  biseparableWeight_to_sepState w (pppt_subset_bisep w h)

@[deprecated pppt_subset_sep_state (since := "2025-01-01")]
theorem pppt_subset_bisep_state (w : Weight) (h : pppt w) :
    BiseparableState (stateOfWeight w) :=
  pppt_subset_sep_state w h

/-! ## 4-Party Bipartitions -/

/-- Enumeration of 4-party bipartitions. -/
inductive Bipartition4
  | p1_234 | p2_134 | p3_124 | p4_123
  | p12_34 | p13_24 | p14_23

/-- Left subsystem type for a bipartition. -/
abbrev Left : Bipartition4 → Type
  | Bipartition4.p1_234 => Fin 2
  | Bipartition4.p2_134 => Fin 2
  | Bipartition4.p3_124 => Fin 2
  | Bipartition4.p4_123 => Fin 2
  | Bipartition4.p12_34 => Fin 2 × Fin 2
  | Bipartition4.p13_24 => Fin 2 × Fin 2
  | Bipartition4.p14_23 => Fin 2 × Fin 2

/-- Right subsystem type for a bipartition. -/
abbrev Right : Bipartition4 → Type
  | Bipartition4.p1_234 => Fin 2 × Fin 2 × Fin 2
  | Bipartition4.p2_134 => Fin 2 × Fin 2 × Fin 2
  | Bipartition4.p3_124 => Fin 2 × Fin 2 × Fin 2
  | Bipartition4.p4_123 => Fin 2 × Fin 2 × Fin 2
  | Bipartition4.p12_34 => Fin 2 × Fin 2
  | Bipartition4.p13_24 => Fin 2 × Fin 2
  | Bipartition4.p14_23 => Fin 2 × Fin 2

instance (p : Bipartition4) : Fintype (Left p) := by
  cases p <;> infer_instance

instance (p : Bipartition4) : Fintype (Right p) := by
  cases p <;> infer_instance

instance (p : Bipartition4) : DecidableEq (Left p) := by
  cases p <;> infer_instance

instance (p : Bipartition4) : DecidableEq (Right p) := by
  cases p <;> infer_instance

macro "idx4_inv_tactic" : tactic =>
  `(tactic| (intro ⟨_, _, _, _⟩; rfl))

/-- Reindexing equivalence associated to a bipartition. -/
def equivOfPartition : (p : Bipartition4) → (Idx4 ≃ (Left p × Right p))
  | Bipartition4.p1_234 =>
      { toFun := fun x => (x.1, (x.2.1, x.2.2.1, x.2.2.2))
        invFun := fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2)
        left_inv := by idx4_inv_tactic
        right_inv := by idx4_inv_tactic }
  | Bipartition4.p2_134 =>
      { toFun := fun x => (x.2.1, (x.1, x.2.2.1, x.2.2.2))
        invFun := fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2)
        left_inv := by idx4_inv_tactic
        right_inv := by idx4_inv_tactic }
  | Bipartition4.p3_124 =>
      { toFun := fun x => (x.2.2.1, (x.1, x.2.1, x.2.2.2))
        invFun := fun x => (x.2.1, x.2.2.1, x.1, x.2.2.2)
        left_inv := by idx4_inv_tactic
        right_inv := by idx4_inv_tactic }
  | Bipartition4.p4_123 =>
      { toFun := fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1))
        invFun := fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1)
        left_inv := by idx4_inv_tactic
        right_inv := by idx4_inv_tactic }
  | Bipartition4.p12_34 =>
      { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
        invFun := fun x => (x.1.1, x.1.2, x.2.1, x.2.2)
        left_inv := by idx4_inv_tactic
        right_inv := by intro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  | Bipartition4.p13_24 =>
      { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
        invFun := fun x => (x.1.1, x.2.1, x.1.2, x.2.2)
        left_inv := by idx4_inv_tactic
        right_inv := by intro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  | Bipartition4.p14_23 =>
      { toFun := fun x => ((x.1, x.2.2.2), (x.2.1, x.2.2.1))
        invFun := fun x => (x.1.1, x.2.1, x.2.2, x.1.2)
        left_inv := by idx4_inv_tactic
        right_inv := by intro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }

/-- Reindex a 4-party state into a given bipartition. -/
def reindexToPartition (p : Bipartition4) (rho : QState4) :
    Matrix (Left p × Right p) (Left p × Right p) ℂ :=
  Matrix.reindex (equivOfPartition p) (equivOfPartition p) rho

noncomputable def unindexFromPartition (p : Bipartition4)
    (rho : Matrix (Left p × Right p) (Left p × Right p) ℂ) : QState4 :=
  Matrix.reindex (equivOfPartition p).symm (equivOfPartition p).symm rho

lemma reindexToPartition_unindexFromPartition (p : Bipartition4)
    (rho : Matrix (Left p × Right p) (Left p × Right p) ℂ) :
    reindexToPartition p (unindexFromPartition p rho) = rho := by
  ext i j
  simp [reindexToPartition, unindexFromPartition]

lemma unindexFromPartition_reindexToPartition (p : Bipartition4) (rho : QState4) :
    unindexFromPartition p (reindexToPartition p rho) = rho := by
  ext i j
  simp [reindexToPartition, unindexFromPartition]

/-- Separable across a specified bipartition. -/
def SeparableAcross : Bipartition4 → QState4 → Prop
  | Bipartition4.p1_234, rho => SeparableStateGen (α := Fin 2) (β := Fin 2 × Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p1_234 rho)
  | Bipartition4.p2_134, rho => SeparableStateGen (α := Fin 2) (β := Fin 2 × Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p2_134 rho)
  | Bipartition4.p3_124, rho => SeparableStateGen (α := Fin 2) (β := Fin 2 × Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p3_124 rho)
  | Bipartition4.p4_123, rho => SeparableStateGen (α := Fin 2) (β := Fin 2 × Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p4_123 rho)
  | Bipartition4.p12_34, rho => SeparableStateGen (α := Fin 2 × Fin 2) (β := Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p12_34 rho)
  | Bipartition4.p13_24, rho => SeparableStateGen (α := Fin 2 × Fin 2) (β := Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p13_24 rho)
  | Bipartition4.p14_23, rho => SeparableStateGen (α := Fin 2 × Fin 2) (β := Fin 2 × Fin 2)
      (reindexToPartition Bipartition4.p14_23 rho)

lemma separableAcross_p1_234_of_unindex (rho : Matrix (Left Bipartition4.p1_234 × Right Bipartition4.p1_234) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p1_234 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h
lemma separableAcross_p2_134_of_unindex (rho : Matrix (Left Bipartition4.p2_134 × Right Bipartition4.p2_134) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p2_134 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h
lemma separableAcross_p3_124_of_unindex (rho : Matrix (Left Bipartition4.p3_124 × Right Bipartition4.p3_124) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p3_124 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h
lemma separableAcross_p4_123_of_unindex (rho : Matrix (Left Bipartition4.p4_123 × Right Bipartition4.p4_123) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p4_123 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h
lemma separableAcross_p12_34_of_unindex (rho : Matrix (Left Bipartition4.p12_34 × Right Bipartition4.p12_34) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p12_34 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h
lemma separableAcross_p13_24_of_unindex (rho : Matrix (Left Bipartition4.p13_24 × Right Bipartition4.p13_24) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p13_24 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h
lemma separableAcross_p14_23_of_unindex (rho : Matrix (Left Bipartition4.p14_23 × Right Bipartition4.p14_23) _ ℂ)
    (h : SeparableStateGen rho) : SeparableAcross Bipartition4.p14_23 (unindexFromPartition _ rho) := by
  simpa [SeparableAcross, reindexToPartition_unindexFromPartition] using h

/-- 4-party biseparable states: convex hull of the union of all bipartitions. -/
inductive Biseparable4 : QState4 → Prop
  | sep (p : Bipartition4) (rho : QState4) (h : SeparableAcross p rho) : Biseparable4 rho
  | convex (a b : ℝ) (rho1 rho2 : QState4)
      (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
      (h1 : Biseparable4 rho1) (h2 : Biseparable4 rho2) :
      Biseparable4 (a • rho1 + b • rho2)

lemma trace_reindex {n n' : Type*} [Fintype n] [Fintype n']
    (e : n ≃ n') (A : Matrix n n ℂ) :
    Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  classical
  -- reindexing by an equivalence permutes the diagonal sum.
  simpa [Matrix.trace, Matrix.reindex, Matrix.diag] using
    (Equiv.sum_comp (e := e.symm) (g := fun i : n => A i i))

lemma isDensity_reindex {n n' : Type*} [Fintype n] [Fintype n']
    (e : n ≃ n') (A : Matrix n n ℂ) (h : IsDensity A) :
    IsDensity (Matrix.reindex e e A) := by
  classical
  rcases h with ⟨hherm, hpsd, htr⟩
  have hherm' : (Matrix.reindex e e A).IsHermitian := by
    simpa [Matrix.reindex] using hherm.submatrix e.symm
  have hpsd' : (Matrix.reindex e e A).PosSemidef := by
    simpa [Matrix.reindex] using hpsd.submatrix e.symm
  have htr' : Matrix.trace (Matrix.reindex e e A) = 1 := by
    calc
      Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := trace_reindex e A
      _ = 1 := htr
  exact ⟨hherm', hpsd', htr'⟩

lemma biseparable4_isDensity (rho : QState4) (h : Biseparable4 rho) : IsDensity rho := by
  induction h with
  | sep p rho hsep =>
      cases p with
      | p1_234 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p1_234 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p1_234).symm _ hden')
      | p2_134 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p2_134 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p2_134).symm _ hden')
      | p3_124 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p3_124 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p3_124).symm _ hden')
      | p4_123 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p4_123 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p4_123).symm _ hden')
      | p12_34 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p12_34 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p12_34).symm _ hden')
      | p13_24 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p13_24 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p13_24).symm _ hden')
      | p14_23 =>
          have hden' : IsDensity (reindexToPartition Bipartition4.p14_23 rho) := by
            simpa [SeparableAcross] using (separableGen_isDensity _ hsep)
          simpa [reindexToPartition] using
            (isDensity_reindex (equivOfPartition Bipartition4.p14_23).symm _ hden')
  | convex a b rho1 rho2 ha hb hsum _ _ ih1 ih2 =>
      exact isDensity_convex a b rho1 rho2 ha hb hsum ih1 ih2

end
end Ppt
