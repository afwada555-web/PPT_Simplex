import Mathlib
import Mathlib.Data.Matrix.Kronecker
import Ppt.Basic
import Ppt.Atoms
import Ppt.Quantum

namespace Ppt

open scoped ComplexOrder
open scoped Matrix

/-! ## Qutrit Basic Definitions -/

/-- 1-qutrit state space. -/
abbrev QState1₃ := Matrix (Fin 3) (Fin 3) ℂ

/-- 4-qutrit index type. -/
abbrev Idx4₃ := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- 4-qutrit state space. -/
abbrev QState4₃ := Matrix Idx4₃ Idx4₃ ℂ

/-- Pure diagonal state on a basis index. -/
noncomputable def diagPure {ι : Type*} [Fintype ι] (i : ι) : Matrix ι ι ℂ := by
  classical
  exact Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0)

lemma diagPure_isDensity {ι : Type*} [Fintype ι] (i : ι) : IsDensity (diagPure i) := by
  classical
  have hpsd : (diagPure i).PosSemidef := by
    have hnonneg : ∀ j : ι, 0 <= (if j = i then (1 : ℂ) else 0) := by
      intro j
      by_cases h : j = i
      · simp [h]
      · simp [h]
    exact (Matrix.posSemidef_diagonal_iff).2 hnonneg
  have htrace : Matrix.trace (diagPure i) = 1 := by
    simp [diagPure, Matrix.trace]
  exact ⟨hpsd.1, hpsd, htrace⟩

/-! ## Qutrit Biseparable Definitions -/

open Kronecker

noncomputable section

/-- 4-qutrit bipartitions. -/
inductive Bipartition4₃
  | p1_234 | p2_134 | p3_124 | p4_123
  | p12_34 | p13_24 | p14_23
  deriving DecidableEq

abbrev Left₃ : Bipartition4₃ → Type
  | Bipartition4₃.p1_234 => Fin 3
  | Bipartition4₃.p2_134 => Fin 3
  | Bipartition4₃.p3_124 => Fin 3
  | Bipartition4₃.p4_123 => Fin 3
  | Bipartition4₃.p12_34 => Fin 3 × Fin 3
  | Bipartition4₃.p13_24 => Fin 3 × Fin 3
  | Bipartition4₃.p14_23 => Fin 3 × Fin 3

abbrev Right₃ : Bipartition4₃ → Type
  | Bipartition4₃.p1_234 => Fin 3 × Fin 3 × Fin 3
  | Bipartition4₃.p2_134 => Fin 3 × Fin 3 × Fin 3
  | Bipartition4₃.p3_124 => Fin 3 × Fin 3 × Fin 3
  | Bipartition4₃.p4_123 => Fin 3 × Fin 3 × Fin 3
  | Bipartition4₃.p12_34 => Fin 3 × Fin 3
  | Bipartition4₃.p13_24 => Fin 3 × Fin 3
  | Bipartition4₃.p14_23 => Fin 3 × Fin 3

instance instFintypeLeft₃ (p : Bipartition4₃) : Fintype (Left₃ p) := by
  cases p <;> infer_instance

instance instFintypeRight₃ (p : Bipartition4₃) : Fintype (Right₃ p) := by
  cases p <;> infer_instance

instance instDecidableEqLeft₃ (p : Bipartition4₃) : DecidableEq (Left₃ p) := by
  cases p <;> infer_instance

instance instDecidableEqRight₃ (p : Bipartition4₃) : DecidableEq (Right₃ p) := by
  cases p <;> infer_instance

/-- Equivalence between the 4-fold index and a given bipartition. -/
def equivOfPartition₃ : (p : Bipartition4₃) → (Idx4₃ ≃ (Left₃ p × Right₃ p))
  | Bipartition4₃.p1_234 =>
      { toFun := fun x => (x.1, (x.2.1, x.2.2.1, x.2.2.2))
        invFun := fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }
  | Bipartition4₃.p2_134 =>
      { toFun := fun x => (x.2.1, (x.1, x.2.2.1, x.2.2.2))
        invFun := fun x => (x.2.1, x.1, x.2.2.1, x.2.2.2)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }
  | Bipartition4₃.p3_124 =>
      { toFun := fun x => (x.2.2.1, (x.1, x.2.1, x.2.2.2))
        invFun := fun x => (x.2.1, x.2.2.1, x.1, x.2.2.2)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }
  | Bipartition4₃.p4_123 =>
      { toFun := fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1))
        invFun := fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }
  | Bipartition4₃.p12_34 =>
      { toFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
        invFun := fun x => (x.1.1, x.1.2, x.2.1, x.2.2)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }
  | Bipartition4₃.p13_24 =>
      { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
        invFun := fun x => (x.1.1, x.2.1, x.1.2, x.2.2)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }
  | Bipartition4₃.p14_23 =>
      { toFun := fun x => ((x.1, x.2.2.2), (x.2.1, x.2.2.1))
        invFun := fun x => (x.1.1, x.2.1, x.2.2, x.1.2)
        left_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl
        right_inv := by
          intro x; cases x with
          | mk a rest =>
            cases rest with
            | mk b rest2 =>
              cases rest2 with
              | mk c d => rfl }

def reindexToPartition₃ (p : Bipartition4₃) (rho : QState4₃) :
    Matrix (Left₃ p × Right₃ p) (Left₃ p × Right₃ p) ℂ :=
  Matrix.reindex (equivOfPartition₃ p) (equivOfPartition₃ p) rho

def SeparableAcross₃ (p : Bipartition4₃) (rho : QState4₃) : Prop :=
  @SeparableStateGen (α := Left₃ p) (β := Right₃ p)
    (instFintypeLeft₃ p) (instFintypeRight₃ p) (reindexToPartition₃ p rho)

/-- Reindex a partitioned matrix back to the 4-qutrit indexing. -/
def unindexFromPartition₃ (p : Bipartition4₃)
    (rho : Matrix (Left₃ p × Right₃ p) (Left₃ p × Right₃ p) ℂ) : QState4₃ :=
  Matrix.reindex (equivOfPartition₃ p).symm (equivOfPartition₃ p).symm rho

lemma reindexToPartition₃_unindexFromPartition₃ (p : Bipartition4₃)
    (rho : Matrix (Left₃ p × Right₃ p) (Left₃ p × Right₃ p) ℂ) :
    reindexToPartition₃ p (unindexFromPartition₃ p rho) = rho := by
  ext i j
  simp [reindexToPartition₃, unindexFromPartition₃]

lemma unindexFromPartition₃_reindexToPartition₃ (p : Bipartition4₃) (rho : QState4₃) :
    unindexFromPartition₃ p (reindexToPartition₃ p rho) = rho := by
  ext i j
  simp [reindexToPartition₃, unindexFromPartition₃]

/-- Compatibility lemma preserved for downstream uses. -/
lemma reindexToPartition₃_symm (p : Bipartition4₃)
    (rho : Matrix (Left₃ p × Right₃ p) (Left₃ p × Right₃ p) ℂ) :
    reindexToPartition₃ p
        (Matrix.reindex (equivOfPartition₃ p).symm (equivOfPartition₃ p).symm rho) = rho := by
  simpa [unindexFromPartition₃] using
    (reindexToPartition₃_unindexFromPartition₃ (p := p) (rho := rho))

/-- Convenience: separable across `p` for an unindexed product state. -/
lemma separableAcross_of_unindex (p : Bipartition4₃)
    (rhoA : Matrix (Left₃ p) (Left₃ p) ℂ) (rhoB : Matrix (Right₃ p) (Right₃ p) ℂ)
    (hA : @IsDensity (Left₃ p) (instFintypeLeft₃ p) rhoA)
    (hB : @IsDensity (Right₃ p) (instFintypeRight₃ p) rhoB) :
    SeparableAcross₃ p (unindexFromPartition₃ p (rhoA ⊗ₖ rhoB)) := by
  classical
  unfold SeparableAcross₃
  have hcancel :=
    reindexToPartition₃_unindexFromPartition₃ (p := p) (rho := rhoA ⊗ₖ rhoB)
  simpa [hcancel] using
    (@SeparableStateGen.prod (α := Left₃ p) (β := Right₃ p)
      (instFintypeLeft₃ p) (instFintypeRight₃ p) rhoA rhoB hA hB)

lemma separableAcross_of_unindex_gen (p : Bipartition4₃)
    (rho :
      Matrix (Left₃ p × Right₃ p) (Left₃ p × Right₃ p) ℂ)
    (h : @SeparableStateGen (α := Left₃ p) (β := Right₃ p)
      (instFintypeLeft₃ p) (instFintypeRight₃ p) rho) :
    SeparableAcross₃ p (unindexFromPartition₃ p rho) := by
  simpa [SeparableAcross₃, reindexToPartition₃_unindexFromPartition₃] using h

/-! ## Separable Reindexing Lemmas (Qutrit) -/

lemma separableGen_reindex_prodCongr {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (eα : α ≃ α') (eβ : β ≃ β')
    (rho : Matrix (α × β) (α × β) ℂ)
    (h : @SeparableStateGen (α := α) (β := β) _ _ rho) :
    @SeparableStateGen (α := α') (β := β') _ _
      (Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) rho) := by
  classical
  induction h with
  | prod rhoA rhoB hA hB =>
      have hA' : IsDensity (Matrix.reindex eα eα rhoA) := isDensity_reindex eα rhoA hA
      have hB' : IsDensity (Matrix.reindex eβ eβ rhoB) := isDensity_reindex eβ rhoB hB
      have hEq :
          Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) (rhoA ⊗ₖ rhoB) =
            (Matrix.reindex eα eα rhoA) ⊗ₖ (Matrix.reindex eβ eβ rhoB) := by
        simpa using
          (Matrix.kroneckerMap_reindex (f := (· * ·)) eα eα eβ eβ rhoA rhoB).symm
      simpa [hEq] using
        (SeparableStateGen.prod (rhoA := Matrix.reindex eα eα rhoA)
          (rhoB := Matrix.reindex eβ eβ rhoB) hA' hB')
  | convex a b rho1 rho2 ha hb hsum h1 h2 ih1 ih2 =>
      have hEq :
          Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) (a • rho1 + b • rho2) =
            a • Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) rho1 +
              b • Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) rho2 := by
        ext i j
        simp [Matrix.reindex, Matrix.submatrix, Matrix.add_apply, Matrix.smul_apply]
      simpa [hEq] using
        (SeparableStateGen.convex (a := a) (b := b)
          (rho1 := Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) rho1)
          (rho2 := Matrix.reindex (eα.prodCongr eβ) (eα.prodCongr eβ) rho2)
          ha hb hsum ih1 ih2)

lemma separableGen_reindex_prodComm {α : Type*} [Fintype α]
    (rho : Matrix (α × α) (α × α) ℂ)
    (h : @SeparableStateGen (α := α) (β := α) _ _ rho) :
    @SeparableStateGen (α := α) (β := α) _ _
      (Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) rho) := by
  classical
  induction h with
  | prod rhoA rhoB hA hB =>
      have hEq :
          Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) (rhoA ⊗ₖ rhoB) =
            rhoB ⊗ₖ rhoA := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        simp [Matrix.reindex, Matrix.submatrix, Matrix.kronecker_apply, mul_comm]
      simpa [hEq] using (SeparableStateGen.prod (rhoA := rhoB) (rhoB := rhoA) hB hA)
  | convex a b rho1 rho2 ha hb hsum h1 h2 ih1 ih2 =>
      have hEq :
          Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) (a • rho1 + b • rho2) =
            a • Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) rho1 +
              b • Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) rho2 := by
        ext i j
        simp [Matrix.reindex, Matrix.submatrix, Matrix.add_apply, Matrix.smul_apply]
      simpa [hEq] using
        (SeparableStateGen.convex (a := a) (b := b)
          (rho1 := Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) rho1)
          (rho2 := Matrix.reindex (Equiv.prodComm α α) (Equiv.prodComm α α) rho2)
          ha hb hsum ih1 ih2)

/-- 4-qutrit biseparable states: convex hull of the union of all bipartitions. -/
inductive Biseparable4₃ : QState4₃ → Prop
  | sep (p : Bipartition4₃) (rho : QState4₃) (h : SeparableAcross₃ p rho) :
      Biseparable4₃ rho
  | convex (a b : ℝ) (rho1 rho2 : QState4₃)
      (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
      (h1 : Biseparable4₃ rho1) (h2 : Biseparable4₃ rho2) :
      Biseparable4₃ (a • rho1 + b • rho2)

lemma biseparable4₃_avg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (rho : ι → QState4₃)
    (h : ∀ i ∈ s, Biseparable4₃ (rho i)) (hs : s.Nonempty) :
    Biseparable4₃ ((1 / (s.card : ℝ)) • ∑ i in s, rho i) := by
  classical
  revert h hs
  refine Finset.induction_on s ?hempty ?hstep
  · intro h hs'
    cases hs' with
    | intro x hx => cases hx
  · intro a s ha hrec h hs'
    by_cases hs0 : s.Nonempty
    · have hA : Biseparable4₃ (rho a) := h a (by simp [ha])
      have hS : Biseparable4₃ ((1 / (s.card : ℝ)) • ∑ i in s, rho i) :=
        hrec (by
          intro i hi
          exact h i (by simp [hi, ha]) ) hs0
      have hcard : (Finset.card (insert a s) : ℝ) = (s.card : ℝ) + 1 := by
        simp [ha]
      have hsum :
          (1 / (Finset.card (insert a s) : ℝ)) +
            ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) = 1 := by
        have hcard' : (Finset.card (insert a s) : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (Finset.card (insert a s) : ℝ) := by
            simpa [hcard] using (by exact_mod_cast (Nat.succ_pos _))
          exact ne_of_gt this
        field_simp [hcard, hcard'] ; ring
      have hEq :
          (1 / (Finset.card (insert a s) : ℝ)) • ∑ i in insert a s, rho i =
            (1 / (Finset.card (insert a s) : ℝ)) • rho a +
              ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) •
                ((1 / (s.card : ℝ)) • ∑ i in s, rho i) := by
        have hcard' : (s.card : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hs0))
        have hscalar :
            (1 / (Finset.card (insert a s) : ℝ)) =
              ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) *
                (1 / (s.card : ℝ)) := by
          field_simp [hcard', hcard]
        calc
          (1 / (Finset.card (insert a s) : ℝ)) • ∑ i in insert a s, rho i
              = (1 / (Finset.card (insert a s) : ℝ)) •
                  (rho a + ∑ i in s, rho i) := by
                    simp [Finset.sum_insert, ha, add_comm, add_left_comm, add_assoc]
          _ = (1 / (Finset.card (insert a s) : ℝ)) • rho a +
                (1 / (Finset.card (insert a s) : ℝ)) • ∑ i in s, rho i := by
                    simp [smul_add]
          _ = (1 / (Finset.card (insert a s) : ℝ)) • rho a +
                (((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) *
                  (1 / (s.card : ℝ))) • ∑ i in s, rho i := by
                    simp [hscalar]
          _ = (1 / (Finset.card (insert a s) : ℝ)) • rho a +
                ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) •
                  ((1 / (s.card : ℝ)) • ∑ i in s, rho i) := by
                    simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
      have hnonneg1 : 0 <= (1 / (Finset.card (insert a s) : ℝ)) := by
        have : (0 : ℝ) < (Finset.card (insert a s) : ℝ) := by
          simpa [hcard] using (by exact_mod_cast (Nat.succ_pos _))
        exact le_of_lt (one_div_pos.mpr this)
      have hnonneg2 : 0 <= ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) := by
        have hspos : 0 <= (s.card : ℝ) := by exact_mod_cast (Nat.zero_le _)
        have hpos : 0 < (Finset.card (insert a s) : ℝ) := by
          simpa [hcard] using (by exact_mod_cast (Nat.succ_pos _))
        exact div_nonneg hspos (le_of_lt hpos)
      have hconv :=
        Biseparable4₃.convex (a := (1 / (Finset.card (insert a s) : ℝ)))
          (b := ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)))
          (rho1 := rho a) (rho2 := ((1 / (s.card : ℝ)) • ∑ i in s, rho i))
          hnonneg1 hnonneg2 hsum hA hS
      have hEq_inv :
          ((Finset.card (insert a s) : ℝ) )⁻¹ • ∑ i in insert a s, rho i =
            ((Finset.card (insert a s) : ℝ) )⁻¹ • rho a +
              ((s.card : ℝ) / (Finset.card (insert a s) : ℝ)) •
                ((s.card : ℝ) )⁻¹ • ∑ i in s, rho i := by
        simpa [one_div, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hEq
      simpa [hEq_inv, one_div, smul_smul, mul_comm, mul_left_comm, mul_assoc] using hconv
    · -- s empty: average is just rho a
      have hs' : s = ∅ := by
        simpa [Finset.nonempty_iff_ne_empty] using hs0
      subst hs'
      have hA : Biseparable4₃ (rho a) := h a (by simp [ha])
      simpa using hA

lemma biseparable4₃_convex3 (a b c : ℝ) (rho1 rho2 rho3 : QState4₃)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hsum : a + b + c = 1)
    (h1 : Biseparable4₃ rho1) (h2 : Biseparable4₃ rho2) (h3 : Biseparable4₃ rho3) :
    Biseparable4₃ (a • rho1 + b • rho2 + c • rho3) := by
  classical
  by_cases hzero : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    have hc' : c = 1 := by linarith
    simp [ha', hb', hc'] at hsum
    simpa [ha', hb', hc'] using h3
  · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    let t : ℝ := a + b
    have ht : t = a + b := rfl
    have htnonneg : 0 <= t := by linarith
    have hsum' : t + c = 1 := by linarith
    have h1' : 0 <= a / t := by
      exact div_nonneg ha (le_of_lt hpos)
    have h2' : 0 <= b / t := by
      exact div_nonneg hb (le_of_lt hpos)
    have hsum12 : a / t + b / t = 1 := by
      field_simp [t, hzero]
    have h12 :
        Biseparable4₃ ((a / t) • rho1 + (b / t) • rho2) :=
      Biseparable4₃.convex (a := a / t) (b := b / t)
        (rho1 := rho1) (rho2 := rho2) h1' h2' hsum12 h1 h2
    have hEq :
        a • rho1 + b • rho2 + c • rho3 =
          t • ((a / t) • rho1 + (b / t) • rho2) + c • rho3 := by
      have htne : t ≠ 0 := by
        simpa [t] using hzero
      have h1 : t * (a / t) = a := by
        field_simp [htne]
      have h2 : t * (b / t) = b := by
        field_simp [htne]
      calc
        a • rho1 + b • rho2 + c • rho3
            = (t * (a / t)) • rho1 + (t * (b / t)) • rho2 + c • rho3 := by
                simp [h1, h2, add_assoc, add_left_comm, add_comm]
        _ = t • ((a / t) • rho1 + (b / t) • rho2) + c • rho3 := by
                simp [smul_add, smul_smul, mul_add, add_assoc, add_left_comm, add_comm]
    have hconv :=
      Biseparable4₃.convex (a := t) (b := c)
        (rho1 := (a / t) • rho1 + (b / t) • rho2) (rho2 := rho3)
        htnonneg hc hsum' h12 h3
    simpa [hEq] using hconv

lemma biseparable4₃_convex4 (a b c d : ℝ) (rho1 rho2 rho3 rho4 : QState4₃)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hd : 0 <= d)
    (hsum : a + b + c + d = 1)
    (h1 : Biseparable4₃ rho1) (h2 : Biseparable4₃ rho2)
    (h3 : Biseparable4₃ rho3) (h4 : Biseparable4₃ rho4) :
    Biseparable4₃ (a • rho1 + b • rho2 + c • rho3 + d • rho4) := by
  classical
  by_cases hzero : a + b + c = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    have hc' : c = 0 := by linarith
    have hd' : d = 1 := by linarith
    simpa [ha', hb', hc', hd'] using h4
  · have hpos : 0 < a + b + c := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    let t : ℝ := a + b + c
    have ht : t = a + b + c := rfl
    have htnonneg : 0 <= t := by linarith
    have hsum' : t + d = 1 := by linarith
    have h1' : 0 <= a / t := div_nonneg ha (le_of_lt hpos)
    have h2' : 0 <= b / t := div_nonneg hb (le_of_lt hpos)
    have h3' : 0 <= c / t := div_nonneg hc (le_of_lt hpos)
    have hsum123 : a / t + b / t + c / t = 1 := by
      field_simp [t, hzero]
    have h123 :
        Biseparable4₃ ((a / t) • rho1 + (b / t) • rho2 + (c / t) • rho3) :=
      biseparable4₃_convex3 (a / t) (b / t) (c / t) rho1 rho2 rho3
        h1' h2' h3' hsum123 h1 h2 h3
    have hEq :
        a • rho1 + b • rho2 + c • rho3 + d • rho4 =
          t • ((a / t) • rho1 + (b / t) • rho2 + (c / t) • rho3) + d • rho4 := by
      have htne : t ≠ 0 := by simpa [t] using hzero
      have ha1 : t * (a / t) = a := by field_simp [htne]
      have hb1 : t * (b / t) = b := by field_simp [htne]
      have hc1 : t * (c / t) = c := by field_simp [htne]
      calc
        a • rho1 + b • rho2 + c • rho3 + d • rho4
            = (t * (a / t)) • rho1 + (t * (b / t)) • rho2 +
                (t * (c / t)) • rho3 + d • rho4 := by
                  simp [ha1, hb1, hc1]
          _ = t • ((a / t) • rho1 + (b / t) • rho2 + (c / t) • rho3) + d • rho4 := by
                  simp [smul_add, smul_smul]
    have hconv :=
      Biseparable4₃.convex (a := t) (b := d)
        (rho1 := (a / t) • rho1 + (b / t) • rho2 + (c / t) • rho3)
        (rho2 := rho4) htnonneg hd hsum' h123 h4
    simpa [hEq] using hconv

/-! ## Concrete 4-Qutrit Atom States -/

/-- Concrete 4-qutrit atom states (chosen separable representatives). -/
noncomputable def atomState4₃ : Atom → QState4₃
  | Atom.psi0 =>
      Matrix.reindex (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (diagPure (0 : Fin 3) ⊗ₖ diagPure ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)))
  | Atom.psi22 =>
      Matrix.reindex (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (diagPure (1 : Fin 3) ⊗ₖ diagPure ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)))
  | Atom.psimix =>
      Matrix.reindex (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (diagPure (2 : Fin 3) ⊗ₖ diagPure ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3)))
  | Atom.product12Cross34 =>
      Matrix.reindex (equivOfPartition₃ Bipartition4₃.p12_34).symm
        (equivOfPartition₃ Bipartition4₃.p12_34).symm
        (diagPure ((0 : Fin 3), (0 : Fin 3)) ⊗ₖ diagPure ((0 : Fin 3), (0 : Fin 3)))
  | Atom.antisym12Sym34 =>
      Matrix.reindex (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (diagPure (0 : Fin 3) ⊗ₖ diagPure ((1 : Fin 3), (0 : Fin 3), (0 : Fin 3)))
  | Atom.basis0001 =>
      Matrix.reindex (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (diagPure (0 : Fin 3) ⊗ₖ diagPure ((2 : Fin 3), (0 : Fin 3), (0 : Fin 3)))

lemma separableAcross_p1_234 (i : Fin 3) (j : Fin 3 × Fin 3 × Fin 3) :
    SeparableAcross₃ Bipartition4₃.p1_234
      (Matrix.reindex (equivOfPartition₃ Bipartition4₃.p1_234).symm
        (equivOfPartition₃ Bipartition4₃.p1_234).symm (diagPure i ⊗ₖ diagPure j)) := by
  classical
  unfold SeparableAcross₃
  simp
  have hcancel :
      reindexToPartition₃ Bipartition4₃.p1_234
          ((diagPure i ⊗ₖ diagPure j).submatrix (equivOfPartition₃ Bipartition4₃.p1_234)
            (equivOfPartition₃ Bipartition4₃.p1_234)) =
        (diagPure i ⊗ₖ diagPure j) := by
    simpa using
      (reindexToPartition₃_symm (p := Bipartition4₃.p1_234) (rho := diagPure i ⊗ₖ diagPure j))
  simpa [hcancel] using
    (SeparableStateGen.prod (diagPure i) (diagPure j)
      (diagPure_isDensity i) (diagPure_isDensity j))

lemma separableAcross_p12_34 (i : Fin 3 × Fin 3) (j : Fin 3 × Fin 3) :
    SeparableAcross₃ Bipartition4₃.p12_34
      (Matrix.reindex (equivOfPartition₃ Bipartition4₃.p12_34).symm
        (equivOfPartition₃ Bipartition4₃.p12_34).symm (diagPure i ⊗ₖ diagPure j)) := by
  classical
  unfold SeparableAcross₃
  simp
  have hcancel :
      reindexToPartition₃ Bipartition4₃.p12_34
          ((diagPure i ⊗ₖ diagPure j).submatrix (equivOfPartition₃ Bipartition4₃.p12_34)
            (equivOfPartition₃ Bipartition4₃.p12_34)) =
        (diagPure i ⊗ₖ diagPure j) := by
    simpa using
      (reindexToPartition₃_symm (p := Bipartition4₃.p12_34) (rho := diagPure i ⊗ₖ diagPure j))
  simpa [hcancel] using
    (SeparableStateGen.prod (diagPure i) (diagPure j)
      (diagPure_isDensity i) (diagPure_isDensity j))

lemma atomState4₃_separable (a : Atom) :
    ∃ p : Bipartition4₃, SeparableAcross₃ p (atomState4₃ a) := by
  classical
  cases a with
  | psi0 =>
      refine ⟨Bipartition4₃.p1_234, ?_⟩
      simpa [atomState4₃] using
        (separableAcross_p1_234 (i := (0 : Fin 3)) (j := ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3))))
  | psi22 =>
      refine ⟨Bipartition4₃.p1_234, ?_⟩
      simpa [atomState4₃] using
        (separableAcross_p1_234 (i := (1 : Fin 3)) (j := ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3))))
  | psimix =>
      refine ⟨Bipartition4₃.p1_234, ?_⟩
      simpa [atomState4₃] using
        (separableAcross_p1_234 (i := (2 : Fin 3)) (j := ((0 : Fin 3), (0 : Fin 3), (0 : Fin 3))))
  | product12Cross34 =>
      refine ⟨Bipartition4₃.p12_34, ?_⟩
      simpa [atomState4₃] using
        (separableAcross_p12_34 (i := ((0 : Fin 3), (0 : Fin 3))) (j := ((0 : Fin 3), (0 : Fin 3))))
  | antisym12Sym34 =>
      refine ⟨Bipartition4₃.p1_234, ?_⟩
      simpa [atomState4₃] using
        (separableAcross_p1_234 (i := (0 : Fin 3)) (j := ((1 : Fin 3), (0 : Fin 3), (0 : Fin 3))))
  | basis0001 =>
      refine ⟨Bipartition4₃.p1_234, ?_⟩
      simpa [atomState4₃] using
        (separableAcross_p1_234 (i := (0 : Fin 3)) (j := ((2 : Fin 3), (0 : Fin 3), (0 : Fin 3))))

end

end Ppt
