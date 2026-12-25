import Mathlib
import Mathlib.Data.Matrix.Kronecker
import Ppt.Basic
import Ppt.Compat
import Ppt.Atoms
import Ppt.Bisep
import Ppt.Quantum
import Ppt.Qutrit
import Ppt.QI4
import Ppt.KernelDecide

namespace Ppt

open scoped BigOperators
open scoped ComplexOrder
open scoped Matrix
open Kronecker

/-! ## QI Biseparable Definitions (Qutrit) -/

section QIAbstract

/-  `stateOfWeight4₃ : Weight → QState4₃` is supplied externally. -/
variable (stateOfWeight4₃ : Weight → QState4₃)

/-- Bipartitions of type 1|3 (qutrit). -/
def isOneVsThree₃ : Bipartition4₃ → Prop
  | Bipartition4₃.p1_234 => True
  | Bipartition4₃.p2_134 => True
  | Bipartition4₃.p3_124 => True
  | Bipartition4₃.p4_123 => True
  | _ => False

/-- Bipartitions of type 2|2 (qutrit). -/
def isTwoVsTwo₃ : Bipartition4₃ → Prop
  | Bipartition4₃.p12_34 => True
  | Bipartition4₃.p13_24 => True
  | Bipartition4₃.p14_23 => True
  | _ => False

/--
`SeparableOnCut₃` with genuine cut dependence via `SeparableAcross₃`.
We map coarse cuts to the union of matching bipartitions.
-/
def SeparableOnCut₃ : Cut4 → Weight → Prop
  | Cut4.one_vs_three, w =>
      ∃ p, isOneVsThree₃ p ∧ SeparableAcross₃ p (stateOfWeight4₃ w)
  | Cut4.two_vs_two, w =>
      ∃ p, isTwoVsTwo₃ p ∧ SeparableAcross₃ p (stateOfWeight4₃ w)

/-- QI biseparability on weights (qutrit): convex hull over separable cuts. -/
inductive BiseparableQI₃ : Weight → Prop
  | sep (c : Cut4) (w : Weight) (h : SeparableOnCut₃ stateOfWeight4₃ c w) :
      BiseparableQI₃ w
  | convex (a b : Rat) (w1 w2 : Weight)
      (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
      (h1 : BiseparableQI₃ w1) (h2 : BiseparableQI₃ w2) :
      BiseparableQI₃ (a • w1 + b • w2)

/-- Convert a cut-separable weight state into `Biseparable4₃`. -/
lemma separableOnCut₃_to_biseparable4₃ (c : Cut4) (w : Weight)
    (h : SeparableOnCut₃ stateOfWeight4₃ c w) :
    Biseparable4₃ (stateOfWeight4₃ w) := by
  cases c <;> rcases h with ⟨p, _, hsep⟩ <;>
    exact Biseparable4₃.sep p (stateOfWeight4₃ w) hsep

/-- Fixed assignment of atoms to coarse cuts (can be refined later). -/
def atomCut₃ : Atom → Cut4
  | Atom.psi0 => Cut4.one_vs_three
  | Atom.psi22 => Cut4.two_vs_two
  | Atom.psimix => Cut4.one_vs_three
  | Atom.product12Cross34 => Cut4.two_vs_two
  | Atom.antisym12Sym34 => Cut4.two_vs_two
  | Atom.basis0001 => Cut4.one_vs_three

variable
  (hpsi0 : SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.psi0))
  (hpsi22 : SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.psi22))
  (hpsimix : SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.psimix))
  (hprod : SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.product12Cross34))
  (hantisym : SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.antisym12Sym34))
  (hbasis : SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.basis0001))

lemma atom_separable_on_atomCut₃ (a : Atom) :
    SeparableOnCut₃ stateOfWeight4₃ (atomCut₃ a) (atomWeight a) := by
  cases a with
  | psi0 =>
      simpa [atomCut₃] using hpsi0
  | psi22 =>
      simpa [atomCut₃] using hpsi22
  | psimix =>
      simpa [atomCut₃] using hpsimix
  | product12Cross34 =>
      simpa [atomCut₃] using hprod
  | antisym12Sym34 =>
      simpa [atomCut₃] using hantisym
  | basis0001 =>
      simpa [atomCut₃] using hbasis

lemma atom_separableOnCut₃ (a : Atom) :
    ∃ c : Cut4, SeparableOnCut₃ stateOfWeight4₃ c (atomWeight a) := by
  exact ⟨atomCut₃ a, atom_separable_on_atomCut₃ (stateOfWeight4₃ := stateOfWeight4₃)
    (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
    (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) a⟩

lemma atom_biseparableQI₃ (a : Atom) :
    BiseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃) (atomWeight a) := by
  refine BiseparableQI₃.sep (stateOfWeight4₃ := stateOfWeight4₃)
    (atomCut₃ a) (atomWeight a) ?_
  exact atom_separable_on_atomCut₃ (stateOfWeight4₃ := stateOfWeight4₃)
    (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
    (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) a

lemma biseparableWeight_to_QI₃ (w : Weight) :
    BiseparableWeight w → BiseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃) w := by
  intro h
  induction h with
  | atom a =>
      simpa using atom_biseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃)
        (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
        (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) a
  | convex a b w1 w2 ha hb hsum _ _ ih1 ih2 =>
      exact BiseparableQI₃.convex (stateOfWeight4₃ := stateOfWeight4₃)
        a b w1 w2 ha hb hsum ih1 ih2

lemma biseparableQI₃_to_biseparable4₃
    (stateOfWeight4₃_affine :
      ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
        stateOfWeight4₃ (a • w1 + b • w2) =
          (a : ℝ) • stateOfWeight4₃ w1 + (b : ℝ) • stateOfWeight4₃ w2)
    (w : Weight) :
    BiseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃) w →
      Biseparable4₃ (stateOfWeight4₃ w) := by
  intro h
  induction h with
  | sep c w hsep =>
      exact separableOnCut₃_to_biseparable4₃ (stateOfWeight4₃ := stateOfWeight4₃) c w hsep
  | convex a b w1 w2 ha hb hsum _ _ ih1 ih2 =>
      have ha' : (0 : ℝ) <= (a : ℝ) := by exact_mod_cast ha
      have hb' : (0 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
      have hsum' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hsum
      have hconv :
          Biseparable4₃ ((a : ℝ) • stateOfWeight4₃ w1 + (b : ℝ) • stateOfWeight4₃ w2) :=
        Biseparable4₃.convex (a := (a : ℝ)) (b := (b : ℝ))
          (rho1 := stateOfWeight4₃ w1) (rho2 := stateOfWeight4₃ w2)
          ha' hb' hsum' ih1 ih2
      simpa [stateOfWeight4₃_affine a b w1 w2 ha hb hsum] using hconv

lemma pppt_to_biseparableQI₃ (w : Weight) (h : pppt w) :
    BiseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃) w := by
  have hw : BiseparableWeight w := pppt_subset_bisep w h
  exact biseparableWeight_to_QI₃ (stateOfWeight4₃ := stateOfWeight4₃)
    (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
    (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) w hw

lemma pppt_to_biseparable4₃
    (stateOfWeight4₃_affine :
      ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
        stateOfWeight4₃ (a • w1 + b • w2) =
          (a : ℝ) • stateOfWeight4₃ w1 + (b : ℝ) • stateOfWeight4₃ w2)
    (w : Weight) (h : pppt w) : Biseparable4₃ (stateOfWeight4₃ w) := by
  have hqi :
      BiseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃) w :=
    pppt_to_biseparableQI₃ (stateOfWeight4₃ := stateOfWeight4₃)
      (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
      (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) w h
  exact biseparableQI₃_to_biseparable4₃ (stateOfWeight4₃ := stateOfWeight4₃)
    stateOfWeight4₃_affine w hqi

/-! ## Qutrit State-of-Weight Data Structures -/

structure StateOfWeight4₃Data where
  stateOfWeight4₃ : Weight → QState4₃
  affine :
    ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
      stateOfWeight4₃ (a • w1 + b • w2) =
        (a : ℝ) • stateOfWeight4₃ w1 + (b : ℝ) • stateOfWeight4₃ w2

structure AtomSeparableData₃ (stateOfWeight4₃ : Weight → QState4₃) : Prop where
  psi0 :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.psi0)
  psi22 :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.psi22)
  psimix :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.psimix)
  product12Cross34 :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.product12Cross34)
  antisym12Sym34 :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.antisym12Sym34)
  basis0001 :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.basis0001)

theorem pppt_state_biseparable4₃ (D : StateOfWeight4₃Data)
    (A : AtomSeparableData₃ D.stateOfWeight4₃) (w : Weight) (h : pppt w) :
    Biseparable4₃ (D.stateOfWeight4₃ w) := by
  simpa using
    (pppt_to_biseparable4₃ (stateOfWeight4₃ := D.stateOfWeight4₃)
      (hpsi0 := A.psi0) (hpsi22 := A.psi22) (hpsimix := A.psimix)
      (hprod := A.product12Cross34) (hantisym := A.antisym12Sym34) (hbasis := A.basis0001)
      (stateOfWeight4₃_affine := D.affine) w h)

lemma psi0_separable_on_cut_of_unindex₃ (stateOfWeight4₃ : Weight → QState4₃)
    (rho :
      Matrix (Left₃ Bipartition4₃.p1_234 × Right₃ Bipartition4₃.p1_234)
        (Left₃ Bipartition4₃.p1_234 × Right₃ Bipartition4₃.p1_234) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4₃ (atomWeight Atom.psi0) =
      unindexFromPartition₃ Bipartition4₃.p1_234 rho) :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.psi0) := by
  refine ⟨Bipartition4₃.p1_234, ?_, ?_⟩
  · simp [isOneVsThree₃]
  ·
    rw [hstate]
    exact separableAcross_of_unindex_gen (p := Bipartition4₃.p1_234) (rho := rho) hsep

lemma psi22_separable_on_cut_of_unindex₃ (stateOfWeight4₃ : Weight → QState4₃)
    (rho :
      Matrix (Left₃ Bipartition4₃.p12_34 × Right₃ Bipartition4₃.p12_34)
        (Left₃ Bipartition4₃.p12_34 × Right₃ Bipartition4₃.p12_34) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4₃ (atomWeight Atom.psi22) =
      unindexFromPartition₃ Bipartition4₃.p12_34 rho) :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.psi22) := by
  refine ⟨Bipartition4₃.p12_34, ?_, ?_⟩
  · simp [isTwoVsTwo₃]
  ·
    rw [hstate]
    exact separableAcross_of_unindex_gen (p := Bipartition4₃.p12_34) (rho := rho) hsep

lemma psimix_separable_on_cut_of_unindex₃ (stateOfWeight4₃ : Weight → QState4₃)
    (rho :
      Matrix (Left₃ Bipartition4₃.p1_234 × Right₃ Bipartition4₃.p1_234)
        (Left₃ Bipartition4₃.p1_234 × Right₃ Bipartition4₃.p1_234) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4₃ (atomWeight Atom.psimix) =
      unindexFromPartition₃ Bipartition4₃.p1_234 rho) :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.psimix) := by
  refine ⟨Bipartition4₃.p1_234, ?_, ?_⟩
  · simp [isOneVsThree₃]
  ·
    rw [hstate]
    exact separableAcross_of_unindex_gen (p := Bipartition4₃.p1_234) (rho := rho) hsep

lemma product12Cross34_separable_on_cut_of_unindex₃ (stateOfWeight4₃ : Weight → QState4₃)
    (rho :
      Matrix (Left₃ Bipartition4₃.p12_34 × Right₃ Bipartition4₃.p12_34)
        (Left₃ Bipartition4₃.p12_34 × Right₃ Bipartition4₃.p12_34) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4₃ (atomWeight Atom.product12Cross34) =
      unindexFromPartition₃ Bipartition4₃.p12_34 rho) :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.product12Cross34) := by
  refine ⟨Bipartition4₃.p12_34, ?_, ?_⟩
  · simp [isTwoVsTwo₃]
  ·
    rw [hstate]
    exact separableAcross_of_unindex_gen (p := Bipartition4₃.p12_34) (rho := rho) hsep

lemma antisym12Sym34_separable_on_cut_of_unindex₃ (stateOfWeight4₃ : Weight → QState4₃)
    (rho :
      Matrix (Left₃ Bipartition4₃.p12_34 × Right₃ Bipartition4₃.p12_34)
        (Left₃ Bipartition4₃.p12_34 × Right₃ Bipartition4₃.p12_34) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4₃ (atomWeight Atom.antisym12Sym34) =
      unindexFromPartition₃ Bipartition4₃.p12_34 rho) :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.two_vs_two (atomWeight Atom.antisym12Sym34) := by
  refine ⟨Bipartition4₃.p12_34, ?_, ?_⟩
  · simp [isTwoVsTwo₃]
  ·
    rw [hstate]
    exact separableAcross_of_unindex_gen (p := Bipartition4₃.p12_34) (rho := rho) hsep

lemma basis0001_separable_on_cut_of_unindex₃ (stateOfWeight4₃ : Weight → QState4₃)
    (rho :
      Matrix (Left₃ Bipartition4₃.p1_234 × Right₃ Bipartition4₃.p1_234)
        (Left₃ Bipartition4₃.p1_234 × Right₃ Bipartition4₃.p1_234) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4₃ (atomWeight Atom.basis0001) =
      unindexFromPartition₃ Bipartition4₃.p1_234 rho) :
    SeparableOnCut₃ stateOfWeight4₃ Cut4.one_vs_three (atomWeight Atom.basis0001) := by
  refine ⟨Bipartition4₃.p1_234, ?_, ?_⟩
  · simp [isOneVsThree₃]
  ·
    rw [hstate]
    exact separableAcross_of_unindex_gen (p := Bipartition4₃.p1_234) (rho := rho) hsep

end QIAbstract

/-! ## Qutrit State-of-Weight Models -/

structure StateOfWeight4₃Model where
  rho4 : QState4₃
  rho31 : QState4₃
  rho22 : QState4₃
  rho211 : QState4₃

noncomputable def stateOfWeight4₃_ofModel (M : StateOfWeight4₃Model) : Weight → QState4₃ :=
  fun w =>
    (w.w4 : ℝ) • M.rho4 + (w.w31 : ℝ) • M.rho31 +
    (w.w22 : ℝ) • M.rho22 + (w.w211 : ℝ) • M.rho211

lemma stateOfWeight4₃_ofModel_affine (M : StateOfWeight4₃Model) :
    ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
      stateOfWeight4₃_ofModel M (a • w1 + b • w2) =
        (a : ℝ) • stateOfWeight4₃_ofModel M w1 + (b : ℝ) • stateOfWeight4₃_ofModel M w2 := by
  intro a b w1 w2 _ _ _
  ext i j
  simp [stateOfWeight4₃_ofModel, mul_add, add_mul, Matrix.add_apply, Matrix.smul_apply]
  ring

noncomputable def stateDataOfModel₃ (M : StateOfWeight4₃Model) : StateOfWeight4₃Data :=
  { stateOfWeight4₃ := stateOfWeight4₃_ofModel M
    affine := stateOfWeight4₃_ofModel_affine M }

/-! ## Concrete Qutrit Weight State -/

/-- Four fixed basis indices in `Idx4₃` used to embed weights. -/
def idx4₃_0 : Idx4₃ := (0, 0, 0, 0)
def idx4₃_1 : Idx4₃ := (0, 0, 0, 1)
def idx4₃_2 : Idx4₃ := (0, 0, 1, 0)
def idx4₃_3 : Idx4₃ := (0, 1, 0, 0)

noncomputable def weightModel4₃ : StateOfWeight4₃Model :=
  { rho4 := diagPure idx4₃_0
    rho31 := diagPure idx4₃_1
    rho22 := diagPure idx4₃_2
    rho211 := diagPure idx4₃_3 }

/-- Concrete 4-qutrit embedding of weights (diagonal classical mixture). -/
noncomputable def stateOfWeight4₃ : Weight → QState4₃ :=
  stateOfWeight4₃_ofModel weightModel4₃

lemma stateOfWeight4₃_affine_real (a b : Rat) (w1 w2 : Weight)
    (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1) :
    stateOfWeight4₃ (a • w1 + b • w2) =
      (a : ℝ) • stateOfWeight4₃ w1 + (b : ℝ) • stateOfWeight4₃ w2 := by
  simpa [stateOfWeight4₃] using (stateOfWeight4₃_ofModel_affine weightModel4₃ a b w1 w2 ha hb hsum)

noncomputable def stateData4₃ : StateOfWeight4₃Data := stateDataOfModel₃ weightModel4₃

/-! ## Concrete Qutrit Separability Proofs -/

noncomputable section

lemma unindexFromPartition₃_p1_234_diagPure (i1 i2 i3 i4 : Fin 3) :
    unindexFromPartition₃ Bipartition4₃.p1_234
      (diagPure i1 ⊗ₖ diagPure ((i2, i3, i4) : Fin 3 × Fin 3 × Fin 3)) =
    diagPure ((i1, i2, i3, i4) : Idx4₃) := by
  ext a b
  by_cases h : a = b
  · subst h
    by_cases h1 : a.1 = i1
    · by_cases h2 : a.2 = (i2, i3, i4)
      · have hidx : a = (i1, i2, i3, i4) := by
          exact Prod.ext h1 h2
        simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
          Matrix.kronecker_apply, h1, h2, hidx]
      · have hidx : a ≠ (i1, i2, i3, i4) := by
          intro hidx
          apply h2
          simp [hidx]
        simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
          Matrix.kronecker_apply, h1, h2, hidx]
    · have hidx : a ≠ (i1, i2, i3, i4) := by
        intro hidx
        apply h1
        simp [hidx]
      simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
        Matrix.kronecker_apply, h1, hidx]
  ·
    by_cases hab1 : a.1 = b.1
    · by_cases hab2 : a.2 = b.2
      · exfalso
        exact h (Prod.ext hab1 hab2)
      ·
        simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
          Matrix.kronecker_apply, h, hab1, hab2]
    ·
      simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
        Matrix.kronecker_apply, h, hab1]

lemma unindexFromPartition₃_p12_34_diagPure (i1 i2 i3 i4 : Fin 3) :
    unindexFromPartition₃ Bipartition4₃.p12_34
      (diagPure ((i1, i2) : Fin 3 × Fin 3) ⊗ₖ diagPure ((i3, i4) : Fin 3 × Fin 3)) =
    diagPure ((i1, i2, i3, i4) : Idx4₃) := by
  ext a b
  by_cases h : a = b
  · subst h
    by_cases hL : (a.1, a.2.1) = (i1, i2)
    · by_cases hR : (a.2.2.1, a.2.2.2) = (i3, i4)
      · have h1 : a.1 = i1 := by simpa using congrArg Prod.fst hL
        have h2 : a.2.1 = i2 := by simpa using congrArg Prod.snd hL
        have h22 : a.2.2 = (i3, i4) := by simpa using hR
        have ha2 : a.2 = (i2, i3, i4) := Prod.ext h2 h22
        have hidx : a = (i1, i2, i3, i4) := Prod.ext h1 ha2
        simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
          Matrix.kronecker_apply, hL, hR, hidx]
      · have hidx : a ≠ (i1, i2, i3, i4) := by
          intro hidx
          apply hR
          simp [hidx]
        simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
          Matrix.kronecker_apply, hL, hR, hidx]
    · have hidx : a ≠ (i1, i2, i3, i4) := by
        intro hidx
        apply hL
        simp [hidx]
      simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
        Matrix.kronecker_apply, hL, hidx]
  ·
    by_cases hab12 : (a.1, a.2.1) = (b.1, b.2.1)
    · by_cases hab22 : a.2.2 = b.2.2
      ·
        have hab1 : a.1 = b.1 := by simpa using congrArg Prod.fst hab12
        have hab21 : a.2.1 = b.2.1 := by simpa using congrArg Prod.snd hab12
        have hab2 : a.2 = b.2 := Prod.ext hab21 hab22
        exfalso
        exact h (Prod.ext hab1 hab2)
      ·
        simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
          Matrix.kronecker_apply, h, hab12, hab22]
    ·
      simp [unindexFromPartition₃, diagPure, Matrix.reindex, Matrix.diagonal, equivOfPartition₃,
        Matrix.kronecker_apply, h, hab12]

lemma diagPure_separable_p1_234 (i1 i2 i3 i4 : Fin 3) :
    SeparableAcross₃ Bipartition4₃.p1_234 (diagPure ((i1, i2, i3, i4) : Idx4₃)) := by
  have hsep : SeparableStateGen (diagPure i1 ⊗ₖ diagPure ((i2, i3, i4) : Fin 3 × Fin 3 × Fin 3)) :=
    SeparableStateGen.prod (diagPure i1)
      (diagPure ((i2, i3, i4) : Fin 3 × Fin 3 × Fin 3))
      (diagPure_isDensity i1)
      (diagPure_isDensity ((i2, i3, i4) : Fin 3 × Fin 3 × Fin 3))
  have h :=
    separableAcross_of_unindex_gen (p := Bipartition4₃.p1_234)
      (rho := diagPure i1 ⊗ₖ diagPure ((i2, i3, i4) : Fin 3 × Fin 3 × Fin 3)) hsep
  simpa [unindexFromPartition₃_p1_234_diagPure] using h

lemma diagPure_separable_p12_34 (i1 i2 i3 i4 : Fin 3) :
    SeparableAcross₃ Bipartition4₃.p12_34 (diagPure ((i1, i2, i3, i4) : Idx4₃)) := by
  have hsep : SeparableStateGen
      (diagPure ((i1, i2) : Fin 3 × Fin 3) ⊗ₖ diagPure ((i3, i4) : Fin 3 × Fin 3)) :=
    SeparableStateGen.prod (diagPure ((i1, i2) : Fin 3 × Fin 3))
      (diagPure ((i3, i4) : Fin 3 × Fin 3))
      (diagPure_isDensity ((i1, i2) : Fin 3 × Fin 3))
      (diagPure_isDensity ((i3, i4) : Fin 3 × Fin 3))
  have h :=
    separableAcross_of_unindex_gen (p := Bipartition4₃.p12_34)
      (rho := diagPure ((i1, i2) : Fin 3 × Fin 3) ⊗ₖ diagPure ((i3, i4) : Fin 3 × Fin 3)) hsep
  simpa [unindexFromPartition₃_p12_34_diagPure] using h

lemma reindexToPartition₃_add (p : Bipartition4₃) (A B : QState4₃) :
    reindexToPartition₃ p (A + B) = reindexToPartition₃ p A + reindexToPartition₃ p B := by
  ext i j
  simp [reindexToPartition₃, Matrix.reindex, Matrix.add_apply]

lemma reindexToPartition₃_smul (p : Bipartition4₃) (a : ℝ) (A : QState4₃) :
    reindexToPartition₃ p (a • A) = a • reindexToPartition₃ p A := by
  ext i j
  simp [reindexToPartition₃, Matrix.reindex, Matrix.smul_apply]

lemma separableAcross₃_convex (p : Bipartition4₃)
    (a b : ℝ) (rho1 rho2 : QState4₃)
    (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
    (h1 : SeparableAcross₃ p rho1) (h2 : SeparableAcross₃ p rho2) :
    SeparableAcross₃ p (a • rho1 + b • rho2) := by
  classical
  have h1' :
      @SeparableStateGen (α := Left₃ p) (β := Right₃ p)
        (instFintypeLeft₃ p) (instFintypeRight₃ p) (reindexToPartition₃ p rho1) := by
    simpa [SeparableAcross₃] using h1
  have h2' :
      @SeparableStateGen (α := Left₃ p) (β := Right₃ p)
        (instFintypeLeft₃ p) (instFintypeRight₃ p) (reindexToPartition₃ p rho2) := by
    simpa [SeparableAcross₃] using h2
  have hconv :=
    @SeparableStateGen.convex (α := Left₃ p) (β := Right₃ p)
      (instFintypeLeft₃ p) (instFintypeRight₃ p)
      (a := a) (b := b)
      (rho1 := reindexToPartition₃ p rho1) (rho2 := reindexToPartition₃ p rho2)
      ha hb hsum h1' h2'
  have hreindex :
      reindexToPartition₃ p (a • rho1 + b • rho2) =
        a • reindexToPartition₃ p rho1 + b • reindexToPartition₃ p rho2 := by
    calc
      reindexToPartition₃ p (a • rho1 + b • rho2)
          = reindexToPartition₃ p (a • rho1) + reindexToPartition₃ p (b • rho2) := by
              simp [reindexToPartition₃_add]
      _ = a • reindexToPartition₃ p rho1 + b • reindexToPartition₃ p rho2 := by
              simp [reindexToPartition₃_smul]
  simpa [SeparableAcross₃, hreindex] using hconv

lemma stateOfWeight4₃_psi0 :
    stateOfWeight4₃ (atomWeight Atom.psi0) = diagPure idx4₃_0 := by
  simp [stateOfWeight4₃, stateOfWeight4₃_ofModel, weightModel4₃, atomWeight, idx4₃_0,
    idx4₃_1, idx4₃_2, idx4₃_3]

lemma stateOfWeight4₃_psi22 :
    stateOfWeight4₃ (atomWeight Atom.psi22) = diagPure idx4₃_2 := by
  simp [stateOfWeight4₃, stateOfWeight4₃_ofModel, weightModel4₃, atomWeight, idx4₃_0,
    idx4₃_1, idx4₃_2, idx4₃_3]

lemma stateOfWeight4₃_antisym12Sym34 :
    stateOfWeight4₃ (atomWeight Atom.antisym12Sym34) = diagPure idx4₃_1 := by
  simp [stateOfWeight4₃, stateOfWeight4₃_ofModel, weightModel4₃, atomWeight, idx4₃_0,
    idx4₃_1, idx4₃_2, idx4₃_3]

lemma stateOfWeight4₃_psimix :
    stateOfWeight4₃ (atomWeight Atom.psimix) =
      (4 / 7 : ℝ) • diagPure idx4₃_1 + (3 / 7 : ℝ) • diagPure idx4₃_3 := by
  simp [stateOfWeight4₃, stateOfWeight4₃_ofModel, weightModel4₃, atomWeight, idx4₃_0,
    idx4₃_1, idx4₃_2, idx4₃_3, add_comm, add_left_comm, add_assoc]

lemma stateOfWeight4₃_product12Cross34 :
    stateOfWeight4₃ (atomWeight Atom.product12Cross34) =
      (1 / 2 : ℝ) • diagPure idx4₃_0 + (1 / 2 : ℝ) • diagPure idx4₃_1 := by
  simp [stateOfWeight4₃, stateOfWeight4₃_ofModel, weightModel4₃, atomWeight, idx4₃_0,
    idx4₃_1, idx4₃_2, idx4₃_3, add_comm, add_left_comm, add_assoc]

lemma stateOfWeight4₃_basis0001 :
    stateOfWeight4₃ (atomWeight Atom.basis0001) =
      (1 / 4 : ℝ) • diagPure idx4₃_0 + (3 / 4 : ℝ) • diagPure idx4₃_1 := by
  simp [stateOfWeight4₃, stateOfWeight4₃_ofModel, weightModel4₃, atomWeight, idx4₃_0,
    idx4₃_1, idx4₃_2, idx4₃_3, add_comm, add_left_comm, add_assoc]

noncomputable def atomSeparableData4₃ : AtomSeparableData₃ stateOfWeight4₃ :=
  { psi0 := by
      refine ⟨Bipartition4₃.p1_234, ?_, ?_⟩
      · simp [isOneVsThree₃]
      ·
        have hsep := diagPure_separable_p1_234 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (0 : Fin 3)
        simpa [stateOfWeight4₃_psi0, idx4₃_0, -atomWeight_psi0] using hsep
    psi22 := by
      refine ⟨Bipartition4₃.p12_34, ?_, ?_⟩
      · simp [isTwoVsTwo₃]
      ·
        have hsep := diagPure_separable_p12_34 (0 : Fin 3) (0 : Fin 3) (1 : Fin 3) (0 : Fin 3)
        simpa [stateOfWeight4₃_psi22, idx4₃_2, -atomWeight_psi22] using hsep
    psimix := by
      refine ⟨Bipartition4₃.p1_234, ?_, ?_⟩
      · simp [isOneVsThree₃]
      ·
        have h1 := diagPure_separable_p1_234 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (1 : Fin 3)
        have h2 := diagPure_separable_p1_234 (0 : Fin 3) (1 : Fin 3) (0 : Fin 3) (0 : Fin 3)
        have hconv :=
          separableAcross₃_convex (p := Bipartition4₃.p1_234)
            (a := (4 / 7 : ℝ)) (b := (3 / 7 : ℝ))
            (rho1 := diagPure idx4₃_1) (rho2 := diagPure idx4₃_3)
            (by norm_num) (by norm_num) (by norm_num) h1 h2
        simpa [stateOfWeight4₃_psimix, idx4₃_1, idx4₃_3, -atomWeight_psimix] using hconv
    product12Cross34 := by
      refine ⟨Bipartition4₃.p12_34, ?_, ?_⟩
      · simp [isTwoVsTwo₃]
      ·
        have h1 := diagPure_separable_p12_34 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (0 : Fin 3)
        have h2 := diagPure_separable_p12_34 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (1 : Fin 3)
        have hconv :=
          separableAcross₃_convex (p := Bipartition4₃.p12_34)
            (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
            (rho1 := diagPure idx4₃_0) (rho2 := diagPure idx4₃_1)
            (by norm_num) (by norm_num) (by norm_num) h1 h2
        simpa [stateOfWeight4₃_product12Cross34, idx4₃_0, idx4₃_1, -atomWeight_product12Cross34]
          using hconv
    antisym12Sym34 := by
      refine ⟨Bipartition4₃.p12_34, ?_, ?_⟩
      · simp [isTwoVsTwo₃]
      ·
        have hsep := diagPure_separable_p12_34 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (1 : Fin 3)
        simpa [stateOfWeight4₃_antisym12Sym34, idx4₃_1, -atomWeight_antisym12Sym34] using hsep
    basis0001 := by
      refine ⟨Bipartition4₃.p1_234, ?_, ?_⟩
      · simp [isOneVsThree₃]
      ·
        have h1 := diagPure_separable_p1_234 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (0 : Fin 3)
        have h2 := diagPure_separable_p1_234 (0 : Fin 3) (0 : Fin 3) (0 : Fin 3) (1 : Fin 3)
        have hconv :=
          separableAcross₃_convex (p := Bipartition4₃.p1_234)
            (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ))
            (rho1 := diagPure idx4₃_0) (rho2 := diagPure idx4₃_1)
            (by norm_num) (by norm_num) (by norm_num) h1 h2
        simpa [stateOfWeight4₃_basis0001, idx4₃_0, idx4₃_1, -atomWeight_basis0001] using hconv }

/-- Final concrete QI theorem for the 4-qutrit embedding. -/
theorem pppt_state_biseparable4₃_concrete (w : Weight) (h : pppt w) :
    Biseparable4₃ (stateOfWeight4₃ w) := by
  exact pppt_state_biseparable4₃ stateData4₃ atomSeparableData4₃ w h

end

/-! ## Young Projector Definitions -/

abbrev S4 := Equiv.Perm (Fin 4)

/-- Access components of an `Idx4₃` tuple by index. -/
def idx4₃_get : Idx4₃ → Fin 4 → Fin 3
  | (a, _, _, _), 0 => a
  | (_, b, _, _), 1 => b
  | (_, _, c, _), 2 => c
  | (_, _, _, d), 3 => d

/-- Build an `Idx4₃` tuple from a function. -/
def idx4₃_mk (f : Fin 4 → Fin 3) : Idx4₃ := (f 0, f 1, f 2, f 3)

lemma idx4₃_get_mk (f : Fin 4 → Fin 3) : idx4₃_get (idx4₃_mk f) = f := by
  funext i
  fin_cases i <;> rfl

lemma idx4₃_mk_get (x : Idx4₃) : idx4₃_mk (idx4₃_get x) = x := by
  cases x with
  | mk a rest =>
    cases rest with
    | mk b rest2 =>
      cases rest2 with
      | mk c d =>
        rfl

/-- Action of a permutation on `Fin 4 → Fin 3`. -/
def permuteFun (σ : S4) : (Fin 4 → Fin 3) ≃ (Fin 4 → Fin 3) :=
  { toFun := fun f i => f (σ⁻¹ i)
    invFun := fun f i => f (σ i)
    left_inv := by
      intro f
      funext i
      simp
    right_inv := by
      intro f
      funext i
      simp }

/-- Equivalence between `Idx4₃` and functions `Fin 4 → Fin 3`. -/
def idx4₃_equiv : Idx4₃ ≃ (Fin 4 → Fin 3) :=
  { toFun := idx4₃_get
    invFun := idx4₃_mk
    left_inv := idx4₃_mk_get
    right_inv := idx4₃_get_mk }

/-- Permute tensor factors of `Idx4₃` by a permutation of `Fin 4`. -/
def permuteIdx4₃ (σ : S4) : Idx4₃ ≃ Idx4₃ :=
  Equiv.trans idx4₃_equiv (Equiv.trans (permuteFun σ) idx4₃_equiv.symm)

/-- Conjugation action of a permutation on 4-qutrit matrices. -/
def act4 (σ : S4) (ρ : QState4₃) : QState4₃ :=
  Matrix.reindex (permuteIdx4₃ σ) (permuteIdx4₃ σ) ρ

/-- Permutation matrix on the 4-qutrit space. -/
def permMatrix (σ : S4) : QState4₃ :=
  (Equiv.Perm.permMatrix (σ := (permuteIdx4₃ σ)) (R := ℂ))

/-- Permutation matrix on the 4-qutrit space (ℚ-coefficients, for computation). -/
def permMatrixRat (σ : S4) : Matrix Idx4₃ Idx4₃ ℚ :=
  (Equiv.Perm.permMatrix (σ := (permuteIdx4₃ σ)) (R := ℚ))

/-- Twirl (average) over the S4 action. -/
noncomputable def twirl4 (ρ : QState4₃) : QState4₃ :=
  (1 / (Fintype.card S4 : ℚ)) • ∑ σ, act4 σ ρ

noncomputable def twirl4_real (ρ : QState4₃) : QState4₃ :=
  (1 / (Fintype.card S4 : ℝ)) • ∑ σ, act4 σ ρ

lemma rat_smul_eq_real_smul {n : Type*} [Fintype n]
    (q : ℚ) (A : Matrix n n ℂ) :
    (q • A) = ((q : ℝ) • A) := by
  ext i j
  simp [Matrix.smul_apply]

lemma twirl4_eq_twirl4_real (ρ : QState4₃) : twirl4 ρ = twirl4_real ρ := by
  ext i j
  simp [twirl4, twirl4_real, Matrix.smul_apply]

/-- Young diagram shapes for 4 boxes (excluding 1111 for qutrits). -/
inductive YoungShape4
  | y4 | y31 | y22 | y211
  deriving DecidableEq

instance : Fintype YoungShape4 :=
  ⟨{YoungShape4.y4, YoungShape4.y31, YoungShape4.y22, YoungShape4.y211}, by
    intro s
    cases s <;> simp⟩

/-- Conjugacy-class tags for S4 cycle types. -/
inductive CycleTag
  | c1 | c2 | c22 | c3 | c4
  deriving DecidableEq

/-- Count fixed points in S4. -/
def numFixedS4 (σ : S4) : Nat :=
  ((Finset.univ : Finset (Fin 4)).filter (fun i => σ i = i)).card

/-- Detect a 2-cycle in S4 (Boolean, for fast cycle tags). -/
def hasTwoCycleS4 (σ : S4) : Bool :=
  decide (∃ i : Fin 4, σ (σ i) = i ∧ σ i ≠ i)

/-- Lightweight cycle tag for S4 (without `cycleType`). -/
def cycleTagS4 (σ : S4) : CycleTag :=
  let k := numFixedS4 σ
  if k = 4 then CycleTag.c1
  else if k = 2 then CycleTag.c2
  else if k = 1 then CycleTag.c3
  else if hasTwoCycleS4 σ = true then CycleTag.c22
  else CycleTag.c4

/-- Backwards-compatible name. -/
def cycleTag (σ : S4) : CycleTag := cycleTagS4 σ

/-- Irreducible character values for S4 (partitions 4, 31, 22, 211). -/
def charVal (shape : YoungShape4) (σ : S4) : ℤ :=
  match shape, cycleTagS4 σ with
  | YoungShape4.y4, _ => 1
  | YoungShape4.y31, CycleTag.c1 => 3
  | YoungShape4.y31, CycleTag.c2 => 1
  | YoungShape4.y31, CycleTag.c22 => -1
  | YoungShape4.y31, CycleTag.c3 => 0
  | YoungShape4.y31, CycleTag.c4 => -1
  | YoungShape4.y22, CycleTag.c1 => 2
  | YoungShape4.y22, CycleTag.c2 => 0
  | YoungShape4.y22, CycleTag.c22 => 2
  | YoungShape4.y22, CycleTag.c3 => -1
  | YoungShape4.y22, CycleTag.c4 => 0
  | YoungShape4.y211, CycleTag.c1 => 3
  | YoungShape4.y211, CycleTag.c2 => -1
  | YoungShape4.y211, CycleTag.c22 => -1
  | YoungShape4.y211, CycleTag.c3 => 0
  | YoungShape4.y211, CycleTag.c4 => 1

/-- Character values by conjugacy-class tag (ℚ). -/
def charValTag (shape : YoungShape4) : CycleTag → ℚ
  | CycleTag.c1 =>
      match shape with
      | YoungShape4.y4 => 1
      | YoungShape4.y31 => 3
      | YoungShape4.y22 => 2
      | YoungShape4.y211 => 3
  | CycleTag.c2 =>
      match shape with
      | YoungShape4.y4 => 1
      | YoungShape4.y31 => 1
      | YoungShape4.y22 => 0
      | YoungShape4.y211 => -1
  | CycleTag.c22 =>
      match shape with
      | YoungShape4.y4 => 1
      | YoungShape4.y31 => -1
      | YoungShape4.y22 => 2
      | YoungShape4.y211 => -1
  | CycleTag.c3 =>
      match shape with
      | YoungShape4.y4 => 1
      | YoungShape4.y31 => 0
      | YoungShape4.y22 => -1
      | YoungShape4.y211 => 0
  | CycleTag.c4 =>
      match shape with
      | YoungShape4.y4 => 1
      | YoungShape4.y31 => -1
      | YoungShape4.y22 => 0
      | YoungShape4.y211 => 1

/-- Dimensions of the S4 irreps (partitions 4, 31, 22, 211). -/
def irrepDim : YoungShape4 → ℚ
  | YoungShape4.y4 => 1
  | YoungShape4.y31 => 3
  | YoungShape4.y22 => 2
  | YoungShape4.y211 => 3

/-- Helper: build a finset from a list. -/
def fs (l : List (Fin 4)) : Finset (Fin 4) := l.toFinset

/-- Row sets for a fixed standard tableau. -/
def rowSets4 : YoungShape4 → List (Finset (Fin 4))
  | YoungShape4.y4 => [fs [0, 1, 2, 3]]
  | YoungShape4.y31 => [fs [0, 1, 2], fs [3]]
  | YoungShape4.y22 => [fs [0, 1], fs [2, 3]]
  | YoungShape4.y211 => [fs [0, 1], fs [2], fs [3]]

/-- Column sets for a fixed standard tableau. -/
def colSets4 : YoungShape4 → List (Finset (Fin 4))
  | YoungShape4.y4 => [fs [0], fs [1], fs [2], fs [3]]
  | YoungShape4.y31 => [fs [0, 3], fs [1], fs [2]]
  | YoungShape4.y22 => [fs [0, 2], fs [1, 3]]
  | YoungShape4.y211 => [fs [0, 2, 3], fs [1]]

/-- A permutation preserves a subset. -/
def preserves (σ : S4) (s : Finset (Fin 4)) : Prop :=
  ∀ x, x ∈ s → σ x ∈ s

/-- A permutation preserves all subsets in a list. -/
def preservesAll (σ : S4) (sets : List (Finset (Fin 4))) : Prop :=
  ∀ s ∈ sets, preserves σ s

/-- Row group as permutations preserving row sets. -/
noncomputable def rowGroup (shape : YoungShape4) : Finset S4 := by
  classical
  exact Finset.filter (fun σ => preservesAll σ (rowSets4 shape)) Finset.univ

/-- Column group as permutations preserving column sets. -/
noncomputable def colGroup (shape : YoungShape4) : Finset S4 := by
  classical
  exact Finset.filter (fun σ => preservesAll σ (colSets4 shape)) Finset.univ

/-- Sign of a permutation, cast to ℂ. -/
def permSign (σ : S4) : ℂ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- Row symmetrizer sum. -/
noncomputable def rowSum (shape : YoungShape4) : QState4₃ :=
  ∑ σ in rowGroup shape, permMatrix σ

/-- Column antisymmetrizer sum. -/
noncomputable def colAltSum (shape : YoungShape4) : QState4₃ :=
  ∑ σ in colGroup shape, permSign σ • permMatrix σ

/-- Young symmetrizer (row-symmetrizer times column-antisymmetrizer). -/
noncomputable def youngSym (shape : YoungShape4) : QState4₃ :=
  rowSum shape * colAltSum shape

/-- Conjugacy-class finset by `cycleTagS4`. -/
def classSet (tag : CycleTag) : Finset S4 :=
  Finset.filter (fun σ => cycleTagS4 σ = tag) Finset.univ

/-- Class sum of permutation matrices (ℚ). -/
def classSumRat (tag : CycleTag) : Matrix Idx4₃ Idx4₃ ℚ :=
  ∑ σ in classSet tag, permMatrixRat σ

/-- Cached class sums (computed once each). -/
def classSumRat_c1 : Matrix Idx4₃ Idx4₃ ℚ := classSumRat CycleTag.c1
def classSumRat_c2 : Matrix Idx4₃ Idx4₃ ℚ := classSumRat CycleTag.c2
def classSumRat_c22 : Matrix Idx4₃ Idx4₃ ℚ := classSumRat CycleTag.c22
def classSumRat_c3 : Matrix Idx4₃ Idx4₃ ℚ := classSumRat CycleTag.c3
def classSumRat_c4 : Matrix Idx4₃ Idx4₃ ℚ := classSumRat CycleTag.c4

/-- Raw Young projector from class sums (ℚ-coefficients). -/
def youngProjectorRawRat (shape : YoungShape4) : Matrix Idx4₃ Idx4₃ ℚ :=
  ((irrepDim shape) / (Fintype.card S4 : ℚ)) •
    (charValTag shape CycleTag.c1 • classSumRat_c1 +
     charValTag shape CycleTag.c2 • classSumRat_c2 +
     charValTag shape CycleTag.c22 • classSumRat_c22 +
     charValTag shape CycleTag.c3 • classSumRat_c3 +
     charValTag shape CycleTag.c4 • classSumRat_c4)

/-- Raw Young projector (ℂ-coefficients). -/
noncomputable def youngProjectorRaw (shape : YoungShape4) : QState4₃ :=
  (youngProjectorRawRat shape).map (Rat.castHom ℂ)

/-- Trace of the raw Young projector (precomputed). -/
def youngProjectorTraceRat : YoungShape4 → ℚ
  | YoungShape4.y4 => 15
  | YoungShape4.y31 => 45
  | YoungShape4.y22 => 12
  | YoungShape4.y211 => 9

/-- Normalized Young projector (trace-1 density). -/
noncomputable def youngProjector (shape : YoungShape4) : QState4₃ :=
  ((1 : ℝ) / (youngProjectorTraceRat shape : ℝ)) • youngProjectorRaw shape

/-- Young-diagonal 4-qutrit state associated to a weight (formal projector mix). -/
noncomputable def stateOfWeight4₃_young (w : Weight) : QState4₃ :=
  (w.w4 : ℝ) • youngProjector YoungShape4.y4 +
  (w.w31 : ℝ) • youngProjector YoungShape4.y31 +
  (w.w22 : ℝ) • youngProjector YoungShape4.y22 +
  (w.w211 : ℝ) • youngProjector YoungShape4.y211

lemma stateOfWeight4₃_young_affine (a b : Rat) (w1 w2 : Weight)
    (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1) :
    stateOfWeight4₃_young (a • w1 + b • w2) =
      (a : ℝ) • stateOfWeight4₃_young w1 + (b : ℝ) • stateOfWeight4₃_young w2 := by
  have _ := ha
  have _ := hb
  have _ := hsum
  ext i j
  simp [stateOfWeight4₃_young, mul_add, add_mul, Matrix.add_apply, Matrix.smul_apply]
  ring

/-- Package the Young-projector model as QI data (affine only). -/
noncomputable def stateData4₃_young : StateOfWeight4₃Data :=
  { stateOfWeight4₃ := stateOfWeight4₃_young
    affine := stateOfWeight4₃_young_affine }

/-! ## 2-Qutrit Product States for Young Decomposition -/

abbrev Idx2₃ := Fin 3 × Fin 3
abbrev QState2₃Rat := Matrix Idx2₃ Idx2₃ ℚ
abbrev QState2₃ := Matrix Idx2₃ Idx2₃ ℂ

def basisVec2₃ (i : Idx2₃) : Idx2₃ → ℚ :=
  fun j => if j = i then 1 else 0

def vec_e00 : Idx2₃ → ℚ := basisVec2₃ (0, 0)
def vec_e01 : Idx2₃ → ℚ := basisVec2₃ (0, 1)
def vec_e10 : Idx2₃ → ℚ := basisVec2₃ (1, 0)
def vec_e02 : Idx2₃ → ℚ := basisVec2₃ (0, 2)
def vec_e20 : Idx2₃ → ℚ := basisVec2₃ (2, 0)
def vec_e11 : Idx2₃ → ℚ := basisVec2₃ (1, 1)
def vec_e22 : Idx2₃ → ℚ := basisVec2₃ (2, 2)

def vec_sym01 : Idx2₃ → ℚ :=
  fun j => if j = (0, 1) then 1 else if j = (1, 0) then 1 else 0

def vec_antisym01 : Idx2₃ → ℚ :=
  fun j => if j = (0, 1) then 1 else if j = (1, 0) then -1 else 0

def vec_antisym02 : Idx2₃ → ℚ :=
  fun j => if j = (0, 2) then 1 else if j = (2, 0) then -1 else 0

def vec_phi_diag : Idx2₃ → ℚ :=
  fun j =>
    if j = (0, 0) then 1 else if j = (1, 1) then 1 else if j = (2, 2) then 1 else 0

def pureStateRat (v : Idx2₃ → ℚ) : QState2₃Rat :=
  Matrix.vecMulVec v v

def rho_e00 : QState2₃Rat := pureStateRat vec_e00
def rho_e01 : QState2₃Rat := pureStateRat vec_e01
def rho_e10 : QState2₃Rat := pureStateRat vec_e10
def rho_sym01 : QState2₃Rat := ((1 : ℚ) / 2) • pureStateRat vec_sym01
def rho_antisym01 : QState2₃Rat := ((1 : ℚ) / 2) • pureStateRat vec_antisym01
def rho_antisym02 : QState2₃Rat := ((1 : ℚ) / 2) • pureStateRat vec_antisym02
def rho_phi_diag : QState2₃Rat := ((1 : ℚ) / 3) • pureStateRat vec_phi_diag

noncomputable def rho_e00_c : QState2₃ := (rho_e00).map (Rat.castHom ℂ)
noncomputable def rho_e01_c : QState2₃ := (rho_e01).map (Rat.castHom ℂ)
noncomputable def rho_e10_c : QState2₃ := (rho_e10).map (Rat.castHom ℂ)

noncomputable def vecMulVecC(v : Idx2₃ → ℚ) : QState2₃ :=
  Matrix.vecMulVec (fun i => (v i : ℂ)) (fun j => (v j : ℂ))

noncomputable def rho_sym01_c : QState2₃ := (rho_sym01).map (Rat.castHom ℂ)
noncomputable def rho_antisym01_c : QState2₃ := (rho_antisym01).map (Rat.castHom ℂ)
noncomputable def rho_antisym02_c : QState2₃ := (rho_antisym02).map (Rat.castHom ℂ)
noncomputable def rho_phi_diag_c : QState2₃ := (rho_phi_diag).map (Rat.castHom ℂ)

lemma vecMulVecC_posSemidef (v : Idx2₃ → ℚ) : (vecMulVecC v).PosSemidef := by
  -- Write `vecMulVecC v` as `A * Aᴴ` for a single-column matrix `A`.
  classical
  let A : Matrix Idx2₃ (Fin 1) ℂ := fun i _ => (v i : ℂ)
  have hA : vecMulVecC v = A * Aᴴ := by
    ext i j
    -- `Fin 1`-sums collapse to a single term.
    simp [vecMulVecC, A, Matrix.vecMulVec, Matrix.mul_apply]

  -- `A * Aᴴ` is always positive semidefinite.
  have hpsd : (A * Aᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (A := A)
  simpa [hA] using hpsd

lemma trace_vecMulVecC (v : Idx2₃ → ℚ) :
    Matrix.trace (vecMulVecC v) = ((∑ i, (v i)^2 : ℚ) : ℂ) := by
  classical
  simp [vecMulVecC, Matrix.trace, Matrix.vecMulVec_apply, pow_two, Rat.cast_sum, Rat.cast_mul]

set_option maxHeartbeats 2000000

lemma sumsq_vec_all :
    (∑ i, (vec_sym01 i)^2) = (2 : ℚ) ∧
    (∑ i, (vec_antisym01 i)^2) = (2 : ℚ) ∧
    (∑ i, (vec_antisym02 i)^2) = (2 : ℚ) ∧
    (∑ i, (vec_phi_diag i)^2) = (3 : ℚ) ∧
    (∑ i, (vec_e00 i)^2) = (1 : ℚ) ∧
    (∑ i, (vec_e01 i)^2) = (1 : ℚ) ∧
    (∑ i, (vec_e10 i)^2) = (1 : ℚ) := by
  kernel_decide

lemma sumsq_vec_sym01 : (∑ i, (vec_sym01 i)^2) = (2 : ℚ) := by
  exact (sumsq_vec_all).1

lemma sumsq_vec_antisym01 : (∑ i, (vec_antisym01 i)^2) = (2 : ℚ) := by
  exact (sumsq_vec_all).2.1

lemma sumsq_vec_antisym02 : (∑ i, (vec_antisym02 i)^2) = (2 : ℚ) := by
  exact (sumsq_vec_all).2.2.1

lemma sumsq_vec_phi_diag : (∑ i, (vec_phi_diag i)^2) = (3 : ℚ) := by
  exact (sumsq_vec_all).2.2.2.1

lemma sumsq_vec_e00 : (∑ i, (vec_e00 i)^2) = (1 : ℚ) := by
  exact (sumsq_vec_all).2.2.2.2.1

lemma sumsq_vec_e01 : (∑ i, (vec_e01 i)^2) = (1 : ℚ) := by
  exact (sumsq_vec_all).2.2.2.2.2.1

lemma sumsq_vec_e10 : (∑ i, (vec_e10 i)^2) = (1 : ℚ) := by
  exact (sumsq_vec_all).2.2.2.2.2.2

lemma posSemidef_smul_real {n : Type*} [Fintype n]
    (a : ℝ) (ha : 0 <= a) {rho : Matrix n n ℂ} (h : rho.PosSemidef) :
    (a • rho).PosSemidef := by
  refine ⟨isHermitian_smul_real a h.1, ?_⟩
  intro x
  have hx : 0 <= Matrix.dotProduct (star x) (rho *ᵥ x) := h.2 x
  have hx' : 0 <= a • Matrix.dotProduct (star x) (rho *ᵥ x) := smul_nonneg ha hx
  simpa [Matrix.smul_mulVec_assoc, Matrix.dotProduct_smul] using hx'

lemma rho_sym01_isDensity : IsDensity rho_sym01_c := by
  classical
  have hEqRat : rho_sym01_c = ((1 : ℚ) / 2) • vecMulVecC vec_sym01 := by
    ext i j
    simp [rho_sym01_c, rho_sym01, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply, Matrix.smul_apply, Rat.cast_div, Rat.cast_one, Rat.cast_mul]
  have hEq : rho_sym01_c = ((1 : ℝ) / 2) • vecMulVecC vec_sym01 := by
    simpa [rat_smul_eq_real_smul] using hEqRat

  refine hEq ▸ ?_
  have hpsd0 : (vecMulVecC vec_sym01).PosSemidef := vecMulVecC_posSemidef vec_sym01
  have hpsd : (((1 : ℝ) / 2) • vecMulVecC vec_sym01).PosSemidef := by
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / 2 := by
      norm_num
    exact posSemidef_smul_real ((1 : ℝ) / 2) hnonneg hpsd0

  have htrace : Matrix.trace (((1 : ℝ) / 2) • vecMulVecC vec_sym01) = 1 := by
    have hsum : (∑ i, (vec_sym01 i)^2 : ℚ) = (2 : ℚ) := sumsq_vec_sym01
    calc
      Matrix.trace (((1 : ℝ) / 2) • vecMulVecC vec_sym01)
          = ((1 : ℝ) / 2) • Matrix.trace (vecMulVecC vec_sym01) := by
              simp [Matrix.trace_smul]
      _ = ((1 : ℝ) / 2) • ((∑ i, (vec_sym01 i)^2 : ℚ) : ℂ) := by
              simp [trace_vecMulVecC]
      _ = ((1 : ℝ) / 2) • ((2 : ℚ) : ℂ) := by
              simp [hsum]
      _ = 1 := by
              simp [Algebra.smul_def]

  exact ⟨hpsd.1, hpsd, htrace⟩

lemma rho_antisym01_isDensity : IsDensity rho_antisym01_c := by
  classical
  have hEqRat : rho_antisym01_c = ((1 : ℚ) / 2) • vecMulVecC vec_antisym01 := by
    ext i j
    simp [rho_antisym01_c, rho_antisym01, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply, Matrix.smul_apply, Rat.cast_div, Rat.cast_one, Rat.cast_mul]
  have hEq : rho_antisym01_c = ((1 : ℝ) / 2) • vecMulVecC vec_antisym01 := by
    simpa [rat_smul_eq_real_smul] using hEqRat

  refine hEq ▸ ?_
  have hpsd0 : (vecMulVecC vec_antisym01).PosSemidef := vecMulVecC_posSemidef vec_antisym01
  have hpsd : (((1 : ℝ) / 2) • vecMulVecC vec_antisym01).PosSemidef := by
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
    exact posSemidef_smul_real ((1 : ℝ) / 2) hnonneg hpsd0

  have htrace : Matrix.trace (((1 : ℝ) / 2) • vecMulVecC vec_antisym01) = 1 := by
    have hsum : (∑ i, (vec_antisym01 i)^2 : ℚ) = (2 : ℚ) := sumsq_vec_antisym01
    calc
      Matrix.trace (((1 : ℝ) / 2) • vecMulVecC vec_antisym01)
          = ((1 : ℝ) / 2) • Matrix.trace (vecMulVecC vec_antisym01) := by
              simp [Matrix.trace_smul]
      _ = ((1 : ℝ) / 2) • ((∑ i, (vec_antisym01 i)^2 : ℚ) : ℂ) := by
              simp [trace_vecMulVecC]
      _ = ((1 : ℝ) / 2) • ((2 : ℚ) : ℂ) := by
              simp [hsum]
      _ = 1 := by
              simp [Algebra.smul_def]

  exact ⟨hpsd.1, hpsd, htrace⟩

lemma rho_antisym02_isDensity : IsDensity rho_antisym02_c := by
  classical
  have hEqRat : rho_antisym02_c = ((1 : ℚ) / 2) • vecMulVecC vec_antisym02 := by
    ext i j
    simp [rho_antisym02_c, rho_antisym02, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply, Matrix.smul_apply, Rat.cast_div, Rat.cast_one, Rat.cast_mul]
  have hEq : rho_antisym02_c = ((1 : ℝ) / 2) • vecMulVecC vec_antisym02 := by
    simpa [rat_smul_eq_real_smul] using hEqRat

  refine hEq ▸ ?_
  have hpsd0 : (vecMulVecC vec_antisym02).PosSemidef := vecMulVecC_posSemidef vec_antisym02
  have hpsd : (((1 : ℝ) / 2) • vecMulVecC vec_antisym02).PosSemidef := by
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
    exact posSemidef_smul_real ((1 : ℝ) / 2) hnonneg hpsd0

  have htrace : Matrix.trace (((1 : ℝ) / 2) • vecMulVecC vec_antisym02) = 1 := by
    have hsum : (∑ i, (vec_antisym02 i)^2 : ℚ) = (2 : ℚ) := sumsq_vec_antisym02
    calc
      Matrix.trace (((1 : ℝ) / 2) • vecMulVecC vec_antisym02)
          = ((1 : ℝ) / 2) • Matrix.trace (vecMulVecC vec_antisym02) := by
              simp [Matrix.trace_smul]
      _ = ((1 : ℝ) / 2) • ((∑ i, (vec_antisym02 i)^2 : ℚ) : ℂ) := by
              simp [trace_vecMulVecC]
      _ = ((1 : ℝ) / 2) • ((2 : ℚ) : ℂ) := by
              simp [hsum]
      _ = 1 := by
              simp [Algebra.smul_def]

  exact ⟨hpsd.1, hpsd, htrace⟩

lemma rho_phi_diag_isDensity : IsDensity rho_phi_diag_c := by
  classical
  have hEqRat : rho_phi_diag_c = ((1 : ℚ) / 3) • vecMulVecC vec_phi_diag := by
    ext i j
    simp [rho_phi_diag_c, rho_phi_diag, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply, Matrix.smul_apply, Rat.cast_div, Rat.cast_one, Rat.cast_mul]
  have hEq : rho_phi_diag_c = ((1 : ℝ) / 3) • vecMulVecC vec_phi_diag := by
    simpa [rat_smul_eq_real_smul] using hEqRat

  refine hEq ▸ ?_
  have hpsd0 : (vecMulVecC vec_phi_diag).PosSemidef := vecMulVecC_posSemidef vec_phi_diag
  have hpsd : (((1 : ℝ) / 3) • vecMulVecC vec_phi_diag).PosSemidef := by
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / 3 := by norm_num
    exact posSemidef_smul_real ((1 : ℝ) / 3) hnonneg hpsd0

  have htrace : Matrix.trace (((1 : ℝ) / 3) • vecMulVecC vec_phi_diag) = 1 := by
    have hsum : (∑ i, (vec_phi_diag i)^2 : ℚ) = (3 : ℚ) := sumsq_vec_phi_diag
    calc
      Matrix.trace (((1 : ℝ) / 3) • vecMulVecC vec_phi_diag)
          = ((1 : ℝ) / 3) • Matrix.trace (vecMulVecC vec_phi_diag) := by
              simp [Matrix.trace_smul]
      _ = ((1 : ℝ) / 3) • ((∑ i, (vec_phi_diag i)^2 : ℚ) : ℂ) := by
              simp [trace_vecMulVecC]
      _ = ((1 : ℝ) / 3) • ((3 : ℚ) : ℂ) := by
              simp [hsum]
      _ = 1 := by
              simp [Algebra.smul_def]

  exact ⟨hpsd.1, hpsd, htrace⟩

lemma rho_e00_isDensity : IsDensity rho_e00_c := by
  have hpsd : (vecMulVecC vec_e00).PosSemidef := vecMulVecC_posSemidef vec_e00
  have htrace : Matrix.trace (vecMulVecC vec_e00) = 1 := by
    have hsum : (∑ i, (vec_e00 i)^2 : ℚ) = (1 : ℚ) := sumsq_vec_e00
    rw [trace_vecMulVecC, hsum]
    norm_num
  have hEq : rho_e00_c = vecMulVecC vec_e00 := by
    ext i j
    simp [rho_e00_c, rho_e00, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply]
  simpa [hEq] using (show IsDensity (vecMulVecC vec_e00) from ⟨hpsd.1, hpsd, htrace⟩)

lemma rho_e01_isDensity : IsDensity rho_e01_c := by
  have hpsd : (vecMulVecC vec_e01).PosSemidef := vecMulVecC_posSemidef vec_e01
  have htrace : Matrix.trace (vecMulVecC vec_e01) = 1 := by
    have hsum : (∑ i, (vec_e01 i)^2 : ℚ) = (1 : ℚ) := sumsq_vec_e01
    rw [trace_vecMulVecC, hsum]
    norm_num
  have hEq : rho_e01_c = vecMulVecC vec_e01 := by
    ext i j
    simp [rho_e01_c, rho_e01, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply]
  simpa [hEq] using (show IsDensity (vecMulVecC vec_e01) from ⟨hpsd.1, hpsd, htrace⟩)

lemma rho_e10_isDensity : IsDensity rho_e10_c := by
  have hpsd : (vecMulVecC vec_e10).PosSemidef := vecMulVecC_posSemidef vec_e10
  have htrace : Matrix.trace (vecMulVecC vec_e10) = 1 := by
    have hsum : (∑ i, (vec_e10 i)^2 : ℚ) = (1 : ℚ) := sumsq_vec_e10
    rw [trace_vecMulVecC, hsum]
    norm_num
  have hEq : rho_e10_c = vecMulVecC vec_e10 := by
    ext i j
    simp [rho_e10_c, rho_e10, pureStateRat, vecMulVecC, Matrix.map_apply,
      Matrix.vecMulVec_apply]
  simpa [hEq] using (show IsDensity (vecMulVecC vec_e10) from ⟨hpsd.1, hpsd, htrace⟩)

def unindexFromPartition₃Rat (p : Bipartition4₃)
    (rho : Matrix (Left₃ p × Right₃ p) (Left₃ p × Right₃ p) ℚ) :
    Matrix Idx4₃ Idx4₃ ℚ :=
  Matrix.reindex (equivOfPartition₃ p).symm (equivOfPartition₃ p).symm rho

def prodStateRat12 (rhoA rhoB : QState2₃Rat) : Matrix Idx4₃ Idx4₃ ℚ :=
  unindexFromPartition₃Rat Bipartition4₃.p12_34 (rhoA ⊗ₖ rhoB)

def rho_e01_antisym02 : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_e01 rho_antisym02
def rho_e01_phi_diag : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_e01 rho_phi_diag
def rho_e00_e00 : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_e00 rho_e00
def rho_e00_antisym01 : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_e00 rho_antisym01
def rho_sym01_phi_diag : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_sym01 rho_phi_diag
def rho_antisym01_antisym01 : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_antisym01 rho_antisym01
def rho_e00_e01 : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_e00 rho_e01
def rho_e01_antisym01 : Matrix Idx4₃ Idx4₃ ℚ := prodStateRat12 rho_e01 rho_antisym01

noncomputable def rho_e01_antisym02_c : QState4₃ :=
  (rho_e01_antisym02).map (Rat.castHom ℂ)
noncomputable def rho_e01_phi_diag_c : QState4₃ :=
  (rho_e01_phi_diag).map (Rat.castHom ℂ)
noncomputable def rho_e00_e00_c : QState4₃ :=
  (rho_e00_e00).map (Rat.castHom ℂ)
noncomputable def rho_e00_antisym01_c : QState4₃ :=
  (rho_e00_antisym01).map (Rat.castHom ℂ)
noncomputable def rho_sym01_phi_diag_c : QState4₃ :=
  (rho_sym01_phi_diag).map (Rat.castHom ℂ)
noncomputable def rho_antisym01_antisym01_c : QState4₃ :=
  (rho_antisym01_antisym01).map (Rat.castHom ℂ)
noncomputable def rho_e00_e01_c : QState4₃ :=
  (rho_e00_e01).map (Rat.castHom ℂ)
noncomputable def rho_e01_antisym01_c : QState4₃ :=
  (rho_e01_antisym01).map (Rat.castHom ℂ)

def act4Rat (σ : S4) (ρ : Matrix Idx4₃ Idx4₃ ℚ) : Matrix Idx4₃ Idx4₃ ℚ :=
  Matrix.reindex (permuteIdx4₃ σ) (permuteIdx4₃ σ) ρ

def twirl4Rat (ρ : Matrix Idx4₃ Idx4₃ ℚ) : Matrix Idx4₃ Idx4₃ ℚ :=
  (1 / (Fintype.card S4 : ℚ)) • ∑ σ, act4Rat σ ρ

def youngProjectorRat (shape : YoungShape4) : Matrix Idx4₃ Idx4₃ ℚ :=
  ((1 : ℚ) / (youngProjectorTraceRat shape)) • youngProjectorRawRat shape

def stateOfWeight4₃_young_rat (w : Weight) : Matrix Idx4₃ Idx4₃ ℚ :=
  (w.w4) • youngProjectorRat YoungShape4.y4 +
  (w.w31) • youngProjectorRat YoungShape4.y31 +
  (w.w22) • youngProjectorRat YoungShape4.y22 +
  (w.w211) • youngProjectorRat YoungShape4.y211
lemma prodStateRat12_map (rhoA rhoB : QState2₃Rat) :
    (prodStateRat12 rhoA rhoB).map (Rat.castHom ℂ) =
      unindexFromPartition₃ Bipartition4₃.p12_34
        ((rhoA.map (Rat.castHom ℂ)) ⊗ₖ (rhoB.map (Rat.castHom ℂ))) := by
  ext i j
  simp [prodStateRat12, unindexFromPartition₃Rat, unindexFromPartition₃, Matrix.reindex,
    Matrix.kronecker_apply, Matrix.map_apply]

lemma rho_e01_antisym02_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_e01_antisym02_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_e01_c) (rhoB := rho_antisym02_c)
      rho_e01_isDensity rho_antisym02_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_e01_c ⊗ₖ rho_antisym02_c) =
        rho_e01_antisym02_c := by
    simpa [rho_e01_antisym02_c, rho_e01_c, rho_antisym02_c] using
      (prodStateRat12_map rho_e01 rho_antisym02).symm
  simpa [hEq] using hsep

lemma rho_e01_phi_diag_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_e01_phi_diag_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_e01_c) (rhoB := rho_phi_diag_c)
      rho_e01_isDensity rho_phi_diag_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_e01_c ⊗ₖ rho_phi_diag_c) =
        rho_e01_phi_diag_c := by
    simpa [rho_e01_phi_diag_c, rho_e01_c, rho_phi_diag_c] using
      (prodStateRat12_map rho_e01 rho_phi_diag).symm
  simpa [hEq] using hsep

lemma rho_e00_e00_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_e00_e00_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_e00_c) (rhoB := rho_e00_c)
      rho_e00_isDensity rho_e00_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_e00_c ⊗ₖ rho_e00_c) =
        rho_e00_e00_c := by
    simpa [rho_e00_e00_c, rho_e00_c] using
      (prodStateRat12_map rho_e00 rho_e00).symm
  simpa [hEq] using hsep

lemma rho_e00_antisym01_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_e00_antisym01_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_e00_c) (rhoB := rho_antisym01_c)
      rho_e00_isDensity rho_antisym01_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_e00_c ⊗ₖ rho_antisym01_c) =
        rho_e00_antisym01_c := by
    simpa [rho_e00_antisym01_c, rho_e00_c, rho_antisym01_c] using
      (prodStateRat12_map rho_e00 rho_antisym01).symm
  simpa [hEq] using hsep

lemma rho_sym01_phi_diag_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_sym01_phi_diag_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_sym01_c) (rhoB := rho_phi_diag_c)
      rho_sym01_isDensity rho_phi_diag_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_sym01_c ⊗ₖ rho_phi_diag_c) =
        rho_sym01_phi_diag_c := by
    simpa [rho_sym01_phi_diag_c, rho_sym01_c, rho_phi_diag_c] using
      (prodStateRat12_map rho_sym01 rho_phi_diag).symm
  simpa [hEq] using hsep

lemma rho_antisym01_antisym01_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_antisym01_antisym01_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_antisym01_c) (rhoB := rho_antisym01_c)
      rho_antisym01_isDensity rho_antisym01_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_antisym01_c ⊗ₖ rho_antisym01_c) =
        rho_antisym01_antisym01_c := by
    simpa [rho_antisym01_antisym01_c, rho_antisym01_c] using
      (prodStateRat12_map rho_antisym01 rho_antisym01).symm
  simpa [hEq] using hsep

lemma rho_e00_e01_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_e00_e01_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_e00_c) (rhoB := rho_e01_c)
      rho_e00_isDensity rho_e01_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_e00_c ⊗ₖ rho_e01_c) =
        rho_e00_e01_c := by
    simpa [rho_e00_e01_c, rho_e00_c, rho_e01_c] using
      (prodStateRat12_map rho_e00 rho_e01).symm
  simpa [hEq] using hsep

lemma rho_e01_antisym01_separable :
    SeparableAcross₃ Bipartition4₃.p12_34 rho_e01_antisym01_c := by
  have hsep :=
    separableAcross_of_unindex (p := Bipartition4₃.p12_34)
      (rhoA := rho_e01_c) (rhoB := rho_antisym01_c)
      rho_e01_isDensity rho_antisym01_isDensity
  have hEq :
      unindexFromPartition₃ Bipartition4₃.p12_34 (rho_e01_c ⊗ₖ rho_antisym01_c) =
        rho_e01_antisym01_c := by
    simpa [rho_e01_antisym01_c, rho_e01_c, rho_antisym01_c] using
      (prodStateRat12_map rho_e01 rho_antisym01).symm
  simpa [hEq] using hsep

lemma twirl4Rat_map (rho : Matrix Idx4₃ Idx4₃ ℚ) :
    (twirl4Rat rho).map (Rat.castHom ℂ) = twirl4 (rho.map (Rat.castHom ℂ)) := by
  ext i j
  simp [twirl4Rat, twirl4, act4Rat, act4, Matrix.map_apply, Matrix.reindex,
    Matrix.smul_apply, Rat.cast_div, Rat.cast_mul]
  -- cast the finite sum entrywise
  simpa [Matrix.map_apply] using
    (Rat.cast_sum (s := (Finset.univ : Finset S4))
      (f := fun x => rho.submatrix (permuteIdx4₃ x).symm (permuteIdx4₃ x).symm i j))

lemma stateOfWeight4₃_young_rat_map (w : Weight) :
    (stateOfWeight4₃_young_rat w).map (Rat.castHom ℂ) = stateOfWeight4₃_young w := by
  ext i j
  simp [stateOfWeight4₃_young_rat, stateOfWeight4₃_young, youngProjectorRat, youngProjector,
    youngProjectorRaw, Matrix.map_apply]

lemma twirl4_eq_stateOfWeight4₃_young_ofRat
    (rho : Matrix Idx4₃ Idx4₃ ℚ) (w : Weight)
    (h : twirl4Rat rho = stateOfWeight4₃_young_rat w) :
    twirl4 (rho.map (Rat.castHom ℂ)) = stateOfWeight4₃_young w := by
  have hmap :
      (twirl4Rat rho).map (Rat.castHom ℂ) =
        (stateOfWeight4₃_young_rat w).map (Rat.castHom ℂ) := by
    simpa using congrArg (fun M => M.map (Rat.castHom ℂ)) h
  calc
    twirl4 (rho.map (Rat.castHom ℂ))
        = (twirl4Rat rho).map (Rat.castHom ℂ) := by
            symm; exact twirl4Rat_map rho
    _ = (stateOfWeight4₃_young_rat w).map (Rat.castHom ℂ) := hmap
    _ = stateOfWeight4₃_young w := by
            exact stateOfWeight4₃_young_rat_map w

/-- Atom separability hypotheses for the Young-projector model. -/
structure YoungAtomSeparable : Prop where
  psi0 : SeparableOnCut₃ stateOfWeight4₃_young Cut4.one_vs_three (atomWeight Atom.psi0)
  psi22 : SeparableOnCut₃ stateOfWeight4₃_young Cut4.two_vs_two (atomWeight Atom.psi22)
  psimix : SeparableOnCut₃ stateOfWeight4₃_young Cut4.one_vs_three (atomWeight Atom.psimix)
  product12Cross34 : SeparableOnCut₃ stateOfWeight4₃_young Cut4.two_vs_two (atomWeight Atom.product12Cross34)
  antisym12Sym34 : SeparableOnCut₃ stateOfWeight4₃_young Cut4.two_vs_two (atomWeight Atom.antisym12Sym34)
  basis0001 : SeparableOnCut₃ stateOfWeight4₃_young Cut4.one_vs_three (atomWeight Atom.basis0001)

/-- Final QI statement for the Young-projector model, assuming atom separability. -/
theorem pppt_state_biseparable4₃_young_assuming_atoms
    (A : YoungAtomSeparable) (w : Weight) (h : pppt w) :
    Biseparable4₃ (stateOfWeight4₃_young w) := by
  exact pppt_state_biseparable4₃ stateData4₃_young
    { psi0 := A.psi0, psi22 := A.psi22, psimix := A.psimix,
      product12Cross34 := A.product12Cross34, antisym12Sym34 := A.antisym12Sym34,
      basis0001 := A.basis0001 } w h

end Ppt
