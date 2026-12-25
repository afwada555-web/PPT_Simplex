import Mathlib
import Ppt.Basic
import Ppt.Atoms
import Ppt.Bisep
import Ppt.LinearIneq
import Ppt.Representation
import Ppt.Quantum

namespace Ppt

/-! ## QI Biseparable Definitions (Qubit) -/

/-- Coarse representatives of 4-partite bipartitions. -/
inductive Cut4
  | one_vs_three
  | two_vs_two
  deriving DecidableEq

/-  `stateOfWeight4 : Weight → QState4` is supplied externally. -/
variable (stateOfWeight4 : Weight → QState4)

/-- Bipartitions of type 1|3. -/
def isOneVsThree : Bipartition4 → Prop
  | Bipartition4.p1_234 => True
  | Bipartition4.p2_134 => True
  | Bipartition4.p3_124 => True
  | Bipartition4.p4_123 => True
  | _ => False

/-- Bipartitions of type 2|2. -/
def isTwoVsTwo : Bipartition4 → Prop
  | Bipartition4.p12_34 => True
  | Bipartition4.p13_24 => True
  | Bipartition4.p14_23 => True
  | _ => False

/--
`SeparableOnCut` with genuine cut dependence via `SeparableAcross`.
We map coarse cuts to representative bipartitions:
  one_vs_three ↦ p1_234
  two_vs_two   ↦ p12_34.
-/
def SeparableOnCut : Cut4 → Weight → Prop
  | Cut4.one_vs_three, w =>
      ∃ p, isOneVsThree p ∧ SeparableAcross p (stateOfWeight4 w)
  | Cut4.two_vs_two, w =>
      ∃ p, isTwoVsTwo p ∧ SeparableAcross p (stateOfWeight4 w)

/-- QI biseparability on weights: convex hull over separable cuts. -/
inductive BiseparableQI : Weight → Prop
  | sep (c : Cut4) (w : Weight) (h : SeparableOnCut stateOfWeight4 c w) :
      BiseparableQI w
  | convex (a b : Rat) (w1 w2 : Weight)
      (ha : 0 <= a) (hb : 0 <= b) (hsum : a + b = 1)
      (h1 : BiseparableQI w1) (h2 : BiseparableQI w2) :
      BiseparableQI (a • w1 + b • w2)

/-- Convert a cut-separable weight state into `Biseparable4`. -/
lemma separableOnCut_to_biseparable4 (c : Cut4) (w : Weight)
    (h : SeparableOnCut stateOfWeight4 c w) : Biseparable4 (stateOfWeight4 w) := by
  cases c <;> rcases h with ⟨p, _, hsep⟩ <;>
    exact Biseparable4.sep p (stateOfWeight4 w) hsep

/-- Fixed assignment of atoms to coarse cuts (can be refined later). -/
def atomCut : Atom → Cut4
  | Atom.psi0 => Cut4.one_vs_three
  | Atom.psi22 => Cut4.two_vs_two
  | Atom.psimix => Cut4.one_vs_three
  | Atom.product12Cross34 => Cut4.two_vs_two
  | Atom.antisym12Sym34 => Cut4.two_vs_two
  | Atom.basis0001 => Cut4.one_vs_three

variable
  (hpsi0 : SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.psi0))
  (hpsi22 : SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.psi22))
  (hpsimix : SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.psimix))
  (hprod : SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.product12Cross34))
  (hantisym : SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.antisym12Sym34))
  (hbasis : SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.basis0001))

lemma atom_separable_on_atomCut (a : Atom) :
    SeparableOnCut stateOfWeight4 (atomCut a) (atomWeight a) := by
  cases a with
  | psi0 =>
      simpa [atomCut] using hpsi0
  | psi22 =>
      simpa [atomCut] using hpsi22
  | psimix =>
      simpa [atomCut] using hpsimix
  | product12Cross34 =>
      simpa [atomCut] using hprod
  | antisym12Sym34 =>
      simpa [atomCut] using hantisym
  | basis0001 =>
      simpa [atomCut] using hbasis

lemma atom_separableOnCut (a : Atom) :
    ∃ c : Cut4, SeparableOnCut stateOfWeight4 c (atomWeight a) := by
  exact ⟨atomCut a, atom_separable_on_atomCut (stateOfWeight4 := stateOfWeight4)
    (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
    (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) a⟩

lemma atom_biseparableQI (a : Atom) :
    BiseparableQI (stateOfWeight4 := stateOfWeight4) (atomWeight a) := by
  refine BiseparableQI.sep (stateOfWeight4 := stateOfWeight4)
    (atomCut a) (atomWeight a) ?_
  exact atom_separable_on_atomCut (stateOfWeight4 := stateOfWeight4)
    (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
    (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) a

lemma biseparableWeight_to_QI (w : Weight) :
    BiseparableWeight w → BiseparableQI (stateOfWeight4 := stateOfWeight4) w := by
  intro h
  induction h with
  | atom a =>
      simpa using atom_biseparableQI (stateOfWeight4 := stateOfWeight4)
        (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
        (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) a
  | convex a b w1 w2 ha hb hsum _ _ ih1 ih2 =>
      exact BiseparableQI.convex (stateOfWeight4 := stateOfWeight4)
        a b w1 w2 ha hb hsum ih1 ih2

lemma biseparableQI_to_biseparable4
    (stateOfWeight4_affine :
      ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
        stateOfWeight4 (a • w1 + b • w2) =
          (a : ℝ) • stateOfWeight4 w1 + (b : ℝ) • stateOfWeight4 w2)
    (w : Weight) :
    BiseparableQI (stateOfWeight4 := stateOfWeight4) w →
      Biseparable4 (stateOfWeight4 w) := by
  intro h
  induction h with
  | sep c w hsep =>
      exact separableOnCut_to_biseparable4 (stateOfWeight4 := stateOfWeight4) c w hsep
  | convex a b w1 w2 ha hb hsum _ _ ih1 ih2 =>
      have ha' : (0 : ℝ) <= (a : ℝ) := by exact_mod_cast ha
      have hb' : (0 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
      have hsum' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hsum
      have hconv :
          Biseparable4 ((a : ℝ) • stateOfWeight4 w1 + (b : ℝ) • stateOfWeight4 w2) :=
        Biseparable4.convex (a := (a : ℝ)) (b := (b : ℝ))
          (rho1 := stateOfWeight4 w1) (rho2 := stateOfWeight4 w2)
          ha' hb' hsum' ih1 ih2
      simpa [stateOfWeight4_affine a b w1 w2 ha hb hsum] using hconv

theorem pppt_to_biseparableQI (w : Weight) (h : pppt w) :
    BiseparableQI (stateOfWeight4 := stateOfWeight4) w := by
  have hw : BiseparableWeight w := pppt_subset_bisep w h
  exact biseparableWeight_to_QI (stateOfWeight4 := stateOfWeight4)
    (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
    (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) w hw

theorem pppt_to_biseparable4
    (stateOfWeight4_affine :
      ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
        stateOfWeight4 (a • w1 + b • w2) =
          (a : ℝ) • stateOfWeight4 w1 + (b : ℝ) • stateOfWeight4 w2)
    (w : Weight) (h : pppt w) : Biseparable4 (stateOfWeight4 w) := by
  have hqi :
      BiseparableQI (stateOfWeight4 := stateOfWeight4) w :=
    pppt_to_biseparableQI (stateOfWeight4 := stateOfWeight4)
      (hpsi0 := hpsi0) (hpsi22 := hpsi22) (hpsimix := hpsimix)
      (hprod := hprod) (hantisym := hantisym) (hbasis := hbasis) w h
  exact biseparableQI_to_biseparable4 (stateOfWeight4 := stateOfWeight4)
    stateOfWeight4_affine w hqi

/-! ## QI Bridge to Young-diagonal Quantum Model -/

namespace QI

abbrev IsSeparableState := Ppt.SeparableState

@[deprecated IsSeparableState (since := "2025-01-01")]
abbrev IsBiseparable := Ppt.SeparableState

lemma stateOfWeight_atom (a : Atom) : stateOfWeight (atomWeight a) = atomState a := by
  simpa using (Ppt.atomState_eq_stateOfWeight a).symm

lemma atomState_separable (a : Atom) : IsSeparableState (atomState a) :=
  Ppt.atomState_separable a

@[deprecated atomState_separable (since := "2025-01-01")]
lemma atomState_biseparable (a : Atom) : IsBiseparable (atomState a) :=
  atomState_separable a

/-- Convert weight-biseparability into quantum separability. -/
lemma separableState_of_biseparableWeight (w : Weight) :
    BiseparableWeight w → IsSeparableState (stateOfWeight w) :=
  Ppt.biseparableWeight_to_sepState w

@[deprecated separableState_of_biseparableWeight (since := "2025-01-01")]
lemma biseparableState_of_biseparableWeight (w : Weight) :
    BiseparableWeight w → IsBiseparable (stateOfWeight w) :=
  separableState_of_biseparableWeight w

/-- PPPT weights yield separable quantum states. -/
theorem pppt_state_separable (w : Weight) (h : pppt w) :
    IsSeparableState (stateOfWeight w) := Ppt.pppt_subset_sep_state w h

@[deprecated pppt_state_separable (since := "2025-01-01")]
theorem pppt_state_biseparable (w : Weight) (h : pppt w) :
    IsBiseparable (stateOfWeight w) := pppt_state_separable w h

/-- PPPT phrased via representation assumptions yields separable quantum states. -/
theorem ppptFromRep_state_separable (A : RepAssumptions) (w : Weight) :
    ppptFromRep A w → IsSeparableState (stateOfWeight w) := by
  intro h
  have : pppt w := (ppptFromRep_iff A w).1 h
  exact pppt_state_separable w this

@[deprecated ppptFromRep_state_separable (since := "2025-01-01")]
theorem ppptFromRep_state_biseparable (A : RepAssumptions) (w : Weight) :
    ppptFromRep A w → IsBiseparable (stateOfWeight w) :=
  ppptFromRep_state_separable A w

end QI

/-! ## State-of-Weight Data Structures -/

structure StateOfWeight4Data where
  stateOfWeight4 : Weight → QState4
  affine :
    ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
      stateOfWeight4 (a • w1 + b • w2) =
        (a : ℝ) • stateOfWeight4 w1 + (b : ℝ) • stateOfWeight4 w2

structure AtomSeparableData (stateOfWeight4 : Weight → QState4) : Prop where
  psi0 :
    SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.psi0)
  psi22 :
    SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.psi22)
  psimix :
    SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.psimix)
  product12Cross34 :
    SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.product12Cross34)
  antisym12Sym34 :
    SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.antisym12Sym34)
  basis0001 :
    SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.basis0001)

theorem pppt_state_biseparable4 (D : StateOfWeight4Data)
    (A : AtomSeparableData D.stateOfWeight4) (w : Weight) (h : pppt w) :
    Biseparable4 (D.stateOfWeight4 w) := by
  simpa using
    (pppt_to_biseparable4 (stateOfWeight4 := D.stateOfWeight4)
      (hpsi0 := A.psi0) (hpsi22 := A.psi22) (hpsimix := A.psimix)
      (hprod := A.product12Cross34) (hantisym := A.antisym12Sym34) (hbasis := A.basis0001)
      (stateOfWeight4_affine := D.affine) w h)

lemma psi0_separable_on_cut_of_unindex (stateOfWeight4 : Weight → QState4)
    (rho :
      Matrix (Left Bipartition4.p1_234 × Right Bipartition4.p1_234)
        (Left Bipartition4.p1_234 × Right Bipartition4.p1_234) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4 (atomWeight Atom.psi0) =
      unindexFromPartition Bipartition4.p1_234 rho) :
    SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.psi0) := by
  refine ⟨Bipartition4.p1_234, ?_, ?_⟩
  · simp [isOneVsThree]
  ·
    rw [hstate]
    exact separableAcross_p1_234_of_unindex (rho := rho) hsep

lemma psi22_separable_on_cut_of_unindex (stateOfWeight4 : Weight → QState4)
    (rho :
      Matrix (Left Bipartition4.p12_34 × Right Bipartition4.p12_34)
        (Left Bipartition4.p12_34 × Right Bipartition4.p12_34) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4 (atomWeight Atom.psi22) =
      unindexFromPartition Bipartition4.p12_34 rho) :
    SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.psi22) := by
  refine ⟨Bipartition4.p12_34, ?_, ?_⟩
  · simp [isTwoVsTwo]
  ·
    rw [hstate]
    exact separableAcross_p12_34_of_unindex (rho := rho) hsep

lemma psimix_separable_on_cut_of_unindex (stateOfWeight4 : Weight → QState4)
    (rho :
      Matrix (Left Bipartition4.p1_234 × Right Bipartition4.p1_234)
        (Left Bipartition4.p1_234 × Right Bipartition4.p1_234) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4 (atomWeight Atom.psimix) =
      unindexFromPartition Bipartition4.p1_234 rho) :
    SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.psimix) := by
  refine ⟨Bipartition4.p1_234, ?_, ?_⟩
  · simp [isOneVsThree]
  ·
    rw [hstate]
    exact separableAcross_p1_234_of_unindex (rho := rho) hsep

lemma product12Cross34_separable_on_cut_of_unindex (stateOfWeight4 : Weight → QState4)
    (rho :
      Matrix (Left Bipartition4.p12_34 × Right Bipartition4.p12_34)
        (Left Bipartition4.p12_34 × Right Bipartition4.p12_34) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4 (atomWeight Atom.product12Cross34) =
      unindexFromPartition Bipartition4.p12_34 rho) :
    SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.product12Cross34) := by
  refine ⟨Bipartition4.p12_34, ?_, ?_⟩
  · simp [isTwoVsTwo]
  ·
    rw [hstate]
    exact separableAcross_p12_34_of_unindex (rho := rho) hsep

lemma antisym12Sym34_separable_on_cut_of_unindex (stateOfWeight4 : Weight → QState4)
    (rho :
      Matrix (Left Bipartition4.p12_34 × Right Bipartition4.p12_34)
        (Left Bipartition4.p12_34 × Right Bipartition4.p12_34) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4 (atomWeight Atom.antisym12Sym34) =
      unindexFromPartition Bipartition4.p12_34 rho) :
    SeparableOnCut stateOfWeight4 Cut4.two_vs_two (atomWeight Atom.antisym12Sym34) := by
  refine ⟨Bipartition4.p12_34, ?_, ?_⟩
  · simp [isTwoVsTwo]
  ·
    rw [hstate]
    exact separableAcross_p12_34_of_unindex (rho := rho) hsep

lemma basis0001_separable_on_cut_of_unindex (stateOfWeight4 : Weight → QState4)
    (rho :
      Matrix (Left Bipartition4.p1_234 × Right Bipartition4.p1_234)
        (Left Bipartition4.p1_234 × Right Bipartition4.p1_234) ℂ)
    (hsep : SeparableStateGen rho)
    (hstate : stateOfWeight4 (atomWeight Atom.basis0001) =
      unindexFromPartition Bipartition4.p1_234 rho) :
    SeparableOnCut stateOfWeight4 Cut4.one_vs_three (atomWeight Atom.basis0001) := by
  refine ⟨Bipartition4.p1_234, ?_, ?_⟩
  · simp [isOneVsThree]
  ·
    rw [hstate]
    exact separableAcross_p1_234_of_unindex (rho := rho) hsep

/-! ## Qubit State-of-Weight Models -/

structure StateOfWeight4Model where
  rho4 : QState4
  rho31 : QState4
  rho22 : QState4
  rho211 : QState4

noncomputable def stateOfWeight4_ofModel (M : StateOfWeight4Model) : Weight → QState4 :=
  fun w =>
    (w.w4 : ℝ) • M.rho4 + (w.w31 : ℝ) • M.rho31 +
    (w.w22 : ℝ) • M.rho22 + (w.w211 : ℝ) • M.rho211

lemma stateOfWeight4_ofModel_affine (M : StateOfWeight4Model) :
    ∀ a b : Rat, ∀ w1 w2 : Weight, 0 <= a → 0 <= b → a + b = 1 →
      stateOfWeight4_ofModel M (a • w1 + b • w2) =
        (a : ℝ) • stateOfWeight4_ofModel M w1 + (b : ℝ) • stateOfWeight4_ofModel M w2 := by
  intro a b w1 w2 _ _ _
  ext i j
  simp [stateOfWeight4_ofModel, mul_add, add_mul, Matrix.add_apply, Matrix.smul_apply]
  ring

noncomputable def stateDataOfModel (M : StateOfWeight4Model) : StateOfWeight4Data :=
  { stateOfWeight4 := stateOfWeight4_ofModel M
    affine := stateOfWeight4_ofModel_affine M }

end Ppt
