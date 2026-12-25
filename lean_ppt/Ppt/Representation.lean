import Mathlib
import Ppt.Basic
import Ppt.LinearIneq
import Ppt.Quantum

namespace Ppt

/--
Assumptions capturing the representation-theoretic pipeline:
- major partitions yield the f_i and g_j linear inequalities
- the cross partition reduces to f4 via the block determinant
These are isolated here to be proved later.
-/
structure RepAssumptions where
  pptMajor12 : Weight → Prop
  pptMajor1 : Weight → Prop
  pptCross13 : Weight → Prop
  major12_iff : ∀ w, pptMajor12 w ↔
    (0 <= f1 w ∧ 0 <= f2 w ∧ 0 <= f3 w ∧ 0 <= f4 w ∧ 0 <= f5 w ∧ 0 <= f6 w ∧ 0 <= f7 w)
  major1_iff : ∀ w, pptMajor1 w ↔
    (0 <= g1 w ∧ 0 <= g2 w ∧ 0 <= g3 w ∧ 0 <= g4 w ∧ 0 <= g5 w ∧ 0 <= g6 w)
  cross_iff : ∀ w, pptCross13 w ↔ 0 <= f4 w

/-- Combined PPT condition over all bipartitions (abstract predicate). -/
def pptAll (A : RepAssumptions) (w : Weight) : Prop :=
  A.pptMajor12 w ∧ A.pptMajor1 w ∧ A.pptCross13 w

lemma pptAll_iff_ineqs (A : RepAssumptions) (w : Weight) : pptAll A w ↔ pptIneqs w := by
  constructor
  · intro h
    rcases h with ⟨h12, h1, _⟩
    have h12' := (A.major12_iff w).1 h12
    have h1' := (A.major1_iff w).1 h1
    rcases h12' with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
    rcases h1' with ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
    exact ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hg1, hg2, hg3, hg4, hg5, hg6⟩
  · intro h
    rcases h with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hg1, hg2, hg3, hg4, hg5, hg6⟩
    have h12 : 0 <= f1 w ∧ 0 <= f2 w ∧ 0 <= f3 w ∧ 0 <= f4 w ∧ 0 <= f5 w ∧ 0 <= f6 w ∧ 0 <= f7 w :=
      ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
    have h1 : 0 <= g1 w ∧ 0 <= g2 w ∧ 0 <= g3 w ∧ 0 <= g4 w ∧ 0 <= g5 w ∧ 0 <= g6 w :=
      ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩
    refine And.intro ((A.major12_iff w).2 h12) (And.intro ((A.major1_iff w).2 h1) ?_)
    exact (A.cross_iff w).2 hf4

/-- PPPT phrased using the abstract PPT predicates. -/
def ppptFromRep (A : RepAssumptions) (w : Weight) : Prop :=
  Weight.sum w = 1 ∧ Weight.nonneg w ∧ pptAll A w

lemma ppptFromRep_iff (A : RepAssumptions) (w : Weight) : ppptFromRep A w ↔ pppt w := by
  constructor
  · intro h
    rcases h with ⟨hsum, hn, hppt⟩
    exact ⟨hsum, hn, (pptAll_iff_ineqs A w).1 hppt⟩
  · intro h
    rcases h with ⟨hsum, hn, hineq⟩
    exact ⟨hsum, hn, (pptAll_iff_ineqs A w).2 hineq⟩

/-! ## Quantum Representation Bridge -/

/-- If a weight satisfies the abstract PPT assumptions, its state is separable. -/
theorem pptAll_state_separable (A : RepAssumptions) (w : Weight)
    (hsum : Weight.sum w = 1) (hn : Weight.nonneg w) (hppt : pptAll A w) :
    SeparableState (stateOfWeight w) := by
  have hrep : ppptFromRep A w := ⟨hsum, hn, hppt⟩
  have hpppt : pppt w := (ppptFromRep_iff A w).1 hrep
  exact pppt_subset_sep_state w hpppt

@[deprecated pptAll_state_separable (since := "2025-01-01")]
theorem pptAll_state_biseparable (A : RepAssumptions) (w : Weight)
    (hsum : Weight.sum w = 1) (hn : Weight.nonneg w) (hppt : pptAll A w) :
    BiseparableState (stateOfWeight w) :=
  pptAll_state_separable A w hsum hn hppt

/-- PPPT phrased via representation assumptions yields separable quantum states. -/
theorem ppptFromRep_state_separable (A : RepAssumptions) (w : Weight) :
    ppptFromRep A w → SeparableState (stateOfWeight w) := by
  intro h
  have : pppt w := (ppptFromRep_iff A w).1 h
  exact pppt_subset_sep_state w this

@[deprecated ppptFromRep_state_separable (since := "2025-01-01")]
theorem ppptFromRep_state_biseparable (A : RepAssumptions) (w : Weight) :
    ppptFromRep A w → BiseparableState (stateOfWeight w) :=
  ppptFromRep_state_separable A w

end Ppt
