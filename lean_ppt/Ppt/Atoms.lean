import Mathlib
import Ppt.Basic

namespace Ppt

inductive Atom
  | psi0
  | psi22
  | psimix
  | product12Cross34
  | antisym12Sym34
  | basis0001
  deriving DecidableEq

def atomWeight : Atom → Weight
  | Atom.psi0 =>
      { w4 := 1, w31 := 0, w22 := 0, w211 := 0 }
  | Atom.psi22 =>
      { w4 := 0, w31 := 0, w22 := 1, w211 := 0 }
  | Atom.psimix =>
      { w4 := 0, w31 := 4 / 7, w22 := 0, w211 := 3 / 7 }
  | Atom.product12Cross34 =>
      { w4 := 1 / 2, w31 := 1 / 2, w22 := 0, w211 := 0 }
  | Atom.antisym12Sym34 =>
      { w4 := 0, w31 := 1, w22 := 0, w211 := 0 }
  | Atom.basis0001 =>
      { w4 := 1 / 4, w31 := 3 / 4, w22 := 0, w211 := 0 }

@[simp] lemma atomWeight_psi0 : atomWeight Atom.psi0 =
    { w4 := 1, w31 := 0, w22 := 0, w211 := 0 } := rfl
@[simp] lemma atomWeight_psi22 : atomWeight Atom.psi22 =
    { w4 := 0, w31 := 0, w22 := 1, w211 := 0 } := rfl
@[simp] lemma atomWeight_psimix : atomWeight Atom.psimix =
    { w4 := 0, w31 := 4 / 7, w22 := 0, w211 := 3 / 7 } := rfl
@[simp] lemma atomWeight_product12Cross34 : atomWeight Atom.product12Cross34 =
    { w4 := 1 / 2, w31 := 1 / 2, w22 := 0, w211 := 0 } := rfl
@[simp] lemma atomWeight_antisym12Sym34 : atomWeight Atom.antisym12Sym34 =
    { w4 := 0, w31 := 1, w22 := 0, w211 := 0 } := rfl
@[simp] lemma atomWeight_basis0001 : atomWeight Atom.basis0001 =
    { w4 := 1 / 4, w31 := 3 / 4, w22 := 0, w211 := 0 } := rfl

lemma atomWeight_sum (a : Atom) : Weight.sum (atomWeight a) = 1 := by
  cases a <;> norm_num [atomWeight, Weight.sum]

lemma atomWeight_nonneg (a : Atom) : Weight.nonneg (atomWeight a) := by
  cases a <;> norm_num [atomWeight, Weight.nonneg]

end Ppt
