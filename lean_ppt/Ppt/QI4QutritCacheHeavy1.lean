import Ppt.QI4QutritCache
import Ppt.YoungAlgebra

namespace Ppt

/-! ## Batch 1: Young weights of product states

`weightOfRat_eq` rewrites the traces as sums over `S₄`; the kernel evaluates them. -/

set_option maxHeartbeats 4000000

def weightOfRat (rho : Matrix Idx4₃ Idx4₃ ℚ) : Weight :=
  ⟨ Matrix.trace (youngProjectorRawRat YoungShape4.y4 * rho),
    Matrix.trace (youngProjectorRawRat YoungShape4.y31 * rho),
    Matrix.trace (youngProjectorRawRat YoungShape4.y22 * rho),
    Matrix.trace (youngProjectorRawRat YoungShape4.y211 * rho) ⟩

lemma weightOfRat_eq (rho : Matrix Idx4₃ Idx4₃ ℚ) :
    weightOfRat rho = ⟨weightCalc YoungShape4.y4 rho, weightCalc YoungShape4.y31 rho,
      weightCalc YoungShape4.y22 rho, weightCalc YoungShape4.y211 rho⟩ := by
  simp only [weightOfRat, trace_youngProjectorRawRat_mul]

def w_e01_antisym02 : Weight := ⟨0, (3 : Rat) / 8, (1 : Rat) / 4, (3 : Rat) / 8⟩
def w_e01_phi_diag : Weight := ⟨(7 : Rat) / 36, (2 : Rat) / 3, (1 : Rat) / 18, (1 : Rat) / 12⟩
def w_e00_e00 : Weight := ⟨1, 0, 0, 0⟩
def w_e00_antisym01 : Weight := ⟨0, 1, 0, 0⟩

lemma weightOfRat_rho_e01_antisym02 : weightOfRat rho_e01_antisym02 = w_e01_antisym02 := by
  rw [weightOfRat_eq]; kernel_decide
lemma weightOfRat_rho_e01_phi_diag : weightOfRat rho_e01_phi_diag = w_e01_phi_diag := by
  rw [weightOfRat_eq]; kernel_decide
lemma weightOfRat_rho_e00_e00 : weightOfRat rho_e00_e00 = w_e00_e00 := by
  rw [weightOfRat_eq]; kernel_decide
lemma weightOfRat_rho_e00_antisym01 : weightOfRat rho_e00_antisym01 = w_e00_antisym01 := by
  rw [weightOfRat_eq]; kernel_decide

end Ppt
