module

public import NLQC.Core.Protocols.LOSCC

@[expose] public section

/-!
# Composition and global phases of unitary channels
-/

namespace NLQC.Core

open Matrix NLQC

/-- `Ad_{AB} = Ad_A ∘ Ad_B`. -/
theorem adConj_mul_eq_comp {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]
    [DecidableEq μ] (A : Matrix κ ι ℂ) (B : Matrix ι μ ℂ) :
    adConj (A * B) = (adConj A).comp (adConj B) := by
  ext X : 1
  simp only [adConj_apply, LinearMap.comp_apply, conjTranspose_mul, Matrix.mul_assoc]

variable {β : Type} [Fintype β] [DecidableEq β]

/-- Unitary channels ignore phases: `Ad_{z V} = Ad_V` for `|z| = 1`. -/
theorem adConj_smul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (V : Matrix β β ℂ) :
    adConj (z • V) = adConj V := by
  rw [SharedMeasurement.adConj_smul, Complex.normSq_eq_norm_sq, hz]
  simp

end NLQC.Core
