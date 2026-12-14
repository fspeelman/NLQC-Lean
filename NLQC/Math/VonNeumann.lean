module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Von Neumann entropy

`vonNeumannEntropy ρ = −tr ρ log₂ ρ`, computed from the eigenvalues of a
Hermitian matrix (and `0` for a non-Hermitian one, so the function is total).
The value does not depend on the Hermiticity proof
(`vonNeumannEntropy_of_isHermitian`).

No entropy inequality (subadditivity, strong subadditivity) is proved here.
-/

namespace NLQC.Math

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The von Neumann entropy in bits, `−∑ λᵢ log₂ λᵢ` over the eigenvalues. -/
noncomputable def vonNeumannEntropy (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then (∑ i, Real.negMulLog (h.eigenvalues i)) / Real.log 2 else 0

theorem vonNeumannEntropy_of_isHermitian {ρ : Matrix n n ℂ} (h : ρ.IsHermitian) :
    vonNeumannEntropy ρ = (∑ i, Real.negMulLog (h.eigenvalues i)) / Real.log 2 := by
  simp [vonNeumannEntropy, h]

end NLQC.Math
