/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauCeti.Analysis.Calculus.Sard.VanishingDerivative

@[expose] public section

/-!
# Scalar Sard for a vanishing derivative
-/

section

open MeasureTheory Set

open scoped ContDiff ENNReal

namespace NLQC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {s : Set E}

/-- A smooth real-valued map sends any set on which its full Fréchet derivative vanishes to a
Lebesgue-null set.  No measurability or regularity assumption is imposed on the set. -/
theorem scalarCriticalImage_volume_eq_zero (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ s, fderiv ℝ f x = 0) : volume (f '' s) = 0 :=
  TauCeti.addHaar_image_eq_zero_of_fderiv_eq_zero (n := ∞) (k := Module.finrank ℝ E) volume
    (fun _ _ ↦ hf.contDiffAt) (by simp) (by simp) hs

end NLQC

end
