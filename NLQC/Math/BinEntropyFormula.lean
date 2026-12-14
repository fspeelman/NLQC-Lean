module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

/-!
# Binary entropy: defining formula and bits

Mathlib does not expose the body of `Real.binEntropy` to module-system files, so `rw [binEntropy]`
no longer unfolds it. `binEntropy_eq_mul_log_inv` is the defining formula, derived from the
exported `Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub`. `binEntropyBits` is the binary
entropy in bits, `Real.binEntropy x / log 2`.
-/

namespace NLQC.Math

/-- `binEntropy p = p log p⁻¹ + (1 - p) log (1 - p)⁻¹`, the definition of `Real.binEntropy`. -/
theorem binEntropy_eq_mul_log_inv (p : ℝ) :
    Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.log_inv,
    Real.log_inv]
  ring

/-- Binary entropy in bits: Mathlib's `Real.binEntropy` (natural logarithm) divided by `log 2`. -/
noncomputable def binEntropyBits (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

/-- `binEntropyBits x = (negMulLog x + negMulLog (1 - x)) / log 2`. -/
theorem binEntropyBits_eq_negMulLog (x : ℝ) :
    binEntropyBits x = (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2 := by
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

/-- Binary entropy is at most one bit. -/
theorem binEntropyBits_le_one (x : ℝ) : binEntropyBits x ≤ 1 := by
  rw [binEntropyBits, div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

end NLQC.Math
