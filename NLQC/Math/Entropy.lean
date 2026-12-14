module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Shannon entropy is at least the min-entropy

For a finite probability vector `p` with every `pᵢ ≤ c`,
`∑ᵢ -pᵢ log pᵢ ≥ -log c`. In bits: if every `pᵢ ≤ 1/n`, the entropy is at
least `log₂ n`. Entropy is written with `Real.negMulLog`, as in Mathlib.
-/

namespace NLQC.Math

open Real

/-- **Entropy dominates min-entropy.** If `p` is a probability vector whose
entries are all at most `c`, then `-log c ≤ ∑ᵢ -pᵢ log pᵢ`. -/
theorem neg_log_le_sum_negMulLog {ι : Type*} [Fintype ι] {p : ι → ℝ} {c : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hc : ∀ i, p i ≤ c) :
    -Real.log c ≤ ∑ i, negMulLog (p i) := by
  have hterm : ∀ i, p i * -Real.log c ≤ negMulLog (p i) := by
    intro i
    rcases (hp i).lt_or_eq with hpos | hzero
    · rw [negMulLog, neg_mul, mul_neg]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hc i)) (hp i))
    · rw [← hzero]
      simp
  calc -Real.log c = ∑ i, p i * -Real.log c := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i, negMulLog (p i) := Finset.sum_le_sum fun i _ => hterm i

/-- **Entropy in bits.** If every entry of a probability vector is at most
`1/n`, its entropy in bits is at least `log₂ n`. -/
theorem logb_le_sum_negMulLog_div_log_two {ι : Type*} [Fintype ι] {p : ι → ℝ} {n : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hc : ∀ i, p i ≤ 1 / n) :
    Real.logb 2 n ≤ (∑ i, negMulLog (p i)) / Real.log 2 := by
  have h := neg_log_le_sum_negMulLog hp hsum hc
  rw [one_div, Real.log_inv, neg_neg] at h
  exact div_le_div_of_nonneg_right h (Real.log_nonneg one_le_two)

end NLQC.Math
