module

public import NLQC.Core.CDQS.RandomRouteCounting
public import NLQC.Papers.BluhmChristandlSpeelman.Strategy

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: random-function routing through the sharp cloning value
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open NLQC.Core NLQC.Core.BoundedWorkspace Real

theorem card_bits_eq_two_pow (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp

/-- **Random-function routing, explicit parameters.** For `δ > 0`, `η ≥ 0`: the probability
over `f` that some `q`-qubit strategy (any message partition) has average routing success
`> 3/4 + 3δ + η` is at most `min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
theorem random_route_le (n q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (3 / 4 + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  uniformFunctionProb_randomRouteBeats_le (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) q hδ hη

/-- **Random-function routing, slack `t`.** For `n ≥ 1`, `0 < t ≤ 6` and
`q ≤ n/2 - (1/2) log₂(32 ln(1 + 12/t)/t²)`: average routing success `≤ 3/4 + t` for every
`q`-qubit strategy, except with probability `≤ exp(-2^(2n) t²/4)` over `f`. -/
theorem random_route_le_of_logb {n q : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (ht6 : t ≤ 6)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (32 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  uniformFunctionProb_randomRouteBeats_le_of_logb (card_bits_eq_two_pow n)
    (card_bits_eq_two_pow n) hn ht ht6 hq

/-- **`thm:main-result` regime, per function.** If `q ≤ n/2 - 5` (`2q + 10 ≤ n`), then except
with probability `≤ exp(-2^(2n)/25)` over `f`, no `q`-qubit strategy (any partition) has average
routing success `> 1 - 1/25`, i.e. every one is caught with average probability `≥ 4 · 10⁻²`. -/
theorem main_result_route_core {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1 / 25)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 25)) := by
  have h := uniformFunctionProb_randomRouteBeats_example_n_div_two_sub_five (card_bits_eq_two_pow n)
    (card_bits_eq_two_pow n) hq
  convert h using 3
  norm_num

/-- `exp(-2^(2n)/25) ≤ 2^(-2^n)` for `n ≥ 5`. -/
theorem exp_neg_four_pow_div_le_two_rpow {n : ℕ} (hn : 5 ≤ n) :
    exp (-((2 : ℝ) ^ (2 * n) / 25)) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n)) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine exp_le_exp.mpr ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hP : (32 : ℝ) ≤ 2 ^ n := by
    have h5 : (2 : ℝ) ^ 5 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at h5
    exact h5
  have h2n : (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  rw [h2n]
  nlinarith

/-- **Example, `t = 1/10`.** If `q ≤ n/2 - 7` (`2q + 14 ≤ n`), average routing success
`≤ 3/4 + 1/10` for every `q`-qubit strategy, except with probability `≤ exp(-2^(2n)/400)`. -/
theorem random_route_example {n q : ℕ} (hq : 2 * q + 14 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (3 / 4 + 1 / 10)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 400)) :=
  uniformFunctionProb_randomRouteBeats_example (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) hq

end NLQC.Papers.BluhmChristandlSpeelman
