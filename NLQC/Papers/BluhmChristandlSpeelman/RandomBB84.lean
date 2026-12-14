module

public import NLQC.Core.Workspace.WorkspaceGameAttacks
public import NLQC.Papers.BluhmChristandlSpeelman.RandomRouting

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: random-function BB84 through the sharp monogamy value
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Core.BB84Game Real

/-- **Random-function BB84, explicit parameters.** For `δ > 0`, `η ≥ 0`: the probability over
`f` that some `q`-qubit strategy (any message partition) has average BB84 success
`> β + 3δ + η` is at most `min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
theorem random_bb84_le (n q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (beta + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  uniformFunctionProb_randomBB84Beats_le (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) q hδ hη

/-- **Random-function BB84, slack `t`.** For `n ≥ 1`, `0 < t ≤ 6` and
`q ≤ n/2 - (1/2) log₂(32 ln(1 + 12/t)/t²)`: average BB84 success `≤ β + t` for every
`q`-qubit strategy, except with probability `≤ exp(-2^(2n) t²/4)` over `f`. -/
theorem random_bb84_le_of_logb {n q : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (ht6 : t ≤ 6)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (32 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  uniformFunctionProb_randomBB84Beats_le_of_logb (card_bits_eq_two_pow n)
    (card_bits_eq_two_pow n) hn ht ht6 hq

/-- **`thm:second-main-result` regime, one round, per function.** If `q ≤ n/2 - 5`
(`2q + 10 ≤ n`), then except with probability `≤ exp(-2^(2n)/1000)` over `f`, no `q`-qubit
strategy (any partition) has average BB84 success `> 1 - 1/50`, i.e. every one is caught with
average probability `≥ 2 · 10⁻²`. -/
theorem second_main_result_bb84_core {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (1 - 1 / 50)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 1000)) := by
  have h := uniformFunctionProb_randomBB84Beats_example_n_div_two_sub_five
    (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) hq
  convert h using 3
  norm_num

/-- `exp(-2^(2n)/1000) ≤ 2^(-2^n)` for `n ≥ 10`. -/
theorem exp_neg_four_pow_div_thousand_le_two_rpow {n : ℕ} (hn : 10 ≤ n) :
    exp (-((2 : ℝ) ^ (2 * n) / 1000)) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n)) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine exp_le_exp.mpr ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hP : (1024 : ℝ) ≤ 2 ^ n := by
    have h10 : (2 : ℝ) ^ 10 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at h10
    exact h10
  have h2n : (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  rw [h2n]
  nlinarith

/-- **Example, `t = 1/10`.** If `q ≤ n/2 - 7` (`2q + 14 ≤ n`), average BB84 success
`≤ β + 1/10` for every `q`-qubit strategy, except with probability `≤ exp(-2^(2n)/400)`. -/
theorem random_bb84_example {n q : ℕ} (hq : 2 * q + 14 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (beta + 1 / 10)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 400)) :=
  uniformFunctionProb_randomBB84Beats_example (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) hq

/-- **`β` is the limiting value (BB84).** For `q ≥ 2` and every threshold `s < β`, every `f`
admits a `q`-qubit strategy with average BB84 success `> s` (the padded Breidbart attack). -/
theorem random_bb84_sharp {n q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : s < beta) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f s) = 1 :=
  uniformFunctionProb_bb84Beats_of_lt_beta hq hs

/-- **`3/4` is the limiting value (routing).** For `q ≥ 3` and every threshold `s < 3/4`, every
`f` admits a `q`-qubit strategy with average Bell-test success `> s` (the padded cloner
attack). -/
theorem random_route_sharp {n q : ℕ} (hq : 3 ≤ q) {s : ℝ} (hs : s < 3 / 4) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f s) = 1 :=
  uniformFunctionProb_routeBeats_of_lt_three_quarters hq hs

/-- **`thm:main-result` regime with one more qubit for odd `n`**: if `2q + 9 ≤ n`, then except
with probability `≤ exp(-2^(2n)/40)` over `f`, every `q`-qubit strategy is caught in the routing
test with average probability `≥ 4 · 10⁻²`. -/
theorem main_result_route_core_two_mul_add_nine {n q : ℕ} (hq : 2 * q + 9 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1 / 25)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 40)) := by
  have h := uniformFunctionProb_randomRouteBeats_example_two_mul_add_nine
    (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) hq
  convert h using 3
  norm_num

end NLQC.Papers.BluhmChristandlSpeelman
