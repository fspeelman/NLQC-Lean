module

public import NLQC.Papers.EscolaFarrasSpeelmanParallel.Parallel
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# An explicit 3.6% error tolerance for parallel f-BB84

Weight each error pattern by independent flips of probability 1/27.
Comparing the weights at the boundary of the Hamming ball requires only
rational arithmetic after raising the inequality to the power 250.
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanParallel

open NLQC.Math NLQC.Core.BB84Game NLQC.Core.ParallelWorkspace

private theorem weighted_beta {m w : ℕ} (hw : 250 * w ≤ 9 * m) :
    beta ^ m ≤ (499 / 500 : ℝ) ^ m * ((1 / 27 : ℝ) ^ w * (1 - 1 / 27) ^ (m - w)) := by
  have hb : beta ≤ 427 / 500 := by
    rw [beta_eq]
    have : Real.sqrt 2 ≤ 177 / 125 := (Real.sqrt_le_iff).mpr (by norm_num)
    linarith
  have he : (1 / 27 : ℝ) ^ w * (1 - 1 / 27) ^ (m - w) = (26 / 27 : ℝ) ^ m / 26 ^ w := by
    rw [eq_div_iff (by positivity), mul_right_comm, ← mul_pow]
    norm_num
    rw [← pow_add, Nat.add_sub_of_le (by omega : w ≤ m)]
  rw [he, ← mul_div_assoc, le_div_iff₀ (by positivity), ← mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [half_lt_beta] : 0 ≤ beta) hb m) (by positivity)) ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 250 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm w, Nat.mul_comm m]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 26) hw) (by positivity)) ?_
  rw [pow_mul, pow_mul, ← mul_pow, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) m

/-- The probability bound for identical answer strings decreases exponentially
even if up to 3.6% of the coordinates may be incorrect. -/
theorem bb84_error_patterns_036 {m r : ℕ} (hr : 250 * r ≤ 9 * m) :
    (errorPatterns m r).card * beta ^ m ≤ (499 / 500 : ℝ) ^ m := by
  calc
    _ = ∑ _k ∈ errorPatterns m r, beta ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ errorPatterns m r, (499 / 500 : ℝ) ^ m * errorWeight (1 / 27) k := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [errorWeight_eq]
      exact weighted_beta ((Nat.mul_le_mul_left 250 (mem_errorPatterns.mp hk)).trans hr)
    _ ≤ ∑ k : Fin m → Fin 2, (499 / 500 : ℝ) ^ m * errorWeight (1 / 27) k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        mul_nonneg (by positivity) (errorWeight_nonneg (by norm_num) (by norm_num) k)
    _ = _ := by rw [← Finset.mul_sum, sum_errorWeight, mul_one]

private theorem budget_036 {m k : ℕ} (hk : m ≤ 100 * k) :
    let t := 8 * (499 / 500 : ℝ) ^ m
    14 * Real.log (1 + 6 / t) / t ≤ 2 ^ (k + 1) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have h : 1 ≤ (2 : ℝ) ^ k * ((499 / 500 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 499 / 500) (by norm_num)
        (show m * 2 ≤ 200 * k by omega)) (by positivity))
    rw [pow_mul, ← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have hl : Real.log (1 + 6 / t) ≤ 6 / t := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 6 / t by positivity)]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) ht.le) ?_
  rw [← mul_div_assoc, div_le_iff₀ ht, div_le_iff₀ ht]
  unfold t
  rw [pow_succ]
  nlinarith

/-- For a random basis function on n-bit inputs and bounded coherent workspaces,
the fraction of functions admitting success above 16 · 0.998^m is exponentially
small. The attackers must return identical strings within r errors. -/
theorem parallel_bb84_036 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {n m q r k : ℕ} (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n)
    (hm : 1125 ≤ m) (hmn : m ≤ n) (hr : 250 * r ≤ 9 * m)
    (hk : m ≤ 100 * k) (hq : 2 * q + (k + 1) ≤ n) :
    labelFunctionProb (fun f => ParallelBB84Beats (X := X) (Y := Y) q m r f
      (16 * (499 / 500 : ℝ) ^ m)) ≤ Real.exp (-(4 ^ n * (8 * (499 / 500 : ℝ) ^ m) / 2)) := by
  rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_assoc]
  refine thm_main_bb84_parallel_direct hX hY q r (k + 1) hmn hq ?_ ?_ (budget_036 hk)
  · refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 499 / 500) (by norm_num) hm)
      (by norm_num : (0 : ℝ) ≤ 8)) ?_
    rw [show 1125 = 125 * 9 by decide, pow_mul]
    have h : (499 / 500 : ℝ) ^ 125 ≤ 78 / 100 := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 9)
      (by norm_num)) (by norm_num)
  · have he : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact mul_le_mul he (bb84_error_patterns_036 hr)
      (mul_nonneg (by positivity) (pow_nonneg (by linarith [half_lt_beta]) _)) (by norm_num)

end NLQC.Papers.EscolaFarrasSpeelmanParallel
