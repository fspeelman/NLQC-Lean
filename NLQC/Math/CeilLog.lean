module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Ceiling logarithms of products and of real numbers

`Nat.clog b n = ⌈log_b n⌉` (`Real.natCeil_logb_natCast`). Rounding a product
once is never worse than rounding its factors separately, and better by at
most one per extra factor:

* `clog_mul_le_add`: `⌈log_b (x y)⌉ ≤ ⌈log_b x⌉ + ⌈log_b y⌉`;
* `clog_add_clog_le_clog_mul_add_one`: `⌈log_b x⌉ + ⌈log_b y⌉ ≤ ⌈log_b (x y)⌉ + 1`
  for `x, y ≥ 1`;
* `clog_pow_le_mul`: `⌈m log_b x⌉ ≤ m ⌈log_b x⌉`;
* `clog_sq_le_two_mul`, `two_mul_clog_le_clog_sq_add_one`:
  `⌈2 log_b x⌉ ≤ 2 ⌈log_b x⌉ ≤ ⌈2 log_b x⌉ + 1`;
* `natCeil_mul_logb_eq_clog_pow`: `⌈m log_b x⌉₊ = clog b (x^m)`;
* `clog_lt_logb_add_one`: `⌈log_b n⌉ < log_b n + 1`.

Real arguments and products rounded once:

* `natCeil_logb_eq_clog_natCeil`: `⌈log_b x⌉₊ = clog b ⌈x⌉₊` for real `x ≥ 0` and `b > 1`;
* `clog_mul_pow_eq_natCeil`: `clog b (x y^m) = ⌈log_b x + m log_b y⌉₊` for `x, y ≠ 0`.

Numerical values follow from `clog_eq_succ_of_pow_lt_of_le_pow`: `⌈log_b n⌉ = k + 1`
when `b^k < n ≤ b^(k+1)`. The `+1` above is attained:
`2 ⌈log₂ 5⌉ = 6 = ⌈log₂ 25⌉ + 1` (`two_mul_clog_two_five`).
-/

namespace NLQC.Math

/-- `⌈log_b (x y)⌉ ≤ ⌈log_b x⌉ + ⌈log_b y⌉`. -/
theorem clog_mul_le_add (b x y : ℕ) : Nat.clog b (x * y) ≤ Nat.clog b x + Nat.clog b y := by
  rcases le_or_gt b 1 with hb | hb
  · simp [Nat.clog_of_left_le_one hb]
  · apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog hb x) (Nat.le_pow_clog hb y)

/-- `⌈log_b x⌉ + ⌈log_b y⌉ ≤ ⌈log_b (x y)⌉ + 1` for `x, y ≥ 1` and `b > 1`. -/
theorem clog_add_clog_le_clog_mul_add_one {b x y : ℕ} (hb : 1 < b) (hx : x ≠ 0)
    (hy : y ≠ 0) : Nat.clog b x + Nat.clog b y ≤ Nat.clog b (x * y) + 1 := by
  rcases Nat.lt_or_ge 1 x with hx1 | hx1
  · rcases Nat.lt_or_ge 1 y with hy1 | hy1
    · have h1 := Nat.pow_pred_clog_lt_self b hx1
      have h2 := Nat.pow_pred_clog_lt_self b hy1
      have hp1 := Nat.clog_pos hb hx1
      have hp2 := Nat.clog_pos hb hy1
      have h3 : b ^ ((Nat.clog b x).pred + (Nat.clog b y).pred) < b ^ Nat.clog b (x * y) := by
        rw [pow_add]
        calc _ < x * y := Nat.mul_lt_mul'' h1 h2
          _ ≤ _ := Nat.le_pow_clog hb _
      have := (Nat.pow_lt_pow_iff_right hb).mp h3
      simp only [Nat.pred_eq_sub_one] at this
      omega
    · obtain rfl : y = 1 := by omega
      simp [Nat.clog_one_right]
  · obtain rfl : x = 1 := by omega
    simp [Nat.clog_one_right]

/-- `⌈m log_b x⌉ ≤ m ⌈log_b x⌉`: rounding an `m`-fold power once is never worse
than rounding each factor. -/
theorem clog_pow_le_mul (b x m : ℕ) : Nat.clog b (x ^ m) ≤ m * Nat.clog b x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (clog_mul_le_add b _ _).trans (Nat.add_le_add_right ih _)

/-- `⌈2 log_b x⌉ ≤ 2 ⌈log_b x⌉`. -/
theorem clog_sq_le_two_mul (b x : ℕ) : Nat.clog b (x ^ 2) ≤ 2 * Nat.clog b x :=
  clog_pow_le_mul b x 2

/-- `2 ⌈log_b x⌉ ≤ ⌈2 log_b x⌉ + 1` for `b > 1`. -/
theorem two_mul_clog_le_clog_sq_add_one {b : ℕ} (hb : 1 < b) (x : ℕ) :
    2 * Nat.clog b x ≤ Nat.clog b (x ^ 2) + 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [two_mul, sq]
    exact clog_add_clog_le_clog_mul_add_one hb hx hx

/-- `⌈m log_b x⌉₊ = clog b (x^m)`. -/
theorem natCeil_mul_logb_eq_clog_pow (b x m : ℕ) :
    ⌈(m : ℝ) * Real.logb b x⌉₊ = Nat.clog b (x ^ m) := by
  rw [← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow]

/-- `⌈log_b n⌉ < log_b n + 1` for `n ≥ 1`. -/
theorem clog_lt_logb_add_one (b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog b n : ℝ) < Real.logb b n + 1 := by
  rcases le_or_gt b 1 with hb | hb
  · rw [Nat.clog_of_left_le_one hb, Nat.cast_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp [Real.logb]
  · rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg (by exact_mod_cast hb) (by exact_mod_cast hn))

/-- `⌈log_b x⌉₊ = ⌈log_b ⌈x⌉₊⌉` (as `Nat.clog`) for real `x ≥ 0` and `b > 1`. -/
theorem natCeil_logb_eq_clog_natCeil {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : 0 ≤ x) :
    ⌈Real.logb b x⌉₊ = Nat.clog b ⌈x⌉₊ := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  apply le_antisymm
  · rw [Nat.ceil_le, Real.logb_le_iff_le_rpow hb' hx0, Real.rpow_natCast]
    calc x ≤ ⌈x⌉₊ := Nat.le_ceil x
      _ ≤ ((b ^ Nat.clog b ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog hb _
      _ = (b : ℝ) ^ Nat.clog b ⌈x⌉₊ := by push_cast; rfl
  · apply Nat.clog_le_of_le_pow
    rw [Nat.ceil_le]
    push_cast
    calc x = (b : ℝ) ^ Real.logb b x := (Real.rpow_logb (by linarith) hb'.ne' hx0).symm
      _ ≤ (b : ℝ) ^ (⌈Real.logb b x⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb'.le (Nat.le_ceil _)
      _ = (b : ℝ) ^ ⌈Real.logb b x⌉₊ := Real.rpow_natCast _ _

/-- `clog b (x y^m) = ⌈log_b x + m log_b y⌉₊` for `x, y ≠ 0`: a product rounded once. -/
theorem clog_mul_pow_eq_natCeil (b : ℕ) {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    Nat.clog b (x * y ^ m) = ⌈Real.logb b x + m * Real.logb b y⌉₊ := by
  rw [← Real.natCeil_logb_natCast]
  push_cast
  rw [Real.logb_mul (Nat.cast_ne_zero.mpr hx) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hy)),
    Real.logb_pow]

/-- `⌈log_b n⌉ = k + 1` when `b^k < n ≤ b^(k+1)` and `b > 1`. -/
theorem clog_eq_succ_of_pow_lt_of_le_pow {b n k : ℕ} (hb : 1 < b) (h₁ : b ^ k < n)
    (h₂ : n ≤ b ^ (k + 1)) : Nat.clog b n = k + 1 :=
  le_antisymm (Nat.clog_le_of_le_pow h₂) ((Nat.lt_clog_iff_pow_lt hb).mpr h₁)

/-- `⌈log₂ 5⌉ = 3`. -/
theorem clog_two_five : Nat.clog 2 5 = 3 :=
  clog_eq_succ_of_pow_lt_of_le_pow one_lt_two (by norm_num) (by norm_num)

/-- `⌈log₂ 25⌉ = 5`. -/
theorem clog_two_twentyFive : Nat.clog 2 25 = 5 :=
  clog_eq_succ_of_pow_lt_of_le_pow one_lt_two (by norm_num) (by norm_num)

/-- **The `+1` is attained:** `2 ⌈log₂ 5⌉ = 6 = ⌈log₂ 5²⌉ + 1`. -/
theorem two_mul_clog_two_five : 2 * Nat.clog 2 5 = Nat.clog 2 (5 ^ 2) + 1 := by
  rw [clog_two_five, show (5 : ℕ) ^ 2 = 25 by norm_num, clog_two_twentyFive]

end NLQC.Math
