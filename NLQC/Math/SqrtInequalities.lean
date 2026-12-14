module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Elementary square-root inequalities

* `sqrt_add_sqrt_le`: `√a + √b ≤ √(2 (a + b))` for `a, b ≥ 0`.
* `sqrt_two_mul_sub_sq_add_le`: midpoint concavity of `t ↦ √(2t - t²)` on `[0, 2]`:
  `√(2u - u²) + √(2v - v²) ≤ 2 √(2m - m²)` with `m = (u + v)/2`.
* `le_four_mul_sqrt_add_of_two_bounds`: if `δ ≤ 2 √(2u - u²) + v` and `δ ≤ 2 √(2v - v²) + u`
  for `u, v ∈ [0, 2]`, then `δ ≤ 4 √(e (1 - e)) + 2e` with `e = (u + v)/4`.
* `le_of_le_four_mul_sqrt_add_two_mul`: for `0 ≤ δ ≤ 1`, `δ ≤ 4 √(x (1 - x)) + 2x` forces
  `x ≥ (4 + δ - 2 √(4 + 2δ - δ²))/10`, the smaller root of `20x² - (16 + 4δ)x + δ² = 0`.
-/

namespace NLQC.Math

/-- `√a + √b ≤ √(2 (a + b))` for `a, b ≥ 0`. -/
theorem sqrt_add_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a + √b ≤ √(2 * (a + b)) := by
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (√a - √b)]

/-- **Midpoint concavity of `t ↦ √(2t - t²)`** on `[0, 2]`. -/
theorem sqrt_two_mul_sub_sq_add_le {u v : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (hv0 : 0 ≤ v)
    (hv2 : v ≤ 2) :
    √(2 * u - u ^ 2) + √(2 * v - v ^ 2) ≤
      2 * √(2 * ((u + v) / 2) - ((u + v) / 2) ^ 2) := by
  refine (sqrt_add_sqrt_le (by nlinarith) (by nlinarith)).trans ?_
  calc √(2 * (2 * u - u ^ 2 + (2 * v - v ^ 2)))
      ≤ √(4 * (2 * ((u + v) / 2) - ((u + v) / 2) ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u - v)])
    _ = 2 * √(2 * ((u + v) / 2) - ((u + v) / 2) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- **Averaging two exchanged bounds**: if `δ ≤ 2 √(2u - u²) + v` and `δ ≤ 2 √(2v - v²) + u`
with `u, v ∈ [0, 2]`, then `δ ≤ 4 √(e (1 - e)) + 2e` for the mean `e = (u + v)/4`. -/
theorem le_four_mul_sqrt_add_of_two_bounds {δ u v : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2)
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2) (h₁ : δ ≤ 2 * √(2 * u - u ^ 2) + v)
    (h₂ : δ ≤ 2 * √(2 * v - v ^ 2) + u) :
    δ ≤ 4 * √((u + v) / 4 * (1 - (u + v) / 4)) + 2 * ((u + v) / 4) := by
  have hm := sqrt_two_mul_sub_sq_add_le hu0 hu2 hv0 hv2
  have he : √(2 * ((u + v) / 2) - ((u + v) / 2) ^ 2) =
      2 * √((u + v) / 4 * (1 - (u + v) / 4)) := by
    rw [show 2 * ((u + v) / 2) - ((u + v) / 2) ^ 2 = 2 ^ 2 * ((u + v) / 4 * (1 - (u + v) / 4))
      by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [he] at hm
  linarith

/-- **The smaller root**: if `0 ≤ δ ≤ 1` and `δ ≤ 4 √(x (1 - x)) + 2x`, then
`(4 + δ - 2 √(4 + 2δ - δ²))/10 ≤ x`. -/
theorem le_of_le_four_mul_sqrt_add_two_mul {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ ≤ 4 * √(x * (1 - x)) + 2 * x) :
    (4 + δ - 2 * √(4 + 2 * δ - δ ^ 2)) / 10 ≤ x := by
  set s := √(4 + 2 * δ - δ ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 + 2 * δ - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  by_contra hlt
  push Not at hlt
  rcases lt_or_ge x 0 with hx | hx
  · rw [Real.sqrt_eq_zero'.mpr (by nlinarith)] at h
    linarith
  -- `s ≥ 2 - 2δ`, so the smaller root is at most `δ/2`
  have hs : 2 - 2 * δ ≤ s := by nlinarith
  have hxδ : 2 * x < δ := by linarith
  have hx1 : 0 ≤ x * (1 - x) := mul_nonneg hx (by linarith)
  have hsq : (δ - 2 * x) ^ 2 ≤ 16 * (x * (1 - x)) := by
    have h' : δ - 2 * x ≤ 4 * √(x * (1 - x)) := by linarith
    have := pow_le_pow_left₀ (by linarith) h' 2
    rw [mul_pow, Real.sq_sqrt hx1] at this
    linarith
  have hprod : 0 < ((4 + δ - 2 * s) / 10 - x) * ((4 + δ + 2 * s) / 10 - x) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

end NLQC.Math
