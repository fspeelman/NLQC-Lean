module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Product-sine trial weights

For `L ≥ 2` the weights (Yang–Renner–Chiribella, arXiv:2007.10363v3, Appendix B, Eq. `g`)

`g_k = (2/L) sin²(π(2k+1)/(2L))`,  `k = 0, …, L - 1`  (`sineTrialWeight`)

form a probability distribution (`sum_sineTrialWeight`, `sineTrialWeight_pos`). Their
nearest-neighbour overlap has the closed form (`sineTrialOverlap_eq`)

`Σ_{k=0}^{L-2} √(g_k g_{k+1}) = ((L - 1) cos(π/L) + 1)/L`,

so the defect `ε_g = 1 - Σ_k √(g_k g_{k+1})` (`sineTrialDefect`) equals
`(1 - 1/L)(1 - cos(π/L))` (`sineTrialDefect_eq`) and satisfies
`0 ≤ ε_g ≤ π²/(2L²)` (`sineTrialDefect_le`), half of the printed bound `π²/L²`
(`sineTrialDefect_le_yrc`). For `L = 1` the printed formula gives `g_0 = 2`, not a
distribution (`sineTrialWeight_one`).

The sums use the telescoping identity
`2 sin x Σ_{k<n} cos(a + 2kx) = sin(a + (2n - 1)x) - sin(a - x)` (`two_mul_sin_mul_sum_cos`).
-/

namespace NLQC.Math

open Finset Real

/-- `2 sin x Σ_{k<n} cos(a + 2kx) = sin(a + (2n - 1)x) - sin(a - x)`. -/
theorem two_mul_sin_mul_sum_cos (a x : ℝ) (n : ℕ) :
    2 * sin x * ∑ k ∈ range n, cos (a + 2 * k * x) =
      sin (a + (2 * n - 1) * x) - sin (a - x) := by
  induction n with
  | zero => simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero]; ring_nf
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, two_mul_sin_mul_cos]
    have h1 : sin (x - (a + 2 * n * x)) = - sin (a + (2 * n - 1) * x) := by
      rw [← sin_neg]; congr 1; ring
    rw [h1, show a + (2 * ((n + 1 : ℕ) : ℝ) - 1) * x = x + (a + 2 * n * x) by push_cast; ring]
    ring

/-- Equally spaced cosines sum to zero: `Σ_{k<L} cos(a + 2kπ/L) = 0` for `L ≥ 2`. -/
theorem sum_cos_add_two_pi_div_eq_zero {L : ℕ} (hL : 2 ≤ L) (a : ℝ) :
    ∑ k ∈ range L, cos (a + 2 * k * (π / L)) = 0 := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hs : sin (π / L) ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hLpos]
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [pi_pos]
  have h := two_mul_sin_mul_sum_cos a (π / L) L
  rw [show a + (2 * (L : ℝ) - 1) * (π / L) = (a - π / L) + 2 * π by field_simp; ring,
    sin_add_two_pi, sub_self] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hs)
  · exact h

/-- YRC's trial weights `g_k = (2/L) sin²(π(2k+1)/(2L))`. -/
noncomputable def sineTrialWeight (L k : ℕ) : ℝ :=
  2 / L * sin (π * (2 * k + 1) / (2 * L)) ^ 2

/-- The nearest-neighbour overlap `Σ_{k=0}^{L-2} √(g_k g_{k+1})`. -/
noncomputable def sineTrialOverlap (L : ℕ) : ℝ :=
  ∑ k ∈ range (L - 1), √(sineTrialWeight L k * sineTrialWeight L (k + 1))

/-- YRC's defect `ε_g = 1 - Σ_{k=0}^{L-2} √(g_k g_{k+1})`. -/
noncomputable def sineTrialDefect (L : ℕ) : ℝ := 1 - sineTrialOverlap L

theorem sineTrialWeight_nonneg (L k : ℕ) : 0 ≤ sineTrialWeight L k := by
  unfold sineTrialWeight; positivity

theorem sin_sineTrial_pos {L k : ℕ} (hk : k < L) : 0 < sin (π * (2 * k + 1) / (2 * L)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  have : (k : ℝ) + 1 ≤ L := by exact_mod_cast hk
  nlinarith [pi_pos]

theorem sineTrialWeight_pos {L k : ℕ} (hk : k < L) : 0 < sineTrialWeight L k := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  unfold sineTrialWeight
  have := sin_sineTrial_pos hk
  positivity

/-- For `L = 1` the printed weight is `g_0 = 2`: the formula needs `L ≥ 2`. -/
theorem sineTrialWeight_one : sineTrialWeight 1 0 = 2 := by
  simp [sineTrialWeight]

/-- **Normalization**: `Σ_{k<L} g_k = 1` for `L ≥ 2`. -/
theorem sum_sineTrialWeight {L : ℕ} (hL : 2 ≤ L) : ∑ k ∈ range L, sineTrialWeight L k = 1 := by
  have hLpos : (0 : ℝ) < L := by positivity
  have h0 := sum_cos_add_two_pi_div_eq_zero hL (π / L)
  have e : ∀ k ∈ range L, sineTrialWeight L k =
      1 / L - cos (π / L + 2 * k * (π / L)) / L := by
    intro k _
    rw [sineTrialWeight, sin_sq_eq_half_sub]
    rw [show 2 * (π * (2 * k + 1) / (2 * L)) = π / L + 2 * k * (π / L) by field_simp; ring]
    ring
  rw [sum_congr rfl e, sum_sub_distrib, ← Finset.sum_div _ (fun k : ℕ =>
    cos (π / L + 2 * k * (π / L))), h0]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- `√(g_k g_{k+1}) = (cos(π/L) - cos(2(k+1)π/L))/L` for `k + 2 ≤ L`. -/
theorem sqrt_sineTrialWeight_mul {L k : ℕ} (hk : k + 2 ≤ L) :
    √(sineTrialWeight L k * sineTrialWeight L (k + 1)) =
      (cos (π / L) - cos (2 * ((k + 1 : ℕ) : ℝ) * (π / L))) / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have s1 := (sin_sineTrial_pos (show k < L by omega)).le
  have s2 := (sin_sineTrial_pos (show k + 1 < L by omega)).le
  have e : sineTrialWeight L k * sineTrialWeight L (k + 1) =
      (2 / L * (sin (π * (2 * k + 1) / (2 * L)) *
        sin (π * (2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * L)))) ^ 2 := by
    unfold sineTrialWeight; ring
  rw [e, sqrt_sq (by positivity), ← mul_assoc, show 2 / (L : ℝ) * sin (π * (2 * k + 1) / (2 * L))
    = (2 * sin (π * (2 * k + 1) / (2 * L))) / L by ring, div_mul_eq_mul_div, two_mul_sin_mul_sin]
  congr 1
  rw [← cos_neg]
  congr 2 <;> push_cast <;> field_simp <;> ring

/-- **Closed form of the overlap**: `Σ_{k=0}^{L-2} √(g_k g_{k+1}) = ((L-1) cos(π/L) + 1)/L`. -/
theorem sineTrialOverlap_eq {L : ℕ} (hL : 2 ≤ L) :
    sineTrialOverlap L = ((L - 1) * cos (π / L) + 1) / L := by
  have hLpos : (0 : ℝ) < L := by positivity
  have h0 := sum_cos_add_two_pi_div_eq_zero hL 0
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [sum_range_succ'] at h0
  simp only [zero_add, Nat.cast_zero, mul_zero] at h0
  unfold sineTrialOverlap
  rw [show n + 1 - 1 = n by omega,
    sum_congr rfl fun k hk => sqrt_sineTrialWeight_mul (by simp at hk; omega),
    ← sum_div, sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [show ∑ k ∈ range n, cos (2 * ((k + 1 : ℕ) : ℝ) * (π / ((n + 1 : ℕ) : ℝ))) = -1 by
    push_cast at h0 ⊢; rw [zero_mul, cos_zero] at h0; linarith]
  push_cast
  ring

/-- **Closed form of the defect**: `ε_g = (1 - 1/L)(1 - cos(π/L))`. -/
theorem sineTrialDefect_eq {L : ℕ} (hL : 2 ≤ L) :
    sineTrialDefect L = (1 - 1 / L) * (1 - cos (π / L)) := by
  have hLpos : (0 : ℝ) < L := by positivity
  rw [sineTrialDefect, sineTrialOverlap_eq hL]
  field_simp
  ring

theorem sineTrialDefect_nonneg {L : ℕ} (hL : 2 ≤ L) : 0 ≤ sineTrialDefect L := by
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  rw [sineTrialDefect_eq hL]
  have : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hLpos
  have := cos_le_one (π / L)
  exact mul_nonneg (by linarith) (by linarith)

/-- **Sharp defect bound**: `ε_g ≤ π²/(2L²)`, half of the printed `π²/L²`. -/
theorem sineTrialDefect_le {L : ℕ} (hL : 2 ≤ L) : sineTrialDefect L ≤ π ^ 2 / (2 * L ^ 2) := by
  have hLpos : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  rw [sineTrialDefect_eq hL]
  have hc := one_sub_sq_div_two_le_cos (x := π / L)
  have h1 : 0 ≤ 1 - 1 / (L : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hLpos
  have h2 : 1 - 1 / (L : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (L : ℝ) := by positivity
    linarith
  have h3 : 0 ≤ 1 - cos (π / L) := by linarith [cos_le_one (π / L)]
  calc (1 - 1 / (L : ℝ)) * (1 - cos (π / L)) ≤ 1 * (1 - cos (π / L)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ ≤ (π / L) ^ 2 / 2 := by linarith
    _ = π ^ 2 / (2 * L ^ 2) := by ring

/-- The printed bound `ε_g ≤ π²/L²` [YRC, Eq. `scaling-epsilon-g`]. -/
theorem sineTrialDefect_le_yrc {L : ℕ} (hL : 2 ≤ L) : sineTrialDefect L ≤ π ^ 2 / L ^ 2 := by
  refine (sineTrialDefect_le hL).trans ?_
  have : (0 : ℝ) < L := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg π, sq_nonneg (L : ℝ), mul_pos (pow_pos pi_pos 2) (pow_pos this 2)]

end NLQC.Math
