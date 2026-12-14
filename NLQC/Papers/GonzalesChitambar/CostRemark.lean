module

public import NLQC.Papers.GonzalesChitambar.TheoremOneU2

@[expose] public section

/-!
# Gonzales–Chitambar: the cost of Theorem 1 as a function of the error
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC.Core

/-- **Erratum (constant)**: with `ε = 1/2`, every `N` with `2(1 − (1 − 2^{-N})³) ≤ ε` has
`8N + 1 > 8 log₂(1/ε) + 22`. -/
theorem gcCostRemark_counterexample (N : ℕ)
    (hN : 2 * (1 - (1 - (2 : ℝ)⁻¹ ^ N) ^ 3) ≤ 1 / 2) :
    8 * Real.logb 2 (1 / (1 / 2)) + 22 < 8 * N + 1 := by
  have h4 : 4 ≤ N := by
    by_contra h
    push Not at h
    have hle : (1 : ℝ) / 8 ≤ (2 : ℝ)⁻¹ ^ N := by
      calc (1 : ℝ) / 8 = (2 : ℝ)⁻¹ ^ 3 := by norm_num
        _ ≤ (2 : ℝ)⁻¹ ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ N := by
      have : (2 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h2 : (1 - (2 : ℝ)⁻¹ ^ N) ^ 3 ≤ (7 / 8) ^ 3 :=
      pow_le_pow_left₀ h1 (by linarith) 3
    nlinarith
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  have : (4 : ℝ) ≤ N := by exact_mod_cast h4
  linarith

theorem logb_two_six_le : Real.logb 2 6 ≤ 21 / 8 := by
  have h : Real.logb 2 ((6 : ℝ) ^ 8) ≤ Real.logb 2 ((2 : ℝ) ^ 21) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

/-- **The corrected cost**: full diamond error `ε ∈ (0, 2]` with at most
`8 log₂(1/ε) + 30` ebits (`N = ⌈log₂(6/ε)⌉` rounds). -/
theorem gcCostRemark_corrected {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * (1 - (1 - (2 : ℝ)⁻¹ ^ N) ^ 3) ≤ ε ∧
      (8 * N + 1 : ℝ) ≤ 8 * Real.logb 2 (1 / ε) + 30 := by
  set N := ⌈Real.logb 2 (6 / ε)⌉₊
  have hlog : 1 < Real.logb 2 (6 / ε) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one,
      lt_div_iff₀ hε]
    linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := hlog.trans_le (Nat.le_ceil _)
    exact_mod_cast this.le
  have hpow : 6 / ε ≤ (2 : ℝ) ^ N := by
    have h := Nat.le_ceil (Real.logb 2 (6 / ε))
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)] at h
    exact h.trans (by rw [Real.rpow_natCast])
  have hx : (2 : ℝ)⁻¹ ^ N ≤ ε / 6 := by
    rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact hpow
  have hx0 : 0 ≤ (2 : ℝ)⁻¹ ^ N := by positivity
  have hx1 : (2 : ℝ)⁻¹ ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨N, hN1, ?_, ?_⟩
  · nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0,
      mul_nonneg (mul_nonneg hx0 hx0) (by linarith : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ N)]
  · have hc : (N : ℝ) < Real.logb 2 (6 / ε) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hsplit : Real.logb 2 (6 / ε) = Real.logb 2 6 + Real.logb 2 (1 / ε) := by
      rw [← Real.logb_mul (by norm_num) (by positivity), mul_one_div]
    have := logb_two_six_le
    linarith

/-- **[GC, Theorem 1] in terms of the error**: every two-qubit unitary has, for every full
diamond error `ε ∈ (0, 2]` (normalized error `ε/2`), an LOSCC protocol with at most
`8 log₂(1/ε) + 30` Bell pairs (Schmidt rank `2^{8N+1}`, `8N + 1 ≤ 8 log₂(1/ε) + 30`). -/
theorem twoQubitBound_error {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2) :
    ∃ N : ℕ, (8 * N + 1 : ℝ) ≤ 8 * Real.logb 2 (1 / ε) + 30 ∧
      HasApproxLOSCC U (2 ^ (8 * N + 1)) (ε / 2) := by
  obtain ⟨N, hN1, herr, hcost⟩ := gcCostRemark_corrected hε hε2
  exact ⟨N, hcost, (twoQubitBound_U2 U hU N hN1).mono (by linarith)⟩

end NLQC.Papers.GonzalesChitambar
