module

public import NLQC.Papers.BluhmComplexity.PauliToCDQS
public import NLQC.Core.CDQS.CDQSPolarization
public import NLQC.Core.CDQS.CDQSRampAmplification

@[expose] public section

/-!
# `thm:CDQSamplification` with polynomial overhead
-/

namespace NLQC.Papers.BluhmComplexity

open NLQC.Core

/-- **`thm:CDQSamplification` with overhead `k^p`**: as `CDQSAmplification`, with the cost
bounds `K k^p (·) + K k^p` in place of `K k (·) + K k`. -/
def CDQSAmplificationPow (p : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, ∀ (X Y : Type) (f : X → Y → Bool) (C : CDQS X Y (Fin 2)),
    C.Correct f 0.09 → C.Secure f 0.09 → ∀ k : ℕ, 1 ≤ k → ∃ C' : CDQS X Y (Fin k → Fin 2),
      C'.Correct f (2 ^ (-(a * k))) ∧ C'.Secure f (2 ^ (-(a * k))) ∧
      Real.logb 2 (Fintype.card C'.RA * Fintype.card C'.RB) ≤
        K * k ^ p * Real.logb 2 (Fintype.card C.RA * Fintype.card C.RB) + K * k ^ p ∧
      Real.logb 2 (Fintype.card C'.MA * Fintype.card C'.MB) ≤
        K * k ^ p * Real.logb 2 (Fintype.card C.MA * Fintype.card C.MB) + K * k ^ p

/-- The printed statement is the case `p = 1`. -/
theorem cdqsAmplificationPow_one_iff : CDQSAmplificationPow 1 ↔ CDQSAmplification := by
  simp only [CDQSAmplificationPow, CDQSAmplification, pow_one]

theorem logb_two_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hn)

/-- The instance count of `exists_amplified` is at most `15552 k⁴`. -/
theorem amplified_count_le {k : ℕ} (hk : 1 ≤ k) :
    216 * 6 ^ (Nat.log 2 k + 2) * (2 * k) ≤ 15552 * k ^ 4 := by
  have h1 : 6 ^ Nat.log 2 k ≤ k ^ 3 := by
    calc 6 ^ Nat.log 2 k ≤ 8 ^ Nat.log 2 k := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ Nat.log 2 k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ k ^ 3 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  rw [pow_add]
  nlinarith [h1]

/-- **`thm:CDQSamplification` with overhead `k⁴`** (proved): from a qubit CDQS with errors
`0.09` (half norm), for every `k ≥ 1` a `k`-qubit CDQS with errors `2^{-k}` using at most
`15552 k⁴` instances, so resource and message qubits `≤ 15552 k⁴ (·) + 15552 k⁴`. -/
theorem cdqsAmplificationPow_four : CDQSAmplificationPow 4 := by
  refine ⟨1, one_pos, 15552, fun X Y f C hc hs k hk => ?_⟩
  obtain ⟨hc', hs'⟩ := cdqs_to_cdqsPrime hc hs
  have e9 : (0.09 : ℝ) = 9 / 100 := by norm_num
  rw [e9] at hc' hs'
  obtain ⟨C', hC, hS, hR, hM⟩ := CDQS.exists_amplified hc' hs' hk
  have herr : (2 : ℝ) ^ (-(1 * (k : ℝ))) = (1 / 2) ^ k := by
    rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  set N := 216 * 6 ^ (Nat.log 2 k + 2) * (2 * k)
  have hN : (N : ℝ) ≤ 15552 * (k : ℝ) ^ 4 := by exact_mod_cast amplified_count_le hk
  have hk4 : (k : ℝ) ≤ 15552 * (k : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [pow_le_pow_right₀ this (show 1 ≤ 4 by norm_num)]
  refine ⟨C', by rw [herr]; exact hC, by rw [herr]; exact hS, ?_, ?_⟩
  · have e1 : (Fintype.card C'.RA : ℝ) * Fintype.card C'.RB = ((CDQS.resCard C' : ℕ) : ℝ) := by
      simp [CDQS.resCard]
    have e2 : (Fintype.card C.RA : ℝ) * Fintype.card C.RB = ((CDQS.resCard C : ℕ) : ℝ) := by
      simp [CDQS.resCard]
    rw [e1, e2, hR, Nat.cast_pow, Real.logb_pow]
    have h0 := logb_two_natCast_nonneg (CDQS.resCard C)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hN h0]
  · have e1 : (Fintype.card C'.MA : ℝ) * Fintype.card C'.MB = ((CDQS.msgCard C' : ℕ) : ℝ) := by
      simp [CDQS.msgCard]
    have e2 : (Fintype.card C.MA : ℝ) * Fintype.card C.MB = ((CDQS.msgCard C : ℕ) : ℝ) := by
      simp [CDQS.msgCard]
    rw [e1, e2, hM]
    have h0 := logb_two_natCast_nonneg (CDQS.msgCard C)
    push_cast
    rcases Nat.eq_zero_or_pos (CDQS.msgCard C) with hz | hp
    · have hN0 : N ≠ 0 := by positivity
      rw [hz]
      simp only [Nat.cast_zero, zero_pow hN0, mul_zero, Real.logb_zero]
      positivity
    · have hp' : (0 : ℝ) < CDQS.msgCard C := by exact_mod_cast hp
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      nlinarith [mul_le_mul_of_nonneg_right hN h0]

/-- **`thm:CDQSamplification` with linear overhead, from robust ramp codes**: constant-rate
binary robust ramp codes (`HasRobustRampCodes c q E`) give the printed statement
`CDQSAmplification` (errors `2^{-k}`, `a = 1`, `K = 2c · 6^{2q+E+4} + 1`). -/
theorem cdqsAmplification_of_hasRobustRampCodes {c q E : ℕ}
    (h : NLQC.Math.HasRobustRampCodes c q E) : CDQSAmplification := by
  set N := 6 ^ (3 + (2 * q + E + 1)) with hN
  refine ⟨1, one_pos, N * (2 * c) + 1, fun X Y f C hc hs k hk => ?_⟩
  obtain ⟨hc', hs'⟩ := cdqs_to_cdqsPrime hc hs
  have e9 : (0.09 : ℝ) = 9 / 100 := by norm_num
  rw [e9] at hc' hs'
  obtain ⟨C', m, hm, hC, hS, hR, hM⟩ := CDQS.exists_amplified_of_rampCodes hc' hs' h hk
  have herr : (2 : ℝ) ^ (-(1 * (k : ℝ))) = (1 / 2) ^ k := by
    rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hNm : ((N * m : ℕ) : ℝ) ≤ ((N * (2 * c) + 1 : ℕ) : ℝ) * k := by
    have h1 : N * m ≤ N * (c * (2 * k)) := Nat.mul_le_mul_left N hm
    have h2 : N * (c * (2 * k)) ≤ (N * (2 * c) + 1) * k := by nlinarith
    exact_mod_cast h1.trans h2
  have hk1 : (k : ℝ) ≤ ((N * (2 * c) + 1 : ℕ) : ℝ) * k := by
    have : (1 : ℝ) ≤ ((N * (2 * c) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  refine ⟨C', by rw [herr]; exact hC, by rw [herr]; exact hS, ?_, ?_⟩
  · have e1 : (Fintype.card C'.RA : ℝ) * Fintype.card C'.RB = ((CDQS.resCard C' : ℕ) : ℝ) := by
      simp [CDQS.resCard]
    have e2 : (Fintype.card C.RA : ℝ) * Fintype.card C.RB = ((CDQS.resCard C : ℕ) : ℝ) := by
      simp [CDQS.resCard]
    rw [e1, e2, hR, Nat.cast_pow, Real.logb_pow]
    have h0 := logb_two_natCast_nonneg (CDQS.resCard C)
    have hk0 : (0 : ℝ) ≤ ((N * (2 * c) + 1 : ℕ) : ℝ) * k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hNm h0]
  · have e1 : (Fintype.card C'.MA : ℝ) * Fintype.card C'.MB = ((CDQS.msgCard C' : ℕ) : ℝ) := by
      simp [CDQS.msgCard]
    have e2 : (Fintype.card C.MA : ℝ) * Fintype.card C.MB = ((CDQS.msgCard C : ℕ) : ℝ) := by
      simp [CDQS.msgCard]
    rw [e1, e2, hM]
    have h0 := logb_two_natCast_nonneg (CDQS.msgCard C)
    have hk0 : (0 : ℝ) ≤ ((N * (2 * c) + 1 : ℕ) : ℝ) * k := by positivity
    rcases Nat.eq_zero_or_pos (CDQS.msgCard C) with hz | hp
    · rw [hz]
      rcases Nat.eq_zero_or_pos (N * m) with hNm0 | hNm0
      · rw [hNm0, pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, Nat.cast_zero, Real.logb_zero, mul_zero, zero_add]
        linarith
      · rw [zero_pow hNm0.ne', mul_zero, Nat.cast_zero, Real.logb_zero, mul_zero, zero_add]
        exact hk0
    · have hp' : (0 : ℝ) < CDQS.msgCard C := by exact_mod_cast hp
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      nlinarith [mul_le_mul_of_nonneg_right hNm h0]

end NLQC.Papers.BluhmComplexity
