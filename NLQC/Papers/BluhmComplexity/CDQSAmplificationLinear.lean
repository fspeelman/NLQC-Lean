module

public import NLQC.Papers.BluhmComplexity.CDQSAmplification
public import NLQC.Core.CDQS.CDQSRampAmplificationUnconditional

@[expose] public section

/-!
# `thm:CDQSamplification` with linear overhead (unconditional)
-/

namespace NLQC.Papers.BluhmComplexity

open NLQC.Core

/-- **`thm:CDQSamplification` with linear overhead** (proved): from a qubit CDQS with errors
`0.09` (half norm), for every `k ≥ 1` a `k`-qubit CDQS with errors `2^{-k}`, with
`K = 32 · 6^70 + 1`. -/
theorem cdqsAmplification : CDQSAmplification :=
  cdqsAmplification_of_hasRobustRampCodes NLQC.Math.hasRobustRampCodes_sixteen

/-- **`thm:CDQSamplification` in the full-norm convention of `def:CDQS`**: the hypothesis
"errors `0.09`" is `diamondError ≤ 0.09 / 2` and the conclusion "errors `2^{-ak}`" is
`diamondError ≤ 2^{-ak} / 2` (`NLQC.Core.fullDiamondError_le_iff`); the cost bounds are those of
`CDQSAmplification`. -/
def CDQSAmplificationFullNorm : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ K : ℕ, ∀ (X Y : Type) (f : X → Y → Bool) (C : CDQS X Y (Fin 2)),
    C.Correct f (0.09 / 2) → C.Secure f (0.09 / 2) → ∀ k : ℕ, 1 ≤ k →
      ∃ C' : CDQS X Y (Fin k → Fin 2),
      C'.Correct f (2 ^ (-(a * k)) / 2) ∧ C'.Secure f (2 ^ (-(a * k)) / 2) ∧
      Real.logb 2 (Fintype.card C'.RA * Fintype.card C'.RB) ≤
        K * k * Real.logb 2 (Fintype.card C.RA * Fintype.card C.RB) + K * k ∧
      Real.logb 2 (Fintype.card C'.MA * Fintype.card C'.MB) ≤
        K * k * Real.logb 2 (Fintype.card C.MA * Fintype.card C.MB) + K * k

/-- The cost bounds of `CDQSAmplification` from product registers: if `C'` uses `n ≤ K k`
copies of the resource and message registers of `C` (plus `k` message qubits), then
`log₂` of its register dimensions is at most `K k log₂(·) + K k`. -/
theorem logb_card_le_of_card_eq {X Y Q : Type} [Fintype Q] [DecidableEq Q]
    {C : CDQS X Y (Fin 2)} {C' : CDQS X Y Q} {k K n : ℕ} (hn : n ≤ K * k) (hk : k ≤ K * k)
    (hR : CDQS.resCard C' = CDQS.resCard C ^ n)
    (hM : CDQS.msgCard C' = 2 ^ k * CDQS.msgCard C ^ n) :
    Real.logb 2 (Fintype.card C'.RA * Fintype.card C'.RB) ≤
        K * k * Real.logb 2 (Fintype.card C.RA * Fintype.card C.RB) + K * k ∧
      Real.logb 2 (Fintype.card C'.MA * Fintype.card C'.MB) ≤
        K * k * Real.logb 2 (Fintype.card C.MA * Fintype.card C.MB) + K * k := by
  have hn' : (n : ℝ) ≤ (K : ℝ) * k := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ (K : ℝ) * k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (K : ℝ) * k := by positivity
  constructor
  · have e1 : (Fintype.card C'.RA : ℝ) * Fintype.card C'.RB = ((CDQS.resCard C' : ℕ) : ℝ) := by
      simp [CDQS.resCard]
    have e2 : (Fintype.card C.RA : ℝ) * Fintype.card C.RB = ((CDQS.resCard C : ℕ) : ℝ) := by
      simp [CDQS.resCard]
    rw [e1, e2, hR, Nat.cast_pow, Real.logb_pow]
    have h0 := logb_two_natCast_nonneg (CDQS.resCard C)
    nlinarith [mul_le_mul_of_nonneg_right hn' h0]
  · have e1 : (Fintype.card C'.MA : ℝ) * Fintype.card C'.MB = ((CDQS.msgCard C' : ℕ) : ℝ) := by
      simp [CDQS.msgCard]
    have e2 : (Fintype.card C.MA : ℝ) * Fintype.card C.MB = ((CDQS.msgCard C : ℕ) : ℝ) := by
      simp [CDQS.msgCard]
    rw [e1, e2, hM]
    have h0 := logb_two_natCast_nonneg (CDQS.msgCard C)
    rcases Nat.eq_zero_or_pos (CDQS.msgCard C) with hz | hp
    · rw [hz]
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · rw [hn0, pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, Nat.cast_zero, Real.logb_zero, mul_zero, zero_add]
        linarith
      · rw [zero_pow hn0.ne', mul_zero, Nat.cast_zero, Real.logb_zero, mul_zero, zero_add]
        exact hk0
    · have hp' : (0 : ℝ) < CDQS.msgCard C := by exact_mod_cast hp
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      nlinarith [mul_le_mul_of_nonneg_right hn' h0]

/-- **`thm:CDQSamplification` in the full-norm convention** (proved): from a qubit CDQS with
full-norm errors `0.09`, for every `k ≥ 1` a `k`-qubit CDQS with full-norm errors `2^{-k}`, with
`K = 32 · 6^70 + 1`. -/
theorem cdqsAmplificationFullNorm : CDQSAmplificationFullNorm := by
  refine ⟨1, one_pos, 6 ^ 70 * 32 + 1, fun X Y f C hc hs k hk => ?_⟩
  have h9 : (0.09 / 2 : ℝ) ≤ 9 / 100 := by norm_num
  obtain ⟨hc', hs'⟩ := cdqs_to_cdqsPrime (hc.mono' h9) (hs.mono' h9)
  obtain ⟨C', m, hm, hC, hS, hR, hM⟩ := CDQS.exists_amplified_linear hc' hs' hk
  have herr : ((1 : ℝ) / 2) ^ (2 * k) ≤ (2 : ℝ) ^ (-(1 * (k : ℝ))) / 2 := by
    have h2 : (2 : ℝ) ^ (-(1 * (k : ℝ))) = (1 / 2) ^ k := by
      rw [one_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have h1 : ((1 : ℝ) / 2) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    rw [h2, two_mul, pow_add]
    nlinarith
  have hn : 6 ^ 70 * m ≤ (6 ^ 70 * 32 + 1) * k := by
    calc 6 ^ 70 * m ≤ 6 ^ 70 * (32 * k) := Nat.mul_le_mul_left _ hm
      _ ≤ (6 ^ 70 * 32 + 1) * k := by
        rw [add_mul, one_mul, mul_assoc]
        exact Nat.le_add_right _ _
  have hk' : k ≤ (6 ^ 70 * 32 + 1) * k := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨hRb, hMb⟩ := logb_card_le_of_card_eq hn hk' hR hM
  exact ⟨C', hC.mono' herr, hS.mono' herr, hRb, hMb⟩

end NLQC.Papers.BluhmComplexity
