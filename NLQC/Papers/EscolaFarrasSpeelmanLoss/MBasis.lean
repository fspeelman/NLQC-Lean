module

public import NLQC.Core.Games.LossSixStateGame
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import NLQC.Math.BinEntropyFormula

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the `m`-basis lossy protocols `QPV^η_{m_θφ}`
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanLoss

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore NLQC.Core.LossMultiBasis
open scoped ComplexOrder

/-! ### The source's bases -/

/-- `θ(x) = arccos(2(⌊x/m_φ⌋ + 1)/m_θ - 1)`. -/
noncomputable def srcTheta (mθ mφ x : ℕ) : ℝ :=
  Real.arccos (2 / (mθ : ℝ) * (((x / mφ : ℕ) : ℝ) + 1) - 1)

/-- `φ(x) = π (x mod m_φ)/m_φ`. -/
noncomputable def srcPhi (mφ x : ℕ) : ℝ := Real.pi * ((x % mφ : ℕ) : ℝ) / (mφ : ℝ)

/-- **The Bloch vector of basis `x`**, `(sin θ cos φ, sin θ sin φ, cos θ)`
(`eq extention BB84 Bloch sphere`: `|0_x⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩`). -/
noncomputable def srcBloch (mθ mφ x : ℕ) : Fin 3 → ℝ :=
  ![Real.sin (srcTheta mθ mφ x) * Real.cos (srcPhi mφ x),
    Real.sin (srcTheta mθ mφ x) * Real.sin (srcPhi mφ x), Real.cos (srcTheta mθ mφ x)]

theorem blochNormSq_srcBloch (mθ mφ x : ℕ) : blochNormSq (srcBloch mθ mφ x) = 1 := by
  simp only [blochNormSq, srcBloch, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 := Real.sin_sq_add_cos_sq (srcTheta mθ mφ x)
  have h2 := Real.sin_sq_add_cos_sq (srcPhi mφ x)
  nlinarith [h1, h2]

/-- **`(3,2,2)` is the six-state configuration**: bases `X, Y, Z`. -/
theorem srcBloch_three_two_two (x : Fin 3) : srcBloch 2 2 x = sixStateBloch x := by
  fin_cases x
  · ext i
    fin_cases i <;> norm_num [srcBloch, srcTheta, srcPhi, sixStateBloch, Real.arccos_zero]
  · ext i
    fin_cases i <;> norm_num [srcBloch, srcTheta, srcPhi, sixStateBloch, Real.arccos_zero,
      mul_div_assoc]
  · ext i
    fin_cases i <;> norm_num [srcBloch, srcTheta, srcPhi, sixStateBloch, Real.arccos_one]

/-- The `(5,3,2)` Bloch vectors with `s = 2√2/3`. -/
noncomputable def bloch532 (x : Fin 5) : Fin 3 → ℝ :=
  ![![Real.sqrt 8 / 3, 0, -1 / 3], ![0, Real.sqrt 8 / 3, -1 / 3], ![Real.sqrt 8 / 3, 0, 1 / 3],
    ![0, Real.sqrt 8 / 3, 1 / 3], ![0, 0, 1]] x

theorem sin_arccos_third : Real.sin (Real.arccos (1 / 3)) = Real.sqrt 8 / 3 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (1 / 3) ^ 2 = 8 / 9 by norm_num, Real.sqrt_div' _
    (by norm_num : (0 : ℝ) ≤ 9), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem sin_arccos_neg_third : Real.sin (Real.arccos (-(1 / 3))) = Real.sqrt 8 / 3 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (-(1 / 3)) ^ 2 = 8 / 9 by norm_num, Real.sqrt_div' _
    (by norm_num : (0 : ℝ) ≤ 9), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The `(5,3,2)` configuration.** -/
theorem srcBloch_five_three_two (x : Fin 5) : srcBloch 3 2 x = bloch532 x := by
  have hc1 : Real.cos (Real.arccos (1 / 3)) = 1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hc2 : Real.cos (Real.arccos (-(1 / 3))) = -(1 / 3) :=
    Real.cos_arccos (by norm_num) (by norm_num)
  fin_cases x <;> ext i <;> fin_cases i <;>
    norm_num [srcBloch, srcTheta, srcPhi, bloch532, mul_div_assoc] <;>
    norm_num [show (2 : ℝ) / 3 - 1 = -1 / 3 by norm_num, show (2 : ℝ) / 3 * 2 - 1 = 1 / 3 by
      norm_num, sin_arccos_third, sin_arccos_neg_third, hc1, hc2]

theorem sqrt_eight_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)

/-- **Overlaps of the `(5,3,2)` bases**: `|r_x · r_y| ≤ 7/9` for `x ≠ y`. -/
theorem abs_blochDot_bloch532_le {x y : Fin 5} (h : x ≠ y) :
    |blochDot (bloch532 x) (bloch532 y)| ≤ 7 / 9 := by
  have h8 := sqrt_eight_sq
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl h
    | (norm_num [blochDot, bloch532, abs_le]; done)
    | (norm_num [blochDot, bloch532, abs_le]; constructor <;> nlinarith [h8])

theorem blochNormSq_bloch532 (x : Fin 5) : blochNormSq (bloch532 x) = 1 := by
  rw [← srcBloch_five_three_two, blochNormSq_srcBloch]

/-- The overlap constant of `(5,3,2)`: `c = √8/3 = 2√2/3`, `2c² = 16/9 = 1 + 7/9`. -/
theorem bloch532_pair (x y : Fin 5) (h : x ≠ y) (a b : Fin 2) :
    (((1 + Real.sqrt 8 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (blochBasis (bloch532 x) a + blochBasis (bloch532 y) b)).PosSemidef := by
  refine blochBasis_pair (blochNormSq_bloch532 x) (blochNormSq_bloch532 y) (by positivity) ?_ a b
  have := abs_blochDot_bloch532_le h
  have h8 := sqrt_eight_sq
  nlinarith

theorem sqrt_eight_div_three_lt_one : Real.sqrt 8 / 3 < 1 := by
  rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ### `p_ans ≤ 1/m` at `p_err = 0` -/

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
  [DecidableEq X] [Nonempty X] {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}

/-- **"`p_ans ≤ 1/m` for `p_err = 0`"** (numerical in the source, for several `m`): for at most
four bases with overlap `c < 1` (any qubit effects with `E x a + E y b ≤ (1 + c) · 1`), if the
attackers are never Wrong and never answer differently, their mean response rate is at most
`1/m`. -/
theorem pans_le_inv_m_of_perr_zero (hX : Fintype.card X ≤ 4)
    (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hE : ∀ x a, IsEffect (E x a)) {c : ℝ}
    (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (hW : ∀ x, lossAnswered (P x) (Q x) ρ = corr (E x) (P x) (Q x) ρ)
    (hM : ∀ x, lossMismatch (P x) (Q x) ρ = 0) :
    (∑ x, lossAnswered (P x) (Q x) ρ) / Fintype.card X ≤ 1 / Fintype.card X :=
  div_le_div_of_nonneg_right (sum_answered_le_one_of_noError E hE hc1 hpair P Q hρ hρ1
    (isBesselStrategy_of_card_le_four hX P Q hρ hρ1) hW hM) (Nat.cast_nonneg _)

/-- The same for any number of bases, under the Bessel inequality. -/
theorem pans_le_inv_m_of_perr_zero_of_bessel (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (hB : IsBesselStrategy P Q ρ)
    (hW : ∀ x, lossAnswered (P x) (Q x) ρ = corr (E x) (P x) (Q x) ρ)
    (hM : ∀ x, lossMismatch (P x) (Q x) ρ = 0) :
    (∑ x, lossAnswered (P x) (Q x) ρ) / Fintype.card X ≤ 1 / Fintype.card X :=
  div_le_div_of_nonneg_right (sum_answered_le_one_of_noError E hE hc1 hpair P Q hρ hρ1 hB hW hM)
    (Nat.cast_nonneg _)

/-! ### Security exactly for `η > 1/m` -/

/-- **Informal theorem, `η > 1/m`** (at most four bases with overlap `c < 1`): at response rate
at most `η > 1/m`, the mean Correct probability is `< η`. -/
theorem eta_gt_inv_m_secure (hX : Fintype.card X ≤ 4) (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) {η : ℝ} (hη : 1 / (Fintype.card X : ℝ) < η)
    (hb : 1 - η ≤ (∑ x, lossBoth (P x) (Q x) ρ) / Fintype.card X) :
    (∑ x, corr (E x) (P x) (Q x) ρ) / Fintype.card X < η := by
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [div_lt_iff₀ hm]
  rw [le_div_iff₀ hm] at hb
  rw [div_lt_iff₀ hm] at hη
  have := sum_corr_lt_of_inv_lt E hE hc1 hpair P Q hρ hρ1
    (isBesselStrategy_of_card_le_four hX P Q hρ hρ1) (η := η) (by linarith) (by linarith)
  linarith

/-- **The threshold is attained**: for Bloch bases, the guessing attack (prepare the `0`-state of
basis `x₀`, answer in `x₀`, abstain otherwise, mixed with abstention) has response rate exactly
`η` and mean Correct probability exactly `η`, with no Wrong answers and no mismatches. -/
theorem eta_le_inv_m_attack (r : X → Fin 3 → ℝ) (hr : ∀ x, blochNormSq (r x) = 1) (x₀ : X)
    (η : ℝ) :
    let ρ := flagState (guessWeights ((Fintype.card X : ℝ) * η))
      fun _ => blochEffect (r x₀)
    (∑ x, corr (blochBasis (r x)) (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
        ρ) / Fintype.card X = η ∧
    1 - (∑ x, lossBoth (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x)) ρ) /
        Fintype.card X = η ∧
    (∀ x, lossAnswered (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x)) ρ =
      corr (blochBasis (r x)) (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x)) ρ) ∧
    (∀ x, lossMismatch (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x)) ρ = 0) := by
  intro ρ
  have hm : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hτE : (trace (blochBasis (r x₀) 0 * blochEffect (r x₀))).re = 1 := by
    rw [re_trace_blochBasis_mul, blochDot_self, hr]
    simp [basisSign]
  obtain ⟨h1, h2, h3, h4⟩ := guessAttack_spec (fun x => blochBasis (r x)) x₀
    (trace_blochEffect (r x₀)) hτE η
  refine ⟨?_, ?_, h3, h4⟩
  · rw [h1]
    field_simp
  · rw [h2]
    field_simp
    ring

/-- **`(3,2,2)`: security exactly for `η > 1/3`** (the bases of the source). -/
theorem three_two_two_secure (P : Fin 3 → FinitePOVM A Answer) (Q : Fin 3 → FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ} (hη : 1 / 3 < η)
    (hb : 3 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    (∑ x : Fin 3, corr (blochBasis (srcBloch 2 2 x)) (P x) (Q x) ρ) / 3 < η := by
  have h := sixState_sum_corr_lt P Q hρ hρ1 hη hb
  simp only [sixState, ← srcBloch_three_two_two] at h
  linarith

/-- **`(5,3,2)`: security exactly for `η > 1/5`, under the Bessel inequality** (which holds for
five bases: `NLQC.Papers.EscolaFarrasSpeelmanLoss.five_three_two_secure`). -/
theorem five_three_two_secure_of_bessel (P : Fin 5 → FinitePOVM A Answer)
    (Q : Fin 5 → FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hB : IsBesselStrategy P Q ρ) {η : ℝ} (hη : 1 / 5 < η)
    (hb : 5 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    (∑ x : Fin 5, corr (blochBasis (srcBloch 3 2 x)) (P x) (Q x) ρ) / 5 < η := by
  have h := sum_corr_lt_of_inv_lt (fun x => blochBasis (bloch532 x))
    (fun x a => isEffect_blochBasis (blochNormSq_bloch532 x).le a) sqrt_eight_div_three_lt_one
    bloch532_pair P Q hρ hρ1 hB (η := η) (by simp; linarith) (by simpa using hb)
  simp only [Fintype.card_fin] at h
  simp only [srcBloch_five_three_two]
  push_cast at h
  linarith

/-! ### The threshold `η_{(3,2,2)}` with `Δ = 0.009` -/

theorem inv_sqrt_two_bounds : (7071 / 10000 : ℝ) ≤ (Real.sqrt 2)⁻¹ ∧
    (Real.sqrt 2)⁻¹ ≤ 7072 / 10000 := by
  constructor
  · rw [le_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_le_left (by norm_num)]
    norm_num
  · rw [inv_le_comm₀ (by positivity) (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num

/-- **Certified part of `η_{(3,2,2)}`**: for `η ≥ 2/5`, at response rate at most `η`, the
normalized score `mean C / η` is at most `1 - Δ`, `Δ = 0.009` (the paper's `w(η) + Δ ≤ 1`). -/
theorem three_two_two_w_add_Delta_le_one (P : Fin 3 → FinitePOVM A Answer)
    (Q : Fin 3 → FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hη : 2 / 5 ≤ η) (hb : 3 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    (∑ x : Fin 3, corr (blochBasis (srcBloch 2 2 x)) (P x) (Q x) ρ) / 3 ≤ (1 - 9 / 1000) * η := by
  have h := sixState_sum_corr_le_of_both P Q hρ hρ1 hb
  simp only [sixState, ← srcBloch_three_two_two] at h
  obtain ⟨hc1, hc2⟩ := inv_sqrt_two_bounds
  rw [le_div_iff₀ (by linarith)] at h
  nlinarith

/-- **The certificate cannot reach `0.34`**: the product attack at response rate `η = 0.34`
(`sixStateAttack_middle`) has `mean C > (1 - Δ) η`. Hence the source's `η_{(3,2,2)} = 0.36`
lies in the bracket `(0.34, 0.40]`. -/
theorem three_two_two_attack_at_034 :
    (1 - 9 / 1000) * (17 / 50 : ℝ) <
      (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x))
        (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![0, 3 * (17 / 50) - 1, 2 - 3 * (17 / 50), 0])) / 3 ∧
    ∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![0, 3 * (17 / 50) - 1, 2 - 3 * (17 / 50), 0]) = 3 * (1 - 17 / 50) := by
  obtain ⟨h1, h2⟩ := sixStateAttack_middle (17 / 50)
  refine ⟨?_, h2⟩
  rw [h1]
  obtain ⟨hc1, _⟩ := inv_sqrt_two_bounds
  nlinarith

/-! ### `lemma holds on less than beta`: the printed union bound -/

/-- **The printed count fails for `(m, β) = (3, 0.15)`.** The per-pair exponent (in nats) of the
printed estimate `m^{-N}(m-1)^{(1+β)N}2^{h(β)N}`, `h(β) + (1 + β) ln(m - 1) - ln m`, is
**positive**, so the bound exceeds `1`. -/
theorem holds_on_less_than_beta_exponent_pos_three :
    0 < Real.binEntropy (3 / 20) + (1 + 3 / 20) * Real.log 2 - Real.log 3 := by
  have key : Real.log ((20 / 3) ^ 3 * (20 / 17) ^ 17 * 2 ^ 23 / 3 ^ 20 : ℝ) =
      20 * (Real.binEntropy (3 / 20) + (1 + 3 / 20) * Real.log 2 - Real.log 3) := by
    rw [NLQC.Math.binEntropy_eq_mul_log_inv, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hpos : 0 < Real.log ((20 / 3) ^ 3 * (20 / 17) ^ 17 * 2 ^ 23 / 3 ^ 20 : ℝ) :=
    Real.log_pos (by norm_num)
  linarith

/-- **The printed count fails for `(m, β) = (5, 0.13)`**: `h(β) + (1 + β) ln 4 - ln 5 > 0`. -/
theorem holds_on_less_than_beta_exponent_pos_five :
    0 < Real.binEntropy (13 / 100) + (1 + 13 / 100) * Real.log 4 - Real.log 5 := by
  have key : Real.log ((100 / 13) ^ 13 * (100 / 87) ^ 87 * 4 ^ 113 / 5 ^ 100 : ℝ) =
      100 * (Real.binEntropy (13 / 100) + (1 + 13 / 100) * Real.log 4 - Real.log 5) := by
    rw [NLQC.Math.binEntropy_eq_mul_log_inv, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hpos : 0 < Real.log ((100 / 13) ^ 13 * (100 / 87) ^ 87 * 4 ^ 113 / 5 ^ 100 : ℝ) :=
    Real.log_pos (by norm_num)
  linarith

end NLQC.Papers.EscolaFarrasSpeelmanLoss
