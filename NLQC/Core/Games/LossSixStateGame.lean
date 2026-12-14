module

public import NLQC.Core.Games.LossMultiBasisGame

@[expose] public section

/-!
# The lossy six-state monogamy game (three bases `X, Y, Z`)
-/

namespace NLQC.Core.LossMultiBasis

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-- The Bloch vectors `e₀, e₁, e₂` of the bases `X, Y, Z`. -/
def sixStateBloch (x : Fin 3) : Fin 3 → ℝ := Pi.single x 1

theorem blochNormSq_sixStateBloch (x : Fin 3) : blochNormSq (sixStateBloch x) = 1 := by
  fin_cases x <;> simp [blochNormSq, sixStateBloch]

theorem blochDot_sixStateBloch {x y : Fin 3} (h : x ≠ y) :
    blochDot (sixStateBloch x) (sixStateBloch y) = 0 := by
  fin_cases x <;> fin_cases y <;> simp_all [blochDot, sixStateBloch]

/-- **The six-state referee effects** `(1 ± e_x · σ)/2`. -/
noncomputable def sixState (x : Fin 3) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  blochBasis (sixStateBloch x)

theorem isEffect_sixState (x : Fin 3) (a : Fin 2) : IsEffect (sixState x a) :=
  isEffect_blochBasis (blochNormSq_sixStateBloch x).le a

theorem inv_sqrt_two_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sixState_pair (x y : Fin 3) (h : x ≠ y) (a b : Fin 2) :
    (((1 + (Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (sixState x a + sixState y b)).PosSemidef := by
  refine blochBasis_pair (blochNormSq_sixStateBloch x) (blochNormSq_sixStateBloch y)
    (by positivity) ?_ a b
  rw [blochDot_sixStateBloch h, abs_zero, inv_sqrt_two_sq]
  norm_num

theorem inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < 1 := by
  rw [inv_lt_one₀ (by positivity), Real.lt_sqrt (by norm_num)]
  norm_num

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}

/-- **The six-state certificate**: `(5 - 1/√2) Σ_x Pr_x[C] + 4 Σ_x Pr_x[⊥] ≤ 13 - 1/√2`. -/
theorem sixState_certificate (P : Fin 3 → FinitePOVM A Answer) (Q : Fin 3 → FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (5 - (Real.sqrt 2)⁻¹) * ∑ x, corr (sixState x) (P x) (Q x) ρ +
        4 * ∑ x, lossBoth (P x) (Q x) ρ ≤ 13 - (Real.sqrt 2)⁻¹ := by
  have h := sum_corr_le sixState isEffect_sixState inv_sqrt_two_lt_one.le sixState_pair P Q hρ
    hρ1 (isBesselStrategy_of_card_le_four (by simp) P Q hρ hρ1)
  simp only [Fintype.card_fin] at h
  norm_num at h
  linarith

/-- **Response rate at most `η`**: `Σ_x Pr_x[C] ≤ (1 - 1/√2 + 12 η)/(5 - 1/√2)`. -/
theorem sixState_sum_corr_le_of_both (P : Fin 3 → FinitePOVM A Answer)
    (Q : Fin 3 → FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hb : 3 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ ≤
      (1 - (Real.sqrt 2)⁻¹ + 12 * η) / (5 - (Real.sqrt 2)⁻¹) := by
  have h := sixState_certificate P Q hρ hρ1
  have hc := inv_sqrt_two_lt_one
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Exact loss threshold `1/3`** for the six-state game: at response rate at most `η > 1/3`
the mean Correct probability is strictly below `η`. -/
theorem sixState_sum_corr_lt (P : Fin 3 → FinitePOVM A Answer) (Q : Fin 3 → FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ} (hη : 1 / 3 < η)
    (hb : 3 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ < 3 * η := by
  have h := sixState_sum_corr_le_of_both P Q hρ hρ1 hb
  have hc := inv_sqrt_two_lt_one
  have hc0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  refine h.trans_lt ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **Zero error ⇒ response rate at most `1/3`** (six-state game). -/
theorem sixState_sum_answered_le_one (P : Fin 3 → FinitePOVM A Answer)
    (Q : Fin 3 → FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hW : ∀ x, lossAnswered (P x) (Q x) ρ = corr (sixState x) (P x) (Q x) ρ)
    (hM : ∀ x, lossMismatch (P x) (Q x) ρ = 0) :
    ∑ x, lossAnswered (P x) (Q x) ρ ≤ 1 :=
  sum_answered_le_one_of_noError sixState isEffect_sixState inv_sqrt_two_lt_one sixState_pair P Q
    hρ hρ1 (isBesselStrategy_of_card_le_four (by simp) P Q hρ hρ1) hW hM

/-- **Pair averaging** for the six-state game: at response rate at most `η`,
`Σ_x Pr_x[C] ≤ 3((1 - 1/√2)/2 + η/√2)`; at `η = 1` this is `3β`. -/
theorem sixState_sum_corr_le_pairs (P : Fin 3 → FinitePOVM A Answer)
    (Q : Fin 3 → FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hb : 3 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ ≤
      3 * ((1 - (Real.sqrt 2)⁻¹) / 2 + (Real.sqrt 2)⁻¹ * η) := by
  have hc := inv_sqrt_two_lt_one
  have hc0 : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have h := sum_lossScore_le_pairs sixState isEffect_sixState hc0.le sixState_pair le_rfl le_rfl
    (by linarith) (by simp) P Q hρ hρ1 (V := 1 + (Real.sqrt 2)⁻¹)
  simp only [Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  push_cast at h
  nlinarith

/-! ### The matching product attacks -/

/-- `(1,1,1)/√3`. -/
noncomputable def diagBloch : Fin 3 → ℝ := ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]

/-- `(1,1,0)/√2`. -/
noncomputable def xyBloch : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]

/-- The referee's states of the four flags: `(1,1,1)/√3`, `(1,1,0)/√2`, `e₀`, `e₀`. -/
noncomputable def sixStateFlagRef : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![blochEffect diagBloch, blochEffect xyBloch, blochEffect (sixStateBloch 0),
    blochEffect (sixStateBloch 0)]

/-- The answers in basis `x`: flag `0` always answers `0`; flag `1` answers `0` in `X, Y` and
`⊥` in `Z`; flag `2` answers `0` in `X` only; flag `3` abstains. -/
def sixStateFlagAnswer (x : Fin 3) : Fin 4 → Answer :=
  ![some 0, if x = 2 then none else some 0, if x = 0 then some 0 else none, none]

/-- **The six-state flag attack** with weights `w`. -/
noncomputable def sixStateAttack (w : Fin 4 → ℝ) :
    Matrix ((Fin 4 × Fin 4) × Fin 2) ((Fin 4 × Fin 4) × Fin 2) ℂ :=
  flagState w sixStateFlagRef

theorem inv_sqrt_three_sq : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem trace_sixStateFlagRef (k : Fin 4) : (trace (sixStateFlagRef k)).re = 1 := by
  fin_cases k <;> simp [sixStateFlagRef, trace_blochEffect]

theorem sixStateAttack_corr (w : Fin 4 → ℝ) (x : Fin 3) :
    corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) =
      w 0 * ((1 + (Real.sqrt 3)⁻¹) / 2) +
        (if x = 2 then 0 else w 1 * ((1 + (Real.sqrt 2)⁻¹) / 2)) +
        (if x = 0 then w 2 else 0) := by
  rw [sixStateAttack, corr_flag]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, sixState]
  fin_cases x <;>
    simp [sixStateFlagAnswer, sixStateFlagRef, re_trace_blochBasis_mul, basisSign, blochDot,
      sixStateBloch, diagBloch, xyBloch]

theorem sixStateAttack_both (w : Fin 4 → ℝ) (x : Fin 3) :
    lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) =
      (if x = 2 then w 1 else 0) + (if x = 0 then 0 else w 2) + w 3 := by
  rw [sixStateAttack, lossBoth_flagAttack]
  simp only [Fin.sum_univ_four, trace_sixStateFlagRef]
  fin_cases x <;> simp [sixStateFlagAnswer]

theorem sixStateAttack_mismatch (w : Fin 4 → ℝ) (x : Fin 3) :
    lossMismatch (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
      (sixStateAttack w) = 0 :=
  lossMismatch_flagAttack _ _ _

theorem posSemidef_sixStateAttack {w : Fin 4 → ℝ} (hw : ∀ k, 0 ≤ w k) :
    (sixStateAttack w).PosSemidef := by
  refine posSemidef_flagState hw fun k => ?_
  have hd : blochNormSq diagBloch = 1 := by
    simp only [blochNormSq, diagBloch]
    norm_num
  have hxy : blochNormSq xyBloch = 1 := by
    simp only [blochNormSq, xyBloch]
    norm_num
  fin_cases k
  · exact posSemidef_blochEffect hd.le
  · exact posSemidef_blochEffect hxy.le
  · exact posSemidef_blochEffect (blochNormSq_sixStateBloch 0).le
  · exact posSemidef_blochEffect (blochNormSq_sixStateBloch 0).le

theorem trace_sixStateAttack (w : Fin 4 → ℝ) :
    trace (sixStateAttack w) = ∑ k, (w k : ℂ) := by
  rw [sixStateAttack, trace_flagState]
  refine Finset.sum_congr rfl fun k _ => ?_
  fin_cases k <;> simp [sixStateFlagRef, trace_blochEffect]

/-- **Sum of Correct** for the flag attack: `3 w₀ (1 + 1/√3)/2 + 2 w₁ (1 + 1/√2)/2 + w₂`. -/
theorem sixStateAttack_sum_corr (w : Fin 4 → ℝ) :
    ∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) =
      3 * w 0 * ((1 + (Real.sqrt 3)⁻¹) / 2) + 2 * w 1 * ((1 + (Real.sqrt 2)⁻¹) / 2) + w 2 := by
  simp only [sixStateAttack_corr, Fin.sum_univ_three]
  simp
  ring

/-- **Sum of `⊥`** for the flag attack: `w₁ + 2 w₂ + 3 w₃`. -/
theorem sixStateAttack_sum_both (w : Fin 4 → ℝ) :
    ∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) = w 1 + 2 * w 2 + 3 * w 3 := by
  simp only [sixStateAttack_both, Fin.sum_univ_three]
  simp
  ring

/-- **The no-loss bracket** (`η = 1`): every state and all POVMs have mean Correct probability
at most `(1 + 1/√2)/2`, and the product state `(1,1,1)/√3` (flag weights `(1, 0, 0, 0)`) is Correct
with mean probability `(1 + 1/√3)/2` and never answers `⊥`. -/
theorem sixState_noLoss_bracket :
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (P : Fin 3 → FinitePOVM A Answer) (Q : Fin 3 → FinitePOVM B Answer)
      (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ), ρ.PosSemidef → trace ρ = 1 →
      (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 ≤ (1 + (Real.sqrt 2)⁻¹) / 2) ∧
    (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![1, 0, 0, 0])) / 3 = (1 + (Real.sqrt 3)⁻¹) / 2 ∧
    ∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![1, 0, 0, 0]) = 0 := by
  refine ⟨fun P Q ρ hρ hρ1 => ?_, ?_, ?_⟩
  · have hb : 3 * (1 - 1) ≤ ∑ x, lossBoth (P x) (Q x) ρ := by
      simp only [sub_self, mul_zero]
      exact Finset.sum_nonneg fun x _ => lossBoth_nonneg _ _ hρ
    have h := sixState_sum_corr_le_pairs P Q hρ hρ1 hb
    linarith
  · rw [sixStateAttack_sum_corr]
    simp
  · rw [sixStateAttack_sum_both]
    simp

/-- **The attack between `1/3` and `2/3`**: with weights `(0, 3η - 1, 2 - 3η, 0)` the response
rate is exactly `η` (`Σ ⊥ = 3(1 - η)`) and the mean Correct probability is exactly
`1/3 + (η - 1/3)/√2`, with no mismatch. -/
theorem sixStateAttack_middle (η : ℝ) :
    (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![0, 3 * η - 1, 2 - 3 * η, 0])) / 3 =
      1 / 3 + (η - 1 / 3) * (Real.sqrt 2)⁻¹ ∧
    ∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![0, 3 * η - 1, 2 - 3 * η, 0]) = 3 * (1 - η) := by
  constructor
  · rw [sixStateAttack_sum_corr]
    simp
    ring
  · rw [sixStateAttack_sum_both]
    simp
    ring

end NLQC.Core.LossMultiBasis
