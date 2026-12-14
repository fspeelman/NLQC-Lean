module

public import NLQC.Core.Games.ConstrainedMoEGames

@[expose] public section

/-!
# Escolà-Farràs–Speelman: lossy-and-constrained extended games
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanConstrained

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.DecoderScore
  NLQC.Core.LossBB84 NLQC.Core.LossMultiBasis NLQC.Core.ConstrainedGame NLQC.Core.BB84Game
open scoped ComplexOrder

theorem inv_sqrt_two_eq_half : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem inv_sqrt_three_eq_third : (Real.sqrt 3)⁻¹ = Real.sqrt 3 / 3 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  linarith

/-- **`lemma:upper_bound`, first level, finite tensor strategies**: the moment matrix of every
strategy is a feasible point of the first-level relaxation with the same probabilities. -/
theorem lemma_upper_bound {Z X Y V A B R HA HB : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R]
    [DecidableEq R] [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
    (G : ExtGame Z X Y V A B R) (S : TensorStrategy HA HB X Y A B R) (hρ : S.ρ.PosSemidef)
    (hρ1 : trace S.ρ = 1) :
    (momentMatrix S).PosSemidef ∧ ∑ r, momentMatrix S (none, r) (none, r) = 1 ∧
      (∀ i x r, ∑ a, momentMatrix S i (some (Sum.inl (x, a)), r) = momentMatrix S i (none, r)) ∧
      (∀ i y r, ∑ b, momentMatrix S i (some (Sum.inr (y, b)), r) = momentMatrix S i (none, r)) ∧
      (∀ x a y b r r', momentMatrix S (some (Sum.inl (x, a)), r) (some (Sum.inr (y, b)), r') =
        momentMatrix S (some (Sum.inr (y, b)), r) (some (Sum.inl (x, a)), r')) ∧
      ∀ z x y v a b, prob G S z x y v a b = (∑ r, ∑ r', G.ref z v r r' *
        momentMatrix S (some (Sum.inl (x, a)), r) (some (Sum.inr (y, b)), r')).re :=
  ⟨momentMatrix_posSemidef S hρ, (momentMatrix_trace S).trans hρ1,
    fun i x r => momentMatrix_sum_alice S i x r, fun i y r => momentMatrix_sum_bob S i y r,
    fun x a y b r r' => momentMatrix_alice_bob_comm S x a y b r r',
    fun z x y v a b => prob_eq_momentMatrix G S z x y v a b⟩

/-- **The claimed three-basis curve** of `result:3_bases`. -/
noncomputable def threeBasesCurve (η : ℝ) : ℝ :=
  if η < 2 / 3 then 1 / 3 + (η - 1 / 3) * (Real.sqrt 2)⁻¹
  else ((Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) + (1 - Real.sqrt 2 + Real.sqrt 3) / 2 * η

/-- **`result:3_bases`** (the source's claim, upper bound part): for `η ∈ [1/3, 1]` every
strategy of the three-basis game with loss probability exactly `1 - η` has mean Correct
probability at most `threeBasesCurve η`. Proved in `ThreeBasesExact`. -/
def result_3_bases : Prop :=
  ∀ η : ℝ, 1 / 3 ≤ η → η ≤ 1 →
    ∀ {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
      (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ), ρ.PosSemidef → trace ρ = 1 →
      RespEq (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η →
      value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ threeBasesCurve η

/-- **`result:3_bases` at `η = 1`**: the exact no-loss value `(1 + 1/√3)/2` (upper bound for every
strategy; attained by `result_3_bases_attained`). -/
theorem result_3_bases_at_one {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB]
    [DecidableEq HB] (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) : value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ threeBasesCurve 1 :=
  by
  have h := sixState_mean_corr_le P Q hρ hρ1
  rw [value_moeStrategy]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hc : threeBasesCurve 1 = (1 + (Real.sqrt 3)⁻¹) / 2 := by
    have h3 : ¬ (1 : ℝ) < 2 / 3 := by norm_num
    simp only [threeBasesCurve, h3, ite_false]
    rw [inv_sqrt_two_eq_half, inv_sqrt_three_eq_third]
    ring
  rw [hc]
  exact h

/-- **A certified upper line** for `result:3_bases`: at response rate at most `η` (any `η`),
`mean Correct ≤ (1 + 1/√3)/2 - λ₃ (1 - η)`, `λ₃ = (2 + 1/√3)/4`; exact at `η = 1`. -/
theorem result_3_bases_upper_line {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB]
    [DecidableEq HB] (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤
      (1 + (Real.sqrt 3)⁻¹) / 2 - sixStateLossWeight * (1 - η) :=
  sixState_value_le_of_respAtMost (L := Empty) ⟨fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
    P Q hρ hρ1 (fun e => e.elim) hresp

/-- **The claimed curve is attained** for every `η ∈ [1/3, 1]` by a classical-flag attack (Bloch
states `(1,1,1)/√3`, `(1,1,0)/√2`, guessing), with mean `⊥` probability exactly `1 - η` and no
mismatch. -/
theorem result_3_bases_attained {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η ≤ 1) :
    ∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ x, lossMismatch (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) = 0) ∧
      (∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w)) / 3 = 1 - η ∧
      (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w)) / 3 = threeBasesCurve η := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp2 : 0 < Real.sqrt 2 := by positivity
  have hp3 : 0 < Real.sqrt 3 := by positivity
  by_cases hη : η < 2 / 3
  · refine ⟨![0, 3 * η - 1, 2 - 3 * η, 0], fun k => ?_, ?_, fun x => sixStateAttack_mismatch _ x,
      ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
      ring
    · rw [(sixStateAttack_middle η).2]
      ring
    · rw [(sixStateAttack_middle η).1]
      simp only [threeBasesCurve, hη, ite_true]
  · refine ⟨![3 * η - 2, 3 - 3 * η, 0, 0], fun k => ?_, ?_, fun x => sixStateAttack_mismatch _ x,
      ?_, ?_⟩
    · fin_cases k <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
      ring
    · rw [sixStateAttack_sum_both]
      simp
      ring
    · rw [sixStateAttack_sum_corr]
      simp only [threeBasesCurve, hη, ite_false]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inv_sqrt_two_eq_half, inv_sqrt_three_eq_third]
      ring

/-- **Two-basis regression** (`section:lossy_moe_games`): the exact BB84 loss curve through the
constrained-game interface. -/
theorem section_lossy_moe_two_basis {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB]
    [DecidableEq HB] (P : Bool → FinitePOVM HA Answer) (Q : Bool → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame bb84Effect) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame bb84Effect) (moeStrategy P Q ρ) ≤ lossOptimum η :=
  twoBasis_value_le_of_respAtMost P Q hρ hρ1 hresp

end NLQC.Papers.EscolaFarrasSpeelmanConstrained
