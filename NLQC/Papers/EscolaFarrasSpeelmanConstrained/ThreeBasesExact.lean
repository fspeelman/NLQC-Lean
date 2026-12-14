module

public import NLQC.Papers.EscolaFarrasSpeelmanConstrained.ThreeBases
public import NLQC.Core.Protocols.SixStateExactLines

@[expose] public section

/-!
# Escolà-Farràs–Speelman, `result:3_bases`, exactly
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanConstrained

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.LossMultiBasis NLQC.Core.ConstrainedGame NLQC.Core.SixStateLevelTwo
open scoped ComplexOrder

/-- The first line is the claimed curve on `[1/3, 2/3]`. -/
theorem line_first_eq_curve {η : ℝ} (h2 : η ≤ 2 / 3) :
    (1 + Real.sqrt 2) / 3 - (Real.sqrt 2)⁻¹ * (1 - η) = threeBasesCurve η := by
  by_cases hη : η < 2 / 3
  · simp only [threeBasesCurve, hη, ite_true]
    rw [inv_sqrt_two_eq_half]
    ring
  · have he : η = 2 / 3 := by linarith
    subst he
    simp only [threeBasesCurve, lt_irrefl, ite_false]
    rw [inv_sqrt_two_eq_half, inv_sqrt_three_eq_third]
    ring

/-- **`result:3_bases` on the first segment, exactly**: for `η ∈ [1/3, 2/3]`, every finite
strategy (arbitrary POVMs) at response rate at most `η` has `mean Correct ≤ threeBasesCurve η`. -/
theorem result_3_bases_first_segment {η : ℝ} (h2 : η ≤ 2 / 3) {HA HB : Type} [Fintype HA]
    [DecidableEq HA] [Fintype HB] [DecidableEq HB] (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ threeBasesCurve η := by
  rw [← line_first_eq_curve h2]
  exact sixState_value_le_line_first_exact P Q hρ hρ1 hresp

/-- **The value of the three-basis game on the first segment, exactly**: for `η ∈ [1/3, 2/3]`,
every strategy with loss probability exactly `1 - η` has `mean Correct ≤ threeBasesCurve η`, and
a classical-flag attack with loss probability exactly `1 - η` and no mismatch attains it. -/
theorem result_3_bases_value_first_segment {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η ≤ 2 / 3) :
    (∀ {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
      (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ), ρ.PosSemidef → trace ρ = 1 →
      RespEq (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η →
      value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ threeBasesCurve η) ∧
    ∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ x, lossMismatch (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) = 0) ∧
      (∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w)) / 3 = 1 - η ∧
      (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w)) / 3 = threeBasesCurve η :=
  ⟨fun P Q _ hρ hρ1 hresp => result_3_bases_first_segment h2 P Q hρ hρ1 (le_of_eq hresp.symm),
    result_3_bases_attained h1 (by linarith)⟩

/-- The second line is the claimed curve on `[2/3, 1]`. -/
theorem line_second_eq_curve {η : ℝ} (h1 : 2 / 3 ≤ η) :
    (3 + Real.sqrt 3) / 2 / 3 - (1 - Real.sqrt 2 + Real.sqrt 3) / 2 * (1 - η) =
      threeBasesCurve η := by
  have hη : ¬ η < 2 / 3 := by linarith
  simp only [threeBasesCurve, hη, ite_false]
  rw [inv_sqrt_two_eq_half, inv_sqrt_three_eq_third]
  ring

/-- **`result:3_bases` on the second segment, exactly**: for `η ∈ [2/3, 1]`, every finite
strategy (arbitrary POVMs) at response rate at most `η` has `mean Correct ≤ threeBasesCurve η`. -/
theorem result_3_bases_second_segment {η : ℝ} (h1 : 2 / 3 ≤ η) {HA HB : Type} [Fintype HA]
    [DecidableEq HA] [Fintype HB] [DecidableEq HB] (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ threeBasesCurve η := by
  rw [← line_second_eq_curve h1]
  exact sixState_value_le_line_second_exact P Q hρ hρ1 hresp

/-- **`result:3_bases` holds** (the source's Result, upper bound part, exactly, for all
finite strategies with arbitrary POVMs). -/
theorem result_3_bases_holds : result_3_bases := by
  intro η h1 h2 HA HB _ _ _ _ P Q ρ hρ hρ1 hresp
  by_cases hη : η ≤ 2 / 3
  · exact result_3_bases_first_segment hη P Q hρ hρ1 (le_of_eq hresp.symm)
  · exact result_3_bases_second_segment (by linarith) P Q hρ hρ1 (le_of_eq hresp.symm)

/-- **The value of the three-basis game is the claimed curve**, exactly, for every
`η ∈ [1/3, 1]`: `result_3_bases` and the attaining classical-flag attack. -/
theorem result_3_bases_value {η : ℝ} (h1 : 1 / 3 ≤ η) (h2 : η ≤ 1) :
    (∀ {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
      (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ), ρ.PosSemidef → trace ρ = 1 →
      RespEq (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η →
      value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ threeBasesCurve η) ∧
    ∃ w : Fin 4 → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      (∀ x, lossMismatch (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w) = 0) ∧
      (∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w)) / 3 = 1 - η ∧
      (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack w)) / 3 = threeBasesCurve η :=
  ⟨fun P Q ρ hρ hρ1 hresp => result_3_bases_holds _ h1 h2 P Q ρ hρ hρ1 hresp,
    result_3_bases_attained h1 h2⟩

end NLQC.Papers.EscolaFarrasSpeelmanConstrained
