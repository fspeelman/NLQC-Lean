module

public import NLQC.Core.Games.LossBB84Game
public import NLQC.Core.Protocols.RandomBB84Counting

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the lossy BB84 monogamy game, exactly
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanLoss

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore
open scoped ComplexOrder

/-- **Result (Section 2), exact.** For `1/2 ≤ η ≤ 1`, attackers answering with probability at
most `η` are Correct with mean probability at most `cos²(π/8) η + sin²(π/8)(1 - η)`, for every
state on `(A × B) × R` and all three-outcome POVMs; the flag mixture of the Breidbart and guessing
strategies attains it with `⊥` probability exactly `1 - η` and no inconsistent answers. -/
theorem result_section_two {η : ℝ} (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1) :
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) (P₀ Q₀ P₁ Q₁ : _), ρ.PosSemidef →
      trace ρ = 1 → 1 - η ≤ (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2 →
      (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ≤
        Real.cos (Real.pi / 8) ^ 2 * η + Real.sin (Real.pi / 8) ^ 2 * (1 - η)) ∧
    (∀ θ, lossBoth (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ))
        (flagStrategyState η) = 1 - η) ∧
    (∀ θ, lossMismatch (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ))
        (flagStrategyState η) = 0) ∧
    (lossCorrect false (flagPOVM (flagAnswer false)) (flagPOVM (flagAnswer false))
        (flagStrategyState η) +
      lossCorrect true (flagPOVM (flagAnswer true)) (flagPOVM (flagAnswer true))
        (flagStrategyState η)) / 2 =
      Real.cos (Real.pi / 8) ^ 2 * η + Real.sin (Real.pi / 8) ^ 2 * (1 - η) := by
  have hv : lossOptimum η = Real.cos (Real.pi / 8) ^ 2 * η +
      Real.sin (Real.pi / 8) ^ 2 * (1 - η) := by
    rw [← lossConstrainedValue_zero_eq_cos, lossOptimum, lossConstrainedValue, add_zero]
    have hb : 0 < 1 - beta := by linarith [beta_lt_one]
    exact min_eq_right (by nlinarith)
  obtain ⟨hup, -, -, hboth, hmis, hval⟩ := lossOptimum_value (by linarith) h1
  rw [hv] at hup hval
  exact ⟨fun ρ P₀ Q₀ P₁ Q₁ hρ hρ1 hb => hup ρ P₀ Q₀ P₁ Q₁ hρ hρ1 hb, hboth, hmis, hval⟩

/-- **The loss threshold.** If `1/2 < η ≤ 1` and `p_err < sin²(π/8)(2 - 1/η)`, an honest prover
(Correct with probability `η(1 - p_err)`) beats every attack at response rate `η`. At `η = 1`
this is `p_err < sin²(π/8) ≈ 0.146`. -/
theorem honest_correct_gt_lossOptimum {η perr : ℝ} (h0 : 1 / 2 < η)
    (hp : perr < (1 - beta) * (2 - 1 / η)) : lossOptimum η < η * (1 - perr) := by
  have hη : 0 < η := by linarith
  have h : lossConstrainedValue η 0 < η * (1 - perr) := by
    rw [lossConstrainedValue, add_zero]
    have : η * perr < (1 - beta) * (2 * η - 1) := by
      have h2 : η * perr < η * ((1 - beta) * (2 - 1 / η)) := mul_lt_mul_of_pos_left hp hη
      have h3 : η * ((1 - beta) * (2 - 1 / η)) = (1 - beta) * (2 * η - 1) := by
        field_simp
      linarith
    nlinarith
  exact (min_le_right _ _).trans_lt h

/-- The analytic `w(η)` for normalized scores `p = correct/η`: `(1 - β)/η + 2β - 1`. -/
noncomputable def wPaper (η : ℝ) : ℝ := lossConstrainedValue η 0 / η

/-- The analytic `w̃^ξ(η)`: `(1 - β + (η + ξ)(2β - 1))/η`. -/
noncomputable def wTildePaper (ξ η : ℝ) : ℝ := lossConstrainedValue η ξ / η

theorem wPaper_le_wTildePaper {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 < η) :
    wPaper η ≤ wTildePaper ξ η := by
  unfold wPaper wTildePaper lossConstrainedValue
  have : 0 ≤ 2 * beta - 1 := by linarith [half_lt_beta]
  gcongr

section Bounds

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}

/-- **`eq ineq SDP with errors`, analytic.** For decoders feasible at `(η, ξ)` (`⊥` probability
within `ξ` of `1 - η`, mismatch at most `ξ`, separately in each basis) the normalized scores
`p̃^i = correct_i/η` satisfy `(p̃⁰ + p̃¹)/2 ≤ w̃^ξ(η)`. -/
theorem eq_ineq_SDP_with_errors {η ξ : ℝ} (hη : 0 < η) (P₀ Q₀ P₁ Q₁ : _)
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (h0 : LossFeasible η ξ P₀ Q₀ ρ)
    (h1 : LossFeasible η ξ P₁ Q₁ ρ) :
    (lossCorrect false P₀ Q₀ ρ / η + lossCorrect true P₁ Q₁ ρ / η) / 2 ≤ wTildePaper ξ η := by
  have h := isLossConstrainedBound_lossConstrainedValue η ξ A B ρ P₀ Q₀ P₁ Q₁ hρ hρ1 h0 h1
  rw [wTildePaper, le_div_iff₀ hη]
  have : (lossCorrect false P₀ Q₀ ρ / η + lossCorrect true P₁ Q₁ ρ / η) / 2 * η =
      (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 := by field_simp
  rw [this]
  exact h

/-- **`eq ineq SDP fct f`, analytic**: the exactly constrained case `ξ = 0`. -/
theorem eq_ineq_SDP_fct_f {η : ℝ} (hη : 0 < η) (P₀ Q₀ P₁ Q₁ : _) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (h0 : LossFeasible η 0 P₀ Q₀ ρ) (h1 : LossFeasible η 0 P₁ Q₁ ρ) :
    (lossCorrect false P₀ Q₀ ρ / η + lossCorrect true P₁ Q₁ ρ / η) / 2 ≤ wPaper η :=
  eq_ineq_SDP_with_errors hη P₀ Q₀ P₁ Q₁ hρ hρ1 h0 h1

/-- **`lemma D>=eta Delta`, strengthened.** If `ψ` (Hadamard decoders) and `φ` (computational
decoders) both answer `⊥` with probability at least `1 - η` and have normalized Correct
probabilities at least `w(η) + Δ`, then `D(ψ, φ) ≥ 2ηΔ`. No relaxation slack is needed. -/
theorem lemma_D_ge_two_eta_Delta {η Δ : ℝ} (hη : 0 < η) {ψ φ : Matrix ((A × B) × Fin 2)
    ((A × B) × Fin 2) ℂ} (hψ1 : trace ψ = 1) (hφ : φ.PosSemidef) (hφ1 : trace φ = 1)
    {P₀ Q₀ P₁ Q₁ : _} (hb1 : 1 - η ≤ lossBoth P₁ Q₁ ψ) (hb0 : 1 - η ≤ lossBoth P₀ Q₀ φ)
    (hc1 : wPaper η + Δ ≤ lossCorrect true P₁ Q₁ ψ / η)
    (hc0 : wPaper η + Δ ≤ lossCorrect false P₀ Q₀ φ / η) :
    2 * (η * Δ) ≤ Broadcast.traceDist ψ φ := by
  have hW : beta - (Real.sqrt 2)⁻¹ * (1 - η) = η * wPaper η := by
    rw [wPaper, mul_div_cancel₀ _ hη.ne', lossConstrainedValue_eq]
    ring
  refine two_mul_le_traceDist_of_isLossLinearBound isLossLinearBound_beta inv_sqrt_two_pos.le
    (by linarith [two_mul_inv_sqrt_two_le]) hψ1 hφ hφ1 hb1 hb0 ?_ ?_
  · rw [hW]
    rw [le_div_iff₀ hη] at hc1
    linarith
  · rw [hW]
    rw [le_div_iff₀ hη] at hc0
    linarith

/-- **`lemma D>=eta Delta` as printed** (`D ≥ ηΔ`), for every valid bound `w̃ ≥ w(η)` (in particular
the paper's relaxation `w̃^ξ(η)`), with the exact constraints of `p^{i,η}`. -/
theorem lemma_D_ge_eta_Delta {η Δ wt : ℝ} (hη : 0 < η) (hwt : wPaper η ≤ wt)
    {ψ φ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hψ1 : trace ψ = 1)
    (hφ : φ.PosSemidef) (hφ1 : trace φ = 1) {P₀ Q₀ P₁ Q₁ : _}
    (h1 : LossFeasible η 0 P₁ Q₁ ψ) (h0 : LossFeasible η 0 P₀ Q₀ φ)
    (hc1 : wt + Δ ≤ lossCorrect true P₁ Q₁ ψ / η)
    (hc0 : wt + Δ ≤ lossCorrect false P₀ Q₀ φ / η) :
    η * Δ ≤ Broadcast.traceDist ψ φ := by
  have hb1 : 1 - η ≤ lossBoth P₁ Q₁ ψ := by
    have := (abs_le.mp h1.1).1
    linarith
  have hb0 : 1 - η ≤ lossBoth P₀ Q₀ φ := by
    have := (abs_le.mp h0.1).1
    linarith
  have h := lemma_D_ge_two_eta_Delta (Δ := Δ) hη hψ1 hφ hφ1 hb1 hb0 (by linarith)
    (by linarith)
  have hD : 0 ≤ Broadcast.traceDist ψ φ := NLQC.Core.traceDist_nonneg ψ φ
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · nlinarith
  · nlinarith

end Bounds

/-- `1 - w(η) = sin²(π/8)(2 - 1/η)`. -/
theorem one_sub_wPaper {η : ℝ} (hη : 0 < η) : 1 - wPaper η = (1 - beta) * (2 - 1 / η) := by
  rw [wPaper, lossConstrainedValue]
  field_simp
  ring

/-- **The paper's range `η ∈ (0.53, 1]` with `Δ = 0.013`**: with the exact `w`, `w(η) + Δ < 1`
there (the margin used by the classical-rounding argument is positive). -/
theorem w_add_Delta_lt_one {η : ℝ} (hη : 53 / 100 < η) : wPaper η + 13 / 1000 < 1 := by
  have hη0 : 0 < η := by linarith
  have h := one_sub_wPaper hη0
  have hb : beta ≤ 853555 / 1000000 := BoundedWorkspace.beta_le_853555
  have h1 : 1 / η < 100 / 53 := by
    rw [div_lt_div_iff₀ hη0 (by norm_num)]
    linarith
  nlinarith

/-- **`Pr[W | not ⊥] ≤ Pr[W]` is false**: the matching attack at `η = 3/4` errs with probability
`(1 - β)/2 > 0`, and with a larger probability conditional on answering. -/
theorem cond_wrong_gt_wrong :
    let P := flagPOVM (flagAnswer false)
    0 < lossWrong false P P (flagStrategyState (3 / 4)) ∧
      lossWrong false P P (flagStrategyState (3 / 4)) <
        lossWrong false P P (flagStrategyState (3 / 4)) /
          (1 - lossBoth P P (flagStrategyState (3 / 4))) :=
  flag_condWrong_gt

end NLQC.Papers.EscolaFarrasSpeelmanLoss
