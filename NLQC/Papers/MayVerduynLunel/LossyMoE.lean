module

public import NLQC.Core.Workspace.MVLGateReduction

@[expose] public section

/-!
# May–Verduyn Lunel: the optimal lossy BB84 monogamy bound
-/

namespace NLQC.Papers.MayVerduynLunel

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore NLQC.Core.MVLGate
open scoped ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Theorem 4** (`thm:optimal_lossy_bb84_bound`). For every state `ρ` on `(A × B) × Fin 2` and
all local three-outcome POVMs (chosen separately in the two bases),
`C + L/√2 ≤ cos²(π/8)` with `C`, `L` the basis-averaged joint-correct and joint-loss
probabilities. -/
theorem optimal_lossy_bb84_bound (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ)
    (P₀ : FinitePOVM A Answer) (Q₀ : FinitePOVM B Answer) (P₁ : FinitePOVM A Answer)
    (Q₁ : FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 +
        (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2 / Real.sqrt 2 ≤
      Real.cos (Real.pi / 8) ^ 2 := by
  have h := lossScore_mean_le_beta P₀ Q₀ P₁ Q₁ hρ hρ1
  rw [lossScore, lossScore, beta_eq_cos_sq] at h
  rw [div_div, mul_comm 2 (Real.sqrt 2), ← div_div, div_eq_mul_inv _ (Real.sqrt 2)]
  linarith

/-- **The non-lossy bound** (the Proposition before Theorem 4): `C ≤ cos²(π/8)`. -/
theorem bb84_moe_bound (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ)
    (P₀ : FinitePOVM A Answer) (Q₀ : FinitePOVM B Answer) (P₁ : FinitePOVM A Answer)
    (Q₁ : FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ≤
      Real.cos (Real.pi / 8) ^ 2 := by
  have h := optimal_lossy_bb84_bound ρ P₀ Q₀ P₁ Q₁ hρ hρ1
  have h0 := lossBoth_nonneg P₀ Q₀ hρ
  have h1 := lossBoth_nonneg P₁ Q₁ hρ
  have : 0 ≤ (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2 / Real.sqrt 2 := by positivity
  linarith

/-- **Theorem 4 in error form**: `E + 2sL ≥ s`, `E = 1 - C - L`, `s = sin²(π/8)`. -/
theorem optimal_lossy_bb84_bound_errorForm (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ)
    (P₀ : FinitePOVM A Answer) (Q₀ : FinitePOVM B Answer) (P₁ : FinitePOVM A Answer)
    (Q₁ : FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    Real.sin (Real.pi / 8) ^ 2 ≤
      (1 - (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 -
          (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) +
        2 * Real.sin (Real.pi / 8) ^ 2 * ((lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) := by
  have h := two_mul_lossWeight_le_zVal_add P₀ Q₀ P₁ Q₁ hρ hρ1
  rw [zVal, zVal, lossWeight_eq_sin_sq] at h
  linarith

/-- **The saturating strategies** (after Theorem 4). For `0 ≤ L ≤ 1/2` the mixture of the
Breidbart strategy (weight `p = 1 - 2L`) and the two guessing strategies (`L` each) has joint
loss exactly `L` in each basis, never mismatches, and `C + L/√2 = cos²(π/8)`; equivalently
`E = 1 - C - L = s(1 - 2L)` and `E + 2sL = s`. -/
theorem optimal_lossy_bb84_bound_attained {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1 / 2) :
    (flagStrategyState (1 - L)).PosSemidef ∧ trace (flagStrategyState (1 - L)) = 1 ∧
    (∀ θ, lossBoth (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ))
        (flagStrategyState (1 - L)) = L) ∧
    (∀ θ, lossMismatch (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ))
        (flagStrategyState (1 - L)) = 0) ∧
    (lossCorrect false (flagPOVM (flagAnswer false)) (flagPOVM (flagAnswer false))
          (flagStrategyState (1 - L)) +
        lossCorrect true (flagPOVM (flagAnswer true)) (flagPOVM (flagAnswer true))
          (flagStrategyState (1 - L))) / 2 + L / Real.sqrt 2 =
      Real.cos (Real.pi / 8) ^ 2 ∧
    1 - (lossCorrect false (flagPOVM (flagAnswer false)) (flagPOVM (flagAnswer false))
          (flagStrategyState (1 - L)) +
        lossCorrect true (flagPOVM (flagAnswer true)) (flagPOVM (flagAnswer true))
          (flagStrategyState (1 - L))) / 2 - L =
      Real.sin (Real.pi / 8) ^ 2 * (1 - 2 * L) := by
  obtain ⟨-, hpsd, htr, hboth, hmis, hval⟩ := lossOptimum_value (η := 1 - L) (by linarith)
    (by linarith)
  have hopt : lossOptimum (1 - L) = beta - L * (Real.sqrt 2)⁻¹ := by
    have hb : lossConstrainedValue (1 - L) 0 = beta - L * (Real.sqrt 2)⁻¹ := by
      rw [lossConstrainedValue_eq]
      ring
    rw [lossOptimum, hb]
    refine min_eq_right ?_
    have := two_mul_beta_sub_one
    have hs : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num))
    nlinarith
  refine ⟨hpsd, htr, fun θ => by rw [hboth θ]; ring, hmis, ?_, ?_⟩
  · rw [hval, hopt, ← beta_eq_cos_sq, div_eq_mul_inv]
    ring
  · rw [hval, hopt, Real.sin_sq, ← beta_eq_cos_sq]
    have := two_mul_beta_sub_one
    linear_combination (-L) * this

end NLQC.Papers.MayVerduynLunel
