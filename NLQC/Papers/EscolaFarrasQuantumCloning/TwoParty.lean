module

public import NLQC.Core.Games.CloningPrepareMeasure
public import NLQC.Core.Games.CloningPrepareMeasureValue

@[expose] public section

/-!
# Escolà-Farràs–Colisson Palais–Speelman: the two-party cloning game and No-PE routing
-/

namespace NLQC.Papers.EscolaFarrasQuantumCloning

open NLQC NLQC.Core NLQC.Core.CloningGame
open scoped ComplexOrder

theorem inv_card_fin_two : (1 + (Fintype.card (Fin 2) : ℝ)⁻¹) / 2 = 3 / 4 := by
  norm_num

/-- **`thm:w_k_parties_EPR` for two parties**: `ω*(QCG₂) = 3/4`, as the greatest value over
all strategies (states on `(A × B) × R` of any finite dimension, any recovery channels). -/
theorem thm_w_k_parties_EPR_two :
    IsGreatest (Set.range (Strategy.value (Q := Fin 2))) (3 / 4) := by
  rw [← inv_card_fin_two]
  exact isGreatest_value

/-- **`thm:bound_k_parties` for two parties and `Ψ = Φ⁺`**: the optimal value is
`(1/2) ‖Φ⁺_{RP₀} ⊗ 1 + Φ⁺_{RP₁} ⊗ 1‖`, for any referee dimension. -/
theorem thm_bound_k_parties_two {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    IsGreatest (Set.range (Strategy.value (Q := Q))) (opNorm (projA Q + projB Q) / 2) := by
  rw [opNorm_projA_add_projB]
  exact isGreatest_value

/-- **`eq:optimal_strategy` for two parties**: the state
`(|Φ⁺⟩_{RP₀}|0⟩_{P₁} + |Φ⁺⟩_{RP₁}|0⟩_{P₀})/√3` with no recovery wins with probability `3/4`. -/
theorem eq_optimal_strategy_two : (optStrategy (0 : Fin 2)).value = 3 / 4 := by
  rw [optStrategy_value, inv_card_fin_two]

/-- **The cloning inequality for a fixed pre-decoding state** (qubit referee): the two
decoder-optimized Bell-test successes sum to at most `3/2`. -/
theorem optSuccess_add_le_three_halves {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : optSuccess ρ false + optSuccess ρ true ≤ 3 / 2 := by
  have h := optSuccess_add_le hρ hρ1
  norm_num at h
  linarith

/-- **`thm:routing_3/4`, Bell-test version**: without pre-shared entanglement, routing a qubit
succeeds with probability at most `3/4` (entanglement fidelity with the referee's purification,
uniform choice of the receiving party), and `3/4` is attained by the cloning attack. -/
theorem thm_routing_3_4_bell :
    IsGreatest {v | ∃ P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2), NoPE P ∧
      routingValue P = v} (3 / 4) := by
  rw [← inv_card_fin_two]
  exact isGreatest_routingValue_noPE

/-- **Erratum to `thm:routing_3/4`**: for the prepare-and-measure protocol (BB84 states
`|0⟩, |1⟩, |+⟩, |-⟩`, measured in their basis), there is an attack without pre-shared
entanglement with success probability `1/2 + √2/4 > 3/4`. -/
theorem thm_routing_3_4_prepareMeasure_fails :
    ∃ P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2), NoPE P ∧
      bb84RoutingValue P = 1 / 2 + √2 / 4 ∧ 3 / 4 < bb84RoutingValue P :=
  ⟨pcProtocol, pcProtocol_noPE, pcProtocol_bb84RoutingValue, by
    have : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [pcProtocol_bb84RoutingValue]
    linarith⟩

/-- **The exact No-PE value of the printed prepare-and-measure routing protocol** (corrected
`thm:routing_3/4`): `1/2 + √2/4 = (1 + 1/√2)/2`, attained by the phase-covariant cloning attack.
It equals the BB84 monogamy-game value of Tomamichel–Fehr–Kaniewski–Wehner. -/
theorem thm_routing_3_4_prepareMeasure_value :
    IsGreatest {v | ∃ P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2), NoPE P ∧
      bb84RoutingValue P = v} (1 / 2 + √2 / 4) :=
  isGreatest_bb84RoutingValue_noPE

end NLQC.Papers.EscolaFarrasQuantumCloning
