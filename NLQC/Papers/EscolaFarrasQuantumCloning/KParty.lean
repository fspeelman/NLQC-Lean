module

public import NLQC.Core.Games.QuantumCloningGameMulti

@[expose] public section

/-!
# Escolà-Farràs–Colisson Palais–Speelman: the `k`-party cloning game
-/

namespace NLQC.Papers.EscolaFarrasQuantumCloning

open NLQC.Core.CloningGame

theorem multiValue_fin_two (k : ℕ) [NeZero k] :
    (1 + ((k : ℝ) - 1) * (Fintype.card (Fin 2) : ℝ)⁻¹) / k = 1 / 2 + 1 / (2 * k) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  field_simp
  ring

/-- **`thm:w_k_parties_EPR`**: `ω*(QCG_k) = 1/2 + 1/(2k)` for every `k ≥ 1`, attained by the
state of `eq:optimal_strategy`. -/
theorem thm_w_k_parties_EPR (k : ℕ) [NeZero k] :
    IsGreatest (Set.range (MultiStrategy.value (k := k) (Q := Fin 2))) (1 / 2 + 1 / (2 * k)) := by
  rw [← multiValue_fin_two]
  exact isGreatest_multiValue

/-- **`eq:optimal_strategy`**: the state `∝ Σ_x |Φ⁺⟩_{RP_x} |0⟩_{others}` wins the `k`-party game
with probability `1/2 + 1/(2k)`. -/
theorem eq_optimal_strategy (k : ℕ) [NeZero k] :
    (multiOptStrategy (k := k) (0 : Fin 2)).value = 1 / 2 + 1 / (2 * k) := by
  rw [multiOptStrategy_value, multiValue_fin_two]

end NLQC.Papers.EscolaFarrasQuantumCloning
