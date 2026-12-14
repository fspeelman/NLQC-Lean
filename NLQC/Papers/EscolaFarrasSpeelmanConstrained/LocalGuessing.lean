module

public import NLQC.Core.Games.LocalGuessingGame

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the local guessing game
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanConstrained

open Matrix NLQC NLQC.Core NLQC.Core.ConstrainedGame NLQC.Core.LocalGuess NLQC.Core.BB84Game
open scoped ComplexOrder

/-- **`prop:bound_local_guess`**: `ω(G^{n-local guessing}) ≤ 1/2 + ((1 + 1/√2)/2)^n/2` for every
finite tensor strategy. -/
theorem prop_bound_local_guess {n : ℕ} {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB]
    [DecidableEq HB]
    (S : TensorStrategy HA HB Bool Bool (Fin n → Fin 2) (Fin n → Fin 2) (Fin n → Fin 2))
    (hρ : S.ρ.PosSemidef) (hρ1 : trace S.ρ = 1) :
    value (localGuessGame n) S ≤ 1 / 2 + ((1 + (Real.sqrt 2)⁻¹) / 2) ^ n / 2 :=
  value_le S hρ hρ1

/-- **`n = 1`**: the value is exactly `(1 + cos²(π/8))/2`, attained by `S_Q^{BB84}`. -/
theorem prop_local_guess_one :
    (∀ (HA HB : Type) [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (S : TensorStrategy HA HB Bool Bool (Fin 1 → Fin 2) (Fin 1 → Fin 2) (Fin 1 → Fin 2)),
      S.ρ.PosSemidef → trace S.ρ = 1 →
        value (localGuessGame 1) S ≤ (1 + Real.cos (Real.pi / 8) ^ 2) / 2) ∧
      value (localGuessGame 1) (zeroStrategy (pureState piEighthVec)) =
        (1 + Real.cos (Real.pi / 8) ^ 2) / 2 := by
  obtain ⟨h1, h2⟩ := localGuess_one_exact
  rw [← beta_eq_cos_sq]
  refine ⟨fun HA HB _ _ _ _ S hρ hρ1 => (h1 HA HB S hρ hρ1).trans (le_of_eq (by ring)), ?_⟩
  rw [h2]
  ring

/-- **Two copies**: `((3 + 1/√2)/4)² ≤ ω(G^{2-local guessing}) ≤ 1/2 + ((1 + 1/√2)/2)²/2`. -/
theorem local_guess_two :
    (∀ (HA HB : Type) [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (S : TensorStrategy HA HB Bool Bool (Fin 2 → Fin 2) (Fin 2 → Fin 2) (Fin 2 → Fin 2)),
      S.ρ.PosSemidef → trace S.ρ = 1 → value (localGuessGame 2) S ≤ 1 / 2 + beta ^ 2 / 2) ∧
      value (localGuessGame 2) (zeroStrategy (pureState piEighthVec)) =
        ((3 + (Real.sqrt 2)⁻¹) / 4) ^ 2 ∧
      ((3 + (Real.sqrt 2)⁻¹) / 4) ^ 2 < 1 / 2 + beta ^ 2 / 2 := by
  obtain ⟨h1, h2, -, -, h5⟩ := localGuess_two_bracket
  have hb : (1 + beta) / 2 = (3 + (Real.sqrt 2)⁻¹) / 4 := by
    rw [beta]
    ring
  rw [hb] at h2 h5
  exact ⟨h1, h2, h5⟩

end NLQC.Papers.EscolaFarrasSpeelmanConstrained
