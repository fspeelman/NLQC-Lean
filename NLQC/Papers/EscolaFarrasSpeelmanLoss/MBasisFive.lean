module

public import NLQC.Papers.EscolaFarrasSpeelmanLoss.MBasis
public import NLQC.Core.Games.LossMultiBasisFive

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the `(5,3,2)` protocol without the Bessel hypothesis
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanLoss

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore NLQC.Core.LossMultiBasis
open scoped ComplexOrder

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
  [DecidableEq X] [Nonempty X] {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}

/-- **"`p_ans ≤ 1/m` for `p_err = 0`" for at most five bases** with overlap `c < 1`. -/
theorem pans_le_inv_m_of_perr_zero_le_five (hX : Fintype.card X ≤ 5)
    (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hE : ∀ x a, IsEffect (E x a)) {c : ℝ}
    (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (hW : ∀ x, lossAnswered (P x) (Q x) ρ = corr (E x) (P x) (Q x) ρ)
    (hM : ∀ x, lossMismatch (P x) (Q x) ρ = 0) :
    (∑ x, lossAnswered (P x) (Q x) ρ) / Fintype.card X ≤ 1 / Fintype.card X :=
  pans_le_inv_m_of_perr_zero_of_bessel E hE hc1 hpair P Q hρ hρ1
    (isBesselStrategy_of_card_le_five hX P Q hρ hρ1) hW hM

/-- **`(5,3,2)`: security exactly for `η > 1/5`** (the source's five bases, unconditionally). -/
theorem five_three_two_secure (P : Fin 5 → FinitePOVM A Answer)
    (Q : Fin 5 → FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hη : 1 / 5 < η) (hb : 5 * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    (∑ x : Fin 5, corr (blochBasis (srcBloch 3 2 x)) (P x) (Q x) ρ) / 5 < η :=
  five_three_two_secure_of_bessel P Q hρ hρ1
    (isBesselStrategy_of_card_le_five (by simp) P Q hρ hρ1) hη hb

end NLQC.Papers.EscolaFarrasSpeelmanLoss
