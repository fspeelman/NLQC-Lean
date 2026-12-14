module

public import NLQC.Core.Games.LossMultiBasisGame
public import NLQC.Math.CommutingEffectBesselFive

@[expose] public section

/-!
# The lossy monogamy game with five bases: the Bessel inequality

`NLQC.Core.LossMultiBasis` proves the `m`-basis loss certificate under the Bessel inequality
`IsBesselStrategy`, which it establishes for at most four bases. With the kernel-checked level
`1 + AB` certificate `NLQC.Math.posSemidef_one_add_mul_sub_two_sum_mul_of_card_le_five`, the
Bessel inequality holds for **five** bases, every state and all POVMs
(`isBesselStrategy_of_card_le_five`). Hence the zero-error response bound `1/m` and the exact
loss threshold `1/m` hold unconditionally for `m = 5` (`sum_answered_le_one_of_noError_five`,
`sum_corr_lt_of_inv_lt_five`).
-/

namespace NLQC.Core.LossMultiBasis

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game NLQC.Core.LossBB84
open scoped ComplexOrder

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
  [DecidableEq X]

/-- **Bessel holds for at most five bases**, every state and all POVMs
(`NLQC.Math.posSemidef_one_add_mul_sub_two_sum_mul_of_card_le_five`). -/
theorem isBesselStrategy_of_card_le_five (hX : Fintype.card X ≤ 5)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    IsBesselStrategy P Q ρ := by
  have hM := posSemidef_one_add_mul_sub_two_sum_mul_of_card_le_five hX
    (fun x => aOp (B := B) (P x)) (fun x => bOp (A := A) (Q x))
    (fun x => (isEffect_aOp (P x)).1.isHermitian) (fun x => (isEffect_bOp (Q x)).1.isHermitian)
    (fun x => (isEffect_aOp (P x)).sub_mul_self) (fun x => (isEffect_bOp (Q x)).sub_mul_self)
    (fun x y => by rw [aOp_mul_bOp, bOp_mul_aOp])
  have h := effectScore_nonneg hM hρ
  simp only [Finset.sum_mul_sum, aOp_mul_bOp] at h
  rw [effectScore_sub, effectScore_add, effectScore_one hρ1, effectScore_real_smul,
    effectScore_sum, effectScore_sum] at h
  simp only [effectScore_sum] at h
  have hsplit : ∀ x, ∑ y, effectScore (abOp (P x) (Q y)) ρ =
      effectScore (abOp (P x) (Q x)) ρ +
        ∑ y ∈ Finset.univ.erase x, effectScore (abOp (P x) (Q y)) ρ :=
    fun x => (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
  simp only [hsplit, Finset.sum_add_distrib] at h
  unfold IsBesselStrategy
  linarith

/-- **Zero error, at most five bases**: with no Wrong answers and no mismatches, the summed
response rate is at most `1`, i.e. the mean response rate is at most `1/m`. -/
theorem sum_answered_le_one_of_noError_five [Nonempty X] (hX : Fintype.card X ≤ 5)
    (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hE : ∀ x a, IsEffect (E x a)) {c : ℝ}
    (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hW : ∀ x, lossAnswered (P x) (Q x) ρ = corr (E x) (P x) (Q x) ρ)
    (hM : ∀ x, lossMismatch (P x) (Q x) ρ = 0) :
    ∑ x, lossAnswered (P x) (Q x) ρ ≤ 1 :=
  sum_answered_le_one_of_noError E hE hc1 hpair P Q hρ hρ1
    (isBesselStrategy_of_card_le_five hX P Q hρ hρ1) hW hM

/-- **The exact loss threshold `1/m`, at most five bases**: at response rate at most `η > 1/m`
the mean Correct probability is strictly below `η`. -/
theorem sum_corr_lt_of_inv_lt_five [Nonempty X] (hX : Fintype.card X ≤ 5)
    (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hE : ∀ x a, IsEffect (E x a)) {c : ℝ}
    (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    {η : ℝ} (hη : 1 < (Fintype.card X : ℝ) * η)
    (hb : (Fintype.card X : ℝ) * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    ∑ x, corr (E x) (P x) (Q x) ρ < Fintype.card X * η :=
  sum_corr_lt_of_inv_lt E hE hc1 hpair P Q hρ hρ1
    (isBesselStrategy_of_card_le_five hX P Q hρ hρ1) hη hb

end NLQC.Core.LossMultiBasis
