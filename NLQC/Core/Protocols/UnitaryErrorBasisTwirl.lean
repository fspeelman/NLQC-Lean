module

public import NLQC.Core.Protocols.ControlledDilation

@[expose] public section

/-!
# Unitary error basis twirling identity

For any unitary error basis `E = {W_s}` on `A`, twirling any operator `ρ` yields
`∑ₛ W_s ρ W_s† = |A| Tr(ρ) I`.
-/

namespace NLQC.Core

open Matrix Complex

section ErrorBasis

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- Twirling over a unitary error basis: `∑ₛ W_s ρ W_s† = |A| Tr(ρ) I`. -/
theorem UnitaryErrorBasis.sum_mul_mul_conjTranspose (E : UnitaryErrorBasis A S)
    (ρ : Matrix A A ℂ) :
    ∑ s, E.W s * ρ * (E.W s)ᴴ = ((Fintype.card A : ℂ) * ρ.trace) • (1 : Matrix A A ℂ) := by
  ext i k
  have h : ∀ j l, ∑ s, E.W s i j * ρ j l * star (E.W s k l) =
      ρ j l * (if i = k ∧ j = l then (Fintype.card A : ℂ) else 0) := by
    intro j l
    rw [← E.complete i j k l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, trace, diag, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := S), h]
  by_cases hik : i = k
  · subst hik
    simp only [true_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp [hik]

theorem UnitaryErrorBasis.conjTranspose_mul_self (E : UnitaryErrorBasis A S) (s : S) :
    (E.W s)ᴴ * E.W s = 1 :=
  mem_unitaryGroup_iff'.mp (E.mem s)

end ErrorBasis

end NLQC.Core
