module

public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Math.KroneckerPi

@[expose] public section

/-!
# Tensor powers of unitary error bases

* `UnitaryErrorBasis.pi`: `W_v = ⊗_j W_{v_j}` on `(Fin N → A)`, labels `Fin N → S`; a Bell
  measurement in this basis is `N` independent Bell measurements, one per factor.
* `UnitaryErrorBasis.unit`: the one-element basis of the one-dimensional space.
-/

namespace NLQC.Core

open Matrix NLQC.Math

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- A double sum over pairs of functions of a product factorizes. -/
theorem sum_sum_prod_pi {L B C : Type} [Fintype L] [DecidableEq L] [Fintype B] [Fintype C]
    (f : L → B → C → ℂ) :
    ∑ x : L → B, ∑ y : L → C, ∏ j, f j (x j) (y j) = ∏ j, ∑ b, ∑ c, f j b c := by
  rw [Fintype.prod_sum fun j b => ∑ c, f j b c]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Fintype.prod_sum fun j c => f j (x j) c).symm

/-- The tensor power `W_v = ⊗_{j} W_{v j}` of a unitary error basis. -/
def UnitaryErrorBasis.pi (E : UnitaryErrorBasis A S) (L : Type) [Fintype L] [DecidableEq L] :
    UnitaryErrorBasis (L → A) (L → S) where
  W v := kroneckerPi fun j => E.W (v j)
  mem v := kroneckerPi_mem_unitaryGroup fun j => E.mem (v j)
  trace_orth s t := by
    simp only [kroneckerPi_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [sum_sum_prod_pi fun j a b => star (E.W (t j) a b) * E.W (s j) a b]
    simp only [E.trace_orth, Finset.prod_ite_zero, Finset.mem_univ, true_implies,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
    by_cases h : s = t
    · simp [h]
    · simp only [h, ↓reduceIte, ite_eq_right_iff]
      intro h'
      exact absurd (funext h') h
  complete i j k l := by
    simp only [kroneckerPi_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (m : L) (s : S) =>
      E.W s (i m) (j m) * star (E.W s (k m) (l m))]
    simp only [E.complete, Finset.prod_ite_zero, Finset.mem_univ, true_implies,
      Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]
    by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp only [h, ↓reduceIte, ite_eq_right_iff]
      intro h'
      exact absurd ⟨funext fun m => (h' m).1, funext fun m => (h' m).2⟩ h

@[simp] theorem UnitaryErrorBasis.pi_W (E : UnitaryErrorBasis A S) (L : Type) [Fintype L]
    [DecidableEq L] (v : L → S) : (E.pi L).W v = kroneckerPi fun j => E.W (v j) := rfl

/-- The one-element unitary error basis of the one-dimensional space. -/
def UnitaryErrorBasis.unit : UnitaryErrorBasis Unit Unit where
  W _ := 1
  mem _ := one_mem _
  trace_orth _ _ := by simp
  complete _ _ _ _ := by simp

end NLQC.Core
