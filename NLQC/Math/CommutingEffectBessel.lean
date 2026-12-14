module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# A Bessel inequality for two commuting families of effects
-/

namespace NLQC.Math

open Matrix Finset
open scoped ComplexOrder

variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

/-- **The sum-of-squares identity** behind `posSemidef_one_add_mul_sub_two_sum_mul`. -/
theorem one_add_mul_sub_two_sum_mul_eq (a b : X → Matrix n n ℂ)
    (hab : ∀ x y, a x * b y = b y * a x) :
    (1 : Matrix n n ℂ) + (∑ x, a x) * (∑ x, b x) - (2 : ℝ) • ∑ x, a x * b x =
      (1 / 4 : ℝ) • ((2 - (∑ x, a x) - ∑ x, b x) * (2 - (∑ x, a x) - ∑ x, b x)) +
      (1 / 8 : ℝ) • ∑ x, ∑ y, (a x - b x - (a y - b y)) * (a x - b x - (a y - b y)) +
      (1 - (Fintype.card X : ℝ) / 4) • ∑ x, (a x - b x) * (a x - b x) +
      ((∑ x, (a x - a x * a x)) + ∑ x, (b x - b x * b x)) := by
  set S := ∑ x, a x with hS
  set T := ∑ x, b x with hT
  have hTS : T * S = S * T := by
    rw [hS, hT, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (hab x y).symm
  have hsq : ∀ x, (a x - b x) * (a x - b x) = a x * a x + b x * b x - (2 : ℝ) • (a x * b x) :=
    fun x => by
      rw [sub_mul, mul_sub, mul_sub, ← hab x x, two_smul]
      abel
  have hD : ∑ x, (a x - b x) = S - T := Finset.sum_sub_distrib _ _
  have hpair : ∑ x, ∑ y, (a x - b x - (a y - b y)) * (a x - b x - (a y - b y)) =
      (2 * (Fintype.card X : ℝ)) • ∑ x, (a x - b x) * (a x - b x) -
        (2 : ℝ) • ((S - T) * (S - T)) := by
    have h1 : ∀ x y, (a x - b x - (a y - b y)) * (a x - b x - (a y - b y)) =
        (a x - b x) * (a x - b x) + (a y - b y) * (a y - b y) -
          ((a x - b x) * (a y - b y) + (a y - b y) * (a x - b x)) := fun x y => by
      noncomm_ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ]
    rw [← Finset.sum_mul_sum, Finset.sum_comm (f := fun x y => (a y - b y) * (a x - b x)),
      ← Finset.sum_mul_sum, hD, ← Finset.smul_sum]
    simp only [← Nat.cast_smul_eq_nsmul ℝ]
    module
  have hsqsum : ∑ x, (a x - b x) * (a x - b x) =
      ∑ x, a x * a x + ∑ x, b x * b x - (2 : ℝ) • ∑ x, a x * b x := by
    simp only [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hpair, hsqsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have e1 : (2 - S - T) * (2 - S - T) =
      (4 : ℝ) • (1 : Matrix n n ℂ) - (4 : ℝ) • S - (4 : ℝ) • T + S * S + T * T +
        (2 : ℝ) • (S * T) := by
    simp only [sub_mul, mul_sub, hTS]
    rw [show (2 : Matrix n n ℂ) = (2 : ℝ) • (1 : Matrix n n ℂ) by
      rw [two_smul, one_add_one_eq_two]]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
    module
  have e2 : (S - T) * (S - T) = S * S + T * T - (2 : ℝ) • (S * T) := by
    simp only [sub_mul, mul_sub, hTS]
    module
  rw [e1, e2]
  module

/-- **Bessel for commuting effects, `m ≤ 4`**: `2 Σ_x a x b x ≤ 1 + (Σ a)(Σ b)`. -/
theorem posSemidef_one_add_mul_sub_two_sum_mul (hX : Fintype.card X ≤ 4)
    (a b : X → Matrix n n ℂ) (ha : ∀ x, (a x).IsHermitian) (hb : ∀ x, (b x).IsHermitian)
    (ha2 : ∀ x, (a x - a x * a x).PosSemidef) (hb2 : ∀ x, (b x - b x * b x).PosSemidef)
    (hab : ∀ x y, a x * b y = b y * a x) :
    ((1 : Matrix n n ℂ) + (∑ x, a x) * (∑ x, b x) - (2 : ℝ) • ∑ x, a x * b x).PosSemidef := by
  have hsqd : ∀ M : Matrix n n ℂ, M.IsHermitian → (M * M).PosSemidef := fun M hM => by
    simpa [hM.eq] using posSemidef_conjTranspose_mul_self M
  have hSh : (∑ x, a x).IsHermitian := isSelfAdjoint_sum _ fun x _ => ha x
  have hTh : (∑ x, b x).IsHermitian := isSelfAdjoint_sum _ fun x _ => hb x
  have h2 : (2 : Matrix n n ℂ).IsHermitian := by
    rw [← one_add_one_eq_two]
    exact isHermitian_one.add isHermitian_one
  have hd : ∀ x, (a x - b x).IsHermitian := fun x => (ha x).sub (hb x)
  rw [one_add_mul_sub_two_sum_mul_eq a b hab]
  have hm : (0 : ℝ) ≤ 1 - (Fintype.card X : ℝ) / 4 := by
    have : (Fintype.card X : ℝ) ≤ 4 := by exact_mod_cast hX
    linarith
  refine ((PosSemidef.add (PosSemidef.add ?_ ?_) ?_)).add
    ((posSemidef_sum _ fun x _ => ha2 x).add (posSemidef_sum _ fun x _ => hb2 x))
  · exact (hsqd _ ((h2.sub hSh).sub hTh)).smul (by norm_num)
  · exact (posSemidef_sum _ fun x _ => posSemidef_sum _ fun y _ =>
      hsqd _ ((hd x).sub (hd y))).smul (by norm_num)
  · exact (posSemidef_sum _ fun x _ => hsqd _ (hd x)).smul hm

end NLQC.Math
