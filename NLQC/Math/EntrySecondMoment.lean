module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Entry bounds and second moments of matrix entries

* `norm_apply_le_l2_opNorm`: every entry of a matrix is bounded by its operator norm.
* `normSq_sub_normSq_le_two_mul`: `|x|² − |y|² ≤ 2|x − y|` for `|x|, |y| ≤ 1`.
* `sum_sum_mul_star_sum`: the second moment of a bilinear pairing,
  `∑_l ∑_k |∑_c r_{lc} s_{kc}|² = ∑_{c,c'} (∑_l r_{lc} r̄_{lc'}) (∑_k s_{kc} s̄_{kc'})`.
-/

namespace NLQC.Math

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Every entry of a matrix is bounded by its operator norm. -/
theorem norm_apply_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (EuclideanSpace.single j 1)
  have h1 : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le ((EuclideanSpace.equiv m ℂ).symm
    (A *ᵥ (EuclideanSpace.single j (1 : ℂ)))) i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-- `|x|² − |y|² ≤ 2|x − y|` for `|x|, |y| ≤ 1`. -/
theorem normSq_sub_normSq_le_two_mul {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Complex.normSq x - Complex.normSq y ≤ 2 * ‖x - y‖ := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h := norm_sub_norm_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y)]

/-- `∑_l ∑_k |∑_c r_{lc} s_{kc}|² = ∑_{c,c'} (∑_l r_{lc} r̄_{lc'}) (∑_k s_{kc} s̄_{kc'})`. -/
theorem sum_sum_mul_star_sum {Q ι : Type*} [Fintype Q] [Fintype ι] (r s : Q → ι → ℂ) :
    ∑ l, ∑ k, (∑ c, r l c * s k c) * star (∑ c, r l c * s k c) =
      ∑ c, ∑ c', (∑ l, r l c * star (r l c')) * (∑ k, s k c * star (s k c')) := by
  calc _ = ∑ l, ∑ k, ∑ c, ∑ c', r l c * star (r l c') * (s k c * star (s k c')) := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [star_mul']
        ring
    _ = ∑ l, ∑ c, ∑ c', ∑ k, r l c * star (r l c') * (s k c * star (s k c')) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ c', ∑ l, ∑ k, r l c * star (r l c') * (s k c * star (s k c')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_mul_sum]

end NLQC.Math
