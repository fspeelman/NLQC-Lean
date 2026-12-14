module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Quadratic-form bounds on eigenvalues

* `norm_dotProduct_star_sq_le`: Cauchy–Schwarz for `x ⬝ᵥ star y`, with the
  squared norms written as finite sums.
* `IsHermitian.eigenvalues_le_of_forall`: if `re (u† A u) ≤ c` for every unit
  vector `u`, every eigenvalue of the Hermitian matrix `A` is at most `c`.
-/

namespace NLQC.Math

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

/-- **Cauchy–Schwarz** for finite sums: `‖x ⬝ᵥ star y‖² ≤ (∑ ‖xᵢ‖²)(∑ ‖yᵢ‖²)`. -/
theorem norm_dotProduct_star_sq_le (x y : n → 𝕜) :
    ‖x ⬝ᵥ star y‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := 𝕜) (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_toLp_toLp] at h
  have hx := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)
  have hy := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 y)
  rw [← hx, ← hy, ← mul_pow, mul_comm ‖WithLp.toLp 2 x‖]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable [DecidableEq n]

/-- **Eigenvalues from quadratic forms.** If `re (u† A u) ≤ c` for every unit
vector `u`, then every eigenvalue of the Hermitian matrix `A` is at most `c`. -/
theorem IsHermitian.eigenvalues_le_of_forall {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ}
    (h : ∀ u : n → 𝕜, ∑ i, ‖u i‖ ^ 2 = 1 → RCLike.re (star u ⬝ᵥ A *ᵥ u) ≤ c) (i : n) :
    hA.eigenvalues i ≤ c := by
  rw [hA.eigenvalues_eq]
  refine h _ ?_
  have := EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis i)
  rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow] at this
  exact this.symm

end NLQC.Math
