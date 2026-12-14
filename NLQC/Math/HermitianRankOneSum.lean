module

public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

/-!
# Hermitian matrices as sums of rank-one projections

For a Hermitian matrix `A` with eigenvalues `λ_i` and orthonormal eigenvectors `u_i`
(`Matrix.IsHermitian.eigenvectorBasis`), `A = Σ_i λ_i |u_i⟩⟨u_i|`
(`IsHermitian.eq_sum_smul_vecMulVec`). For a density matrix (positive semidefinite, unit
trace) the weights are nonnegative and sum to one (`PosSemidef.exists_sum_smul_vecMulVec`): every
density matrix is a finite convex combination of pure states.
-/

namespace NLQC.Math

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Spectral decomposition as a sum of rank-one matrices**: `A = Σ_i λ_i |u_i⟩⟨u_i|`. -/
theorem IsHermitian.eq_sum_smul_vecMulVec {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) •
      vecMulVec ⇑(hA.eigenvectorBasis i) (star ⇑(hA.eigenvectorBasis i)) := by
  conv_lhs => rw [hA.spectral_theorem]
  ext a b
  simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply,
    diagonal_apply, Matrix.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

open scoped ComplexOrder

/-- **A density matrix is a convex combination of pure states**: for `ρ ≥ 0` with `Tr ρ = 1`
there are weights `w_i ≥ 0` with `Σ w_i = 1` and unit vectors `u_i` with
`ρ = Σ_i w_i |u_i⟩⟨u_i|`. -/
theorem PosSemidef.exists_sum_smul_vecMulVec {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    ∃ (w : n → ℝ) (u : n → n → ℂ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧ ρ = ∑ i, (w i : ℂ) • vecMulVec (u i) (star (u i)) := by
  refine ⟨hρ.1.eigenvalues, fun i => ⇑(hρ.1.eigenvectorBasis i), hρ.eigenvalues_nonneg, ?_,
    fun i => ?_, IsHermitian.eq_sum_smul_vecMulVec hρ.1⟩
  · have h := hρ.1.trace_eq_sum_eigenvalues
    rw [hρ1] at h
    have := congrArg Complex.re h
    simpa using this.symm
  · have h := (hρ.1.eigenvectorBasis.orthonormal).1 i
    have h2 : (inner ℂ (hρ.1.eigenvectorBasis i) (hρ.1.eigenvectorBasis i) : ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    rw [← h2, dotProduct_comm]

end NLQC.Math
