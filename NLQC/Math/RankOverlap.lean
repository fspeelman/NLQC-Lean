module

public import NLQC.Math.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Overlap of low-rank matrices with flat-Gram matrices

For complex matrices `M W : Matrix m n ℂ` with `Mᴴ M = c • 1`,

  `|Tr(Mᴴ W)|² ≤ c · rank W · ∑ᵢⱼ |Wᵢⱼ|²`
  (`norm_trace_conjTranspose_mul_sq_le_of_flat`).

Read as bipartite vectors (coefficient matrices), `rank W` is the Schmidt rank
of `W`, and the normalized maximally entangled vector `Φ_s` on `ℂ^s ⊗ ℂ^s`, as
well as every vector locally unitarily equivalent to it, has `c = 1/s`. So a
unit vector of Schmidt rank at most `r` has squared overlap at most `r/s` with
`Φ_s` (`norm_trace_conjTranspose_mul_sq_le_of_flat_of_rank_le`).

The proof projects onto the row space of `W` (`rowSpaceProjection`), whose
trace is `rank W`, and applies Cauchy–Schwarz for the Frobenius inner product
(`norm_trace_conjTranspose_mul_sq_le`).
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n]

section Frobenius

/-- `Σᵢⱼ |Aᵢⱼ|² = Re Tr(Aᴴ A)`. -/
theorem sum_norm_sq_eq_re_trace_conjTranspose_mul_self (A : Matrix m n ℂ) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = ((Aᴴ * A).trace).re := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- **Cauchy–Schwarz for the Frobenius inner product**:
`|Tr(Aᴴ B)|² ≤ (Σᵢⱼ |Aᵢⱼ|²)(Σᵢⱼ |Bᵢⱼ|²)`. -/
theorem norm_trace_conjTranspose_mul_sq_le (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  have h := norm_dotProduct_star_sq_le (fun p : m × n => B p.1 p.2) (fun p => A p.1 p.2)
  have he : (fun p : m × n => B p.1 p.2) ⬝ᵥ star (fun p => A p.1 p.2) = (Aᴴ * B).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, trace, diag, Matrix.mul_apply, conjTranspose_apply,
      Pi.star_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rwa [mul_comm] at h

end Frobenius

section RowSpace

variable [DecidableEq n]

/-- The orthogonal projection onto the row space of `W`: the spectral projection
of `Wᴴ W` onto its nonzero eigenvalues. -/
noncomputable def rowSpaceProjection (W : Matrix m n ℂ) : Matrix n n ℂ :=
  let hG := isHermitian_conjTranspose_mul_self W
  (hG.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun j => if hG.eigenvalues j = 0 then (0 : ℂ) else 1) *
      (hG.eigenvectorUnitary : Matrix n n ℂ)ᴴ

private theorem rowSpace_spectral (W : Matrix m n ℂ) :
    let hG := isHermitian_conjTranspose_mul_self W
    Wᴴ * W = (hG.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun j => ((hG.eigenvalues j : ℝ) : ℂ)) *
        (hG.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  intro hG
  conv_lhs => rw [hG.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

private theorem rowSpace_unitary (W : Matrix m n ℂ) :
    let hG := isHermitian_conjTranspose_mul_self W
    (hG.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hG.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (isHermitian_conjTranspose_mul_self W).eigenvectorUnitary.2

/-- The row-space projection is Hermitian. -/
theorem rowSpaceProjection_conjTranspose (W : Matrix m n ℂ) :
    (rowSpaceProjection W)ᴴ = rowSpaceProjection W := by
  simp only [rowSpaceProjection, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3
  funext j
  by_cases h : (isHermitian_conjTranspose_mul_self W).eigenvalues j = 0 <;> simp [h]

/-- The row-space projection is idempotent. -/
theorem rowSpaceProjection_mul_self (W : Matrix m n ℂ) :
    rowSpaceProjection W * rowSpaceProjection W = rowSpaceProjection W := by
  have hU := rowSpace_unitary W
  simp only at hU
  simp only [rowSpaceProjection]
  set U := ((isHermitian_conjTranspose_mul_self W).eigenvectorUnitary : Matrix n n ℂ)
  set D := diagonal (fun j =>
    if (isHermitian_conjTranspose_mul_self W).eigenvalues j = 0 then (0 : ℂ) else 1)
  have hDD : D * D = D := by
    simp only [D, diagonal_mul_diagonal]
    congr 1
    funext j
    split_ifs <;> simp
  calc U * D * Uᴴ * (U * D * Uᴴ) = U * (D * (Uᴴ * U) * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * D * Uᴴ := by rw [hU, Matrix.mul_one, hDD, Matrix.mul_assoc]

/-- The trace of the row-space projection is the rank. -/
theorem trace_rowSpaceProjection (W : Matrix m n ℂ) :
    (rowSpaceProjection W).trace = W.rank := by
  have hU := rowSpace_unitary W
  simp only at hU
  rw [rowSpaceProjection, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal,
    ← rank_conjTranspose_mul_self W,
    (isHermitian_conjTranspose_mul_self W).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `W` is unchanged by the projection onto its row space. -/
theorem mul_rowSpaceProjection (W : Matrix m n ℂ) : W * rowSpaceProjection W = W := by
  have hU := rowSpace_unitary W
  have hG := rowSpace_spectral W
  simp only at hU hG
  set Q := rowSpaceProjection W
  set U := ((isHermitian_conjTranspose_mul_self W).eigenvectorUnitary : Matrix n n ℂ)
  set ev := (isHermitian_conjTranspose_mul_self W).eigenvalues
  -- `Wᴴ W Q = Wᴴ W`
  have hGQ : Wᴴ * W * Q = Wᴴ * W := by
    have hd : diagonal (fun j => ((ev j : ℝ) : ℂ)) *
        diagonal (fun j => if ev j = 0 then (0 : ℂ) else 1) =
          diagonal (fun j => ((ev j : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext j
      split_ifs with h <;> simp [h]
    rw [hG]
    change U * diagonal (fun j => ((ev j : ℝ) : ℂ)) * Uᴴ *
      (U * diagonal (fun j => if ev j = 0 then (0 : ℂ) else 1) * Uᴴ) = _
    calc _ = U * (diagonal (fun j => ((ev j : ℝ) : ℂ)) * (Uᴴ * U) *
          diagonal (fun j => if ev j = 0 then (0 : ℂ) else 1)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, hd]
  have hG1 : Wᴴ * W * (1 - Q) = 0 := by rw [Matrix.mul_sub, hGQ, Matrix.mul_one, sub_self]
  have hzero : (W * (1 - Q))ᴴ * (W * (1 - Q)) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hG1, Matrix.mul_zero]
  have h0 := conjTranspose_mul_self_eq_zero.mp hzero
  rw [Matrix.mul_sub, Matrix.mul_one] at h0
  exact (sub_eq_zero.mp h0).symm

end RowSpace

section Overlap

variable [DecidableEq n]

/-- **Low-rank overlap with a flat-Gram matrix.** If `Mᴴ M = c • 1`, then
`|Tr(Mᴴ W)|² ≤ c · rank W · Σᵢⱼ |Wᵢⱼ|²`. As bipartite vectors: a vector of Schmidt
rank `r` has squared overlap at most `c r ‖W‖²` with `M`; for the normalized
maximally entangled vector on `ℂ^s ⊗ ℂ^s`, `c = 1/s`. -/
theorem norm_trace_conjTranspose_mul_sq_le_of_flat {M W : Matrix m n ℂ} {c : ℝ}
    (hM : Mᴴ * M = (c : ℂ) • 1) :
    ‖(Mᴴ * W).trace‖ ^ 2 ≤ c * W.rank * ∑ i, ∑ j, ‖W i j‖ ^ 2 := by
  set Q := rowSpaceProjection W
  have hQ : Qᴴ = Q := rowSpaceProjection_conjTranspose W
  have hQQ : Q * Q = Q := rowSpaceProjection_mul_self W
  -- `Tr(Mᴴ W) = Tr((M Q)ᴴ W)`
  have htr : (Mᴴ * W).trace = ((M * Q)ᴴ * W).trace := by
    conv_lhs => rw [← mul_rowSpaceProjection W]
    rw [conjTranspose_mul, hQ, ← Matrix.mul_assoc, trace_mul_cycle, Matrix.mul_assoc]
  -- `‖M Q‖² = c · rank W`
  have hnorm : ∑ i, ∑ j, ‖(M * Q) i j‖ ^ 2 = c * W.rank := by
    rw [sum_norm_sq_eq_re_trace_conjTranspose_mul_self, conjTranspose_mul, hQ,
      Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hQQ, trace_smul, trace_rowSpaceProjection, smul_eq_mul]
    simp
  have h := norm_trace_conjTranspose_mul_sq_le (M * Q) W
  rw [hnorm, ← htr] at h
  exact h

/-- The overlap bound with a Schmidt-rank cap `r`. -/
theorem norm_trace_conjTranspose_mul_sq_le_of_flat_of_rank_le {M W : Matrix m n ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hM : Mᴴ * M = (c : ℂ) • 1) {r : ℕ} (hr : W.rank ≤ r) :
    ‖(Mᴴ * W).trace‖ ^ 2 ≤ c * r * ∑ i, ∑ j, ‖W i j‖ ^ 2 := by
  refine (norm_trace_conjTranspose_mul_sq_le_of_flat hM).trans ?_
  have hs : 0 ≤ ∑ i, ∑ j, ‖W i j‖ ^ 2 := by positivity
  have : (W.rank : ℝ) ≤ r := by exact_mod_cast hr
  gcongr

end Overlap

end NLQC.Math
