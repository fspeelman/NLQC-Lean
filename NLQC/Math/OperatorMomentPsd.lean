module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order
public import NLQC.Math.OperatorGram

@[expose] public section

/-!
# Operator-valued moment matrices

The basic positivity fact behind sum-of-squares (moment-matrix) certificates with matrix-valued
coefficients: for any family of operators `L_j` on `ℂ^H` and any positive semidefinite block
matrix `M = [M_{jj'}]` with blocks on `ℂ^R`,

`Σ_{j, j'} L_j† L_{j'} ⊗ M_{jj'} ≥ 0`

(`posSemidef_sum_conjTranspose_mul_kronecker`). Indeed the sum is `V† (M ⊗ 1_H) V` for the
stacked operator `V = Σ_j |j⟩ ⊗ (L_j ⊗ 1_R)`. The block `M_{jj'}` is
`r, r' ↦ M (j, r) (j', r')` (`NLQC.Math.blockOf`, from `NLQC.Math.OperatorGram`).
-/

namespace NLQC.Math

open Matrix
open scoped Kronecker ComplexOrder

variable {J H R : Type*} [Fintype J] [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

/-- **Operator-valued moment matrices are positive**: `Σ_{j,j'} L_j† L_{j'} ⊗ M_{jj'} ≥ 0` for
`M ≥ 0`. -/
theorem posSemidef_sum_conjTranspose_mul_kronecker (L : J → Matrix H H ℂ)
    {M : Matrix (J × R) (J × R) ℂ} (hM : M.PosSemidef) :
    (∑ j, ∑ j', ((L j)ᴴ * L j') ⊗ₖ blockOf M j j').PosSemidef := by
  classical
  set V : Matrix ((J × R) × H) (H × R) ℂ :=
    of fun p q => if p.1.2 = q.2 then L p.1.1 p.2 q.1 else 0 with hV
  have hMt : (M ⊗ₖ (1 : Matrix H H ℂ)).PosSemidef := hM.kronecker PosSemidef.one
  have h := hMt.conjTranspose_mul_mul_same V
  convert h using 1
  ext ⟨h, r⟩ ⟨h', r'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, blockOf, of_apply, Matrix.mul_apply,
    conjTranspose_apply, hV, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun h₁ _ => ?_
  ring

end NLQC.Math
