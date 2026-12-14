module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Complex positive semidefiniteness from the real block form

For complex matrices `X`, `Y` (in applications `X` real symmetric and `Y` real antisymmetric, so
that `X + iY` is Hermitian), the block matrix `[[X, -Y], [Y, X]]` is the real form of `X + iY`.
With `J = [1; -i·1]` one has `Jᴴ [[X, -Y], [Y, X]] J = 2 (X + iY)`
(`conjTranspose_fromRows_mul_fromBlocks_mul`), so positive semidefiniteness of the block matrix
implies that of `X + iY` (`posSemidef_add_I_smul_of_fromBlocks`). This lets an integer
positive-semidefiniteness checker for real symmetric matrices certify Hermitian matrices with
Gaussian-integer entries: `realBlockN` is the real block form of integer data on `{0, …, n-1}`
and `posSemidef_of_realBlockN` transfers its positivity to the indexed Hermitian matrix.
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Jᴴ [[X, -Y], [Y, X]] J = 2 (X + iY)` for `J = [1; -i·1]`. -/
theorem conjTranspose_fromRows_mul_fromBlocks_mul (X Y : Matrix n n ℂ) :
    (fromRows (1 : Matrix n n ℂ) ((-Complex.I) • (1 : Matrix n n ℂ)))ᴴ * fromBlocks X (-Y) Y X *
      fromRows (1 : Matrix n n ℂ) ((-Complex.I) • (1 : Matrix n n ℂ)) =
      (2 : ℂ) • (X + Complex.I • Y) := by
  rw [Matrix.mul_assoc, fromBlocks_mul_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  simp only [conjTranspose_one, conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_neg, smul_smul]
  have hI : Complex.I * -Complex.I = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul, neg_smul, neg_neg]
  module

/-- **Positive semidefiniteness from the real block form**: if `[[X, -Y], [Y, X]] ≥ 0`, then
`X + iY ≥ 0`. -/
theorem posSemidef_add_I_smul_of_fromBlocks {X Y : Matrix n n ℂ}
    (h : (fromBlocks X (-Y) Y X).PosSemidef) : (X + Complex.I • Y).PosSemidef := by
  have h2 := h.conjTranspose_mul_mul_same
    (fromRows (1 : Matrix n n ℂ) ((-Complex.I) • (1 : Matrix n n ℂ)))
  rw [conjTranspose_fromRows_mul_fromBlocks_mul] at h2
  have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have h3 := h2.smul hc
  rwa [smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul] at h3

/-- **The real block form** `[[zr, -zi], [zi, zr]]` of integer data on `{0, …, n-1}`, as a kernel on
`{0, …, 2n-1}`. -/
def realBlockN (n : ℕ) (zr zi : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i < n then (if j < n then zr i j else -zi i (j - n))
  else (if j < n then zi (i - n) j else zr (i - n) (j - n))

/-- **Gaussian-integer data from its real block form**: if the real block kernel is positive
semidefinite, so is `(zr (e p) (e q) + i zi (e p) (e q))_{p,q}` for every index map `e` into
`{0, …, n-1}`. -/
theorem posSemidef_of_realBlockN {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι → ℕ)
    (he : ∀ p, e p < n) (zr zi : ℕ → ℕ → ℤ)
    (h : (Matrix.of fun i j : Fin (2 * n) => (realBlockN n zr zi i j : ℂ)).PosSemidef) :
    (Matrix.of fun p q => (zr (e p) (e q) : ℂ) + (zi (e p) (e q) : ℂ) * Complex.I).PosSemidef := by
  let f : ι ⊕ ι → Fin (2 * n) :=
    Sum.elim (fun p => ⟨e p, by have := he p; omega⟩) (fun p => ⟨n + e p, by have := he p; omega⟩)
  let X : Matrix ι ι ℂ := Matrix.of fun p q => (zr (e p) (e q) : ℂ)
  let Y : Matrix ι ι ℂ := Matrix.of fun p q => (zi (e p) (e q) : ℂ)
  have h2 : (Matrix.of fun i j : Fin (2 * n) => (realBlockN n zr zi i j : ℂ)).submatrix f f =
      fromBlocks X (-Y) Y X := by
    ext (p | p) (q | q)
    · rw [fromBlocks_apply₁₁]
      simp [f, X, realBlockN, he]
    · rw [fromBlocks_apply₁₂]
      simp [f, Y, realBlockN, he]
    · rw [fromBlocks_apply₂₁]
      simp [f, Y, realBlockN, he]
    · rw [fromBlocks_apply₂₂]
      simp [f, X, realBlockN]
  have h3 := posSemidef_add_I_smul_of_fromBlocks (h2 ▸ h.submatrix f)
  convert h3 using 1
  ext p q
  simp [X, Y, mul_comm]

end NLQC.Math
