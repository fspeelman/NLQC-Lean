module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal

@[expose] public section

/-!
# Complex permutation matrices

A **complex permutation matrix** has exactly one nonzero entry, of modulus one, in each row and
each column: `P i j = φᵢ` if `j = π i` and `0` otherwise, for a bijection `π` and unit phases `φ`
(`IsComplexPerm`). Multiplying by `P` on the left permutes the rows and rescales them by
phases (`IsComplexPerm.mul_apply`). Complex permutations are closed under products
(`IsComplexPerm.mul`) and conjugate transposes, and they are unitary.

Source of the terminology: Yu–Griffiths–Cohen, arXiv:1109.5013v2, Sec. III (`eqn14`).
-/

namespace NLQC.Math

open Matrix

variable {m n k : Type*}

/-- The complex permutation matrix with bijection `π` and phases `φ`:
`P i j = φᵢ` if `j = π i`, else `0`. -/
def complexPermMatrix [DecidableEq n] (π : m ≃ n) (φ : m → ℂ) : Matrix m n ℂ :=
  of fun i j => if j = π i then φ i else 0

/-- `P` is a complex permutation matrix: one unit-modulus entry in each row and column. -/
def IsComplexPerm [DecidableEq n] (P : Matrix m n ℂ) : Prop :=
  ∃ (π : m ≃ n) (φ : m → ℂ), (∀ i, ‖φ i‖ = 1) ∧ P = complexPermMatrix π φ

theorem complexPermMatrix_mul_apply [Fintype n] [DecidableEq n] (π : m ≃ n) (φ : m → ℂ)
    (A : Matrix n k ℂ) (i : m) (j : k) :
    (complexPermMatrix π φ * A) i j = φ i * A (π i) j := by
  simp [complexPermMatrix, Matrix.mul_apply, ite_mul]

theorem isComplexPerm_complexPermMatrix [DecidableEq n] (π : m ≃ n) {φ : m → ℂ}
    (hφ : ∀ i, ‖φ i‖ = 1) : IsComplexPerm (complexPermMatrix π φ) :=
  ⟨π, φ, hφ, rfl⟩

/-- A diagonal matrix of phases is a complex permutation matrix. -/
theorem isComplexPerm_diagonal [DecidableEq m] {d : m → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    IsComplexPerm (diagonal d) := by
  refine ⟨Equiv.refl m, d, hd, ?_⟩
  ext i j
  simp only [complexPermMatrix, of_apply, Equiv.refl_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem complexPermMatrix_mul_complexPermMatrix [Fintype n] [DecidableEq n] [DecidableEq k]
    (π : m ≃ n) (φ : m → ℂ) (τ : n ≃ k) (ψ : n → ℂ) :
    complexPermMatrix π φ * complexPermMatrix τ ψ =
      complexPermMatrix (π.trans τ) fun i => φ i * ψ (π i) := by
  ext i j
  rw [complexPermMatrix_mul_apply]
  simp only [complexPermMatrix, of_apply, Equiv.trans_apply]
  by_cases h : j = τ (π i) <;> simp [h]

theorem complexPermMatrix_mul_diagonal [Fintype n] [DecidableEq n] (π : m ≃ n) (φ : m → ℂ)
    (d : n → ℂ) :
    complexPermMatrix π φ * diagonal d = complexPermMatrix π fun i => φ i * d (π i) := by
  ext i j
  rw [mul_diagonal]
  simp only [complexPermMatrix, of_apply]
  by_cases h : j = π i
  · subst h; simp
  · simp [h]

/-- Products of complex permutation matrices are complex permutation matrices. -/
theorem IsComplexPerm.mul [Fintype n] [DecidableEq n] [DecidableEq k] {P : Matrix m n ℂ}
    {Q : Matrix n k ℂ} (hP : IsComplexPerm P) (hQ : IsComplexPerm Q) : IsComplexPerm (P * Q) := by
  obtain ⟨π, φ, hφ, rfl⟩ := hP
  obtain ⟨τ, ψ, hψ, rfl⟩ := hQ
  rw [complexPermMatrix_mul_complexPermMatrix]
  exact isComplexPerm_complexPermMatrix _ fun i => by rw [norm_mul, hφ, hψ, one_mul]

theorem star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

/-- The conjugate transpose of a complex permutation matrix. -/
theorem conjTranspose_complexPermMatrix [DecidableEq m] [DecidableEq n] (π : m ≃ n)
    (φ : m → ℂ) :
    (complexPermMatrix π φ)ᴴ = complexPermMatrix π.symm fun j => star (φ (π.symm j)) := by
  ext j i
  simp only [conjTranspose_apply, complexPermMatrix, of_apply]
  by_cases h : i = π.symm j
  · subst h; simp
  · have : j ≠ π i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
    simp [h, this]

theorem IsComplexPerm.conjTranspose [DecidableEq m] [DecidableEq n] {P : Matrix m n ℂ}
    (hP : IsComplexPerm P) : IsComplexPerm Pᴴ := by
  obtain ⟨π, φ, hφ, rfl⟩ := hP
  rw [conjTranspose_complexPermMatrix]
  exact isComplexPerm_complexPermMatrix _ fun j => by rw [norm_star, hφ]

/-- A complex permutation matrix is unitary: `P Pᴴ = 1`. -/
theorem IsComplexPerm.mul_conjTranspose_self [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m n ℂ} (hP : IsComplexPerm P) : P * Pᴴ = 1 := by
  obtain ⟨π, φ, hφ, rfl⟩ := hP
  rw [conjTranspose_complexPermMatrix, complexPermMatrix_mul_complexPermMatrix]
  ext i j
  simp only [complexPermMatrix, of_apply, Equiv.self_trans_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact mul_star_self_of_norm_eq_one (hφ _)
  · simp [h, Ne.symm h]

/-- A complex permutation matrix is unitary: `Pᴴ P = 1`. -/
theorem IsComplexPerm.conjTranspose_mul_self [Fintype m] [DecidableEq m] [DecidableEq n]
    {P : Matrix m n ℂ} (hP : IsComplexPerm P) : Pᴴ * P = 1 := by
  have := hP.conjTranspose.mul_conjTranspose_self
  rwa [conjTranspose_conjTranspose] at this

end NLQC.Math
