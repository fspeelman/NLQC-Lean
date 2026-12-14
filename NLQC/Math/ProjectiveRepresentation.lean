module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Monomial matrices and unitary projective representations

* `monomialMatrix σ φ = ∑ⱼ φ(j) |σ j⟩⟨j|` for a permutation `σ`; it is unitary when every
  `|φ(j)| = 1` (`monomialMatrix_mem_unitaryGroup`), and monomial matrices multiply by
  composing the permutations (`monomialMatrix_mul`).
* `UnitaryProjectiveRep G n`: unitaries `V g` on `ℂⁿ` indexed by a (possibly non-Abelian)
  group `G`, normalized by `V 1 = 1`, with a unit-modulus factor system `λ`:
  `V g * V h = λ(g, h) • V (g * h)`.
  The factor system is a normalized 2-cocycle on nonzero spaces
  (`factor_mul_factor`, `factor_one_left`, `factor_one_right`).
  `twist_smul_mul_eq` is the identity
  `λ(k, j⁻¹)/λ(j⁻¹, j) • V (k j⁻¹) V j = V k`, which holds on every space.
* Examples: linear unitary representations (`ofHom`, trivial factor system) and the
  permutation representation of `Equiv.Perm n` (`permRep`).
-/

namespace NLQC.Math

open Matrix

section Monomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The monomial matrix `∑ⱼ φ(j) |σ j⟩⟨j|`. -/
def monomialMatrix (σ : Equiv.Perm n) (φ : n → ℂ) : Matrix n n ℂ :=
  of fun i j => if i = σ j then φ j else 0

omit [Fintype n] in
theorem monomialMatrix_apply (σ : Equiv.Perm n) (φ : n → ℂ) (i j : n) :
    monomialMatrix σ φ i j = if i = σ j then φ j else 0 := rfl

theorem conjTranspose_monomialMatrix_mul_self (σ : Equiv.Perm n) (φ : n → ℂ) :
    (monomialMatrix σ φ)ᴴ * monomialMatrix σ φ = diagonal fun j => star (φ j) * φ j := by
  ext j j'
  simp only [Matrix.mul_apply, conjTranspose_apply, monomialMatrix_apply, diagonal_apply]
  rw [Finset.sum_eq_single (σ j)]
  · by_cases h : j = j'
    · subst h
      simp
    · simp [h, σ.injective.ne h]
  · intro i _ hi
    simp [hi]
  · simp

/-- A monomial matrix with unit-modulus entries is unitary. -/
theorem monomialMatrix_mem_unitaryGroup (σ : Equiv.Perm n) {φ : n → ℂ}
    (hφ : ∀ j, ‖φ j‖ = 1) : monomialMatrix σ φ ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_monomialMatrix_mul_self]
  have h : ∀ j, star (φ j) * φ j = 1 := fun j => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hφ j]
    norm_num
  rw [show (fun j => star (φ j) * φ j) = fun _ => (1 : ℂ) from funext h, diagonal_one]

/-- Monomial matrices multiply by composing their permutations. -/
theorem monomialMatrix_mul (σ τ : Equiv.Perm n) (φ ψ : n → ℂ) :
    monomialMatrix σ φ * monomialMatrix τ ψ =
      monomialMatrix (σ * τ) fun j => φ (τ j) * ψ j := by
  ext i k
  simp only [Matrix.mul_apply, monomialMatrix_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ k)]
  · by_cases h : i = σ (τ k) <;> simp [h]
  · intro j _ hj
    simp [hj]
  · simp

end Monomial

section Unitary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a nonzero space, a unitary determines the scalar multiplying it. -/
theorem eq_of_smul_eq_smul_of_mem_unitaryGroup [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) {a b : ℂ} (h : a • U = b • U) : a = b := by
  have h1 : a • (1 : Matrix n n ℂ) = b • 1 := by
    have := congrArg (fun X => star U * X) h
    simpa only [Matrix.mul_smul, mem_unitaryGroup_iff'.mp hU] using this
  obtain ⟨i⟩ := ‹Nonempty n›
  simpa using congrFun (congrFun h1 i) i

end Unitary

/-- A **unitary projective representation** of a group `G` on `ℂⁿ` with a normalized
unit-modulus factor system: `V g * V h = λ(g, h) • V (g * h)` and `V 1 = 1`. -/
structure UnitaryProjectiveRep (G n : Type*) [Group G] [Fintype n] [DecidableEq n] where
  /-- The representing unitaries `V g`. -/
  toFun : G → Matrix n n ℂ
  /-- The factor system `λ(g, h)`. -/
  factor : G → G → ℂ
  mem_unitaryGroup : ∀ g, toFun g ∈ unitaryGroup n ℂ
  map_one : toFun 1 = 1
  map_mul : ∀ g h, toFun g * toFun h = factor g h • toFun (g * h)
  norm_factor : ∀ g h, ‖factor g h‖ = 1

namespace UnitaryProjectiveRep

variable {G n : Type*} [Group G] [Fintype n] [DecidableEq n]

instance : CoeFun (UnitaryProjectiveRep G n) fun _ => G → Matrix n n ℂ := ⟨toFun⟩

variable (V : UnitaryProjectiveRep G n)

theorem conjTranspose_mul_self (g : G) : (V g)ᴴ * V g = 1 := by
  have := V.mem_unitaryGroup g
  rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this

theorem factor_ne_zero (g h : G) : V.factor g h ≠ 0 := by
  intro h0
  have := V.norm_factor g h
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- `V g⁻¹ V g = λ(g⁻¹, g) I`. -/
theorem inv_mul (g : G) : V g⁻¹ * V g = V.factor g⁻¹ g • (1 : Matrix n n ℂ) := by
  rw [V.map_mul, inv_mul_cancel, V.map_one]

/-- **The twist identity** `λ(k, j⁻¹)/λ(j⁻¹, j) • V (k j⁻¹) V j = V k`: the product
`V k V j⁻¹ V j` evaluated in the two possible orders. -/
theorem twist_smul_mul_eq (k j : G) :
    (V.factor k j⁻¹ / V.factor j⁻¹ j) • (V (k * j⁻¹) * V j) = V k := by
  have h1 : V k * V j⁻¹ * V j = V.factor k j⁻¹ • (V (k * j⁻¹) * V j) := by
    rw [V.map_mul, Matrix.smul_mul]
  have h2 : V k * V j⁻¹ * V j = V.factor j⁻¹ j • V k := by
    rw [Matrix.mul_assoc, V.inv_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← h1, h2, smul_smul,
    inv_mul_cancel₀ (V.factor_ne_zero _ _), one_smul]

/-- `λ(1, h) = 1` on a nonzero space. -/
theorem factor_one_left [Nonempty n] (h : G) : V.factor 1 h = 1 := by
  have h1 : V.factor 1 h • V h = (1 : ℂ) • V h := by
    have := V.map_mul 1 h
    rw [V.map_one, Matrix.one_mul, one_mul] at this
    rw [one_smul]
    exact this.symm
  exact eq_of_smul_eq_smul_of_mem_unitaryGroup (V.mem_unitaryGroup h) h1

/-- `λ(g, 1) = 1` on a nonzero space. -/
theorem factor_one_right [Nonempty n] (g : G) : V.factor g 1 = 1 := by
  have h1 : V.factor g 1 • V g = (1 : ℂ) • V g := by
    have := V.map_mul g 1
    rw [V.map_one, Matrix.mul_one, mul_one] at this
    rw [one_smul]
    exact this.symm
  exact eq_of_smul_eq_smul_of_mem_unitaryGroup (V.mem_unitaryGroup g) h1

/-- **The 2-cocycle identity** `λ(g, h) λ(gh, k) = λ(h, k) λ(g, hk)` on a nonzero space. -/
theorem factor_mul_factor [Nonempty n] (g h k : G) :
    V.factor g h * V.factor (g * h) k = V.factor h k * V.factor g (h * k) := by
  have h1 : V g * V h * V k = (V.factor g h * V.factor (g * h) k) • V (g * h * k) := by
    rw [V.map_mul, Matrix.smul_mul, V.map_mul, smul_smul]
  have h2 : V g * (V h * V k) = (V.factor h k * V.factor g (h * k)) • V (g * h * k) := by
    rw [V.map_mul, Matrix.mul_smul, V.map_mul, smul_smul, mul_assoc]
  rw [Matrix.mul_assoc, h2] at h1
  exact (eq_of_smul_eq_smul_of_mem_unitaryGroup (V.mem_unitaryGroup _) h1).symm

/-- A linear unitary representation, with the trivial factor system. -/
def ofHom (ρ : G →* unitaryGroup n ℂ) : UnitaryProjectiveRep G n where
  toFun g := ρ g
  factor _ _ := 1
  mem_unitaryGroup g := (ρ g).2
  map_one := by rw [_root_.map_one]; rfl
  map_mul g h := by rw [one_smul, _root_.map_mul]; rfl
  norm_factor _ _ := norm_one

/-- The permutation representation `σ ↦ ∑ⱼ |σ j⟩⟨j|` of `Equiv.Perm n` (for instance the
symmetric group `S₃` on `ℂ³`), with the trivial factor system. -/
def permRep (n : Type*) [Fintype n] [DecidableEq n] : UnitaryProjectiveRep (Equiv.Perm n) n where
  toFun σ := monomialMatrix σ fun _ => 1
  factor _ _ := 1
  mem_unitaryGroup σ := monomialMatrix_mem_unitaryGroup σ fun _ => norm_one
  map_one := by
    ext i j
    by_cases h : i = j <;> simp [monomialMatrix_apply, Matrix.one_apply, h]
  map_mul σ τ := by rw [monomialMatrix_mul, one_smul, mul_one]
  norm_factor _ _ := norm_one

end UnitaryProjectiveRep

end NLQC.Math
