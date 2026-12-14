module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Monomial matrices as functions

`monoMat σ φ` is the matrix with entry `φ y` in row `σ y` of column `y` and `0` elsewhere,
i.e. `|y⟩ ↦ φ y |σ y⟩`. Products, Kronecker products, scalar multiples and adjoints of such
matrices are again of this form (`monoMat_mul`, `monoMat_kronecker`, `smul_monoMat`,
`star_monoMat`), so identities between products of shifts, diagonal phases and permutations
reduce to identities between functions. For a permutation and unimodular phases the matrix is
unitary (`monoMat_mem_unitaryGroup`).
-/

namespace NLQC.Math

open Matrix
open scoped Kronecker

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The monomial matrix `|y⟩ ↦ φ y |σ y⟩`. -/
def monoMat [Zero R] (σ : ι → ι) (φ : ι → R) : Matrix ι ι R :=
  of fun x y => if x = σ y then φ y else 0

theorem monoMat_apply [Zero R] (σ : ι → ι) (φ : ι → R) (x y : ι) :
    monoMat σ φ x y = if x = σ y then φ y else 0 := rfl

theorem monoMat_mul [Fintype ι] [NonUnitalNonAssocSemiring R] (σ τ : ι → ι) (φ ψ : ι → R) :
    monoMat σ φ * monoMat τ ψ = monoMat (σ ∘ τ) (fun y => φ (τ y) * ψ y) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ y)]
  · simp only [monoMat_apply, ite_true, Function.comp_apply]
    split_ifs <;> simp
  · intro z _ hz
    simp [monoMat_apply, hz]
  · simp

theorem monoMat_id [Zero R] (φ : ι → R) : monoMat id φ = diagonal φ := by
  ext x y
  simp only [monoMat_apply, diagonal_apply, id_eq]
  split_ifs with h <;> simp [h]

theorem monoMat_id_one [MulZeroOneClass R] : monoMat (id : ι → ι) (fun _ => (1 : R)) = 1 := by
  rw [monoMat_id, ← diagonal_one]

theorem smul_monoMat [MulZeroClass R] (c : R) (σ : ι → ι) (φ : ι → R) :
    c • monoMat σ φ = monoMat σ (fun y => c * φ y) := by
  ext x y
  simp only [Matrix.smul_apply, monoMat_apply, smul_eq_mul]
  split_ifs <;> simp

theorem monoMat_kronecker [MulZeroClass R] (σ : ι → ι) (φ : ι → R) (σ' : κ → κ) (φ' : κ → R) :
    monoMat σ φ ⊗ₖ monoMat σ' φ' =
      monoMat (Prod.map σ σ') (fun y => φ y.1 * φ' y.2) := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [kroneckerMap_apply, monoMat_apply, Prod.map_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem star_monoMat [NonUnitalNonAssocSemiring R] [StarRing R] (e : ι ≃ ι) (φ : ι → R) :
    star (monoMat e φ) = monoMat e.symm (fun y => star (φ (e.symm y))) := by
  ext x y
  simp only [star_apply, monoMat_apply]
  by_cases h : y = e x
  · subst h; simp
  · have h' : x ≠ e.symm y := fun h'' => h (by rw [h'', Equiv.apply_symm_apply])
    simp [h, h']

theorem monoMat_congr [Zero R] {σ σ' : ι → ι} {φ φ' : ι → R} (hσ : ∀ y, σ y = σ' y)
    (hφ : ∀ y, φ y = φ' y) : monoMat σ φ = monoMat σ' φ' := by
  rw [funext hσ, funext hφ]

/-- The adjoint for a bijection given by an explicit inverse `τ`. -/
theorem star_monoMat' [NonUnitalNonAssocSemiring R] [StarRing R] {σ τ : ι → ι}
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x) (φ : ι → R) :
    star (monoMat σ φ) = monoMat τ (fun y => star (φ (τ y))) := by
  ext x y
  simp only [star_apply, monoMat_apply]
  by_cases h : y = σ x
  · subst h; simp [hτσ]
  · have h' : x ≠ τ y := fun h'' => h (by rw [h'', hστ])
    simp [h, h']

theorem monoMat_mul_apply [Fintype ι] [NonUnitalNonAssocSemiring R] {σ τ : ι → ι}
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x) (φ : ι → R) (A : Matrix ι ι R)
    (x y : ι) : (monoMat σ φ * A) x y = φ (τ x) * A (τ x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ x)]
  · simp [monoMat_apply, hστ]
  · intro z _ hz
    have : x ≠ σ z := fun h => hz (by rw [h, hτσ])
    simp [monoMat_apply, this]
  · simp

theorem mul_monoMat_apply [Fintype ι] [NonUnitalNonAssocSemiring R] (σ : ι → ι) (φ : ι → R)
    (A : Matrix ι ι R) (x y : ι) : (A * monoMat σ φ) x y = A x (σ y) * φ y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
  · simp [monoMat_apply]
  · intro z _ hz
    simp [monoMat_apply, hz]
  · simp

/-- A permutation with unimodular phases is unitary. -/
theorem monoMat_mem_unitaryGroup [Fintype ι] [CommRing R] [StarRing R] (e : ι ≃ ι) {φ : ι → R}
    (hφ : ∀ y, star (φ y) * φ y = 1) : monoMat e φ ∈ unitaryGroup ι R := by
  rw [mem_unitaryGroup_iff', star_monoMat, monoMat_mul, ← monoMat_id_one]
  refine monoMat_congr (fun y => by simp) fun y => ?_
  simp [hφ]

end NLQC.Math
