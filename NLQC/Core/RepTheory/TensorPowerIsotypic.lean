module

public import NLQC.Core.RepTheory.SymmetricIsotypic
public import NLQC.Math.KroneckerPi
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

/-!
# Isotypic projectors on `(ℂ^α)^{⊗N}` in the matrix model

Registers of `N` qudits are indexed by `Fin N → α`. The symmetric group acts by permuting the
tensor factors (`factorPermMat σ`, sending `e_q` to `e_{q ∘ σ⁻¹}`, Tau Ceti's convention), and
`U^{⊗N} = NLQC.Math.kroneckerPi fun _ => U`. For a partition `λ ⊢ N` the operator
`isotypicProj α λ = ∑_σ e_λ(σ) π(σ)` of the central idempotent `e_λ`
(`NLQC.RepTheory.isotypicCoeff`) is

* an orthogonal projector: `isotypicProj_mul_self`, `isHermitian_isotypicProj`;
* orthogonal to the others and summing to the identity: `isotypicProj_mul_of_ne`,
  `sum_isotypicProj`, `dotProduct_isotypicProj_of_ne` (ranges are orthogonal for the standard
  Hilbert inner product);
* in the commutant of both actions: `isotypicProj_mul_factorPermMat_comm`,
  `isotypicProj_mul_kroneckerPi_comm`.
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math

variable {α : Type*} [DecidableEq α] {N : ℕ}

/-! ### Permutations of tensor factors -/

/-- The permutation `σ` of the tensor factors as a matrix on `Fin N → α`:
`(π σ)_{p q} = [p = q ∘ σ⁻¹]`, so `π σ e_q = e_{q ∘ σ⁻¹}`. -/
def factorPermMat (σ : Equiv.Perm (Fin N)) : Matrix (Fin N → α) (Fin N → α) ℂ :=
  Matrix.of fun p q => if p = fun i => q (σ.symm i) then 1 else 0

theorem factorPermMat_apply (σ : Equiv.Perm (Fin N)) (p q : Fin N → α) :
    factorPermMat σ p q = if p = fun i => q (σ.symm i) then 1 else 0 := rfl

theorem conjTranspose_factorPermMat (σ : Equiv.Perm (Fin N)) :
    (factorPermMat σ : Matrix (Fin N → α) (Fin N → α) ℂ)ᴴ = factorPermMat σ⁻¹ := by
  ext p q
  simp only [conjTranspose_apply, factorPermMat_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  by_cases h : p = fun i => q (σ i)
  · subst h
    simp
  · have h' : ¬q = fun i => p (σ.symm i) := by
      rintro rfl
      exact h (by simp)
    simp [h, h']

variable [Fintype α]

theorem factorPermMat_mul (σ τ : Equiv.Perm (Fin N)) :
    (factorPermMat σ * factorPermMat τ : Matrix (Fin N → α) (Fin N → α) ℂ) =
      factorPermMat (σ * τ) := by
  ext p q
  simp only [Matrix.mul_apply, factorPermMat_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun i => q (τ.symm i))]
  · simp only [ite_true]
    exact if_congr (by simp [Equiv.Perm.mul_def]) rfl rfl
  · intro r _ hr
    simp [hr]
  · simp

omit [Fintype α] in
theorem factorPermMat_one : (factorPermMat 1 : Matrix (Fin N → α) (Fin N → α) ℂ) = 1 := by
  ext p q
  have h1 : ∀ i, (Equiv.symm (1 : Equiv.Perm (Fin N))) i = i := fun _ => rfl
  simp only [factorPermMat_apply, Matrix.one_apply, h1]

/-- The factor permutations as a monoid homomorphism into the matrices on `Fin N → α`. -/
def factorPermHom (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    Equiv.Perm (Fin N) →* Matrix (Fin N → α) (Fin N → α) ℂ where
  toFun := factorPermMat
  map_one' := factorPermMat_one
  map_mul' σ τ := (factorPermMat_mul σ τ).symm

@[simp]
theorem factorPermHom_apply (σ : Equiv.Perm (Fin N)) :
    factorPermHom α N σ = factorPermMat σ := rfl

theorem factorPermMat_mulVec (σ : Equiv.Perm (Fin N)) (v : (Fin N → α) → ℂ) (p : Fin N → α) :
    (factorPermMat σ *ᵥ v) p = v fun i => p (σ i) := by
  simp only [mulVec, dotProduct, factorPermMat_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single fun i => p (σ i)]
  · simp
  · intro r _ hr
    have : ¬p = fun i => r (σ.symm i) := by
      rintro rfl
      exact hr (by simp)
    simp [this]
  · simp

/-- Permuting the tensor factors commutes with `U^{⊗N}`. -/
theorem kroneckerPi_mul_factorPermMat (U : Matrix α α ℂ) (σ : Equiv.Perm (Fin N)) :
    kroneckerPi (fun _ : Fin N => U) * factorPermMat σ =
      factorPermMat σ * kroneckerPi (fun _ : Fin N => U) := by
  ext p q
  simp only [Matrix.mul_apply, factorPermMat_apply, kroneckerPi_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun i => q (σ.symm i)), Finset.sum_eq_single (fun i => p (σ i))]
  · simp only [ite_true]
    have hp : p = fun i => (fun i => p (σ i)) (σ.symm i) := by simp
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    exact (Equiv.prod_comp σ fun i => U (p i) (q (σ.symm i))).symm.trans (by simp)
  · intro r _ hr
    have : ¬p = fun i => r (σ.symm i) := by
      rintro rfl
      exact hr (by simp)
    simp [this]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

/-! ### The isotypic projectors -/

/-- **The isotypic projector of `λ`** on `(ℂ^α)^{⊗N}`: `P_λ = ∑_σ e_λ(σ) π(σ)` with
`e_λ(σ) = f^λ χ^λ(σ) / N!`. -/
noncomputable def isotypicProj (α : Type*) [Fintype α] [DecidableEq α] (lam : N.Partition) :
    Matrix (Fin N → α) (Fin N → α) ℂ :=
  groupAct (factorPermHom α N) fun σ => (isotypicCoeff lam σ : ℂ)

theorem isotypicProj_def (lam : N.Partition) :
    isotypicProj α lam = ∑ σ, (isotypicCoeff lam σ : ℂ) • factorPermMat σ := rfl

theorem groupConv_cast_isotypicCoeff (lam μ : N.Partition) :
    groupConv (fun σ => (isotypicCoeff lam σ : ℂ)) (fun σ => (isotypicCoeff μ σ : ℂ)) =
      fun σ => ((if lam = μ then isotypicCoeff lam else 0) σ : ℂ) := by
  funext τ
  rw [← groupConv_isotypicCoeff]
  exact (map_groupConv (Rat.castHom ℂ) _ _ τ).symm

theorem isotypicProj_mul (lam μ : N.Partition) :
    isotypicProj α lam * isotypicProj α μ = if lam = μ then isotypicProj α lam else 0 := by
  rw [isotypicProj, isotypicProj, ← groupAct_groupConv, groupConv_cast_isotypicCoeff]
  split_ifs
  · rfl
  · simp only [Pi.zero_apply, Rat.cast_zero]
    exact groupAct_zero _

theorem isotypicProj_mul_self (lam : N.Partition) :
    isotypicProj α lam * isotypicProj α lam = isotypicProj α lam := by
  simp [isotypicProj_mul]

theorem isotypicProj_mul_of_ne {lam μ : N.Partition} (h : lam ≠ μ) :
    isotypicProj α lam * isotypicProj α μ = 0 := by
  simp [isotypicProj_mul, h]

/-- **The isotypic projectors sum to the identity.** -/
theorem sum_isotypicProj :
    ∑ lam : N.Partition, isotypicProj α lam = (1 : Matrix (Fin N → α) (Fin N → α) ℂ) := by
  unfold isotypicProj
  rw [← groupAct_sum, ← groupAct_delta_one (factorPermHom α N) (K := ℂ)]
  congr 1
  funext σ
  rw [Finset.sum_apply]
  have h := congrArg (fun q : ℚ => (q : ℂ)) (sum_isotypicCoeff σ)
  simp only [Rat.cast_sum] at h
  rw [h]
  split_ifs <;> simp

/-- **The isotypic projectors are Hermitian.** -/
theorem isHermitian_isotypicProj (lam : N.Partition) : (isotypicProj α lam).IsHermitian := by
  rw [IsHermitian, isotypicProj_def, conjTranspose_sum]
  simp only [conjTranspose_smul, conjTranspose_factorPermMat, Complex.star_def, map_ratCast]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => by simp [isotypicCoeff_inv]

/-- `P_λ` commutes with every permutation of the tensor factors. -/
theorem isotypicProj_mul_factorPermMat_comm (lam : N.Partition) (σ : Equiv.Perm (Fin N)) :
    isotypicProj α lam * factorPermMat σ = factorPermMat σ * isotypicProj α lam :=
  groupAct_mul_comm (factorPermHom α N) (fun σ τ => by simp [isotypicCoeff_conj]) σ

/-- `P_λ` commutes with `U^{⊗N}`. -/
theorem isotypicProj_mul_kroneckerPi_comm (lam : N.Partition) (U : Matrix α α ℂ) :
    isotypicProj α lam * kroneckerPi (fun _ : Fin N => U) =
      kroneckerPi (fun _ : Fin N => U) * isotypicProj α lam := by
  simp only [isotypicProj_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    kroneckerPi_mul_factorPermMat]

/-- **Orthogonality of the isotypic components** for the standard inner product on
`(Fin N → α) → ℂ`. -/
theorem dotProduct_isotypicProj_of_ne {lam μ : N.Partition} (h : lam ≠ μ)
    (v w : (Fin N → α) → ℂ) :
    star (isotypicProj α lam *ᵥ v) ⬝ᵥ (isotypicProj α μ *ᵥ w) = 0 := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    (isHermitian_isotypicProj lam).eq, isotypicProj_mul_of_ne h, zero_mulVec, dotProduct_zero]

end NLQC.RepTheory
