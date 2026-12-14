module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

/-!
# The group algebra on coefficient functions

For a finite group `G`, an element of the group algebra `R[G]` is a coefficient function
`f : G → R`, with product the convolution `(f ⋆ g)(τ) = ∑_σ f(σ) g(σ⁻¹ τ)` (`groupConv`). A monoid
homomorphism `π : G →* A` into an `R`-algebra extends to `groupAct π f = ∑_σ f(σ) • π(σ)`, which is
multiplicative (`groupAct_groupConv`). A class function acts by an element commuting with every
`π(τ)` (`groupAct_mul_comm`). Coefficients can be pushed along ring homomorphisms
(`map_groupConv`).
-/

namespace NLQC.Math

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-- The product of the group algebra on coefficient functions:
`(f ⋆ g)(τ) = ∑_σ f(σ) g(σ⁻¹ τ)`. -/
def groupConv {R : Type*} [Semiring R] (f g : G → R) (τ : G) : R :=
  ∑ σ, f σ * g (σ⁻¹ * τ)

/-- The action of a coefficient function through a monoid homomorphism:
`groupAct π f = ∑_σ f(σ) • π(σ)`. -/
def groupAct {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] (π : G →* A)
    (f : G → K) : A :=
  ∑ σ, f σ • π σ

section Act

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A] (π : G →* A)

@[simp]
theorem groupAct_zero : groupAct π (0 : G → K) = 0 := by
  simp [groupAct]

theorem groupAct_add (f g : G → K) : groupAct π (f + g) = groupAct π f + groupAct π g := by
  simp [groupAct, add_smul, sum_add_distrib]

theorem groupAct_smul (c : K) (f : G → K) : groupAct π (c • f) = c • groupAct π f := by
  simp [groupAct, smul_sum, smul_smul]

theorem groupAct_sum {ι : Type*} (s : Finset ι) (f : ι → G → K) :
    groupAct π (∑ i ∈ s, f i) = ∑ i ∈ s, groupAct π (f i) := by
  simp only [groupAct, Finset.sum_apply, sum_smul]
  exact sum_comm

/-- The unit `δ_1` of the group algebra acts as `1`. -/
theorem groupAct_delta_one [DecidableEq G] :
    groupAct π (fun σ => if σ = 1 then (1 : K) else 0) = 1 := by
  simp [groupAct, ite_smul]

/-- **The action is multiplicative**: `π(f ⋆ g) = π(f) π(g)`. -/
theorem groupAct_groupConv (f g : G → K) :
    groupAct π (groupConv f g) = groupAct π f * groupAct π g := by
  rw [groupAct, groupAct, groupAct, sum_mul_sum]
  simp_rw [groupConv, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine sum_congr rfl fun τ _ => ?_
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, smul_mul_smul_comm]

/-- A class function acts by an element commuting with the group. -/
theorem groupAct_mul_comm {f : G → K} (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ) (τ : G) :
    groupAct π f * π τ = π τ * groupAct π f := by
  simp only [groupAct, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [← Equiv.sum_comp (MulAut.conj τ).toEquiv]
  refine sum_congr rfl fun σ _ => ?_
  change f (τ * σ * τ⁻¹) • (π (τ * σ * τ⁻¹) * π τ) = f σ • (π τ * π σ)
  rw [hf, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- Precomposing a monoid homomorphism with an algebra homomorphism. -/
theorem map_groupAct {B : Type*} [Semiring B] [Algebra K B] (φ : A →ₐ[K] B) (f : G → K) :
    φ (groupAct π f) = groupAct (φ.toMonoidHom.comp π) f := by
  simp [groupAct, map_sum, map_smul]

end Act

theorem map_groupConv {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (f g : G → R)
    (τ : G) : φ (groupConv f g τ) = groupConv (fun σ => φ (f σ)) (fun σ => φ (g σ)) τ := by
  simp [groupConv, map_sum, map_mul]

/-- Convolution is associative. -/
theorem groupConv_assoc {R : Type*} [Semiring R] (f g h : G → R) :
    groupConv (groupConv f g) h = groupConv f (groupConv g h) := by
  funext τ
  simp only [groupConv, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine sum_congr rfl fun ρ _ => ?_
  simp [mul_assoc]

end NLQC.Math
