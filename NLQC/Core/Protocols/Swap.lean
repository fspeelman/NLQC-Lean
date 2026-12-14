module

public import NLQC.Core.Protocols.Composition

@[expose] public section

/-!
# Exchanging the two laboratories

`SharedMeasurement.swap` exchanges the roles of Alice and Bob. Its branches are
the original branches with both tensor factors exchanged (`branch_swap`), so a
byproduct form for `U` becomes a byproduct form for the exchanged target
(`ByproductForm.swap`). This gives the symmetric versions of the protocol
bounds.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

variable {ιA ιB ρA ρB σA σB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- Exchange the tensor factors of an operator on `ιA × ιB`. -/
def swapFactors (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix (ιB × ιA) (ιB × ιA) ℂ :=
  U.submatrix Prod.swap Prod.swap

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
theorem swapFactors_kronecker (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    swapFactors (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp [swapFactors, mul_comm]

omit [DecidableEq ιA] [DecidableEq ιB] in
theorem swapFactors_mul (U V : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    swapFactors (U * V) = swapFactors U * swapFactors V := by
  simpa [swapFactors] using
    (submatrix_mul_equiv U V (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA)
      (Equiv.prodComm ιB ιA)).symm

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
theorem swapFactors_smul (c : ℂ) (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    swapFactors (c • U) = c • swapFactors U := rfl

theorem swapFactors_mem_unitaryGroup {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) : swapFactors U ∈ unitaryGroup (ιB × ιA) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU ⊢
  have h := congrArg swapFactors hU
  rw [swapFactors_mul] at h
  rw [swapFactors, swapFactors, swapFactors, submatrix_one _ Prod.swap_injective] at h
  rwa [swapFactors, conjTranspose_submatrix]

namespace SharedMeasurement

/-- The same measurement with the two laboratories exchanged. -/
def swap (M : SharedMeasurement ιA ιB ρA ρB σA σB) : SharedMeasurement ιB ιA ρB ρA σB σA where
  resource q := M.resource q.swap
  resource_unit := by
    unfold IsUnitVector
    rw [← M.resource_unit]
    exact Fintype.sum_equiv (Equiv.prodComm ρB ρA) _ _ (fun _ => rfl)
  krausA := M.krausB
  krausB := M.krausA
  normalizedA := M.normalizedB
  normalizedB := M.normalizedA

theorem branch_swap (M : SharedMeasurement ιA ιB ρA ρB σA σB) (x : σA) (y : σB) :
    M.swap.branch y x = swapFactors (M.branch x y) := by
  rw [branch, branch, kronecker_mul_insertResource, kronecker_mul_insertResource, swapFactors,
    submatrix_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [submatrix_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp [swap, mul_comm]

end SharedMeasurement

namespace ByproductForm

variable {M : SharedMeasurement ιA ιB ρA ρB σA σB} {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}

/-- A byproduct form with the laboratories exchanged. -/
def swap (F : ByproductForm M U) : ByproductForm M.swap (swapFactors U) where
  coeff y x := F.coeff x y
  byproductA y x := F.byproductB x y
  byproductB y x := F.byproductA x y
  byproductA_mem y x := F.byproductB_mem x y
  byproductB_mem y x := F.byproductA_mem x y
  branch_eq y x := by
    rw [SharedMeasurement.branch_swap, F.branch_eq, swapFactors_smul, swapFactors_mul,
      swapFactors_kronecker]

end ByproductForm

end NLQC.Core
