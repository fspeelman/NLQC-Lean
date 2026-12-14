module

public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Core.Models.ClassicalCommunication.RectangularDiagonalRestriction
public import NLQC.Core.Models.ClassicalCommunication.TwoLevelDecoder
public import NLQC.Core.Models.ClassicalCommunication.BranchChannels

@[expose] public section

/-!
# Local unitaries before and after a protocol

Local unitaries `M_A ⊗ M_B` applied to the inputs before the instruments and
`L_A ⊗ L_B` applied to the outputs after the final channels cost no
communication and no resource. `localConj` builds the protocol, and
`HasApproxLOSCCEnv.local_mul` shows that it approximates
`(L_A ⊗ L_B) U (M_A ⊗ M_B)` exactly as well as the original protocol
approximates `U`, with the same resource.
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

section LocalConj

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable {ρA ρB κA κB σA σB εA εB : Type} [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype εA] [Fintype εB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq εA] [DecidableEq εB]

theorem sum_conjTranspose_mul_right_mul {σ ε κ ι : Type*} [Fintype σ] [Fintype ε] [Fintype κ]
    [Fintype ι] [DecidableEq ι] (K : σ → ε → Matrix κ ι ℂ) (h : ∑ x, ∑ e, (K x e)ᴴ * K x e = 1)
    {N : Matrix ι ι ℂ} (hN : Nᴴ * N = 1) :
    ∑ x, ∑ e, (K x e * N)ᴴ * (K x e * N) = 1 := by
  calc _ = Nᴴ * (∑ x, ∑ e, (K x e)ᴴ * K x e) * N := by
        simp only [Finset.mul_sum, Finset.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, Matrix.mul_one, hN]

theorem kronecker_one_conjTranspose_mul_self {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ρ] [DecidableEq ρ] {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) :
    (M ⊗ₖ (1 : Matrix ρ ρ ℂ))ᴴ * (M ⊗ₖ (1 : Matrix ρ ρ ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hM, one_kronecker_one]

/-- Apply `M_A`, `M_B` before and `L_A`, `L_B` after a protocol. -/
def localConj
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB Unit Unit ιA ιB εA εB)
    {LA MA : Matrix ιA ιA ℂ} {LB MB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ)
    (hMA : MA ∈ unitaryGroup ιA ℂ) (hMB : MB ∈ unitaryGroup ιB ℂ) :
    FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB Unit Unit ιA ιB εA εB where
  resource := P.resource
  resource_unit := P.resource_unit
  instrumentA :=
    { operator := fun x e => P.instrumentA.operator x e * (MA ⊗ₖ (1 : Matrix ρA ρA ℂ))
      normalized := sum_conjTranspose_mul_right_mul _ P.instrumentA.normalized
        (kronecker_one_conjTranspose_mul_self hMA) }
  instrumentB :=
    { operator := fun y f => P.instrumentB.operator y f * (MB ⊗ₖ (1 : Matrix ρB ρB ℂ))
      normalized := sum_conjTranspose_mul_right_mul _ P.instrumentB.normalized
        (kronecker_one_conjTranspose_mul_self hMB) }
  decA x y := (LA ⊗ₖ (1 : Matrix εA εA ℂ)) * P.decA x y
  decB x y := (LB ⊗ₖ (1 : Matrix εB εB ℂ)) * P.decB x y
  decA_isometry x y := IsIsometry.mul (kronecker_one_conjTranspose_mul_self hLA) (P.decA_isometry x y)
  decB_isometry x y := IsIsometry.mul (kronecker_one_conjTranspose_mul_self hLB) (P.decB_isometry x y)

theorem kronecker_kronecker_one_mul_insertResource (MA : Matrix ιA ιA ℂ) (MB : Matrix ιB ιB ℂ)
    (η : ρA × ρB → ℂ) :
    ((MA ⊗ₖ (1 : Matrix ρA ρA ℂ)) ⊗ₖ (MB ⊗ₖ (1 : Matrix ρB ρB ℂ))) * insertResource ιA ιB η =
      insertResource ιA ιB η * (MA ⊗ₖ MB) := by
  ext ⟨⟨i, r⟩, ⟨j, s⟩⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    insertResource_apply_ite]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]


theorem branchAmplitude_localConj
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB Unit Unit ιA ιB εA εB)
    {LA MA : Matrix ιA ιA ℂ} {LB MB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ)
    (hMA : MA ∈ unitaryGroup ιA ℂ) (hMB : MB ∈ unitaryGroup ιB ℂ) (x : σA) (y : σB) :
    (localConj P hLA hLB hMA hMB).branchAmplitude x y () () =
      ((LA ⊗ₖ (1 : Matrix εA εA ℂ)) ⊗ₖ (LB ⊗ₖ (1 : Matrix εB εB ℂ))) *
        P.branchAmplitude x y () () * (MA ⊗ₖ MB) := by
  simp only [FiniteClassicalProtocol.branchAmplitude, globalIsometry_eq, localConj]
  rw [mul_kronecker_mul, mul_kronecker_mul, Matrix.mul_assoc (P.instrumentA.operator x () ⊗ₖ
    P.instrumentB.operator y ()), kronecker_kronecker_one_mul_insertResource]
  simp only [Matrix.mul_assoc]

theorem operationalChannel_localConj
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB Unit Unit ιA ιB εA εB)
    {LA MA : Matrix ιA ιA ℂ} {LB MB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ)
    (hMA : MA ∈ unitaryGroup ιA ℂ) (hMB : MB ∈ unitaryGroup ιB ℂ) :
    (localConj P hLA hLB hMA hMB).operationalChannel =
      (adConj (LA ⊗ₖ LB)).comp (P.operationalChannel.comp (adConj (MA ⊗ₖ MB))) := by
  have hterm : ∀ x y, channelOf (((localConj P hLA hLB hMA hMB).branchAmplitude x y () ()).submatrix
      (outputRegroup ιA ιB εA εB) id) = (adConj (LA ⊗ₖ LB)).comp
        ((channelOf ((P.branchAmplitude x y () ()).submatrix (outputRegroup ιA ιB εA εB) id)).comp
          (adConj (MA ⊗ₖ MB))) := by
    intro x y
    rw [branchAmplitude_localConj, ← submatrix_id_mul, ← submatrix_mul_equiv _ _ _
      (outputRegroup ιA ιB εA εB) id, outputRegroup_local_tensor_identity, channelOf_mul_eq_comp,
      channelOf_tensor_output_mul, LinearMap.comp_assoc]
  ext X : 1
  simp only [FiniteClassicalProtocol.operationalChannel, Fintype.sum_unique,
    LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact congrArg (fun L => L X) (hterm x y)

/-- Conjugating both channels by the same unitaries does not increase their
normalized diamond distance. -/
theorem diamondError_adConj_sandwich_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) {L M : Matrix ι ι ℂ}
    (hL : L ∈ unitaryGroup ι ℂ) (hM : M ∈ unitaryGroup ι ℂ) :
    diamondError ((adConj L).comp (Φ.comp (adConj M))) ((adConj L).comp (Ψ.comp (adConj M))) ≤
      diamondError Φ Ψ := by
  have hD : IsIsometry (L.submatrix (Equiv.prodPUnit.{1} ι) id) :=
    isIsometry_submatrix_rows (SharedMeasurement.isIsometry_of_mem_unitaryGroup hL) _
  have hC : channelOf (L.submatrix (Equiv.prodPUnit.{1} ι) id) = adConj L := by
    rw [SharedMeasurement.channelOf_unique_env]
    congr 1
  have h := diamondError_stinespring_isometry_sandwich_le Φ Ψ (SharedMeasurement.isIsometry_of_mem_unitaryGroup hM) hD
  rwa [hC] at h

end LocalConj

/-- **Local unitaries are free.** If `U` has an LOSCC protocol (with discarded
local registers), so does `(L_A ⊗ L_B) U (M_A ⊗ M_B)` for local unitaries, with
the same error and resource rank. -/
theorem HasApproxLOSCCEnv.local_mul {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCCEnv U R ε) {LA MA : Matrix ιA ιA ℂ} {LB MB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ)
    (hMA : MA ∈ unitaryGroup ιA ℂ) (hMB : MB ∈ unitaryGroup ιB ℂ) :
    HasApproxLOSCCEnv ((LA ⊗ₖ LB) * U * (MA ⊗ₖ MB)) R ε := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, localConj P hLA hLB hMA hMB, ?_, hK⟩
  rw [operationalChannel_localConj, adConj_mul_eq_comp, adConj_mul_eq_comp, LinearMap.comp_assoc]
  exact (diamondError_adConj_sandwich_le _ _ (kronecker_mem_unitaryGroup hLA hLB)
    (kronecker_mem_unitaryGroup hMA hMB)).trans hP



/-- A global phase is a local unitary. -/
theorem HasApproxLOSCCEnv.smul {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCCEnv U R ε) {c : ℂ} (hc : star c * c = 1) :
    HasApproxLOSCCEnv (c • U) R ε := by
  have hcU : c • (1 : Matrix ιA ιA ℂ) ∈ unitaryGroup ιA ℂ := by
    rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul,
      hc, one_smul]
  have := h.local_mul hcU (one_mem _) (one_mem _) (one_mem _)
  rwa [smul_kronecker, one_kronecker_one, Matrix.mul_one, smul_mul, Matrix.one_mul] at this

end NLQC.Core
