module

public import NLQC.Core.Protocols.PartySwap
public import NLQC.Core.Protocols.Swap

@[expose] public section

/-!
# Exchanging the laboratories of an LOSCC protocol

`FiniteClassicalProtocol.swap` exchanges Alice and Bob in a finite protocol with
simultaneous classical communication: resource halves, instruments, outcomes and
final channels.

* `branchAmplitude_swap`, `operationalChannel_swap`: the branches and the
  channel of the exchanged protocol are the original ones with both tensor
  factors exchanged;
* `diamondError_swap_le`: the exchanged protocol implements `SWAP U SWAP`
  (`swapFactors U`) at least as well as the original implements `U`;
* `HasApproxLOSCCEnv.swap`, `HasApproxLOSCC.swap`: the predicates are invariant
  under exchanging the parties, with the same error and resource Schmidt rank
  (`swapFactors_swapFactors` gives the converse);
* `HasApproxLOSCC.local_mul`: local unitaries before and after a protocol
  without local registers are free (the `HasApproxLOSCC` form of
  `HasApproxLOSCCEnv.local_mul`).
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

section GlobalIsometry

variable {ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]

omit [DecidableEq ρA] [DecidableEq ρB] in
/-- `F = (D_A ⊗ D_B) Ex (V_A ⊗ V_B) J_η` with the laboratories exchanged is `F`
with both tensor factors exchanged on input and output. -/
theorem globalIsometry_prodComm (η : ρA × ρB → ℂ)
    (VA : Matrix (κA × μA) (ιA × ρA) ℂ) (VB : Matrix (κB × μB) (ιB × ρB) ℂ)
    (DA : Matrix (ιA' × εA) (κA × μB) ℂ) (DB : Matrix (ιB' × εB) (κB × μA) ℂ) :
    NLQC.globalIsometry (fun r : ρB × ρA => η (r.2, r.1)) VB VA DB DA =
      (NLQC.globalIsometry η VA VB DA DB).submatrix
        (Equiv.prodComm (ιB' × εB) (ιA' × εA)) (Equiv.prodComm ιB ιA) := by
  simp only [NLQC.globalIsometry, NLQC.decoder, NLQC.encodedState]
  rw [PureProtocol.kronecker_swap DA DB, PureProtocol.kronecker_swap VA VB,
    PureProtocol.exchangeMatrix_swap, PureProtocol.insertResource_swap, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_mul_equiv]

end GlobalIsometry

end NLQC.Core

namespace NLQC.ClassicalCommunication.FiniteClassicalProtocol

open Matrix NLQC.Core
open scoped Kronecker

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
variable [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
variable [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
variable [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
variable [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
variable [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]
variable (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB)

/-- The protocol with Alice and Bob exchanged. -/
def swap : FiniteClassicalProtocol ιB ιA ρB ρA κB κA μB μA σB σA ηB ηA ιB' ιA' εB εA where
  resource r := P.resource (r.2, r.1)
  resource_unit := by
    have h := P.resource_unit
    unfold IsUnitVector at h ⊢
    rw [← h]
    exact (Equiv.prodComm ρB ρA).sum_comp (fun r => Complex.normSq (P.resource r))
  instrumentA := P.instrumentB
  instrumentB := P.instrumentA
  decA y x := P.decB x y
  decB y x := P.decA x y
  decA_isometry y x := P.decB_isometry x y
  decB_isometry y x := P.decA_isometry x y

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
/-- The branches of the exchanged protocol are the original branches with both
laboratories exchanged. -/
theorem branchAmplitude_swap (x : σA) (y : σB) (e : ηA) (f : ηB) :
    P.swap.branchAmplitude y x f e =
      (P.branchAmplitude x y e f).submatrix
        (Equiv.prodComm (ιB' × εB) (ιA' × εA)) (Equiv.prodComm ιB ιA) :=
  globalIsometry_prodComm P.resource _ _ _ _

omit [DecidableEq εA] [DecidableEq εB] in
/-- The channel of the exchanged protocol is the original channel with both
laboratories exchanged. -/
theorem operationalChannel_swap :
    P.swap.operationalChannel =
      relabelMap (Equiv.prodComm ιB' ιA') (Equiv.prodComm ιB ιA) P.operationalChannel := by
  ext X : 1
  rw [relabelMap_apply]
  have h : ∀ x y e f, (P.swap.branchAmplitude y x f e).submatrix
      (outputRegroup ιB' ιA' εB εA) id =
      ((P.branchAmplitude x y e f).submatrix (outputRegroup ιA' ιB' εA εB) id).submatrix
        (Prod.map (Equiv.prodComm ιB' ιA') (Equiv.prodComm εB εA)) (Equiv.prodComm ιB ιA) := by
    intro x y e f
    rw [branchAmplitude_swap]
    rfl
  simp only [operationalChannel, LinearMap.sum_apply, h, channelOf_submatrix]
  ext i j
  simp only [submatrix_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq εA] [DecidableEq εB] in
/-- **Exchanging the laboratories keeps the error**: if `P` implements `U` up to
diamond error `ε`, then `P.swap` implements `SWAP U SWAP` up to `ε`. -/
theorem diamondError_swap_le (U : Matrix (ιA' × ιB') (ιA × ιB) ℂ) :
    diamondError P.swap.operationalChannel
        (adConj (U.submatrix (Equiv.prodComm ιB' ιA') (Equiv.prodComm ιB ιA))) ≤
      diamondError P.operationalChannel (adConj U) := by
  rw [operationalChannel_swap, PureProtocol.adConj_swap]
  exact diamondError_relabelMap_le _ _ _ _

omit [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
/-- The exchanged protocol has the same quantum footprint. -/
theorem hasQuantumFootprint_swap (K : ℕ) :
    P.swap.HasQuantumFootprint K ↔ P.HasQuantumFootprint K :=
  hasFootprint_swap K P.resource

end NLQC.ClassicalCommunication.FiniteClassicalProtocol

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

theorem swapFactors_swapFactors {ιA ιB : Type*} (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    swapFactors (swapFactors U) = U := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rfl

/-- **Party exchange.** If `U` has an LOSCC protocol with discarded local
registers, so does `SWAP U SWAP` on `B ⊗ A`, with the same error and resource
Schmidt rank. -/
theorem HasApproxLOSCCEnv.swap {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCCEnv U R ε) : HasApproxLOSCCEnv (swapFactors U) R ε := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩ := h
  exact ⟨ρB, ρA, κB, κA, σB, σA, εB, εA, i2, i1, i4, i3, i6, i5, i8, i7, i10, i9, i12, i11,
    i14, i13, P.swap, (P.diamondError_swap_le U).trans hP,
    (P.hasQuantumFootprint_swap R).2 hK⟩

/-- `HasApproxLOSCCEnv` is invariant under exchanging the parties. -/
theorem hasApproxLOSCCEnv_swapFactors_iff {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ} :
    HasApproxLOSCCEnv (swapFactors U) R ε ↔ HasApproxLOSCCEnv U R ε :=
  ⟨fun h => by simpa only [swapFactors_swapFactors] using h.swap, HasApproxLOSCCEnv.swap⟩

/-- **Party exchange** for protocols without local registers. -/
theorem HasApproxLOSCC.swap {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC U R ε) : HasApproxLOSCC (swapFactors U) R ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρB, ρA, σB, σA, i2, i1, i4, i3, i6, i5, P.swap, (P.diamondError_swap_le U).trans hP,
    (P.hasQuantumFootprint_swap R).2 hK⟩

/-- `HasApproxLOSCC` is invariant under exchanging the parties. -/
theorem hasApproxLOSCC_swapFactors_iff {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ} :
    HasApproxLOSCC (swapFactors U) R ε ↔ HasApproxLOSCC U R ε :=
  ⟨fun h => by simpa only [swapFactors_swapFactors] using h.swap, HasApproxLOSCC.swap⟩

/-- **Local unitaries are free** for protocols without local registers: if `U`
has an LOSCC protocol, so does `(L_A ⊗ L_B) U (M_A ⊗ M_B)`, with the same error
and resource Schmidt rank. -/
theorem HasApproxLOSCC.local_mul {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC U R ε) {LA MA : Matrix ιA ιA ℂ} {LB MB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ)
    (hMA : MA ∈ unitaryGroup ιA ℂ) (hMB : MB ∈ unitaryGroup ιB ℂ) :
    HasApproxLOSCC ((LA ⊗ₖ LB) * U * (MA ⊗ₖ MB)) R ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, localConj P hLA hLB hMA hMB, ?_, hK⟩
  rw [operationalChannel_localConj, adConj_mul_eq_comp, adConj_mul_eq_comp, LinearMap.comp_assoc]
  exact (diamondError_adConj_sandwich_le _ _ (kronecker_mem_unitaryGroup hLA hLB)
    (kronecker_mem_unitaryGroup hMA hMB)).trans hP

end NLQC.Core
