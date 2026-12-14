module

public import NLQC.Core.Protocols.LocalComposition

@[expose] public section

/-!
# Exchanging the roles of Alice and Bob

`PureProtocol.swap` exchanges the two laboratories of a one-round protocol with
quantum messages: encoders, decoders and the two halves of the resource.

* `globalIsometry_swap`: its global isometry is the original one with both
  tensor factors exchanged on the input and on the output;
* `diamondError_swap_le`: if the protocol implements `U` up to diamond error `ε`,
  the swapped protocol implements `SWAP U SWAP` up to `ε`.

Lower bounds proved with a reference on Alice's input (Cleve–May) therefore also
hold with the reference on Bob's input.
-/

namespace NLQC.PureProtocol

open Matrix NLQC.Core
open scoped Kronecker

variable {ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
  [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
  [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]
  (P : PureProtocol ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB)

/-- The protocol with Alice and Bob exchanged. -/
def swap : PureProtocol ιB ιA ρB ρA κB κA μB μA ιB' ιA' εB εA where
  resource r := P.resource (r.2, r.1)
  resource_unit := by
    have h := P.resource_unit
    unfold IsUnitVector at h ⊢
    rw [← h]
    exact (Equiv.prodComm ρB ρA).sum_comp (fun r => Complex.normSq (P.resource r))
  encA := P.encB
  encB := P.encA
  encA_isometry := P.encB_isometry
  encB_isometry := P.encA_isometry
  decA := P.decB
  decB := P.decA
  decA_isometry := P.decB_isometry
  decB_isometry := P.decA_isometry

@[simp] theorem swap_resource (r : ρB × ρA) : P.swap.resource r = P.resource (r.2, r.1) := rfl

omit [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA]
  [Fintype μB] [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB] [DecidableEq ρA]
  [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
  [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
theorem insertResource_swap (η : ρA × ρB → ℂ) :
    insertResource ιB ιA (fun r : ρB × ρA => η (r.2, r.1)) =
      (insertResource ιA ιB η).submatrix (Equiv.prodComm (ιB × ρB) (ιA × ρA))
        (Equiv.prodComm ιB ιA) := by
  ext ⟨⟨b, r⟩, ⟨a, s⟩⟩ ⟨b', a'⟩
  simp only [insertResource_apply, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  ring

omit [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA]
  [Fintype μB] [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB] [DecidableEq ιA]
  [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ιA'] [DecidableEq ιB']
  [DecidableEq εA] [DecidableEq εB] in
theorem exchangeMatrix_swap :
    exchangeMatrix κB μB κA μA = (exchangeMatrix κA μA κB μB).submatrix
      (Equiv.prodComm (κB × μA) (κA × μB)) (Equiv.prodComm (κB × μB) (κA × μA)) := by
  ext ⟨⟨k₁, m₁⟩, ⟨k₂, m₂⟩⟩ ⟨⟨k₃, m₃⟩, ⟨k₄, m₄⟩⟩
  simp only [exchangeMatrix_apply, exchangeEquiv_apply, submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Prod.mk.injEq]
  congr 1
  apply propext
  tauto

theorem kronecker_swap {m n m' n' : Type*} (X : Matrix m n ℂ) (Y : Matrix m' n' ℂ) :
    Y ⊗ₖ X = (X ⊗ₖ Y).submatrix (Equiv.prodComm m' m) (Equiv.prodComm n' n) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_comm]

/-- The global isometry of the swapped protocol is the original one with the two
laboratories exchanged on input and output. -/
theorem globalIsometry_swap :
    P.swap.globalIsometry = P.globalIsometry.submatrix
      (Equiv.prodComm (ιB' × εB) (ιA' × εA)) (Equiv.prodComm ιB ιA) := by
  simp only [globalIsometry, NLQC.globalIsometry, NLQC.decoder,
    NLQC.encodedState, swap]
  rw [kronecker_swap P.decA P.decB, kronecker_swap P.encA P.encB, exchangeMatrix_swap,
    insertResource_swap, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]

end NLQC.PureProtocol

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Relabel

variable {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

/-- Relabelling the input and output of a map along bijections:
`X ↦ Φ(X ∘ c⁻¹) ∘ σ`. -/
noncomputable def relabelMap (σ : κ' ≃ κ) (c : ι' ≃ ι) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix ι' ι' ℂ →ₗ[ℂ] Matrix κ' κ' ℂ :=
  (channelOf ((1 : Matrix κ κ ℂ).submatrix ((Equiv.prodPUnit.{1} κ').trans σ) id)).comp
    (Φ.comp (adConj ((1 : Matrix ι ι ℂ).submatrix id c)))

omit [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] in
theorem relabelMap_apply (σ : κ' ≃ κ) (c : ι' ≃ ι) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix ι' ι' ℂ) :
    relabelMap σ c Φ X = (Φ (X.submatrix c.symm c.symm)).submatrix σ σ := by
  have hE : ((1 : Matrix ι ι ℂ).submatrix id c) * X * ((1 : Matrix ι ι ℂ).submatrix id c)ᴴ =
      X.submatrix c.symm c.symm := by
    conv_lhs => rw [show X = (X.submatrix c.symm c.symm).submatrix c c by simp]
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_mul_equiv, Matrix.mul_one, submatrix_id_id]
  ext i j
  simp only [relabelMap, LinearMap.comp_apply, adConj, LinearMap.coe_mk, AddHom.coe_mk, hE,
    channelOf_apply, ptraceB_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply]
  simp

theorem diamondError_relabelMap_le (σ : κ' ≃ κ) (c : ι' ≃ ι)
    (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondError (relabelMap σ c Φ) (relabelMap σ c Ψ) ≤ diamondError Φ Ψ :=
  diamondError_stinespring_isometry_sandwich_le Φ Ψ
    (IsIsometry.submatrix_equiv isIsometry_one (Equiv.refl ι) c)
    (IsIsometry.submatrix_equiv isIsometry_one ((Equiv.prodPUnit.{1} κ').trans σ) (Equiv.refl κ))

omit [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] in
/-- Relabelling a dilation relabels its channel. -/
theorem channelOf_submatrix {ε ε' : Type*} [Fintype ε] [Fintype ε'] (F : Matrix (κ × ε) ι ℂ)
    (σ : κ' ≃ κ) (τ : ε' ≃ ε) (c : ι' ≃ ι) (X : Matrix ι' ι' ℂ) :
    channelOf (F.submatrix (Prod.map σ τ) c) X =
      (channelOf F (X.submatrix c.symm c.symm)).submatrix σ σ := by
  rw [channelOf_apply, channelOf_apply]
  conv_lhs => rw [show X = (X.submatrix c.symm c.symm).submatrix c c by simp]
  rw [submatrix_mul_equiv, conjTranspose_submatrix, submatrix_mul_equiv]
  ext i j
  simp only [ptraceB_apply, submatrix_apply, Prod.map]
  exact τ.sum_comp (fun e => (F * X.submatrix c.symm c.symm * Fᴴ) (σ i, e) (σ j, e))

end Relabel

end NLQC.Core

namespace NLQC.PureProtocol

open Matrix NLQC.Core
open scoped Kronecker

variable {ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
  [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
  [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]
  (P : PureProtocol ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB)

/-- The channel of the swapped protocol is the original channel with both
laboratories exchanged. -/
theorem operationalChannel_swap :
    P.swap.operationalChannel =
      relabelMap (Equiv.prodComm ιB' ιA') (Equiv.prodComm ιB ιA) P.operationalChannel := by
  ext X : 1
  rw [relabelMap_apply]
  have h : P.swap.globalIsometry.submatrix (outputRegroup ιB' ιA' εB εA) id =
      (P.globalIsometry.submatrix (outputRegroup ιA' ιB' εA εB) id).submatrix
        (Prod.map (Equiv.prodComm ιB' ιA') (Equiv.prodComm εB εA)) (Equiv.prodComm ιB ιA) := by
    rw [globalIsometry_swap]
    rfl
  change channelOf (P.swap.globalIsometry.submatrix (outputRegroup ιB' ιA' εB εA) id) X =
    (channelOf (P.globalIsometry.submatrix (outputRegroup ιA' ιB' εA εB) id) _).submatrix _ _
  rw [h, channelOf_submatrix]

/-- The target with both laboratories exchanged. -/
theorem adConj_swap (U : Matrix (ιA' × ιB') (ιA × ιB) ℂ) :
    adConj (U.submatrix (Equiv.prodComm ιB' ιA') (Equiv.prodComm ιB ιA)) =
      relabelMap (Equiv.prodComm ιB' ιA') (Equiv.prodComm ιB ιA) (adConj U) := by
  ext X : 1
  rw [relabelMap_apply]
  simp only [adConj, LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => rw [show X = (X.submatrix (Equiv.prodComm ιB ιA).symm
    (Equiv.prodComm ιB ιA).symm).submatrix (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA) by simp]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- **Exchanging the laboratories keeps the error**: if `P` implements `U` up to
diamond error `ε`, then `P.swap` implements `SWAP U SWAP` up to `ε`. -/
theorem diamondError_swap_le (U : Matrix (ιA' × ιB') (ιA × ιB) ℂ) :
    diamondError P.swap.operationalChannel
        (adConj (U.submatrix (Equiv.prodComm ιB' ιA') (Equiv.prodComm ιB ιA))) ≤
      diamondError P.operationalChannel (adConj U) := by
  rw [operationalChannel_swap, adConj_swap]
  exact diamondError_relabelMap_le _ _ _ _

end NLQC.PureProtocol
