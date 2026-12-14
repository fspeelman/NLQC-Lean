module

public import NLQC.Core.Channels.ChannelAlgebra

@[expose] public section

/-!
# Classically controlled non-local quantum computations

A classically controlled one-round NLQC (LOSQC): Alice receives a classical input `x` and a
quantum input `Q_A`, Bob a classical input `y` and `Q_B`. They share a pure resource state, apply
local isometries depending on their own classical input, exchange quantum messages
simultaneously, and apply final local isometries depending on both inputs. For fixed `(x, y)`
this is exactly `NLQC`'s one-round model, and the channel is `NLQC.operationalChannel`
(`ControlledNLQC.channel`).

This is the model of Bluhm–Höfer–May–Stasiuk–Verduyn Lunel–Yuen (arXiv:2505.23893v3, Def. of
an NLQC) and Bluhm–Höfer–May–Speelman–Verduyn Lunel (arXiv:2606.26354v2, `def:classicalNLQC`).

* `operationalChannel_eq_comp`: the operational channel in structural form
  `(D_A ⊗ D_B) ∘ Ex ∘ (V_A ⊗ V_B) ∘ (· ⊗ |η⟩⟨η|)`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Structural

variable {ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
variable [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
variable [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
variable [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]
variable [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]

omit [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB] [DecidableEq ιA'] [DecidableEq ιB']
  [DecidableEq εA] [DecidableEq εB] in
theorem channelOf_mul_submatrix {ν : Type*} [Fintype ν] {κ ε κ' ι : Type*} [Fintype ε]
    [Fintype ι] [Fintype κ'] (A : Matrix (κ' ) ν ℂ) (B : Matrix ν ι ℂ) (e : κ × ε ≃ κ') :
    channelOf ((A * B).submatrix e id) = (channelOf (A.submatrix e id)).comp (adConj B) := by
  have h : (A * B).submatrix e id = A.submatrix e id * B := by
    ext p q
    simp [Matrix.mul_apply]
  rw [h]
  ext X i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq ρA] [DecidableEq ρB] in
/-- **The operational channel in structural form**:
`operationalChannel = (D_A ⊗ D_B) ∘ Ex ∘ Ad_{V_A ⊗ V_B} ∘ Ad_{J_η}`. -/
theorem operationalChannel_eq_comp (η : ρA × ρB → ℂ)
    (VA : Matrix (κA × μA) (ιA × ρA) ℂ) (VB : Matrix (κB × μB) (ιB × ρB) ℂ)
    (DA : Matrix (ιA' × εA) (κA × μB) ℂ) (DB : Matrix (ιB' × εB) (κB × μA) ℂ) :
    operationalChannel η VA VB DA DB =
      (kronMap (channelOf DA) (channelOf DB)).comp
        ((reindexMap (exchangeEquiv κA μA κB μB).symm).comp
          ((adConj (VA ⊗ₖ VB)).comp (adConj (insertResource ιA ιB η)))) := by
  have hreg : (DA ⊗ₖ DB).submatrix (outputRegroup ιA' ιB' εA εB) id = stineKron DA DB := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ q
    rfl
  rw [operationalChannel, globalIsometryRegrouped, globalIsometry_eq, channelOf_mul_submatrix,
    hreg, ← kronMap_channelOf, exchangeMatrix_mul, adConj_submatrix_left, adConj_comp_adConj]

end Structural

/-! ### The model -/

/-- **A classically controlled one-round NLQC (LOSQC).** Alice's first-round isometry depends
on `x`, Bob's on `y`, the final isometries on `(x, y)`. Registers: resource `R`, kept `K`,
message `M` (Alice's `MA` goes to Bob), final environment `E`. -/
structure ControlledNLQC (X Y QA QB OA OB : Type) [Fintype QA] [Fintype QB] [Fintype OA]
    [Fintype OB] [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] where
  /-- Alice's resource register. -/
  RA : Type
  /-- Bob's resource register. -/
  RB : Type
  /-- Alice's kept register. -/
  KA : Type
  /-- Bob's kept register. -/
  KB : Type
  /-- Alice's message to Bob. -/
  MA : Type
  /-- Bob's message to Alice. -/
  MB : Type
  /-- Alice's final environment. -/
  EA : Type
  /-- Bob's final environment. -/
  EB : Type
  [fRA : Fintype RA]
  [fRB : Fintype RB]
  [fKA : Fintype KA]
  [fKB : Fintype KB]
  [fMA : Fintype MA]
  [fMB : Fintype MB]
  [fEA : Fintype EA]
  [fEB : Fintype EB]
  [dRA : DecidableEq RA]
  [dRB : DecidableEq RB]
  [dKA : DecidableEq KA]
  [dKB : DecidableEq KB]
  [dMA : DecidableEq MA]
  [dMB : DecidableEq MB]
  [dEA : DecidableEq EA]
  [dEB : DecidableEq EB]
  /-- The shared pure resource state. -/
  resource : RA × RB → ℂ
  resource_unit : IsUnitVector resource
  /-- Alice's first-round isometry for input `x`. -/
  encA : X → Matrix (KA × MA) (QA × RA) ℂ
  /-- Bob's first-round isometry for input `y`. -/
  encB : Y → Matrix (KB × MB) (QB × RB) ℂ
  /-- Alice's second-round isometry. -/
  decA : X → Y → Matrix (OA × EA) (KA × MB) ℂ
  /-- Bob's second-round isometry. -/
  decB : X → Y → Matrix (OB × EB) (KB × MA) ℂ
  encA_isometry : ∀ x, IsIsometry (encA x)
  encB_isometry : ∀ y, IsIsometry (encB y)
  decA_isometry : ∀ x y, IsIsometry (decA x y)
  decB_isometry : ∀ x y, IsIsometry (decB x y)

attribute [instance] ControlledNLQC.fRA ControlledNLQC.fRB ControlledNLQC.fKA
  ControlledNLQC.fKB ControlledNLQC.fMA ControlledNLQC.fMB ControlledNLQC.fEA ControlledNLQC.fEB
  ControlledNLQC.dRA ControlledNLQC.dRB ControlledNLQC.dKA ControlledNLQC.dKB
  ControlledNLQC.dMA ControlledNLQC.dMB ControlledNLQC.dEA ControlledNLQC.dEB

namespace ControlledNLQC

variable {X Y QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]

/-- The protocol for fixed classical inputs, in `NLQC`'s one-round model. -/
def toPure (P : ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    PureProtocol QA QB P.RA P.RB P.KA P.KB P.MA P.MB OA OB P.EA P.EB where
  resource := P.resource
  resource_unit := P.resource_unit
  encA := P.encA x
  encB := P.encB y
  decA := P.decA x y
  decB := P.decB x y
  encA_isometry := P.encA_isometry x
  encB_isometry := P.encB_isometry y
  decA_isometry := P.decA_isometry x y
  decB_isometry := P.decB_isometry x y

/-- **The channel implemented on inputs `(x, y)`**: `NLQC`'s operational channel. -/
def channel (P : ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    Matrix (QA × QB) (QA × QB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ :=
  operationalChannel P.resource (P.encA x) (P.encB y) (P.decA x y) (P.decB x y)

theorem channel_eq_toPure (P : ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    P.channel x y = (P.toPure x y).operationalChannel := rfl

theorem channel_eq_comp (P : ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    P.channel x y =
      (kronMap (channelOf (P.decA x y)) (channelOf (P.decB x y))).comp
        ((reindexMap (exchangeEquiv P.KA P.MA P.KB P.MB).symm).comp
          ((adConj (P.encA x ⊗ₖ P.encB y)).comp (adConj (insertResource QA QB P.resource)))) :=
  operationalChannel_eq_comp _ _ _ _ _

theorem isChannel_channel (P : ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    IsChannel (P.channel x y) :=
  isChannel_channelOf ((isIsometry_globalIsometry P.resource_unit (P.encA_isometry x)
    (P.encB_isometry y) (P.decA_isometry x y) (P.decB_isometry x y)).submatrix_equiv
      (outputRegroup OA OB P.EA P.EB) (Equiv.refl _))

/-! ### Local post-processing -/

section Post

variable {OA' OB' GA GB : Type} [Fintype OA'] [Fintype OB'] [Fintype GA] [Fintype GB]
  [DecidableEq OA'] [DecidableEq OB'] [DecidableEq GA] [DecidableEq GB]

/-- **Local post-processing**: after the protocol, Alice applies `W_A^{x,y}` to her output and
Bob `W_B^{x,y}` (Stinespring isometries with environments `G_A`, `G_B`). -/
def post (P : ControlledNLQC X Y QA QB OA OB) (WA : X → Y → Matrix (OA' × GA) OA ℂ)
    (WB : X → Y → Matrix (OB' × GB) OB ℂ) (hWA : ∀ x y, IsIsometry (WA x y))
    (hWB : ∀ x y, IsIsometry (WB x y)) : ControlledNLQC X Y QA QB OA' OB' where
  RA := P.RA
  RB := P.RB
  KA := P.KA
  KB := P.KB
  MA := P.MA
  MB := P.MB
  EA := GA × P.EA
  EB := GB × P.EB
  resource := P.resource
  resource_unit := P.resource_unit
  encA := P.encA
  encB := P.encB
  decA x y := stineComp (WA x y) (P.decA x y)
  decB x y := stineComp (WB x y) (P.decB x y)
  encA_isometry := P.encA_isometry
  encB_isometry := P.encB_isometry
  decA_isometry x y := isIsometry_stineComp (hWA x y) (P.decA_isometry x y)
  decB_isometry x y := isIsometry_stineComp (hWB x y) (P.decB_isometry x y)

theorem channel_post (P : ControlledNLQC X Y QA QB OA OB) (WA : X → Y → Matrix (OA' × GA) OA ℂ)
    (WB : X → Y → Matrix (OB' × GB) OB ℂ) (hWA : ∀ x y, IsIsometry (WA x y))
    (hWB : ∀ x y, IsIsometry (WB x y)) (x : X) (y : Y) :
    (P.post WA WB hWA hWB).channel x y =
      (kronMap (channelOf (WA x y)) (channelOf (WB x y))).comp (P.channel x y) := by
  rw [channel_eq_comp, channel_eq_comp]
  change (kronMap (channelOf (stineComp (WA x y) (P.decA x y)))
    (channelOf (stineComp (WB x y) (P.decB x y)))).comp _ = _
  rw [← channelOf_comp_channelOf, ← channelOf_comp_channelOf, kronMap_comp]
  rfl

end Post

/-! ### Local isometric pre-processing -/

section Pre

variable {QA' QB' : Type} [Fintype QA'] [Fintype QB'] [DecidableEq QA'] [DecidableEq QB']

theorem kronecker_one_mul_insertResource {R S : Type} [Fintype R] [Fintype S] [DecidableEq R]
    [DecidableEq S] (UA : Matrix QA QA' ℂ) (UB : Matrix QB QB' ℂ) (η : R × S → ℂ) :
    ((UA ⊗ₖ (1 : Matrix R R ℂ)) ⊗ₖ (UB ⊗ₖ (1 : Matrix S S ℂ))) * insertResource QA' QB' η =
      insertResource QA QB η * (UA ⊗ₖ UB) := by
  ext ⟨⟨a, r⟩, ⟨b, t⟩⟩ ⟨a', b'⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, insertResource_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  ring

/-- **Local isometric pre-processing**: before the protocol, Alice applies `U_A^x` to her
quantum input and Bob `U_B^y`. -/
def pre (P : ControlledNLQC X Y QA QB OA OB) (UA : X → Matrix QA QA' ℂ) (UB : Y → Matrix QB QB' ℂ)
    (hUA : ∀ x, IsIsometry (UA x)) (hUB : ∀ y, IsIsometry (UB y)) :
    ControlledNLQC X Y QA' QB' OA OB where
  RA := P.RA
  RB := P.RB
  KA := P.KA
  KB := P.KB
  MA := P.MA
  MB := P.MB
  EA := P.EA
  EB := P.EB
  resource := P.resource
  resource_unit := P.resource_unit
  encA x := P.encA x * (UA x ⊗ₖ (1 : Matrix P.RA P.RA ℂ))
  encB y := P.encB y * (UB y ⊗ₖ (1 : Matrix P.RB P.RB ℂ))
  decA := P.decA
  decB := P.decB
  encA_isometry x := (P.encA_isometry x).mul ((hUA x).kronecker isIsometry_one)
  encB_isometry y := (P.encB_isometry y).mul ((hUB y).kronecker isIsometry_one)
  decA_isometry := P.decA_isometry
  decB_isometry := P.decB_isometry

theorem channel_pre (P : ControlledNLQC X Y QA QB OA OB) (UA : X → Matrix QA QA' ℂ)
    (UB : Y → Matrix QB QB' ℂ) (hUA : ∀ x, IsIsometry (UA x)) (hUB : ∀ y, IsIsometry (UB y))
    (x : X) (y : Y) :
    (P.pre UA UB hUA hUB).channel x y = (P.channel x y).comp (adConj (UA x ⊗ₖ UB y)) := by
  rw [channel_eq_comp, channel_eq_comp]
  change (kronMap _ _).comp ((reindexMap _).comp
    ((adConj ((P.encA x * (UA x ⊗ₖ (1 : Matrix P.RA P.RA ℂ))) ⊗ₖ
      (P.encB y * (UB y ⊗ₖ (1 : Matrix P.RB P.RB ℂ))))).comp
        (adConj (insertResource QA' QB' P.resource)))) = _
  rw [Matrix.mul_kronecker_mul, ← adConj_comp_adConj, LinearMap.comp_assoc, adConj_comp_adConj,
    kronecker_one_mul_insertResource, ← adConj_comp_adConj]
  rfl

end Pre

/-! ### Parallel composition -/

section Par

variable {QA' QB' OA' OB' : Type} [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB']
  [DecidableEq QA'] [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB']

theorem isUnitVector_prod {R S R' S' : Type} [Fintype R] [Fintype S] [Fintype R'] [Fintype S']
    {η : R × S → ℂ} {η' : R' × S' → ℂ} (hη : IsUnitVector η) (hη' : IsUnitVector η') :
    IsUnitVector (fun r : (R × R') × (S × S') => η (r.1.1, r.2.1) * η' (r.1.2, r.2.2)) := by
  unfold IsUnitVector at *
  rw [Fintype.sum_equiv (medialEquiv R R' S S') _
    (fun p : (R × S) × (R' × S') => Complex.normSq (η p.1) * Complex.normSq (η' p.2))
    (fun r => by simp [Complex.normSq_mul])]
  have key : ∀ (f : R × S → ℝ) (g : R' × S' → ℝ),
      ∑ p : (R × S) × (R' × S'), f p.1 * g p.2 = (∑ a, f a) * (∑ b, g b) := fun f g => by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [key (fun a => Complex.normSq (η a)) (fun b => Complex.normSq (η' b)), hη, hη', one_mul]

/-- The row relabelling of the resource insertion of a parallel composition. -/
def parResourceEquiv (A A' RA RA' B B' RB RB' : Type) :
    ((A × A') × (RA × RA')) × ((B × B') × (RB × RB')) ≃
      ((A × RA) × (B × RB)) × ((A' × RA') × (B' × RB')) :=
  (Equiv.prodCongr (medialEquiv A A' RA RA') (medialEquiv B B' RB RB')).trans
    (medialEquiv (A × RA) (A' × RA') (B × RB) (B' × RB'))

omit [Fintype QA] [Fintype QB] [Fintype QA'] [Fintype QB'] in
theorem insertResource_prod {RA RA' RB RB' : Type} [Fintype RA] [Fintype RA'] [Fintype RB]
    [Fintype RB'] (η : RA × RB → ℂ) (η' : RA' × RB' → ℂ) :
    insertResource (QA × QA') (QB × QB')
        (fun r : (RA × RA') × (RB × RB') => η (r.1.1, r.2.1) * η' (r.1.2, r.2.2)) =
      (insertResource QA QB η ⊗ₖ insertResource QA' QB' η').submatrix
        (parResourceEquiv QA QA' RA RA' QB QB' RB RB') (medialEquiv QA QA' QB QB') := by
  ext ⟨⟨⟨a, a'⟩, ⟨r, r'⟩⟩, ⟨⟨b, b'⟩, ⟨t, t'⟩⟩⟩ ⟨⟨c, c'⟩, ⟨d, d'⟩⟩
  simp only [insertResource_apply, Matrix.submatrix_apply, kroneckerMap_apply,
    parResourceEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.prodProdProdComm_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : a' = c' <;> by_cases h3 : b = d <;>
    by_cases h4 : b' = d' <;> simp [h1, h2, h3, h4]

/-- **Parallel composition**: run `P` and `P'` side by side with the product resource. -/
def par (P : ControlledNLQC X Y QA QB OA OB) (P' : ControlledNLQC X Y QA' QB' OA' OB') :
    ControlledNLQC X Y (QA × QA') (QB × QB') (OA × OA') (OB × OB') where
  RA := P.RA × P'.RA
  RB := P.RB × P'.RB
  KA := P.KA × P'.KA
  KB := P.KB × P'.KB
  MA := P.MA × P'.MA
  MB := P.MB × P'.MB
  EA := P.EA × P'.EA
  EB := P.EB × P'.EB
  resource r := P.resource (r.1.1, r.2.1) * P'.resource (r.1.2, r.2.2)
  resource_unit := isUnitVector_prod P.resource_unit P'.resource_unit
  encA x := (P.encA x ⊗ₖ P'.encA x).submatrix (medialEquiv P.KA P'.KA P.MA P'.MA)
    (medialEquiv QA QA' P.RA P'.RA)
  encB y := (P.encB y ⊗ₖ P'.encB y).submatrix (medialEquiv P.KB P'.KB P.MB P'.MB)
    (medialEquiv QB QB' P.RB P'.RB)
  decA x y := (P.decA x y ⊗ₖ P'.decA x y).submatrix (medialEquiv OA OA' P.EA P'.EA)
    (medialEquiv P.KA P'.KA P.MB P'.MB)
  decB x y := (P.decB x y ⊗ₖ P'.decB x y).submatrix (medialEquiv OB OB' P.EB P'.EB)
    (medialEquiv P.KB P'.KB P.MA P'.MA)
  encA_isometry x := ((P.encA_isometry x).kronecker (P'.encA_isometry x)).submatrix_equiv _ _
  encB_isometry y := ((P.encB_isometry y).kronecker (P'.encB_isometry y)).submatrix_equiv _ _
  decA_isometry x y :=
    ((P.decA_isometry x y).kronecker (P'.decA_isometry x y)).submatrix_equiv _ _
  decB_isometry x y :=
    ((P.decB_isometry x y).kronecker (P'.decB_isometry x y)).submatrix_equiv _ _

theorem channelOf_kron_submatrix {O O' E E' K K' : Type} [Fintype O] [Fintype O'] [Fintype E]
    [Fintype E'] [Fintype K] [Fintype K'] [DecidableEq O] [DecidableEq O'] [DecidableEq E]
    [DecidableEq E'] [DecidableEq K] [DecidableEq K'] (D : Matrix (O × E) K ℂ)
    (D' : Matrix (O' × E') K' ℂ) {L L' : Type} [Fintype L] [Fintype L'] (c : L × L' ≃ K × K') :
    channelOf ((D ⊗ₖ D').submatrix (medialEquiv O O' E E') c) =
      (kronMap (channelOf D) (channelOf D')).comp (reindexMap c) := by
  rw [kronMap_channelOf, ← channelOf_submatrix_right]
  rfl

theorem adConj_kron_submatrix {K K' M M' Q Q' R R' : Type} [Fintype K] [Fintype K'] [Fintype M]
    [Fintype M'] [Fintype Q] [Fintype Q'] [Fintype R] [Fintype R'] [DecidableEq K]
    [DecidableEq K'] [DecidableEq M] [DecidableEq M'] [DecidableEq Q] [DecidableEq Q']
    [DecidableEq R] [DecidableEq R'] (V : Matrix (K × M) (Q × R) ℂ)
    (V' : Matrix (K' × M') (Q' × R') ℂ) :
    adConj ((V ⊗ₖ V').submatrix (medialEquiv K K' M M') (medialEquiv Q Q' R R')) =
      (reindexMap (medialEquiv K K' M M').symm).comp
        ((kronMap (adConj V) (adConj V')).comp (reindexMap (medialEquiv Q Q' R R'))) := by
  rw [adConj_submatrix, kronMap_adConj]

/-- **The channel of a parallel composition** is the tensor product of the channels, with the
registers regrouped by laboratory. -/
theorem channel_par (P : ControlledNLQC X Y QA QB OA OB) (P' : ControlledNLQC X Y QA' QB' OA' OB')
    (x : X) (y : Y) :
    (P.par P').channel x y = (reindexMap (medialEquiv OA OB OA' OB')).comp
      ((kronMap (P.channel x y) (P'.channel x y)).comp
        (reindexMap (medialEquiv QA QA' QB QB'))) := by
  rw [channel_eq_comp, channel_eq_comp P, channel_eq_comp P', kronMap_comp, kronMap_comp,
    kronMap_comp]
  change (kronMap (channelOf ((P.decA x y ⊗ₖ P'.decA x y).submatrix
      (medialEquiv OA OA' P.EA P'.EA) (medialEquiv P.KA P'.KA P.MB P'.MB)))
    (channelOf ((P.decB x y ⊗ₖ P'.decB x y).submatrix
      (medialEquiv OB OB' P.EB P'.EB) (medialEquiv P.KB P'.KB P.MA P'.MA)))).comp
    ((reindexMap (exchangeEquiv (P.KA × P'.KA) (P.MA × P'.MA) (P.KB × P'.KB)
      (P.MB × P'.MB)).symm).comp
    ((adConj ((P.encA x ⊗ₖ P'.encA x).submatrix (medialEquiv P.KA P'.KA P.MA P'.MA)
        (medialEquiv QA QA' P.RA P'.RA) ⊗ₖ
      (P.encB y ⊗ₖ P'.encB y).submatrix (medialEquiv P.KB P'.KB P.MB P'.MB)
        (medialEquiv QB QB' P.RB P'.RB))).comp
    (adConj (insertResource (QA × QA') (QB × QB')
      (fun r : (P.RA × P'.RA) × (P.RB × P'.RB) =>
        P.resource (r.1.1, r.2.1) * P'.resource (r.1.2, r.2.2)))))) = _
  rw [channelOf_kron_submatrix, channelOf_kron_submatrix, ← kronMap_adConj,
    adConj_kron_submatrix, adConj_kron_submatrix, insertResource_prod, adConj_submatrix,
    ← kronMap_adConj, kronMap_comp, kronMap_comp, kronMap_comp,
    kronMap_medial (channelOf (P.decA x y)), kronMap_medial (adConj (P.encA x)),
    kronMap_reindexMap, kronMap_reindexMap, kronMap_reindexMap, kronMap_adConj, kronMap_adConj]
  simp only [LinearMap.comp_assoc, reindexMap_comp_reindexMap_assoc]
  rw [kronMap_reindexMap]
  congr 2

end Par

/-! ### Exchanging the roles of kept and sent registers -/

section Swap

theorem kronecker_submatrix_left {a b c d a' c' : Type} [Fintype b] [Fintype d]
    (A : Matrix a b ℂ) (B : Matrix c d ℂ) (r : a' ≃ a) (r' : c' ≃ c) :
    A.submatrix r id ⊗ₖ B.submatrix r' id =
      (A ⊗ₖ B).submatrix (Equiv.prodCongr r r') id := by
  ext p q
  rfl

/-- **Role swap**: each party keeps the register it would have sent and sends the register it
would have kept; Alice then runs Bob's final isometry and Bob runs Alice's. The outputs are
exchanged between the parties, with the same resource. -/
def swapRoles (P : ControlledNLQC X Y QA QB OA OB) : ControlledNLQC X Y QA QB OB OA where
  RA := P.RA
  RB := P.RB
  KA := P.MA
  KB := P.MB
  MA := P.KA
  MB := P.KB
  EA := P.EB
  EB := P.EA
  resource := P.resource
  resource_unit := P.resource_unit
  encA x := (P.encA x).submatrix (Equiv.prodComm P.MA P.KA) id
  encB y := (P.encB y).submatrix (Equiv.prodComm P.MB P.KB) id
  decA x y := (P.decB x y).submatrix id (Equiv.prodComm P.MA P.KB)
  decB x y := (P.decA x y).submatrix id (Equiv.prodComm P.MB P.KA)
  encA_isometry x := (P.encA_isometry x).submatrix_equiv _ (Equiv.refl _)
  encB_isometry y := (P.encB_isometry y).submatrix_equiv _ (Equiv.refl _)
  decA_isometry x y := (P.decB_isometry x y).submatrix_equiv (Equiv.refl _) _
  decB_isometry x y := (P.decA_isometry x y).submatrix_equiv (Equiv.refl _) _

/-- **The channel of the role swap** is the original channel followed by exchanging the two
outputs between the laboratories. -/
theorem channel_swapRoles (P : ControlledNLQC X Y QA QB OA OB) (x : X) (y : Y) :
    P.swapRoles.channel x y = (reindexMap (Equiv.prodComm OA OB)).comp (P.channel x y) := by
  rw [channel_eq_comp, channel_eq_comp P]
  change (kronMap (channelOf ((P.decB x y).submatrix id (Equiv.prodComm P.MA P.KB)))
    (channelOf ((P.decA x y).submatrix id (Equiv.prodComm P.MB P.KA)))).comp
    ((reindexMap (exchangeEquiv P.MA P.KA P.MB P.KB).symm).comp
    ((adConj ((P.encA x).submatrix (Equiv.prodComm P.MA P.KA) id ⊗ₖ
      (P.encB y).submatrix (Equiv.prodComm P.MB P.KB) id)).comp
    (adConj (insertResource QA QB P.resource)))) = _
  rw [channelOf_submatrix_right, channelOf_submatrix_right, kronMap_comp, kronMap_swap,
    kronecker_submatrix_left, adConj_submatrix_left, kronMap_reindexMap]
  simp only [LinearMap.comp_assoc, reindexMap_comp_reindexMap_assoc]
  congr 2

end Swap

end ControlledNLQC

end NLQC.Core
