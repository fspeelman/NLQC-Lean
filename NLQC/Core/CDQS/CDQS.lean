module

public import NLQC.Core.Protocols.ComplementaryRecovery
public import NLQC.Core.Protocols.ControlledMarginals

@[expose] public section

/-!
# Conditional disclosure of quantum secrets (CDQS and CDQS')
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker ComplexOrder

/-- **A CDQS protocol**: Alice's isometry `Q ⊗ R_A → M_A ⊗ E_A` (input `x`), Bob's isometry
`R_B → M_B ⊗ E_B` (input `y`), a pure shared resource; messages `M_A, M_B` to the referee. -/
structure CDQS (X Y Q : Type) [Fintype Q] [DecidableEq Q] where
  /-- Alice's resource register. -/
  RA : Type
  /-- Bob's resource register. -/
  RB : Type
  /-- Alice's message to the referee. -/
  MA : Type
  /-- Bob's message to the referee. -/
  MB : Type
  /-- Alice's discarded register. -/
  EA : Type
  /-- Bob's discarded register. -/
  EB : Type
  [fRA : Fintype RA]
  [fRB : Fintype RB]
  [fMA : Fintype MA]
  [fMB : Fintype MB]
  [fEA : Fintype EA]
  [fEB : Fintype EB]
  [dRA : DecidableEq RA]
  [dRB : DecidableEq RB]
  [dMA : DecidableEq MA]
  [dMB : DecidableEq MB]
  [dEA : DecidableEq EA]
  [dEB : DecidableEq EB]
  /-- The shared pure resource state. -/
  resource : RA × RB → ℂ
  resource_unit : IsUnitVector resource
  /-- Alice's isometry for input `x`. -/
  encA : X → Matrix (MA × EA) (Q × RA) ℂ
  /-- Bob's isometry for input `y`. -/
  encB : Y → Matrix (MB × EB) RB ℂ
  encA_isometry : ∀ x, IsIsometry (encA x)
  encB_isometry : ∀ y, IsIsometry (encB y)

attribute [instance] CDQS.fRA CDQS.fRB CDQS.fMA CDQS.fMB CDQS.fEA CDQS.fEB CDQS.dRA CDQS.dRB
  CDQS.dMA CDQS.dMB CDQS.dEA CDQS.dEB

/-- Inserting the resource: `|q⟩ ↦ |q⟩ ⊗ |η⟩`, registers `((Q, R_A), R_B)`. -/
def resourceIn {Q RA RB : Type} [DecidableEq Q] (η : RA × RB → ℂ) : Matrix ((Q × RA) × RB) Q ℂ :=
  Matrix.of fun p q => if p.1.1 = q then η (p.1.2, p.2) else 0

theorem isIsometry_resourceIn {Q RA RB : Type} [Fintype Q] [DecidableEq Q] [Fintype RA]
    [Fintype RB] {η : RA × RB → ℂ} (hη : IsUnitVector η) : IsIsometry (resourceIn (Q := Q) η) := by
  unfold IsIsometry
  ext q q'
  simp only [resourceIn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)]
  by_cases h : q = q'
  · subst h
    simp only [↓reduceIte]
    have e : ∀ a b, star (η (a, b)) * η (a, b) = ((Complex.normSq (η (a, b)) : ℝ) : ℂ) :=
      fun a b => by rw [Complex.normSq_eq_conj_mul_self]; rfl
    have h2 : ∑ a, ∑ b, Complex.normSq (η (a, b)) = 1 := by
      rw [← Fintype.sum_prod_type']; exact hη
    simp only [e]
    exact_mod_cast h2
  · simp [h]

theorem resourceIn_mul {Q Q' RA RB : Type} [Fintype Q] [DecidableEq Q] [Fintype Q']
    [DecidableEq Q'] [Fintype RA] [DecidableEq RA] [Fintype RB] [DecidableEq RB]
    (η : RA × RB → ℂ) (U : Matrix Q Q' ℂ) :
    ((U ⊗ₖ (1 : Matrix RA RA ℂ)) ⊗ₖ (1 : Matrix RB RB ℂ)) * resourceIn η = resourceIn η * U := by
  ext ⟨⟨q, ra⟩, rb⟩ q'
  simp only [resourceIn, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

theorem stineKron_mul_left {ι ι' κ κ' ε δ ν : Type} [Fintype ι] [Fintype ι'] [Fintype ν]
    [DecidableEq ι'] (A : Matrix (κ × ε) ν ℂ) (M : Matrix ν ι ℂ) (B : Matrix (κ' × δ) ι' ℂ) :
    stineKron (A * M) B = stineKron A B * (M ⊗ₖ (1 : Matrix ι' ι' ℂ)) := by
  ext p ⟨i, i'⟩
  simp [stineKron, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace CDQS

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The Stinespring isometry** `Q → (M_A, M_B) ⊗ (E_A, E_B)` of the protocol. -/
def stine (C : CDQS X Y Q) (x : X) (y : Y) : Matrix ((C.MA × C.MB) × (C.EA × C.EB)) Q ℂ :=
  stineKron (C.encA x) (C.encB y) * resourceIn C.resource

theorem stine_apply (C : CDQS X Y Q) (x : X) (y : Y) (ma : C.MA) (mb : C.MB) (ea : C.EA)
    (eb : C.EB) (q : Q) :
    C.stine x y ((ma, mb), (ea, eb)) q =
      ∑ ra, ∑ rb, C.encA x (ma, ea) (q, ra) * C.encB y (mb, eb) rb * C.resource (ra, rb) := by
  simp only [stine, stineKron, resourceIn, Matrix.mul_apply, Matrix.submatrix_apply,
    kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single q (fun b _ hb => by simp [hb]) (by simp)]
  simp [medialEquiv]

theorem isIsometry_stine (C : CDQS X Y Q) (x : X) (y : Y) : IsIsometry (C.stine x y) :=
  (isIsometry_stineKron (C.encA_isometry x) (C.encB_isometry y)).mul
    (isIsometry_resourceIn C.resource_unit)

/-- **The CDQS channel** `N^{x,y} : Q → (M_A, M_B)`. -/
def channel (C : CDQS X Y Q) (x : X) (y : Y) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ :=
  channelOf (C.stine x y)

/-- The Stinespring isometry with the discarded registers first. -/
def compStine (C : CDQS X Y Q) (x : X) (y : Y) : Matrix ((C.EA × C.EB) × (C.MA × C.MB)) Q ℂ :=
  (C.stine x y).submatrix (Equiv.prodComm _ _) id

/-- **The complementary channel** `Q → (E_A, E_B)`. -/
def compChannel (C : CDQS X Y Q) (x : X) (y : Y) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix (C.EA × C.EB) (C.EA × C.EB) ℂ :=
  channelOf (C.compStine x y)

theorem isChannel_channel (C : CDQS X Y Q) (x : X) (y : Y) : IsChannel (C.channel x y) :=
  isChannel_channelOf (C.isIsometry_stine x y)

theorem isChannel_compChannel (C : CDQS X Y Q) (x : X) (y : Y) :
    IsChannel (C.compChannel x y) :=
  isChannel_channelOf ((C.isIsometry_stine x y).submatrix_equiv _ (Equiv.refl _))

/-! ### Correctness and security -/

/-- **`ε`-correct CDQS** (half-norm): for `f x y = true` a decoder channel recovers `Q`. -/
def Correct (C : CDQS X Y Q) (f : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, f x y = true → ∃ D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix Q Q ℂ,
    IsChannel D ∧ diamondError (D.comp (C.channel x y)) LinearMap.id ≤ ε

/-- **`δ`-secure CDQS** (half-norm): for `f x y = false` the messages are simulated by a
fixed state `σ^{x,y}`. -/
def Secure (C : CDQS X Y Q) (f : X → Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, f x y = false → ∃ σ : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ,
    σ.PosSemidef ∧ trace σ = 1 ∧ diamondError (C.channel x y) (replaceMap σ) ≤ δ

/-- The paper's `ρ_M(s, x, y)`: the messages for the classical secret `s`. -/
def secretState (C : CDQS X Y Q) (x : X) (y : Y) (s : Q) :
    Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ :=
  C.channel x y (Matrix.single s s 1)

/-- **`ε`-correct CDQS'** (classical secret `s ∈ Q`, read in the computational basis): a
decoder channel outputs `s` with probability at least `1 - ε`. -/
def CorrectC (C : CDQS X Y Q) (f : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, f x y = true → ∃ D : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ →ₗ[ℂ] Matrix Q Q ℂ,
    IsChannel D ∧ ∀ s, 1 - ε ≤ (D (C.secretState x y s) s s).re

/-- **`δ`-secure CDQS'**: a simulator state within trace distance `δ` of every
`ρ_M(s, x, y)`. -/
def SecureC (C : CDQS X Y Q) (f : X → Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, f x y = false → ∃ σ : Matrix (C.MA × C.MB) (C.MA × C.MB) ℂ,
    σ.PosSemidef ∧ trace σ = 1 ∧ ∀ s, Broadcast.traceDist σ (C.secretState x y s) ≤ δ

/-! ### Local pre-processing of the secret -/

section Pre

variable {Q' : Type} [Fintype Q'] [DecidableEq Q']

/-- Alice applies the isometry `U : Q' → Q` to the secret before the protocol. -/
@[reducible] def pre (C : CDQS X Y Q) (U : Matrix Q Q' ℂ) (hU : IsIsometry U) : CDQS X Y Q' where
  RA := C.RA
  RB := C.RB
  MA := C.MA
  MB := C.MB
  EA := C.EA
  EB := C.EB
  resource := C.resource
  resource_unit := C.resource_unit
  encA x := C.encA x * (U ⊗ₖ (1 : Matrix C.RA C.RA ℂ))
  encB := C.encB
  encA_isometry x := (C.encA_isometry x).mul (hU.kronecker isIsometry_one)
  encB_isometry := C.encB_isometry

theorem stine_pre (C : CDQS X Y Q) (U : Matrix Q Q' ℂ) (hU : IsIsometry U) (x : X) (y : Y) :
    (C.pre U hU).stine x y = C.stine x y * U := by
  have key : stineKron (C.encA x * (U ⊗ₖ (1 : Matrix C.RA C.RA ℂ))) (C.encB y) *
      resourceIn C.resource = stineKron (C.encA x) (C.encB y) * resourceIn C.resource * U := by
    rw [stineKron_mul_left, Matrix.mul_assoc, resourceIn_mul, ← Matrix.mul_assoc]
  exact key

theorem channel_pre (C : CDQS X Y Q) (U : Matrix Q Q' ℂ) (hU : IsIsometry U) (x : X) (y : Y) :
    (C.pre U hU).channel x y = (C.channel x y).comp (adConj U) := by
  change channelOf ((C.pre U hU).stine x y) = channelOf (C.stine x y) ∘ₗ adConj U
  rw [stine_pre]
  change channelOf (C.stine x y * U) = channelOf (C.stine x y) ∘ₗ adConj U
  rw [channelOf_eq_comp (C.stine x y * U), channelOf_eq_comp (C.stine x y),
    ← adConj_comp_adConj, LinearMap.comp_assoc]

end Pre

end CDQS

/-! ### Relabelled Stinespring matrices -/

section Relabel

variable {ι κ ε κ' ε' : Type} [Fintype ι] [Fintype ε] [Fintype ε'] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Relabelling the kept and the discarded registers. -/
theorem channelOf_submatrix_prodCongr (F : Matrix (κ × ε) ι ℂ) (eκ : κ' ≃ κ) (eε : ε' ≃ ε) :
    channelOf (F.submatrix (Equiv.prodCongr eκ eε) id) =
      (reindexMap eκ.symm).comp (channelOf F) := by
  have h : F.submatrix (Equiv.prodCongr eκ eε) id =
      (F.submatrix (Equiv.prodCongr (Equiv.refl κ) eε) id).submatrix
        (Equiv.prodCongr eκ (Equiv.refl ε')) id := by
    ext p q; rfl
  rw [h, ← channelOf_submatrix_env F eε]
  ext X k l
  simp [channelOf_apply, Matrix.mul_apply]

/-- Discarding a one-point input register. -/
theorem channelOf_mul_dropUnit (F : Matrix (κ × ε) ι ℂ) :
    channelOf (F * dropUnit ι) = (channelOf F).comp (ptraceB ι Unit) := by
  rw [channelOf_eq_comp, channelOf_eq_comp, ← adConj_comp_adConj, ptraceB_unit_eq_adConj,
    LinearMap.comp_assoc]

omit [Fintype ε] in
/-- A one-point input register read off by `Prod.fst`. -/
theorem submatrix_fst_eq_mul_dropUnit {κ'' : Type} (F : Matrix κ'' ι ℂ) {ρ : Type} (r : ρ → κ'') :
    F.submatrix r Prod.fst = F.submatrix r id * dropUnit ι := by
  ext k ⟨i, u⟩
  simp [dropUnit, Matrix.mul_apply, Matrix.one_apply]

/-- Relabelled Stinespring matrix with a one-point input register. -/
theorem channelOf_submatrix_prodCongr_fst (F : Matrix (κ × ε) ι ℂ) (eκ : κ' ≃ κ)
    (eε : ε' ≃ ε) :
    channelOf (F.submatrix (Equiv.prodCongr eκ eε) Prod.fst) =
      ((reindexMap eκ.symm).comp (channelOf F)).comp (ptraceB ι Unit) := by
  rw [submatrix_fst_eq_mul_dropUnit, channelOf_mul_dropUnit, channelOf_submatrix_prodCongr]

end Relabel

/-! ### From CDQS to one-round protocols -/

namespace CDQS

variable {X Y Q OA OB GA GB : Type} [Fintype Q] [DecidableEq Q] [Fintype OA] [DecidableEq OA]
  [Fintype OB] [DecidableEq OB] [Fintype GA] [DecidableEq GA] [Fintype GB] [DecidableEq GB]

/-- **The one-round protocol of a CDQS protocol**: Alice keeps `E_A` and sends `M_A`, Bob
keeps `M_B` and sends `E_B`; then Alice applies `dA^{x,y}` to `(E_A, E_B)` and Bob `dB^{x,y}` to
`(M_B, M_A)`. -/
@[reducible] def toNLQC (C : CDQS X Y Q) (dA : X → Y → Matrix (OA × GA) (C.EA × C.EB) ℂ)
    (dB : X → Y → Matrix (OB × GB) (C.MB × C.MA) ℂ) (hA : ∀ x y, IsIsometry (dA x y))
    (hB : ∀ x y, IsIsometry (dB x y)) : ControlledNLQC X Y Q Unit OA OB where
  RA := C.RA
  RB := C.RB
  KA := C.EA
  KB := C.MB
  MA := C.MA
  MB := C.EB
  EA := GA
  EB := GB
  resource := C.resource
  resource_unit := C.resource_unit
  encA x := (C.encA x).submatrix (Equiv.prodComm C.EA C.MA) id
  encB y := (C.encB y).submatrix id (Equiv.uniqueProd C.RB Unit)
  decA := dA
  decB := dB
  encA_isometry x := (C.encA_isometry x).submatrix_equiv _ (Equiv.refl _)
  encB_isometry y := (C.encB_isometry y).submatrix_equiv (Equiv.refl _) _
  decA_isometry := hA
  decB_isometry := hB

variable (C : CDQS X Y Q) (dA : X → Y → Matrix (OA × GA) (C.EA × C.EB) ℂ)
  (dB : X → Y → Matrix (OB × GB) (C.MB × C.MA) ℂ) (hA : ∀ x y, IsIsometry (dA x y))
  (hB : ∀ x y, IsIsometry (dB x y))

/-- The swap of Bob's holding `(M_B, M_A)` with the messages `(M_A, M_B)`, Alice's holding
first. -/
def holdEquiv (A B C D : Type) : (A × B) × (C × D) ≃ (D × C) × (A × B) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm C D)).trans (Equiv.prodComm _ _)

theorem toNLQC_firstStine (x : X) (y : Y) :
    (C.toNLQC dA dB hA hB).firstStine x y =
      (C.stine x y).submatrix (holdEquiv C.EA C.EB C.MB C.MA) (Prod.fst : Q × Unit → Q) := by
  ext ⟨⟨ea, eb⟩, ⟨mb, ma⟩⟩ ⟨q, u⟩
  exact (ControlledNLQC.firstStine_apply _ x y ea eb mb ma q u).trans
    (stine_apply C x y ma mb ea eb q).symm

/-- **Alice's marginal** of `toNLQC`: her decoder on the complementary channel. -/
theorem toNLQC_ptraceB_comp_channel (x : X) (y : Y) :
    (ptraceB OA OB).comp ((C.toNLQC dA dB hA hB).channel x y) =
      ((channelOf (dA x y)).comp (C.compChannel x y)).comp (ptraceB Q Unit) := by
  rw [ControlledNLQC.ptraceB_comp_channel, toNLQC_firstStine]
  have key : channelOf ((C.compStine x y).submatrix (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm C.MB C.MA)) (Prod.fst : Q × Unit → Q)) =
        (C.compChannel x y).comp (ptraceB Q Unit) := by
    rw [channelOf_submatrix_prodCongr_fst, Equiv.refl_symm, reindexMap_refl, LinearMap.id_comp]
    rfl
  exact (congrArg (fun Φ => (channelOf (dA x y)).comp Φ) key).trans
    (LinearMap.comp_assoc _ _ _).symm

/-- **Bob's marginal** of `toNLQC`: his decoder on the CDQS channel. -/
theorem toNLQC_ptraceA_comp_channel (x : X) (y : Y) :
    (ptraceA OA OB).comp ((C.toNLQC dA dB hA hB).channel x y) =
      (((channelOf (dB x y)).comp (reindexMap (Equiv.prodComm C.MA C.MB))).comp
        (C.channel x y)).comp (ptraceB Q Unit) := by
  rw [ControlledNLQC.ptraceA_comp_channel, toNLQC_firstStine]
  have key : channelOf ((C.stine x y).submatrix (Equiv.prodCongr (Equiv.prodComm C.MB C.MA)
      (Equiv.refl _)) (Prod.fst : Q × Unit → Q)) =
        ((reindexMap (Equiv.prodComm C.MA C.MB)).comp (C.channel x y)).comp (ptraceB Q Unit) := by
    rw [channelOf_submatrix_prodCongr_fst]
    rfl
  exact (congrArg (fun Φ => (channelOf (dB x y)).comp Φ) key).trans (by
    simp only [LinearMap.comp_assoc])

end CDQS

/-! ### From one-round protocols to CDQS -/

namespace ControlledNLQC

variable {X Y Q OA OB : Type} [Fintype Q] [DecidableEq Q] [Fintype OA] [DecidableEq OA]
  [Fintype OB] [DecidableEq OB]

/-- **The CDQS protocol of a one-round protocol**: the messages to the referee are what Bob
holds after the exchange, `(M_A, K_B)`; Alice's kept `K_A` and Bob's message `M_B` are
discarded. -/
@[reducible] def toCDQS (P : ControlledNLQC X Y Q Unit OA OB) : CDQS X Y Q where
  RA := P.RA
  RB := P.RB
  MA := P.MA
  MB := P.KB
  EA := P.KA
  EB := P.MB
  resource := P.resource
  resource_unit := P.resource_unit
  encA x := (P.encA x).submatrix (Equiv.prodComm P.MA P.KA) id
  encB y := (P.encB y).submatrix id (Equiv.uniqueProd P.RB Unit).symm
  encA_isometry x := (P.encA_isometry x).submatrix_equiv _ (Equiv.refl _)
  encB_isometry y := (P.encB_isometry y).submatrix_equiv (Equiv.refl _) _

variable (P : ControlledNLQC X Y Q Unit OA OB)

theorem toCDQS_firstStine (x : X) (y : Y) :
    P.firstStine x y =
      (P.toCDQS.stine x y).submatrix
        (CDQS.holdEquiv P.toCDQS.EA P.toCDQS.EB P.toCDQS.MB P.toCDQS.MA)
        (Prod.fst : Q × Unit → Q) := by
  ext ⟨⟨ka, mb⟩, ⟨kb, ma⟩⟩ ⟨q, u⟩
  exact (firstStine_apply P x y ka mb kb ma q u).trans
    (CDQS.stine_apply P.toCDQS x y ma kb ka mb q).symm

/-- **Alice's marginal** through the complementary channel of `toCDQS`. -/
theorem toCDQS_ptraceB_comp_channel (x : X) (y : Y) :
    (ptraceB OA OB).comp (P.channel x y) =
      ((channelOf (P.decA x y)).comp (P.toCDQS.compChannel x y)).comp (ptraceB Q Unit) := by
  rw [ptraceB_comp_channel, toCDQS_firstStine]
  have key : channelOf ((P.toCDQS.compStine x y).submatrix (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm P.toCDQS.MB P.toCDQS.MA)) (Prod.fst : Q × Unit → Q)) =
        (P.toCDQS.compChannel x y).comp (ptraceB Q Unit) := by
    rw [channelOf_submatrix_prodCongr_fst, Equiv.refl_symm, reindexMap_refl, LinearMap.id_comp]
    rfl
  exact (congrArg (fun Φ => (channelOf (P.decA x y)).comp Φ) key).trans
    (LinearMap.comp_assoc _ _ _).symm

/-- **Bob's marginal** through the CDQS channel of `toCDQS`. -/
theorem toCDQS_ptraceA_comp_channel (x : X) (y : Y) :
    (ptraceA OA OB).comp (P.channel x y) =
      (((channelOf (P.decB x y)).comp (reindexMap (Equiv.prodComm P.toCDQS.MA P.toCDQS.MB))).comp
        (P.toCDQS.channel x y)).comp (ptraceB Q Unit) := by
  rw [ptraceA_comp_channel, toCDQS_firstStine]
  have key : channelOf ((P.toCDQS.stine x y).submatrix
      (Equiv.prodCongr (Equiv.prodComm P.toCDQS.MB P.toCDQS.MA) (Equiv.refl _))
      (Prod.fst : Q × Unit → Q)) =
        ((reindexMap (Equiv.prodComm P.toCDQS.MA P.toCDQS.MB)).comp (P.toCDQS.channel x y)).comp
          (ptraceB Q Unit) := by
    rw [channelOf_submatrix_prodCongr_fst]
    rfl
  exact (congrArg (fun Φ => (channelOf (P.decB x y)).comp Φ) key).trans (by
    simp only [LinearMap.comp_assoc])

end ControlledNLQC

end NLQC.Core
