module

public import NLQC.Core.Protocols.ControlledTasks
public import NLQC.Core.Protocols.ResourcePlus

@[expose] public section

/-!
# Coherently controlled non-local quantum computations

A coherent NLQC is a one-round LOSQC protocol without classical inputs
(`ControlledNLQC Unit Unit`): the control strings `x`, `y` are quantum registers `|x⟩_A`,
`|y⟩_B` held by Alice and Bob (arXiv:2505.23893v3, `def:coherent_phase`, `def:coherentU`).

* `ImplementsUnitary P W ε`: the channel of `P` is `ε`-close (half diamond norm) to `Ad_W`.
* `ctrlU U`: the controlled family `Σ_{x,y} |x⟩⟨x| ⊗ |y⟩⟨y| ⊗ U x y` on `(X × A) × (Y × B)`;
  `cfU f U` is the coherently controlled `U^{f(x,y)}`.
* `idProtocol PA PB`: the protocol doing nothing (identity channel, `channel_idProtocol`).
* `sandwich P FA FB GA GB`: local isometries `F` before and `G` after `P`, with passenger
  registers `PA`, `PB` kept aside (`channel_sandwich`).
* `withState P φ`: part of the input of `P` is a shared state `φ`, added to the resource
  (`channel_withState`).
* Error transfer: `diamondError_sandwich_le`, `diamondError_withState_le`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

/-! ### Stinespring matrices of the form `W ⊗ v` -/

section Stine

variable {ι κ ε ν : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Fintype ν]

omit [Fintype κ] in
theorem channelOf_comp_adConj [DecidableEq κ] (G : Matrix (κ × ε) ν ℂ) (M : Matrix ν ι ℂ) :
    (channelOf G).comp (adConj M) = channelOf (G * M) := by
  ext X i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype κ] in
/-- A Stinespring matrix `W ⊗ v` with a unit vector `v` on the environment gives `Ad_W`. -/
theorem channelOf_eq_adConj_of {K : Matrix (κ × ε) ι ℂ} {W : Matrix κ ι ℂ} {v : ε → ℂ}
    (hv : ∑ e, star (v e) * v e = 1) (h : ∀ k e i, K (k, e) i = W k i * v e) :
    channelOf K = adConj W := by
  ext X a b
  simp only [channelOf_apply, ptraceB_apply, adConj_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, h, star_mul']
  have e : ∀ e, ∑ x, (∑ y, W a y * v e * X y x) * (star (W b x) * star (v e)) =
      (v e * star (v e)) * ∑ x, (∑ y, W a y * X y x) * star (W b x) := fun e => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  simp only [e, ← Finset.sum_mul]
  rw [show ∑ e, v e * star (v e) = 1 by rw [← hv]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
    one_mul]

end Stine

/-! ### Coherent tasks -/

section Tasks

variable {QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]

/-- **`P` implements the unitary (or isometry) `W` up to diamond error `ε`.** -/
def ImplementsUnitary (P : ControlledNLQC Unit Unit QA QB OA OB)
    (W : Matrix (OA × OB) (QA × QB) ℂ) (ε : ℝ) : Prop :=
  diamondError (P.channel () ()) (adConj W) ≤ ε

end Tasks

/-- **The controlled family** `Σ_{x,y} |x⟩⟨x|_A ⊗ |y⟩⟨y|_B ⊗ (U x y)_{A'B'}`, with Alice holding
`(x, a)` and Bob `(y, b)`. -/
def ctrlU {X Y A B : Type} [DecidableEq X] [DecidableEq Y]
    (U : X → Y → Matrix (A × B) (A × B) ℂ) :
    Matrix ((X × A) × (Y × B)) ((X × A) × (Y × B)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then
    U q.1.1 q.2.1 (p.1.2, p.2.2) (q.1.2, q.2.2) else 0

/-- **`Cf-U`** (`def:coherentU`): `U^{f(x,y)}` controlled coherently on `|x⟩_A|y⟩_B`. -/
def cfU {X Y A B : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (f : X → Y → Bool) (U : Matrix (A × B) (A × B) ℂ) :
    Matrix ((X × A) × (Y × B)) ((X × A) × (Y × B)) ℂ :=
  ctrlU fun x y => if f x y then U else 1

/-! ### The identity protocol -/

namespace ControlledNLQC

variable {X Y : Type}

/-- **The protocol doing nothing**: each party keeps its register; no resource. -/
def idProtocol (PA PB : Type) [Fintype PA] [Fintype PB] [DecidableEq PA] [DecidableEq PB] :
    ControlledNLQC X Y PA PB PA PB where
  RA := Unit
  RB := Unit
  KA := PA
  KB := PB
  MA := Unit
  MB := Unit
  EA := Unit
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := 1
  encB _ := 1
  decA _ _ := 1
  decB _ _ := 1
  encA_isometry _ := isIsometry_one
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one
  decB_isometry _ _ := isIsometry_one

theorem channel_idProtocol (PA PB : Type) [Fintype PA] [Fintype PB] [DecidableEq PA]
    [DecidableEq PB] (x : X) (y : Y) : (idProtocol (X := X) (Y := Y) PA PB).channel x y =
      LinearMap.id := by
  change channelOf (globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ))
    (1 : Matrix (PA × Unit) (PA × Unit) ℂ) (1 : Matrix (PB × Unit) (PB × Unit) ℂ)
    (1 : Matrix (PA × Unit) (PA × Unit) ℂ) (1 : Matrix (PB × Unit) (PB × Unit) ℂ)) = _
  refine (channelOf_eq_adConj_of (W := 1) (v := fun _ : Unit × Unit => (1 : ℂ)) (by simp)
    ?_).trans ?_
  · intro k e i
    simp [globalIsometryRegrouped, globalIsometry, decoder, encodedState, Matrix.mul_apply,
      insertResource_apply, Fintype.sum_prod_type, Matrix.one_apply, exchangeMatrix_apply,
      ← Prod.ext_iff]
  · ext X i j
    simp

/-! ### Local isometries around a protocol, with passengers -/

section Sandwich

variable {QA QB OA OB PA PB QA' QB' OA' OB' EA' EB' : Type}
  [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB] [Fintype PA] [Fintype PB]
  [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB'] [Fintype EA'] [Fintype EB']
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq PA]
  [DecidableEq PB] [DecidableEq QA'] [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB']
  [DecidableEq EA'] [DecidableEq EB']

/-- **Local isometries around a protocol.** Alice applies `F_A : Q_A' → P_A ⊗ Q_A`, runs `P` on
`Q_A` while keeping the passenger `P_A`, and finally applies `G_A : P_A ⊗ O_A → O_A' ⊗ E_A'`
(environment discarded); Bob likewise. Same resource as `P`. -/
def sandwich (P : ControlledNLQC X Y QA QB OA OB) (FA : Matrix (PA × QA) QA' ℂ)
    (FB : Matrix (PB × QB) QB' ℂ) (GA : Matrix (OA' × EA') (PA × OA) ℂ)
    (GB : Matrix (OB' × EB') (PB × OB) ℂ) (hFA : IsIsometry FA) (hFB : IsIsometry FB)
    (hGA : IsIsometry GA) (hGB : IsIsometry GB) : ControlledNLQC X Y QA' QB' OA' OB' :=
  (((idProtocol PA PB).par P).pre (fun _ => FA) (fun _ => FB) (fun _ => hFA)
    (fun _ => hFB)).post (fun _ _ => GA) (fun _ _ => GB) (fun _ _ => hGA) (fun _ _ => hGB)

/-- The channel obtained by putting local isometries around a channel `T`. -/
noncomputable def sandwichMap (FA : Matrix (PA × QA) QA' ℂ) (FB : Matrix (PB × QB) QB' ℂ)
    (GA : Matrix (OA' × EA') (PA × OA) ℂ) (GB : Matrix (OB' × EB') (PB × OB) ℂ)
    (T : Matrix (QA × QB) (QA × QB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ) :
    Matrix (QA' × QB') (QA' × QB') ℂ →ₗ[ℂ] Matrix (OA' × OB') (OA' × OB') ℂ :=
  (kronMap (channelOf GA) (channelOf GB)).comp ((reindexMap (medialEquiv PA PB OA OB)).comp
    ((kronMap (LinearMap.id : Matrix (PA × PB) (PA × PB) ℂ →ₗ[ℂ] _) T).comp
      ((reindexMap (medialEquiv PA QA PB QB)).comp (adConj (FA ⊗ₖ FB)))))

theorem channel_sandwich (P : ControlledNLQC X Y QA QB OA OB) (FA : Matrix (PA × QA) QA' ℂ)
    (FB : Matrix (PB × QB) QB' ℂ) (GA : Matrix (OA' × EA') (PA × OA) ℂ)
    (GB : Matrix (OB' × EB') (PB × OB) ℂ) (hFA : IsIsometry FA) (hFB : IsIsometry FB)
    (hGA : IsIsometry GA) (hGB : IsIsometry GB) (x : X) (y : Y) :
    (sandwich P FA FB GA GB hFA hFB hGA hGB).channel x y =
      sandwichMap FA FB GA GB (P.channel x y) := by
  rw [sandwich, channel_post, channel_pre, channel_par, channel_idProtocol, sandwichMap]
  simp only [LinearMap.comp_assoc]

theorem sandwich_resource (P : ControlledNLQC X Y QA QB OA OB) (FA : Matrix (PA × QA) QA' ℂ)
    (FB : Matrix (PB × QB) QB' ℂ) (GA : Matrix (OA' × EA') (PA × OA) ℂ)
    (GB : Matrix (OB' × EB') (PB × OB) ℂ) (hFA : IsIsometry FA) (hFB : IsIsometry FB)
    (hGA : IsIsometry GA) (hGB : IsIsometry GB) (r : (Unit × P.RA) × (Unit × P.RB)) :
    (sandwich P FA FB GA GB hFA hFB hGA hGB).resource r = P.resource (r.1.2, r.2.2) := by
  change 1 * P.resource (r.1.2, r.2.2) = _
  rw [one_mul]

/-- **Error transfer through a sandwich.** -/
theorem diamondError_sandwich_le (P : ControlledNLQC X Y QA QB OA OB)
    (FA : Matrix (PA × QA) QA' ℂ) (FB : Matrix (PB × QB) QB' ℂ)
    (GA : Matrix (OA' × EA') (PA × OA) ℂ) (GB : Matrix (OB' × EB') (PB × OB) ℂ)
    (hFA : IsIsometry FA) (hFB : IsIsometry FB) (hGA : IsIsometry GA) (hGB : IsIsometry GB)
    (T : Matrix (QA × QB) (QA × QB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ) (x : X) (y : Y) :
    diamondError ((sandwich P FA FB GA GB hFA hFB hGA hGB).channel x y)
      (sandwichMap FA FB GA GB T) ≤ diamondError (P.channel x y) T := by
  rw [channel_sandwich, sandwichMap, sandwichMap]
  refine (diamondError_channel_comp_le ((isChannel_channelOf hGA).kronMap
    (isChannel_channelOf hGB)) _ _).trans ?_
  refine (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans ?_
  have hpre : IsChannel ((reindexMap (medialEquiv PA QA PB QB)).comp (adConj (FA ⊗ₖ FB))) :=
    (isChannel_reindexMap _).comp (isChannel_adConj (hFA.kronecker hFB))
  refine (diamondError_comp_channel_le hpre _ _).trans ?_
  refine (diamondError_kronMap_le (P.isChannel_channel x y) isChannel_id).trans ?_
  rw [diamondError_self, zero_add]

/-- The Stinespring matrix of `sandwichMap` around `Ad_W`. -/
noncomputable def sandwichMat (FA : Matrix (PA × QA) QA' ℂ) (FB : Matrix (PB × QB) QB' ℂ)
    (GA : Matrix (OA' × EA') (PA × OA) ℂ) (GB : Matrix (OB' × EB') (PB × OB) ℂ)
    (W : Matrix (OA × OB) (QA × QB) ℂ) : Matrix ((OA' × OB') × (EA' × EB')) (QA' × QB') ℂ :=
  stineKron GA GB * ((((1 : Matrix (PA × PB) (PA × PB) ℂ) ⊗ₖ W).submatrix
    (medialEquiv PA PB OA OB).symm (medialEquiv PA QA PB QB)) * (FA ⊗ₖ FB))

omit [DecidableEq QA'] [DecidableEq QB'] in
theorem sandwichMap_adConj (FA : Matrix (PA × QA) QA' ℂ) (FB : Matrix (PB × QB) QB' ℂ)
    (GA : Matrix (OA' × EA') (PA × OA) ℂ) (GB : Matrix (OB' × EB') (PB × OB) ℂ)
    (W : Matrix (OA × OB) (QA × QB) ℂ) :
    sandwichMap FA FB GA GB (adConj W) = channelOf (sandwichMat FA FB GA GB W) := by
  have hid : (LinearMap.id : Matrix (PA × PB) (PA × PB) ℂ →ₗ[ℂ] _) = adConj 1 := by
    ext Z i j; simp
  have h1 : ∀ (K : Matrix ((PA × PB) × (OA × OB)) ((PA × PB) × (QA × QB)) ℂ),
      (reindexMap (medialEquiv PA PB OA OB)).comp ((adConj K).comp
        ((reindexMap (medialEquiv PA QA PB QB)).comp (adConj (FA ⊗ₖ FB)))) =
      adConj (K.submatrix (medialEquiv PA PB OA OB).symm (medialEquiv PA QA PB QB) *
        (FA ⊗ₖ FB)) := fun K => by
    rw [← LinearMap.comp_assoc (adConj (FA ⊗ₖ FB)), ← LinearMap.comp_assoc,
      reindex_adConj_reindex, adConj_comp_adConj]
  rw [sandwichMap, sandwichMat, hid, kronMap_adConj, kronMap_channelOf, h1,
    channelOf_comp_adConj]

omit [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB'] [Fintype EA'] [Fintype EB']
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq QA']
  [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB'] [DecidableEq EA'] [DecidableEq EB'] in
theorem sandwichMat_apply (FA : Matrix (PA × QA) QA' ℂ) (FB : Matrix (PB × QB) QB' ℂ)
    (GA : Matrix (OA' × EA') (PA × OA) ℂ) (GB : Matrix (OB' × EB') (PB × OB) ℂ)
    (W : Matrix (OA × OB) (QA × QB) ℂ) (oa : OA') (ob : OB') (ea : EA') (eb : EB') (qa : QA')
    (qb : QB') :
    sandwichMat FA FB GA GB W ((oa, ob), (ea, eb)) (qa, qb) =
      ∑ pa, ∑ a, ∑ pb, ∑ b, ∑ a', ∑ b', GA (oa, ea) (pa, a) * GB (ob, eb) (pb, b) *
        W (a, b) (a', b') * FA (pa, a') qa * FB (pb, b') qb := by
  simp only [sandwichMat, stineKron, Matrix.mul_apply, Matrix.submatrix_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, id_eq, medialEquiv,
    Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Prod.mk.injEq, ite_and]
  simp only [ite_mul, one_mul, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun pb _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single pa (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single pb (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun b' _ => ?_
  ring

/-- **Implementing a unitary through a sandwich**: if the local isometries turn `Ad_W` into
`Ad_W'`, a sandwich of an `ε`-implementation of `W` is an `ε`-implementation of `W'`. -/
theorem _root_.NLQC.Core.ImplementsUnitary.sandwich {P : ControlledNLQC Unit Unit QA QB OA OB}
    {W : Matrix (OA × OB) (QA × QB) ℂ} {ε : ℝ} (h : ImplementsUnitary P W ε)
    {FA : Matrix (PA × QA) QA' ℂ} {FB : Matrix (PB × QB) QB' ℂ}
    {GA : Matrix (OA' × EA') (PA × OA) ℂ} {GB : Matrix (OB' × EB') (PB × OB) ℂ}
    (hFA : IsIsometry FA) (hFB : IsIsometry FB) (hGA : IsIsometry GA) (hGB : IsIsometry GB)
    {W' : Matrix (OA' × OB') (QA' × QB') ℂ}
    (hW : sandwichMap FA FB GA GB (adConj W) = adConj W') :
    ImplementsUnitary (sandwich P FA FB GA GB hFA hFB hGA hGB) W' ε := by
  unfold ImplementsUnitary
  rw [← hW]
  exact (diamondError_sandwich_le P FA FB GA GB hFA hFB hGA hGB _ () ()).trans h

end Sandwich

end ControlledNLQC

/-! ### Copying a classical function of the control register -/

section Copy

variable {X X' A : Type} [Fintype X] [Fintype X'] [Fintype A] [DecidableEq X] [DecidableEq X']
  [DecidableEq A]

/-- `|x', a⟩ ↦ |x'⟩ ⊗ |α x', a⟩`: copy `α x'` into a fresh control register. -/
def copyMat (α : X' → X) : Matrix (X' × (X × A)) (X' × A) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = α q.1 ∧ p.2.2 = q.2 then 1 else 0

/-- `|x'⟩ ⊗ |x, a⟩ ↦ |x', a⟩ ⊗ |τ_{x'} x⟩_E` with `τ_{x'}` the transposition of `α x'` and
`x₀`: uncompute the copy, leaving `|x₀⟩` in the environment. -/
def uncopyMat (α : X' → X) (x₀ : X) : Matrix ((X' × A) × X) (X' × (X × A)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1 ∧ p.1.2 = q.2.2 ∧ p.2 = Equiv.swap (α q.1) x₀ q.2.1 then 1
    else 0

theorem isIsometry_copyMat (α : X' → X) : IsIsometry (copyMat (A := A) α) := by
  ext q q'
  simp only [copyMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero]
  obtain ⟨x, a⟩ := q
  obtain ⟨x', a'⟩ := q'
  by_cases h1 : x = x' <;> by_cases h2 : a = a' <;> simp [h1, h2, ite_and] <;> grind

theorem isIsometry_uncopyMat (α : X' → X) (x₀ : X) : IsIsometry (uncopyMat (A := A) α x₀) := by
  ext q q'
  simp only [uncopyMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero]
  obtain ⟨x', x, a⟩ := q
  obtain ⟨y', y, b⟩ := q'
  by_cases h1 : x' = y' <;> by_cases h2 : a = b <;> by_cases h3 : x = y <;>
    simp [h1, h2, h3, ite_and] <;> grind

end Copy

namespace ControlledNLQC

section Precomp

variable {X Y X' Y' A B : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype A]
  [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] [DecidableEq A]
  [DecidableEq B]

theorem sandwichMap_copy (α : X' → X) (β : Y' → Y) (x₀ : X) (y₀ : Y)
    (U : X → Y → Matrix (A × B) (A × B) ℂ) :
    sandwichMap (copyMat α) (copyMat β) (uncopyMat α x₀) (uncopyMat β y₀) (adConj (ctrlU U)) =
      adConj (ctrlU fun x' y' => U (α x') (β y')) := by
  rw [sandwichMap_adConj]
  refine channelOf_eq_adConj_of (v := fun e : X × Y => if e = (x₀, y₀) then 1 else 0)
    (by simp) ?_
  rintro ⟨⟨xa, a⟩, ⟨yb, b⟩⟩ ⟨ex, ey⟩ ⟨⟨xa', a'⟩, ⟨yb', b'⟩⟩
  rw [sandwichMat_apply]
  simp only [copyMat, uncopyMat, ctrlU, Matrix.of_apply, Fintype.sum_prod_type, ite_and,
    mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Prod.mk.injEq]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  by_cases h1 : yb = yb' <;> by_cases h2 : ey = y₀ <;> by_cases h3 : xa = xa' <;>
    by_cases h4 : ex = x₀ <;> simp [h1, h2, h3, h4]

variable {X0 Y0 : Type}

/-- **Composing the control with classical functions**: Alice copies `α x'` into a fresh control
register, Bob `β y'`, they run `P` on the copies and uncompute them. Same resource as `P`. -/
def precomp (P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B)) (α : X' → X) (β : Y' → Y)
    (x₀ : X) (y₀ : Y) : ControlledNLQC X0 Y0 (X' × A) (Y' × B) (X' × A) (Y' × B) :=
  sandwich P (copyMat α) (copyMat β) (uncopyMat α x₀) (uncopyMat β y₀) (isIsometry_copyMat α)
    (isIsometry_copyMat β) (isIsometry_uncopyMat α x₀) (isIsometry_uncopyMat β y₀)

theorem precomp_resource (P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B))
    (α : X' → X) (β : Y' → Y) (x₀ : X) (y₀ : Y) (r : (Unit × P.RA) × (Unit × P.RB)) :
    (P.precomp α β x₀ y₀).resource r = P.resource (r.1.2, r.2.2) :=
  sandwich_resource P _ _ _ _ _ _ _ _ r

/-- **`Cf-U` for `f` gives `Cf-U` for `f ∘ (α, β)`**, with the same resource and error. -/
theorem _root_.NLQC.Core.ImplementsUnitary.precomp {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)}
    {U : X → Y → Matrix (A × B) (A × B) ℂ} {ε : ℝ} (h : ImplementsUnitary P (ctrlU U) ε)
    (α : X' → X) (β : Y' → Y) (x₀ : X) (y₀ : Y) :
    ImplementsUnitary (P.precomp α β x₀ y₀) (ctrlU fun x' y' => U (α x') (β y')) ε :=
  h.sandwich _ _ _ _ (sandwichMap_copy α β x₀ y₀ U)

end Precomp

/-! ### Local isometries without passengers -/

section LocalIso

variable {X Y QA QB OA OB QA' QB' OA' OB' : Type} [Fintype QA] [Fintype QB] [Fintype OA]
  [Fintype OB] [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB'] [DecidableEq QA]
  [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq QA'] [DecidableEq QB']
  [DecidableEq OA'] [DecidableEq OB']

omit [DecidableEq OA'] in
theorem isIsometry_submatrix_unit {V : Matrix OA' OA ℂ} (hV : IsIsometry V) :
    IsIsometry (V.submatrix (Equiv.prodUnique OA' Unit) id) :=
  hV.submatrix_equiv _ (Equiv.refl _)

/-- **Local isometries before and after a protocol**: Alice applies `U_A` to her input and `V_A`
to her output, Bob `U_B` and `V_B`. Same resource. -/
def localIso (P : ControlledNLQC X Y QA QB OA OB) (UA : Matrix QA QA' ℂ) (UB : Matrix QB QB' ℂ)
    (VA : Matrix OA' OA ℂ) (VB : Matrix OB' OB ℂ) (hUA : IsIsometry UA) (hUB : IsIsometry UB)
    (hVA : IsIsometry VA) (hVB : IsIsometry VB) : ControlledNLQC X Y QA' QB' OA' OB' :=
  (P.pre (fun _ => UA) (fun _ => UB) (fun _ => hUA) (fun _ => hUB)).post
    (fun _ _ => VA.submatrix (Equiv.prodUnique OA' Unit) id)
    (fun _ _ => VB.submatrix (Equiv.prodUnique OB' Unit) id)
    (fun _ _ => isIsometry_submatrix_unit hVA) (fun _ _ => isIsometry_submatrix_unit hVB)

theorem channel_localIso (P : ControlledNLQC X Y QA QB OA OB) (UA : Matrix QA QA' ℂ)
    (UB : Matrix QB QB' ℂ) (VA : Matrix OA' OA ℂ) (VB : Matrix OB' OB ℂ) (hUA : IsIsometry UA)
    (hUB : IsIsometry UB) (hVA : IsIsometry VA) (hVB : IsIsometry VB) (x : X) (y : Y) :
    (P.localIso UA UB VA VB hUA hUB hVA hVB).channel x y =
      (adConj (VA ⊗ₖ VB)).comp ((P.channel x y).comp (adConj (UA ⊗ₖ UB))) := by
  refine (channel_post _ _ _ _ _ x y).trans ?_
  rw [channel_pre, ← adConj_eq_channelOf, ← adConj_eq_channelOf, kronMap_adConj]

/-- **Local isometries transport implementations**: `(V_A ⊗ V_B) W (U_A ⊗ U_B)`, same error. -/
theorem _root_.NLQC.Core.ImplementsUnitary.localIso {P : ControlledNLQC Unit Unit QA QB OA OB}
    {W : Matrix (OA × OB) (QA × QB) ℂ} {ε : ℝ} (h : ImplementsUnitary P W ε)
    {UA : Matrix QA QA' ℂ} {UB : Matrix QB QB' ℂ} {VA : Matrix OA' OA ℂ} {VB : Matrix OB' OB ℂ}
    (hUA : IsIsometry UA) (hUB : IsIsometry UB) (hVA : IsIsometry VA) (hVB : IsIsometry VB)
    {W' : Matrix (OA' × OB') (QA' × QB') ℂ} (hW : W' = (VA ⊗ₖ VB) * W * (UA ⊗ₖ UB)) :
    ImplementsUnitary (P.localIso UA UB VA VB hUA hUB hVA hVB) W' ε := by
  unfold ImplementsUnitary at *
  have e : adConj W' = (adConj (VA ⊗ₖ VB)).comp ((adConj W).comp (adConj (UA ⊗ₖ UB))) := by
    rw [adConj_comp_adConj, adConj_comp_adConj, hW, Matrix.mul_assoc]
  rw [channel_localIso, e]
  refine (diamondError_channel_comp_le (isChannel_adConj (hVA.kronecker hVB)) _ _).trans ?_
  exact (diamondError_comp_channel_le (isChannel_adConj (hUA.kronecker hUB)) _ _).trans h

end LocalIso

/-! ### Feeding a shared state into the input -/

section WithState

variable {X Y QA QB SA SB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype SA] [Fintype SB]
  [Fintype OA] [Fintype OB] [DecidableEq QA] [DecidableEq QB] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq OA] [DecidableEq OB]

/-- The relabelling `Q ⊗ (R ⊗ S) → (Q ⊗ S) ⊗ R` as a permutation matrix. -/
def stateAssoc (Q S R : Type) [DecidableEq Q] [DecidableEq S] [DecidableEq R] :
    Matrix ((Q × S) × R) (Q × (R × S)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1 ∧ p.1.2 = q.2.2 ∧ p.2 = q.2.1 then 1 else 0

theorem isIsometry_stateAssoc (Q S R : Type) [Fintype Q] [Fintype S] [Fintype R] [DecidableEq Q]
    [DecidableEq S] [DecidableEq R] : IsIsometry (stateAssoc Q S R) := by
  ext ⟨q, r, t⟩ ⟨q', r', t'⟩
  simp only [stateAssoc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero]
  by_cases h1 : q = q' <;> by_cases h2 : r = r' <;> by_cases h3 : t = t' <;>
    simp [h1, h2, h3, ite_and] <;> grind

/-- **A shared input state**: Alice's input `S_A` and Bob's `S_B` of `P` are prepared in the
shared state `φ`, which becomes part of the resource `η ⊗ φ`. -/
def withState (P : ControlledNLQC X Y (QA × SA) (QB × SB) OA OB) (φ : SA × SB → ℂ)
    (hφ : IsUnitVector φ) : ControlledNLQC X Y QA QB OA OB where
  RA := P.RA × SA
  RB := P.RB × SB
  KA := P.KA
  KB := P.KB
  MA := P.MA
  MB := P.MB
  EA := P.EA
  EB := P.EB
  resource r := P.resource (r.1.1, r.2.1) * φ (r.1.2, r.2.2)
  resource_unit := isUnitVector_prod P.resource_unit hφ
  encA x := P.encA x * stateAssoc QA SA P.RA
  encB y := P.encB y * stateAssoc QB SB P.RB
  decA := P.decA
  decB := P.decB
  encA_isometry x := (P.encA_isometry x).mul (isIsometry_stateAssoc _ _ _)
  encB_isometry y := (P.encB_isometry y).mul (isIsometry_stateAssoc _ _ _)
  decA_isometry := P.decA_isometry
  decB_isometry := P.decB_isometry

theorem stateAssoc_kron_mul_insertResource {RA RB : Type} [Fintype RA] [Fintype RB]
    [DecidableEq RA] [DecidableEq RB] (η : RA × RB → ℂ) (φ : SA × SB → ℂ) :
    (stateAssoc QA SA RA ⊗ₖ stateAssoc QB SB RB) *
        insertResource QA QB (fun r : (RA × SA) × (RB × SB) => η (r.1.1, r.2.1) * φ (r.1.2, r.2.2)) =
      insertResource (QA × SA) (QB × SB) η * insertResource QA QB φ := by
  ext ⟨⟨⟨a, s⟩, r⟩, ⟨⟨b, t⟩, u⟩⟩ ⟨a', b'⟩
  simp only [stateAssoc, Matrix.mul_apply, kroneckerMap_apply, insertResource_apply,
    Matrix.of_apply, Fintype.sum_prod_type, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, mul_comm]

/-- **The channel with a shared input state**: `N_P ∘ (· ⊗ |φ⟩⟨φ|)`. -/
theorem channel_withState (P : ControlledNLQC X Y (QA × SA) (QB × SB) OA OB) (φ : SA × SB → ℂ)
    (hφ : IsUnitVector φ) (x : X) (y : Y) :
    (P.withState φ hφ).channel x y = (P.channel x y).comp (adConj (insertResource QA QB φ)) := by
  rw [channel_eq_comp, channel_eq_comp P]
  change (kronMap _ _).comp ((reindexMap _).comp
    ((adConj ((P.encA x * stateAssoc QA SA P.RA) ⊗ₖ (P.encB y * stateAssoc QB SB P.RB))).comp
      (adConj (insertResource QA QB
        (fun r : (P.RA × SA) × (P.RB × SB) => P.resource (r.1.1, r.2.1) * φ (r.1.2, r.2.2))))))
    = _
  rw [Matrix.mul_kronecker_mul, adConj_comp_adConj, Matrix.mul_assoc,
    stateAssoc_kron_mul_insertResource, ← Matrix.mul_assoc, ← adConj_comp_adConj,
    ← adConj_comp_adConj]
  simp only [LinearMap.comp_assoc]
  rfl

theorem _root_.NLQC.Core.ImplementsUnitary.withState
    {P : ControlledNLQC Unit Unit (QA × SA) (QB × SB) OA OB}
    {W : Matrix (OA × OB) ((QA × SA) × (QB × SB)) ℂ} {ε : ℝ} (h : ImplementsUnitary P W ε)
    (φ : SA × SB → ℂ) (hφ : IsUnitVector φ) :
    ImplementsUnitary (P.withState φ hφ) (W * insertResource QA QB φ) ε := by
  unfold ImplementsUnitary at *
  rw [channel_withState, ← adConj_comp_adConj]
  exact (diamondError_comp_channel_le (isChannel_adConj (isIsometry_insertResource φ hφ)) _ _).trans h

end WithState

/-! ### Parallel composition -/

section ParU

variable {QA QB OA OB QA' QB' OA' OB' : Type} [Fintype QA] [Fintype QB] [Fintype OA]
  [Fintype OB] [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB'] [DecidableEq QA]
  [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq QA'] [DecidableEq QB']
  [DecidableEq OA'] [DecidableEq OB']

/-- **Parallel implementations**: errors add. -/
theorem _root_.NLQC.Core.ImplementsUnitary.par {P : ControlledNLQC Unit Unit QA QB OA OB}
    {P' : ControlledNLQC Unit Unit QA' QB' OA' OB'} {W : Matrix (OA × OB) (QA × QB) ℂ}
    {W' : Matrix (OA' × OB') (QA' × QB') ℂ} {ε ε' : ℝ} (h : ImplementsUnitary P W ε)
    (h' : ImplementsUnitary P' W' ε') (hW : IsIsometry W) :
    ImplementsUnitary (P.par P') ((W ⊗ₖ W').submatrix (medialEquiv OA OB OA' OB').symm
      (medialEquiv QA QA' QB QB')) (ε + ε') := by
  unfold ImplementsUnitary at *
  rw [channel_par, ← reindex_adConj_reindex, ← kronMap_adConj]
  refine (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans ?_
  refine (diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans ?_
  exact (diamondError_kronMap_le (P'.isChannel_channel () ()) (isChannel_adConj hW)).trans
    (add_le_add h h')

end ParU

end ControlledNLQC

/-! ### Permutation matrices and the controlled family -/

section Perm

variable {α β : Type} [DecidableEq β]

/-- The permutation matrix `|a⟩ ↦ |e a⟩`. -/
def permMat (e : α ≃ β) : Matrix β α ℂ := Matrix.of fun b a => if b = e a then 1 else 0

theorem isIsometry_permMat [Fintype α] [Fintype β] [DecidableEq α] (e : α ≃ β) :
    IsIsometry (permMat e) := by
  ext a a'
  simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    apply_ite star, star_one, star_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq', e.injective.eq_iff, eq_comm]

end Perm

section CtrlProps

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X]
  [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem ctrlU_apply (U : X → Y → Matrix (A × B) (A × B) ℂ) (x x' : X) (a a' : A) (y y' : Y)
    (b b' : B) :
    ctrlU U ((x, a), (y, b)) ((x', a'), (y', b')) =
      if x = x' ∧ y = y' then U x' y' (a, b) (a', b') else 0 := rfl

/-- The controlled family of unitaries is unitary. -/
theorem isIsometry_ctrlU {U : X → Y → Matrix (A × B) (A × B) ℂ} (hU : ∀ x y, IsIsometry (U x y)) :
    IsIsometry (ctrlU U) := by
  ext ⟨⟨x, a⟩, ⟨y, b⟩⟩ ⟨⟨x', a'⟩, ⟨y', b'⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, ctrlU_apply]
  by_cases hxy : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := hxy
    have e := congrFun (congrFun (hU x y) (a, b)) (a', b')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at e
    rw [Finset.sum_eq_single x (fun x1 _ h => by simp [h]) (by simp)]
    have h2 : ∀ a1, ∑ y1, ∑ b1, star (if x = x ∧ y1 = y then U x y (a1, b1) (a, b) else 0) *
        (if x = x ∧ y1 = y then U x y (a1, b1) (a', b') else 0) =
        ∑ b1, star (U x y (a1, b1) (a, b)) * U x y (a1, b1) (a', b') := fun a1 => by
      rw [Finset.sum_eq_single y (fun y1 _ h => by simp [h]) (by simp)]
      simp
    rw [Finset.sum_congr rfl fun a1 _ => h2 a1, e]
    simp [Matrix.one_apply, Prod.ext_iff]
  · have h0 : ∀ x1 y1 (u v : ℂ), star (if x1 = x ∧ y1 = y then u else 0) *
        (if x1 = x' ∧ y1 = y' then v else 0) = 0 := fun x1 y1 u v => by
      by_cases h1 : x1 = x ∧ y1 = y
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hxy]
      · simp [h1]
    simp only [h0, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq]
    split_ifs with h
    · exact absurd ⟨h.1.1, h.2.1⟩ hxy
    · rfl

/-- `M ⊗ N` on `(A₁, B₁) ⊗ (A₂, B₂)`, regrouped as `(A₁ × A₂) × (B₁ × B₂)`. -/
def pairKron {A₁ B₁ A₂ B₂ : Type} (M : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (N : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  (M ⊗ₖ N).submatrix (medialEquiv A₁ A₂ B₁ B₂) (medialEquiv A₁ A₂ B₁ B₂)

end CtrlProps

namespace ControlledNLQC

section ParCtrl

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type} [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
  [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [DecidableEq X₁] [DecidableEq Y₁]
  [DecidableEq A₁] [DecidableEq B₁] [DecidableEq X₂] [DecidableEq Y₂] [DecidableEq A₂]
  [DecidableEq B₂]

/-- **Two controlled protocols side by side**, with the registers regrouped as
`(X₁ × X₂) × (A₁ × A₂)` and `(Y₁ × Y₂) × (B₁ × B₂)`. Resource `η₁ ⊗ η₂`. -/
def parCtrl {X0 Y0 : Type}
    (P : ControlledNLQC X0 Y0 (X₁ × A₁) (Y₁ × B₁) (X₁ × A₁) (Y₁ × B₁))
    (Q : ControlledNLQC X0 Y0 (X₂ × A₂) (Y₂ × B₂) (X₂ × A₂) (Y₂ × B₂)) :
    ControlledNLQC X0 Y0 ((X₁ × X₂) × (A₁ × A₂)) ((Y₁ × Y₂) × (B₁ × B₂))
      ((X₁ × X₂) × (A₁ × A₂)) ((Y₁ × Y₂) × (B₁ × B₂)) :=
  (P.par Q).localIso (permMat (medialEquiv X₁ X₂ A₁ A₂)) (permMat (medialEquiv Y₁ Y₂ B₁ B₂))
    (permMat (medialEquiv X₁ X₂ A₁ A₂).symm) (permMat (medialEquiv Y₁ Y₂ B₁ B₂).symm)
    (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _)

theorem ctrlU_pair_eq (U₁ : X₁ → Y₁ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (U₂ : X₂ → Y₂ → Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    ctrlU (fun x y => pairKron (U₁ x.1 y.1) (U₂ x.2 y.2)) =
      (permMat (medialEquiv X₁ X₂ A₁ A₂).symm ⊗ₖ permMat (medialEquiv Y₁ Y₂ B₁ B₂).symm) *
        ((ctrlU U₁ ⊗ₖ ctrlU U₂).submatrix
          (medialEquiv (X₁ × A₁) (Y₁ × B₁) (X₂ × A₂) (Y₂ × B₂)).symm
          (medialEquiv (X₁ × A₁) (X₂ × A₂) (Y₁ × B₁) (Y₂ × B₂))) *
        (permMat (medialEquiv X₁ X₂ A₁ A₂) ⊗ₖ permMat (medialEquiv Y₁ Y₂ B₁ B₂)) := by
  ext ⟨⟨⟨x₁, x₂⟩, ⟨a₁, a₂⟩⟩, ⟨⟨y₁, y₂⟩, ⟨b₁, b₂⟩⟩⟩ ⟨⟨⟨x₁', x₂'⟩, ⟨a₁', a₂'⟩⟩, ⟨⟨y₁', y₂'⟩, ⟨b₁', b₂'⟩⟩⟩
  simp [permMat, ctrlU_apply, pairKron, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, ite_and]
  by_cases h1 : x₁ = x₁' <;> by_cases h2 : x₂ = x₂' <;> by_cases h3 : y₁ = y₁' <;>
    by_cases h4 : y₂ = y₂' <;> simp [h1, h2, h3, h4]

/-- **Parallel controlled implementations**: errors add. -/
theorem _root_.NLQC.Core.ImplementsUnitary.parCtrl
    {P : ControlledNLQC Unit Unit (X₁ × A₁) (Y₁ × B₁) (X₁ × A₁) (Y₁ × B₁)}
    {Q : ControlledNLQC Unit Unit (X₂ × A₂) (Y₂ × B₂) (X₂ × A₂) (Y₂ × B₂)}
    {U₁ : X₁ → Y₁ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {U₂ : X₂ → Y₂ → Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    {ε₁ ε₂ : ℝ} (h₁ : ImplementsUnitary P (ctrlU U₁) ε₁) (h₂ : ImplementsUnitary Q (ctrlU U₂) ε₂)
    (hU₁ : ∀ x y, IsIsometry (U₁ x y)) :
    ImplementsUnitary (parCtrl P Q) (ctrlU fun x y => pairKron (U₁ x.1 y.1) (U₂ x.2 y.2))
      (ε₁ + ε₂) :=
  (h₁.par h₂ (isIsometry_ctrlU hU₁)).localIso _ _ _ _ (ctrlU_pair_eq U₁ U₂)

end ParCtrl

section Relabel

variable {X Y A B X' Y' A' B' : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] [DecidableEq X] [DecidableEq Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq X'] [DecidableEq Y'] [DecidableEq A']
  [DecidableEq B']

/-- **Relabelling all registers** of a controlled protocol along bijections. -/
def relabel {X0 Y0 : Type} (P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B))
    (eX : X ≃ X') (eY : Y ≃ Y') (eA : A ≃ A') (eB : B ≃ B') :
    ControlledNLQC X0 Y0 (X' × A') (Y' × B') (X' × A') (Y' × B') :=
  P.localIso (permMat (eX.prodCongr eA).symm) (permMat (eY.prodCongr eB).symm)
    (permMat (eX.prodCongr eA)) (permMat (eY.prodCongr eB))
    (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _) (isIsometry_permMat _)

omit [Fintype X'] [Fintype Y'] [Fintype A'] [Fintype B'] in
theorem ctrlU_relabel_eq (U : X → Y → Matrix (A × B) (A × B) ℂ) (eX : X ≃ X') (eY : Y ≃ Y')
    (eA : A ≃ A') (eB : B ≃ B') :
    ctrlU (fun x y => (U (eX.symm x) (eY.symm y)).submatrix (eA.symm.prodCongr eB.symm)
      (eA.symm.prodCongr eB.symm)) =
    (permMat (eX.prodCongr eA) ⊗ₖ permMat (eY.prodCongr eB)) * ctrlU U *
      (permMat (eX.prodCongr eA).symm ⊗ₖ permMat (eY.prodCongr eB).symm) := by
  ext ⟨⟨x, a⟩, ⟨y, b⟩⟩ ⟨⟨x', a'⟩, ⟨y', b'⟩⟩
  simp [permMat, ctrlU_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    ite_and, Equiv.prodCongr_apply, ← Equiv.symm_apply_eq]

theorem _root_.NLQC.Core.ImplementsUnitary.relabel
    {P : ControlledNLQC Unit Unit (X × A) (Y × B) (X × A) (Y × B)}
    {U : X → Y → Matrix (A × B) (A × B) ℂ} {ε : ℝ} (h : ImplementsUnitary P (ctrlU U) ε)
    (eX : X ≃ X') (eY : Y ≃ Y') (eA : A ≃ A') (eB : B ≃ B') :
    ImplementsUnitary (P.relabel eX eY eA eB) (ctrlU fun x y =>
      (U (eX.symm x) (eY.symm y)).submatrix (eA.symm.prodCongr eB.symm)
        (eA.symm.prodCongr eB.symm)) ε :=
  h.localIso _ _ _ _ (ctrlU_relabel_eq U eX eY eA eB)

end Relabel

end ControlledNLQC

/-! ### Resource bookkeeping -/

namespace ControlledNLQC

section Resources

variable {X0 Y0 : Type} {RA RB SA SB : Type} {η : RA × RB → ℂ} {φ : SA × SB → ℂ} {n m : ℕ}

theorem resourcePlus_sandwich {QA QB OA OB PA PB QA' QB' OA' OB' EA' EB' : Type}
    [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB] [Fintype PA] [Fintype PB]
    [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB'] [Fintype EA'] [Fintype EB']
    [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq PA]
    [DecidableEq PB] [DecidableEq QA'] [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB']
    [DecidableEq EA'] [DecidableEq EB'] {P : ControlledNLQC X0 Y0 QA QB OA OB}
    (h : ResourcePlus P.resource η n φ m) (FA : Matrix (PA × QA) QA' ℂ)
    (FB : Matrix (PB × QB) QB' ℂ) (GA : Matrix (OA' × EA') (PA × OA) ℂ)
    (GB : Matrix (OB' × EB') (PB × OB) ℂ) (hFA : IsIsometry FA) (hFB : IsIsometry FB)
    (hGA : IsIsometry GA) (hGB : IsIsometry GB) :
    ResourcePlus (sandwich P FA FB GA GB hFA hFB hGA hGB).resource η n φ m :=
  h.congr (Equiv.uniqueProd P.RA Unit) (Equiv.uniqueProd P.RB Unit)
    (sandwich_resource P FA FB GA GB hFA hFB hGA hGB)

theorem resourcePlus_precomp {X Y X' Y' A B : Type} [Fintype X] [Fintype Y] [Fintype X']
    [Fintype Y'] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] [DecidableEq X']
    [DecidableEq Y'] [DecidableEq A] [DecidableEq B]
    {P : ControlledNLQC X0 Y0 (X × A) (Y × B) (X × A) (Y × B)}
    (h : ResourcePlus P.resource η n φ m) (α : X' → X) (β : Y' → Y) (x₀ : X) (y₀ : Y) :
    ResourcePlus (P.precomp α β x₀ y₀).resource η n φ m :=
  resourcePlus_sandwich h _ _ _ _ _ _ _ _

theorem resourcePlus_localIso {QA QB OA OB QA' QB' OA' OB' : Type} [Fintype QA] [Fintype QB]
    [Fintype OA] [Fintype OB] [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB']
    [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq QA']
    [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB'] {P : ControlledNLQC X0 Y0 QA QB OA OB}
    (h : ResourcePlus P.resource η n φ m) (UA : Matrix QA QA' ℂ) (UB : Matrix QB QB' ℂ)
    (VA : Matrix OA' OA ℂ) (VB : Matrix OB' OB ℂ) (hUA : IsIsometry UA) (hUB : IsIsometry UB)
    (hVA : IsIsometry VA) (hVB : IsIsometry VB) :
    ResourcePlus (P.localIso UA UB VA VB hUA hUB hVA hVB).resource η n φ m := h

theorem resourcePlus_par {QA QB OA OB QA' QB' OA' OB' : Type} [Fintype QA] [Fintype QB]
    [Fintype OA] [Fintype OB] [Fintype QA'] [Fintype QB'] [Fintype OA'] [Fintype OB']
    [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB] [DecidableEq QA']
    [DecidableEq QB'] [DecidableEq OA'] [DecidableEq OB'] {P : ControlledNLQC X0 Y0 QA QB OA OB}
    {P' : ControlledNLQC X0 Y0 QA' QB' OA' OB'} {n' m' : ℕ}
    (h : ResourcePlus P.resource η n φ m) (h' : ResourcePlus P'.resource η n' φ m') :
    ResourcePlus (P.par P').resource η (n + n') φ (m + m') := h.prod h'

theorem resourcePlus_withState {QA QB SA' SB' OA OB : Type} [Fintype QA] [Fintype QB]
    [Fintype SA'] [Fintype SB'] [Fintype OA] [Fintype OB] [DecidableEq QA] [DecidableEq QB]
    [DecidableEq SA'] [DecidableEq SB'] [DecidableEq OA] [DecidableEq OB]
    {P : ControlledNLQC X0 Y0 (QA × SA') (QB × SB') OA OB} (h : ResourcePlus P.resource η n φ m)
    {ψ : SA' × SB' → ℂ} (hψ : IsUnitVector ψ) {m' : ℕ} (h' : ResourcePlus ψ η 0 φ m') :
    ResourcePlus (P.withState ψ hψ).resource η n φ (m + m') := by
  have := h.prod h'
  rwa [Nat.add_zero] at this

end Resources

end ControlledNLQC

end NLQC.Core
