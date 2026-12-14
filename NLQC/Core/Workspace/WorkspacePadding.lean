module

public import NLQC.Core.Workspace.BoundedWorkspaceStrategy
public import NLQC.Core.Protocols.UniformDilation
public import NLQC.Math.LinearAlgebra.SupportFactorization
public import NLQC.Core.Unitaries.QubitMixedUnitary

@[expose] public section

/-!
# Padding bounded-workspace strategies into larger workspaces
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker ComplexOrder

namespace BoundedWorkspace

/-! ### Isometries of embeddings, unitary and decoder extensions -/

section Embed

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **The isometry of an embedding** `e : α ↪ β`: `|a⟩ ↦ |e a⟩`. -/
def embIso (e : α ↪ β) : Matrix β α ℂ :=
  Matrix.of fun j i => if j = e i then 1 else 0

omit [Fintype α] in
theorem isIsometry_embIso (e : α ↪ β) : IsIsometry (embIso e) := by
  unfold IsIsometry
  ext i i'
  simp only [Matrix.mul_apply, conjTranspose_apply, embIso, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i) (fun j _ hj => by simp [hj]) (by simp)]
  by_cases h : i = i'
  · subst h
    simp
  · simp [h, e.injective.ne h]

variable {γ : Type} [Fintype γ] [DecidableEq γ]

theorem conjTranspose_mul_compl_eq_zero {J : Matrix β γ ℂ} (hJ : IsIsometry J) :
    Jᴴ * (1 - J * Jᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, show Jᴴ * J = 1 from hJ,
    Matrix.one_mul, sub_self]

theorem compl_mul_eq_zero {J : Matrix β γ ℂ} (hJ : IsIsometry J) : (1 - J * Jᴴ) * J = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, show Jᴴ * J = 1 from hJ, Matrix.mul_one,
    sub_self]

omit [Fintype β] [DecidableEq γ] in
theorem conjTranspose_compl (J : Matrix β γ ℂ) : (1 - J * Jᴴ)ᴴ = 1 - J * Jᴴ := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]

theorem compl_mul_compl {J : Matrix β γ ℂ} (hJ : IsIsometry J) :
    (1 - J * Jᴴ) * (1 - J * Jᴴ) = 1 - J * Jᴴ := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, compl_mul_eq_zero hJ, Matrix.zero_mul,
    sub_zero]

/-- **Unitary extension along an isometry**: `U' = J U J† + (1 - J J†)`. -/
noncomputable def padUnitary (J : Matrix β γ ℂ) (U : Matrix γ γ ℂ) : Matrix β β ℂ :=
  J * U * Jᴴ + (1 - J * Jᴴ)

theorem padUnitary_mul {J : Matrix β γ ℂ} (hJ : IsIsometry J) (U : Matrix γ γ ℂ) :
    padUnitary J U * J = J * U := by
  rw [padUnitary, Matrix.add_mul, compl_mul_eq_zero hJ, add_zero, Matrix.mul_assoc,
    show Jᴴ * J = 1 from hJ, Matrix.mul_one]

theorem isIsometry_padUnitary {J : Matrix β γ ℂ} (hJ : IsIsometry J) {U : Matrix γ γ ℂ}
    (hU : IsIsometry U) : IsIsometry (padUnitary J U) := by
  have hJ' : Jᴴ * J = 1 := hJ
  have hU' : Uᴴ * U = 1 := hU
  have h1 : (J * U * Jᴴ)ᴴ * (J * U * Jᴴ) = J * Jᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ', Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU',
      Matrix.one_mul]
  have h2 : (J * U * Jᴴ)ᴴ * (1 - J * Jᴴ) = 0 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [conjTranspose_mul_compl_eq_zero hJ, Matrix.mul_zero, Matrix.mul_zero]
  have h3 : (1 - J * Jᴴ)ᴴ * (J * U * Jᴴ) = 0 := by
    rw [conjTranspose_compl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compl_mul_eq_zero hJ,
      Matrix.zero_mul, Matrix.zero_mul]
  unfold IsIsometry padUnitary
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3,
    conjTranspose_compl, compl_mul_compl hJ]
  abel

variable {O E : Type} [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

/-- The isometry `|j⟩ ↦ |o₀⟩ ⊗ |j⟩`. -/
def padRecord (o₀ : O) : Matrix (O × β) β ℂ :=
  Matrix.of fun r j => if r = (o₀, j) then 1 else 0

theorem isIsometry_padRecord (o₀ : O) : IsIsometry (padRecord (β := β) o₀) := by
  unfold IsIsometry
  ext j j'
  simp only [Matrix.mul_apply, conjTranspose_apply, padRecord, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (o₀, j) (fun r _ hr => by simp [hr]) (by simp)]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

/-- **Decoder extension along an isometry** `J : γ → β`: `D' = (1 ⊗ inl) D J† +
(1 ⊗ inr)(|o₀⟩ ⊗ 1)(1 - J J†)`, with environment `E ⊕ β`. -/
noncomputable def padIsoDecoder (o₀ : O) (J : Matrix β γ ℂ) (D : Matrix (O × E) γ ℂ) :
    Matrix (O × (E ⊕ β)) β ℂ :=
  padInl D * Jᴴ + padInr (padRecord o₀) * (1 - J * Jᴴ)

omit [DecidableEq O] in
theorem padInl_conjTranspose_mul_padInr {ι ι' : Type} [Fintype ι] [Fintype ι']
    (F : Matrix (O × E) ι ℂ) (G : Matrix (O × β) ι' ℂ) :
    (padInl (ε' := β) F)ᴴ * padInr (ε := E) G = 0 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [Finset.sum_eq_zero fun e _ => ?_, Finset.sum_eq_zero fun b _ => ?_, add_zero]
  · rw [padInl, padEmb_apply_not F _ o (Sum.inr b) (fun a => Sum.inl_ne_inr), star_zero,
      zero_mul]
  · rw [padInr, padEmb_apply_not G _ o (Sum.inl e) (fun a => Sum.inr_ne_inl), mul_zero]

omit [Fintype O] in
theorem padIsoDecoder_mul {J : Matrix β γ ℂ} (hJ : IsIsometry J) (o₀ : O) (D : Matrix (O × E) γ ℂ) :
    padIsoDecoder o₀ J D * J = padInl D := by
  rw [padIsoDecoder, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, compl_mul_eq_zero hJ,
    Matrix.mul_zero, add_zero, show Jᴴ * J = 1 from hJ, Matrix.mul_one]

theorem isIsometry_padIsoDecoder {J : Matrix β γ ℂ} (hJ : IsIsometry J) (o₀ : O)
    {D : Matrix (O × E) γ ℂ} (hD : IsIsometry D) : IsIsometry (padIsoDecoder o₀ J D) := by
  have hl : IsIsometry (padInl (ε' := β) D) := by
    unfold padInl
    exact isIsometry_padEmb hD _
  have hr : IsIsometry (padInr (ε := E) (padRecord (β := β) o₀)) := by
    unfold padInr
    exact isIsometry_padEmb (isIsometry_padRecord o₀) _
  have hc := padInl_conjTranspose_mul_padInr D (padRecord (β := β) o₀)
  unfold IsIsometry padIsoDecoder
  set L : Matrix (O × (E ⊕ β)) γ ℂ := padInl D
  set R : Matrix (O × (E ⊕ β)) β ℂ := padInr (padRecord o₀)
  have hl' : Lᴴ * L = 1 := hl
  have hr' : Rᴴ * R = 1 := hr
  have hc' : Rᴴ * L = 0 := by
    rw [← conjTranspose_conjTranspose L, ← conjTranspose_mul, hc, conjTranspose_zero]
  have h1 : (L * Jᴴ)ᴴ * (L * Jᴴ) = J * Jᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ,
      hl', Matrix.one_mul]
  have h2 : (L * Jᴴ)ᴴ * (R * (1 - J * Jᴴ)) = 0 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ,
      hc, Matrix.zero_mul, Matrix.mul_zero]
  have h3 : (R * (1 - J * Jᴴ))ᴴ * (L * Jᴴ) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hc', Matrix.zero_mul,
      Matrix.mul_zero]
  have h4 : (R * (1 - J * Jᴴ))ᴴ * (R * (1 - J * Jᴴ)) = 1 - J * Jᴴ := by
    rw [conjTranspose_mul, conjTranspose_compl, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hr',
      Matrix.one_mul, compl_mul_compl hJ]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2, h3, h4]
  abel

theorem channelOf_mul_adConj_eq {ι κ ε ν : Type} [Fintype ι] [Fintype ε] [Fintype ν]
    [DecidableEq κ] (G : Matrix (κ × ε) ν ℂ) (M : Matrix ν ι ℂ) :
    (channelOf G).comp (adConj M) = channelOf (G * M) := by
  ext X i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype O] in
/-- **The padded decoder on the image of `J` is the original channel.** -/
theorem channelOf_padIsoDecoder_comp {J : Matrix β γ ℂ} (hJ : IsIsometry J) (o₀ : O)
    (D : Matrix (O × E) γ ℂ) :
    (channelOf (padIsoDecoder o₀ J D)).comp (adConj J) = channelOf D := by
  rw [channelOf_mul_adConj_eq, padIsoDecoder_mul hJ, padInl, channelOf_padEmb]

end Embed

end BoundedWorkspace

/-! ### The padded strategy -/

namespace BoundedWorkspaceStrategy

open BoundedWorkspace

variable {X Y KA MA KB MB KA' MA' KB' MB' OA OB : Type} [Fintype KA] [Fintype MA] [Fintype KB]
  [Fintype MB] [Fintype KA'] [Fintype MA'] [Fintype KB'] [Fintype MB'] [Fintype OA] [Fintype OB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB] [DecidableEq KA']
  [DecidableEq MA'] [DecidableEq KB'] [DecidableEq MB'] [DecidableEq OA] [DecidableEq OB]
  [Nonempty OA] [Nonempty OB]

/-- **The padded strategy** on `K_A' ⊇ K_A`, `M_A' ⊇ M_A`, `K_B' ⊇ K_B`, `M_B' ⊇ M_B`: the
embedded initial state, the unitary extensions of the first stage, and the decoder extensions
(environments `E_A ⊕ (K_A' × M_B')`, `E_B ⊕ (K_B' × M_A')`). -/
noncomputable def pad (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (eKA : KA ↪ KA')
    (eMA : MA ↪ MA') (eKB : KB ↪ KB') (eMB : MB ↪ MB') :
    BoundedWorkspaceStrategy X Y KA' MA' KB' MB' OA OB where
  EA := S.EA ⊕ (KA' × MB')
  EB := S.EB ⊕ (KB' × MA')
  state := (((embIso eKA ⊗ₖ embIso eMA) ⊗ₖ (embIso eKB ⊗ₖ embIso eMB)) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ S.state
  state_unit := ((((isIsometry_embIso eKA).kronecker (isIsometry_embIso eMA)).kronecker
    ((isIsometry_embIso eKB).kronecker (isIsometry_embIso eMB))).kronecker
      isIsometry_one).isUnitVector_mulVec_iff S.state |>.mpr S.state_unit
  encA x := padUnitary (embIso eKA ⊗ₖ embIso eMA) (S.encA x)
  encB y := padUnitary (embIso eKB ⊗ₖ embIso eMB) (S.encB y)
  decA x y := padIsoDecoder (Classical.arbitrary OA) (embIso eKA ⊗ₖ embIso eMB) (S.decA x y)
  decB x y := padIsoDecoder (Classical.arbitrary OB) (embIso eKB ⊗ₖ embIso eMA) (S.decB x y)
  encA_unitary x := isIsometry_padUnitary ((isIsometry_embIso eKA).kronecker
    (isIsometry_embIso eMA)) (S.encA_unitary x)
  encB_unitary y := isIsometry_padUnitary ((isIsometry_embIso eKB).kronecker
    (isIsometry_embIso eMB)) (S.encB_unitary y)
  decA_isometry x y := isIsometry_padIsoDecoder ((isIsometry_embIso eKA).kronecker
    (isIsometry_embIso eMB)) _ (S.decA_isometry x y)
  decB_isometry x y := isIsometry_padIsoDecoder ((isIsometry_embIso eKB).kronecker
    (isIsometry_embIso eMA)) _ (S.decB_isometry x y)

section Channel

variable (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (eKA : KA ↪ KA') (eMA : MA ↪ MA')
  (eKB : KB ↪ KB') (eMB : MB ↪ MB')

omit [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB] [Fintype KA'] [Fintype MA']
  [Fintype KB'] [Fintype MB'] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB] [Nonempty OA] [Nonempty OB] in
/-- **The exchange commutes with the embeddings.** -/
theorem kronecker_embIso_submatrix_exchange :
    ((embIso eKA ⊗ₖ embIso eMA) ⊗ₖ (embIso eKB ⊗ₖ embIso eMB)).submatrix
        (exchangeEquiv KA' MA' KB' MB') (exchangeEquiv KA MA KB MB) =
      (embIso eKA ⊗ₖ embIso eMB) ⊗ₖ (embIso eKB ⊗ₖ embIso eMA) := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', n⟩, ⟨k, m⟩⟩
  simp only [submatrix_apply, exchangeEquiv_apply, kroneckerMap_apply]
  ring

/-- **The padded channel on embedded inputs is the original channel**:
`channel' ∘ Ad_{J_A ⊗ J_B} = channel`. -/
theorem channel_pad_comp (x : X) (y : Y) :
    ((S.pad eKA eMA eKB eMB).channel x y).comp
        (adConj ((embIso eKA ⊗ₖ embIso eMA) ⊗ₖ (embIso eKB ⊗ₖ embIso eMB))) =
      S.channel x y := by
  have hKA := isIsometry_embIso eKA
  have hMA := isIsometry_embIso eMA
  have hKB := isIsometry_embIso eKB
  have hMB := isIsometry_embIso eMB
  show ((kronMap (channelOf (padIsoDecoder (Classical.arbitrary OA) (embIso eKA ⊗ₖ embIso eMB)
      (S.decA x y))) (channelOf (padIsoDecoder (Classical.arbitrary OB) (embIso eKB ⊗ₖ embIso eMA)
      (S.decB x y)))).comp ((reindexMap (exchangeEquiv KA' MA' KB' MB').symm).comp
      (adConj (padUnitary (embIso eKA ⊗ₖ embIso eMA) (S.encA x) ⊗ₖ
        padUnitary (embIso eKB ⊗ₖ embIso eMB) (S.encB y))))).comp
      (adConj ((embIso eKA ⊗ₖ embIso eMA) ⊗ₖ (embIso eKB ⊗ₖ embIso eMB))) =
    (kronMap (channelOf (S.decA x y)) (channelOf (S.decB x y))).comp
      ((reindexMap (exchangeEquiv KA MA KB MB).symm).comp (adConj (S.encA x ⊗ₖ S.encB y)))
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, adConj_comp_adConj, ← mul_kronecker_mul,
    padUnitary_mul (hKA.kronecker hMA), padUnitary_mul (hKB.kronecker hMB), mul_kronecker_mul,
    ← adConj_submatrix_left, Matrix.submatrix_mul _ _ _ _ _ (exchangeEquiv KA MA KB MB).bijective,
    kronecker_embIso_submatrix_exchange, ← adConj_comp_adConj, adConj_submatrix_left,
    ← LinearMap.comp_assoc, ← kronMap_adConj, ← kronMap_comp,
    channelOf_padIsoDecoder_comp (hKA.kronecker hMB),
    channelOf_padIsoDecoder_comp (hKB.kronecker hMA)]

/-- **The padded strategy has the same final states** on outputs and reference, for every
initial density matrix embedded along the workspaces. -/
theorem finalState_pad (x : X) (y : Y) :
    (S.pad eKA eMA eKB eMB).finalState x y = S.finalState x y := by
  have hstate : (S.pad eKA eMA eKB eMB).initialState = amplify (adConj
      ((embIso eKA ⊗ₖ embIso eMA) ⊗ₖ (embIso eKB ⊗ₖ embIso eMB))) (Fin 2) S.initialState := by
    rw [ClassicalCommunication.amplify_adConj, initialState, initialState,
      mul_vecMulVec_mul_conjTranspose]
    rfl
  rw [finalState, finalStateOf, hstate, ← amplify_comp, channel_pad_comp]
  rfl

end Channel

section Success

variable (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
  (eKA : KA ↪ KA') (eMA : MA ↪ MA') (eKB : KB ↪ KB') (eMB : MB ↪ MB') (f : X → Y → Bool)

omit [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB] [Nonempty OA] [Nonempty OB] in
/-- **Padding preserves the routing success.** -/
theorem routeSuccess_pad (x : X) (y : Y) :
    (S.pad eKA eMA eKB eMB).routeSuccess f x y = S.routeSuccess f x y := by
  simp only [routeSuccess, routeSuccessOf]
  rw [← finalState, ← finalState, finalState_pad]

omit [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB] [Nonempty OA] [Nonempty OB] in
/-- **Padding preserves the BB84 success.** -/
theorem bb84Success_pad (x : X) (y : Y) :
    (S.pad eKA eMA eKB eMB).bb84Success f x y = S.bb84Success f x y := by
  simp only [bb84Success, bb84SuccessOf]
  rw [← finalState, ← finalState, finalState_pad]

omit [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB] [Nonempty OA] [Nonempty OB] in
theorem avgRouteSuccess_pad [Fintype X] [Fintype Y] :
    (S.pad eKA eMA eKB eMB).avgRouteSuccess f = S.avgRouteSuccess f := by
  rw [avgRouteSuccess, avgRouteSuccess]
  congr 1
  funext x y
  exact routeSuccess_pad S eKA eMA eKB eMB f x y

omit [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB] [Nonempty OA] [Nonempty OB] in
theorem avgBB84Success_pad [Fintype X] [Fintype Y] :
    (S.pad eKA eMA eKB eMB).avgBB84Success f = S.avgBB84Success f := by
  rw [avgBB84Success, avgBB84Success]
  congr 1
  funext x y
  exact bb84Success_pad S eKA eMA eKB eMB f x y

end Success

end BoundedWorkspaceStrategy

end NLQC.Core
