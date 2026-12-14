module

public import NLQC.Core.Protocols.IdleRegister
public import NLQC.Core.Models.StinespringDiamondContractivity

@[expose] public section

/-!
# Tensor products, reindexing and composition of channels

Channels are `ℂ`-linear maps `Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ`, as in `NLQC`.

* `kronMap Φ Ψ` is the tensor product `Φ ⊗ Ψ`, characterized by
  `kronMap Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y` (`kronMap_kronecker`); it is functorial
  (`kronMap_comp`) and satisfies the interchange law with reindexing (`kronMap_assoc`,
  `kronMap_swap`).
* `reindexMap e` relabels the basis along an equivalence of index types.
* `IsChannel Φ`: `Φ = channelOf F` for an isometric Stinespring matrix `F`. Channels are
  closed under composition, tensor products and reindexing.
* Diamond norm: channels before or after a map, and tensoring with a channel, do not increase
  the diamond norm (`diamondNorm_comp_channel_le`, `diamondNorm_kronMap_left_le`, ...). Hence
  errors of parallel and sequential compositions add (`diamondError_kronMap_le`,
  `diamondError_comp_le`).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Basic

variable {ι κ α β : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]

/-- **Linear maps on matrices agree if they agree on matrix units.** -/
theorem linearMap_ext_single {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L₁ L₂ : Matrix ι ι ℂ →ₗ[ℂ] M}
    (h : ∀ i j, L₁ (Matrix.single i j 1) = L₂ (Matrix.single i j 1)) : L₁ = L₂ := by
  apply LinearMap.ext
  intro X
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, h]

/-- **Linear maps on a tensor product agree if they agree on Kronecker products.** -/
theorem linearMap_ext_kronecker {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L₁ L₂ : Matrix (ι × α) (ι × α) ℂ →ₗ[ℂ] M}
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ), L₁ (X ⊗ₖ Y) = L₂ (X ⊗ₖ Y)) : L₁ = L₂ := by
  apply linearMap_ext_single
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := h (Matrix.single i j 1) (Matrix.single a b 1)
  simpa only [single_kronecker_single, mul_one] using this

/-- **Nested version**: agreement on `(X ⊗ Y) ⊗ (Z ⊗ W)`. -/
theorem linearMap_ext_kronecker₄ {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq γ]
    [DecidableEq δ] {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {L₁ L₂ : Matrix ((ι × α) × (γ × δ)) ((ι × α) × (γ × δ)) ℂ →ₗ[ℂ] M}
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) (Z : Matrix γ γ ℂ) (W : Matrix δ δ ℂ),
      L₁ ((X ⊗ₖ Y) ⊗ₖ (Z ⊗ₖ W)) = L₂ ((X ⊗ₖ Y) ⊗ₖ (Z ⊗ₖ W))) : L₁ = L₂ := by
  apply linearMap_ext_single
  rintro ⟨⟨i, a⟩, ⟨c, d⟩⟩ ⟨⟨j, b⟩, ⟨c', d'⟩⟩
  have := h (Matrix.single i j 1) (Matrix.single a b 1) (Matrix.single c c' 1)
    (Matrix.single d d' 1)
  simpa only [single_kronecker_single, mul_one] using this

/-- **Nested version**: agreement on `(X ⊗ Y) ⊗ Z`. -/
theorem linearMap_ext_kronecker₃ {γ : Type*} [Fintype γ] [DecidableEq γ] {M : Type*}
    [AddCommMonoid M] [Module ℂ M] {L₁ L₂ : Matrix ((ι × α) × γ) ((ι × α) × γ) ℂ →ₗ[ℂ] M}
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) (Z : Matrix γ γ ℂ),
      L₁ ((X ⊗ₖ Y) ⊗ₖ Z) = L₂ ((X ⊗ₖ Y) ⊗ₖ Z)) : L₁ = L₂ := by
  apply linearMap_ext_single
  rintro ⟨⟨i, a⟩, c⟩ ⟨⟨j, b⟩, c'⟩
  have := h (Matrix.single i j 1) (Matrix.single a b 1) (Matrix.single c c' 1)
  simpa only [single_kronecker_single, mul_one] using this

/-- **Nested version**: agreement on `X ⊗ (Y ⊗ Z)`. -/
theorem linearMap_ext_kronecker₃' {γ : Type*} [Fintype γ] [DecidableEq γ] {M : Type*}
    [AddCommMonoid M] [Module ℂ M] {L₁ L₂ : Matrix (ι × (α × γ)) (ι × (α × γ)) ℂ →ₗ[ℂ] M}
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) (Z : Matrix γ γ ℂ),
      L₁ (X ⊗ₖ (Y ⊗ₖ Z)) = L₂ (X ⊗ₖ (Y ⊗ₖ Z))) : L₁ = L₂ := by
  apply linearMap_ext_single
  rintro ⟨i, ⟨a, c⟩⟩ ⟨j, ⟨b, c'⟩⟩
  have := h (Matrix.single i j 1) (Matrix.single a b 1) (Matrix.single c c' 1)
  simpa only [single_kronecker_single, mul_one] using this

end Basic

section Reindex

variable {ι κ ν : Type*}

/-- Relabel the basis along `e : ι ≃ κ`: `X ↦ X ∘ (e⁻¹ × e⁻¹)`. -/
def reindexMap (e : ι ≃ κ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := X.submatrix e.symm e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem reindexMap_apply (e : ι ≃ κ) (X : Matrix ι ι ℂ) :
    reindexMap e X = X.submatrix e.symm e.symm := rfl

@[simp] theorem reindexMap_refl : reindexMap (Equiv.refl ι) = LinearMap.id := rfl

theorem reindexMap_trans (e : ι ≃ κ) (e' : κ ≃ ν) :
    reindexMap (e.trans e') = (reindexMap e').comp (reindexMap e) := rfl

@[simp] theorem reindexMap_symm_comp (e : ι ≃ κ) :
    (reindexMap e.symm).comp (reindexMap e) = LinearMap.id := by
  ext X i j
  simp

@[simp] theorem reindexMap_comp_symm (e : ι ≃ κ) :
    (reindexMap e).comp (reindexMap e.symm) = LinearMap.id := by
  ext X i j
  simp

variable {α γ δ : Type*}

theorem reindexMap_kronecker_swap (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) :
    reindexMap (Equiv.prodComm ι α) (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext p q
  simp [kroneckerMap_apply, mul_comm]

theorem reindexMap_kronecker_assoc (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ)
    (Z : Matrix γ γ ℂ) :
    reindexMap (Equiv.prodAssoc ι α γ) ((X ⊗ₖ Y) ⊗ₖ Z) = X ⊗ₖ (Y ⊗ₖ Z) := by
  ext p q
  simp [kroneckerMap_apply, mul_assoc]

theorem reindexMap_kronecker_assoc_symm (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ)
    (Z : Matrix γ γ ℂ) :
    reindexMap (Equiv.prodAssoc ι α γ).symm (X ⊗ₖ (Y ⊗ₖ Z)) = (X ⊗ₖ Y) ⊗ₖ Z := by
  ext p q
  simp [kroneckerMap_apply, mul_assoc]

/-- The middle-two transposition `(a × b) × (c × d) ≃ (a × c) × (b × d)`. -/
abbrev medialEquiv (a b c d : Type*) : (a × b) × (c × d) ≃ (a × c) × (b × d) :=
  Equiv.prodProdProdComm a b c d

theorem reindexMap_kronecker_medial (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ)
    (Z : Matrix γ γ ℂ) (W : Matrix δ δ ℂ) :
    reindexMap (medialEquiv ι α γ δ) ((X ⊗ₖ Y) ⊗ₖ (Z ⊗ₖ W)) = (X ⊗ₖ Z) ⊗ₖ (Y ⊗ₖ W) := by
  ext p q
  simp [kroneckerMap_apply]
  ring

theorem reindexMap_comp_reindexMap {ι κ ν : Type*} (e : ι ≃ κ) (e' : κ ≃ ν) :
    (reindexMap e').comp (reindexMap e) = reindexMap (e.trans e') := rfl

theorem reindexMap_comp_reindexMap_assoc {ι κ ν : Type*} {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (e : ι ≃ κ) (e' : κ ≃ ν) (L : M →ₗ[ℂ] Matrix ι ι ℂ) :
    (reindexMap e').comp ((reindexMap e).comp L) = (reindexMap (e.trans e')).comp L := rfl

theorem reindexMap_congr {ι κ : Type*} {e e' : ι ≃ κ} (h : ∀ i, e i = e' i) :
    reindexMap e = reindexMap e' := by
  rw [Equiv.ext h]

theorem reindexMap_self_eq_id {ι : Type*} {e : ι ≃ ι} (h : ∀ i, e i = i) :
    reindexMap e = LinearMap.id := by
  rw [show e = Equiv.refl ι from Equiv.ext h, reindexMap_refl]

/-- Relabelling the input of a Stinespring matrix. -/
theorem channelOf_submatrix_right {ι κ ε ι' : Type*} [Fintype ι] [Fintype ε] [Fintype ι']
    (F : Matrix (κ × ε) ι ℂ) (c : ι' ≃ ι) :
    channelOf (F.submatrix id c) = (channelOf F).comp (reindexMap c) := by
  ext X k l
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, LinearMap.comp_apply, reindexMap_apply, id_eq]
  refine Finset.sum_congr rfl fun e _ => Fintype.sum_equiv c _ _ fun j => ?_
  congr 1
  exact Fintype.sum_equiv c _ _ fun i => by simp

/-- Relabelling both sides of a conjugation. -/
theorem adConj_submatrix {ι κ ι' κ' : Type*} [Fintype ι] [Fintype ι'] (M : Matrix κ ι ℂ)
    (r : κ' ≃ κ) (c : ι' ≃ ι) :
    adConj (M.submatrix r c) = (reindexMap r.symm).comp ((adConj M).comp (reindexMap c)) := by
  ext X k l
  simp only [adConj_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    LinearMap.comp_apply, reindexMap_apply, Equiv.symm_symm]
  refine Fintype.sum_equiv c _ _ fun j => ?_
  congr 1
  exact Fintype.sum_equiv c _ _ fun i => by simp

end Reindex

section KronMap

variable {ι κ α β ι' κ' α' β' : Type*}
variable [Fintype ι] [Fintype α] [Fintype ι'] [Fintype α']
variable [DecidableEq ι] [DecidableEq α] [DecidableEq ι'] [DecidableEq α']

/-- **The tensor product `Φ ⊗ Ψ` of linear maps on matrices.** -/
noncomputable def kronMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix (ι × α) (ι × α) ℂ →ₗ[ℂ] Matrix (κ × β) (κ × β) ℂ where
  toFun X := Matrix.of fun p q => ∑ i, ∑ j, ∑ a, ∑ b,
    Φ (Matrix.single i j 1) p.1 q.1 * Ψ (Matrix.single a b 1) p.2 q.2 * X (i, a) (j, b)
  map_add' X Y := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem kronMap_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix (ι × α) (ι × α) ℂ) (p q : κ × β) :
    kronMap Φ Ψ X p q = ∑ i, ∑ j, ∑ a, ∑ b,
      Φ (Matrix.single i j 1) p.1 q.1 * Ψ (Matrix.single a b 1) p.2 q.2 * X (i, a) (j, b) :=
  rfl

/-- **The defining identity** `(Φ ⊗ Ψ)(X ⊗ Y) = Φ X ⊗ Ψ Y`. -/
theorem kronMap_kronecker (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix ι ι ℂ) (Y : Matrix α α ℂ) :
    kronMap Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y := by
  ext p q
  rw [kronMap_apply, kroneckerMap_apply, linearMap_matrix_apply Φ X,
    linearMap_matrix_apply Ψ Y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kroneckerMap_apply]
  ring

variable {γ δ : Type*}

/-- **Functoriality**: `(Φ ∘ Φ') ⊗ (Ψ ∘ Ψ') = (Φ ⊗ Ψ) ∘ (Φ' ⊗ Ψ')`. -/
theorem kronMap_comp [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]
    (Φ : Matrix κ κ ℂ →ₗ[ℂ] Matrix γ γ ℂ) (Ψ : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ)
    (Φ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Ψ' : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    kronMap (Φ.comp Φ') (Ψ.comp Ψ') = (kronMap Φ Ψ).comp (kronMap Φ' Ψ') := by
  apply linearMap_ext_kronecker
  intro X Y
  simp only [LinearMap.comp_apply, kronMap_kronecker]

@[simp] theorem kronMap_id :
    kronMap (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
      (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) = LinearMap.id := by
  apply linearMap_ext_kronecker
  intro X Y
  simp [kronMap_kronecker]

theorem kronMap_add_left (Φ Φ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    kronMap (Φ + Φ') Ψ = kronMap Φ Ψ + kronMap Φ' Ψ := by
  apply linearMap_ext_kronecker
  intro X Y
  simp [kronMap_kronecker, add_kronecker]

theorem kronMap_add_right (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ Ψ' : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    kronMap Φ (Ψ + Ψ') = kronMap Φ Ψ + kronMap Φ Ψ' := by
  apply linearMap_ext_kronecker
  intro X Y
  simp [kronMap_kronecker, kronecker_add]

theorem kronMap_sub_left (Φ Φ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    kronMap (Φ - Φ') Ψ = kronMap Φ Ψ - kronMap Φ' Ψ := by
  apply linearMap_ext_kronecker
  intro X Y
  ext p q
  simp [kronMap_kronecker, kroneckerMap_apply, sub_mul]

theorem kronMap_sub_right (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ Ψ' : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    kronMap Φ (Ψ - Ψ') = kronMap Φ Ψ - kronMap Φ Ψ' := by
  apply linearMap_ext_kronecker
  intro X Y
  ext p q
  simp [kronMap_kronecker, kroneckerMap_apply, mul_sub]

/-- `Φ ⊗ id_α` is `NLQC`'s amplification. -/
theorem kronMap_id_right (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    kronMap Φ (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) = amplify Φ α := by
  apply linearMap_ext_kronecker
  intro X Y
  rw [kronMap_kronecker, amplify_kronecker, LinearMap.id_apply]

/-- **Symmetry**: `Ψ ⊗ Φ = swap ∘ (Φ ⊗ Ψ) ∘ swap`. -/
theorem kronMap_swap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    kronMap Ψ Φ = (reindexMap (Equiv.prodComm κ β)).comp
      ((kronMap Φ Ψ).comp (reindexMap (Equiv.prodComm α ι))) := by
  apply linearMap_ext_kronecker
  intro Y X
  simp only [LinearMap.comp_apply, reindexMap_kronecker_swap, kronMap_kronecker]

/-- **Associativity**: `Φ ⊗ (Ψ ⊗ Ω) = assoc ∘ ((Φ ⊗ Ψ) ⊗ Ω) ∘ assoc⁻¹`. -/
theorem kronMap_assoc {γ γ' : Type*} [Fintype γ] [DecidableEq γ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (Ω : Matrix γ γ ℂ →ₗ[ℂ] Matrix γ' γ' ℂ) :
    kronMap Φ (kronMap Ψ Ω) = (reindexMap (Equiv.prodAssoc κ β γ')).comp
      ((kronMap (kronMap Φ Ψ) Ω).comp (reindexMap (Equiv.prodAssoc ι α γ).symm)) := by
  apply linearMap_ext_kronecker₃'
  intro X Y Z
  simp only [LinearMap.comp_apply, reindexMap_kronecker_assoc_symm, kronMap_kronecker,
    reindexMap_kronecker_assoc]

/-- **Interchange law**: `(Φ ⊗ Ψ) ⊗ (Φ' ⊗ Ψ') = medial ∘ ((Φ ⊗ Φ') ⊗ (Ψ ⊗ Ψ')) ∘ medial`. -/
theorem kronMap_medial (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Φ' : Matrix ι' ι' ℂ →ₗ[ℂ] Matrix κ' κ' ℂ)
    (Ψ' : Matrix α' α' ℂ →ₗ[ℂ] Matrix β' β' ℂ) :
    kronMap (kronMap Φ Ψ) (kronMap Φ' Ψ') =
      (reindexMap (medialEquiv κ κ' β β')).comp
        ((kronMap (kronMap Φ Φ') (kronMap Ψ Ψ')).comp
          (reindexMap (medialEquiv ι α ι' α'))) := by
  apply linearMap_ext_kronecker₄
  intro X Y Z W
  simp only [LinearMap.comp_apply, reindexMap_kronecker_medial, kronMap_kronecker]

theorem kronMap_reindexMap {ι κ α β : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [DecidableEq α] (e : ι ≃ κ) (e' : α ≃ β) :
    kronMap (reindexMap e) (reindexMap e') = reindexMap (Equiv.prodCongr e e') := by
  apply linearMap_ext_kronecker
  intro X Y
  ext p q
  simp [kronMap_kronecker, kroneckerMap_apply]

end KronMap

section Channels

variable {ι κ ν α β : Type*}

/-- **A quantum channel**: `Φ = channelOf F` for an isometric Stinespring matrix `F` with a
finite environment. -/
def IsChannel [Fintype ι] [Fintype κ] [DecidableEq ι] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Prop :=
  ∃ n : ℕ, ∃ F : Matrix (κ × Fin n) ι ℂ, IsIsometry F ∧ Φ = channelOf F

theorem channelOf_eq_comp [Fintype ι] {ε : Type*} [Fintype ε] (F : Matrix (κ × ε) ι ℂ) :
    channelOf F = (ptraceB κ ε).comp (adConj F) := by
  ext X i j
  simp

theorem adConj_comp_adConj [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (B : Matrix ν κ ℂ) :
    (adConj B).comp (adConj A) = adConj (B * A) := by
  ext X i j
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem adConj_submatrix_left [Fintype ι] {κ' : Type*} (M : Matrix κ ι ℂ) (e : κ' ≃ κ) :
    adConj (M.submatrix e id) = (reindexMap e.symm).comp (adConj M) := by
  ext X i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `Ad_A ⊗ Ad_B = Ad_{A ⊗ B}`. -/
theorem kronMap_adConj [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : Matrix κ ι ℂ) (B : Matrix ν α ℂ) :
    kronMap (adConj A) (adConj B) = adConj (A ⊗ₖ B) := by
  apply linearMap_ext_kronecker
  intro X Y
  rw [kronMap_kronecker, adConj_apply, adConj_apply, adConj_apply,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- `Tr_E ⊗ Tr_D = Tr_{E × D} ∘ medial`. -/
theorem kronMap_ptraceB [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] {ε δ : Type*}
    [Fintype ε] [Fintype δ] [DecidableEq ε] [DecidableEq δ] :
    kronMap (ptraceB κ ε) (ptraceB ν δ) =
      (ptraceB (κ × ν) (ε × δ)).comp (reindexMap (medialEquiv κ ε ν δ)) := by
  apply linearMap_ext_kronecker
  intro X Y
  ext ⟨k, n⟩ ⟨k', n'⟩
  simp only [kronMap_kronecker, kroneckerMap_apply, ptraceB_apply, LinearMap.comp_apply,
    reindexMap_apply, Matrix.submatrix_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rfl

/-- `Tr_D ∘ Tr_E = Tr_{D × E} ∘ assoc`. -/
theorem ptraceB_comp_ptraceB {δ ε : Type*} [Fintype δ] [Fintype ε] :
    (ptraceB ν δ).comp (ptraceB (ν × δ) ε) =
      (ptraceB ν (δ × ε)).comp (reindexMap (Equiv.prodAssoc ν δ ε)) := by
  ext X n n'
  simp [Fintype.sum_prod_type]

/-- `Ad_A ⊗ id_α = Ad_{A ⊗ 1}`. -/
theorem amplify_adConj_eq [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : Matrix κ ι ℂ) :
    amplify (adConj A) α = adConj (A ⊗ₖ (1 : Matrix α α ℂ)) := by
  ext X p q
  rw [ClassicalCommunication.amplify_adConj, adConj_apply]

/-- The partial trace is the channel with Stinespring matrix `1`. -/
theorem ptraceB_eq_channelOf [Fintype κ] [Fintype α] [DecidableEq κ] [DecidableEq α] :
    ptraceB κ α = channelOf (1 : Matrix (κ × α) (κ × α) ℂ) := by
  ext X k l
  simp

/-- `Δ ∘ Tr_E = Tr_E ∘ (Δ ⊗ id_E)`. -/
theorem comp_ptraceB [Fintype κ] [Fintype α] [DecidableEq κ] [DecidableEq α]
    (Δ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ) :
    Δ.comp (ptraceB κ α) = (ptraceB ν α).comp (amplify Δ α) := by
  ext X n n'
  simp only [LinearMap.comp_apply, ptraceB_apply, amplify_apply_block]
  have h : (ptraceB κ α X) = ∑ e, (Matrix.of fun i j => X (i, e) (j, e)) := by
    ext i j
    simp [Matrix.sum_apply]
  rw [h, map_sum, Matrix.sum_apply]
  rfl

/-- Relabelling the environment does not change the channel. -/
theorem channelOf_submatrix_env [Fintype ι] {ε ε' : Type*} [Fintype ε] [Fintype ε']
    (F : Matrix (κ × ε) ι ℂ) (e : ε' ≃ ε) :
    channelOf (F.submatrix (Equiv.prodCongr (Equiv.refl κ) e) id) = channelOf F := by
  ext X k l
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  exact e.sum_comp (fun t => ∑ j, (∑ i, F (k, t) i * X i j) * star (F (l, t) j))

theorem isChannel_channelOf [Fintype ι] [Fintype κ] [DecidableEq ι] {ε : Type*} [Fintype ε]
    {F : Matrix (κ × ε) ι ℂ} (hF : IsIsometry F) : IsChannel (channelOf F) := by
  refine ⟨Fintype.card ε,
    F.submatrix (Equiv.prodCongr (Equiv.refl κ) (Fintype.equivFin ε).symm) id, ?_, ?_⟩
  · exact hF.submatrix_equiv _ (Equiv.refl ι)
  · exact (channelOf_submatrix_env F _).symm

/-- `Ad_U` as a Stinespring channel with a one-point environment. -/
theorem adConj_eq_channelOf [Fintype ι] (U : Matrix κ ι ℂ) :
    adConj U = channelOf (U.submatrix (Equiv.prodUnique κ Unit) id) := by
  ext X k l
  simp [channelOf_apply, ptraceB_apply, adConj_apply, Matrix.mul_apply]

theorem isChannel_adConj [Fintype ι] [Fintype κ] [DecidableEq ι] {U : Matrix κ ι ℂ}
    (hU : IsIsometry U) : IsChannel (adConj U) := by
  rw [adConj_eq_channelOf]
  exact isChannel_channelOf (hU.submatrix_equiv (Equiv.prodUnique κ Unit) (Equiv.refl ι))

theorem isChannel_id [Fintype ι] [DecidableEq ι] :
    IsChannel (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) := by
  have h : (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = adConj 1 := by
    ext X i j
    simp
  rw [h]
  exact isChannel_adConj isIsometry_one

theorem reindexMap_eq_adConj [Fintype ι] [DecidableEq ι] (e : ι ≃ κ) :
    reindexMap e = adConj ((1 : Matrix ι ι ℂ).submatrix e.symm id) := by
  ext X k l
  simp [adConj_apply, Matrix.mul_apply, Matrix.one_apply]

theorem isChannel_reindexMap [Fintype ι] [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) :
    IsChannel (reindexMap e) := by
  rw [reindexMap_eq_adConj]
  exact isChannel_adConj (isIsometry_one.submatrix_equiv e.symm (Equiv.refl ι))

/-- The Stinespring matrix of `channelOf G ∘ channelOf F`. -/
def stineComp [Fintype κ] {δ ε : Type*} [Fintype ε] [DecidableEq ε] (G : Matrix (ν × δ) κ ℂ)
    (F : Matrix (κ × ε) ι ℂ) : Matrix (ν × (δ × ε)) ι ℂ :=
  ((G ⊗ₖ (1 : Matrix ε ε ℂ)) * F).submatrix (Equiv.prodAssoc ν δ ε).symm id

theorem channelOf_comp_channelOf [Fintype ι] [Fintype κ] [DecidableEq κ] {δ ε : Type*}
    [Fintype δ] [Fintype ε] [DecidableEq ε] (G : Matrix (ν × δ) κ ℂ) (F : Matrix (κ × ε) ι ℂ) :
    (channelOf G).comp (channelOf F) = channelOf (stineComp G F) := by
  rw [channelOf_eq_comp, channelOf_eq_comp, channelOf_eq_comp, stineComp, adConj_submatrix_left,
    Equiv.symm_symm, ← adConj_comp_adConj, ← amplify_adConj_eq]
  have h1 : (adConj G).comp (ptraceB κ ε) = (ptraceB (ν × δ) ε).comp (amplify (adConj G) ε) :=
    comp_ptraceB _
  calc _ = (ptraceB ν δ).comp (((adConj G).comp (ptraceB κ ε)).comp (adConj F)) := by
        simp only [LinearMap.comp_assoc]
    _ = ((ptraceB ν δ).comp (ptraceB (ν × δ) ε)).comp
          ((amplify (adConj G) ε).comp (adConj F)) := by
        rw [h1]
        simp only [LinearMap.comp_assoc]
    _ = _ := by
        rw [ptraceB_comp_ptraceB]
        simp only [LinearMap.comp_assoc]

theorem isIsometry_stineComp [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
    [DecidableEq κ] {δ ε : Type*} [Fintype δ] [Fintype ε] [DecidableEq ε]
    {G : Matrix (ν × δ) κ ℂ} {F : Matrix (κ × ε) ι ℂ} (hG : IsIsometry G)
    (hF : IsIsometry F) : IsIsometry (stineComp G F) :=
  ((hG.kronecker isIsometry_one).mul hF).submatrix_equiv _ (Equiv.refl ι)

theorem IsChannel.comp [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ}
    (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ) : IsChannel (Ψ.comp Φ) := by
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  obtain ⟨m, G, hG, rfl⟩ := hΨ
  rw [channelOf_comp_channelOf]
  exact isChannel_channelOf (isIsometry_stineComp hG hF)

/-- The Stinespring matrix of `channelOf F ⊗ channelOf G`. -/
def stineKron {ι' κ' ε δ : Type*} (F : Matrix (κ × ε) ι ℂ) (G : Matrix (κ' × δ) ι' ℂ) :
    Matrix ((κ × κ') × (ε × δ)) (ι × ι') ℂ :=
  (F ⊗ₖ G).submatrix (medialEquiv κ ε κ' δ).symm id

theorem kronMap_channelOf [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] {ε δ : Type*} [Fintype ε]
    [Fintype δ] [DecidableEq ε] [DecidableEq δ] (F : Matrix (κ × ε) ι ℂ)
    (G : Matrix (ν × δ) α ℂ) :
    kronMap (channelOf F) (channelOf G) = channelOf (stineKron F G) := by
  rw [channelOf_eq_comp, channelOf_eq_comp, channelOf_eq_comp, kronMap_comp, kronMap_ptraceB,
    kronMap_adConj, stineKron, adConj_submatrix_left, Equiv.symm_symm, LinearMap.comp_assoc]

theorem isIsometry_stineKron [Fintype ι] [DecidableEq ι] {ι' κ' ε δ : Type*} [Fintype κ]
    [Fintype ι'] [Fintype κ'] [Fintype ε] [Fintype δ] [DecidableEq ι'] [DecidableEq κ]
    [DecidableEq ε] [DecidableEq κ'] [DecidableEq δ] {F : Matrix (κ × ε) ι ℂ}
    {G : Matrix (κ' × δ) ι' ℂ} (hF : IsIsometry F) (hG : IsIsometry G) :
    IsIsometry (stineKron F G) :=
  (hF.kronecker hG).submatrix_equiv _ (Equiv.refl _)

theorem IsChannel.kronMap [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq α] [DecidableEq β] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) :
    IsChannel (kronMap Φ Ψ) := by
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  obtain ⟨m, G, hG, rfl⟩ := hΨ
  rw [kronMap_channelOf]
  exact isChannel_channelOf (isIsometry_stineKron hF hG)

variable [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α] [Fintype β]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] [DecidableEq α] [DecidableEq β]

/-- **Post-processing by a channel does not increase the diamond norm.** -/
theorem diamondNorm_channel_comp_le {Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ} (hΨ : IsChannel Ψ)
    (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : diamondNorm (Ψ.comp Δ) ≤ diamondNorm Δ := by
  obtain ⟨n, G, hG, rfl⟩ := hΨ
  have h : (channelOf G).comp Δ = (channelOf G).comp (Δ.comp (adConj (1 : Matrix ι ι ℂ))) := by
    ext X i j
    simp
  rw [h]
  exact diamondNorm_stinespring_isometry_sandwich_le Δ isIsometry_one hG

/-- **Pre-processing by a channel does not increase the diamond norm.** -/
theorem diamondNorm_comp_channel_le {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ)
    (Δ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ) : diamondNorm (Δ.comp Φ) ≤ diamondNorm Δ := by
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  have h : Δ.comp (channelOf F) =
      (channelOf (1 : Matrix (ν × Fin n) (ν × Fin n) ℂ)).comp
        ((amplify Δ (Fin n)).comp (adConj F)) := by
    have hF' : channelOf F = (ptraceB κ (Fin n)).comp (adConj F) := by
      ext X i j
      simp
    rw [hF', ← LinearMap.comp_assoc, comp_ptraceB, ptraceB_eq_channelOf, LinearMap.comp_assoc]
  rw [h]
  exact (diamondNorm_stinespring_isometry_sandwich_le _ hF isIsometry_one).trans
    (diamondNorm_amplify_le Δ)

theorem diamondNorm_kronMap_left_le (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    {Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΨ : IsChannel Ψ) :
    diamondNorm (kronMap Δ Ψ) ≤ diamondNorm Δ := by
  have h : kronMap Δ Ψ = (kronMap (LinearMap.id : Matrix κ κ ℂ →ₗ[ℂ] _) Ψ).comp
      (kronMap Δ (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] _)) := by
    rw [← kronMap_comp]
    rfl
  rw [h, kronMap_id_right]
  exact (diamondNorm_channel_comp_le (isChannel_id.kronMap hΨ) _).trans
    (diamondNorm_amplify_le Δ)

theorem diamondNorm_kronMap_right_le {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ)
    (Δ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    diamondNorm (kronMap Φ Δ) ≤ diamondNorm Δ := by
  rw [kronMap_swap Δ Φ]
  exact (diamondNorm_channel_comp_le (isChannel_reindexMap _) _).trans
    ((diamondNorm_comp_channel_le (isChannel_reindexMap _) _).trans
      (diamondNorm_kronMap_left_le Δ hΦ))

theorem diamondError_channel_comp_le {Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ} (hΨ : IsChannel Ψ)
    (Φ Φ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondError (Ψ.comp Φ) (Ψ.comp Φ') ≤ diamondError Φ Φ' := by
  unfold diamondError
  rw [← LinearMap.comp_sub]
  exact div_le_div_of_nonneg_right (diamondNorm_channel_comp_le hΨ _) (by norm_num)

theorem diamondError_comp_channel_le {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ)
    (Ψ Ψ' : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ) :
    diamondError (Ψ.comp Φ) (Ψ'.comp Φ) ≤ diamondError Ψ Ψ' := by
  unfold diamondError
  rw [← LinearMap.sub_comp]
  exact div_le_div_of_nonneg_right (diamondNorm_comp_channel_le hΦ _) (by norm_num)

/-- **Errors of sequential compositions add** (`Ψ` and `Φ'` channels). -/
theorem diamondError_comp_le {Φ Φ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Ψ Ψ' : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ} (hΨ : IsChannel Ψ) (hΦ' : IsChannel Φ') :
    diamondError (Ψ.comp Φ) (Ψ'.comp Φ') ≤ diamondError Ψ Ψ' + diamondError Φ Φ' := by
  calc diamondError (Ψ.comp Φ) (Ψ'.comp Φ')
      ≤ diamondError (Ψ.comp Φ) (Ψ.comp Φ') + diamondError (Ψ.comp Φ') (Ψ'.comp Φ') :=
        diamondError_triangle _ _ _
    _ ≤ diamondError Φ Φ' + diamondError Ψ Ψ' :=
        add_le_add (diamondError_channel_comp_le hΨ _ _) (diamondError_comp_channel_le hΦ' _ _)
    _ = _ := add_comm _ _

/-- **Errors of parallel compositions add** (`Ψ` and `Φ'` channels). -/
theorem diamondError_kronMap_le {Φ Φ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Ψ Ψ' : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΨ : IsChannel Ψ) (hΦ' : IsChannel Φ') :
    diamondError (kronMap Φ Ψ) (kronMap Φ' Ψ') ≤ diamondError Φ Φ' + diamondError Ψ Ψ' := by
  calc diamondError (kronMap Φ Ψ) (kronMap Φ' Ψ')
      ≤ diamondError (kronMap Φ Ψ) (kronMap Φ' Ψ) + diamondError (kronMap Φ' Ψ) (kronMap Φ' Ψ') :=
        diamondError_triangle _ _ _
    _ ≤ diamondError Φ Φ' + diamondError Ψ Ψ' := by
        apply add_le_add
        · unfold diamondError
          rw [← kronMap_sub_left]
          exact div_le_div_of_nonneg_right (diamondNorm_kronMap_left_le _ hΨ) (by norm_num)
        · unfold diamondError
          rw [← kronMap_sub_right]
          exact div_le_div_of_nonneg_right (diamondNorm_kronMap_right_le hΦ' _) (by norm_num)

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- `Tr_α ∘ Ad_{A ⊗ 1} = Ad_A ∘ Tr_α`. -/
theorem ptraceB_comp_adConj_kronecker_one (A : Matrix κ ι ℂ) :
    (ptraceB κ α).comp (adConj (A ⊗ₖ (1 : Matrix α α ℂ))) = (adConj A).comp (ptraceB ι α) := by
  ext X k l
  simp only [LinearMap.comp_apply, ptraceB_apply, adConj_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  simp [Finset.sum_ite_eq, mul_ite, ite_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem diamondError_self (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : diamondError Φ Φ = 0 := by
  simp [diamondError]

end Channels

end NLQC.Core
