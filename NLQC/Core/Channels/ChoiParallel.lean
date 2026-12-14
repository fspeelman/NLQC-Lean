module

public import NLQC.Core.Channels.ChoiEntropy

@[expose] public section

/-!
# Choi entropy of parallel gates

For gates `U₁` on `A₁ × B₁` and `U₂` on `A₂ × B₂`, `tensorGate U₁ U₂` acts on
`(A₁ × A₂) × (B₁ × B₂)` (Alice holds `A₁ A₂`, Bob `B₁ B₂`).

* `choiVector_tensorGate`, `choiEntropy_tensorGate`: the Choi vector of `U₁ ⊗ U₂` is
  the product of the Choi vectors up to a local reordering, so the Choi entropy
  is additive;
* `UnitaryErrorBasis.prod`: products of unitary error bases;
* `isCliffordForm_tensorGate`: generalized Clifford gates are closed under `tensorGate`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Reindex

variable {ρA ρB ρA' ρB' : Type} [Fintype ρA] [Fintype ρB] [Fintype ρA'] [Fintype ρB']
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA'] [DecidableEq ρB']

omit [DecidableEq ρB] in
/-- Local relabelings do not change the resource entropy. -/
theorem resourceEntropy_reindex (eA : ρA ≃ ρA') (eB : ρB ≃ ρB') (η : ρA' × ρB' → ℂ) :
    resourceEntropy (fun p => η (eA p.1, eB p.2)) = resourceEntropy η := by
  have hJA : IsIsometry ((1 : Matrix ρA' ρA' ℂ).submatrix eA id) :=
    IsIsometry.submatrix_equiv (show IsIsometry (1 : Matrix ρA' ρA' ℂ) by simp [IsIsometry]) eA
      (Equiv.refl _)
  have hJB : IsIsometry ((1 : Matrix ρB' ρB' ℂ).submatrix eB id) :=
    IsIsometry.submatrix_equiv (show IsIsometry (1 : Matrix ρB' ρB' ℂ) by simp [IsIsometry]) eB
      (Equiv.refl _)
  have h := resourceEntropy_kronecker_mulVec _ _ hJA hJB η
  have he : ((((1 : Matrix ρA' ρA' ℂ).submatrix eA id) ⊗ₖ
      ((1 : Matrix ρB' ρB' ℂ).submatrix eB id)) *ᵥ η) = fun p => η (eA p.1, eB p.2) := by
    funext ⟨a, b⟩
    simp [mulVec, dotProduct, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
      Finset.sum_ite_eq]
  rw [← he, h]

end Reindex

section Pair

variable {A₁ B₁ A₂ B₂ : Type} [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂]
  [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]

/-- Regroup `(A₁ × A₂) × (B₁ × B₂)` as `(A₁ × B₁) × (A₂ × B₂)`. -/
abbrev tensorRegroup (A₁ A₂ B₁ B₂ : Type) : (A₁ × A₂) × (B₁ × B₂) ≃ (A₁ × B₁) × (A₂ × B₂) :=
  Equiv.prodProdProdComm A₁ A₂ B₁ B₂

/-- The parallel gate `U₁ ⊗ U₂`, with Alice holding `A₁ A₂` and Bob `B₁ B₂`. -/
def tensorGate (U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  (U₁ ⊗ₖ U₂).submatrix (tensorRegroup A₁ A₂ B₁ B₂) (tensorRegroup A₁ A₂ B₁ B₂)

omit [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁]
  [DecidableEq A₂] [DecidableEq B₂] in
theorem tensorGate_apply (U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ)
    (p q : (A₁ × A₂) × (B₁ × B₂)) :
    tensorGate U₁ U₂ p q = U₁ (p.1.1, p.2.1) (q.1.1, q.2.1) * U₂ (p.1.2, p.2.2) (q.1.2, q.2.2) :=
  rfl

theorem tensorGate_mem_unitaryGroup {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (h₁ : U₁ ∈ unitaryGroup (A₁ × B₁) ℂ)
    (h₂ : U₂ ∈ unitaryGroup (A₂ × B₂) ℂ) :
    tensorGate U₁ U₂ ∈ unitaryGroup ((A₁ × A₂) × (B₁ × B₂)) ℂ := by
  have h := kronecker_mem_unitaryGroup h₁ h₂
  rw [mem_unitaryGroup_iff'] at h ⊢
  exact IsIsometry.submatrix_equiv (show IsIsometry (U₁ ⊗ₖ U₂) from h) _ _

/-- Alice's Choi registers `(A₁ × A₂) × (A₁ × A₂)` as `(A₁ × A₁) × (A₂ × A₂)`. -/
abbrev choiRegroupTensor (A₁ A₂ : Type) : (A₁ × A₂) × (A₁ × A₂) ≃ (A₁ × A₁) × (A₂ × A₂) :=
  Equiv.prodProdProdComm A₁ A₂ A₁ A₂

omit [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂] in
/-- **The Choi vector of `U₁ ⊗ U₂` is the product of the Choi vectors.** -/
theorem choiVector_tensorGate (U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    choiVector (tensorGate U₁ U₂) = fun p =>
      prodResource (choiVector U₁) (choiVector U₂)
        (choiRegroupTensor A₁ A₂ p.1, choiRegroupTensor B₁ B₂ p.2) := by
  funext ⟨⟨⟨a₁, a₂⟩, ⟨a₁', a₂'⟩⟩, ⟨⟨b₁, b₂⟩, ⟨b₁', b₂'⟩⟩⟩
  simp only [choiVector, tensorGate_apply, prodResource, Equiv.prodProdProdComm_apply,
    invSqrtCard_prod]
  ring

/-- **Additivity of the Choi entropy**: `S(Choi(U₁ ⊗ U₂)) = S(Choi(U₁)) + S(Choi(U₂))`. -/
theorem choiEntropy_tensorGate [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (h₁ : U₁ ∈ unitaryGroup (A₁ × B₁) ℂ) (h₂ : U₂ ∈ unitaryGroup (A₂ × B₂) ℂ) :
    choiEntropy (tensorGate U₁ U₂) = choiEntropy U₁ + choiEntropy U₂ := by
  unfold choiEntropy
  rw [choiVector_tensorGate, resourceEntropy_reindex,
    resourceEntropy_prodResource (isUnitVector_choiVector h₁) (isUnitVector_choiVector h₂)]

end Pair

section ErrorBasis

variable {A₁ A₂ S₁ S₂ : Type} [Fintype A₁] [Fintype A₂] [Fintype S₁] [Fintype S₂]
  [DecidableEq A₁] [DecidableEq A₂] [DecidableEq S₁] [DecidableEq S₂]

/-- The product `W_{s₁} ⊗ W_{s₂}` of two unitary error bases. -/
def UnitaryErrorBasis.prod (E₁ : UnitaryErrorBasis A₁ S₁) (E₂ : UnitaryErrorBasis A₂ S₂) :
    UnitaryErrorBasis (A₁ × A₂) (S₁ × S₂) where
  W s := E₁.W s.1 ⊗ₖ E₂.W s.2
  mem s := kronecker_mem_unitaryGroup (E₁.mem s.1) (E₂.mem s.2)
  trace_orth s t := by
    have h₁ := E₁.trace_orth s.1 t.1
    have h₂ := E₂.trace_orth s.2 t.2
    have e : ∑ i : A₁ × A₂, ∑ j : A₁ × A₂, star ((E₁.W t.1 ⊗ₖ E₂.W t.2) i j) *
        (E₁.W s.1 ⊗ₖ E₂.W s.2) i j =
        (∑ i, ∑ j, star (E₁.W t.1 i j) * E₁.W s.1 i j) *
          (∑ i, ∑ j, star (E₂.W t.2 i j) * E₂.W s.2 i j) := by
      simp only [kroneckerMap_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    rw [e, h₁, h₂, Fintype.card_prod, Nat.cast_mul]
    by_cases ha : s.1 = t.1 <;> by_cases hb : s.2 = t.2 <;> simp [ha, hb, Prod.ext_iff]
  complete i j k l := by
    have h₁ := E₁.complete i.1 j.1 k.1 l.1
    have h₂ := E₂.complete i.2 j.2 k.2 l.2
    have e : ∑ s : S₁ × S₂, (E₁.W s.1 ⊗ₖ E₂.W s.2) i j * star ((E₁.W s.1 ⊗ₖ E₂.W s.2) k l) =
        (∑ s, E₁.W s i.1 j.1 * star (E₁.W s k.1 l.1)) *
          (∑ s, E₂.W s i.2 j.2 * star (E₂.W s k.2 l.2)) := by
      simp only [kroneckerMap_apply, star_mul', Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
    rw [e, h₁, h₂, Fintype.card_prod, Nat.cast_mul]
    by_cases ha : i.1 = k.1 <;> by_cases hb : j.1 = l.1 <;> by_cases hc : i.2 = k.2 <;>
      by_cases hd : j.2 = l.2 <;> simp [ha, hb, hc, hd, Prod.ext_iff]

end ErrorBasis

section Clifford

variable {A₁ B₁ A₂ B₂ SA₁ SB₁ SA₂ SB₂ : Type} [Fintype A₁] [Fintype B₁] [Fintype A₂]
  [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂]
  [Fintype SA₁] [Fintype SB₁] [Fintype SA₂] [Fintype SB₂] [DecidableEq SA₁] [DecidableEq SB₁]
  [DecidableEq SA₂] [DecidableEq SB₂]

omit [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁]
  [DecidableEq A₂] [DecidableEq B₂] in
theorem tensorGate_kronecker (P₁ : Matrix A₁ A₁ ℂ) (Q₁ : Matrix B₁ B₁ ℂ) (P₂ : Matrix A₂ A₂ ℂ)
    (Q₂ : Matrix B₂ B₂ ℂ) : tensorGate (P₁ ⊗ₖ Q₁) (P₂ ⊗ₖ Q₂) = (P₁ ⊗ₖ P₂) ⊗ₖ (Q₁ ⊗ₖ Q₂) := by
  ext p q
  simp only [tensorGate_apply, kroneckerMap_apply]
  ring

omit [DecidableEq A₁] [DecidableEq B₁] [DecidableEq A₂] [DecidableEq B₂] in
theorem tensorGate_mul (U₁ V₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (U₂ V₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorGate U₁ U₂ * tensorGate V₁ V₂ = tensorGate (U₁ * V₁) (U₂ * V₂) := by
  rw [tensorGate, tensorGate, tensorGate, submatrix_mul_equiv, mul_kronecker_mul]

omit [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq B₁]
  [DecidableEq A₂] [DecidableEq B₂] in
theorem tensorGate_smul (c₁ c₂ : ℂ) (U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ)
    (U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    tensorGate (c₁ • U₁) (c₂ • U₂) = (c₁ * c₂) • tensorGate U₁ U₂ := by
  ext p q
  simp only [tensorGate_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Generalized Clifford gates are closed under parallel composition**, with
the product error bases. -/
theorem isCliffordForm_tensorGate {EA₁ : UnitaryErrorBasis A₁ SA₁}
    {EB₁ : UnitaryErrorBasis B₁ SB₁} {EA₂ : UnitaryErrorBasis A₂ SA₂}
    {EB₂ : UnitaryErrorBasis B₂ SB₂} {U₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    {U₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ} (h₁ : IsCliffordForm EA₁ EB₁ U₁)
    (h₂ : IsCliffordForm EA₂ EB₂ U₂) :
    IsCliffordForm (EA₁.prod EA₂) (EB₁.prod EB₂) (tensorGate U₁ U₂) := by
  intro s t
  obtain ⟨c₁, P₁, Q₁, hP₁, hQ₁, e₁⟩ := h₁ s.1 t.1
  obtain ⟨c₂, P₂, Q₂, hP₂, hQ₂, e₂⟩ := h₂ s.2 t.2
  refine ⟨c₁ * c₂, P₁ ⊗ₖ P₂, Q₁ ⊗ₖ Q₂, kronecker_mem_unitaryGroup hP₁ hP₂,
    kronecker_mem_unitaryGroup hQ₁ hQ₂, ?_⟩
  change tensorGate U₁ U₂ * ((EA₁.W s.1 ⊗ₖ EA₂.W s.2) ⊗ₖ (EB₁.W t.1 ⊗ₖ EB₂.W t.2)) = _
  rw [← tensorGate_kronecker, tensorGate_mul, e₁, e₂, tensorGate_smul, ← tensorGate_kronecker,
    tensorGate_mul]

end Clifford

end NLQC.Core
