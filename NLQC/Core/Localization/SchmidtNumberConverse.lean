module

public import NLQC.Core.Localization.LocalizerIsometry
public import NLQC.Core.Localization.LocalizerConvex
public import NLQC.Core.Localization.NiceBellConverse

@[expose] public section

/-!
# The nice-Bell converse for mixed resources of bounded Schmidt number
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Localizability with bounded Schmidt number -/

section Predicate

variable {ιA ιB Z : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  [Fintype Z] [DecidableEq Z]

/-- **Localizability with Schmidt number at most `r`**: a finite convex decomposition
`Σ_i w_i |η_i⟩⟨η_i|` of a resource on finite registers, every `η_i` of Schmidt rank at most `r`,
and fixed local POVMs with a stochastic referee `p(k|x,y)` whose effects with this mixture are
`E` (Akibue–Miyazaki, Definition 1). -/
def IsLocalizableWithSchmidtNumber (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) (r : ℕ) : Prop :=
  ∃ (ρA ρB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (n : ℕ) (mr : MixedResource ρA ρB n), mr.schmidtNumberLE r ∧
      ∃ (σA σB : Type) (_ : Fintype σA) (_ : Fintype σB)
        (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z) (p : σA → σB → Z → ℝ),
          (∀ x y k, 0 ≤ p x y k) ∧ (∀ x y, ∑ k, p x y k = 1) ∧ mixedStochasticEffect L p mr = E

omit [DecidableEq Z] in
theorem IsLocalizableWithSchmidtNumber.mono {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ} {r r' : ℕ}
    (h : IsLocalizableWithSchmidtNumber E r) (hr : r ≤ r') :
    IsLocalizableWithSchmidtNumber E r' := by
  obtain ⟨ρA, ρB, _, _, _, _, n, mr, hmr, rest⟩ := h
  exact ⟨ρA, ρB, _, _, _, _, n, mr, hmr.mono hr, rest⟩

omit [DecidableEq Z] in
/-- A pure resource of Schmidt rank at most `r` has Schmidt number at most `r`. -/
theorem IsLocalizableStochastic.isLocalizableWithSchmidtNumber {ρA ρB : Type} [Fintype ρA]
    [Fintype ρB] [DecidableEq ρA] [DecidableEq ρB] {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ)
    {r : ℕ} (hr : schmidtRank γ ≤ r) {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (h : IsLocalizableStochastic γ E) : IsLocalizableWithSchmidtNumber E r := by
  obtain ⟨σA, σB, _, _, L, p, hp0, hp1, hE⟩ := h
  refine ⟨ρA, ρB, _, _, _, _, 1, pureMixedResource γ hγ,
    pureMixedResource_schmidtNumberLE hγ hr, σA, σB, _, _, L, p, hp0, hp1, ?_⟩
  rw [← hE]
  funext k
  simp [mixedStochasticEffect, pureMixedResource]

omit [DecidableEq ιA] [DecidableEq ιB] [Fintype Z] in
theorem trace_pureState_mul_pureState_of_ne {μ : Z → ιA × ιB → ℂ}
    (hμ : ∀ c c', ∑ q, star (μ c q) * μ c' q = if c = c' then 1 else 0) {i j : Z} (hij : i ≠ j) :
    trace (pureState (μ i) * pureState (μ j)) = 0 := by
  rw [trace_mul_pureState, pureState_mulVec]
  have h0 : star (μ i) ⬝ᵥ μ j = 0 := by simpa [dotProduct, hij] using hμ i j
  rw [h0, zero_smul, dotProduct_zero]

/-- **A positive-weight pure component.** A rank-one PVM localizable with Schmidt number at most
`r` is localizable, with the same local POVMs and referee, by a pure unit resource of Schmidt
rank at most `r` on the same finite registers. -/
theorem IsLocalizableWithSchmidtNumber.exists_pure {μ : Z → ιA × ιB → ℂ}
    (hμ : ∀ c c', ∑ q, star (μ c q) * μ c' q = if c = c' then 1 else 0)
    (hcomp : ∑ k, pureState (μ k) = 1) {r : ℕ}
    (h : IsLocalizableWithSchmidtNumber (fun k => pureState (μ k)) r) :
    ∃ (ρA ρB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : DecidableEq ρA)
      (_ : DecidableEq ρB) (γ : ρA × ρB → ℂ), IsUnitVector γ ∧ schmidtRank γ ≤ r ∧
        IsLocalizableStochastic γ fun k => pureState (μ k) := by
  obtain ⟨ρA, ρB, _, _, _, _, n, mr, hmr, σA, σB, _, _, L, p, hp0, hp1, hE⟩ := h
  obtain ⟨k, hk⟩ := mixedResource_exists_weight_pos mr
  refine ⟨ρA, ρB, _, _, _, _, mr.component k, mr.component_unit k, hmr k, σA, σB, _, _, L, p,
    localizesPOVMStochastic_component_of_mixed L hp0 hp1 mr hμ hcomp (fun i j hij => ?_) hk⟩
  rw [hE]
  exact trace_pureState_mul_pureState_of_ne hμ hij

/-- **Schmidt number at most `|Q|` is a pure `Q × Q` resource** (Akibue–Miyazaki,
`lem:SchmidtNbound_implies_equalsize`): a rank-one PVM is localizable with Schmidt number at
most `|Q|` iff it is localizable by a pure unit resource on `Q × Q`. -/
theorem isLocalizableWithSchmidtNumber_iff {μ : Z → ιA × ιB → ℂ}
    (hμ : ∀ c c', ∑ q, star (μ c q) * μ c' q = if c = c' then 1 else 0)
    (hcomp : ∑ k, pureState (μ k) = 1) (Q : Type) [Fintype Q] [DecidableEq Q] :
    IsLocalizableWithSchmidtNumber (fun k => pureState (μ k)) (Fintype.card Q) ↔
      ∃ γ : Q × Q → ℂ, IsUnitVector γ ∧ IsLocalizableStochastic γ fun k => pureState (μ k) := by
  constructor
  · intro h
    obtain ⟨ρA, ρB, _, _, _, _, γ, hγ, hr, hloc⟩ := h.exists_pure hμ hcomp
    exact hloc.compress hγ hr
  · rintro ⟨γ, hγ, hloc⟩
    exact hloc.isLocalizableWithSchmidtNumber hγ (schmidtRank_le_card_left γ)

end Predicate

/-! ### Deterministic referees and arbitrary density matrices -/

section State

variable {ιA ιB ρA ρB σA σB Q : Type*} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype σA] [Fintype σB] [Fintype Q] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA]
  [DecidableEq ρB] [DecidableEq Q]

/-- **Exact localization with a density matrix of Schmidt number at most `|Q|`** (`NLQC`'s
`IsStateExact`, deterministic referee) gives exact localization, on every input, with a pure unit
resource on `Q × Q`, the same outcome sets and the same referee. -/
theorem exists_pure_of_isStateExact {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)}
    {S : Matrix (ρA × ρB) (ρA × ρB) ℂ} (hS : MixedResource.HasSchmidtNumberLE S (Fintype.card Q))
    {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1) (h : L.IsStateExact S M) :
    ∃ (γ : Q × Q → ℂ) (L' : FiniteLocalizationScheme ιA ιB Q Q σA σB (ιA × ιB)),
      IsUnitVector γ ∧ L'.report = L.report ∧ LocalizesPOVM L' γ (pvmProj M) := by
  obtain ⟨γ, hγ, hr, hL⟩ := exists_localizesPOVM_of_isStateExact hS hM h
  exact hL.compress hγ hr hr

/-- The same from basis success score one alone (`NLQC`'s `stateSuccessScore`). -/
theorem exists_pure_of_stateSuccessScore {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)}
    {S : Matrix (ρA × ρB) (ρA × ρB) ℂ} (hS : MixedResource.HasSchmidtNumberLE S (Fintype.card Q))
    {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1) (hs : L.stateSuccessScore S M = 1) :
    ∃ (γ : Q × Q → ℂ) (L' : FiniteLocalizationScheme ιA ιB Q Q σA σB (ιA × ιB)),
      IsUnitVector γ ∧ L'.report = L.report ∧ LocalizesPOVM L' γ (pvmProj M) := by
  obtain ⟨γ, hγ, hr, hL⟩ := exists_localizesPOVM_of_stateSuccessScore hS hM hs
  exact hL.compress hγ hr hr

end State

/-! ### The converse of Theorem 2 for Schmidt number at most `d` -/

section TheoremTwo

variable {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

/-- A basis of `Q × Q` matrices localizable with Schmidt number at most `|Q|` is localizable by a
pure `Q × Q` resource. -/
theorem exists_pure_of_schmidtNumber {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q))
    (h : IsLocalizableWithSchmidtNumber (fun k => pureState (matVec (M k))) (Fintype.card Q)) :
    ∃ γ : Q × Q → ℂ, IsUnitVector γ ∧ IsLocalizableStochastic γ fun k => pureState (matVec (M k)) :=
  (isLocalizableWithSchmidtNumber_iff (μ := fun k => matVec (M k)) horth
    (sum_pureState_eq_one_of_orthonormal horth hcard) Q).mp h

/-- **Theorem 2's converse with mixed resources, maximal entanglement.** An orthonormal basis
`{M_k}` of `ℂ^{Q × Q}` with an invertible element, localizable by a mixed resource of Schmidt
number at most `d = |Q|` on arbitrary finite registers, satisfies `M_k M_k† = I/d`. -/
theorem maxEntangled_of_schmidtNumber {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {k₀ : Z} (hk₀ : (M k₀).det ≠ 0)
    (h : IsLocalizableWithSchmidtNumber (fun k => pureState (matVec (M k))) (Fintype.card Q))
    (k : Z) : M k * (M k)ᴴ = ((Fintype.card Q : ℂ)⁻¹) • 1 := by
  obtain ⟨γ, hγ, hloc⟩ := exists_pure_of_schmidtNumber horth hcard h
  exact maxEntangled_of_localizable horth hcard hk₀ hγ hloc k

/-- **Theorem 2's converse with mixed resources, triple products.** Under the same hypotheses
every `M_k` is invertible and `M_i M_j⁻¹ M_k ∈ ℂ M_l`. -/
theorem tripleProduct_of_schmidtNumber {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {k₀ : Z} (hk₀ : (M k₀).det ≠ 0)
    (h : IsLocalizableWithSchmidtNumber (fun k => pureState (matVec (M k))) (Fintype.card Q)) :
    (∀ k, (M k).det ≠ 0) ∧ ∀ i j k, ∃ l, ∃ c : ℂ, M i * (M j)⁻¹ * M k = c • M l := by
  obtain ⟨γ, hγ, hloc⟩ := exists_pure_of_schmidtNumber horth hcard h
  exact tripleProduct_of_localizable horth hk₀ hγ hloc

/-- **Theorem 2's converse for `NLQC`'s exactness with a density matrix.** If a finite scheme
with a deterministic referee localizes the basis of the unitary `B` on `ℂ^Q ⊗ ℂ^Q` exactly
(`IsStateExact`) with a density matrix of Schmidt number at most `|Q|` on arbitrary finite
registers, and one basis vector has full Schmidt rank, then every basis vector is maximally
entangled. -/
theorem maxEntangled_of_isStateExact {ρA ρB σA σB : Type} [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq ρA] [DecidableEq ρB]
    {L : FiniteLocalizationScheme Q Q ρA ρB σA σB (Q × Q)} {S : Matrix (ρA × ρB) (ρA × ρB) ℂ}
    (hS : MixedResource.HasSchmidtNumberLE S (Fintype.card Q)) {B : Matrix (Q × Q) (Q × Q) ℂ}
    (hB : Bᴴ * B = 1) {k₀ : Q × Q} (hk₀ : (matOf (pvmColumn B k₀)).det ≠ 0)
    (h : L.IsStateExact S B) (k : Q × Q) :
    matOf (pvmColumn B k) * (matOf (pvmColumn B k))ᴴ = ((Fintype.card Q : ℂ)⁻¹) • 1 := by
  obtain ⟨γ, L', hγ, -, hL⟩ := exists_pure_of_isStateExact (Q := Q) hS hB h
  exact maxEntangled_of_localizable (M := fun k => matOf (pvmColumn B k))
    (orthonormal_pvmColumn hB) rfl hk₀ hγ (IsLocalizable.stochastic ⟨σA, σB, _, _, L', hL⟩) k

end TheoremTwo

end NLQC.Core
