module

public import NLQC.Core.Localization.RankOneLocalization
public import NLQC.Core.Protocols.ControlledDilation

@[expose] public section

/-!
# The shared measurement-localization interface
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Reference systems -/

section Reference

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- A linear map on matrices is determined by its amplification with a trivial reference. -/
theorem eq_of_amplify_unit_eq {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (h : amplify Φ Unit = amplify Ψ Unit) : Φ = Ψ := by
  ext Y k l
  have := congrArg (fun T => T (Matrix.of fun p q : ι × Unit => Y p.1 q.1) (k, ()) (l, ())) h
  simpa only [amplify_apply_block, of_apply] using this

variable {ιA ιB ρA ρB σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [Fintype δ]
  [DecidableEq δ]

omit [Fintype δ] in
/-- **Reference systems.** A scheme localizes `E` iff its destructive measurement channel
equals that of `E` after tensoring with the identity of every finite reference system. -/
theorem localizesPOVM_iff_amplify (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    LocalizesPOVM L γ E ↔ ∀ (R : Type) [Fintype R] [DecidableEq R],
      amplify (measChannel (localizationEffect L γ)) R = amplify (measChannel E) R := by
  constructor
  · intro h R _ _
    rw [h.measChannel_eq]
  · intro h
    rw [localizesPOVM_iff]
    exact measChannel_injective (eq_of_amplify_unit_eq (h Unit))

end Reference

/-! ### Resource budgets -/

section Budget

variable {ιA ιB Z : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  [Fintype Z] [DecidableEq Z]

/-- `E` is localizable by some unit resource of Schmidt rank at most `r`. -/
def IsLocalizableWithSchmidtRank (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) (r : ℕ) : Prop :=
  ∃ (ρA ρB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (γ : ρA × ρB → ℂ), IsUnitVector γ ∧ schmidtRank γ ≤ r ∧ IsLocalizable γ E

/-- `E` is localizable by the maximally entangled state of rank `N` (`N = 2ⁿ`: `n` Bell
pairs). -/
def IsLocalizableWithMaxEnt (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) (N : ℕ) : Prop :=
  ∃ (ρ : Type) (_ : Fintype ρ) (_ : DecidableEq ρ) (_ : Nonempty ρ), Fintype.card ρ = N ∧
    IsLocalizable (maxEntangled ρ) E

omit [Fintype Z] in
theorem IsLocalizableWithMaxEnt.schmidtRank {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ} {N : ℕ}
    (h : IsLocalizableWithMaxEnt E N) : IsLocalizableWithSchmidtRank E N := by
  obtain ⟨ρ, _, _, _, hN, hE⟩ := h
  exact ⟨ρ, ρ, _, _, _, _, maxEntangled ρ, isUnitVector_maxEntangled',
    hN ▸ schmidtRank_le_card_left _, hE⟩

omit [Fintype Z] in
theorem IsLocalizableWithSchmidtRank.mono {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ} {r r' : ℕ}
    (h : IsLocalizableWithSchmidtRank E r) (hr : r ≤ r') : IsLocalizableWithSchmidtRank E r' := by
  obtain ⟨ρA, ρB, _, _, _, _, γ, hγ, hrank, hE⟩ := h
  exact ⟨ρA, ρB, _, _, _, _, γ, hγ, hrank.trans hr, hE⟩

end Budget

/-! ### Party swap -/

section Swap

variable {ιA ιB ρA ρB σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- The scheme with the two laboratories exchanged. -/
def swapScheme (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) :
    FiniteLocalizationScheme ιB ιA ρB ρA σB σA δ where
  povmA := L.povmB
  povmB := L.povmA
  report y x := L.report x y

theorem pairEffect_apply (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (x : σA) (y : σB) (q q' : ιA × ιB) :
    pairEffect L γ x y q q' = ∑ r, ∑ s, ∑ r', ∑ s', star (γ (r, s)) *
      (L.povmA.effect x (q.1, r) (q'.1, r') * L.povmB.effect y (q.2, s) (q'.2, s')) *
        γ (r', s') := by
  rw [pairEffect, Matrix.mul_assoc, insertResource_conjTranspose_mul_apply]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_insertResource_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [kronecker_apply]
  ring

theorem pairEffect_swap (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (x : σA) (y : σB) :
    pairEffect (swapScheme L) (fun q => γ (q.2, q.1)) y x =
      (pairEffect L γ x y).submatrix Prod.swap Prod.swap := by
  ext q q'
  rw [submatrix_apply, pairEffect_apply, pairEffect_apply]
  simp only [swapScheme, Prod.fst_swap, Prod.snd_swap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- **Party swap.** Exchanging the laboratories localizes the swapped POVM
`E_k ∘ (swap, swap)` with the swapped resource. -/
theorem LocalizesPOVM.swap [DecidableEq δ] {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ}
    {γ : ρA × ρB → ℂ} {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E) :
    LocalizesPOVM (swapScheme L) (fun q => γ (q.2, q.1))
      fun k => (E k).submatrix Prod.swap Prod.swap := by
  rw [localizesPOVM_iff] at h ⊢
  funext k
  rw [← h]
  simp only [localizationEffect_eq_sum_pairEffect, pairEffect_swap]
  ext q q'
  simp only [Matrix.sum_apply, submatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (if L.report x y = k then (pairEffect L γ x y).submatrix Prod.swap Prod.swap
    else (0 : Matrix (ιB × ιA) (ιB × ιA) ℂ)) q q' = _
  split_ifs <;> simp

end Swap

/-! ### Product bases -/

section Product

variable {ιA ιB KA KB : Type*} [Fintype ιA] [Fintype ιB] [Fintype KA] [Fintype KB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq KA] [DecidableEq KB]

/-- A vector on `ι` as a vector on `ι × Unit`. -/
def unitPad {ι : Type*} (v : ι → ℂ) : ι × Unit → ℂ := fun p => v p.1

omit [Fintype ιA] [DecidableEq KA] in
theorem sum_pureState_unitPad {a : KA → ιA → ℂ} (ha : ∑ k, pureState (a k) = 1) :
    ∑ k, pureState (unitPad (a k)) = 1 := by
  ext p q
  have h := congrFun (congrFun ha p.1) q.1
  simp only [Matrix.sum_apply, pureState, vecMulVec_apply, Pi.star_apply, unitPad,
    Matrix.one_apply] at h ⊢
  rw [h]
  have : p = q ↔ p.1 = q.1 := ⟨fun h => h ▸ rfl, fun h => Prod.ext h (Subsingleton.elim _ _)⟩
  simp only [this]

/-- **Product bases** `{a_k ⊗ b_l}` (orthonormal complete bases `a`, `b`) are localized
without entanglement: each party measures its own basis, with the trivial resource. -/
theorem productBasis_localizes {a : KA → ιA → ℂ} {b : KB → ιB → ℂ}
    (ha : ∑ k, pureState (a k) = 1) (hb : ∑ l, pureState (b l) = 1)
    (ha' : ∀ k k', ∑ i, star (a k i) * a k' i = if k = k' then 1 else 0)
    (hb' : ∀ l l', ∑ j, star (b l j) * b l' j = if l = l' then 1 else 0) :
    LocalizesPOVM (rankOneScheme (fun k => unitPad (a k)) (sum_pureState_unitPad ha)
      (fun l => unitPad (b l)) (sum_pureState_unitPad hb) fun k l => (k, l))
      (fun _ : Unit × Unit => (1 : ℂ)) fun kl => pureState fun p => a kl.1 p.1 * b kl.2 p.2 := by
  refine rankOneScheme_localizes _ _ _ _ _ ?_ ?_ fun k l => ⟨1, ?_⟩
  · simp [IsUnitVector]
  · intro c c'
    rw [Fintype.sum_prod_type]
    have h : ∀ i j, star (a c.1 i * b c.2 j) * (a c'.1 i * b c'.2 j) =
        (star (a c.1 i) * a c'.1 i) * (star (b c.2 j) * b c'.2 j) := fun i j => by
      rw [star_mul']; ring
    simp only [h, ← Finset.mul_sum, ← Finset.sum_mul, hb', ha', Prod.ext_iff]
    split_ifs <;> simp_all
  · funext p
    simp [localAmplitude, unitPad]

end Product

/-! ### Relabeling the resource registers -/

section Relabel

variable {ιA ιB ρA ρB ρA' ρB' σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype ρA'] [Fintype ρB']
variable [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA']
  [DecidableEq ρB']

/-- A POVM transported along a relabeling `e : ι' ≃ ι` of its system. -/
def reindexPOVM {ι ι' σ : Type*} [Fintype ι] [Fintype ι'] [Fintype σ] [DecidableEq ι]
    [DecidableEq ι'] (e : ι' ≃ ι) (P : FinitePOVM ι σ) : FinitePOVM ι' σ where
  effect x := (P.effect x).submatrix e e
  positive x := (P.positive x).submatrix e
  normalized := by rw [← submatrix_sum, P.normalized, submatrix_one_equiv]

/-- The scheme on relabeled resource registers `ρA' ≃ ρA`, `ρB' ≃ ρB`. -/
def relabelScheme (eA : ρA' ≃ ρA) (eB : ρB' ≃ ρB)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) :
    FiniteLocalizationScheme ιA ιB ρA' ρB' σA σB δ where
  povmA := reindexPOVM ((Equiv.refl ιA).prodCongr eA) L.povmA
  povmB := reindexPOVM ((Equiv.refl ιB).prodCongr eB) L.povmB
  report := L.report

theorem pairEffect_relabelScheme (eA : ρA' ≃ ρA) (eB : ρB' ≃ ρB)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA × ρB → ℂ) (x : σA) (y : σB) :
    pairEffect (relabelScheme eA eB L) (fun q => γ (eA q.1, eB q.2)) x y = pairEffect L γ x y := by
  ext q q'
  rw [pairEffect_apply, pairEffect_apply]
  simp only [relabelScheme, reindexPOVM, submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  rw [← Equiv.sum_comp eA]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp eB]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp eA]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Equiv.sum_comp eB]

/-- Localization is invariant under relabeling the resource registers. -/
theorem LocalizesPOVM.relabel [DecidableEq δ] {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ}
    {γ : ρA × ρB → ℂ} {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E)
    (eA : ρA' ≃ ρA) (eB : ρB' ≃ ρB) :
    LocalizesPOVM (relabelScheme eA eB L) (fun q => γ (eA q.1, eB q.2)) E := by
  rw [localizesPOVM_iff] at h ⊢
  rw [← h]
  funext k
  simp only [localizationEffect_eq_sum_pairEffect, pairEffect_relabelScheme]
  rfl

end Relabel

section MaxEntCongr

variable {ιA ιB Z ρ ρ' : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  [Fintype Z] [DecidableEq Z] [Fintype ρ] [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ']

omit [Fintype Z] in
/-- The maximally entangled resource is determined up to local relabeling by its rank. -/
theorem IsLocalizable.maxEntangled_congr {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ} (e : ρ' ≃ ρ)
    (h : IsLocalizable (maxEntangled ρ) E) : IsLocalizable (maxEntangled ρ') E := by
  obtain ⟨σA, σB, _, _, L, hL⟩ := h
  have hγ : (fun q : ρ' × ρ' => maxEntangled ρ (e q.1, e q.2)) = maxEntangled ρ' := by
    funext q
    simp only [maxEntangled, e.injective.eq_iff, invSqrtCard, Fintype.card_congr e]
  exact ⟨σA, σB, _, _, _, hγ ▸ hL.relabel e e⟩

end MaxEntCongr

/-! ### Local unitaries and LU-equivalence -/

section LocalUnitary

variable {ιA ιB ρA ρB σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- A POVM conjugated by a unitary. -/
def conjPOVM {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ unitaryGroup ι ℂ) (P : FinitePOVM ι σ) : FinitePOVM ι σ where
  effect x := Uᴴ * P.effect x * U
  positive x := (P.positive x).conjTranspose_mul_mul_same U
  normalized := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, P.normalized, Matrix.mul_one,
      ← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU

/-- The scheme whose parties first apply the local unitaries `u_A`, `u_B` to their data. -/
def localUnitaryScheme (uA : Matrix ιA ιA ℂ) (uB : Matrix ιB ιB ℂ) (huA : uA ∈ unitaryGroup ιA ℂ)
    (huB : uB ∈ unitaryGroup ιB ℂ) (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) :
    FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ where
  povmA := conjPOVM (uA ⊗ₖ (1 : Matrix ρA ρA ℂ))
    (kronecker_mem_unitaryGroup huA (Submonoid.one_mem _)) L.povmA
  povmB := conjPOVM (uB ⊗ₖ (1 : Matrix ρB ρB ℂ))
    (kronecker_mem_unitaryGroup huB (Submonoid.one_mem _)) L.povmB
  report := L.report

/-- The resource insertion intertwines local unitaries on the data. -/
theorem insertResource_mul_kronecker (γ : ρA × ρB → ℂ) (uA : Matrix ιA ιA ℂ)
    (uB : Matrix ιB ιB ℂ) :
    insertResource ιA ιB γ * (uA ⊗ₖ uB) =
      ((uA ⊗ₖ (1 : Matrix ρA ρA ℂ)) ⊗ₖ (uB ⊗ₖ (1 : Matrix ρB ρB ℂ))) * insertResource ιA ιB γ := by
  ext p q
  rw [mul_insertResource_apply]
  simp only [Matrix.mul_apply, insertResource_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p.1.1 (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  rw [Finset.sum_eq_single p.2.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_eq_single p.1.2 (fun r _ hr => by
    rw [Finset.sum_eq_zero]; intro s _; simp [Ne.symm hr]) (by simp)]
  rw [Finset.sum_eq_single p.2.2 (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
  simp only [ite_true, mul_one, one_mul]
  ring

theorem pairEffect_localUnitaryScheme (uA : Matrix ιA ιA ℂ) (uB : Matrix ιB ιB ℂ)
    (huA : uA ∈ unitaryGroup ιA ℂ) (huB : uB ∈ unitaryGroup ιB ℂ)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA × ρB → ℂ) (x : σA) (y : σB) :
    pairEffect (localUnitaryScheme uA uB huA huB L) γ x y =
      (uA ⊗ₖ uB)ᴴ * pairEffect L γ x y * (uA ⊗ₖ uB) := by
  have hJ := insertResource_mul_kronecker γ uA uB
  simp only [pairEffect, localUnitaryScheme, conjPOVM]
  rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker]
  set V := (uA ⊗ₖ (1 : Matrix ρA ρA ℂ)) ⊗ₖ (uB ⊗ₖ (1 : Matrix ρB ρB ℂ))
  have e1 : (insertResource ιA ιB γ)ᴴ * Vᴴ = (uA ⊗ₖ uB)ᴴ * (insertResource ιA ιB γ)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hJ]
  simp only [Matrix.mul_assoc]
  rw [← hJ, ← Matrix.mul_assoc (insertResource ιA ιB γ)ᴴ, e1]
  simp only [Matrix.mul_assoc]

/-- **Local unitaries.** Applying `u_A`, `u_B` before the local measurements localizes the
conjugated POVM `(u_A ⊗ u_B)† E_k (u_A ⊗ u_B)`. -/
theorem LocalizesPOVM.localUnitary [DecidableEq δ]
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ}
    {γ : ρA × ρB → ℂ} {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E)
    {uA : Matrix ιA ιA ℂ} {uB : Matrix ιB ιB ℂ} (huA : uA ∈ unitaryGroup ιA ℂ)
    (huB : uB ∈ unitaryGroup ιB ℂ) :
    LocalizesPOVM (localUnitaryScheme uA uB huA huB L) γ
      fun k => (uA ⊗ₖ uB)ᴴ * E k * (uA ⊗ₖ uB) := by
  rw [localizesPOVM_iff] at h ⊢
  rw [← h]
  funext k
  simp only [localizationEffect_eq_sum_pairEffect, pairEffect_localUnitaryScheme, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (if L.report x y = k then _ else _) = _
  split_ifs <;> simp

end LocalUnitary

section LUEquivalence

variable {ιA ιB Z : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  [Fintype Z] [DecidableEq Z]

/-- **LU-equivalence of rank-one PVMs** (Akibue–Miyazaki, Definition before Theorem 3): a
local unitary maps the set of projectors onto the other, up to relabeling. -/
def IsLUEquivalent (m m' : Z → ιA × ιB → ℂ) : Prop :=
  ∃ uA ∈ unitaryGroup ιA ℂ, ∃ uB ∈ unitaryGroup ιB ℂ, ∃ π : Z ≃ Z,
    ∀ c, pureState (m' c) = (uA ⊗ₖ uB) * pureState (m (π c)) * (uA ⊗ₖ uB)ᴴ

/-- Localizability is invariant under LU-equivalence. -/
theorem IsLocalizable.of_isLUEquivalent {ρA ρB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA]
    [DecidableEq ρB] {γ : ρA × ρB → ℂ} {m m' : Z → ιA × ιB → ℂ}
    (h : IsLocalizable γ fun k => pureState (m k)) (hLU : IsLUEquivalent m m') :
    IsLocalizable γ fun k => pureState (m' k) := by
  obtain ⟨σA, σB, _, _, L, hL⟩ := h
  obtain ⟨uA, huA, uB, huB, π, hπ⟩ := hLU
  have h1 := (hL.localUnitary (Unitary.star_mem huA) (Unitary.star_mem huB)).coarse π.symm
  refine ⟨σA, σB, _, _, coarseScheme (localUnitaryScheme _ _ (Unitary.star_mem huA)
    (Unitary.star_mem huB) L) π.symm, ?_⟩
  convert h1 using 1
  funext c
  rw [hπ c, Finset.sum_eq_single (π c)]
  · simp [star_eq_conjTranspose, conjTranspose_kronecker]
  · intro k _ hk
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [← h, Equiv.apply_symm_apply]) hk
  · simp

end LUEquivalence

/-! ### Mixed resources (Akibue–Miyazaki, `lem:pure`) -/

section Mixed

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]

/-- A positive semidefinite `A` whose quadratic form vanishes on `m^⊥` (`m` a unit vector) is
a multiple of `|m⟩⟨m|`. -/
theorem eq_smul_pureState_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {m : ι → ℂ}
    (hm : star m ⬝ᵥ m = 1) (h : ∀ u, star m ⬝ᵥ u = 0 → star u ⬝ᵥ (A *ᵥ u) = 0) :
    A = (star m ⬝ᵥ (A *ᵥ m)) • pureState m := by
  have hker : ∀ u, star m ⬝ᵥ u = 0 → A *ᵥ u = 0 := fun u hu =>
    (hA.dotProduct_mulVec_zero_iff).mp (h u hu)
  -- `A m` is a multiple of `m`.
  set r := star m ⬝ᵥ (A *ᵥ m)
  have hAm : A *ᵥ m = r • m := by
    set w := A *ᵥ m - r • m
    have hw : star m ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, hm, smul_eq_mul, mul_one, r, sub_self]
    have hAw := hker w hw
    have hswap : ∀ u v : ι → ℂ, star u ⬝ᵥ v = starRingEnd ℂ (star v ⬝ᵥ u) := fun u v => by
      simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h1 : star w ⬝ᵥ (A *ᵥ m) = 0 := by
      have e : star (A *ᵥ m) ⬝ᵥ w = star m ⬝ᵥ (A *ᵥ w) := by
        rw [star_mulVec, hA.isHermitian.eq, dotProduct_mulVec]
      rw [hswap, e, hAw, dotProduct_zero, map_zero]
    have hwm : star w ⬝ᵥ m = 0 := by
      rw [hswap, hw, map_zero]
    have h2 : star w ⬝ᵥ w = 0 := by
      have e : star w ⬝ᵥ w = star w ⬝ᵥ (A *ᵥ m) - r * (star w ⬝ᵥ m) := by
        change star w ⬝ᵥ (A *ᵥ m - r • m) = _
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [e, h1, hwm, mul_zero, sub_zero]
    exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h2)
  -- Compare the actions on every vector.
  have hv : ∀ v, A *ᵥ v = (r • pureState m) *ᵥ v := by
    intro v
    set c := star m ⬝ᵥ v
    have hu : star m ⬝ᵥ (v - c • m) = 0 := by
      simp only [dotProduct_sub, dotProduct_smul, hm, smul_eq_mul, mul_one, c, sub_self]
    have hsplit : v = c • m + (v - c • m) := by abel
    rw [smul_mulVec, pureState_mulVec, hsplit, mulVec_add, mulVec_smul, hAm, hker _ hu, add_zero,
      ← hsplit]
    simp only [c, smul_smul, mul_comm]
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- Coefficients of a resolution of the identity by orthonormal rank-one projectors are one. -/
theorem coeff_eq_one_of_sum_smul_pureState {m : Z → ι → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) {r : Z → ℂ}
    (hsum : ∑ k, r k • pureState (m k) = 1) (k : Z) : r k = 1 := by
  have h := congrArg (fun A => A *ᵥ m k) hsum
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, pureState_mulVec_of_orthonormal hm,
    Matrix.one_mulVec, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have hk := congrArg (fun v => ∑ p, star (m k p) * v p) h
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (r k), ← Finset.mul_sum, hm k k,
    ite_true, mul_one] at hk
  exact hk

end Mixed

section MixedScheme

variable {ιA ιB ρA ρB σA σB Z : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [Fintype Z]

omit [Fintype Z] in
theorem posSemidef_pairEffect (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    (γ : ρA × ρB → ℂ) (x : σA) (y : σB) : (pairEffect L γ x y).PosSemidef :=
  ((L.povmA.positive x).kronecker (L.povmB.positive y)).conjTranspose_mul_mul_same _

omit [Fintype Z] in
theorem posSemidef_stochasticEffect (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    {p : σA → σB → Z → ℝ} (hp0 : ∀ x y k, 0 ≤ p x y k) (γ : ρA × ρB → ℂ) (k : Z) :
    (stochasticEffect L p γ k).PosSemidef :=
  Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ =>
    (posSemidef_pairEffect L γ x y).smul (Complex.zero_le_real.mpr (hp0 x y k))

/-- The effects of Definition 1 with a mixed resource `Σ_i w_i |η_i⟩⟨η_i|`. -/
noncomputable def mixedStochasticEffect {n : ℕ} (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    (p : σA → σB → Z → ℝ) (mr : MixedResource ρA ρB n) (k : Z) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  ∑ i, (mr.weight i : ℂ) • stochasticEffect L p (mr.component i) k

/-- **Mixed resources reduce to pure ones** (Akibue–Miyazaki, `lem:pure`): if the local
POVMs and the stochastic referee localize a rank-one PVM `{|μ_k⟩⟨μ_k|}` with a mixed
resource, they localize it with every pure component of positive weight. -/
theorem localizesPOVMStochastic_of_mixed [DecidableEq Z] {n : ℕ}
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z) {p : σA → σB → Z → ℝ}
    (hp0 : ∀ x y k, 0 ≤ p x y k) (hp1 : ∀ x y, ∑ k, p x y k = 1) (mr : MixedResource ρA ρB n)
    {μ : Z → ιA × ιB → ℂ} (hμ : ∀ c c', ∑ q, star (μ c q) * μ c' q = if c = c' then 1 else 0)
    (h : ∀ k, mixedStochasticEffect L p mr k = pureState (μ k)) {i : Fin n}
    (hi : 0 < mr.weight i) :
    LocalizesPOVMStochastic L p (mr.component i) fun k => pureState (μ k) := by
  have hμ' : ∀ k, star (μ k) ⬝ᵥ μ k = 1 := fun k => by simpa [dotProduct] using hμ k k
  set A := fun j k => stochasticEffect L p (mr.component j) k
  have hA : ∀ j k, (A j k).PosSemidef := fun j k => posSemidef_stochasticEffect L hp0 _ k
  -- Each `A i k` is a multiple of `|μ_k⟩⟨μ_k|`.
  have hmult : ∀ k, A i k = (star (μ k) ⬝ᵥ (A i k *ᵥ μ k)) • pureState (μ k) := by
    intro k
    refine eq_smul_pureState_of_posSemidef (hA i k) (hμ' k) fun u hu => ?_
    have hq := congrArg (fun B => star u ⬝ᵥ (B *ᵥ u)) (h k)
    simp only [mixedStochasticEffect, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul, pureState_mulVec, hu, zero_smul, dotProduct_zero] at hq
    have hnn : ∀ j, 0 ≤ (mr.weight j * (star u ⬝ᵥ (A j k *ᵥ u)).re) := fun j =>
      mul_nonneg (mr.weight_nonneg j)
        (Complex.nonneg_iff.mp ((hA j k).dotProduct_mulVec_nonneg u)).1
    have hre : ∑ j, mr.weight j * (star u ⬝ᵥ (A j k *ᵥ u)).re = 0 := by
      have := congrArg Complex.re hq
      simpa [Complex.re_sum, Complex.mul_re] using this
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hre i (Finset.mem_univ _)
    have hre_i : (star u ⬝ᵥ (A i k *ᵥ u)).re = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hi.ne'
    exact Complex.ext hre_i (Complex.nonneg_iff.mp ((hA i k).dotProduct_mulVec_nonneg u)).2.symm
  -- The coefficients are one since the effects sum to the identity.
  have hsum : ∑ k, (star (μ k) ⬝ᵥ (A i k *ᵥ μ k)) • pureState (μ k) = 1 := by
    rw [← sum_stochasticEffect L hp1 (mr.component_unit i)]
    exact Finset.sum_congr rfl fun k _ => (hmult k).symm
  refine ⟨hp0, hp1, funext fun k => ?_⟩
  change A i k = _
  have h1 := coeff_eq_one_of_sum_smul_pureState hμ hsum k
  rw [hmult k, h1, one_smul]

end MixedScheme

end NLQC.Core
