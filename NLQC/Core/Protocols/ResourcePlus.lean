module

public import NLQC.Core.Protocols.ResourceCopies

@[expose] public section

/-!
# Copies of a resource plus additional states

`ResourcePlus η' η n φ m`: the pure resource `η'` is `η^{⊗ n} ⊗ φ^{⊗ m}` up to relabelling each
party's register. With `φ` a Bell pair this counts the `β` additional resource qubits of
`def:reduction` in arXiv:2505.23893v3 (`m` Bell pairs are `2m` qubits).

* `ResourcePlus.self`, `.extra`, `.unit`, `.congr`, `.prod`: one copy, one additional state,
  nothing, relabelling, products (copies and additional states add).
* `ResourcePlus.of_copies`, `ResourcePlus.toCopies`: the case `m = 0` is `ResourceCopies`.
* `IsResourceReductionPlus F G α β err`: `def:reduction` with `β` additional states; tasks are
  predicates `F R_A R_B η n m ε` ("`n` copies of `η` and `m` additional states implement `F`
  with error `ε`"); `IsResourceReductionPlus.trans`.
-/

namespace NLQC.Core

open Filter Topology

/-- The concatenation `(Fin n → R) × (Fin m → R) ≃ (Fin (n + m) → R)`. -/
def finAppendEquiv (R : Type) (n m : ℕ) : (Fin n → R) × (Fin m → R) ≃ (Fin (n + m) → R) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) R).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl R))

theorem prod_finAppendEquiv {RA RB : Type} (η : RA × RB → ℂ) {n m : ℕ} (u : Fin n → RA)
    (v : Fin m → RA) (u' : Fin n → RB) (v' : Fin m → RB) :
    ∏ i, η (finAppendEquiv RA n m (u, v) i, finAppendEquiv RB n m (u', v') i) =
      (∏ i, η (u i, u' i)) * ∏ j, η (v j, v' j) := by
  rw [Fin.prod_univ_add]
  simp [finAppendEquiv, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

/-- **`η'` is `n` copies of `η` and `m` copies of `φ`** (up to relabelling). -/
def ResourcePlus {RA RB SA SB RA' RB' : Type} (η' : RA' × RB' → ℂ) (η : RA × RB → ℂ) (n : ℕ)
    (φ : SA × SB → ℂ) (m : ℕ) : Prop :=
  ∃ eA : RA' ≃ (Fin n → RA) × (Fin m → SA), ∃ eB : RB' ≃ (Fin n → RB) × (Fin m → SB),
    ∀ r, η' r = (∏ i, η ((eA r.1).1 i, (eB r.2).1 i)) * ∏ j, φ ((eA r.1).2 j, (eB r.2).2 j)

namespace ResourcePlus

variable {RA RB SA SB RA' RB' RA'' RB'' : Type} {η : RA × RB → ℂ} {φ : SA × SB → ℂ}

theorem of_copies {η' : RA' × RB' → ℂ} {n : ℕ} (h : ResourceCopies η' η n) :
    ResourcePlus η' η n φ 0 := by
  obtain ⟨eA, eB, hη⟩ := h
  refine ⟨eA.trans (Equiv.prodUnique _ _).symm, eB.trans (Equiv.prodUnique _ _).symm,
    fun r => ?_⟩
  simp [hη]

theorem toCopies {η' : RA' × RB' → ℂ} {n : ℕ} (h : ResourcePlus η' η n φ 0) :
    ResourceCopies η' η n := by
  obtain ⟨eA, eB, hη⟩ := h
  refine ⟨eA.trans (Equiv.prodUnique _ _), eB.trans (Equiv.prodUnique _ _), fun r => ?_⟩
  simp [hη]

theorem self : ResourcePlus η η 1 φ 0 := of_copies (ResourceCopies.self η)

/-- One additional state. -/
theorem extra : ResourcePlus φ η 0 φ 1 := by
  refine ⟨(Equiv.funUnique (Fin 1) SA).symm.trans (Equiv.uniqueProd _ _).symm,
    (Equiv.funUnique (Fin 1) SB).symm.trans (Equiv.uniqueProd _ _).symm, fun r => ?_⟩
  simp

theorem unit : ResourcePlus (fun _ : Unit × Unit => (1 : ℂ)) η 0 φ 0 :=
  of_copies (ResourceCopies.unit η)

theorem congr {η' : RA' × RB' → ℂ} {n m : ℕ} (h : ResourcePlus η' η n φ m)
    {η'' : RA'' × RB'' → ℂ} (fA : RA'' ≃ RA') (fB : RB'' ≃ RB')
    (he : ∀ r, η'' r = η' (fA r.1, fB r.2)) : ResourcePlus η'' η n φ m := by
  obtain ⟨eA, eB, hη⟩ := h
  exact ⟨fA.trans eA, fB.trans eB, fun r => by rw [he, hη]; rfl⟩

/-- **Products add copies and additional states.** -/
theorem prod {η₁ : RA' × RB' → ℂ} {η₂ : RA'' × RB'' → ℂ} {n m n' m' : ℕ}
    (h₁ : ResourcePlus η₁ η n φ m) (h₂ : ResourcePlus η₂ η n' φ m') :
    ResourcePlus (fun r : (RA' × RA'') × (RB' × RB'') => η₁ (r.1.1, r.2.1) * η₂ (r.1.2, r.2.2))
      η (n + n') φ (m + m') := by
  obtain ⟨eA, eB, hη⟩ := h₁
  obtain ⟨fA, fB, hη'⟩ := h₂
  let gA : RA' × RA'' ≃ (Fin (n + n') → RA) × (Fin (m + m') → SA) :=
    (eA.prodCongr fA).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      ((finAppendEquiv RA n n').prodCongr (finAppendEquiv SA m m')))
  let gB : RB' × RB'' ≃ (Fin (n + n') → RB) × (Fin (m + m') → SB) :=
    (eB.prodCongr fB).trans ((Equiv.prodProdProdComm _ _ _ _).trans
      ((finAppendEquiv RB n n').prodCongr (finAppendEquiv SB m m')))
  refine ⟨gA, gB, fun r => ?_⟩
  show η₁ (r.1.1, r.2.1) * η₂ (r.1.2, r.2.2) = _
  simp only [gA, gB, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.prodProdProdComm_apply, prod_finAppendEquiv, hη, hη', Prod.map_fst, Prod.map_snd]
  ring

end ResourcePlus

/-- **A resource-state reduction with additional states** (`def:reduction` of arXiv:2505.23893v3
with `β ≠ 0`): whenever `n` copies of `η` and `m` additional states implement `F` with error `ε`,
then `α n` copies of `η` and `α m + β` additional states implement `G` with error `err ε`, and
`err ε → 0` as `ε → 0`. -/
def IsResourceReductionPlus (F G : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℕ → ℝ → Prop)
    (α β : ℕ) (err : ℝ → ℝ) : Prop :=
  (∀ (RA RB : Type) (η : RA × RB → ℂ) (n m : ℕ) (ε : ℝ), 0 ≤ ε → F RA RB η n m ε →
    G RA RB η (α * n) (α * m + β) (err ε)) ∧ (∀ ε, 0 ≤ ε → 0 ≤ err ε) ∧
    Tendsto err (𝓝 0) (𝓝 0)

/-- **Reductions with additional states compose.** -/
theorem IsResourceReductionPlus.trans
    {F G H : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℕ → ℝ → Prop} {α β α' β' : ℕ}
    {e e' : ℝ → ℝ} (h : IsResourceReductionPlus F G α β e)
    (h' : IsResourceReductionPlus G H α' β' e') :
    IsResourceReductionPlus F H (α' * α) (α' * β + β') (e' ∘ e) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨fun RA RB η n m ε hε hF => ?_, fun ε hε => h2' _ (h2 ε hε), h3'.comp h3⟩
  have := h1' RA RB η (α * n) (α * m + β) (e ε) (h2 ε hε) (h1 RA RB η n m ε hε hF)
  rw [show α' * α * n = α' * (α * n) by ring,
    show α' * α * m + (α' * β + β') = α' * (α * m + β) + β' by ring]
  exact this

end NLQC.Core
