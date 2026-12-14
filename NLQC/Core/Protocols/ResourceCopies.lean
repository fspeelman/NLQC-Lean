module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

/-!
# Copies of a resource state

`ResourceCopies η' η n`: the pure resource `η'` on `R_A' ⊗ R_B'` is `n` copies of `η`, up to
relabelling each party's register: `η' = η^{⊗ n}`. This is how the resource-state reductions of
arXiv:2505.23893v3 (`def:reduction`) count copies.

* `ResourceCopies.self`: one copy; `ResourceCopies.congr`: relabelling;
  `ResourceCopies.prod`: products add copies; `ResourceCopies.unit`: the trivial resource is
  zero copies.
-/

namespace NLQC.Core

/-- **`η'` is `n` copies of `η`** (up to relabelling the registers of each party). -/
def ResourceCopies {RA RB RA' RB' : Type} (η' : RA' × RB' → ℂ) (η : RA × RB → ℂ) (n : ℕ) :
    Prop :=
  ∃ eA : RA' ≃ (Fin n → RA), ∃ eB : RB' ≃ (Fin n → RB),
    ∀ r, η' r = ∏ i, η ((eA r.1) i, (eB r.2) i)

namespace ResourceCopies

variable {RA RB RA' RB' RA'' RB'' : Type}

theorem self (η : RA × RB → ℂ) : ResourceCopies η η 1 :=
  ⟨(Equiv.funUnique (Fin 1) RA).symm, (Equiv.funUnique (Fin 1) RB).symm, fun r => by simp⟩

theorem congr {η : RA × RB → ℂ} {η' : RA' × RB' → ℂ} {n : ℕ} (h : ResourceCopies η' η n)
    {η'' : RA'' × RB'' → ℂ} (fA : RA'' ≃ RA') (fB : RB'' ≃ RB')
    (he : ∀ r, η'' r = η' (fA r.1, fB r.2)) : ResourceCopies η'' η n := by
  obtain ⟨eA, eB, hη⟩ := h
  exact ⟨fA.trans eA, fB.trans eB, fun r => by rw [he, hη]; rfl⟩

theorem unit (η : RA × RB → ℂ) : ResourceCopies (fun _ : Unit × Unit => (1 : ℂ)) η 0 :=
  ⟨Equiv.ofUnique _ _, Equiv.ofUnique _ _, fun _ => by simp⟩

/-- **Products add copies.** -/
theorem prod {η : RA × RB → ℂ} {η₁ : RA' × RB' → ℂ} {η₂ : RA'' × RB'' → ℂ} {n m : ℕ}
    (h₁ : ResourceCopies η₁ η n) (h₂ : ResourceCopies η₂ η m) :
    ResourceCopies (fun r : (RA' × RA'') × (RB' × RB'') => η₁ (r.1.1, r.2.1) * η₂ (r.1.2, r.2.2))
      η (n + m) := by
  obtain ⟨eA, eB, hη⟩ := h₁
  obtain ⟨fA, fB, hη'⟩ := h₂
  let gA : RA' × RA'' ≃ (Fin (n + m) → RA) := (eA.prodCongr fA).trans
    ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) RA).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl RA)))
  let gB : RB' × RB'' ≃ (Fin (n + m) → RB) := (eB.prodCongr fB).trans
    ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) RB).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl RB)))
  refine ⟨gA, gB, fun r => ?_⟩
  show η₁ (r.1.1, r.2.1) * η₂ (r.1.2, r.2.2) = _
  rw [hη, hη', Fin.prod_univ_add]
  simp [gA, gB, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

end ResourceCopies

/-- **A resource-state reduction** (`def:reduction` of arXiv:2505.23893v3): whenever a resource
`η` (taken `n` times) implements the task `F` with error `ε`, then `α n` copies of `η` implement
`G` with error `err ε`, and `err ε → 0` as `ε → 0`. The tasks are predicates
`F R_A R_B η n ε` ("`n` copies of `η` implement `F` with error `ε`"); no additional resource
qubits are used (`β = 0`). -/
def IsResourceReduction (F G : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℝ → Prop) (α : ℕ)
    (err : ℝ → ℝ) : Prop :=
  (∀ (RA RB : Type) (η : RA × RB → ℂ) (n : ℕ) (ε : ℝ), 0 ≤ ε → F RA RB η n ε →
    G RA RB η (α * n) (err ε)) ∧ (∀ ε, 0 ≤ ε → 0 ≤ err ε) ∧
    Filter.Tendsto err (nhds 0) (nhds 0)

/-- **Reductions compose**: copies multiply, error functions compose. -/
theorem IsResourceReduction.trans {F G H : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℝ → Prop}
    {α β : ℕ} {e e' : ℝ → ℝ} (h : IsResourceReduction F G α e)
    (h' : IsResourceReduction G H β e') : IsResourceReduction F H (β * α) (e' ∘ e) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨fun RA RB η n ε hε hF => ?_, fun ε hε => h2' _ (h2 ε hε), h3'.comp h3⟩
  rw [mul_assoc]
  exact h1' RA RB η (α * n) (e ε) (h2 ε hε) (h1 RA RB η n ε hε hF)

end NLQC.Core
