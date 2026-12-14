module

public import NLQC.Core.Protocols.ResourcePlus
public import NLQC.Core.Protocols.ControlledDilation

@[expose] public section

/-!
# Schmidt rank of copies of a resource

* `schmidtRank_congr`: relabelling the registers does not change the Schmidt rank.
* `schmidtRank_powResource_le`: `η^{⊗ n}` has Schmidt rank at most `SR(η)^n`.
* `ResourceCopies.schmidtRank_le`, `ResourcePlus.schmidtRank_le`: for `η' ≅ η^{⊗ n} ⊗ φ^{⊗ m}`,
  `SR(η') ≤ SR(η)^n SR(φ)^m`.
-/

namespace NLQC.Core

open Matrix NLQC

variable {RA RB SA SB RA' RB' : Type} [Fintype RA] [Fintype RB] [Fintype SA] [Fintype SB]
  [Fintype RA'] [Fintype RB'] [DecidableEq RA] [DecidableEq RB] [DecidableEq SA] [DecidableEq SB]

omit [Fintype RA] [Fintype RA'] [DecidableEq RA] [DecidableEq RB] in
/-- **Relabelling the registers** preserves the Schmidt rank. -/
theorem schmidtRank_congr {η' : RA' × RB' → ℂ} {η : RA × RB → ℂ} (eA : RA' ≃ RA) (eB : RB' ≃ RB)
    (h : ∀ r, η' r = η (eA r.1, eB r.2)) : schmidtRank η' = schmidtRank η := by
  have e : resourceMatrix η' = (resourceMatrix η).submatrix eA eB := by
    ext a b
    simp [resourceMatrix, h]
  rw [schmidtRank, e, rank_submatrix, schmidtRank]

/-- `n` copies of `η`, the registers indexed by `Fin n`. -/
def powResource (η : RA × RB → ℂ) (n : ℕ) : (Fin n → RA) × (Fin n → RB) → ℂ :=
  fun r => ∏ i, η (r.1 i, r.2 i)

omit [DecidableEq RA] in
theorem schmidtRank_powResource_le (η : RA × RB → ℂ) (n : ℕ) :
    schmidtRank (powResource η n) ≤ schmidtRank η ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (schmidtRank_le_card_right _).trans (by simp)
  | succ n ih =>
    have e : schmidtRank (powResource η (n + 1)) = schmidtRank (prodResource η (powResource η n)) :=
      schmidtRank_congr (Fin.consEquiv (fun _ => RA)).symm (Fin.consEquiv (fun _ => RB)).symm
        fun r => by
          simp only [powResource, prodResource, Fin.prod_univ_succ]
          rfl
    rw [e, pow_succ, mul_comm]
    exact (schmidtRank_prodResource_le η _).trans (Nat.mul_le_mul_left _ ih)

omit [Fintype RA'] [DecidableEq RA] in
theorem ResourceCopies.schmidtRank_le {η' : RA' × RB' → ℂ} {η : RA × RB → ℂ} {n : ℕ}
    (h : ResourceCopies η' η n) :
    schmidtRank η' ≤ schmidtRank η ^ n := by
  obtain ⟨eA, eB, hη⟩ := h
  rw [schmidtRank_congr eA eB (η := powResource η n) hη]
  exact schmidtRank_powResource_le η n

omit [Fintype RA'] [DecidableEq RA] [DecidableEq SA] in
/-- **Schmidt rank of copies plus additional states**: `SR(η') ≤ SR(η)^n SR(φ)^m`. -/
theorem ResourcePlus.schmidtRank_le {η' : RA' × RB' → ℂ} {η : RA × RB → ℂ} {φ : SA × SB → ℂ}
    {n m : ℕ} (h : ResourcePlus η' η n φ m) :
    schmidtRank η' ≤ schmidtRank η ^ n * schmidtRank φ ^ m := by
  obtain ⟨eA, eB, hη⟩ := h
  rw [schmidtRank_congr (η := prodResource (powResource η n) (powResource φ m)) eA eB hη]
  exact (schmidtRank_prodResource_le _ _).trans
    (Nat.mul_le_mul (schmidtRank_powResource_le η n) (schmidtRank_powResource_le φ m))

end NLQC.Core
