module

public import NLQC.Core.Protocols.FiniteGroupProtocol
public import NLQC.Math.CharacterTables

@[expose] public section

/-!
# Controlled-Abelian-group unitaries for every finite Abelian group

Source: Yu–Griffiths–Cohen, arXiv:1109.5013v2, Sec. II (`sct2`, `eqn1`, `eqn2`, Sec. II.C).

The finite-group protocol of `NLQC.Core.FiniteGroupProtocol` needs a complete orthogonal family
of characters (`CharacterTable G K`). `addCharTable G` supplies it for **every** finite Abelian
group from Mathlib's Pontryagin duality (the characters `AddChar G ℂ`), so
`hasExactLOSCC_controlledAbelian`: `∑ᵢ Pᵢ ⊗ ρ(gᵢ)` has an exact LOSCC protocol of Schmidt rank
`|G|` for any projective resolution `(Pᵢ)`, any labels `gᵢ ∈ G` (a subset of the group when the
labels are injective, Sec. II.C) and any unitary representation `ρ` of `G`.
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The character table of a finite Abelian group: all characters `AddChar G ℂ`. -/
noncomputable def addCharTable : CharacterTable G (AddChar G ℂ) where
  χ ψ g := ψ g
  map_add ψ g h := AddChar.map_add_eq_mul ψ g h
  norm_eq_one ψ g := norm_addChar_apply ψ g
  orthogonal g h := by
    simp only [star_addChar_apply, AddChar.neg_apply]
    have key : ∀ ψ : AddChar G ℂ, ψ g * ψ (-h) = ψ (g - h) := fun ψ => by
      rw [← AddChar.map_add_eq_mul, sub_eq_add_neg]
    simp only [key, AddChar.sum_apply_eq_ite, sub_eq_zero]

variable {G}
variable {ι ιA ιB : Type} [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA]
variable [Fintype ιB] [DecidableEq ιB]

/-- **Controlled-Abelian-group unitaries are exactly LOSCC-implementable** [YGC, Sec. II]:
for a finite Abelian group `G`, a projective resolution `(Pᵢ)` on Alice's space, labels
`gᵢ ∈ G` and a unitary representation `ρ` of `G` on Bob's space, `∑ᵢ Pᵢ ⊗ ρ(gᵢ)` has an exact
LOSCC protocol with a maximally entangled resource of Schmidt rank `|G|`. -/
theorem hasExactLOSCC_controlledAbelian (P : ProjectiveResolution ι ιA) (g : ι → G)
    (R : UnitaryRep G ιB) :
    HasExactLOSCC (controlledTarget P g R) (Fintype.card G) :=
  ⟨G, G, G, AddChar G ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (groupByproductForm P g R (addCharTable G)).protocol,
    operationalChannel_groupProtocol P g R (addCharTable G),
    hasQuantumFootprint_groupProtocol P g R (addCharTable G)⟩

end NLQC.Core
