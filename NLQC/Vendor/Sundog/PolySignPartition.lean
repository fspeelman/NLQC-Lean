/-
Derived from sundogcert (https://github.com/humiliati/sundogcert) at commit
c5c8d2b21cc118a2f1be1138b9800a991b57e084, licensed under Apache-2.0
(see NLQC/Vendor/Sundog/LICENSE).
Modified for NLQC: omitted the tameness corollary and adapted imports,
module visibility and comments for Lean compatibility.
See NLQC/Vendor/Sundog/README.md.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Sundog.TarskiQE

open Polynomial

/-! ### The IVT core -/

/-- **Sign constancy off roots**: a polynomial with no root on an open interval has constant
strict sign there. -/
theorem poly_sign_constant (p : ℝ[X]) {a b : ℝ}
    (hfree : ∀ x ∈ Set.Ioo a b, ¬ p.IsRoot x) :
    (∀ x ∈ Set.Ioo a b, 0 < p.eval x) ∨ (∀ x ∈ Set.Ioo a b, p.eval x < 0) := by
  by_cases hall : ∀ x ∈ Set.Ioo a b, 0 < p.eval x
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨x₀, hx₀I, hx₀⟩ := hall
    have hx₀neg : p.eval x₀ < 0 :=
      lt_of_le_of_ne hx₀ (fun h => hfree x₀ hx₀I h)
    refine Or.inr fun y hyI => ?_
    by_contra hy
    have hypos : 0 < p.eval y :=
      lt_of_le_of_ne (not_lt.mp hy) (fun h => hfree y hyI h.symm)
    rcases lt_trichotomy x₀ y with hlt | rfl | hgt
    · obtain ⟨c, hcI, hc⟩ := intermediate_value_Ioo hlt.le
        (p.continuous.continuousOn) (Set.mem_Ioo.mpr ⟨hx₀neg, hypos⟩)
      exact hfree c ⟨lt_trans hx₀I.1 hcI.1, lt_trans hcI.2 hyI.2⟩ hc
    · exact absurd hypos (not_lt.mpr hx₀neg.le)
    · obtain ⟨c, hcI, hc⟩ := intermediate_value_Ioo' hgt.le
        (p.continuous.continuousOn) (Set.mem_Ioo.mpr ⟨hx₀neg, hypos⟩)
      exact hfree c ⟨lt_trans hyI.1 hcI.1, lt_trans hcI.2 hx₀I.2⟩ hc

/-! ### The family cut set -/

/-- The roots of a finite family of nonzero polynomials form a finite set. -/
theorem finite_familyRoots {F : List ℝ[X]} (hF : ∀ p ∈ F, p ≠ 0) :
    {x : ℝ | ∃ p ∈ F, p.IsRoot x}.Finite := by
  have he : {x : ℝ | ∃ p ∈ F, p.IsRoot x} = ⋃ p ∈ F, {x : ℝ | p.IsRoot x} := by
    ext x
    simp
  rw [he]
  exact Set.Finite.biUnion F.finite_toSet
    (fun p hp => Polynomial.finite_setOfPred_isRoot (hF p hp))

/-! ### The sign partition -/

/-- **The univariate sign partition.** One finite cut set for the whole family, off
which each member keeps a constant strict sign on every cut-avoiding interval. -/
theorem family_sign_partition (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ C : Finset ℝ, ∀ a b : ℝ, a < b → (∀ s ∈ C, s ∉ Set.Ioo a b) →
      ∀ p ∈ F, (∀ x ∈ Set.Ioo a b, 0 < p.eval x) ∨
        (∀ x ∈ Set.Ioo a b, p.eval x < 0) := by
  refine ⟨(finite_familyRoots hF).toFinset, ?_⟩
  intro a b hab havoid p hp
  apply poly_sign_constant p
  intro x hx hroot
  exact havoid x ((finite_familyRoots hF).mem_toFinset.mpr ⟨p, hp, hroot⟩) hx

/-- **Sign-vector constancy**: on a cut-avoiding interval the full sign vector of the family
is constant — the form the elimination's correctness cites. -/
theorem family_sign_eq (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ C : Finset ℝ, ∀ a b : ℝ, a < b → (∀ s ∈ C, s ∉ Set.Ioo a b) →
      ∀ p ∈ F, ∀ x ∈ Set.Ioo a b, ∀ x' ∈ Set.Ioo a b,
        ((0 < p.eval x ↔ 0 < p.eval x') ∧ (p.eval x = 0 ↔ p.eval x' = 0) ∧
          (p.eval x < 0 ↔ p.eval x' < 0)) := by
  obtain ⟨C, hC⟩ := family_sign_partition F hF
  refine ⟨C, fun a b hab havoid p hp x hx x' hx' => ?_⟩
  rcases hC a b hab havoid p hp with hpos | hneg
  · exact ⟨⟨fun _ => hpos x' hx', fun _ => hpos x hx⟩,
      ⟨fun h => absurd (hpos x hx) (by rw [h]; exact lt_irrefl 0),
        fun h => absurd (hpos x' hx') (by rw [h]; exact lt_irrefl 0)⟩,
      ⟨fun h => absurd (hpos x hx) (not_lt.mpr h.le),
        fun h => absurd (hpos x' hx') (not_lt.mpr h.le)⟩⟩
  · exact ⟨⟨fun h => absurd (hneg x hx) (not_lt.mpr h.le),
        fun h => absurd (hneg x' hx') (not_lt.mpr h.le)⟩,
      ⟨fun h => absurd (hneg x hx) (by rw [h]; exact lt_irrefl 0),
        fun h => absurd (hneg x' hx') (by rw [h]; exact lt_irrefl 0)⟩,
      ⟨fun _ => hneg x' hx', fun _ => hneg x hx⟩⟩

end Sundog.TarskiQE
