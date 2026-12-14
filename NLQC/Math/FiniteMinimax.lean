module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# A finite minimax step

Let `X` be a finite nonempty set and `S ⊆ ℝ^X` a convex set of payoff vectors such that every
`s ∈ S` has a coordinate `s x ≤ v`. Then a single probability vector `p` gives
`∑ₓ pₓ sₓ ≤ v` for every `s ∈ S` (`exists_simplex_le_of_convex`). This is the minimax step
`max_s min_x = min_p max_s` for a payoff linear in the mixed strategy `p`, proved by separating
`S` from the open orthant `{y | ∀ x, v < y x}` (geometric Hahn–Banach); no compactness of `S`
and no attained maximum are needed.
-/

namespace NLQC.Math

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem continuousLinearMap_apply_eq_sum (f : (X → ℝ) →L[ℝ] ℝ) (y : X → ℝ) :
    f y = ∑ x, y x * f (Pi.single x 1) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Pi.single x (y x) = y x • (Pi.single x 1 : X → ℝ) by
    ext z; by_cases h : z = x <;> simp [h]]
  rw [map_smul, smul_eq_mul]

/-- **Finite minimax**: a convex set of payoff vectors, each with some coordinate at most `v`,
admits one probability vector whose averages are all at most `v`. -/
theorem exists_simplex_le_of_convex [Nonempty X] (S : Set (X → ℝ)) (hS : Convex ℝ S) (v : ℝ)
    (h : ∀ s ∈ S, ∃ x, s x ≤ v) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ ∀ s ∈ S, ∑ x, p x * s x ≤ v := by
  rcases S.eq_empty_or_nonempty with hSe | ⟨s₀, hs₀⟩
  · refine ⟨fun _ => (Fintype.card X : ℝ)⁻¹, fun _ => by positivity, ?_, by simp [hSe]⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  set O : Set (X → ℝ) := {y | ∀ x, v < y x}
  have hOo : IsOpen O := by
    have : O = ⋂ x, {y : X → ℝ | v < y x} := by ext y; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun x => isOpen_lt continuous_const (continuous_apply x)
  have hOc : Convex ℝ O := by
    have : O = ⋂ x, {y : X → ℝ | v < y x} := by ext y; simp [O]
    rw [this]
    exact convex_iInter fun x =>
      convex_halfSpace_gt (f := fun y : X → ℝ => y x) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ v
  have hdisj : Disjoint O S := by
    rw [Set.disjoint_left]
    intro y hy hyS
    obtain ⟨x, hx⟩ := h y hyS
    exact absurd (hy x) (not_lt.mpr hx)
  obtain ⟨f, u, hfO, hfS⟩ := geometric_hahn_banach_open hOc hOo hS hdisj
  set q : X → ℝ := fun x => -f (Pi.single x 1)
  have hfq : ∀ y, f y = -∑ x, q x * y x := by
    intro y
    rw [continuousLinearMap_apply_eq_sum f y, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [q]; ring
  have hconst : ∀ t : ℝ, v < t → (fun _ => t : X → ℝ) ∈ O := fun t ht _ => ht
  have hq : ∀ x, 0 ≤ q x := by
    intro x
    by_contra hneg
    push Not at hneg
    set c := f (fun _ => v + 1)
    have hc : c < u := hfO _ (hconst _ (by linarith))
    set t : ℝ := (u - c) / (-q x) + 1
    have ht : 0 ≤ t := by
      have : 0 < -q x := by linarith
      positivity
    have hmem : (fun y => v + 1 + t * (Pi.single x 1 : X → ℝ) y) ∈ O := by
      intro y
      have : 0 ≤ t * (Pi.single x 1 : X → ℝ) y := by
        rcases eq_or_ne y x with rfl | hy
        · simp [ht]
        · simp [hy]
      linarith
    have hval := hfO _ hmem
    have hsplit : (fun y => v + 1 + t * (Pi.single x 1 : X → ℝ) y) =
        (fun _ => v + 1) + t • (Pi.single x 1 : X → ℝ) := by
      ext y; simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hval
    have hfx : f (Pi.single x 1) = -q x := by simp [q]
    rw [hfx] at hval
    have hqx : 0 < -q x := by linarith
    have : t * -q x = u - c + -q x := by
      simp only [t]; rw [add_mul, div_mul_cancel₀ _ hqx.ne', one_mul]
    linarith
  have hQ : 0 < ∑ x, q x := by
    rcases (Finset.sum_nonneg fun x _ => hq x).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hq0 : ∀ x, q x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hq x).mp heq.symm x (Finset.mem_univ x)
      have hf0 : ∀ y, f y = 0 := fun y => by rw [hfq]; simp [hq0]
      have h1 := hfO _ (hconst (v + 1) (by linarith))
      have h2 := hfS s₀ hs₀
      rw [hf0] at h1 h2
      linarith
  refine ⟨fun x => q x * (∑ y, q y)⁻¹, fun x => mul_nonneg (hq x) (inv_nonneg.mpr hQ.le), ?_,
    fun s hs => ?_⟩
  · rw [← Finset.sum_mul, mul_inv_cancel₀ hQ.ne']
  · have hle : ∑ x, q x * s x ≤ v * ∑ x, q x := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h1 := hfO _ (hconst (v + ε / ∑ x, q x) (by have := div_pos hε hQ; linarith))
      have h2 := hfS s hs
      rw [hfq] at h1 h2
      have : ∑ x, q x * (v + ε / ∑ y, q y) = v * ∑ x, q x + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [mul_div_cancel₀ ε hQ.ne']
        ring
      linarith
    have : ∑ x, q x * (∑ y, q y)⁻¹ * s x = (∑ x, q x * s x) * (∑ y, q y)⁻¹ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, ← div_eq_mul_inv, div_le_iff₀ hQ]
    linarith

end NLQC.Math
