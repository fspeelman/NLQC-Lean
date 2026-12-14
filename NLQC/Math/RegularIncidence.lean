module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Index
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Cauchy–Schwarz on a regular incidence
-/

namespace NLQC.Math

open Finset

section Incidence

variable {ι P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- Summing a function of the label counts each label with its multiplicity:
`∑_{i ∈ s} x (f i) = ∑_p #{i ∈ s | f i = p} · x p`. -/
theorem sum_comp_eq_sum_card_fiber_mul (s : Finset ι) (f : ι → P) (x : P → ℝ) :
    ∑ i ∈ s, x (f i) = ∑ p, (#{i ∈ s | f i = p} : ℝ) * x p := by
  rw [← Finset.sum_fiberwise' s f x]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]

/-- If every label occurs at most `r` times, `∑_{i ∈ s} x (f i)² ≤ r ∑_p x p²`. -/
theorem sum_sq_comp_le_of_card_fiber_le (s : Finset ι) (f : ι → P) {r : ℕ}
    (hf : ∀ p, #{i ∈ s | f i = p} ≤ r) (x : P → ℝ) :
    ∑ i ∈ s, x (f i) ^ 2 ≤ r * ∑ p, x p ^ 2 := by
  rw [sum_comp_eq_sum_card_fiber_mul s f (fun p => x p ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hf p) (sq_nonneg _)

/-- **Cauchy–Schwarz on an incidence with bounded degrees.** If every label `p` occurs at most
`r` times among the `f i` (`i ∈ s`) and every label `q` at most `c` times among the `g i`, then
`(∑_{i ∈ s} x (f i) y (g i))² ≤ r c (∑_p x p²)(∑_q y q²)`. -/
theorem sq_sum_mul_le_of_card_fiber_le (s : Finset ι) (f : ι → P) (g : ι → Q) {r c : ℕ}
    (hf : ∀ p, #{i ∈ s | f i = p} ≤ r) (hg : ∀ q, #{i ∈ s | g i = q} ≤ c)
    (x : P → ℝ) (y : Q → ℝ) :
    (∑ i ∈ s, x (f i) * y (g i)) ^ 2 ≤ r * c * (∑ p, x p ^ 2) * (∑ q, y q ^ 2) := by
  calc (∑ i ∈ s, x (f i) * y (g i)) ^ 2
      ≤ (∑ i ∈ s, x (f i) ^ 2) * ∑ i ∈ s, y (g i) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ (r * ∑ p, x p ^ 2) * (c * ∑ q, y q ^ 2) :=
        mul_le_mul (sum_sq_comp_le_of_card_fiber_le s f hf x)
          (sum_sq_comp_le_of_card_fiber_le s g hg y)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = r * c * (∑ p, x p ^ 2) * (∑ q, y q ^ 2) := by ring

/-- **Cauchy–Schwarz on a regular bipartite relation.** For `S ⊆ P × Q` in which every `p`
has at most `r` partners and every `q` at most `c` partners,
`(∑_{(p,q) ∈ S} x p y q)² ≤ r c (∑_p x p²)(∑_q y q²)`. For a `d`-regular relation and
nonnegative `x`, `y` this is `∑_{(p,q) ∈ S} x p y q ≤ d ‖x‖₂ ‖y‖₂`. -/
theorem sq_sum_mul_le_of_regular (S : Finset (P × Q)) {r c : ℕ}
    (hrow : ∀ p, #{e ∈ S | e.1 = p} ≤ r) (hcol : ∀ q, #{e ∈ S | e.2 = q} ≤ c)
    (x : P → ℝ) (y : Q → ℝ) :
    (∑ e ∈ S, x e.1 * y e.2) ^ 2 ≤ r * c * (∑ p, x p ^ 2) * (∑ q, y q ^ 2) :=
  sq_sum_mul_le_of_card_fiber_le S Prod.fst Prod.snd hrow hcol x y

end Incidence

section Homomorphism

variable {G H : Type*} [AddGroup G] [Fintype G] [AddGroup H] [Fintype H] [DecidableEq H]

/-- **Uniform fibres.** Every fibre of a surjective homomorphism `φ : G →+ H` of finite groups
has `|G| / |H|` elements: `#φ⁻¹(h) · |H| = |G|`. -/
theorem card_fiber_mul_card_eq_of_surjective (φ : G →+ H) (hφ : Function.Surjective φ)
    (h : H) : #{g | φ g = h} * Fintype.card H = Fintype.card G := by
  have heq : ∀ h', #{g | φ g = h'} = #{g | φ g = h} := fun h' =>
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ h') (hφ h)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at hsum
  rw [hsum, Finset.sum_congr rfl fun h' _ => heq h', Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

/-- The order of the image of a surjective homomorphism divides the order of the group. -/
theorem card_dvd_card_of_surjective (φ : G →+ H) (hφ : Function.Surjective φ) :
    Fintype.card H ∣ Fintype.card G := by
  obtain ⟨g⟩ : Nonempty G := ⟨0⟩
  exact ⟨_, (card_fiber_mul_card_eq_of_surjective φ hφ (φ g)).symm.trans (mul_comm _ _)⟩

/-- The fibres of a surjective homomorphism have exactly `|G| / |H|` elements. -/
theorem card_fiber_eq_div_of_surjective (φ : G →+ H) (hφ : Function.Surjective φ) (h : H) :
    #{g | φ g = h} = Fintype.card G / Fintype.card H := by
  rw [← card_fiber_mul_card_eq_of_surjective φ hφ h,
    Nat.mul_div_cancel _ Fintype.card_pos]

end Homomorphism

end NLQC.Math
