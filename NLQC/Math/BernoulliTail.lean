module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Chebyshev bound for Bernoulli products

For `l : Fin m → Fin 2` with independent coordinates, `l j = 0` with probability `p`, the
number of zeros `zeroCount l` has mean `m p` and variance `m p (1 - p)` (`sum_bernProd_mul_sq`);
hence (Chebyshev) the probability of a deviation at least `m d` is at most `p (1 - p) / (m d²)`
(`sum_bernProd_le_of_deviation`).
-/

namespace NLQC.Math

open Finset

/-- The Bernoulli weight: `p` for `0`, `1 - p` for `1`. -/
def bernW (p : ℝ) (a : Fin 2) : ℝ := if a = 0 then p else 1 - p

/-- The number of zeros of `l`, as a real number. -/
def zeroCount {m : ℕ} (l : Fin m → Fin 2) : ℝ := ∑ j, if l j = 0 then 1 else 0

/-- The product weight of `l`. -/
def bernProd (p : ℝ) {m : ℕ} (l : Fin m → Fin 2) : ℝ := ∏ j, bernW p (l j)

theorem sum_fin_succ_pi {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (m + 1) → Fin 2) → M) :
    ∑ l, F l = ∑ a, ∑ l' : Fin m → Fin 2, F (Fin.cons a l') := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  rfl

theorem bernProd_cons (p : ℝ) {m : ℕ} (a : Fin 2) (l : Fin m → Fin 2) :
    bernProd p (Fin.cons a l : Fin (m + 1) → Fin 2) = bernW p a * bernProd p l := by
  simp [bernProd, Fin.prod_univ_succ]

theorem zeroCount_cons {m : ℕ} (a : Fin 2) (l : Fin m → Fin 2) :
    zeroCount (Fin.cons a l : Fin (m + 1) → Fin 2) = (if a = 0 then 1 else 0) + zeroCount l := by
  rw [zeroCount, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

theorem sum_bernProd (p : ℝ) (m : ℕ) : ∑ l : Fin m → Fin 2, bernProd p l = 1 := by
  induction m with
  | zero => simp [bernProd]
  | succ m ih =>
    rw [sum_fin_succ_pi]
    simp only [bernProd_cons, ← Finset.mul_sum, ih, mul_one, Fin.sum_univ_two, bernW]
    simp

theorem bernProd_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (l : Fin m → Fin 2) :
    0 ≤ bernProd p l :=
  Finset.prod_nonneg fun j _ => by
    unfold bernW
    split_ifs <;> linarith

theorem sum_bernProd_mul_sub (p : ℝ) (m : ℕ) :
    ∑ l : Fin m → Fin 2, bernProd p l * (zeroCount l - m * p) = 0 := by
  induction m with
  | zero => simp [bernProd, zeroCount]
  | succ m ih =>
    rw [sum_fin_succ_pi]
    have e : ∀ a (l : Fin m → Fin 2), bernProd p (Fin.cons a l : Fin (m + 1) → Fin 2) *
        (zeroCount (Fin.cons a l : Fin (m + 1) → Fin 2) - ((m + 1 : ℕ) : ℝ) * p) =
        bernW p a * ((if a = 0 then 1 else 0) - p) * bernProd p l +
          bernW p a * (bernProd p l * (zeroCount l - m * p)) := fun a l => by
      rw [bernProd_cons, zeroCount_cons]
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_bernProd, Fin.sum_univ_two,
      bernW]
    simp
    ring

/-- **The variance of the number of zeros.** -/
theorem sum_bernProd_mul_sq (p : ℝ) (m : ℕ) :
    ∑ l : Fin m → Fin 2, bernProd p l * (zeroCount l - m * p) ^ 2 = m * p * (1 - p) := by
  induction m with
  | zero => simp [bernProd, zeroCount]
  | succ m ih =>
    rw [sum_fin_succ_pi]
    have e : ∀ a (l : Fin m → Fin 2), bernProd p (Fin.cons a l : Fin (m + 1) → Fin 2) *
        (zeroCount (Fin.cons a l : Fin (m + 1) → Fin 2) - ((m + 1 : ℕ) : ℝ) * p) ^ 2 =
        bernW p a * ((if a = 0 then 1 else 0) - p) ^ 2 * bernProd p l +
          2 * (bernW p a * ((if a = 0 then 1 else 0) - p)) *
            (bernProd p l * (zeroCount l - m * p)) +
          bernW p a * (bernProd p l * (zeroCount l - m * p) ^ 2) := fun a l => by
      rw [bernProd_cons, zeroCount_cons]
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ih, sum_bernProd,
      sum_bernProd_mul_sub, Fin.sum_univ_two, bernW]
    simp
    ring

/-- **Chebyshev's inequality** for the number of zeros: the weight of a set of outcomes on which
`|zeroCount l - m p| ≥ m d` is at most `p (1 - p) / (m d²)`. -/
theorem sum_bernProd_le_of_deviation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : 0 < m)
    {d : ℝ} (hd : 0 < d) (S : Finset (Fin m → Fin 2))
    (hS : ∀ l ∈ S, (m : ℝ) * d ≤ |zeroCount l - m * p|) :
    ∑ l ∈ S, bernProd p l ≤ p * (1 - p) / (m * d ^ 2) := by
  have hmd : 0 < (m : ℝ) * d := mul_pos (by exact_mod_cast hm) hd
  have h1 : ∀ l ∈ S, bernProd p l ≤
      bernProd p l * (zeroCount l - m * p) ^ 2 / ((m : ℝ) * d) ^ 2 := fun l hl => by
    have hb := bernProd_nonneg hp0 hp1 l
    have hsq : ((m : ℝ) * d) ^ 2 ≤ (zeroCount l - m * p) ^ 2 := by
      have := hS l hl
      nlinarith [abs_nonneg (zeroCount l - m * p), sq_abs (zeroCount l - m * p)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc ∑ l ∈ S, bernProd p l
      ≤ ∑ l ∈ S, bernProd p l * (zeroCount l - m * p) ^ 2 / ((m : ℝ) * d) ^ 2 :=
        Finset.sum_le_sum h1
    _ ≤ ∑ l, bernProd p l * (zeroCount l - m * p) ^ 2 / ((m : ℝ) * d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ =>
          div_nonneg (mul_nonneg (bernProd_nonneg hp0 hp1 l) (sq_nonneg _)) (sq_nonneg _)
    _ = p * (1 - p) / (m * d ^ 2) := by
        rw [← Finset.sum_div, sum_bernProd_mul_sq]
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp

end NLQC.Math
