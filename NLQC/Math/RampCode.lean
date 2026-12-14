module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Binary robust ramp codes
-/

namespace NLQC.Math

open Finset

variable {m : ℕ}

/-- The Walsh character `χ_u(c) = (-1)^{Σ_i u_i c_i}` of `𝔽₂^m`. -/
def walshChar (u c : Fin m → Fin 2) : ℝ := ∏ i, if u i = 1 ∧ c i = 1 then -1 else 1

/-- `t^{|u|}` with `|u|` the Hamming weight, as a product. -/
def weightPow (t : ℝ) (u : Fin m → Fin 2) : ℝ := ∏ i, if u i = 1 then t else 1

/-- The Hamming weight `|u|`. -/
def hammingWt (u : Fin m → Fin 2) : ℕ := (univ.filter fun i => u i = 1).card

theorem walshChar_cons (a b : Fin 2) (u c : Fin m → Fin 2) :
    walshChar (Fin.cons a u : Fin (m + 1) → Fin 2) (Fin.cons b c) =
      (if a = 1 ∧ b = 1 then -1 else 1) * walshChar u c := by
  simp only [walshChar, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem weightPow_cons (t : ℝ) (a : Fin 2) (u : Fin m → Fin 2) :
    weightPow t (Fin.cons a u : Fin (m + 1) → Fin 2) =
      (if a = 1 then t else 1) * weightPow t u := by
  simp only [weightPow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem abs_walshChar (u c : Fin m → Fin 2) : |walshChar u c| = 1 := by
  rw [walshChar, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp

theorem weightPow_eq_pow (t : ℝ) (u : Fin m → Fin 2) : weightPow t u = t ^ hammingWt u := by
  rw [weightPow, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWt]

theorem weightPow_nonneg {t : ℝ} (ht : 0 ≤ t) (u : Fin m → Fin 2) : 0 ≤ weightPow t u := by
  rw [weightPow_eq_pow]; exact pow_nonneg ht _

/-- The Walsh character of `u` depends only on the positions where `u = 1`. -/
theorem walshChar_eq_of_eqOn {u c c' : Fin m → Fin 2} (h : ∀ i, u i = 1 → c i = c' i) :
    walshChar u c = walshChar u c' := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hu : u i = 1
  · rw [h i hu]
  · simp [hu]

/-- **A binary robust ramp code** with privacy threshold `d`, crossover bound `e` and error `η`
(see the module docstring). -/
structure IsRobustRampCode {k : ℕ} {R : Type*} [Fintype R]
    (enc : (Fin k → Fin 2) → R → Fin m → Fin 2) (dec : (Fin m → Fin 2) → Fin k → Fin 2)
    (d : ℕ) (e η : ℝ) : Prop where
  /-- Robust reconstruction through i.i.d. binary channels with crossovers `≤ e`. -/
  reconstruct : ∀ p : Fin 2 → Fin 2 → ℝ, (∀ b t, 0 ≤ p b t) → (∀ b, p b 0 + p b 1 = 1) →
    (∀ b, 1 - e ≤ p b b) → ∀ s, 1 - η ≤ (Fintype.card R : ℝ)⁻¹ *
      ∑ r, ∑ t, if dec t = s then ∏ i, p (enc s r i) (t i) else 0
  /-- `d`-privacy: fewer than `d` shares have a distribution independent of the secret. -/
  privacy : ∀ (s s' : Fin k → Fin 2) (T : Finset (Fin m)), T.card < d →
    ∀ φ : (Fin m → Fin 2) → ℝ, (∀ c c', (∀ i ∈ T, c i = c' i) → φ c = φ c') →
      ∑ r, φ (enc s r) = ∑ r, φ (enc s' r)

/-- **Privacy kills the low-weight Walsh coefficients**: for `|u| < d` the Walsh coefficient
`Σ_r χ_u(enc s r)` does not depend on the secret. -/
theorem IsRobustRampCode.sum_walshChar_eq {k : ℕ} {R : Type*} [Fintype R]
    {enc : (Fin k → Fin 2) → R → Fin m → Fin 2} {dec : (Fin m → Fin 2) → Fin k → Fin 2}
    {d : ℕ} {e η : ℝ} (h : IsRobustRampCode enc dec d e η) {u : Fin m → Fin 2}
    (hu : hammingWt u < d) (s s' : Fin k → Fin 2) :
    ∑ r, walshChar u (enc s r) = ∑ r, walshChar u (enc s' r) :=
  h.privacy s s' (univ.filter fun i => u i = 1) hu (walshChar u) fun c c' hc =>
    walshChar_eq_of_eqOn fun i hi => hc i (by simpa using hi)

/-- **Constant-rate robust ramp codes** (hypothesis): for every `k ≥ 1` a robust ramp code
for `k`-bit secrets of length `n + 1` with `k ≤ n + 1 ≤ c k`, privacy threshold `d` with
`n + 1 ≤ q d`, crossover bound `2^{-E}` and error `2^{-k}`. -/
def HasRobustRampCodes (c q E : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (n d : ℕ) (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
    (enc : (Fin k → Fin 2) → R → Fin (n + 1) → Fin 2)
    (dec : (Fin (n + 1) → Fin 2) → Fin k → Fin 2),
    k ≤ n + 1 ∧ n + 1 ≤ c * k ∧ n + 1 ≤ q * d ∧
      IsRobustRampCode enc dec d ((1 / 2) ^ E) ((1 / 2) ^ k)

end NLQC.Math
