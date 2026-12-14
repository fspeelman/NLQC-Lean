module

public import NLQC.Math.QuantumNondetLower

@[expose] public section

/-!
# Rectangle covers and polylogarithmic nondeterministic classes

* `oneCover f` (`Cov¹(f)`, de Wolf arXiv:cs/0001014 §3.1): the least number of `1`-rectangles
  `A × B` (`f` true on `A × B`) covering the `1`-inputs of `f`. Classically
  `N^cc(f) = ⌈log₂ Cov¹(f)⌉ + 1` (de Wolf §3.1, Kushilevitz–Nisan); `ndetCC f` is this value.
  `oneCover (fun x y => !f x y)` is `Cov⁰(f)`.
* `nondetRank_le_oneCover`: `nrank(f) ≤ Cov¹(f)` (the sum of the rectangle indicators is a
  nondeterministic matrix of rank at most the number of rectangles), hence
  `QNP(f) ≤ N^cc(f) + 1` (`qnp_le_ndetCC_add_one`).
* `qnp_sub_two_le_logb_nondetRank`: **`QNP(f) - 2 ≤ log₂ nrank(f)`**, sharp for `AND`
  (`qnp_andBit_sub_two`); the inequality `QNP(f) - 1 ≤ log₂ nrank(f)` used by Asadi–Culf–May
  after `thm:QNPandnrank` fails for `AND` (`not_qnp_andBit_sub_one_le`).
* **Classes of function families** (`BitFamily`: `f_n : {0,1}ⁿ × {0,1}ⁿ → {0,1}`), with
  `IsPolylogBounded g`: `g n ≤ C (log₂ (n + 2))^k + C`. `InQNPcc`, `InCoQNPcc`, `InNPcc`,
  `InCoNPcc` are the families whose `QNP`, `QNP(¬f)`, `N^cc`, `N^cc(¬f)` are polylogarithmic.
  `InNPcc.inQNPcc`: `NP^cc ⊆ QNP^cc`.
-/

namespace NLQC.Math

open Finset Matrix

section Cover

variable {X Y : Type}

/-- **The `1`-cover number** `Cov¹(f)`: the least number of rectangles `A_i × B_i` on which `f`
is true, covering every `1`-input. -/
noncomputable def oneCover (f : X → Y → Bool) : ℕ :=
  sInf {k | ∃ (A : Fin k → Set X) (B : Fin k → Set Y),
    (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = true) ∧ ∀ x y, f x y = true → ∃ i, x ∈ A i ∧ y ∈ B i}

/-- de Wolf's classical nondeterministic complexity `N^cc(f) = ⌈log₂ Cov¹(f)⌉ + 1`. -/
noncomputable def ndetCC (f : X → Y → Bool) : ℕ := Nat.clog 2 (oneCover f) + 1

/-- A cover indexed by a finite type bounds `Cov¹`. -/
theorem oneCover_le_card {ι : Type*} [Fintype ι] {f : X → Y → Bool} (A : ι → Set X)
    (B : ι → Set Y) (h1 : ∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = true)
    (h2 : ∀ x y, f x y = true → ∃ i, x ∈ A i ∧ y ∈ B i) : oneCover f ≤ Fintype.card ι := by
  let e := Fintype.equivFin ι
  refine Nat.sInf_le ⟨fun j => A (e.symm j), fun j => B (e.symm j), fun j => h1 _, fun x y h => ?_⟩
  obtain ⟨i, hi⟩ := h2 x y h
  exact ⟨e i, by simpa using hi⟩

/-- A minimal cover exists. -/
theorem exists_oneCover [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ (A : Fin (oneCover f) → Set X) (B : Fin (oneCover f) → Set Y),
      (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = true) ∧
        ∀ x y, f x y = true → ∃ i, x ∈ A i ∧ y ∈ B i := by
  classical
  let e := Fintype.equivFin (X × Y)
  have hne : ∃ k, ∃ (A : Fin k → Set X) (B : Fin k → Set Y),
      (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = true) ∧
        ∀ x y, f x y = true → ∃ i, x ∈ A i ∧ y ∈ B i := by
    refine ⟨Fintype.card (X × Y), fun j => if f (e.symm j).1 (e.symm j).2 then {(e.symm j).1}
      else ∅, fun j => {(e.symm j).2}, fun j x hx y hy => ?_, fun x y h => ⟨e (x, y), ?_⟩⟩
    · by_cases hj : f (e.symm j).1 (e.symm j).2 = true
      · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hx
        rw [Set.mem_singleton_iff] at hy
        rw [hx, hy]
        exact hj
      · simp [hj] at hx
    · simp [h]
  exact Nat.sInf_mem (s := {k | ∃ (A : Fin k → Set X) (B : Fin k → Set Y), (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, f x y = true) ∧ ∀ x y, f x y = true → ∃ i, x ∈ A i ∧ y ∈ B i}) hne

/-- **`nrank(f) ≤ Cov¹(f)`**. -/
theorem nondetRank_le_oneCover [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    nondetRank f ≤ oneCover f := by
  classical
  obtain ⟨A, B, h1, h2⟩ := exists_oneCover f
  let U : Matrix X (Fin (oneCover f)) ℂ := Matrix.of fun x i => if x ∈ A i then 1 else 0
  let V : Matrix (Fin (oneCover f)) Y ℂ := Matrix.of fun i y => if y ∈ B i then 1 else 0
  have hrep : NondetRepresents f (U * V) := by
    intro x y
    have e : (U * V) x y = ((∑ i, if x ∈ A i ∧ y ∈ B i then 1 else 0 : ℕ) : ℂ) := by
      simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, ite_and]
    rw [e, Ne, Nat.cast_eq_zero, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      push Not at h
      obtain ⟨i, _, hi⟩ := h
      by_cases hc : x ∈ A i ∧ y ∈ B i
      · exact h1 i x hc.1 y hc.2
      · simp [hc] at hi
    · intro hf h
      obtain ⟨i, hi⟩ := h2 x y hf
      have := h i (Finset.mem_univ _)
      simp [hi] at this
  calc nondetRank f ≤ (U * V).rank := nondetRank_le hrep
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin (oneCover f)) := Matrix.rank_le_card_width U
    _ = oneCover f := Fintype.card_fin _

/-- **`QNP(f) ≤ N^cc(f) + 1`**. -/
theorem qnp_le_ndetCC_add_one [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    qnp f ≤ ndetCC f + 1 := by
  have h1 := qnp_le_clog_nondetRank_succ_add_one f
  have h2 : Nat.clog 2 (nondetRank f + 1) ≤ Nat.clog 2 (oneCover f + 1) :=
    Nat.clog_mono_right _ (by have := nondetRank_le_oneCover f; omega)
  have h3 : Nat.clog 2 (oneCover f + 1) ≤ Nat.clog 2 (oneCover f) + 1 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
    have := Nat.le_pow_clog one_lt_two (oneCover f)
    have : 1 ≤ 2 ^ Nat.clog 2 (oneCover f) := Nat.one_le_two_pow
    omega
  unfold ndetCC
  omega

end Cover

/-! ### `QNP(f) - 2 ≤ log₂ nrank(f)` -/

section Log

variable {X Y : Type}

/-- `⌈log₂ (n + 1)⌉ - 1 ≤ log₂ n` for `n ≥ 1`. -/
theorem clog_succ_sub_one_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 1) : ℝ) - 1 ≤ Real.logb 2 n := by
  set c := Nat.clog 2 (n + 1)
  have hc : 1 ≤ c := by
    by_contra h
    have h0 : c = 0 := by omega
    have := Nat.le_pow_clog one_lt_two (n + 1)
    rw [← show c = Nat.clog 2 (n + 1) from rfl, h0, pow_zero] at this
    omega
  have hlt : 2 ^ (c - 1) < n + 1 := by
    simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (show 1 < n + 1 by omega)
  have hle : 2 ^ (c - 1) ≤ n := by omega
  have hreal : ((2 : ℝ) ^ ((c - 1 : ℕ) : ℝ)) ≤ n := by
    rw [Real.rpow_natCast]; exact_mod_cast hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((c - 1 : ℕ) : ℝ) := by positivity
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hreal
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub hc, Nat.cast_one]
  linarith

/-- **`QNP(f) - 2 ≤ log₂ nrank(f)`** (sharp: `qnp_andBit_sub_two`). -/
theorem qnp_sub_two_le_logb_nondetRank [Fintype Y] (f : X → Y → Bool) :
    (qnp f : ℝ) - 2 ≤ Real.logb 2 (nondetRank f) := by
  have h := qnp_le_clog_nondetRank_succ_add_one f
  rcases Nat.eq_zero_or_pos (nondetRank f) with h0 | hpos
  · rw [h0] at h
    simp only [zero_add, Nat.clog_one_right] at h
    rw [h0, Nat.cast_zero, Real.logb_zero]
    have : (qnp f : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · have h1 := clog_succ_sub_one_le_logb hpos
    have h2 : (qnp f : ℝ) ≤ Nat.clog 2 (nondetRank f + 1) + 1 := by exact_mod_cast h
    linarith

/-- Equality for `AND`: `QNP(AND) - 2 = log₂ nrank(AND) = 0`. -/
theorem qnp_andBit_sub_two : (qnp andBit : ℝ) - 2 = Real.logb 2 (nondetRank andBit) := by
  rw [qnp_andBit, nondetRank_andBit]
  norm_num

/-- **Erratum (Asadi–Culf–May, after `thm:QNPandnrank`)**: `log nrank(f) ≥ QNP(f) - 1` fails
for `AND`. -/
theorem not_qnp_andBit_sub_one_le : ¬ ((qnp andBit : ℝ) - 1 ≤ Real.logb 2 (nondetRank andBit)) := by
  rw [qnp_andBit, nondetRank_andBit]
  norm_num

end Log

/-! ### Polylogarithmic classes of function families -/

section Classes

/-- A family of two-party functions `f_n : {0,1}ⁿ × {0,1}ⁿ → {0,1}`. -/
abbrev BitFamily := (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Bool

/-- `g` is polylogarithmic: `g n ≤ C (log₂ (n + 2))^k + C` for all `n`. -/
def IsPolylogBounded (g : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ n, g n ≤ C * Real.logb 2 (n + 2) ^ k + C

theorem one_le_logb_add_two (n : ℕ) : 1 ≤ Real.logb 2 ((n : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Polylogarithmic bounds are stable under affine maps. -/
theorem IsPolylogBounded.of_le_affine {g h : ℕ → ℝ} (hh : IsPolylogBounded h) {a b : ℝ}
    (ha : 0 ≤ a) (hg : ∀ n, g n ≤ a * h n + b) : IsPolylogBounded g := by
  obtain ⟨C, k, hC⟩ := hh
  refine ⟨|a * C| + |b|, k, fun n => ?_⟩
  have hL : 0 ≤ Real.logb 2 ((n : ℝ) + 2) ^ k :=
    pow_nonneg (le_trans zero_le_one (one_le_logb_add_two n)) k
  have h1 := hg n
  have h2 := mul_le_mul_of_nonneg_left (hC n) ha
  have h3 : a * C * Real.logb 2 ((n : ℝ) + 2) ^ k ≤
      (|a * C| + |b|) * Real.logb 2 ((n : ℝ) + 2) ^ k :=
    mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _)))
      hL
  have h4 : a * C + b ≤ |a * C| + |b| := add_le_add (le_abs_self _) (le_abs_self _)
  nlinarith

/-- **`QNP^cc`**: families with polylogarithmic `QNP(f_n)`. -/
def InQNPcc (F : BitFamily) : Prop := IsPolylogBounded fun n => (qnp (F n) : ℝ)

/-- **`coQNP^cc`**: families with polylogarithmic `QNP(¬f_n)`. -/
def InCoQNPcc (F : BitFamily) : Prop := IsPolylogBounded fun n => (qnp fun x y => !F n x y : ℝ)

/-- **`NP^cc`**: families with polylogarithmic `N^cc(f_n) = ⌈log₂ Cov¹(f_n)⌉ + 1`. -/
def InNPcc (F : BitFamily) : Prop := IsPolylogBounded fun n => (ndetCC (F n) : ℝ)

/-- **`coNP^cc`**: families with polylogarithmic `N^cc(¬f_n) = ⌈log₂ Cov⁰(f_n)⌉ + 1`. -/
def InCoNPcc (F : BitFamily) : Prop := InNPcc fun n x y => !F n x y

/-- **`NP^cc ⊆ QNP^cc`**. -/
theorem InNPcc.inQNPcc {F : BitFamily} (h : InNPcc F) : InQNPcc F :=
  h.of_le_affine (b := 1) zero_le_one fun n => by
    have := qnp_le_ndetCC_add_one (F n)
    have : (qnp (F n) : ℝ) ≤ ndetCC (F n) + 1 := by exact_mod_cast this
    linarith

/-- **`coNP^cc ⊆ coQNP^cc`**. -/
theorem InCoNPcc.inCoQNPcc {F : BitFamily} (h : InCoNPcc F) : InCoQNPcc F :=
  InNPcc.inQNPcc h

end Classes

end NLQC.Math
