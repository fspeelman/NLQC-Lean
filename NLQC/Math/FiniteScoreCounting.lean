module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Counting score tables against a uniformly random truth table
-/

namespace NLQC.Math

open Finset Real

/-- **Hoeffding's lemma for a fair bit.** If `|v - u| ≤ 1`, the centred two-point variable
taking the values `u - (u + v) / 2` and `v - (u + v) / 2` with probability `1/2` each has
`(e^{λ(u - m)} + e^{λ(v - m)}) / 2 ≤ e^{λ²/8}`, where `m = (u + v) / 2`. -/
theorem scoreCount_exp_add_exp_le {u v : ℝ} (h : |v - u| ≤ 1) (lam : ℝ) :
    exp (lam * (u - (u + v) / 2)) + exp (lam * (v - (u + v) / 2)) ≤ 2 * exp (lam ^ 2 / 8) := by
  have e1 : lam * (u - (u + v) / 2) = -(lam * ((v - u) / 2)) := by ring
  have e2 : lam * (v - (u + v) / 2) = lam * ((v - u) / 2) := by ring
  have hsq : (v - u) ^ 2 ≤ 1 := by
    have h0 := abs_nonneg (v - u)
    rw [← sq_abs]
    nlinarith
  have hc := cosh_le_exp_half_sq (lam * ((v - u) / 2))
  rw [cosh_eq] at hc
  have hx : (lam * ((v - u) / 2)) ^ 2 / 2 ≤ lam ^ 2 / 8 := by
    have : lam ^ 2 * (v - u) ^ 2 ≤ lam ^ 2 := mul_le_of_le_one_right (sq_nonneg lam) hsq
    nlinarith
  have he := exp_le_exp.mpr hx
  rw [e1, e2]
  linarith

/-- The number of truth tables: `|I → Bool| = 2 ^ |I|`. -/
theorem scoreCount_card_fun_bool (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (I → Bool) = 2 ^ Fintype.card I := by
  simp

/-- A table with values in `[0, 1]` has `|a i true - a i false| ≤ 1`. -/
theorem scoreCount_abs_sub_le_one {I : Type*} {a : I → Bool → ℝ} (ha0 : ∀ i x, 0 ≤ a i x)
    (ha1 : ∀ i x, a i x ≤ 1) (i : I) : |a i true - a i false| ≤ 1 := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [ha0 i true, ha0 i false, ha1 i true, ha1 i false]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Hoeffding's inequality for one score table, sum form.** Let `a : I → Bool → ℝ` with
`|a i true - a i false| ≤ 1` and `(a i false + a i true) / 2 ≤ b` for every `i`, and `η ≥ 0`.
Then at most `2 ^ N exp(-2 N η²)` truth tables `f : I → Bool` satisfy
`N (b + η) ≤ ∑ᵢ a i (f i)`, where `N = |I|`. -/
theorem scoreCount_card_sum_ge_le (a : I → Bool → ℝ) (ha : ∀ i, |a i true - a i false| ≤ 1)
    {b η : ℝ} (hb : ∀ i, (a i false + a i true) / 2 ≤ b) (hη : 0 ≤ η) :
    (#{f : I → Bool | (Fintype.card I : ℝ) * (b + η) ≤ ∑ i, a i (f i)} : ℝ) ≤
      2 ^ Fintype.card I * exp (-(2 * Fintype.card I * η ^ 2)) := by
  set N := Fintype.card I with hN
  set m : I → ℝ := fun i => (a i false + a i true) / 2 with hm
  have hlam : 0 ≤ 4 * η := by positivity
  -- exponential Markov inequality, pointwise
  have hpt : ∀ f : I → Bool, (N : ℝ) * (b + η) ≤ ∑ i, a i (f i) →
      1 ≤ exp (4 * η * ∑ i, (a i (f i) - m i)) * exp (-(4 * η * (N * η))) := by
    intro f hf
    rw [← exp_add]
    apply one_le_exp
    have hmb : ∑ i, m i ≤ N * b := by
      calc ∑ i, m i ≤ ∑ _i : I, b := sum_le_sum fun i _ => hb i
        _ = N * b := by simp [hN]
    have hdev : (N : ℝ) * η ≤ ∑ i, (a i (f i) - m i) := by
      rw [sum_sub_distrib]
      linarith
    nlinarith
  have hcard : (#{f : I → Bool | (N : ℝ) * (b + η) ≤ ∑ i, a i (f i)} : ℝ) ≤
      ∑ f : I → Bool, exp (4 * η * ∑ i, (a i (f i) - m i)) * exp (-(4 * η * (N * η))) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun f _ => ?_
    split_ifs with h
    · simpa using hpt f h
    · positivity
  -- the moment generating function factorizes over the independent bits
  have hmgf : ∑ f : I → Bool, exp (4 * η * ∑ i, (a i (f i) - m i)) =
      ∏ i, ∑ x, exp (4 * η * (a i x - m i)) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum, exp_sum]
  have hfac : ∀ i, ∑ x, exp (4 * η * (a i x - m i)) ≤ 2 * exp ((4 * η) ^ 2 / 8) := by
    intro i
    rw [Fintype.sum_bool]
    have := scoreCount_exp_add_exp_le (ha i) (4 * η)
    simp only [hm]
    linarith
  have hprod : ∏ i, ∑ x, exp (4 * η * (a i x - m i)) ≤ ∏ _i : I, 2 * exp ((4 * η) ^ 2 / 8) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hfac i
  rw [prod_const, card_univ, mul_pow, ← exp_nat_mul] at hprod
  calc (#{f : I → Bool | (N : ℝ) * (b + η) ≤ ∑ i, a i (f i)} : ℝ)
      ≤ ∑ f : I → Bool, exp (4 * η * ∑ i, (a i (f i) - m i)) * exp (-(4 * η * (N * η))) :=
        hcard
    _ = (∏ i, ∑ x, exp (4 * η * (a i x - m i))) * exp (-(4 * η * (N * η))) := by
        rw [← sum_mul, hmgf]
    _ ≤ (2 ^ N * exp (N * ((4 * η) ^ 2 / 8))) * exp (-(4 * η * (N * η))) := by
        gcongr
    _ = 2 ^ N * exp (-(2 * N * η ^ 2)) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

/-- **Hoeffding's inequality for one score table, average form.** Under the hypotheses of
`scoreCount_card_sum_ge_le`, at most `2 ^ N exp(-2 N η²)` truth tables have average score
`(∑ᵢ a i (f i)) / N ≥ b + η`. For `N = 0` both sides are at most `1`. -/
theorem scoreCount_card_avg_ge_le (a : I → Bool → ℝ) (ha : ∀ i, |a i true - a i false| ≤ 1)
    {b η : ℝ} (hb : ∀ i, (a i false + a i true) / 2 ≤ b) (hη : 0 ≤ η) :
    (#{f : I → Bool | b + η ≤ (∑ i, a i (f i)) / Fintype.card I} : ℝ) ≤
      2 ^ Fintype.card I * exp (-(2 * Fintype.card I * η ^ 2)) := by
  rcases (Fintype.card I).eq_zero_or_pos with h0 | hpos
  · calc (#{f : I → Bool | b + η ≤ (∑ i, a i (f i)) / Fintype.card I} : ℝ)
        ≤ Fintype.card (I → Bool) := by exact_mod_cast card_le_univ _
      _ = 2 ^ Fintype.card I * exp (-(2 * Fintype.card I * η ^ 2)) := by
        rw [scoreCount_card_fun_bool, h0]
        simp
  · have hNpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
    refine le_trans ?_ (scoreCount_card_sum_ge_le a ha hb hη)
    refine Nat.cast_le.mpr (card_le_card fun f hf => ?_)
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [le_div_iff₀ hNpos] at hf
    linarith

section Family

variable {κ : Type*}

/-- **Bad-function count for a finite family of score tables.** Let `C` index score tables
`a c : I → Bool → ℝ` with values in `[0, 1]` and per-input mean
`(a c i false + a c i true) / 2 ≤ b`. For `η ≥ 0`, the number of truth tables `f` on which
*some* table of `C` has average score at least `b + η` is at most
`2 ^ N · |C| · exp(-2 N η²)`. -/
theorem scoreCount_card_exists_avg_ge_le (C : Finset κ) (a : κ → I → Bool → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i x, 0 ≤ a c i x) (ha1 : ∀ c ∈ C, ∀ i x, a c i x ≤ 1) {b η : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (a c i false + a c i true) / 2 ≤ b) (hη : 0 ≤ η) :
    (#{f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) ≤
      2 ^ Fintype.card I * (#C * exp (-(2 * Fintype.card I * η ^ 2))) := by
  have hsub : ({f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} :
        Finset (I → Bool)) ⊆
      C.biUnion fun c => {f : I → Bool | b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} := by
    intro f hf
    simpa using hf
  calc (#{f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ)
      ≤ #(C.biUnion fun c =>
          {f : I → Bool | b + η ≤ (∑ i, a c i (f i)) / Fintype.card I}) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ C, (#{f : I → Bool | b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c ∈ C, 2 ^ Fintype.card I * exp (-(2 * Fintype.card I * η ^ 2)) :=
        sum_le_sum fun c hc => scoreCount_card_avg_ge_le (a c)
          (scoreCount_abs_sub_le_one (ha0 c hc) (ha1 c hc)) (hb c hc) hη
    _ = 2 ^ Fintype.card I * (#C * exp (-(2 * Fintype.card I * η ^ 2))) := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- **Clipped bad-function count:** at most `2 ^ N · min 1 (|C| exp(-2 N η²))` truth tables are
bad for some table of `C` (`scoreCount_card_exists_avg_ge_le`, together with the trivial bound
`2 ^ N`). -/
theorem scoreCount_card_exists_avg_ge_le_min (C : Finset κ) (a : κ → I → Bool → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i x, 0 ≤ a c i x) (ha1 : ∀ c ∈ C, ∀ i x, a c i x ≤ 1) {b η : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (a c i false + a c i true) / 2 ≤ b) (hη : 0 ≤ η) :
    (#{f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) ≤
      2 ^ Fintype.card I * min 1 (#C * exp (-(2 * Fintype.card I * η ^ 2))) := by
  rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
  refine le_min ?_ (scoreCount_card_exists_avg_ge_le C a ha0 ha1 hb hη)
  calc (#{f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ)
      ≤ Fintype.card (I → Bool) := by exact_mod_cast card_le_univ _
    _ = 2 ^ Fintype.card I := by rw [scoreCount_card_fun_bool]; push_cast; rfl

/-- **Union-bound Hoeffding for score tables.** For a uniformly random truth table
`f : I → Bool` (probability = cardinality fraction over the `2 ^ N` functions), every finite
family `C` of `[0, 1]`-valued score tables with per-input means at most `b`, and `η ≥ 0`:

`Pr_f[∃ c ∈ C, (∑ᵢ a c i (f i)) / N ≥ b + η] ≤ min 1 (|C| exp(-2 N η²))`. -/
theorem scoreCount_prob_exists_avg_ge_le (C : Finset κ) (a : κ → I → Bool → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i x, 0 ≤ a c i x) (ha1 : ∀ c ∈ C, ∀ i x, a c i x ≤ 1) {b η : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (a c i false + a c i true) / 2 ≤ b) (hη : 0 ≤ η) :
    (#{f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) /
        Fintype.card (I → Bool) ≤
      min 1 (#C * exp (-(2 * Fintype.card I * η ^ 2))) := by
  have h := scoreCount_card_exists_avg_ge_le_min C a ha0 ha1 hb hη
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), scoreCount_card_fun_bool]
  push_cast
  linarith

/-- The probability bound with any upper bound `M ≥ |C|` on the number of tables. -/
theorem scoreCount_prob_exists_avg_ge_le_of_card_le (C : Finset κ) (a : κ → I → Bool → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i x, 0 ≤ a c i x) (ha1 : ∀ c ∈ C, ∀ i x, a c i x ≤ 1) {b η M : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (a c i false + a c i true) / 2 ≤ b) (hη : 0 ≤ η) (hC : (#C : ℝ) ≤ M) :
    (#{f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) /
        Fintype.card (I → Bool) ≤
      min 1 (M * exp (-(2 * Fintype.card I * η ^ 2))) := by
  refine (scoreCount_prob_exists_avg_ge_le C a ha0 ha1 hb hη).trans ?_
  gcongr

/-- **Strict threshold.** The same bound holds for the event that some table has average score
strictly above `b + η`. -/
theorem scoreCount_prob_exists_avg_gt_le (C : Finset κ) (a : κ → I → Bool → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i x, 0 ≤ a c i x) (ha1 : ∀ c ∈ C, ∀ i x, a c i x ≤ 1) {b η : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (a c i false + a c i true) / 2 ≤ b) (hη : 0 ≤ η) :
    (#{f : I → Bool | ∃ c ∈ C, b + η < (∑ i, a c i (f i)) / Fintype.card I} : ℝ) /
        Fintype.card (I → Bool) ≤
      min 1 (#C * exp (-(2 * Fintype.card I * η ^ 2))) := by
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (scoreCount_prob_exists_avg_ge_le C a ha0 ha1 hb hη)
  refine Nat.cast_le.mpr (card_le_card fun f hf => ?_)
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  obtain ⟨c, hc, h⟩ := hf
  exact ⟨c, hc, h.le⟩

/-- **A good truth table exists.** If `|C| exp(-2 N η²) < 1`, some `f : I → Bool` gives every
table of `C` average score strictly below `b + η`. -/
theorem scoreCount_exists_forall_avg_lt (C : Finset κ) (a : κ → I → Bool → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i x, 0 ≤ a c i x) (ha1 : ∀ c ∈ C, ∀ i x, a c i x ≤ 1) {b η : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (a c i false + a c i true) / 2 ≤ b) (hη : 0 ≤ η)
    (hsmall : #C * exp (-(2 * Fintype.card I * η ^ 2)) < 1) :
    ∃ f : I → Bool, ∀ c ∈ C, (∑ i, a c i (f i)) / Fintype.card I < b + η := by
  by_contra hne
  push Not at hne
  have h := scoreCount_card_exists_avg_ge_le C a ha0 ha1 hb hη
  have huniv : ({f : I → Bool | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} :
      Finset (I → Bool)) = univ := by
    ext f
    simpa using hne f
  rw [huniv, card_univ, scoreCount_card_fun_bool] at h
  push_cast at h
  have h2 : (0 : ℝ) < 2 ^ Fintype.card I := by positivity
  nlinarith

end Family

end NLQC.Math
