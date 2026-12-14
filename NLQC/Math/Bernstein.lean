module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Bernstein's inequality for finite product distributions

Let `pᵢ` be finite probability vectors on `ιᵢ` (`i ∈ γ`) and let `Xᵢ : ιᵢ → ℝ` be
centered (`∑ₖ pᵢ(k) Xᵢ(k) = 0`) and bounded above by `T ≥ 0`. Under the product
law `∏ᵢ pᵢ(xᵢ)` on `∀ i, ιᵢ` the variables `Xᵢ(xᵢ)` are independent, and

`Pr(∑ᵢ Xᵢ ≥ a) ≤ exp(-a² / (2 (v + T a / 3)))`

whenever `∑ᵢ 𝔼 Xᵢ² ≤ v`, `v > 0` and `a ≥ 0` (`bernstein_tail`). Only the upper bound
`Xᵢ ≤ T` is used.

* `exp_le_one_add_add_sq_div_two_of_nonpos`: `eᵘ ≤ 1 + u + u²/2` for `u ≤ 0`.
* `six_sub_two_mul_mul_exp_le`: `(6 - 2u) eᵘ ≤ 6 + 4u + u²` for `u ≥ 0`, i.e.
  `eᵘ ≤ 1 + u + u²/(2(1 - u/3))` for `0 ≤ u < 3` (the series bound
  `k! ≥ 2 · 3^{k-2}`).
* `exp_le_bernstein`: `eᵘ ≤ 1 + u + u²/(2(1 - c/3))` for `u ≤ c`, `0 ≤ c < 3`.
* `sum_mul_exp_le_bernstein`: the moment generating function bound
  `𝔼 e^{λX} ≤ exp(λ² 𝔼X² / (2(1 - λT/3)))` for `𝔼 X = 0`, `X ≤ T`, `0 ≤ λT < 3`.
* `sum_prod_mul_exp_sum`: the moment generating function of an independent sum
  is the product of the factors' moment generating functions.
-/

namespace NLQC.Math

open Real Finset

section Pointwise

/-- `eᵘ ≤ 1 + u + u²/2` for `u ≤ 0`. -/
theorem exp_le_one_add_add_sq_div_two_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    exp u ≤ 1 + u + u ^ 2 / 2 := by
  set v := -u with hv
  have hv0 : 0 ≤ v := by rw [hv]; linarith
  have h4 : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 ≤ exp v := by
    have := Real.sum_le_exp_of_nonneg hv0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  have hq : 0 ≤ 1 - v + v ^ 2 / 2 := by nlinarith [sq_nonneg (v - 1)]
  have hkey : 1 ≤ (1 - v + v ^ 2 / 2) * exp v := by
    have h := mul_le_mul_of_nonneg_left h4 hq
    nlinarith [pow_nonneg hv0 3, pow_nonneg hv0 4, pow_nonneg hv0 5]
  have hu' : u = -v := by rw [hv, neg_neg]
  rw [hu', Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos v)]
  have e : 1 + -v + (-v) ^ 2 / 2 = 1 - v + v ^ 2 / 2 := by ring
  rw [e]
  linarith

/-- `(6 - 2u) eᵘ ≤ 6 + 4u + u²` for `u ≥ 0`: the function
`(6 + 4u + u²) e^{-u} + 2u` is nondecreasing on `[0, ∞)`, since its derivative
`2 - (2 + 2u + u²) e^{-u}` is nonnegative there. -/
theorem six_sub_two_mul_mul_exp_le {u : ℝ} (hu : 0 ≤ u) :
    (6 - 2 * u) * exp u ≤ 6 + 4 * u + u ^ 2 := by
  let h : ℝ → ℝ := fun x => (6 + 4 * x + x ^ 2) * exp (-x) + 2 * x
  have hd : ∀ x, HasDerivAt h (2 - (2 + 2 * x + x ^ 2) * exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 6 + 4 * x + x ^ 2) (4 + 2 * x) x := by
      have := (((hasDerivAt_id x).const_mul 4).const_add 6).add (hasDerivAt_pow 2 x)
      refine this.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
      have := (hasDerivAt_neg x).exp
      refine this.congr_deriv ?_
      ring
    have h3 := (h1.mul h2).add ((hasDerivAt_id x).const_mul 2)
    refine h3.congr_deriv ?_
    ring
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (fun x _ => (hd x).continuousAt.continuousWithinAt : ∀ x ∈ Set.Ici (0 : ℝ), _)
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := le_of_lt hx
      rw [(hd x).deriv]
      have hq := Real.quadratic_le_exp_of_nonneg hx0
      have hpos := exp_pos (-x)
      have hmul : exp (-x) * exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have : (2 + 2 * x + x ^ 2) * exp (-x) ≤ 2 := by
        have := mul_le_mul_of_nonneg_left hq hpos.le
        nlinarith
      linarith
  have h0 : h 0 ≤ h u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [h, neg_zero, Real.exp_zero] at h0
  have hmul : exp (-u) * exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos := exp_pos u
  have : 6 - 2 * u ≤ (6 + 4 * u + u ^ 2) * exp (-u) := by nlinarith
  have := mul_le_mul_of_nonneg_right this hpos.le
  rw [mul_assoc, hmul, mul_one] at this
  exact this

/-- **Bernstein's pointwise bound.** For `0 ≤ c < 3` and `u ≤ c`,
`eᵘ ≤ 1 + u + u²/(2(1 - c/3))`. -/
theorem exp_le_bernstein {u c : ℝ} (hc0 : 0 ≤ c) (hc3 : c < 3) (hu : u ≤ c) :
    exp u ≤ 1 + u + u ^ 2 / (2 * (1 - c / 3)) := by
  have hq : 0 < 2 * (1 - c / 3) := by linarith
  have hq2 : 2 * (1 - c / 3) ≤ 2 := by linarith
  have hb : 0 ≤ exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  have hkey : (exp u - 1 - u) * (2 * (1 - c / 3)) ≤ u ^ 2 := by
    rcases le_total u 0 with h0 | h0
    · have h2 := exp_le_one_add_add_sq_div_two_of_nonpos h0
      have : (exp u - 1 - u) * (2 * (1 - c / 3)) ≤ (exp u - 1 - u) * 2 :=
        mul_le_mul_of_nonneg_left hq2 hb
      linarith
    · have h6 := six_sub_two_mul_mul_exp_le h0
      have hcu : 0 ≤ c - u := by linarith
      nlinarith [mul_nonneg hcu hb]
  have : exp u - 1 - u ≤ u ^ 2 / (2 * (1 - c / 3)) := by
    rw [le_div_iff₀ hq]; exact hkey
  linarith

end Pointwise

section MGF

variable {ι : Type*} [Fintype ι]

/-- **Bernstein's moment generating function bound.** If `p` is a probability
vector, `𝔼 X = 0`, `X ≤ T` with `T ≥ 0`, and `0 ≤ λ` with `λ T < 3`, then
`𝔼 e^{λX} ≤ exp(λ² 𝔼 X² / (2(1 - λT/3)))`. -/
theorem sum_mul_exp_le_bernstein {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    {X : ι → ℝ} (hmean : ∑ k, p k * X k = 0) {T lam : ℝ} (hT : 0 ≤ T) (hX : ∀ k, X k ≤ T)
    (hlam : 0 ≤ lam) (hlamT : lam * T < 3) :
    ∑ k, p k * exp (lam * X k) ≤
      exp (lam ^ 2 * (∑ k, p k * X k ^ 2) / (2 * (1 - lam * T / 3))) := by
  have hc0 : 0 ≤ lam * T := mul_nonneg hlam hT
  have hpt : ∀ k, p k * exp (lam * X k) ≤
      p k * (1 + lam * X k + (lam * X k) ^ 2 / (2 * (1 - lam * T / 3))) := fun k =>
    mul_le_mul_of_nonneg_left
      (exp_le_bernstein hc0 hlamT (mul_le_mul_of_nonneg_left (hX k) hlam)) (hp k)
  have hsum' : ∑ k, p k * (1 + lam * X k + (lam * X k) ^ 2 / (2 * (1 - lam * T / 3))) =
      1 + lam ^ 2 * (∑ k, p k * X k ^ 2) / (2 * (1 - lam * T / 3)) := by
    have e : ∀ k, p k * (1 + lam * X k + (lam * X k) ^ 2 / (2 * (1 - lam * T / 3))) =
        p k + lam * (p k * X k) + lam ^ 2 / (2 * (1 - lam * T / 3)) * (p k * X k ^ 2) := by
      intro k; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hmean]
    ring
  calc ∑ k, p k * exp (lam * X k)
      ≤ ∑ k, p k * (1 + lam * X k + (lam * X k) ^ 2 / (2 * (1 - lam * T / 3))) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = 1 + lam ^ 2 * (∑ k, p k * X k ^ 2) / (2 * (1 - lam * T / 3)) := hsum'
    _ ≤ _ := by
        rw [add_comm]; exact Real.add_one_le_exp _

end MGF

section Product

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {ι : γ → Type*} [∀ i, Fintype (ι i)]

/-- The moment generating function of an independent sum factorizes:
`∑ₓ (∏ᵢ pᵢ(xᵢ)) e^{λ ∑ᵢ Xᵢ(xᵢ)} = ∏ᵢ ∑ₖ pᵢ(k) e^{λ Xᵢ(k)}`. -/
theorem sum_prod_mul_exp_sum (p X : ∀ i, ι i → ℝ) (lam : ℝ) :
    ∑ x : (∀ i, ι i), (∏ i, p i (x i)) * exp (lam * ∑ i, X i (x i)) =
      ∏ i, ∑ k, p i k * exp (lam * X i k) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]

/-- **Marginals of a product law.** If every `pⱼ` sums to one, the product law
of `∀ j, ιⱼ` has `i`-th marginal `pᵢ`: `∑ₓ (∏ⱼ pⱼ(xⱼ)) fᵢ(xᵢ) = ∑ₖ pᵢ(k) fᵢ(k)`. -/
theorem sum_prod_mul_apply {p : ∀ i, ι i → ℝ} (hsum : ∀ i, ∑ k, p i k = 1)
    (f : ∀ i, ι i → ℝ) (i : γ) :
    ∑ x : (∀ j, ι j), (∏ j, p j (x j)) * f i (x i) = ∑ k, p i k * f i k := by
  have h : ∀ x : (∀ j, ι j), (∏ j, p j (x j)) * f i (x i) =
      ∏ j, p j (x j) * (if j = i then f j (x j) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]
    simp
  have h2 : ∀ j, ∑ k, p j k * (if j = i then f j k else 1) =
      if j = i then ∑ k, p j k * f j k else 1 := by
    intro j
    split_ifs
    · rfl
    · simp only [mul_one]; exact hsum j
  calc ∑ x : (∀ j, ι j), (∏ j, p j (x j)) * f i (x i)
      = ∑ x : (∀ j, ι j), ∏ j, p j (x j) * (if j = i then f j (x j) else 1) :=
        Finset.sum_congr rfl fun x _ => h x
    _ = ∏ j, ∑ k, p j k * (if j = i then f j k else 1) :=
        (Fintype.prod_sum (fun j k => p j k * if j = i then f j k else 1)).symm
    _ = ∑ k, p i k * f i k := by
        simp only [h2]
        rw [Finset.prod_ite_eq' Finset.univ i]
        simp

/-- **Bernstein's inequality** for independent variables on a finite product.
Let `pᵢ` be probability vectors, `Xᵢ` centered with `Xᵢ ≤ T` (`T ≥ 0`), and
`∑ᵢ 𝔼 Xᵢ² ≤ v` with `v > 0`. Then for every `a ≥ 0`,
`Pr(∑ᵢ Xᵢ ≥ a) ≤ exp(-a² / (2 (v + T a / 3)))`. -/
theorem bernstein_tail {p : ∀ i, ι i → ℝ} (hp : ∀ i k, 0 ≤ p i k) (hsum : ∀ i, ∑ k, p i k = 1)
    {X : ∀ i, ι i → ℝ} (hmean : ∀ i, ∑ k, p i k * X i k = 0) {T : ℝ} (hT : 0 ≤ T)
    (hX : ∀ i k, X i k ≤ T) {v : ℝ} (hv : ∑ i, ∑ k, p i k * X i k ^ 2 ≤ v) (hv0 : 0 < v)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ x ∈ univ.filter (fun x : (∀ i, ι i) => a ≤ ∑ i, X i (x i)), ∏ i, p i (x i) ≤
      exp (-(a ^ 2 / (2 * (v + T * a / 3)))) := by
  set D := v + T * a / 3 with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  set lam := a / D with hlam
  have hlam0 : 0 ≤ lam := div_nonneg ha hD0.le
  have hlamT : lam * T < 3 := by
    rw [hlam, div_mul_eq_mul_div, div_lt_iff₀ hD0, hD]
    nlinarith
  have hc : 0 < 1 - lam * T / 3 := by linarith
  have hPnn : ∀ x : (∀ i, ι i), 0 ≤ ∏ i, p i (x i) := fun x =>
    Finset.prod_nonneg fun i _ => hp i (x i)
  -- exponential Markov inequality
  have hmarkov : ∑ x ∈ univ.filter (fun x : (∀ i, ι i) => a ≤ ∑ i, X i (x i)),
      ∏ i, p i (x i) ≤
      ∑ x : (∀ i, ι i), (∏ i, p i (x i)) * exp (lam * ∑ i, X i (x i)) * exp (-(lam * a)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with h
    · have h1 : 1 ≤ exp (lam * ∑ i, X i (x i)) * exp (-(lam * a)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      rw [mul_assoc]
      exact le_mul_of_one_le_right (hPnn x) h1
    · exact mul_nonneg (mul_nonneg (hPnn x) (exp_pos _).le) (exp_pos _).le
  rw [← Finset.sum_mul, sum_prod_mul_exp_sum] at hmarkov
  -- moment generating functions of the factors
  have hfac : ∀ i, ∑ k, p i k * exp (lam * X i k) ≤
      exp (lam ^ 2 * (∑ k, p i k * X i k ^ 2) / (2 * (1 - lam * T / 3))) := fun i =>
    sum_mul_exp_le_bernstein (hp i) (hsum i) (hmean i) hT (hX i) hlam0 hlamT
  have hprod : ∏ i, ∑ k, p i k * exp (lam * X i k) ≤
      exp (lam ^ 2 * v / (2 * (1 - lam * T / 3))) := by
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp i k) (exp_pos _).le) fun i _ => hfac i).trans ?_
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    gcongr
  have hfin : lam ^ 2 * v / (2 * (1 - lam * T / 3)) + -(lam * a) = -(a ^ 2 / (2 * D)) := by
    have e1 : 1 - lam * T / 3 = v / D := by
      rw [hlam, hD]; field_simp; ring
    rw [e1, hlam]
    have hv0' : v ≠ 0 := hv0.ne'
    field_simp
    ring
  calc ∑ x ∈ univ.filter (fun x : (∀ i, ι i) => a ≤ ∑ i, X i (x i)), ∏ i, p i (x i)
      ≤ (∏ i, ∑ k, p i k * exp (lam * X i k)) * exp (-(lam * a)) := hmarkov
    _ ≤ exp (lam ^ 2 * v / (2 * (1 - lam * T / 3))) * exp (-(lam * a)) :=
        mul_le_mul_of_nonneg_right hprod (exp_pos _).le
    _ = exp (-(a ^ 2 / (2 * D))) := by rw [← Real.exp_add, hfin]

end Product

end NLQC.Math
