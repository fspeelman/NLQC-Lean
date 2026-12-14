module

public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

/-!
# Finite adaptive processes, supermartingale weights and Hoeffding's lemma
-/

namespace NLQC.Math

open MeasureTheory ProbabilityTheory

/-! ### Hoeffding's lemma for finite distributions -/

/-- **Hoeffding's lemma, finite form.** For a probability vector `p` on a finite type, values
`T o ∈ [a, b]` with mean `m = Σ p_o T_o`, and every `θ`,
`Σ_o p_o exp(θ (T_o - m)) ≤ exp(θ² (b - a)² / 8)`. -/
theorem sum_mul_exp_sub_mean_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ o, 0 ≤ p o)
    (hp1 : ∑ o, p o = 1) {T : Ω → ℝ} {a b : ℝ} (hT : ∀ o, a ≤ T o ∧ T o ≤ b) (θ : ℝ) :
    ∑ o, p o * Real.exp (θ * (T o - ∑ o', p o' * T o')) ≤
      Real.exp (θ ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  obtain ⟨o₀⟩ : Nonempty Ω := by
    rcases isEmpty_or_nonempty Ω with h | h
    · simp at hp1
    · exact h
  have hab : a ≤ b := (hT o₀).1.trans (hT o₀).2
  let _ : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := ∑ o, ENNReal.ofReal (p o) • Measure.dirac o
  have hμ : ∀ x, μ {x} = ENNReal.ofReal (p x) := by
    intro x
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp
    · intro o _ ho
      rw [Measure.dirac_apply' _ (MeasurableSet.singleton x)]
      simp [Ne.symm ho]
    · simp
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => hp o, hp1, ENNReal.ofReal_one]
  have hint : ∀ g : Ω → ℝ, ∫ x, g x ∂μ = ∑ o, p o * g o := by
    intro g
    rw [integral_fintype _]
    · refine Finset.sum_congr rfl fun o _ => ?_
      rw [Measure.real, hμ, ENNReal.toReal_ofReal (hp o), smul_eq_mul]
    · exact Integrable.of_finite
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := T) (measurable_from_top.aemeasurable)
    (ae_of_all _ fun o => hT o)).mgf_le θ
  rw [mgf, hint, hint] at h
  refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
  · simp only [mul_comm θ]
  · congr 1
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    push_cast
    ring

/-- **Hoeffding's lemma for a binary variable**: `p e^{θ(1-p)} + (1-p) e^{-θp} ≤ e^{θ²/8}` for
`p ∈ [0, 1]`. -/
theorem binary_exp_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p)) ≤ Real.exp (θ ^ 2 / 8) := by
  have h := sum_mul_exp_sub_mean_le (p := fun b : Bool => if b then p else 1 - p)
    (fun b => by cases b <;> simp <;> linarith) (by simp)
    (T := fun b : Bool => if b then 1 else 0) (a := 0) (b := 1)
    (fun b => by cases b <;> simp) θ
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
    add_zero] at h
  convert h using 2
  · ring_nf
  · ring_nf

/-! ### Adaptive processes -/

/-- **A finite adaptive process**: after the history `h` (most recent outcome first) the next
outcome has the law `law h`, which may depend arbitrarily on the whole history. -/
structure AdaptiveLaw (Ω : Type*) [Fintype Ω] where
  /-- The conditional law of the next outcome. -/
  law : List Ω → Ω → ℝ
  law_nonneg : ∀ h o, 0 ≤ law h o
  sum_law : ∀ h, ∑ o, law h o = 1

namespace AdaptiveLaw

variable {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω)

/-- **The expectation of `F`** on the history after `r` more rounds, starting from `h`. -/
noncomputable def expect : ℕ → (List Ω → ℝ) → List Ω → ℝ
  | 0, F, h => F h
  | r + 1, F, h => ∑ o, L.law h o * expect r F (o :: h)

/-- **The probability of the event `E`** on the history after `r` more rounds. -/
noncomputable def prob (r : ℕ) (E : List Ω → Prop) (h : List Ω) : ℝ :=
  open Classical in L.expect r (fun l => if E l then 1 else 0) h

theorem expect_zero (F : List Ω → ℝ) (h : List Ω) : L.expect 0 F h = F h := rfl

theorem expect_succ (r : ℕ) (F : List Ω → ℝ) (h : List Ω) :
    L.expect (r + 1) F h = ∑ o, L.law h o * L.expect r F (o :: h) := rfl

/-- **Monotonicity**, needing the comparison only on histories reached after `r` rounds. -/
theorem expect_mono {r : ℕ} {F G : List Ω → ℝ} {h : List Ω}
    (hFG : ∀ l : List Ω, l.length = h.length + r → F l ≤ G l) :
    L.expect r F h ≤ L.expect r G h := by
  induction r generalizing h with
  | zero => exact hFG h (by simp)
  | succ r ih =>
    refine Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih fun l hl => hFG l ?_)
      (L.law_nonneg h o)
    simp only [List.length_cons] at hl
    omega

theorem expect_const (r : ℕ) (c : ℝ) (h : List Ω) : L.expect r (fun _ => c) h = c := by
  induction r generalizing h with
  | zero => rfl
  | succ r ih => simp only [expect_succ, ih, ← Finset.sum_mul, L.sum_law, one_mul]

theorem expect_mul_const (r : ℕ) (c : ℝ) (F : List Ω → ℝ) (h : List Ω) :
    L.expect r (fun l => F l * c) h = L.expect r F h * c := by
  induction r generalizing h with
  | zero => rfl
  | succ r ih =>
    simp only [expect_succ, ih, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Supermartingale weights**: if `Σ_o law h o · W (o :: h) ≤ W h` after every history, the
expected weight after `r` rounds is at most the initial weight. -/
theorem expect_le_of_supermartingale {W : List Ω → ℝ}
    (hW : ∀ h, ∑ o, L.law h o * W (o :: h) ≤ W h) (r : ℕ) (h : List Ω) :
    L.expect r W h ≤ W h := by
  induction r generalizing h with
  | zero => exact le_rfl
  | succ r ih =>
    exact (Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih (o :: h))
      (L.law_nonneg h o)).trans (hW h)

theorem prob_nonneg (r : ℕ) (E : List Ω → Prop) (h : List Ω) : 0 ≤ L.prob r E h := by
  classical
  have := L.expect_mono (r := r) (h := h) (F := fun _ => 0)
    (G := fun l => if E l then 1 else 0) fun l _ => by split_ifs <;> norm_num
  rw [expect_const] at this
  unfold prob
  convert this

/-- **Markov's inequality for supermartingale weights.** If `W ≥ 0` and `W ≥ c > 0` on the event
`E` after `r` rounds, then `Pr[E] ≤ W(start)/c`. -/
theorem prob_le_of_supermartingale {W : List Ω → ℝ}
    (hW : ∀ h, ∑ o, L.law h o * W (o :: h) ≤ W h) {r : ℕ} {E : List Ω → Prop} {h : List Ω}
    {c : ℝ} (hc : 0 < c) (hW0 : ∀ l : List Ω, l.length = h.length + r → 0 ≤ W l)
    (hE : ∀ l : List Ω, l.length = h.length + r → E l → c ≤ W l) :
    L.prob r E h ≤ W h / c := by
  classical
  have h1 : L.prob r E h ≤ L.expect r (fun l => W l * c⁻¹) h := by
    unfold prob
    refine L.expect_mono fun l hl => ?_
    split_ifs with hEl
    · rw [← div_eq_mul_inv, le_div_iff₀ hc, one_mul]
      exact hE l hl hEl
    · exact mul_nonneg (hW0 l hl) (inv_nonneg.mpr hc.le)
  rw [expect_mul_const] at h1
  rw [div_eq_mul_inv]
  exact h1.trans (mul_le_mul_of_nonneg_right (L.expect_le_of_supermartingale hW r h)
    (inv_nonneg.mpr hc.le))

/-! ### Azuma–Hoeffding for adaptive bounded scores -/

/-- The total score of a history. -/
def scoreSum (T : Ω → ℝ) (l : List Ω) : ℝ := (l.map T).sum

omit [Fintype Ω] in
theorem scoreSum_cons (T : Ω → ℝ) (o : Ω) (l : List Ω) :
    scoreSum T (o :: l) = T o + scoreSum T l := by
  simp [scoreSum]

/-- **Azuma–Hoeffding for adaptive processes.** If every round's score lies in `[a, b]` (`a < b`)
and, after every history, its conditional mean is at most `μ`, then for `s ≥ 0` the total score of
`r` rounds satisfies `Pr[Σ T ≥ r(μ + s)] ≤ exp(-2 r s² / (b - a)²)`. The rounds need not be
independent. -/
theorem prob_scoreSum_ge_le {T : Ω → ℝ} {a b μ s : ℝ} (hT : ∀ o, a ≤ T o ∧ T o ≤ b)
    (hab : a < b) (hmean : ∀ h, ∑ o, L.law h o * T o ≤ μ) (hs : 0 ≤ s) (r : ℕ) :
    L.prob r (fun l => r * (μ + s) ≤ scoreSum T l) [] ≤
      Real.exp (-(2 * r * s ^ 2 / (b - a) ^ 2)) := by
  set θ : ℝ := 4 * s / (b - a) ^ 2 with hθ
  have hba : 0 < (b - a) ^ 2 := by nlinarith
  have hθ0 : 0 ≤ θ := by positivity
  set K : ℝ := θ ^ 2 * (b - a) ^ 2 / 8
  let W : List Ω → ℝ := fun l =>
    Real.exp (θ * (scoreSum T l - μ * l.length) - l.length * K)
  have hsup : ∀ h, ∑ o, L.law h o * W (o :: h) ≤ W h := by
    intro h
    set m := ∑ o, L.law h o * T o
    have hstep : ∀ o, W (o :: h) =
        W h * (Real.exp (θ * (T o - m)) * Real.exp (θ * (m - μ) - K)) := by
      intro o
      simp only [W, scoreSum_cons, List.length_cons, ← Real.exp_add]
      congr 1
      push_cast
      ring
    simp only [hstep]
    have hH := sum_mul_exp_sub_mean_le (L.law_nonneg h) (L.sum_law h) hT θ
    have hmμ : θ * (m - μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 (by linarith [hmean h])
    have hW0 : 0 ≤ W h := (Real.exp_pos _).le
    calc ∑ o, L.law h o * (W h * (Real.exp (θ * (T o - m)) * Real.exp (θ * (m - μ) - K)))
        = W h * Real.exp (θ * (m - μ) - K) *
            ∑ o, L.law h o * Real.exp (θ * (T o - m)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ W h * Real.exp (θ * (m - μ) - K) * Real.exp K :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = W h * Real.exp (θ * (m - μ)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ W h * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hmμ) hW0
      _ = W h := mul_one _
  have hc : 0 < Real.exp (2 * r * s ^ 2 / (b - a) ^ 2) := Real.exp_pos _
  have h := L.prob_le_of_supermartingale hsup (r := r) (h := [])
    (E := fun l => r * (μ + s) ≤ scoreSum T l) hc (fun l _ => (Real.exp_pos _).le)
    (fun l hl hE => by
      simp only [List.length_nil, zero_add] at hl
      simp only [W, hl]
      refine Real.exp_le_exp.mpr ?_
      have hK : K = 2 * s ^ 2 / (b - a) ^ 2 := by
        simp only [K, hθ]
        field_simp
        ring
      have h1 : θ * (r * s) ≤ θ * (scoreSum T l - μ * r) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ0
      have h2 : θ * (r * s) = 4 * r * s ^ 2 / (b - a) ^ 2 := by
        simp only [hθ]
        field_simp
      rw [hK]
      have : 2 * r * s ^ 2 / (b - a) ^ 2 = 4 * r * s ^ 2 / (b - a) ^ 2 -
          r * (2 * s ^ 2 / (b - a) ^ 2) := by ring
      linarith)
  have hW : W [] = 1 := by simp [W, scoreSum]
  rw [hW, one_div, ← Real.exp_neg] at h
  exact h

end AdaptiveLaw

end NLQC.Math
