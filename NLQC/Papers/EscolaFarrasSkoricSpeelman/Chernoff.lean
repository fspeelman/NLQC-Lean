module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import NLQC.Math.MultiplicativeChernoff
public import NLQC.Math.FiniteAlphabetScoreCounting

@[expose] public section

/-!
# Escolà-Farràs–Škorić–Speelman: the multiplicative Chernoff step
-/

namespace NLQC.Papers.EscolaFarrasSkoricSpeelman

open MeasureTheory ProbabilityTheory Finset

/-- **`lem:chernoff`** ([EFSS26, Lem. chernoff], the multiplicative Chernoff bound of
Dubhashi–Panconesi): for independent random variables `X_i ∈ [0, 1]` (`i ∈ s`) with
`Σ_i 𝔼 X_i ≤ μ` and `μ > 0`, `Pr[Σ_i X_i > 2μ] ≤ exp(-μ/3)`. -/
theorem lem_chernoff {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) {X : ι → Ω → ℝ} (h_indep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ} (hmean : ∑ i ∈ s, P[X i] ≤ μ)
    (hμ : 0 < μ) :
    P.real {ω | 2 * μ < ∑ i ∈ s, X i ω} ≤ Real.exp (-(μ / 3)) :=
  NLQC.Math.measure_sum_gt_two_mul_le_exp s h_indep hmeas h01 hmean hμ

/-- **`lem:chernoff` with the Bennett constant**: under the same hypotheses,
`Pr[Σ_i X_i > 2μ] ≤ exp(-(2 log 2 - 1) μ)`, and `2 log 2 - 1 ≈ 0.386 > 1/3`. -/
theorem lem_chernoff_bennett {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hmean : ∑ i ∈ s, P[X i] ≤ μ) :
    P.real {ω | 2 * μ < ∑ i ∈ s, X i ω} ≤ Real.exp (-((2 * Real.log 2 - 1) * μ)) := by
  have h := NLQC.Math.measure_sum_ge_le_exp_bennett s h_indep hmeas h01 hmean zero_le_one
  norm_num at h
  refine (measureReal_mono (μ := P) (show {ω | 2 * μ < ∑ i ∈ s, X i ω} ⊆
    {ω | 2 * μ ≤ ∑ i ∈ s, X i ω} from fun _ hω => Set.mem_ofPred_eq ▸ (le_of_lt hω))).trans
    (h.trans (le_of_eq ?_))
  congr 1
  ring

theorem two_mul_log_two_sub_one_gt_third : 1 / 3 < 2 * Real.log 2 - 1 := by
  have := Real.log_two_gt_d9
  linarith

/-- **`lem:fixed-strategy`, generic score table** ([EFSS26, Lem. fixed-strategy]): for a
uniformly random `f : I → L` and a table `H : I → L → [0, 1]` fixed independently of `f` whose
entries have mean `(1/|L|) Σ_z H_i(z) ≤ ε`, `Pr_f[(1/|I|) Σ_i H_i(f(i)) > 2ε] ≤ exp(-ε|I|/3)`
(with `I` the `N²` input pairs: `exp(-εN²/3)`). Probabilities are fractions of the `|L|^|I|`
functions. -/
theorem lem_fixed_strategy {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [Nonempty L]
    (H : I → L → ℝ) (hH0 : ∀ i z, 0 ≤ H i z) (hH1 : ∀ i z, H i z ≤ 1) {ε : ℝ}
    (hmean : ∀ i, (∑ z, H i z) / Fintype.card L ≤ ε) :
    (#{f : I → L | 2 * ε < (∑ i, H i (f i)) / Fintype.card I} : ℝ) / Fintype.card (I → L) ≤
      Real.exp (-(ε * Fintype.card I / 3)) := by
  rcases (Fintype.card I).eq_zero_or_pos with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
    have hpos : (0 : ℝ) < Fintype.card (I → L) := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hpos]
    exact_mod_cast card_le_univ _
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hμ : ∑ i, (∑ z, H i z) / Fintype.card L ≤ ε * Fintype.card I := by
    calc ∑ i, (∑ z, H i z) / Fintype.card L ≤ ∑ _i : I, ε := sum_le_sum fun i _ => hmean i
      _ = ε * Fintype.card I := by simp [mul_comm]
  refine le_trans ?_ (NLQC.Math.alphabetScore_prob_sum_gt_two_mul_le H hH0 hH1 hμ)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun f hf => by
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [lt_div_iff₀ hN] at hf
    linarith

end NLQC.Papers.EscolaFarrasSkoricSpeelman
