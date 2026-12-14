module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import NLQC.Math.Bernstein

@[expose] public section

/-!
# Multiplicative Chernoff bounds for independent `[0, 1]`-valued random variables

Let `X i` (`i ∈ s`) be independent real random variables with values in `[0, 1]` on a
probability space, and `m ≥ Σ_{i ∈ s} 𝔼 X i`. Then for `δ ≥ 0`

* `Pr[Σ X i ≥ (1 + δ) m] ≤ exp(-m((1 + δ) log(1 + δ) - δ))` (Bennett form,
  `measure_sum_ge_le_exp_bennett`) `≤ exp(-δ² m / (2 + δ))` (`measure_sum_ge_le_exp_mul`);
* `Pr[Σ X i > 2m] ≤ exp(-m/3)` (`measure_sum_gt_two_mul_le_exp`, the `δ = 1` case; this is
  the form quoted as `lem:chernoff` in Escolà-Farràs–Škorić–Speelman, arXiv:2606.25037v2);
* for the lower tail, if `m' ≤ Σ 𝔼 X i`, `Pr[Σ X i ≤ (1 - δ) m'] ≤ exp(-δ² m'/2)`
  (`measure_sum_le_le_exp_mul`).

The proof is the standard one: the convexity bound `e^{θ x} ≤ 1 + x (e^θ - 1)` on `[0, 1]`
(`exp_mul_le_one_add_mul_exp_sub_one`) gives `mgf (X i) θ ≤ exp(𝔼 X i (e^θ - 1))`
(`mgf_le_exp_integral_mul_of_mem_Icc`), Mathlib's `iIndepFun.mgf_sum` multiplies these, and
Mathlib's `measure_ge_le_exp_mul_mgf` (Chernoff) concludes. Mathlib itself has only the generic
moment generating function bound, Hoeffding and Azuma–Hoeffding, not the multiplicative form.
-/

namespace NLQC.Math

open MeasureTheory ProbabilityTheory Finset

/-- **Convexity of the exponential on `[0, 1]`**: `e^{θ x} ≤ 1 + x (e^θ - 1)`. -/
theorem exp_mul_le_one_add_mul_exp_sub_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (θ : ℝ) :
    Real.exp (θ * x) ≤ 1 + x * (Real.exp θ - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ θ) (sub_nonneg.mpr hx1) hx0
    (by ring : 1 - x + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (θ * x) = Real.exp (x * θ) := by rw [mul_comm]
    _ ≤ 1 - x + x * Real.exp θ := h
    _ = 1 + x * (Real.exp θ - 1) := by ring

/-- `δ² / (2 + δ) ≤ (1 + δ) log(1 + δ) - δ` for `δ ≥ 0` (from `log(1 + δ) ≥ 2δ/(2 + δ)`). -/
theorem sq_div_two_add_le_bennett {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  have hl := Real.le_log_one_add_of_nonneg hδ
  have e : (1 + δ) * (2 * δ / (δ + 2)) - δ = δ ^ 2 / (2 + δ) := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 + δ)]

/-- `θ x ≤ |θ| c` for `0 ≤ x ≤ c`. -/
theorem mul_le_abs_mul_of_mem_Icc {θ x c : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) : θ * x ≤ |θ| * c :=
  calc θ * x ≤ |θ * x| := le_abs_self _
    _ = |θ| * x := by rw [abs_mul, abs_of_nonneg hx0]
    _ ≤ |θ| * c := mul_le_mul_of_nonneg_left hxc (abs_nonneg θ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The moment generating function of a `[0, 1]`-valued variable**:
`mgf X θ ≤ exp(𝔼 X · (e^θ - 1))` for every `θ`. -/
theorem mgf_le_exp_integral_mul_of_mem_Icc {X : Ω → ℝ} (hX : Measurable X)
    (h01 : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    mgf X μ θ ≤ Real.exp (μ[X] * (Real.exp θ - 1)) := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 1 hX.aemeasurable (ae_of_all _ h01)
  have hint : Integrable (fun ω => Real.exp (θ * X ω)) μ :=
    Integrable.of_mem_Icc 0 (Real.exp |θ|) ((hX.const_mul θ).exp.aemeasurable)
      (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by
        simpa using mul_le_abs_mul_of_mem_Icc (θ := θ) (h01 ω).1 (h01 ω).2)⟩)
  have hint2 : Integrable (fun ω => 1 + X ω * (Real.exp θ - 1)) μ :=
    (integrable_const 1).add (hXi.mul_const _)
  calc mgf X μ θ = ∫ ω, Real.exp (θ * X ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + X ω * (Real.exp θ - 1)) ∂μ :=
        integral_mono hint hint2 fun ω => exp_mul_le_one_add_mul_exp_sub_one (h01 ω).1 (h01 ω).2 θ
    _ = 1 + μ[X] * (Real.exp θ - 1) := by
        rw [integral_add (integrable_const 1) (hXi.mul_const _), integral_const, integral_mul_const]
        simp
    _ ≤ Real.exp (μ[X] * (Real.exp θ - 1)) := by
        linarith [Real.add_one_le_exp (μ[X] * (Real.exp θ - 1))]

variable {ι : Type*}

/-- **The moment generating function of an independent sum of `[0, 1]`-valued variables**:
`mgf (Σ X i) θ ≤ exp((Σ 𝔼 X i)(e^θ - 1))`. -/
theorem mgf_sum_le_exp_of_mem_Icc (s : Finset ι) {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    mgf (∑ i ∈ s, X i) μ θ ≤ Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp θ - 1)) := by
  rw [h_indep.mgf_sum hmeas, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => mgf_nonneg)
    fun i _ => mgf_le_exp_integral_mul_of_mem_Icc (hmeas i) (h01 i) θ

theorem integrable_exp_mul_sum_of_mem_Icc (s : Finset ι) {X : ι → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * (∑ i ∈ s, X i) ω)) μ := by
  refine Integrable.of_mem_Icc 0 (Real.exp (|θ| * #s))
    (by
      simp_rw [Finset.sum_apply]
      exact ((Finset.measurable_sum s fun i _ => hmeas i).const_mul θ).exp.aemeasurable)
    (ae_of_all _ fun ω => ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩)
  rw [Finset.sum_apply]
  refine mul_le_abs_mul_of_mem_Icc (Finset.sum_nonneg fun i _ => (h01 i ω).1) ?_
  calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h01 i ω).2
    _ = #s := by simp

/-- **Chernoff's bound for independent `[0, 1]`-valued variables, upper tail, MGF form**:
for `θ ≥ 0` and `m ≥ Σ 𝔼 X i`, `Pr[Σ X i ≥ a] ≤ exp(-(θ a - (e^θ - 1) m))`. -/
theorem measure_sum_ge_le_exp_mgf_of_mem_Icc (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hmean : ∑ i ∈ s, μ[X i] ≤ m) {θ : ℝ}
    (hθ : 0 ≤ θ) (a : ℝ) :
    μ.real {ω | a ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(θ * a - (Real.exp θ - 1) * m)) := by
  have h := measure_ge_le_exp_mul_mgf (X := ∑ i ∈ s, X i) (μ := μ) a hθ
    (integrable_exp_mul_sum_of_mem_Icc s hmeas h01 θ)
  simp only [Finset.sum_apply] at h
  have he : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  refine h.trans ?_
  calc Real.exp (-θ * a) * mgf (∑ i ∈ s, X i) μ θ
      ≤ Real.exp (-θ * a) * Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp θ - 1)) :=
        mul_le_mul_of_nonneg_left (mgf_sum_le_exp_of_mem_Icc s h_indep hmeas h01 θ)
          (Real.exp_pos _).le
    _ ≤ Real.exp (-θ * a) * Real.exp (m * (Real.exp θ - 1)) := by
        gcongr
    _ = Real.exp (-(θ * a - (Real.exp θ - 1) * m)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Chernoff's bound for independent `[0, 1]`-valued variables, lower tail, MGF form**:
for `θ ≥ 0` and `m' ≤ Σ 𝔼 X i`, `Pr[Σ X i ≤ a] ≤ exp(θ a + (e^{-θ} - 1) m')`. -/
theorem measure_sum_le_le_exp_mgf_of_mem_Icc (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m' : ℝ} (hmean : m' ≤ ∑ i ∈ s, μ[X i]) {θ : ℝ}
    (hθ : 0 ≤ θ) (a : ℝ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ a} ≤ Real.exp (θ * a + (Real.exp (-θ) - 1) * m') := by
  have h := measure_le_le_exp_mul_mgf (X := ∑ i ∈ s, X i) (μ := μ) a (neg_nonpos.mpr hθ)
    (integrable_exp_mul_sum_of_mem_Icc s hmeas h01 (-θ))
  simp only [Finset.sum_apply] at h
  have he : Real.exp (-θ) - 1 ≤ 0 := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -θ ≤ 0)]
  refine h.trans ?_
  calc Real.exp (-(-θ) * a) * mgf (∑ i ∈ s, X i) μ (-θ)
      ≤ Real.exp (-(-θ) * a) * Real.exp ((∑ i ∈ s, μ[X i]) * (Real.exp (-θ) - 1)) :=
        mul_le_mul_of_nonneg_left (mgf_sum_le_exp_of_mem_Icc s h_indep hmeas h01 (-θ))
          (Real.exp_pos _).le
    _ ≤ Real.exp (-(-θ) * a) * Real.exp (m' * (Real.exp (-θ) - 1)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hmean he)) (Real.exp_pos _).le
    _ = Real.exp (θ * a + (Real.exp (-θ) - 1) * m') := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Multiplicative Chernoff bound, Bennett form**: for independent `[0, 1]`-valued `X i`,
`m ≥ Σ 𝔼 X i` and `δ ≥ 0`, `Pr[Σ X i ≥ (1 + δ) m] ≤ exp(-m((1 + δ) log(1 + δ) - δ))`. -/
theorem measure_sum_ge_le_exp_bennett (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m δ : ℝ} (hmean : ∑ i ∈ s, μ[X i] ≤ m)
    (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(m * ((1 + δ) * Real.log (1 + δ) - δ))) := by
  have h1δ : 0 < 1 + δ := by linarith
  have h := measure_sum_ge_le_exp_mgf_of_mem_Icc s h_indep hmeas h01 hmean
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + δ)) ((1 + δ) * m)
  rw [Real.exp_log h1δ] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Multiplicative Chernoff bound, upper tail**: for independent `[0, 1]`-valued `X i`,
`Σ 𝔼 X i ≤ m`, `m > 0` and `δ ≥ 0`, `Pr[Σ X i ≥ (1 + δ) m] ≤ exp(-δ² m / (2 + δ))`. -/
theorem measure_sum_ge_le_exp_mul (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m δ : ℝ} (hmean : ∑ i ∈ s, μ[X i] ≤ m)
    (hm : 0 < m) (hδ : 0 ≤ δ) :
    μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(δ ^ 2 * m / (2 + δ))) := by
  refine (measure_sum_ge_le_exp_bennett s h_indep hmeas h01 hmean hδ).trans
    (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left (sq_div_two_add_le_bennett hδ) hm.le
  have e : δ ^ 2 * m / (2 + δ) = m * (δ ^ 2 / (2 + δ)) := by ring
  linarith

/-- **Multiplicative Chernoff bound, doubling form**: `Pr[Σ X i ≥ 2m] ≤ exp(-m/3)`. -/
theorem measure_sum_ge_two_mul_le_exp (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hmean : ∑ i ∈ s, μ[X i] ≤ m)
    (hm : 0 < m) :
    μ.real {ω | 2 * m ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(m / 3)) := by
  have h := measure_sum_ge_le_exp_mul s h_indep hmeas h01 hmean hm zero_le_one
  norm_num at h
  convert h using 3

/-- **The multiplicative Chernoff bound of EFSS `lem:chernoff`** (Escolà-Farràs–Škorić–Speelman,
arXiv:2606.25037v2, citing Dubhashi–Panconesi): for independent `X i ∈ [0, 1]` with
`Σ 𝔼 X i ≤ m`, `m > 0`, `Pr[Σ X i > 2m] ≤ exp(-m/3)`. -/
theorem measure_sum_gt_two_mul_le_exp (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hmean : ∑ i ∈ s, μ[X i] ≤ m)
    (hm : 0 < m) :
    μ.real {ω | 2 * m < ∑ i ∈ s, X i ω} ≤ Real.exp (-(m / 3)) :=
  (measureReal_mono (μ := μ) (show {ω | 2 * m < ∑ i ∈ s, X i ω} ⊆
    {ω | 2 * m ≤ ∑ i ∈ s, X i ω} from fun _ hω => Set.mem_ofPred_eq ▸ (le_of_lt hω))).trans
    (measure_sum_ge_two_mul_le_exp s h_indep hmeas h01 hmean hm)

/-- **Multiplicative Chernoff bound, lower tail**: for independent `[0, 1]`-valued `X i`,
`m' ≤ Σ 𝔼 X i` and `δ ≥ 0`, `Pr[Σ X i ≤ (1 - δ) m'] ≤ exp(-δ² m' / 2)`. -/
theorem measure_sum_le_le_exp_mul (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) {m' δ : ℝ} (hmean : m' ≤ ∑ i ∈ s, μ[X i])
    (hδ : 0 ≤ δ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * m'} ≤ Real.exp (-(δ ^ 2 * m' / 2)) := by
  rcases lt_or_ge m' 0 with hm0 | hm0
  · refine measureReal_le_one.trans (Real.one_le_exp ?_)
    have : δ ^ 2 * m' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hm0.le
    linarith
  refine (measure_sum_le_le_exp_mgf_of_mem_Icc s h_indep hmeas h01 hmean hδ
    ((1 - δ) * m')).trans (Real.exp_le_exp.mpr ?_)
  have he := exp_le_one_add_add_sq_div_two_of_nonpos (by linarith : -δ ≤ 0)
  have h2 : (Real.exp (-δ) - 1) * m' ≤ (-δ + (-δ) ^ 2 / 2) * m' :=
    mul_le_mul_of_nonneg_right (by linarith) hm0
  nlinarith

end NLQC.Math
