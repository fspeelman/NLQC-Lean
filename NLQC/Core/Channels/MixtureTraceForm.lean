module

public import NLQC.Core.Unitaries.ProbabilisticSynthesis

@[expose] public section

/-!
# Mixture errors through trace forms `Tr(ρ V₀† W)`

Source: Akibue–Kato–Tani, arXiv:2301.06307v2, proof of Lemma 4.2 (`eq:R3`–`eq:worstaccuracy`)
and Appendix C (`ineq:A_convex`), where the error of a mixture is bounded by tests of the form
`|Tr(ρ V₀† U)|² - ∑ₓ pₓ |Tr(ρ V₀† Vₓ)|²`.

With `R`, `S` unitaries and `q` a probability vector, `traceForm R S q W = ∑ₖ qₖ (R† W S)ₖₖ`
(this is `Tr(ρ V₀† W)` for `ρ = S diag(q) S†`, `V₀ = R S†`).

* `exists_traceForm_of_test`: every test `(w, P)` of the diamond norm (pure input, projector) is
  dominated by a trace form: `payoff(U) ≤ T² |g(U)|²` and `T² |g(W)|² ≤ payoff(W)` for every `W`,
  with `0 ≤ T ≤ 1` (the singular value decomposition step of `exists_test_le`).
* `diamondError_mixture_le_of_traceForm`: if `|g(U)|² - ∑ₓ pₓ |g(Vₓ)|² ≤ c` for every trace form,
  then `diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ}) ≤ c` (fixed weights `p`).
* `exists_mixture_le_of_traceForm`: if every trace form has some `x` with
  `|g(U)|² - |g(Vₓ)|² ≤ c`, some probability vector achieves error `≤ c` (finite minimax).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The trace form `∑ₖ qₖ (R† W S)ₖₖ = Tr(S diag(q) S† (R S†)† W)`. -/
noncomputable def traceForm (R S : Matrix ι ι ℂ) (q : ι → ℝ) (W : Matrix ι ι ℂ) : ℂ :=
  ∑ k, (q k : ℂ) * (Rᴴ * W * S) k k

theorem norm_traceForm_le_one {R S W : Matrix ι ι ℂ} (hR : IsIsometry R) (hS : IsIsometry S)
    (hW : IsIsometry W) {q : ι → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) :
    ‖traceForm R S q W‖ ≤ 1 := by
  have hM : IsIsometry (Rᴴ * W * S) :=
    ((isIsometry_conjTranspose_of_square hR).mul hW).mul hS
  calc ‖traceForm R S q W‖ ≤ ∑ k, ‖(q k : ℂ) * (Rᴴ * W * S) k k‖ := norm_sum_le _ _
    _ ≤ ∑ k, q k := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k)]
        exact mul_le_of_le_one_right (hq0 k) (norm_entry_le_one hM k)
    _ = 1 := hq1

/-- **Tests are dominated by trace forms.** -/
theorem exists_traceForm_of_test [Nonempty ι] {β : Type} [Fintype β] [DecidableEq β]
    (w : ι × β → ℂ) (hw : (star w ⬝ᵥ w).re ≤ 1) {P : Matrix (ι × β) (ι × β) ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (U : Matrix ι ι ℂ) :
    ∃ (R S : Matrix ι ι ℂ) (q : ι → ℝ) (T : ℝ), IsIsometry R ∧ IsIsometry S ∧
      (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ 0 ≤ T ∧ T ≤ 1 ∧
      testPayoff P w U ≤ T ^ 2 * ‖traceForm R S q U‖ ^ 2 ∧
      ∀ W, T ^ 2 * ‖traceForm R S q W‖ ^ 2 ≤ testPayoff P w W := by
  have hpay : ∀ W : Matrix ι ι ℂ, testPayoff P w W =
      (star (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)) ⬝ᵥ
        (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))).re :=
    fun W => by rw [testPayoff, proj_quad hP hPP]
  have hpay0 : ∀ W, 0 ≤ testPayoff P w W := fun W => by
    rw [hpay, re_star_dotProduct_self]; positivity
  -- the degenerate choice `T = 0`
  have hdeg : testPayoff P w U ≤ 0 → ∃ (R S : Matrix ι ι ℂ) (q : ι → ℝ) (T : ℝ),
      IsIsometry R ∧ IsIsometry S ∧ (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ 0 ≤ T ∧ T ≤ 1 ∧
      testPayoff P w U ≤ T ^ 2 * ‖traceForm R S q U‖ ^ 2 ∧
      ∀ W, T ^ 2 * ‖traceForm R S q W‖ ^ 2 ≤ testPayoff P w W := fun h0 =>
    ⟨1, 1, fun _ => (Fintype.card ι : ℝ)⁻¹, 0, isIsometry_one, isIsometry_one,
      fun _ => by positivity, by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)],
      le_rfl, zero_le_one, by simpa using h0, fun W => by simpa using hpay0 W⟩
  set a := (U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w
  set pa := P *ᵥ a
  set r := (star pa ⬝ᵥ pa).re
  have hr0 : 0 ≤ r := by simp only [r, re_star_dotProduct_self]; positivity
  rcases hr0.eq_or_lt with hr | hr
  · exact hdeg (by rw [hpay]; exact hr.symm.le)
  -- the unit vector `φ ∝ P (U ⊗ 1) w`
  have hsr2 : ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  set φ : ι × β → ℂ := ((√r : ℝ) : ℂ)⁻¹ • pa
  have hpar : star pa ⬝ᵥ pa = (r : ℂ) := star_dotProduct_self_eq_re pa
  have hsr : ((√r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hφ : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, star_smul, smul_dotProduct, dotProduct_smul, hpar, smul_eq_mul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    field_simp
    rw [sq]; exact hsr2.symm
  have hPφ : P *ᵥ φ = φ := by
    simp only [φ, mulVec_smul, pa, mulVec_mulVec, hPP]
  set F : Matrix ι ι ℂ → ℂ := fun W => star φ ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)
  have hFU : ‖F U‖ ^ 2 = testPayoff P w U := by
    have e : F U = ((√r : ℝ) : ℂ) := by
      simp only [F, φ, star_smul, smul_dotProduct, star_inv₀, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul]
      have hpa : star pa ⬝ᵥ a = (r : ℂ) := by
        simp only [pa]
        rw [star_mulVec_dotProduct hP, proj_quad hP hPP]
        exact hpar
      rw [hpa, ← hsr2]
      field_simp
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr.le,
      hpay]
  have hFV : ∀ W, ‖F W‖ ^ 2 ≤ testPayoff P w W := by
    intro W
    have e : F W = star φ ⬝ᵥ (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)) := by
      simp only [F]
      rw [← star_mulVec_dotProduct hP, hPφ]
    rw [e, hpay]
    have := norm_star_dotProduct_sq_le φ (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))
    rwa [hφ, Complex.one_re, one_mul] at this
  -- singular value decomposition of the reduced operator
  set Cm : Matrix ι ι ℂ := of fun j i => ∑ k, w (j, k) * star (φ (i, k))
  have hFC : ∀ W, F W = (W * Cm).trace := fun W => dotProduct_kronecker_eq_trace φ w W
  obtain ⟨Vs, R, sv, hVs, hR, hsv, hCm⟩ := exists_svd Cm
  have hVst := isIsometry_conjTranspose_of_square hVs
  have hFsum : ∀ W, F W = ∑ k, (sv k : ℂ) * (Rᴴ * W * Vs) k k := by
    intro W
    rw [hFC, hCm]
    calc (W * (Vs * diagonal (fun k => (sv k : ℂ)) * Rᴴ)).trace
        = (Rᴴ * W * Vs * diagonal (fun k => (sv k : ℂ))).trace := by
          rw [show W * (Vs * diagonal (fun k => (sv k : ℂ)) * Rᴴ) =
            (W * Vs * diagonal (fun k => (sv k : ℂ))) * Rᴴ by simp only [Matrix.mul_assoc],
            trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ∑ k, (sv k : ℂ) * (Rᴴ * W * Vs) k k := by
          simp only [trace, diag, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  set T := ∑ k, sv k
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => hsv k
  set V₀ := R * Vsᴴ
  have hV₀ : IsIsometry V₀ := hR.mul hVst
  have hFV₀ : F V₀ = (T : ℂ) := by
    rw [hFsum]
    have : Rᴴ * V₀ * Vs = 1 := by
      simp only [V₀, ← Matrix.mul_assoc]
      rw [show Rᴴ * R = 1 from hR, Matrix.one_mul]
      exact hVs
    simp [this, T]
  have hT1 : T ≤ 1 := by
    have h := norm_star_dotProduct_sq_le φ ((V₀ ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)
    rw [hφ, Complex.one_re, one_mul, dotProduct_isometry_mulVec (hV₀.kronecker isIsometry_one)]
      at h
    have h2 : ‖F V₀‖ ^ 2 ≤ 1 := h.trans hw
    rw [hFV₀, Complex.norm_real, Real.norm_of_nonneg hT0] at h2
    nlinarith
  rcases hT0.eq_or_lt with hT | hT
  · refine hdeg ?_
    rw [← hFU, hFsum]
    have : ∀ k, sv k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hsv k).mp hT.symm k (Finset.mem_univ k)
    simp [this]
  refine ⟨R, Vs, fun k => sv k / T, T, hR, hVs, fun k => div_nonneg (hsv k) hT0, ?_, hT0, hT1,
    ?_, fun W => ?_⟩
  · rw [← Finset.sum_div, div_self hT.ne']
  · have e : (T : ℂ) * traceForm R Vs (fun k => sv k / T) U = F U := by
      rw [hFsum, traceForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      field_simp
    rw [← hFU, ← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT0, mul_pow]
  · have e : (T : ℂ) * traceForm R Vs (fun k => sv k / T) W = F W := by
      rw [hFsum, traceForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      field_simp
    have := hFV W
    rwa [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT0, mul_pow] at this

/-- **Fixed weights**: tests of the diamond norm bound the mixture error. -/
theorem diamondError_mixture_le_of_tests {X : Type} [Fintype X] {U : Matrix ι ι ℂ}
    (hU : IsIsometry U) {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) {p : X → ℝ}
    (hp1 : ∑ x, p x = 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (β : Type) [Fintype β] [DecidableEq β] (w : ι × β → ℂ)
      (P : Matrix (ι × β) (ι × β) ℂ), (star w ⬝ᵥ w).re ≤ 1 → P.IsHermitian → P * P = P →
      ∑ x, p x * (testPayoff P w U - testPayoff P w (V x)) ≤ c) :
    diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) ≤ c := by
  classical
  set cc : Option X → ℝ := fun o => o.elim 1 fun x => -p x
  set W' : Option X → Matrix ι ι ℂ := fun o => o.elim U V
  have hΔ : adConj U - ∑ x, (p x : ℂ) • adConj (V x) = ∑ o, (cc o : ℂ) • adConj (W' o) := by
    rw [Fintype.sum_option]
    simp only [cc, W', Option.elim_none, Option.elim_some, Complex.ofReal_one, one_smul,
      Complex.ofReal_neg, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => (neg_smul _ _).symm
  have hW' : ∀ o, IsIsometry (W' o) := fun o => by
    cases o with
    | none => exact hU
    | some x => exact hV x
  unfold diamondError
  rw [hΔ]
  suffices hs : diamondNorm (∑ o, (cc o : ℂ) • adConj (W' o)) ≤ 2 * c by linarith
  refine diamondNorm_le_of_pure cc W' (by positivity) fun β _ _ w hw => ?_
  set Y := amplify (∑ o, (cc o : ℂ) • adConj (W' o)) β (vecMulVec w (star w))
  have hYsum : Y = ∑ o, (cc o : ℂ) • vecMulVec ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)
      (star ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)) := by
    simp only [Y, amplify_sum_smul, amplify_adConj_vecMulVec]
  have hY : Y.IsHermitian := isHermitian_amplify_sum_adConj cc W' (isHermitian_vecMulVec_star w)
  have hnorm : ∀ o, star ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) ⬝ᵥ
      ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) = star w ⬝ᵥ w := fun o =>
    dotProduct_isometry_mulVec ((hW' o).kronecker isIsometry_one) w w
  have hcsum : ∑ o, (cc o : ℂ) = 0 := by
    rw [Fintype.sum_option]
    simp only [cc, Option.elim_none, Option.elim_some, Complex.ofReal_one, Complex.ofReal_neg]
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
    ring
  have htr : Y.trace = 0 := by
    rw [hYsum, trace_sum]
    simp only [trace_smul, trace_vecMulVec, smul_eq_mul]
    simp only [dotProduct_comm _ (star _), hnorm, ← Finset.sum_mul, hcsum, zero_mul]
  obtain ⟨P, hP, hPP, hYP⟩ := exists_proj_traceNorm_eq hY htr
  rw [hYP]
  have hval : (P * Y).trace.re = ∑ x, p x * (testPayoff P w U - testPayoff P w (V x)) := by
    rw [hYsum, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec_star, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
    rw [Fintype.sum_option]
    simp only [cc, W', Option.elim_none, Option.elim_some, one_mul, neg_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, Finset.sum_neg_distrib]
    simp only [testPayoff]
    ring
  have := h β w P hw hP hPP
  rw [hval]
  linarith

/-- **Fixed weights, trace forms**: if `|g(U)|² - ∑ₓ pₓ |g(Vₓ)|² ≤ c` for every trace form `g`,
then `diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ}) ≤ c`. -/
theorem diamondError_mixture_le_of_traceForm [Nonempty ι] {X : Type} [Fintype X]
    {U : Matrix ι ι ℂ} (hU : IsIsometry U) {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x))
    {p : X → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (R S : Matrix ι ι ℂ) (q : ι → ℝ), IsIsometry R → IsIsometry S → (∀ k, 0 ≤ q k) →
      ∑ k, q k = 1 →
      ‖traceForm R S q U‖ ^ 2 - ∑ x, p x * ‖traceForm R S q (V x)‖ ^ 2 ≤ c) :
    diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) ≤ c := by
  refine diamondError_mixture_le_of_tests hU hV hp1 hc fun β _ _ w P hw hP hPP => ?_
  obtain ⟨R, S, q, T, hR, hS, hq0, hq1, hT0, hT1, hTU, hTW⟩ :=
    exists_traceForm_of_test w hw hP hPP U
  have h1 := h R S q hR hS hq0 hq1
  have hT2 : T ^ 2 ≤ 1 := by nlinarith
  calc ∑ x, p x * (testPayoff P w U - testPayoff P w (V x))
      = testPayoff P w U - ∑ x, p x * testPayoff P w (V x) := by
        rw [Finset.sum_congr rfl fun x _ => mul_sub (p x) _ _, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hp1, one_mul]
    _ ≤ T ^ 2 * ‖traceForm R S q U‖ ^ 2 - ∑ x, p x * (T ^ 2 * ‖traceForm R S q (V x)‖ ^ 2) :=
        sub_le_sub hTU (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hTW (V x)) (hp0 x))
    _ = T ^ 2 * (‖traceForm R S q U‖ ^ 2 - ∑ x, p x * ‖traceForm R S q (V x)‖ ^ 2) := by
        rw [mul_sub, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)
    _ ≤ T ^ 2 * c := mul_le_mul_of_nonneg_left h1 (sq_nonneg T)
    _ ≤ c := by nlinarith

/-- **Minimax, trace forms**: if every trace form `g` has some `x` with
`|g(U)|² - |g(Vₓ)|² ≤ c`, a single probability vector has mixture error `≤ c`. -/
theorem exists_mixture_le_of_traceForm [Nonempty ι] {X : Type} [Fintype X] [Nonempty X]
    {U : Matrix ι ι ℂ} (hU : IsIsometry U) {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (R S : Matrix ι ι ℂ) (q : ι → ℝ), IsIsometry R → IsIsometry S → (∀ k, 0 ≤ q k) →
      ∑ k, q k = 1 → ∃ x, ‖traceForm R S q U‖ ^ 2 - ‖traceForm R S q (V x)‖ ^ 2 ≤ c) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) ≤ c := by
  classical
  obtain ⟨p, hp0, hp1, hpS⟩ := NLQC.Math.exists_simplex_le_of_convex (testSet U V)
    (convex_testSet U V) c fun s hs => by
      obtain ⟨β, _, _, w, P, hw, hP, hPP, rfl⟩ := hs
      obtain ⟨R, S, q, T, hR, hS, hq0, hq1, hT0, hT1, hTU, hTW⟩ :=
        exists_traceForm_of_test w hw hP hPP U
      obtain ⟨x, hx⟩ := h R S q hR hS hq0 hq1
      refine ⟨x, ?_⟩
      have hT2 : T ^ 2 ≤ 1 := by nlinarith
      calc testPayoff P w U - testPayoff P w (V x)
          ≤ T ^ 2 * ‖traceForm R S q U‖ ^ 2 - T ^ 2 * ‖traceForm R S q (V x)‖ ^ 2 :=
            sub_le_sub hTU (hTW (V x))
        _ = T ^ 2 * (‖traceForm R S q U‖ ^ 2 - ‖traceForm R S q (V x)‖ ^ 2) := by ring
        _ ≤ T ^ 2 * c := mul_le_mul_of_nonneg_left hx (sq_nonneg T)
        _ ≤ c := by nlinarith
  refine ⟨p, hp0, hp1, diamondError_mixture_le_of_tests hU hV hp1 hc
    fun β _ _ w P hw hP hPP => hpS _ ⟨β, inferInstance, inferInstance, w, P, hw, hP, hPP, rfl⟩⟩

end NLQC.Core
