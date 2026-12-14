module

public import NLQC.Papers.BluhmBeyondClifford.AngleSplitting
public import NLQC.Math.BernoulliTail
public import NLQC.Core.Unitaries.PauliStrings

@[expose] public section

/-!
# From a non-trivial rotation back to `f`-measure`(I, H)`
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core NLQC.Math

variable {X Y : Type}

theorem hadVec_eq_zsign (i q : Fin 2) : hadVec i q = rt2 * zsign (i * q) := by
  fin_cases i <;> fin_cases q <;> simp [hadVec, zsign]

theorem prod_hadVec {m : ℕ} (i : Fin 2) (x : Fin m → Fin 2) :
    ∏ j, hadVec i (x j) = rt2 ^ m * zsign (i * ∑ j, x j) := by
  simp only [hadVec_eq_zsign, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum, zsign_sum]

/-- **The `|±⟩`-basis copy** `|±⟩ ↦ |±⟩^{⊗m}`. -/
noncomputable def pmCopy (m : ℕ) : Matrix (Fin m → Fin 2) (Fin 2) ℂ :=
  fun x q => ∑ i, (∏ j, hadVec i (x j)) * star (hadVec i q)

theorem sum_prod_star_mul_prod {m : ℕ} (a b : Fin m → Fin 2 → ℂ) :
    ∑ x : Fin m → Fin 2, star (∏ j, a j (x j)) * ∏ j, b j (x j) =
      ∏ j, ∑ y, star (a j y) * b j y := by
  rw [Fintype.prod_sum (fun j y => star (a j y) * b j y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]

theorem hadVec_inner (i i' : Fin 2) :
    ∑ y, star (hadVec i y) * hadVec i' y = if i = i' then 1 else 0 :=
  isONB_hadVec.2 i i'

theorem isIsometry_pmCopy {m : ℕ} (hm : 0 < m) : IsIsometry (pmCopy m) := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pmCopy, star_sum, star_mul',
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ i i', ∑ x : Fin m → Fin 2, star (∏ j, hadVec i (x j)) * hadVec i q *
      ((∏ j, hadVec i' (x j)) * star (hadVec i' q')) =
      hadVec i q * star (hadVec i' q') * (if i = i' then 1 else 0) := fun i i' => by
    have h := sum_prod_star_mul_prod (m := m) (fun _ => hadVec i) (fun _ => hadVec i')
    simp only [hadVec_inner] at h
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    have hp : (if i = i' then (1 : ℂ) else 0) ^ m = if i = i' then 1 else 0 := by
      split_ifs
      · exact one_pow m
      · exact zero_pow hm.ne'
    rw [hp] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.one_apply]
  exact hadVec_complete q q'

theorem star_pmCopy {m : ℕ} (x : Fin m → Fin 2) (q : Fin 2) :
    star (pmCopy m x q) = ∑ i, star (∏ j, hadVec i (x j)) * hadVec i q := by
  simp only [pmCopy, star_sum, star_mul', star_star]

/-- **Overlaps with `|±⟩`**: `⟨±|W† (⊗_j v_j) = ∏_j ⟨±|v_j⟩`, since `W|±⟩ = |±⟩^{⊗m}`. -/
theorem had_overlap_pmCopy {m : ℕ} (v : Fin m → Bool → Fin 2 → Fin 2 → ℂ) (b : Bool)
    (l : Fin m → Fin 2) (i : Fin 2) :
    ∑ q, star (hadVec i q) * combineVec v (pmCopy m) b l q =
      ∏ j, ∑ y, star (hadVec i y) * v j b (l j) y := by
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_pmCopy,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x : Fin m → Fin 2, ∑ q, ∑ i', star (hadVec i q) *
      (star (∏ j, hadVec i' (x j)) * hadVec i' q * ∏ j, v j b (l j) (x j)) =
      star (∏ j, hadVec i (x j)) * ∏ j, v j b (l j) (x j) := fun x => by
    rw [Finset.sum_comm]
    have : ∀ i', ∑ q, star (hadVec i q) * (star (∏ j, hadVec i' (x j)) * hadVec i' q *
        ∏ j, v j b (l j) (x j)) = (∑ q, star (hadVec i q) * hadVec i' q) *
          (star (∏ j, hadVec i' (x j)) * ∏ j, v j b (l j) (x j)) := fun i' => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    simp only [this, hadVec_inner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp only [e]
  exact sum_prod_star_mul_prod (fun _ => hadVec i) (fun j => v j b (l j))

/-- **`f = 0`**: the parity of the computational outcomes is a computational measurement. -/
theorem comp_orth_pmCopy {m : ℕ} (l : Fin m → Fin 2) (j : Fin 2) (hj : ∑ k, l k ≠ j) :
    ∑ q, star (compVec j q) *
      combineVec (fun _ : Fin m => fun _ : Bool => compVec) (pmCopy m) false l q = 0 := by
  have hc : ∀ x : Fin m → Fin 2, (∏ k, compVec (l k) (x k)) = if x = l then 1 else 0 :=
    fun x => by
      simp only [compVec, Finset.prod_boole, Finset.mem_univ, true_implies]
      congr 1
      exact propext ⟨fun h => funext h, fun h k => congrFun h k⟩
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hc, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun q _ hq => by simp [compVec, hq]) (by simp)]
  simp only [compVec, ↓reduceIte, star_one, one_mul, star_pmCopy, prod_hadVec]
  have hk : ∑ k, l k + j = 1 := by
    have : ∑ k, l k ≠ j := hj
    generalize ∑ k, l k = t at this ⊢
    fin_cases t <;> fin_cases j <;> simp_all
  rw [Fin.sum_univ_two]
  simp only [hadVec_eq_zsign, star_mul', star_pow, star_zsign, Complex.star_def]
  have hr : (starRingEnd ℂ) rt2 = rt2 := by simp [rt2]
  simp only [hr, zero_mul, zsign_zero, mul_one, one_mul]
  have h1 : zsign (∑ k, l k) * zsign j = -1 := by
    rw [← zsign_add, hk, zsign_one]
  linear_combination rt2 ^ m * rt2 * h1

/-- The `|±⟩`-overlaps of the `R_Y(θ)` basis: `|⟨+|R_Y(θ)|a⟩|²` is `p` for `a = 0` and `1 - p` for
`a = 1`, `p = (1 + sin θ)/2`; for `|-⟩` the roles are exchanged. -/
theorem ry_overlap_normSq (θ : ℝ) (i a : Fin 2) :
    ‖∑ y, star (hadVec i y) * ryVecs θ a y‖ ^ 2 =
      bernW (if i = 0 then (1 + Real.sin θ) / 2 else 1 - (1 + Real.sin θ) / 2) a := by
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, show 2 * (θ / 2) = θ by ring]
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have e : ∀ r : ℝ, ‖((Real.sqrt 2)⁻¹ * r : ℝ)‖ ^ 2 = r ^ 2 / 2 := fun r => by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, h2]
    ring
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · have : ∑ y, star (hadVec 0 y) * ryVecs θ 0 y =
        (((Real.sqrt 2)⁻¹ * (Real.cos (θ / 2) + Real.sin (θ / 2)) : ℝ) : ℂ) := by
      simp [hadVec, ryVecs, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    rw [this, Complex.norm_real, e]
    simp [bernW, hs]
    nlinarith
  · have : ∑ y, star (hadVec 0 y) * ryVecs θ 1 y =
        (((Real.sqrt 2)⁻¹ * (Real.cos (θ / 2) - Real.sin (θ / 2)) : ℝ) : ℂ) := by
      simp [hadVec, ryVecs, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    rw [this, Complex.norm_real, e]
    simp [bernW, hs]
    nlinarith
  · have : ∑ y, star (hadVec 1 y) * ryVecs θ 0 y =
        (((Real.sqrt 2)⁻¹ * (Real.cos (θ / 2) - Real.sin (θ / 2)) : ℝ) : ℂ) := by
      simp [hadVec, ryVecs, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    rw [this, Complex.norm_real, e]
    simp [bernW, hs]
    nlinarith
  · have : ∑ y, star (hadVec 1 y) * ryVecs θ 1 y =
        (((Real.sqrt 2)⁻¹ * (-(Real.sin (θ / 2) + Real.cos (θ / 2))) : ℝ) : ℂ) := by
      simp [hadVec, ryVecs, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
      ring
    rw [this, Complex.norm_real, e]
    simp [bernW, hs]
    nlinarith

/-- The output rule: the parity for `f = 0`, the majority (`0` iff more than half of the
outcomes are `0`) for `f = 1`. -/
noncomputable def backOut (m : ℕ) (b : Bool) (l : Fin m → Fin 2) : Fin 2 :=
  if b then (if (m : ℝ) < 2 * zeroCount l then 0 else 1) else ∑ k, l k

/-- **The construction of `lemma:backtofH`**, from `m ≥ 1` oracles. -/
noncomputable def backToH {m : ℕ} (hm : 0 < m)
    (P : Fin m → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (f : X → Y → Bool) :
    ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  combine P (pmCopy m) (isIsometry_pmCopy hm) (backOut m) f

theorem normSq_prod_overlap {m : ℕ} (θ : ℝ) (l : Fin m → Fin 2) (i : Fin 2) :
    ‖∏ j, ∑ y, star (hadVec i y) * ryVecs θ (l j) y‖ ^ 2 =
      bernProd (if i = 0 then (1 + Real.sin θ) / 2 else 1 - (1 + Real.sin θ) / 2) l := by
  rw [norm_prod, ← Finset.prod_pow]
  simp only [ry_overlap_normSq, bernProd]

/-- **`lemma:backtofH`**: for `sin θ > 0` and `m ≥ 1`, `m` copies of `f`-measure`(I, R_Y(θ))`
protocols with errors `δ_j` give `f`-measure`(I, H)` with error `Σ_j δ_j + 2/(sin θ √m)`. -/
theorem backToH_implements {θ : ℝ} (hθ : 0 < Real.sin θ) {m : ℕ} (hm : 0 < m)
    {P : Fin m → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {δ : Fin m → ℝ} (hP : ∀ j, ImplementsControlled (P j) f (ryTask θ) (δ j)) :
    ImplementsControlled (backToH hm P f) f hTask
      (∑ j, δ j + 2 / (Real.sin θ * Real.sqrt m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hε0 : 0 ≤ 2 / (Real.sin θ * Real.sqrt m) := by positivity
  refine combine_implements_approx (isIsometry_pmCopy hm) (v := fun _ => ryPair θ)
    (fun _ b => isONB_ryPair θ b) hP isONB_hPair ?_ ?_
  · intro b i
    cases b
    · refine ⟨fun k => if k = ⟨0, hm⟩ then i else 0, ?_⟩
      simp [backOut, Finset.sum_ite_eq']
    · fin_cases i
      · refine ⟨fun _ => 0, ?_⟩
        simp [backOut, zeroCount]
        linarith
      · refine ⟨fun _ => 1, ?_⟩
        simp [backOut, zeroCount]
  intro b
  cases b
  · have hw := weight_eq_one_of_orth (isIsometry_pmCopy hm) (out := backOut m)
      (fun _ b => isONB_ryPair θ b) isONB_hPair false (fun l i hl => by
        have e : combineVec (fun _ => ryPair θ) (pmCopy m) false l =
            combineVec (fun _ _ => compVec) (pmCopy m) false l := rfl
        rw [e]
        exact comp_orth_pmCopy l i hl)
    simp only [hw, sub_self, Finset.sum_const_zero, mul_zero, Real.sqrt_zero]
    exact hε0
  · -- the weights are Bernoulli probabilities
    set p : ℝ := (1 + Real.sin θ) / 2 with hp
    have hp0 : 0 ≤ p := by have := Real.neg_one_le_sin θ; rw [hp]; linarith
    have hp1 : p ≤ 1 := by have := Real.sin_le_one θ; rw [hp]; linarith
    have hd : 0 < p - 1 / 2 := by rw [hp]; linarith
    have hw : ∀ i, (∑ l, if backOut m true l = i then
        ‖∑ q, star (hPair true i q) * combineVec (fun _ => ryPair θ) (pmCopy m) true l q‖ ^ 2
          else 0) =
        ∑ l, if backOut m true l = i then
          bernProd (if i = 0 then p else 1 - p) l else 0 := fun i => by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : backOut m true l = i
      · simp only [h, ↓reduceIte, hPair]
        rw [had_overlap_pmCopy]
        have := normSq_prod_overlap θ l i
        rw [← hp] at this
        simpa [ryPair] using this
      · simp only [h, ↓reduceIte]
    have hsplit : ∀ q : ℝ, ∀ i : Fin 2, 1 - (∑ l, if backOut m true l = i then
        bernProd q l else 0) = ∑ l ∈ Finset.univ.filter (fun l => backOut m true l ≠ i),
          bernProd q l := fun q i => by
      rw [← sum_bernProd q m, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp_all
    have t0 : (∑ l ∈ Finset.univ.filter (fun l => backOut m true l ≠ 0), bernProd p l) ≤
        p * (1 - p) / (m * (p - 1 / 2) ^ 2) := by
      refine sum_bernProd_le_of_deviation hp0 hp1 hm hd _ fun l hl => ?_
      have hl' : ¬ (m : ℝ) < 2 * zeroCount l := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, backOut, ↓reduceIte] at hl
        intro h
        exact hl (by simp [h])
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    have t1 : (∑ l ∈ Finset.univ.filter (fun l => backOut m true l ≠ 1), bernProd (1 - p) l) ≤
        p * (1 - p) / (m * (p - 1 / 2) ^ 2) := by
      have := sum_bernProd_le_of_deviation (p := 1 - p) (by linarith) (by linarith) hm hd
        (Finset.univ.filter (fun l => backOut m true l ≠ 1)) fun l hl => by
          have hl' : (m : ℝ) < 2 * zeroCount l := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, backOut, ↓reduceIte] at hl
            by_contra h
            exact hl (by simp [h])
          refine le_trans ?_ (le_abs_self _)
          linarith
      calc _ ≤ (1 - p) * (1 - (1 - p)) / (m * (p - 1 / 2) ^ 2) := this
        _ = p * (1 - p) / (m * (p - 1 / 2) ^ 2) := by ring
    have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hpd : p - 1 / 2 = Real.sin θ / 2 := by rw [hp]; ring
    have hsum : 2 * ∑ i : Fin 2, (1 - ∑ l, if backOut m true l = i then
        ‖∑ q, star (hPair true i q) * combineVec (fun _ => ryPair θ) (pmCopy m) true l q‖ ^ 2
          else 0) ≤ (2 / (Real.sin θ * Real.sqrt m)) ^ 2 := by
      have e0 : 1 - (∑ l, if backOut m true l = 0 then
          ‖∑ q, star (hPair true 0 q) * combineVec (fun _ => ryPair θ) (pmCopy m) true l q‖ ^ 2
            else 0) = ∑ l ∈ Finset.univ.filter (fun l => backOut m true l ≠ 0), bernProd p l := by
        rw [hw, ← hsplit]
        simp
      have e1 : 1 - (∑ l, if backOut m true l = 1 then
          ‖∑ q, star (hPair true 1 q) * combineVec (fun _ => ryPair θ) (pmCopy m) true l q‖ ^ 2
            else 0) =
          ∑ l ∈ Finset.univ.filter (fun l => backOut m true l ≠ 1), bernProd (1 - p) l := by
        rw [hw, ← hsplit]
        simp
      rw [Fin.sum_univ_two, e0, e1]
      have hb : p * (1 - p) / (m * (p - 1 / 2) ^ 2) ≤ 1 / (m * Real.sin θ ^ 2) := by
        rw [hpd, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ m * Real.sin θ ^ 2)]
      have hsq : (2 / (Real.sin θ * Real.sqrt m)) ^ 2 = 4 / (m * Real.sin θ ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hmR.le]
        ring
      rw [hsq]
      have : 4 / (m * Real.sin θ ^ 2) = 2 * (2 * (1 / (m * Real.sin θ ^ 2))) := by ring
      rw [this]
      linarith
    calc √(2 * ∑ i : Fin 2, (1 - ∑ l, if backOut m true l = i then
          ‖∑ q, star (hPair true i q) *
            combineVec (fun _ => ryPair θ) (pmCopy m) true l q‖ ^ 2 else 0))
        ≤ √((2 / (Real.sin θ * Real.sqrt m)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 2 / (Real.sin θ * Real.sqrt m) := Real.sqrt_sq hε0

end NLQC.Papers.BluhmBeyondClifford
