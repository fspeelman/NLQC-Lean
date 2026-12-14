module

public import NLQC.Papers.YuControlled.GivensOrder

@[expose] public section

/-!
# [Yu, Lemma 2] fails for the corrected `R̃_m` in dimension three
-/

namespace NLQC.Papers.YuControlled

open Matrix NLQC NLQC.Core NLQC.Math Complex

/-! ## The letters as Gaussian-integer matrices -/

/-- `√5 · lpsGen a`, a matrix of Gaussian integers. -/
def lpsInt : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 2 * I; 2 * I, 1], !![1, 2; -2, 1], !![1 + 2 * I, 0; 0, 1 - 2 * I],
    !![1, -2 * I; -2 * I, 1], !![1, -2; 2, 1], !![1 - 2 * I, 0; 0, 1 + 2 * I]]

theorem lpsGen_eq_smul (a : Fin 6) : lpsGen a = ((Real.sqrt 5 : ℂ)⁻¹) • lpsInt a := by
  fin_cases a
  · rfl
  · rfl
  · rfl
  all_goals
    simp only [lpsGen, lpsInt, lpsV₁, lpsV₂, lpsV₃, star_smul, star_sqrt_five_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_apply, Complex.ext_iff]

theorem sum_lpsGen_mul_star (x y z t : Fin 2) :
    ∑ a, lpsGen a x y * star (lpsGen a z t) = (∑ a, lpsInt a x y * star (lpsInt a z t)) / 5 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lpsGen_eq_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, star_mul',
    star_sqrt_five_inv]
  calc (Real.sqrt 5 : ℂ)⁻¹ * lpsInt a x y * ((Real.sqrt 5 : ℂ)⁻¹ * star (lpsInt a z t))
      = lpsInt a x y * star (lpsInt a z t) * ((Real.sqrt 5 : ℂ)⁻¹ * (Real.sqrt 5 : ℂ)⁻¹) := by
        ring
    _ = _ := by rw [sqrt_five_inv_sq]; ring

/-- The letter averages `∑ₐ g_{xy} ḡ_{zt}` used in the recursions (times `6`). -/
theorem lps_letter_sums :
    ∑ a, lpsGen a 0 0 * star (lpsGen a 0 0) = 14 / 5 ∧
    ∑ a, lpsGen a 0 1 * star (lpsGen a 0 1) = 16 / 5 ∧
    ∑ a, lpsGen a 0 0 * star (lpsGen a 0 1) = 0 ∧
    ∑ a, lpsGen a 0 1 * star (lpsGen a 0 0) = 0 ∧
    ∑ a, lpsGen a 0 0 * star (lpsGen a 1 0) = 0 ∧
    ∑ a, lpsGen a 0 0 * star (lpsGen a 1 1) = -2 / 5 ∧
    ∑ a, lpsGen a 0 1 * star (lpsGen a 1 0) = 0 ∧
    ∑ a, lpsGen a 0 1 * star (lpsGen a 1 1) = 0 := by
  simp only [sum_lpsGen_mul_star]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [lpsInt, Fin.sum_univ_succ, Complex.ext_iff] <;> norm_num

/-- Bilinear expansion of a letter average. -/
theorem sum_bilin_fin_six (f₁ f₂ h₁ h₂ : Fin 6 → ℂ) (x y z u : ℂ) :
    ∑ a, (f₁ a * x + f₂ a * y) * star (h₁ a * z + h₂ a * u) =
      (∑ a, f₁ a * star (h₁ a)) * (x * star z) + (∑ a, f₁ a * star (h₂ a)) * (x * star u) +
      (∑ a, f₂ a * star (h₁ a)) * (y * star z) + (∑ a, f₂ a * star (h₂ a)) * (y * star u) := by
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [star_add, star_mul']
  ring

/-! ## Second moments of words -/

theorem lpsWord_cons {m : ℕ} (a : Fin 6) (t : Fin m → Fin 6) :
    lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) = lpsGen a * lpsWord t := by
  simp [lpsWord, List.ofFn_succ]

theorem lpsWord_zero (w : Fin 0 → Fin 6) : lpsWord w = 1 := by
  simp [lpsWord]

theorem sum_fun_succ {m : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (m + 1) → Fin 6) → M) :
    ∑ w, F w = ∑ a, ∑ t : Fin m → Fin 6, F (Fin.cons a t) := by
  rw [← (Fin.consEquiv fun _ => Fin 6).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Unitarity relations used for the recursions. -/
theorem lpsWord_unitary_relations {m : ℕ} (w : Fin m → Fin 6) :
    lpsWord w 1 0 * star (lpsWord w 1 0) = 1 - lpsWord w 0 0 * star (lpsWord w 0 0) ∧
    lpsWord w 0 1 * star (lpsWord w 0 1) = 1 - lpsWord w 0 0 * star (lpsWord w 0 0) ∧
    lpsWord w 1 0 * star (lpsWord w 1 1) = -(lpsWord w 0 0 * star (lpsWord w 0 1)) ∧
    lpsWord w 0 1 * star (lpsWord w 1 1) = -(lpsWord w 0 0 * star (lpsWord w 1 0)) := by
  have hU := (mem_specialUnitaryGroup_iff.mp (lpsWord_mem_specialUnitaryGroup w)).1
  have h1 := (mem_unitaryGroup_iff').mp hU
  have h2 := (mem_unitaryGroup_iff).mp hU
  have e00 := congrFun (congrFun h1 0) 0
  have e01 := congrFun (congrFun h1 1) 0
  have f00 := congrFun (congrFun h2 0) 0
  have f01 := congrFun (congrFun h2 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, one_apply_eq] at e00 e01 f00 f01
  simp only [one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at e01 f01
  refine ⟨by linear_combination e00, by linear_combination f00, by linear_combination e01,
    by linear_combination f01⟩

theorem lpsGen_mul_apply (a : Fin 6) (W : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (lpsGen a * W) i j = lpsGen a i 0 * W 0 j + lpsGen a i 1 * W 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- One letter step of a second moment: `∑ₐ (gW)_{0j} (gW)_{xy}^*` for `W = lpsWord t`. -/
theorem sum_lpsWord_cons_mul_star {m : ℕ} (t : Fin m → Fin 6) (j x y : Fin 2) :
    ∑ a, lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 0 j *
        star (lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) x y) =
      (∑ a, lpsGen a 0 0 * star (lpsGen a x 0)) * (lpsWord t 0 j * star (lpsWord t 0 y)) +
      (∑ a, lpsGen a 0 0 * star (lpsGen a x 1)) * (lpsWord t 0 j * star (lpsWord t 1 y)) +
      (∑ a, lpsGen a 0 1 * star (lpsGen a x 0)) * (lpsWord t 1 j * star (lpsWord t 0 y)) +
      (∑ a, lpsGen a 0 1 * star (lpsGen a x 1)) * (lpsWord t 1 j * star (lpsWord t 1 y)) := by
  simp only [lpsWord_cons, lpsGen_mul_apply]
  exact sum_bilin_fin_six (fun a => lpsGen a 0 0) (fun a => lpsGen a 0 1)
    (fun a => lpsGen a x 0) (fun a => lpsGen a x 1) _ _ _ _

theorem sum_lpsWord_zero_zero_mul_star_zero_one (m : ℕ) :
    ∑ w : Fin m → Fin 6, lpsWord w 0 0 * star (lpsWord w 0 1) = 0 := by
  induction m with
  | zero => simp [lpsWord_zero]
  | succ m ih =>
    obtain ⟨s00, s11, s01, s10, -⟩ := lps_letter_sums
    rw [sum_fun_succ, Finset.sum_comm]
    have key : ∀ t : Fin m → Fin 6, ∑ a, lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 0 0 *
        star (lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 0 1) =
          -(2 / 5) * (lpsWord t 0 0 * star (lpsWord t 0 1)) := by
      intro t
      obtain ⟨-, -, r1, -⟩ := lpsWord_unitary_relations t
      rw [sum_lpsWord_cons_mul_star, s00, s01, s10, s11, r1]
      ring
    rw [Finset.sum_congr rfl fun t _ => key t, ← Finset.mul_sum, ih, mul_zero]

theorem sum_lpsWord_zero_zero_mul_star_one_zero (m : ℕ) :
    ∑ w : Fin m → Fin 6, lpsWord w 0 0 * star (lpsWord w 1 0) = 0 := by
  induction m with
  | zero => simp [lpsWord_zero]
  | succ m ih =>
    obtain ⟨-, -, -, -, c00, c01, c10, c11⟩ := lps_letter_sums
    rw [sum_fun_succ, Finset.sum_comm]
    have key : ∀ t : Fin m → Fin 6, ∑ a, lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 0 0 *
        star (lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 1 0) =
          -(2 / 5) * (lpsWord t 0 0 * star (lpsWord t 1 0)) := by
      intro t
      rw [sum_lpsWord_cons_mul_star, c00, c01, c10, c11]
      ring
    rw [Finset.sum_congr rfl fun t _ => key t, ← Finset.mul_sum, ih, mul_zero]

/-- `∑_W |W₀₀|² = 6^m (1 + (−1/15)^m) / 2` over the words of length `m`. -/
theorem sum_lpsWord_zero_zero_mul_star (m : ℕ) :
    ∑ w : Fin m → Fin 6, lpsWord w 0 0 * star (lpsWord w 0 0) =
      6 ^ m * (1 + (-1 / 15 : ℂ) ^ m) / 2 := by
  induction m with
  | zero => simp [lpsWord_zero]
  | succ m ih =>
    obtain ⟨s00, s11, s01, s10, -⟩ := lps_letter_sums
    rw [sum_fun_succ, Finset.sum_comm]
    have key : ∀ t : Fin m → Fin 6, ∑ a, lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 0 0 *
        star (lpsWord (Fin.cons a t : Fin (m + 1) → Fin 6) 0 0) =
          16 / 5 - 2 / 5 * (lpsWord t 0 0 * star (lpsWord t 0 0)) := by
      intro t
      obtain ⟨r0, -, -, -⟩ := lpsWord_unitary_relations t
      rw [sum_lpsWord_cons_mul_star, s00, s01, s10, s11, r0]
      ring
    rw [Finset.sum_congr rfl fun t _ => key t, Finset.sum_sub_distrib, ← Finset.mul_sum, ih]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-! ## Dimension three: the corrected product and its first row and column -/

theorem givensIndex_three : givensIndex 3 = [(0, 1), (0, 0), (1, 1)] := by decide

/-- In dimension three, `P = β₃(B) β₂(A) β₃(C)` with `B, A, C` the words at the factors
`(0, 1), (0, 0), (1, 1)` (numbered from `0`). -/
theorem yuCorrProduct_three {m : ℕ} (w : Fin (givensIndex 3).length → Fin m → Fin 6) :
    yuCorrProduct w = adjTwoLevel 3 1 (lpsWord (w ⟨0, by decide⟩)) *
      adjTwoLevel 3 0 (lpsWord (w ⟨1, by decide⟩)) *
      adjTwoLevel 3 1 (lpsWord (w ⟨2, by decide⟩)) := by
  rw [yuCorrProduct]
  change (List.ofFn (n := 3) fun t => adjTwoLevel 3 ((givensIndex 3).get t).2
    (lpsWord (w t))).prod = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one,
    Matrix.mul_assoc]
  rfl

section Three

variable {m : ℕ}

/-- The word `B` at the factor `(0, 1)` of an index in dimension three. -/
noncomputable def yuThreeB (w : Fin (givensIndex 3).length → Fin m → Fin 6) :
    Matrix (Fin 2) (Fin 2) ℂ := lpsWord (w ⟨0, by decide⟩)

/-- The word `A` at the factor `(0, 0)`. -/
noncomputable def yuThreeA (w : Fin (givensIndex 3).length → Fin m → Fin 6) :
    Matrix (Fin 2) (Fin 2) ℂ := lpsWord (w ⟨1, by decide⟩)

/-- The word `C` at the factor `(1, 1)`. -/
noncomputable def yuThreeC (w : Fin (givensIndex 3).length → Fin m → Fin 6) :
    Matrix (Fin 2) (Fin 2) ℂ := lpsWord (w ⟨2, by decide⟩)

/-- First row and column of the corrected product in dimension three. -/
theorem yuCorrProduct_three_entries (w : Fin (givensIndex 3).length → Fin m → Fin 6) :
    yuCorrProduct w 0 0 = yuThreeA w 0 0 ∧
    yuCorrProduct w 0 1 = yuThreeA w 0 1 * yuThreeC w 0 0 ∧
    yuCorrProduct w 0 2 = yuThreeA w 0 1 * yuThreeC w 0 1 ∧
    yuCorrProduct w 1 0 = yuThreeA w 1 0 * yuThreeB w 0 0 ∧
    yuCorrProduct w 2 0 = yuThreeA w 1 0 * yuThreeB w 1 0 := by
  set A := yuThreeA w
  set B := yuThreeB w
  set C := yuThreeC w
  have hP : yuCorrProduct w = adjTwoLevel 3 1 B * adjTwoLevel 3 0 A * adjTwoLevel 3 1 C :=
    yuCorrProduct_three w
  have r0B : Pi.single (0 : Fin 3) (1 : ℂ) ᵥ* adjTwoLevel 3 1 B = Pi.single 0 1 :=
    single_vecMul_adjTwoLevel_of_notMem B (Or.inl (by decide))
  have r0C : Pi.single (0 : Fin 3) (1 : ℂ) ᵥ* adjTwoLevel 3 1 C = Pi.single 0 1 :=
    single_vecMul_adjTwoLevel_of_notMem C (Or.inl (by decide))
  have r0A : Pi.single (0 : Fin 3) (1 : ℂ) ᵥ* adjTwoLevel 3 0 A =
      A 0 0 • Pi.single 0 1 + A 0 1 • Pi.single 1 1 :=
    single_vecMul_adjTwoLevel_left (d := 3) (i := 0) (by norm_num) A
  have r1C : Pi.single (1 : Fin 3) (1 : ℂ) ᵥ* adjTwoLevel 3 1 C =
      C 0 0 • Pi.single 1 1 + C 0 1 • Pi.single 2 1 :=
    single_vecMul_adjTwoLevel_left (d := 3) (i := 1) (by norm_num) C
  have c0C : adjTwoLevel 3 1 C *ᵥ Pi.single (0 : Fin 3) (1 : ℂ) = Pi.single 0 1 :=
    adjTwoLevel_mulVec_single_of_notMem C (Or.inl (by decide))
  have c0B : adjTwoLevel 3 1 B *ᵥ Pi.single (0 : Fin 3) (1 : ℂ) = Pi.single 0 1 :=
    adjTwoLevel_mulVec_single_of_notMem B (Or.inl (by decide))
  have c0A : adjTwoLevel 3 0 A *ᵥ Pi.single (0 : Fin 3) (1 : ℂ) =
      A 0 0 • Pi.single 0 1 + A 1 0 • Pi.single 1 1 :=
    adjTwoLevel_mulVec_single_left (d := 3) (i := 0) (by norm_num) A
  have c1B : adjTwoLevel 3 1 B *ᵥ Pi.single (1 : Fin 3) (1 : ℂ) =
      B 0 0 • Pi.single 1 1 + B 1 0 • Pi.single 2 1 :=
    adjTwoLevel_mulVec_single_left (d := 3) (i := 1) (by norm_num) B
  have hrow : Pi.single (0 : Fin 3) (1 : ℂ) ᵥ* yuCorrProduct w =
      A 0 0 • Pi.single 0 1 + A 0 1 • (C 0 0 • Pi.single 1 1 + C 0 1 • Pi.single 2 1) := by
    rw [hP, ← vecMul_vecMul, ← vecMul_vecMul, r0B, r0A, add_vecMul, smul_vecMul, smul_vecMul,
      r0C, r1C]
  have hcol : yuCorrProduct w *ᵥ Pi.single (0 : Fin 3) (1 : ℂ) =
      A 0 0 • Pi.single 0 1 + A 1 0 • (B 0 0 • Pi.single 1 1 + B 1 0 • Pi.single 2 1) := by
    rw [hP, ← mulVec_mulVec, c0C, ← mulVec_mulVec, c0A, mulVec_add, mulVec_smul, mulVec_smul,
      c0B, c1B]
  have er : ∀ c, yuCorrProduct w 0 c = (Pi.single (0 : Fin 3) (1 : ℂ) ᵥ* yuCorrProduct w) c :=
    fun c => by rw [single_one_vecMul]; rfl
  have ec : ∀ c, yuCorrProduct w c 0 = (yuCorrProduct w *ᵥ Pi.single (0 : Fin 3) (1 : ℂ)) c :=
    fun c => by rw [mulVec_single_one]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [er, hrow]; simp
  · rw [er, hrow]; simp
  · rw [er, hrow]; simp
  · rw [ec, hcol]; simp
  · rw [ec, hcol]; simp

/-- Sums over the index of a product of functions of the three words factor. -/
theorem sum_yuThree (f g h : Matrix (Fin 2) (Fin 2) ℂ → ℂ) :
    ∑ w : Fin (givensIndex 3).length → Fin m → Fin 6,
        f (yuThreeB w) * g (yuThreeA w) * h (yuThreeC w) =
      (∑ v : Fin m → Fin 6, f (lpsWord v)) * (∑ v : Fin m → Fin 6, g (lpsWord v)) *
        (∑ v : Fin m → Fin 6, h (lpsWord v)) := by
  have := Fintype.prod_sum (ι := Fin 3) (κ := fun _ => Fin m → Fin 6)
    (fun i v => (![f, g, h] i) (lpsWord v))
  rw [Fin.prod_univ_three] at this
  simp only [Fin.prod_univ_three] at this
  exact this.symm

/-- The word sums entering the dimension-three moments. -/
theorem lps_word_sums (m : ℕ) :
    ∑ _v : Fin m → Fin 6, (1 : ℂ) = 6 ^ m ∧
    ∑ v : Fin m → Fin 6, lpsWord v 0 1 * star (lpsWord v 0 1) =
      6 ^ m - 6 ^ m * (1 + (-1 / 15 : ℂ) ^ m) / 2 ∧
    ∑ v : Fin m → Fin 6, lpsWord v 1 0 * star (lpsWord v 1 0) =
      6 ^ m - 6 ^ m * (1 + (-1 / 15 : ℂ) ^ m) / 2 ∧
    ∑ v : Fin m → Fin 6, lpsWord v 0 1 * star (lpsWord v 0 0) = 0 ∧
    ∑ v : Fin m → Fin 6, lpsWord v 1 0 * star (lpsWord v 0 0) = 0 := by
  have h1 : ∑ _v : Fin m → Fin 6, (1 : ℂ) = 6 ^ m := by simp
  have hS := sum_lpsWord_zero_zero_mul_star m
  have hX := sum_lpsWord_zero_zero_mul_star_zero_one m
  have hY := sum_lpsWord_zero_zero_mul_star_one_zero m
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun v _ => (lpsWord_unitary_relations v).2.1, Finset.sum_sub_distrib,
      h1, hS]
  · rw [Finset.sum_congr rfl fun v _ => (lpsWord_unitary_relations v).1, Finset.sum_sub_distrib,
      h1, hS]
  · have := congrArg star hX
    rw [star_sum, star_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul', star_star, mul_comm]
  · have := congrArg star hY
    rw [star_sum, star_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul', star_star, mul_comm]

/-- `T = 6^m`, the number of words of length `m`. -/
noncomputable def yuT (m : ℕ) : ℂ := 6 ^ m

/-- `S = ∑_W |W₀₀|² = 6^m (1 + (−1/15)^m) / 2`. -/
noncomputable def yuS (m : ℕ) : ℂ := 6 ^ m * (1 + (-1 / 15 : ℂ) ^ m) / 2

/-- Row second moments `∑_w P_{0c} P̄_{0c'}` of the corrected products (`d = 3`). -/
noncomputable def yuThreeRowMoment (m : ℕ) (c c' : Fin 3) : ℂ :=
  ∑ w : Fin (givensIndex 3).length → Fin m → Fin 6,
    yuCorrProduct w 0 c * star (yuCorrProduct w 0 c')

/-- Column second moments `∑_w P_{c0} P̄_{c'0}`. -/
noncomputable def yuThreeColMoment (m : ℕ) (c c' : Fin 3) : ℂ :=
  ∑ w : Fin (givensIndex 3).length → Fin m → Fin 6,
    yuCorrProduct w c 0 * star (yuCorrProduct w c' 0)

theorem yuThreeRowMoment_swap (m : ℕ) (c c' : Fin 3) :
    yuThreeRowMoment m c' c = star (yuThreeRowMoment m c c') := by
  rw [yuThreeRowMoment, yuThreeRowMoment, star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [star_mul', star_star, mul_comm]

theorem yuThreeColMoment_swap (m : ℕ) (c c' : Fin 3) :
    yuThreeColMoment m c' c = star (yuThreeColMoment m c c') := by
  rw [yuThreeColMoment, yuThreeColMoment, star_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [star_mul', star_star, mul_comm]

/-- `sum_yuThree` for a summand given pointwise as a product. -/
theorem sum_yuThree' (F : (Fin (givensIndex 3).length → Fin m → Fin 6) → ℂ)
    (f g h : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hF : ∀ w, F w = f (yuThreeB w) * g (yuThreeA w) * h (yuThreeC w)) :
    ∑ w, F w = (∑ v : Fin m → Fin 6, f (lpsWord v)) * (∑ v : Fin m → Fin 6, g (lpsWord v)) *
      (∑ v : Fin m → Fin 6, h (lpsWord v)) :=
  (Finset.sum_congr rfl fun w _ => hF w).trans (sum_yuThree f g h)

/-- The row and column second moments: diagonal `(T²S, TS(T − S), T(T − S)²)` with
`T = 6^m`, `S = 6^m (1 + (−1/15)^m)/2`, and vanishing off the diagonal. -/
theorem yuThree_moments (m : ℕ) :
    yuThreeRowMoment m 0 0 = yuT m * yuS m * yuT m ∧
    yuThreeRowMoment m 1 1 = yuT m * (yuT m - yuS m) * yuS m ∧
    yuThreeRowMoment m 2 2 = yuT m * (yuT m - yuS m) * (yuT m - yuS m) ∧
    yuThreeRowMoment m 0 1 = 0 ∧ yuThreeRowMoment m 0 2 = 0 ∧ yuThreeRowMoment m 1 2 = 0 ∧
    yuThreeColMoment m 0 0 = yuT m * yuS m * yuT m ∧
    yuThreeColMoment m 1 1 = yuS m * (yuT m - yuS m) * yuT m ∧
    yuThreeColMoment m 2 2 = (yuT m - yuS m) * (yuT m - yuS m) * yuT m ∧
    yuThreeColMoment m 0 1 = 0 ∧ yuThreeColMoment m 0 2 = 0 ∧ yuThreeColMoment m 1 2 = 0 := by
  unfold yuT yuS
  obtain ⟨h1, h01, h10, -, -⟩ := lps_word_sums m
  have hS := sum_lpsWord_zero_zero_mul_star m
  have hX := sum_lpsWord_zero_zero_mul_star_zero_one m
  have hY := sum_lpsWord_zero_zero_mul_star_one_zero m
  have E := yuCorrProduct_three_entries (m := m)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yuThreeRowMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 0 * star (W 0 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).1]
      ring
    · rw [h1, hS]
  · rw [yuThreeRowMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 1 * star (W 0 1))
      (fun W => W 0 0 * star (W 0 0)) fun w => ?_).trans ?_
    · rw [(E w).2.1, star_mul']
      ring
    · rw [h1, h01, hS]
  · rw [yuThreeRowMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 1 * star (W 0 1))
      (fun W => W 0 1 * star (W 0 1)) fun w => ?_).trans ?_
    · rw [(E w).2.2.1, star_mul']
      ring
    · rw [h1, h01]
  · rw [yuThreeRowMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 0 * star (W 0 1))
      (fun W => star (W 0 0)) fun w => ?_).trans ?_
    · rw [(E w).1, (E w).2.1, star_mul']
      ring
    · rw [hX]
      ring
  · rw [yuThreeRowMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 0 * star (W 0 1))
      (fun W => star (W 0 1)) fun w => ?_).trans ?_
    · rw [(E w).1, (E w).2.2.1, star_mul']
      ring
    · rw [hX]
      ring
  · rw [yuThreeRowMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 1 * star (W 0 1))
      (fun W => W 0 0 * star (W 0 1)) fun w => ?_).trans ?_
    · rw [(E w).2.1, (E w).2.2.1, star_mul']
      ring
    · rw [hX]
      ring
  · rw [yuThreeColMoment]
    refine (sum_yuThree' _
      (fun _ => 1) (fun W => W 0 0 * star (W 0 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).1]
      ring
    · rw [h1, hS]
  · rw [yuThreeColMoment]
    refine (sum_yuThree' _
      (fun W => W 0 0 * star (W 0 0)) (fun W => W 1 0 * star (W 1 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).2.2.2.1, star_mul']
      ring
    · rw [h1, h10, hS]
  · rw [yuThreeColMoment]
    refine (sum_yuThree' _
      (fun W => W 1 0 * star (W 1 0)) (fun W => W 1 0 * star (W 1 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).2.2.2.2, star_mul']
      ring
    · rw [h1, h10]
  · rw [yuThreeColMoment]
    refine (sum_yuThree' _
      (fun W => star (W 0 0)) (fun W => W 0 0 * star (W 1 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).1, (E w).2.2.2.1, star_mul']
      ring
    · rw [hY]
      ring
  · rw [yuThreeColMoment]
    refine (sum_yuThree' _
      (fun W => star (W 1 0)) (fun W => W 0 0 * star (W 1 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).1, (E w).2.2.2.2, star_mul']
      ring
    · rw [hY]
      ring
  · rw [yuThreeColMoment]
    refine (sum_yuThree' _
      (fun W => W 0 0 * star (W 1 0)) (fun W => W 1 0 * star (W 1 0))
      (fun _ => 1) fun w => ?_).trans ?_
    · rw [(E w).2.2.2.1, (E w).2.2.2.2, star_mul']
      ring
    · rw [hY]
      ring

end Three

/-! ## The `(0, 0)` statistic on `R̃_m` and on its products -/

section Family

variable {m : ℕ}

theorem sum_yuCorrIndex_three {M : Type*} [AddCommMonoid M] (F : YuCorrIndex 3 m → M) :
    ∑ k, F k = ∑ w, F (false, w) + ∑ w, F (true, w) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

theorem sum_yuCorrFamily_three_row (c c' : Fin 3) :
    ∑ k, yuCorrFamily 3 m k 0 c * star (yuCorrFamily 3 m k 0 c') =
      yuThreeRowMoment m c c' + star (yuThreeColMoment m c c') := by
  rw [sum_yuCorrIndex_three, yuThreeColMoment, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [yuCorrFamily, ↓reduceIte, star_apply, star_mul', star_star]

theorem sum_yuCorrFamily_three_col (c c' : Fin 3) :
    ∑ k, yuCorrFamily 3 m k c 0 * star (yuCorrFamily 3 m k c' 0) =
      yuThreeColMoment m c c' + star (yuThreeRowMoment m c c') := by
  rw [sum_yuCorrIndex_three, yuThreeRowMoment, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [yuCorrFamily, ↓reduceIte, star_apply, star_mul', star_star]

/-- The `(0, 0)` statistic: `∑_k |V_k₀₀|² = 2T²S` and
`∑_l ∑_k |(V_l V_k)₀₀|² = (2T²S)² + (2TS(T − S))² + (2T(T − S)²)²` over `R̃_m` (`d = 3`),
with `T = 6^m`, `S = 6^m (1 + (−1/15)^m)/2`. -/
theorem yuCorrFamily_three_statistic (m : ℕ) :
    ∑ k, yuCorrFamily 3 m k 0 0 * star (yuCorrFamily 3 m k 0 0) = 2 * yuT m ^ 2 * yuS m ∧
    ∑ l, ∑ k, (yuCorrFamily 3 m l * yuCorrFamily 3 m k) 0 0 *
        star ((yuCorrFamily 3 m l * yuCorrFamily 3 m k) 0 0) =
      (2 * yuT m ^ 2 * yuS m) ^ 2 + (2 * yuT m * yuS m * (yuT m - yuS m)) ^ 2 +
        (2 * yuT m * (yuT m - yuS m) ^ 2) ^ 2 := by
  obtain ⟨r00, r11, r22, r01, r02, r12, c00, c11, c22, c01, c02, c12⟩ := yuThree_moments m
  have hL : ∀ c c', ∑ k, yuCorrFamily 3 m k 0 c * star (yuCorrFamily 3 m k 0 c') =
      if c = c' then ![2 * yuT m ^ 2 * yuS m, 2 * yuT m * yuS m * (yuT m - yuS m),
        2 * yuT m * (yuT m - yuS m) ^ 2] c else 0 := by
    intro c c'
    rw [sum_yuCorrFamily_three_row]
    fin_cases c <;> fin_cases c' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq] <;>
      simp (config := { failIfUnchanged := false }) only [yuThreeRowMoment_swap m 0 1,
        yuThreeRowMoment_swap m 0 2, yuThreeRowMoment_swap m 1 2, yuThreeColMoment_swap m 0 1,
        yuThreeColMoment_swap m 0 2, yuThreeColMoment_swap m 1 2, star_star,
        (yuThreeColMoment_swap m 0 0).symm, (yuThreeColMoment_swap m 1 1).symm,
        (yuThreeColMoment_swap m 2 2).symm] <;>
      simp only [r00, r11, r22, r01, r02, r12, c00, c11, c22, c01, c02, c12, star_zero,
        add_zero] <;> ring
  have hK : ∀ c c', ∑ k, yuCorrFamily 3 m k c 0 * star (yuCorrFamily 3 m k c' 0) =
      if c = c' then ![2 * yuT m ^ 2 * yuS m, 2 * yuT m * yuS m * (yuT m - yuS m),
        2 * yuT m * (yuT m - yuS m) ^ 2] c else 0 := by
    intro c c'
    rw [sum_yuCorrFamily_three_col]
    fin_cases c <;> fin_cases c' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq] <;>
      simp (config := { failIfUnchanged := false }) only [yuThreeRowMoment_swap m 0 1,
        yuThreeRowMoment_swap m 0 2, yuThreeRowMoment_swap m 1 2, yuThreeColMoment_swap m 0 1,
        yuThreeColMoment_swap m 0 2, yuThreeColMoment_swap m 1 2, star_star,
        (yuThreeRowMoment_swap m 0 0).symm, (yuThreeRowMoment_swap m 1 1).symm,
        (yuThreeRowMoment_swap m 2 2).symm] <;>
      simp only [r00, r11, r22, r01, r02, r12, c00, c11, c22, c01, c02, c12, star_zero,
        add_zero] <;> ring
  refine ⟨by rw [hL 0 0]; simp, ?_⟩
  simp only [Matrix.mul_apply]
  rw [sum_sum_mul_star_sum (fun l c => yuCorrFamily 3 m l 0 c)
    (fun k c => yuCorrFamily 3 m k c 0)]
  simp only [hL, hK, Fin.sum_univ_three]
  simp
  ring

end Family

/-! ## The `(0, 0)` entry of a Givens product ([HRC, Lemma 3]) -/

/-- In the corrected order the `(0, 0)` entry of the product is that of the block `G^1_2`. -/
theorem correctedProduct_apply_zero_zero {d : ℕ} (hd : 2 ≤ d)
    (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    correctedProduct d G ⟨0, by omega⟩ ⟨0, by omega⟩ = G 0 0 0 0 := by
  rw [correctedProduct_eq_givensProduct]
  exact givensProduct_apply_zero_zero hd G

/-- In the printed order ([Yu, `eqn62`], [HRC, Eq. (20)]) the `(0, 0)` entry of the product is
also that of the block `G^1_2`: all other factors fix `e₁`. So under independent Haar blocks
`|U₁₁|²` has mean `1/2` in either order, while the Haar mean on `SU(d)` is `1/d`: the product
is not Haar distributed for `d ≥ 3`, contrary to [HRC, Lemma 3]. -/
theorem printedProduct_apply_zero_zero {d : ℕ} (hd : 2 ≤ d)
    (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    printedProduct d G ⟨0, by omega⟩ ⟨0, by omega⟩ = G 0 0 0 0 := by
  have hl : List.range (d - 1) = 0 :: List.range' 1 (d - 2) := by
    rw [List.range_eq_range', show d - 1 = (d - 2) + 1 by omega, List.range'_succ]
  have hl' : List.range' 0 (d - 1 - 0) = 0 :: List.range' 1 (d - 2) := by
    rw [show d - 1 - 0 = (d - 2) + 1 by omega, List.range'_succ]
  have hfix : ∀ j, 1 ≤ j → j + 2 ≤ d → ∀ U : Matrix (Fin 2) (Fin 2) ℂ,
      twoLevel d j U *ᵥ Pi.single (⟨0, by omega⟩ : Fin d) 1 = Pi.single ⟨0, by omega⟩ 1 := by
    intro j hj hjd U
    rw [twoLevel_eq_adjTwoLevel hjd]
    exact adjTwoLevel_mulVec_single_of_notMem U (Or.inl (by simp; omega))
  have hX : ((List.range' 1 (d - 2)).map fun j => twoLevel d j (G 0 j)).prod *ᵥ
      Pi.single (⟨0, by omega⟩ : Fin d) 1 = Pi.single ⟨0, by omega⟩ 1 := by
    refine list_prod_mulVec_eq_of_forall _ _ fun M hM => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
    rw [List.mem_range'_1] at hj
    exact hfix j hj.1 (by omega) _
  have hR : ((List.range' 1 (d - 2)).map fun i =>
      ((List.range' i (d - 1 - i)).map fun j => twoLevel d j (G i j)).prod).prod *ᵥ
        Pi.single (⟨0, by omega⟩ : Fin d) 1 = Pi.single ⟨0, by omega⟩ 1 := by
    refine list_prod_mulVec_eq_of_forall _ _ fun M hM => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
    rw [List.mem_range'_1] at hi
    refine list_prod_mulVec_eq_of_forall _ _ fun N hN => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN
    rw [List.mem_range'_1] at hj
    exact hfix j (by omega) (by omega) _
  have hentry : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      M ⟨0, by omega⟩ ⟨0, by omega⟩ = (M *ᵥ Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩ := by
    intro M
    rw [mulVec_single_one, col_apply]
  rw [hentry (printedProduct d G), printedProduct, hl, List.map_cons, List.prod_cons, hl',
    List.map_cons, List.prod_cons, ← mulVec_mulVec, hR, ← mulVec_mulVec, hX,
    twoLevel_eq_adjTwoLevel (by omega), adjTwoLevel_mulVec_single_left (by omega)]
  simp

/-! ## Failure of Lemma 2 -/

theorem yuP_bounds {m : ℕ} (hm : 1 ≤ m) :
    7 / 15 ≤ (1 + (-1 / 15 : ℝ) ^ m) / 2 ∧ (1 + (-1 / 15 : ℝ) ^ m) / 2 ≤ 8 / 15 := by
  have h : |(-1 / 15 : ℝ) ^ m| ≤ 1 / 15 := by
    rw [abs_pow, show |(-1 / 15 : ℝ)| = 1 / 15 by norm_num]
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem yuGap {p : ℝ} (h1 : 7 / 15 ≤ p) (h2 : p ≤ 8 / 15) :
    1 / 10 ≤ p - (p ^ 2 + p ^ 2 * (1 - p) ^ 2 + (1 - p) ^ 4) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), sq_nonneg (p - 1 / 2),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)) (sq_nonneg (p - 1 / 2))]

/-- **[Yu, Lemma 2] fails for the corrected `R̃_m` in dimension three.** If
`yuCorrFamily 3 m` (`m ≥ 1`) is an `(η, δ)`-approximate unitary representation of some right
quasigroup with `η ≥ 0`, then `2η + δ ≥ 1/10`. -/
theorem yuCorrFamily_three_rep_bound {m : ℕ} (hm : 1 ≤ m) (q : RightQuasigroup (YuCorrIndex 3 m))
    {η δ : ℝ} (hη : 0 ≤ η) (hrep : IsApproxUnitaryRep q (yuCorrFamily 3 m) η δ) :
    1 / 10 ≤ 2 * η + δ := by
  set t : ℝ := (6 : ℝ) ^ m with ht
  set p : ℝ := (1 + (-1 / 15 : ℝ) ^ m) / 2 with hp
  have hN : (Fintype.card (YuCorrIndex 3 m) : ℝ) = 2 * t ^ 3 := by
    rw [card_yuCorrIndex, show 3 * (3 - 1) / 2 = 3 by norm_num, pow_mul]
    push_cast
    rfl
  obtain ⟨h1, h2⟩ := yuCorrFamily_three_statistic m
  have hT : yuT m = ((t : ℝ) : ℂ) := by simp [yuT, ht]
  have hS : yuS m = ((t * p : ℝ) : ℂ) := by
    simp only [yuS, ht, hp]
    push_cast
    ring
  have hc : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => Complex.mul_conj z
  have hsum1 : ∑ k, Complex.normSq (yuCorrFamily 3 m k 0 0) = 2 * t ^ 3 * p := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ← hc]
    rw [h1, hT, hS]
    push_cast
    ring
  have hsum2 : ∑ k, ∑ l, Complex.normSq ((yuCorrFamily 3 m l * yuCorrFamily 3 m k) 0 0) =
      (2 * t ^ 3) ^ 2 * (p ^ 2 + p ^ 2 * (1 - p) ^ 2 + (1 - p) ^ 4) := by
    rw [Finset.sum_comm]
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ← hc]
    rw [h2, hT, hS]
    push_cast
    ring
  have hall := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    sum_normSq_sub_le_of_isApproxUnitaryRep q _ yuCorrFamily_mem_unitaryGroup hη hrep k 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum1, hsum2,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN] at hall
  obtain ⟨hp1, hp2⟩ := yuP_bounds hm
  have hgap := yuGap hp1 hp2
  have hN0 : 0 < (2 * t ^ 3) ^ 2 := by positivity
  have key : (2 * t ^ 3) ^ 2 * (p - (p ^ 2 + p ^ 2 * (1 - p) ^ 2 + (1 - p) ^ 4)) ≤
      (2 * t ^ 3) ^ 2 * (2 * η + δ) := by
    nlinarith [hall]
  exact hgap.trans (le_of_mul_le_mul_left key hN0)

/-- [Yu, Lemma 2] (`eqn39`) for the corrected `R̃_m` with constant `c₃`: for all `d > 1`,
`0 < η, δ < 1` and `m > c₃ (d² log(2/η) + log(1/δ))`, `R̃_m` is an `(η, δ)`-approximate
unitary representation of some right quasigroup. -/
def LemmaTwoCorrected (c₃ : ℝ) : Prop :=
  ∀ d : ℕ, 1 < d → ∀ η δ : ℝ, 0 < η → η < 1 → 0 < δ → δ < 1 → ∀ m : ℕ,
    c₃ * (d ^ 2 * Real.log (2 / η) + Real.log (1 / δ)) < m →
      ∃ q : RightQuasigroup (YuCorrIndex d m), IsApproxUnitaryRep q (yuCorrFamily d m) η δ

/-- **Erratum: [Yu, Lemma 2] is false** for the corrected `R̃_m` (and every constant `c₃`):
in dimension three with `η = δ = 1/40` no word length works. -/
theorem not_lemmaTwoCorrected (c₃ : ℝ) : ¬ LemmaTwoCorrected c₃ := by
  intro h
  set B : ℝ := c₃ * ((3 : ℝ) ^ 2 * Real.log (2 / (1 / 40)) + Real.log (1 / (1 / 40)))
  obtain ⟨q, hq⟩ := h 3 (by norm_num) (1 / 40) (1 / 40) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (⌈B⌉₊ + 1)
    (by push_cast; exact (Nat.le_ceil B).trans_lt (lt_add_one _))
  have := yuCorrFamily_three_rep_bound (by omega) q (by norm_num) hq
  norm_num at this

end NLQC.Papers.YuControlled
