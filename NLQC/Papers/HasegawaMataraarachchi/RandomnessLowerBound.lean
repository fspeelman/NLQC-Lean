module

public import NLQC.Core.CDQS.ClassicalCDS
public import NLQC.Math.AbsFormCover
public import NLQC.Math.SMPComplexity
public import NLQC.Math.CeilLog
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Hasegawa–Mataraarachchi, Section 3: shared randomness of robust CDS
-/

namespace NLQC.Papers.HasegawaMataraarachchi

open Finset NLQC.Core NLQC.Math

variable {X Y : Type} (C : CDS X Y (Fin 2))

/-- **The transcript gap** `D(x, y) = TV(T_0^{x,y}, T_1^{x,y})`. -/
noncomputable def transcriptGap (x : X) (y : Y) : ℝ :=
  (∑ p, |C.transcript x y 0 p - C.transcript x y 1 p|) / 2

variable {C}

/-- **`lem:robust-transcript-gap`, `0`-inputs**: `D(x, y) ≤ δ`. -/
theorem lem_robust_transcript_gap_zero {f : X → Y → Bool} {δ : ℝ} (hp : C.Private f δ) {x : X}
    {y : Y} (hf : f x y = false) : transcriptGap C x y ≤ δ := by
  obtain ⟨sim, -, -, hsim⟩ := hp x y hf
  unfold transcriptGap
  have h := add_le_add (hsim 0) (hsim 1)
  rw [← Finset.sum_add_distrib] at h
  rw [div_le_iff₀ two_pos]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) (by linarith)
  calc |C.transcript x y 0 p - C.transcript x y 1 p|
      = |(C.transcript x y 0 p - sim p) - (C.transcript x y 1 p - sim p)| := by ring_nf
    _ ≤ |C.transcript x y 0 p - sim p| + |C.transcript x y 1 p - sim p| := abs_sub _ _

/-- **`lem:robust-transcript-gap`, `1`-inputs**: `D(x, y) ≥ 1 - 2ε` (binary hypothesis
testing: the decoder's average success is at most `(1 + D)/2`). -/
theorem lem_robust_transcript_gap_one {f : X → Y → Bool} {ε : ℝ} (hc : C.Correct f ε) {x : X}
    {y : Y} (hf : f x y = true) : 1 - 2 * ε ≤ transcriptGap C x y := by
  obtain ⟨dec, hdec⟩ := hc x y hf
  have h0 := hdec 0
  have h1 := hdec 1
  unfold CDS.successProb at h0 h1
  have hpt : ∀ p, (if dec p = 0 then C.transcript x y 0 p else 0) +
      (if dec p = 1 then C.transcript x y 1 p else 0) ≤
        (C.transcript x y 0 p + C.transcript x y 1 p +
          |C.transcript x y 0 p - C.transcript x y 1 p|) / 2 := by
    intro p
    have ha := C.transcript_nonneg x y 0 p
    have hb := C.transcript_nonneg x y 1 p
    have hab := le_abs_self (C.transcript x y 0 p - C.transcript x y 1 p)
    have hba := neg_abs_le (C.transcript x y 0 p - C.transcript x y 1 p)
    by_cases hd : dec p = 0
    · simp only [hd, show ¬ ((0 : Fin 2) = 1) from by decide, ↓reduceIte, add_zero]
      linarith
    · simp only [hd, ↓reduceIte, zero_add]
      split_ifs <;> linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    C.sum_transcript, C.sum_transcript] at hsum
  unfold transcriptGap
  linarith

/-- **`lem:profile-separation`, rows**: distinct rows of `f` have gap profiles at sup-distance
at least `γ = 1 - 2ε - δ`. -/
theorem lem_profile_separation_rows {f : X → Y → Bool} {ε δ : ℝ} (hc : C.Correct f ε)
    (hp : C.Private f δ) {x x' : X} (hxx : f x ≠ f x') :
    ∃ y, 1 - 2 * ε - δ ≤ |transcriptGap C x y - transcriptGap C x' y| := by
  obtain ⟨y, hy⟩ : ∃ y, f x y ≠ f x' y := by
    by_contra h; push Not at h; exact hxx (funext h)
  refine ⟨y, ?_⟩
  cases h1 : f x y <;> cases h2 : f x' y <;> simp only [h1, h2, ne_eq, not_true_eq_false] at hy
  · have a := lem_robust_transcript_gap_zero hp h1
    have b := lem_robust_transcript_gap_one hc h2
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have a := lem_robust_transcript_gap_one hc h1
    have b := lem_robust_transcript_gap_zero hp h2
    exact le_trans (by linarith) (le_abs_self _)

/-- **`lem:profile-separation`, columns.** -/
theorem lem_profile_separation_cols {f : X → Y → Bool} {ε δ : ℝ} (hc : C.Correct f ε)
    (hp : C.Private f δ) {y y' : Y} (hyy : (fun x => f x y) ≠ fun x => f x y') :
    ∃ x, 1 - 2 * ε - δ ≤ |transcriptGap C x y - transcriptGap C x y'| := by
  obtain ⟨x, hx⟩ : ∃ x, f x y ≠ f x y' := by
    by_contra h; push Not at h; exact hyy (funext h)
  refine ⟨x, ?_⟩
  cases h1 : f x y <;> cases h2 : f x y' <;> simp only [h1, h2, ne_eq, not_true_eq_false] at hx
  · have a := lem_robust_transcript_gap_zero hp h1
    have b := lem_robust_transcript_gap_one hc h2
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have a := lem_robust_transcript_gap_one hc h1
    have b := lem_robust_transcript_gap_zero hp h2
    exact le_trans (by linarith) (le_abs_self _)

/-! ### The two representations of the gap -/

variable (C)

/-- The vectors `z^x_a(r) = P^x_{0,r}(a) - P^x_{1,r}(a)` of `φ_x`. -/
def rowVec (x : X) (a : C.MA) (r : C.R) : ℝ := C.encA x 0 r a - C.encA x 1 r a

/-- Bob's message law `ν_y(b) = Σ_r π_r Q^y_r(b)`. -/
def bobLaw (y : Y) (b : C.MB) : ℝ := ∑ r, C.shared r * C.encB y r b

/-- The posterior `p_{y,b}(r) = π_r Q^y_r(b) / ν_y(b)` (the zero vector when `ν_y(b) = 0`). -/
noncomputable def posterior (y : Y) (b : C.MB) (r : C.R) : ℝ :=
  C.shared r * C.encB y r b / (bobLaw C) y b

/-- The vectors `2 Q^y_r(b)` of `ψ_y`. -/
def colVec (y : Y) (b : C.MB) (r : C.R) : ℝ := 2 * C.encB y r b

/-- Alice's averaged message law `ν_x(a) = ½ Σ_r π_r (P^x_{0,r}(a) + P^x_{1,r}(a))`. -/
noncomputable def aliceLaw (x : X) (a : C.MA) : ℝ :=
  (∑ r, C.shared r * (C.encA x 0 r a + C.encA x 1 r a)) / 2

/-- The dual vectors `w_{x,a}(r) = π_r z^x_a(r) / (2 ν_x(a))` (zero when `ν_x(a) = 0`). -/
noncomputable def dualVec (x : X) (a : C.MA) (r : C.R) : ℝ :=
  C.shared r * (rowVec C) x a r / (2 * (aliceLaw C) x a)

theorem transcript_sub (x : X) (y : Y) (a : C.MA) (b : C.MB) :
    C.transcript x y 0 (a, b) - C.transcript x y 1 (a, b) =
      ∑ r, C.shared r * (rowVec C) x a r * C.encB y r b := by
  simp only [CDS.transcript, rowVec, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem transcriptGap_eq (x : X) (y : Y) :
    transcriptGap C x y = (∑ a, ∑ b, |∑ r, C.shared r * (rowVec C) x a r * C.encB y r b|) / 2 := by
  unfold transcriptGap
  rw [Fintype.sum_prod_type]
  simp only [transcript_sub]

theorem columnBound_rowVec (x : X) : ColumnBound ((rowVec C) x) := by
  intro r
  calc ∑ a, |(rowVec C) x a r| ≤ ∑ a, (C.encA x 0 r a + C.encA x 1 r a) :=
        Finset.sum_le_sum fun a _ => by
          unfold rowVec
          have := C.encA_nonneg x 0 r a
          have := C.encA_nonneg x 1 r a
          rw [abs_le]; constructor <;> linarith
    _ = 2 := by rw [Finset.sum_add_distrib, C.encA_sum, C.encA_sum]; norm_num

theorem columnBound_colVec (y : Y) : ColumnBound ((colVec C) y) := by
  intro r
  simp only [colVec, abs_mul, abs_two, abs_of_nonneg (C.encB_nonneg _ _ _), ← Finset.mul_sum,
    C.encB_sum, mul_one, le_refl]

theorem bobLaw_nonneg (y : Y) (b : C.MB) : 0 ≤ (bobLaw C) y b :=
  Finset.sum_nonneg fun r _ => mul_nonneg (C.shared_nonneg r) (C.encB_nonneg _ _ _)

theorem sum_bobLaw (y : Y) : ∑ b, (bobLaw C) y b = 1 := by
  unfold bobLaw
  rw [Finset.sum_comm, ← C.shared_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, C.encB_sum, mul_one]

theorem aliceLaw_nonneg (x : X) (a : C.MA) : 0 ≤ (aliceLaw C) x a :=
  div_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (C.shared_nonneg r)
    (add_nonneg (C.encA_nonneg _ _ _ _) (C.encA_nonneg _ _ _ _))) zero_le_two

theorem sum_aliceLaw (x : X) : ∑ a, (aliceLaw C) x a = 1 := by
  unfold aliceLaw
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∑ r, ∑ a, C.shared r * (C.encA x 0 r a + C.encA x 1 r a) = ∑ r, C.shared r * 2 :=
    Finset.sum_congr rfl fun r _ => by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, C.encA_sum, C.encA_sum]; norm_num
  rw [this, ← Finset.sum_mul, C.shared_sum]; norm_num

/-- `ν_y(b) p_{y,b}(r) = π_r Q^y_r(b)`, also when `ν_y(b) = 0`. -/
theorem bobLaw_mul_posterior (y : Y) (b : C.MB) (r : C.R) :
    (bobLaw C) y b * (posterior C) y b r = C.shared r * C.encB y r b := by
  unfold posterior
  rcases ((bobLaw_nonneg C) y b).eq_or_lt with h0 | hpos
  · have hz : C.shared r * C.encB y r b = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun r (_ : r ∈ Finset.univ) =>
        mul_nonneg (C.shared_nonneg r) (C.encB_nonneg y r b))).mp h0.symm r (Finset.mem_univ _)
      exact this
    rw [← h0, hz]; simp
  · field_simp

theorem l1norm_posterior_le (y : Y) (b : C.MB) : l1norm ((posterior C) y b) ≤ 1 := by
  unfold l1norm posterior
  rcases ((bobLaw_nonneg C) y b).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp only [abs_div, abs_of_pos hpos, abs_mul, abs_of_nonneg (C.shared_nonneg _),
      abs_of_nonneg (C.encB_nonneg _ _ _), ← Finset.sum_div]
    rw [div_le_one hpos]
    rfl

/-- `2 ν_x(a) w_{x,a}(r) = π_r z^x_a(r)`, also when `ν_x(a) = 0`. -/
theorem aliceLaw_mul_dualVec (x : X) (a : C.MA) (r : C.R) :
    2 * (aliceLaw C) x a * (dualVec C) x a r = C.shared r * (rowVec C) x a r := by
  unfold dualVec
  rcases ((aliceLaw_nonneg C) x a).eq_or_lt with h0 | hpos
  · have hs : C.shared r * (C.encA x 0 r a + C.encA x 1 r a) = 0 := by
      have h0' : ∑ r, C.shared r * (C.encA x 0 r a + C.encA x 1 r a) = 0 := by
        have := h0.symm; unfold aliceLaw at this; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun r (_ : r ∈ Finset.univ) =>
        mul_nonneg (C.shared_nonneg r) (add_nonneg (C.encA_nonneg _ _ _ _)
          (C.encA_nonneg _ _ _ _)))).mp h0' r (Finset.mem_univ _)
    have hz : C.shared r * (rowVec C) x a r = 0 := by
      have h1 := C.encA_nonneg x 0 r a
      have h2 := C.encA_nonneg x 1 r a
      have hπ := C.shared_nonneg r
      unfold rowVec
      rcases hπ.eq_or_lt with hπ0 | hπpos
      · rw [← hπ0, zero_mul]
      · have : C.encA x 0 r a + C.encA x 1 r a = 0 := by
          rcases mul_eq_zero.mp hs with h | h
          · exact absurd h hπpos.ne'
          · exact h
        have e1 : C.encA x 0 r a = 0 := by linarith
        have e2 : C.encA x 1 r a = 0 := by linarith
        rw [e1, e2]; ring
    rw [← h0, hz]; simp
  · field_simp

theorem l1norm_dualVec_le (x : X) (a : C.MA) : l1norm ((dualVec C) x a) ≤ 1 := by
  unfold l1norm dualVec
  rcases ((aliceLaw_nonneg C) x a).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have h2 : (0 : ℝ) < 2 * (aliceLaw C) x a := by positivity
    simp only [abs_div, abs_of_pos h2, abs_mul, abs_of_nonneg (C.shared_nonneg _),
      ← Finset.sum_div]
    rw [div_le_one h2]
    unfold aliceLaw
    rw [mul_div_cancel₀ _ two_ne_zero]
    refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (C.shared_nonneg r)
    unfold rowVec
    have := C.encA_nonneg x 0 r a
    have := C.encA_nonneg x 1 r a
    rw [abs_le]; constructor <;> linarith

/-- **`lem:posterior-representation`**: `D(x, y) = Σ_b ν_y(b) φ_x(p_{y,b})`, with
`φ_x = absForm (rowVec x) ∈ F_q`. -/
theorem lem_posterior_representation (x : X) (y : Y) :
    transcriptGap C x y = ∑ b, bobLaw C y b * absForm (rowVec C x) (posterior C y b) := by
  rw [transcriptGap_eq, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold absForm
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← abs_of_nonneg (bobLaw_nonneg C y b), ← abs_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := bobLaw_mul_posterior C y b r
  calc C.shared r * rowVec C x a r * C.encB y r b
      = C.shared r * C.encB y r b * rowVec C x a r := by ring
    _ = bobLaw C y b * posterior C y b r * rowVec C x a r := by rw [this]
    _ = _ := by ring

/-- **`lem:dual-representation`**: `D(x, y) = Σ_a ν_x(a) ψ_y(w_{x,a})`, with
`ψ_y = absForm (colVec y) ∈ F_q`. -/
theorem lem_dual_representation (x : X) (y : Y) :
    transcriptGap C x y = ∑ a, aliceLaw C x a * absForm (colVec C y) (dualVec C x a) := by
  rw [transcriptGap_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold absForm
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← abs_of_nonneg (aliceLaw_nonneg C x a), ← abs_mul]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := aliceLaw_mul_dualVec C x a r
  unfold colVec
  calc C.shared r * rowVec C x a r * C.encB y r b
      = 2 * aliceLaw C x a * dualVec C x a r * C.encB y r b := by rw [this]
    _ = _ := by ring

/-! ### Counting rows and columns -/

/-- **Counting distinct rows through a cover**: if distinct rows of `f` have profiles
`D x ·` at sup-distance `≥ γ`, every profile is an average `D x y = Σ_m w_y(m) φ_x(v_{y,m})`
of a function `φ_x ∈ F_q` over points of `B₁`, and every `φ_x` is `η`-close to a member of a
family of size `n` with `2η < γ`, then `N_row(f) ≤ n`. -/
theorem numRows_le_of_cover {X Y R M I : Type} [Fintype X] [Fintype Y] [Fintype R] [Fintype M]
    [Fintype I] (f : X → Y → Bool) (D : X → Y → ℝ) {γ η : ℝ} (h2η : 2 * η < γ)
    (hsep : ∀ x x', f x ≠ f x' → ∃ y, γ ≤ |D x y - D x' y|) (w : Y → M → ℝ)
    (hw0 : ∀ y m, 0 ≤ w y m) (hw1 : ∀ y, ∑ m, w y m = 1) (v : Y → M → R → ℝ)
    (hv : ∀ y m, l1norm (v y m) ≤ 1) (Z : X → I → R → ℝ)
    (hrep : ∀ x y, D x y = ∑ m, w y m * absForm (Z x) (v y m)) {n : ℕ}
    (h : Fin n → (R → ℝ) → ℝ)
    (hcov : ∀ x, ∃ k, ∀ u, l1norm u ≤ 1 → |absForm (Z x) u - h k u| ≤ η) :
    numRows f ≤ n := by
  classical
  choose k hk using hcov
  have happrox : ∀ x y, |D x y - ∑ m, w y m * h (k x) (v y m)| ≤ η := by
    intro x y
    rw [hrep, ← Finset.sum_sub_distrib]
    calc |∑ m, (w y m * absForm (Z x) (v y m) - w y m * h (k x) (v y m))|
        ≤ ∑ m, w y m * η := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 y m)]
          exact mul_le_mul_of_nonneg_left (hk x (v y m) (hv y m)) (hw0 y m)
      _ = η := by rw [← Finset.sum_mul, hw1, one_mul]
  have hfac : ∀ x x', k x = k x' → f x = f x' := by
    intro x x' hkk
    by_contra hne
    obtain ⟨y, hy⟩ := hsep x x' hne
    have h1 := happrox x y
    have h2 := happrox x' y
    rw [hkk] at h1
    have := abs_sub_le (D x y) (∑ m, w y m * h (k x') (v y m)) (D x' y)
    rw [abs_sub_comm (∑ m, w y m * h (k x') (v y m))] at this
    linarith
  unfold numRows
  refine (card_image_le_of_factor f k hfac).trans ?_
  exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin n))

variable {C}

/-- **`N_row(f) ≤ |H|`** for an `η`-cover `H` of `F_q` with `2η < γ` (proof of
`thm:cds-randomness-lower-bound`, rows). -/
theorem numRows_le_card_cover [Fintype X] [Fintype Y] {f : X → Y → Bool} {ε δ η : ℝ}
    (hc : C.Correct f ε) (hp : C.Private f δ) (h2η : 2 * η < 1 - 2 * ε - δ) {n : ℕ}
    (h : Fin n → (C.R → ℝ) → ℝ)
    (hcov : ∀ (I : Type) [Fintype I] (z : I → C.R → ℝ), ColumnBound z →
      ∃ k, ∀ u, l1norm u ≤ 1 → |absForm z u - h k u| ≤ η) : numRows f ≤ n :=
  numRows_le_of_cover f (transcriptGap C) h2η (fun _ _ hne => lem_profile_separation_rows hc hp hne)
    (bobLaw C) (bobLaw_nonneg C) (sum_bobLaw C) (posterior C) (l1norm_posterior_le C)
    (rowVec C) (lem_posterior_representation C) h
    (fun x => hcov C.MA (rowVec C x) (columnBound_rowVec C x))

/-- **`N_col(f) ≤ |H|`** (proof of `thm:cds-randomness-lower-bound`, columns). -/
theorem numCols_le_card_cover [Fintype X] [Fintype Y] {f : X → Y → Bool} {ε δ η : ℝ}
    (hc : C.Correct f ε) (hp : C.Private f δ) (h2η : 2 * η < 1 - 2 * ε - δ) {n : ℕ}
    (h : Fin n → (C.R → ℝ) → ℝ)
    (hcov : ∀ (I : Type) [Fintype I] (z : I → C.R → ℝ), ColumnBound z →
      ∃ k, ∀ u, l1norm u ≤ 1 → |absForm z u - h k u| ≤ η) : numCols f ≤ n :=
  numRows_le_of_cover (fun y x => f x y) (fun y x => transcriptGap C x y) h2η
    (fun _ _ hne => by
      obtain ⟨x, hx⟩ := lem_profile_separation_cols hc hp hne
      exact ⟨x, hx⟩)
    (aliceLaw C) (aliceLaw_nonneg C) (sum_aliceLaw C) (dualVec C) (l1norm_dualVec_le C)
    (colVec C) (fun y x => lem_dual_representation C x y) h
    (fun y => hcov C.MB (colVec C y) (columnBound_colVec C y))

/-- `⌈log₂ m⌉ ≤ log₂ n + 1` for `m ≤ n`, `n ≥ 1`. -/
theorem clog_le_logb_add_one {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 n + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn'
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp only [Nat.clog_zero_right, Nat.cast_zero]; linarith
  have := clog_lt_logb_add_one 2 hm
  have hmono : Real.logb 2 m ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast hmn)
  push_cast at this
  linarith

/-- The explicit constant of `thm:cds-randomness-lower-bound`. -/
def cdsConst : ℝ := 4161

/-- **`thm:cds-randomness-lower-bound`** (explicit constant `C = 4161`): an `ε`-correct,
`δ`-private one-bit CDS protocol for `f` (`ε, δ ≥ 0`, `γ = 1 - 2ε - δ > 0`) whose shared
randomness ranges over `q` values has `D^∥(f) ≤ C q⁴/γ² log₂²(C q/γ) + 1`. -/
theorem thm_cds_randomness_lower_bound [Fintype X] [Fintype Y] {f : X → Y → Bool} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 < 1 - 2 * ε - δ) (hc : C.Correct f ε)
    (hp : C.Private f δ) :
    (smpComplexity f : ℝ) ≤ cdsConst * (Fintype.card C.R : ℝ) ^ 4 / (1 - 2 * ε - δ) ^ 2 *
      Real.logb 2 (cdsConst * Fintype.card C.R / (1 - 2 * ε - δ)) ^ 2 + 1 := by
  set γ := 1 - 2 * ε - δ with hγdef
  set q : ℝ := (Fintype.card C.R : ℝ) with hqdef
  have hγ1 : γ ≤ 1 := by linarith
  have hq1 : 1 ≤ q := by rw [hqdef]; exact_mod_cast C.card_R_pos
  have : Nonempty C.R := Fintype.card_pos_iff.mp C.card_R_pos
  have hη : 0 < γ / 4 := by positivity
  have hη1 : γ / 4 ≤ 1 := by linarith
  obtain ⟨n, h, hn, hcov⟩ := exists_absForm_cover (R := C.R) hη hη1
  have h2η : 2 * (γ / 4) < γ := by linarith
  have hrows := numRows_le_card_cover hc hp h2η h hcov
  have hcols := numCols_le_card_cover hc hp h2η h hcov
  have hn1 : 1 ≤ n := by
    obtain ⟨k, -⟩ := hcov Empty (fun e => e.elim) (fun r => by simp)
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => by subst h0; exact k.elim0
  rw [smpComplexity_eq]
  push_cast
  have h1 := clog_le_logb_add_one hrows hn1
  have h2 := clog_le_logb_add_one hcols hn1
  -- the cover bound with `η = γ/4`
  have e1 : 130 * q ^ 4 / (γ / 4) ^ 2 = 2080 * (q ^ 4 / γ ^ 2) := by field_simp; ring
  have e2 : 11 * q / (γ / 4) = 44 * q / γ := by field_simp; ring
  rw [← hqdef, e1, e2] at hn
  have hX0 : 1 ≤ q ^ 4 / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc γ ^ 2 ≤ 1 := by nlinarith
      _ ≤ q ^ 4 := one_le_pow₀ hq1
  have hL1 : 0 ≤ Real.logb 2 (44 * q / γ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hγ]; nlinarith)
  have hL2 : Real.logb 2 (44 * q / γ) ≤ Real.logb 2 (cdsConst * q / γ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
      unfold cdsConst; gcongr; norm_num)
  have hL3 : 1 ≤ Real.logb 2 (cdsConst * q / γ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by unfold cdsConst; positivity),
      le_div_iff₀ hγ]
    unfold cdsConst; norm_num; nlinarith
  have hsq : Real.logb 2 (44 * q / γ) ^ 2 ≤ Real.logb 2 (cdsConst * q / γ) ^ 2 :=
    pow_le_pow_left₀ hL1 hL2 2
  set X0 := q ^ 4 / γ ^ 2 * Real.logb 2 (cdsConst * q / γ) ^ 2 with hX0def
  have hX01 : 1 ≤ X0 := by
    have : 1 ≤ Real.logb 2 (cdsConst * q / γ) ^ 2 := one_le_pow₀ hL3
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ X0 := mul_le_mul hX0 this zero_le_one (by positivity)
  have hnX : Real.logb 2 n ≤ 2080 * X0 := by
    refine hn.trans ?_
    rw [hX0def, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have e3 : cdsConst * q ^ 4 / γ ^ 2 * Real.logb 2 (cdsConst * q / γ) ^ 2 = 4161 * X0 := by
    rw [hX0def]; unfold cdsConst; ring
  rw [e3]
  linarith

theorem logb_two_le_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_two_gt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- **`thm:cds-randomness-lower-bound`, consequence**: `log₂ D^∥(f) ≤ 6 log₂ q + log₂(5 C³/γ⁴)`,
i.e. `log₂ q = Ω(log₂ D^∥(f))` for every fixed `γ > 0`. -/
theorem thm_cds_randomness_lower_bound_log [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 < 1 - 2 * ε - δ) (hc : C.Correct f ε)
    (hp : C.Private f δ) :
    Real.logb 2 (smpComplexity f) ≤ 6 * Real.logb 2 (Fintype.card C.R) +
      Real.logb 2 (5 * cdsConst ^ 3 / (1 - 2 * ε - δ) ^ 4) := by
  have hD := thm_cds_randomness_lower_bound hε hδ hγ hc hp
  set γ := 1 - 2 * ε - δ with hγdef
  set q : ℝ := (Fintype.card C.R : ℝ) with hqdef
  have hγ1 : γ ≤ 1 := by linarith
  have hq1 : 1 ≤ q := by rw [hqdef]; exact_mod_cast C.card_R_pos
  have hC : cdsConst = 4161 := rfl
  have hK : 1 ≤ 5 * cdsConst ^ 3 / γ ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul, hC]
    calc γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
      _ ≤ 5 * 4161 ^ 3 := by norm_num
  have hrhs : 0 ≤ 6 * Real.logb 2 q + Real.logb 2 (5 * cdsConst ^ 3 / γ ^ 4) := by
    have := Real.logb_nonneg (b := 2) (by norm_num) hq1
    have := Real.logb_nonneg (b := 2) (by norm_num) hK
    linarith
  rcases Nat.eq_zero_or_pos (smpComplexity f) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]; exact hrhs
  have hℓ0 : 0 ≤ Real.logb 2 (cdsConst * q / γ) :=
    Real.logb_nonneg (by norm_num) (by rw [hC, le_div_iff₀ hγ]; nlinarith)
  have hℓ := logb_two_le_two_mul (show 0 < cdsConst * q / γ by rw [hC]; positivity)
  have hℓsq : Real.logb 2 (cdsConst * q / γ) ^ 2 ≤ (2 * (cdsConst * q / γ)) ^ 2 :=
    pow_le_pow_left₀ hℓ0 hℓ 2
  have hbig : 1 ≤ cdsConst ^ 3 * q ^ 6 / γ ^ 4 := by
    rw [le_div_iff₀ (by positivity), one_mul, hC]
    calc γ ^ 4 ≤ 1 := pow_le_one₀ hγ.le hγ1
      _ ≤ 4161 ^ 3 * 1 := by norm_num
      _ ≤ 4161 ^ 3 * q ^ 6 := by gcongr; exact one_le_pow₀ hq1
  have hD' : (smpComplexity f : ℝ) ≤ 5 * cdsConst ^ 3 / γ ^ 4 * q ^ 6 := by
    have e : cdsConst * q ^ 4 / γ ^ 2 * (2 * (cdsConst * q / γ)) ^ 2 =
        4 * (cdsConst ^ 3 * q ^ 6 / γ ^ 4) := by field_simp; ring
    have h4 : cdsConst * q ^ 4 / γ ^ 2 * Real.logb 2 (cdsConst * q / γ) ^ 2 ≤
        4 * (cdsConst ^ 3 * q ^ 6 / γ ^ 4) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hℓsq (by rw [hC]; positivity)
    have e5 : 5 * cdsConst ^ 3 / γ ^ 4 * q ^ 6 = 5 * (cdsConst ^ 3 * q ^ 6 / γ ^ 4) := by ring
    rw [e5]; linarith
  have hpos' : (0 : ℝ) < smpComplexity f := by exact_mod_cast hpos
  calc Real.logb 2 (smpComplexity f) ≤ Real.logb 2 (5 * cdsConst ^ 3 / γ ^ 4 * q ^ 6) :=
        Real.logb_le_logb_of_le (by norm_num) hpos' hD'
    _ = 6 * Real.logb 2 q + Real.logb 2 (5 * cdsConst ^ 3 / γ ^ 4) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]; push_cast; ring

/-! ### Equality -/

/-- Equality on `n`-bit strings. -/
def eqFn (n : ℕ) (x y : Fin n → Bool) : Bool := decide (x = y)

theorem numRows_eqFn (n : ℕ) : numRows (eqFn n) = 2 ^ n := by
  classical
  unfold numRows
  rw [Finset.card_image_of_injective _ (fun x x' h => by
    have := congrFun h x
    simpa [eqFn, eq_comm] using this), Finset.card_univ]
  simp

theorem numCols_eqFn (n : ℕ) : numCols (eqFn n) = 2 ^ n := by
  classical
  unfold numCols
  rw [Finset.card_image_of_injective _ (fun y y' h => by
    have := congrFun h y
    simpa [eqFn, eq_comm] using this), Finset.card_univ]
  simp

/-- `D^∥(EQ_n) = 2n`. -/
theorem smpComplexity_eqFn (n : ℕ) : smpComplexity (eqFn n) = 2 * n := by
  rw [smpComplexity_eq, numRows_eqFn, numCols_eqFn, Nat.clog_pow 2 n one_lt_two]
  ring

/-- **Equality** (introduction, after `thm:informal1`): a robust one-bit CDS protocol for
`n`-bit equality has `log₂ (2n) ≤ 6 log₂ q + log₂(5 C³/γ⁴)`, i.e. `log₂ q = Ω(log n)`
(tight by Appendix A). -/
theorem cds_randomness_equality {n : ℕ} {C : CDS (Fin n → Bool) (Fin n → Bool) (Fin 2)}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 < 1 - 2 * ε - δ) (hc : C.Correct (eqFn n) ε)
    (hp : C.Private (eqFn n) δ) :
    Real.logb 2 (2 * n) ≤ 6 * Real.logb 2 (Fintype.card C.R) +
      Real.logb 2 (5 * cdsConst ^ 3 / (1 - 2 * ε - δ) ^ 4) := by
  have h := thm_cds_randomness_lower_bound_log hε hδ hγ hc hp
  rw [smpComplexity_eqFn] at h
  push_cast at h
  exact h

end NLQC.Papers.HasegawaMataraarachchi
