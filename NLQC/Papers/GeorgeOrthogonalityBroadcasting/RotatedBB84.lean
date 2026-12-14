module

public import NLQC.Core.Games.PostInfoBounds
public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.DiscriminationBounds

@[expose] public section

/-!
# The exact uniform-prior value of rotated BB84
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped ComplexOrder Real

/-! ### Overlaps and the upper bound -/

theorem star_qket_dot_eq (i : Fin 2) (v : Fin 2 → ℂ) : star (qket i) ⬝ᵥ v = v i := by
  fin_cases i <;> simp [qket, dotProduct, Fin.sum_univ_two]

theorem bbTheta_unit (θ φ : ℝ) (k : Fin 4) : star (bbTheta θ φ k) ⬝ᵥ bbTheta θ φ k = 1 := by
  fin_cases k
  · exact star_qket_dot_self 0
  · exact star_qket_dot_self 1
  · exact star_bloch_qket_dot _ _
  · exact star_bloch_qket_dot _ _

theorem cos_sub_pi_div_two_half (θ : ℝ) : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
  rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]

theorem sin_sub_pi_div_two_half (θ : ℝ) : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
  rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]

theorem cos_sq_of_two_mul {x y : ℝ} (h : 2 * x = y) : Real.cos x ^ 2 = 1 / 2 + Real.cos y / 2 := by
  rw [Real.cos_sq, h]

theorem sin_sq_of_two_mul {x y : ℝ} (h : 2 * x = y) : Real.sin x ^ 2 = 1 / 2 - Real.cos y / 2 := by
  rw [Real.sin_sq_eq_half_sub, h]

/-- Both `|cos(θ/2)|` and `|sin(θ/2)|` are at most `m = √((1 + |cos θ|)/2)`. -/
theorem abs_cos_sin_half_le (θ : ℝ) :
    |Real.cos (θ / 2)| ≤ √((1 + |Real.cos θ|) / 2) ∧
      |Real.sin (θ / 2)| ≤ √((1 + |Real.cos θ|) / 2) := by
  refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩
  · rw [cos_sq_of_two_mul (y := θ) (by ring)]; linarith [le_abs_self (Real.cos θ)]
  · rw [sin_sq_of_two_mul (y := θ) (by ring)]; linarith [neg_abs_le (Real.cos θ)]

/-- **Overlaps between the two bases**: `|⟨b_i|b_j⟩| ≤ m` for `i ∈ {0, 1}` and `j ∈ {2, 3}`. -/
theorem norm_bbTheta_dot_le (θ φ : ℝ) {i j : Fin 4} (hi : bbCls i = 0) (hj : bbCls j = 1) :
    ‖star (bbTheta θ φ i) ⬝ᵥ bbTheta θ φ j‖ ≤ √((1 + |Real.cos θ|) / 2) := by
  obtain ⟨hc, hs⟩ := abs_cos_sin_half_le θ
  have hi' : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all [bbCls]
  have hj' : j = 2 ∨ j = 3 := by fin_cases j <;> simp_all [bbCls]
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    simp only [bbTheta, Matrix.cons_val, star_qket_dot_eq, bloch_qket] <;>
    first
      | simpa [cos_sub_pi_div_two_half, sin_sub_pi_div_two_half, Complex.norm_exp_ofReal_mul_I,
          -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.norm_real] using hc
      | simpa [cos_sub_pi_div_two_half, sin_sub_pi_div_two_half, Complex.norm_exp_ofReal_mul_I,
          -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.norm_real] using hs

/-- **Upper bound**: for the uniform prior, `Pr_LOSQC ≤ (1 + m)/2` with
`m = √((1 + |cos θ|)/2)`, over all LOSQC strategies with arbitrary finite registers. -/
theorem rotatedBB84_losqcValue_le (θ φ : ℝ) :
    losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta θ φ) ≤
      (1 + √((1 + |Real.cos θ|) / 2)) / 2 := by
  have hsurj : Function.Surjective bbCls := fun θ => by
    fin_cases θ
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have h := losqcValue_le_of_transversal (Θ := Fin 2) (by simp) bbCls hsurj
    (p := fun _ => 1 / 4) (fun _ => by norm_num) (bbTheta θ φ)
    (C := 1 / 4 * (1 + √((1 + |Real.cos θ|) / 2))) (by positivity) fun s hs => by
      rw [Fin.sum_univ_two]
      exact vecMulVec_add_le (bbTheta_unit θ φ _) (bbTheta_unit θ φ _)
        (norm_bbTheta_dot_le θ φ (hs 0) (hs 1)) (by norm_num)
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  ring

/-! ### The attaining strategy -/

/-- Bob's measurement basis `cos α|0⟩ + e^{iφ} sin α|1⟩`, `sin α|0⟩ - e^{iφ} cos α|1⟩`. -/
noncomputable def rotBasis (α φ : ℝ) : Fin 2 → Fin 2 → ℂ :=
  ![![(Real.cos α : ℂ), (Real.sin α : ℂ) * Complex.exp (φ * Complex.I)],
    ![(Real.sin α : ℂ), -(Real.cos α : ℂ) * Complex.exp (φ * Complex.I)]]

theorem rotBasis_complete (α φ : ℝ) : ∑ y, pureState (rotBasis α φ y) = 1 := by
  have hcs : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  have he' : Complex.exp (φ * Complex.I) * (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) = 1 :=
    exp_mul_star_exp φ
  rw [Fin.sum_univ_two]
  ext i j
  simp only [Matrix.add_apply, pureState_apply]
  fin_cases i <;> fin_cases j <;>
    simp [rotBasis, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    first
      | linear_combination hcs
      | linear_combination ((Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2) * he' + hcs
      | ring

/-- The projective measurement in `rotBasis α φ`. -/
noncomputable def rotPOVM (α φ : ℝ) : FinitePOVM (Fin 2) (Fin 2) :=
  rankOnePOVM (rotBasis α φ) (rotBasis_complete α φ)

/-- The decoder with the second basis relabeled: outcome `0` pairs `|0⟩` with `|-n̂⟩`. -/
def bbDecSwap : Fin 2 → Fin 2 → Fin 4 := ![![0, 1], ![3, 2]]

theorem re_trace_pureState_mul_pureState {ι : Type} [Fintype ι] (c b : ι → ℂ) :
    (trace (pureState c * pureState b)).re = ‖star c ⬝ᵥ b‖ ^ 2 := by
  rw [trace_mul_pureState_eq, pureState_mulVec, dotProduct_smul, smul_eq_mul,
    star_dotProduct b c, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem norm_sq_rotBasis_bloch (α β φ : ℝ) :
    ‖star (rotBasis α φ 0) ⬝ᵥ
        ![(Real.cos β : ℂ), (Real.sin β : ℂ) * Complex.exp (φ * Complex.I)]‖ ^ 2 =
      Real.cos (α - β) ^ 2 ∧
    ‖star (rotBasis α φ 1) ⬝ᵥ
        ![(Real.cos β : ℂ), (Real.sin β : ℂ) * Complex.exp (φ * Complex.I)]‖ ^ 2 =
      Real.sin (α - β) ^ 2 := by
  have he : Complex.exp (φ * Complex.I) * (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) = 1 :=
    exp_mul_star_exp φ
  have h0 : star (rotBasis α φ 0) ⬝ᵥ
      ![(Real.cos β : ℂ), (Real.sin β : ℂ) * Complex.exp (φ * Complex.I)] =
        ((Real.cos (α - β) : ℝ) : ℂ) := by
    rw [Real.cos_sub]
    simp [rotBasis, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (Real.sin α : ℂ) * (Real.sin β : ℂ) * he
  have h1 : star (rotBasis α φ 1) ⬝ᵥ
      ![(Real.cos β : ℂ), (Real.sin β : ℂ) * Complex.exp (φ * Complex.I)] =
        ((Real.sin (α - β) : ℝ) : ℂ) := by
    rw [Real.sin_sub]
    simp [rotBasis, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (-(Real.cos α : ℂ) * (Real.sin β : ℂ)) * he
  rw [h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  exact ⟨rfl, rfl⟩

theorem norm_sq_rotBasis_qket_one (α φ : ℝ) :
    ‖star (rotBasis α φ 0) ⬝ᵥ qket 1‖ ^ 2 = Real.sin α ^ 2 ∧
      ‖star (rotBasis α φ 1) ⬝ᵥ qket 1‖ ^ 2 = Real.cos α ^ 2 := by
  constructor <;>
    simp [rotBasis, qket, dotProduct, Fin.sum_univ_two, Complex.norm_exp_ofReal_mul_I,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.norm_real]

theorem bbTheta_eq_rot (θ φ : ℝ) :
    bbTheta θ φ 0 = ![(Real.cos 0 : ℂ), (Real.sin 0 : ℂ) * Complex.exp (φ * Complex.I)] ∧
      bbTheta θ φ 2 =
        ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)] ∧
      bbTheta θ φ 3 = ![(Real.cos ((θ - π) / 2) : ℂ),
        (Real.sin ((θ - π) / 2) : ℂ) * Complex.exp (φ * Complex.I)] := by
  refine ⟨?_, bloch_qket _ _, bloch_qket _ _⟩
  funext i
  fin_cases i <;> simp [bbTheta, qket]

theorem prob_rotPOVM (α θ φ : ℝ) (g : Fin 2 → Fin 2 → Fin 4) (k : Fin 4) :
    (classicalLOSCC (rotPOVM α φ) g).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      ∑ y, (if g (bbCls k) y = k then 1 else 0) *
        ‖star (rotBasis α φ y) ⬝ᵥ bbTheta θ φ k‖ ^ 2 := by
  rw [qket, classicalLOSCC_prob]
  simp only [rotPOVM, rankOnePOVM_effect, re_trace_pureState_mul_pureState]

theorem prob_rotPOVM_of_zero (α θ φ : ℝ) {g : Fin 2 → Fin 2 → Fin 4} {k : Fin 4}
    (h0 : g (bbCls k) 0 = k) (h1 : g (bbCls k) 1 ≠ k) :
    (classicalLOSCC (rotPOVM α φ) g).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      ‖star (rotBasis α φ 0) ⬝ᵥ bbTheta θ φ k‖ ^ 2 := by
  rw [prob_rotPOVM, Fin.sum_univ_two]
  simp only [h0, h1, ↓reduceIte, one_mul, zero_mul, add_zero]

theorem prob_rotPOVM_of_one (α θ φ : ℝ) {g : Fin 2 → Fin 2 → Fin 4} {k : Fin 4}
    (h0 : g (bbCls k) 0 ≠ k) (h1 : g (bbCls k) 1 = k) :
    (classicalLOSCC (rotPOVM α φ) g).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      ‖star (rotBasis α φ 1) ⬝ᵥ bbTheta θ φ k‖ ^ 2 := by
  rw [prob_rotPOVM, Fin.sum_univ_two]
  simp only [h0, h1, ↓reduceIte, one_mul, zero_mul, zero_add]

/-- The decoder `bbDec` with the basis at angle `α`: success `cos²α` on `|0⟩|0⟩, |0⟩|1⟩` and
`cos²(α - θ/2)` on `|1⟩|n̂⟩, |1⟩|-n̂⟩`. -/
theorem prob_rotPOVM_bbDec (α θ φ : ℝ) (k : Fin 4) :
    (classicalLOSCC (rotPOVM α φ) bbDec).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      ![Real.cos α ^ 2, Real.cos α ^ 2, Real.cos (α - θ / 2) ^ 2,
        Real.cos (α - θ / 2) ^ 2] k := by
  obtain ⟨e0, e2, e3⟩ := bbTheta_eq_rot θ φ
  have hs : Real.sin (α - (θ - π) / 2) = Real.cos (α - θ / 2) := by
    rw [show α - (θ - π) / 2 = α - θ / 2 + π / 2 by ring, Real.sin_add_pi_div_two]
  have p0 := prob_rotPOVM_of_zero α θ φ (g := bbDec) (k := 0) (by decide) (by decide)
  have p1 := prob_rotPOVM_of_one α θ φ (g := bbDec) (k := 1) (by decide) (by decide)
  have p2 := prob_rotPOVM_of_zero α θ φ (g := bbDec) (k := 2) (by decide) (by decide)
  have p3 := prob_rotPOVM_of_one α θ φ (g := bbDec) (k := 3) (by decide) (by decide)
  have n0 : ‖star (rotBasis α φ 0) ⬝ᵥ bbTheta θ φ 0‖ ^ 2 = Real.cos α ^ 2 := by
    rw [e0, (norm_sq_rotBasis_bloch α 0 φ).1, sub_zero]
  have n1 : ‖star (rotBasis α φ 1) ⬝ᵥ bbTheta θ φ 1‖ ^ 2 = Real.cos α ^ 2 :=
    (norm_sq_rotBasis_qket_one α φ).2
  have n2 : ‖star (rotBasis α φ 0) ⬝ᵥ bbTheta θ φ 2‖ ^ 2 = Real.cos (α - θ / 2) ^ 2 := by
    rw [e2, (norm_sq_rotBasis_bloch α _ φ).1]
  have n3 : ‖star (rotBasis α φ 1) ⬝ᵥ bbTheta θ φ 3‖ ^ 2 = Real.cos (α - θ / 2) ^ 2 := by
    rw [e3, (norm_sq_rotBasis_bloch α _ φ).2, hs]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  exacts [p0.trans n0, p1.trans n1, p2.trans n2, p3.trans n3]

/-- The relabeled decoder `bbDecSwap`: success `cos²α` on `|0⟩|0⟩, |0⟩|1⟩` and
`sin²(α - θ/2)` on `|1⟩|n̂⟩, |1⟩|-n̂⟩`. -/
theorem prob_rotPOVM_bbDecSwap (α θ φ : ℝ) (k : Fin 4) :
    (classicalLOSCC (rotPOVM α φ) bbDecSwap).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      ![Real.cos α ^ 2, Real.cos α ^ 2, Real.sin (α - θ / 2) ^ 2,
        Real.sin (α - θ / 2) ^ 2] k := by
  obtain ⟨e0, e2, e3⟩ := bbTheta_eq_rot θ φ
  have hc : Real.cos (α - (θ - π) / 2) ^ 2 = Real.sin (α - θ / 2) ^ 2 := by
    rw [show α - (θ - π) / 2 = α - θ / 2 + π / 2 by ring, Real.cos_add_pi_div_two, neg_sq]
  have p0 := prob_rotPOVM_of_zero α θ φ (g := bbDecSwap) (k := 0) (by decide) (by decide)
  have p1 := prob_rotPOVM_of_one α θ φ (g := bbDecSwap) (k := 1) (by decide) (by decide)
  have p2 := prob_rotPOVM_of_one α θ φ (g := bbDecSwap) (k := 2) (by decide) (by decide)
  have p3 := prob_rotPOVM_of_zero α θ φ (g := bbDecSwap) (k := 3) (by decide) (by decide)
  have n0 : ‖star (rotBasis α φ 0) ⬝ᵥ bbTheta θ φ 0‖ ^ 2 = Real.cos α ^ 2 := by
    rw [e0, (norm_sq_rotBasis_bloch α 0 φ).1, sub_zero]
  have n1 : ‖star (rotBasis α φ 1) ⬝ᵥ bbTheta θ φ 1‖ ^ 2 = Real.cos α ^ 2 :=
    (norm_sq_rotBasis_qket_one α φ).2
  have n2 : ‖star (rotBasis α φ 1) ⬝ᵥ bbTheta θ φ 2‖ ^ 2 = Real.sin (α - θ / 2) ^ 2 := by
    rw [e2, (norm_sq_rotBasis_bloch α _ φ).2]
  have n3 : ‖star (rotBasis α φ 0) ⬝ᵥ bbTheta θ φ 3‖ ^ 2 = Real.sin (α - θ / 2) ^ 2 := by
    rw [e3, (norm_sq_rotBasis_bloch α _ φ).1, hc]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  exacts [p0.trans n0, p1.trans n1, p2.trans n2, p3.trans n3]

/-- Bob's measurement angle: bisect `|0⟩` and the nearer of `|±n̂⟩` (on the Bloch sphere),
choosing the sign that maximizes the overlap. -/
noncomputable def rotatedBB84Angle (θ : ℝ) : ℝ :=
  if 0 ≤ Real.cos θ then (if 0 ≤ Real.cos (θ / 2) then θ / 4 else θ / 4 + π / 2)
  else (if 0 ≤ Real.sin (θ / 2) then θ / 4 - π / 4 else θ / 4 + π / 4)

/-- The decoder: if `cos θ < 0`, the second basis is relabeled. -/
noncomputable def rotatedBB84Dec (θ : ℝ) : Fin 2 → Fin 2 → Fin 4 :=
  if 0 ≤ Real.cos θ then bbDec else bbDecSwap

/-- **The attaining LOSCC strategy**: Alice measures her classical label, Bob measures
`rotPOVM (rotatedBB84Angle θ) φ`, they exchange outcomes and both output
`rotatedBB84Dec θ x y`. -/
noncomputable def rotatedBB84Strategy (θ φ : ℝ) :
    LOSCCStrategy (Fin 2) (Fin 2) Unit (Fin 2) (Fin 2) (Fin 2) Unit Unit (Fin 4) :=
  classicalLOSCC (rotPOVM (rotatedBB84Angle θ) φ) (rotatedBB84Dec θ)

/-- **Attainment**: `rotatedBB84Strategy θ φ` identifies every state with probability exactly
`(1 + m)/2`, `m = √((1 + |cos θ|)/2)`, for all real `θ` and `φ`. -/
theorem rotatedBB84_attains (θ φ : ℝ) (k : Fin 4) :
    (rotatedBB84Strategy θ φ).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      (1 + √((1 + |Real.cos θ|) / 2)) / 2 := by
  have hcθ := cos_sq_of_two_mul (x := θ / 2) (y := θ) (by ring)
  have hsθ := sin_sq_of_two_mul (x := θ / 2) (y := θ) (by ring)
  unfold rotatedBB84Strategy rotatedBB84Angle rotatedBB84Dec
  by_cases h : 0 ≤ Real.cos θ
  · -- `m = |cos(θ/2)|`
    have hm : √((1 + |Real.cos θ|) / 2) = |Real.cos (θ / 2)| := by
      rw [abs_of_nonneg h, ← Real.sqrt_sq_eq_abs, hcθ]; ring_nf
    simp only [h, ↓reduceIte, prob_rotPOVM_bbDec, hm]
    by_cases h' : 0 ≤ Real.cos (θ / 2)
    · have e1 := cos_sq_of_two_mul (x := θ / 4) (y := θ / 2) (by ring)
      have e2 := cos_sq_of_two_mul (x := θ / 4 - θ / 2) (y := -(θ / 2)) (by ring)
      rw [Real.cos_neg] at e2
      simp only [h', ↓reduceIte, abs_of_nonneg h']
      fin_cases k <;> simp [e1, e2] <;> ring
    · have e1 := cos_sq_of_two_mul (x := θ / 4 + π / 2) (y := θ / 2 + π) (by ring)
      have e2 := cos_sq_of_two_mul (x := θ / 4 + π / 2 - θ / 2) (y := π - θ / 2) (by ring)
      rw [Real.cos_add_pi] at e1
      rw [Real.cos_pi_sub] at e2
      simp only [h', ↓reduceIte, abs_of_neg (not_le.mp h')]
      fin_cases k <;> simp [e1, e2] <;> ring
  · -- `m = |sin(θ/2)|`
    have hm : √((1 + |Real.cos θ|) / 2) = |Real.sin (θ / 2)| := by
      rw [abs_of_neg (not_le.mp h), ← Real.sqrt_sq_eq_abs, hsθ]; ring_nf
    simp only [h, ↓reduceIte, prob_rotPOVM_bbDecSwap, hm]
    by_cases h' : 0 ≤ Real.sin (θ / 2)
    · have e1 := cos_sq_of_two_mul (x := θ / 4 - π / 4) (y := θ / 2 - π / 2) (by ring)
      have e2 := sin_sq_of_two_mul (x := θ / 4 - π / 4 - θ / 2) (y := -(θ / 2 + π / 2))
        (by ring)
      rw [Real.cos_sub_pi_div_two] at e1
      rw [Real.cos_neg, Real.cos_add_pi_div_two] at e2
      simp only [h', ↓reduceIte, abs_of_nonneg h']
      fin_cases k <;> simp [e1, e2] <;> ring
    · have e1 := cos_sq_of_two_mul (x := θ / 4 + π / 4) (y := θ / 2 + π / 2) (by ring)
      have e2 := sin_sq_of_two_mul (x := θ / 4 + π / 4 - θ / 2) (y := π / 2 - θ / 2)
        (by ring)
      rw [Real.cos_add_pi_div_two] at e1
      rw [Real.cos_pi_div_two_sub] at e2
      simp only [h', ↓reduceIte, abs_of_neg (not_le.mp h')]
      fin_cases k <;> simp [e1, e2] <;> ring

/-- **Attainment, as an error**: `rotatedBB84Strategy θ φ` fails jointly on every input with
probability exactly `(1 - m)/2`. -/
theorem rotatedBB84_attains_error (θ φ : ℝ) (k : Fin 4) :
    1 - (rotatedBB84Strategy θ φ).prob (qket (bbCls k)) (bbTheta θ φ k) k =
      (1 - √((1 + |Real.cos θ|) / 2)) / 2 := by
  rw [rotatedBB84_attains]; ring

/-- The same strategy as an LOSQC strategy (`quantumLOSQC`), with the same success
probabilities. -/
theorem rotatedBB84_attains_losqc (θ φ : ℝ) (k : Fin 4) :
    (quantumLOSQC (rotPOVM (rotatedBB84Angle θ) φ) (rotatedBB84Dec θ)).prob (qket (bbCls k))
        (bbTheta θ φ k) k = (1 + √((1 + |Real.cos θ|) / 2)) / 2 := by
  rw [qket, quantumLOSQC_prob_eq_classical, ← qket]
  exact rotatedBB84_attains θ φ k

/-! ### Exact values and worst-case error -/

theorem rotatedBB84_losccValue_ge (θ φ : ℝ) :
    (1 + √((1 + |Real.cos θ|) / 2)) / 2 ≤
      losccValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta θ φ) := by
  have h := le_losccValue (p := fun _ => (1 : ℝ) / 4) (a := fun k => qket (bbCls k))
    (b := bbTheta θ φ) (fun _ => by norm_num) (fun k => star_qket_dot_self _)
    (bbTheta_unit θ φ) (rotatedBB84Strategy θ φ)
  simp only [rotatedBB84_attains, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith

/-- **`Pr_LOSQC = Pr_LOSCC`** for rotated BB84 with the uniform prior (two classical labels). -/
theorem rotatedBB84_losqcValue_eq_losccValue (θ φ : ℝ) :
    losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta θ φ) =
      losccValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta θ φ) :=
  losqcValue_eq_losccValue (Θ := Fin 2) (by simp) bbCls (fun _ => by norm_num) (bbTheta θ φ)

/-- **The exact rotated-BB84 LOSQC value**: for the uniform prior and all real `θ`, `φ`,
`Pr_LOSQC = (1 + √((1 + |cos θ|)/2))/2`. -/
theorem rotatedBB84_losqcValue (θ φ : ℝ) :
    losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta θ φ) =
      (1 + √((1 + |Real.cos θ|) / 2)) / 2 :=
  le_antisymm (rotatedBB84_losqcValue_le θ φ)
    ((rotatedBB84_losccValue_ge θ φ).trans (rotatedBB84_losqcValue_eq_losccValue θ φ).ge)

/-- **The exact rotated-BB84 LOSCC value**: `Pr_LOSCC = (1 + √((1 + |cos θ|)/2))/2`. -/
theorem rotatedBB84_losccValue (θ φ : ℝ) :
    losccValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta θ φ) =
      (1 + √((1 + |Real.cos θ|) / 2)) / 2 := by
  rw [← rotatedBB84_losqcValue_eq_losccValue, rotatedBB84_losqcValue]

theorem exists_le_of_sum_le {f : Fin 4 → ℝ} {c : ℝ} (h : ∑ k, 1 / 4 * f k ≤ c) :
    ∃ k, f k ≤ c := by
  by_contra hne
  push Not at hne
  rw [Fin.sum_univ_four] at h
  linarith [hne 0, hne 1, hne 2, hne 3]

/-- **Worst-case error, LOSQC**: every LOSQC strategy (no pre-shared entanglement, arbitrary
finite registers) fails jointly on some input with probability at least `(1 - m)/2`. -/
theorem rotatedBB84_worst_error (θ φ : ℝ) {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]
    (S : LOSQCStrategy (Fin 2) (Fin 2) A₀ B₁ B₀ A₁ (Fin 4)) :
    ∃ k, (1 - √((1 + |Real.cos θ|) / 2)) / 2 ≤ 1 - S.prob (qket (bbCls k)) (bbTheta θ φ k) k := by
  have h := le_losqcValue (p := fun _ => (1 : ℝ) / 4) (a := fun k => qket (bbCls k))
    (b := bbTheta θ φ) (fun _ => by norm_num) (fun k => star_qket_dot_self _)
    (bbTheta_unit θ φ) S
  rw [rotatedBB84_losqcValue] at h
  obtain ⟨k, hk⟩ := exists_le_of_sum_le h
  exact ⟨k, by linarith⟩

/-- **Worst-case error, LOSCC**: the same for every LOSCC strategy. -/
theorem rotatedBB84_worst_error_loscc (θ φ : ℝ) {A' B' X Y Ea Eb : Type} [Fintype A']
    [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype X] [Fintype Y] [Fintype Ea]
    [Fintype Eb] (S : LOSCCStrategy (Fin 2) (Fin 2) A' B' X Y Ea Eb (Fin 4)) :
    ∃ k, (1 - √((1 + |Real.cos θ|) / 2)) / 2 ≤ 1 - S.prob (qket (bbCls k)) (bbTheta θ φ k) k := by
  have h := le_losccValue (p := fun _ => (1 : ℝ) / 4) (a := fun k => qket (bbCls k))
    (b := bbTheta θ φ) (fun _ => by norm_num) (fun k => star_qket_dot_self _)
    (bbTheta_unit θ φ) S
  rw [rotatedBB84_losccValue] at h
  obtain ⟨k, hk⟩ := exists_le_of_sum_le h
  exact ⟨k, by linarith⟩

/-! ### The error in trigonometric form and special angles -/

/-- `(1 - m)/2 = sin²(γ/4)` with `γ = arccos |cos θ| ∈ [0, π/2]`, the acute angle between the
unoriented Bloch axes of the two bases. -/
theorem rotatedBB84_error_eq (θ : ℝ) :
    (1 - √((1 + |Real.cos θ|) / 2)) / 2 = Real.sin (Real.arccos |Real.cos θ| / 4) ^ 2 := by
  set γ := Real.arccos |Real.cos θ|
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg _
  have hγπ : γ ≤ π := Real.arccos_le_pi _
  have hcos : Real.cos γ = |Real.cos θ| :=
    Real.cos_arccos (by linarith [abs_nonneg (Real.cos θ)]) (Real.abs_cos_le_one θ)
  have hhalf : Real.cos (γ / 2) = √((1 + |Real.cos θ|) / 2) := by
    rw [← hcos, ← Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
      by linarith⟩), cos_sq_of_two_mul (y := γ) (by ring)]
    ring_nf
  rw [sin_sq_of_two_mul (x := γ / 4) (y := γ / 2) (by ring), hhalf]
  ring

/-- **Special angles**: the exact error `(1 - m)/2` is `0` at `θ = 0` and `θ = π`,
`sin²(π/16)` at `θ = π/4`, and `(2 - √2)/4` at `θ = π/2`. -/
theorem rotatedBB84_error_values :
    (1 - √((1 + |Real.cos 0|) / 2)) / 2 = 0 ∧
      (1 - √((1 + |Real.cos (π / 4)|) / 2)) / 2 = Real.sin (π / 16) ^ 2 ∧
      (1 - √((1 + |Real.cos (π / 2)|) / 2)) / 2 = (2 - √2) / 4 ∧
      (1 - √((1 + |Real.cos π|) / 2)) / 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [rotatedBB84_error_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith
      [Real.pi_pos], by linarith [Real.pi_pos]⟩), Real.arccos_cos (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    ring_nf
  · rw [rotatedBB84_error_eq, Real.cos_pi_div_two, abs_zero, Real.arccos_zero,
      sin_sq_of_two_mul (y := π / 4) (by ring), Real.cos_pi_div_four]
    ring
  · simp

/-- At `θ = π/2` the exact value is `cos²(π/8) = (2 + √2)/4` (`BB84_losqcValue`). -/
theorem rotatedBB84_losqcValue_pi_div_two :
    losqcValue (fun _ => 1 / 4) (fun k => qket (bbCls k)) (bbTheta (π / 2) 0) =
      (2 + √2) / 4 := by
  have h := rotatedBB84_error_values.2.2.1
  rw [rotatedBB84_losqcValue]
  linarith

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
