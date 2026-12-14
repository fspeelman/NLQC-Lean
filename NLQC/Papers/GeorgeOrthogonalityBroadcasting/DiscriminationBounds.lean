module

public import NLQC.Core.Games.QPVAverageError
public import NLQC.Math.SqrtInequalities
public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.QPVExamples

@[expose] public section

/-!
# LOSQC error bounds: `thm:discrimination-cond` and its corollaries
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped ComplexOrder Real Kronecker

/-! ### The theorem and the product lemma -/

section Theorem

variable {ιA ιB A₀ B₁ B₀ A₁ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁] [Fintype B₀]
  [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K] [DecidableEq K]

/-- **`thm:discrimination-cond`, sharpened**: an LOSQC strategy identifying each of
`|a₀⟩|b₀⟩`, `|a₁⟩|b₁⟩`, `|a₂⟩|b_θ⟩`, `|a₃⟩|b_ω⟩` with probability at least `1 - ε` has
`1 ≤ 2|z₁| √(ε(1-ε)) / |⟨a₀|a₁⟩| + |z₂| √(1 - |⟨b₀|b₁⟩|²) + √(1 - |⟨a₂|a₃⟩|²) + 2ε`. -/
theorem discrimination_cond_sharp (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    {k₀ k₁ k₂ k₃ : K} (h01 : k₀ ≠ k₁) (h23 : k₂ ≠ k₃) {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) (ha01 : star a₀ ⬝ᵥ a₁ ≠ 0) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {ε : ℝ}
    (hp₀ : 1 - ε ≤ S.prob a₀ b₀ k₀) (hp₁ : 1 - ε ≤ S.prob a₁ b₁ k₁)
    (hp₂ : 1 - ε ≤ S.prob a₂ (bloch b₀ b₁ θ φ) k₂)
    (hp₃ : 1 - ε ≤ S.prob a₃ (bloch b₀ b₁ ω φ') k₃) :
    1 ≤ 2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ +
      |zTwo θ ω| * √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) + √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) + 2 * ε :=
  discrimination_cond S h01 h23 ha₀ ha₁ ha₂ ha₃ ha01 hb₀ hb₁ hθ hω hp₀ hp₁ hp₂ hp₃

/-- **`thm:discrimination-cond`** as printed (`Eq:thm-ineq`). -/
theorem discrimination_cond_source (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    {k₀ k₁ k₂ k₃ : K} (h01 : k₀ ≠ k₁) (h23 : k₂ ≠ k₃) {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) (ha01 : star a₀ ⬝ᵥ a₁ ≠ 0) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {ε : ℝ}
    (hp₀ : 1 - ε ≤ S.prob a₀ b₀ k₀) (hp₁ : 1 - ε ≤ S.prob a₁ b₁ k₁)
    (hp₂ : 1 - ε ≤ S.prob a₂ (bloch b₀ b₁ θ φ) k₂)
    (hp₃ : 1 - ε ≤ S.prob a₃ (bloch b₀ b₁ ω φ') k₃) :
    1 ≤ 2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ ^ 2 +
      |zTwo θ ω| * √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) + √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) + 2 * ε :=
  discrimination_cond_printed S h01 h23 ha₀ ha₁ ha₂ ha₃ ha01 hb₀ hb₁ hθ hω hp₀ hp₁ hp₂ hp₃

end Theorem

/-- **`Lem:prod-norm`, corrected**: `‖ρ ⊗ σ - ρ' ⊗ σ'‖₁ ≤ ‖ρ - ρ'‖₁ + ‖σ - σ'‖₁` for density
matrices. -/
theorem prod_norm_corrected {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ ρ' : Matrix m m ℂ} {σ σ' : Matrix n n ℂ} (hρ' : ρ'.PosSemidef) (hσ : σ.PosSemidef)
    (hρ'1 : trace ρ' = 1) (hσ1 : trace σ = 1) :
    traceNorm (ρ ⊗ₖ σ - ρ' ⊗ₖ σ') ≤ traceNorm (ρ - ρ') + traceNorm (σ - σ') := by
  have := traceDist_kronecker_le (ρ := ρ) (σ' := σ') hρ' hσ hρ'1 hσ1
  unfold traceDist at this
  linarith

/-- **`Lem:prod-norm` as printed is false**: with `W = Y = 1` on `ℂ²`, `X = 1` and `Z = 0` on
`ℂ`, `‖W ⊗ X - Y ⊗ Z‖₁ = 2 > 1 = ‖W - Y‖₁ + ‖X - Z‖₁`. -/
theorem not_prod_norm_source :
    ∃ (W Y : Matrix (Fin 2) (Fin 2) ℂ) (X Z : Matrix (Fin 1) (Fin 1) ℂ),
      W.PosSemidef ∧ (1 - W).PosSemidef ∧ Y.PosSemidef ∧ (1 - Y).PosSemidef ∧
      X.PosSemidef ∧ (1 - X).PosSemidef ∧ Z.PosSemidef ∧ (1 - Z).PosSemidef ∧
      traceNorm (W - Y) + traceNorm (X - Z) < traceNorm (W ⊗ₖ X - Y ⊗ₖ Z) :=
  not_prod_norm

/-! ### Qubit vectors -/

/-- `|0⟩`, `|1⟩` of `ℂ²`. -/
def qket (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1

theorem star_qket_dot (i j : Fin 2) : star (qket i) ⬝ᵥ qket j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [qket, dotProduct, Fin.sum_univ_two]

theorem star_qket_dot_self (i : Fin 2) : star (qket i) ⬝ᵥ qket i = 1 := by
  rw [star_qket_dot, ite_eq_left_iff.mpr fun h => absurd rfl h]

theorem star_qket_dot_01 : star (qket 0) ⬝ᵥ qket 1 = 0 := by
  rw [star_qket_dot]; rfl

theorem star_bloch_qket_dot (θ φ : ℝ) :
    star (bloch (qket 0) (qket 1) θ φ) ⬝ᵥ bloch (qket 0) (qket 1) θ φ = 1 :=
  star_bloch_dot (star_qket_dot_self 0) (star_qket_dot_self 1) star_qket_dot_01 θ φ

theorem bloch_qket (θ φ : ℝ) : bloch (qket 0) (qket 1) θ φ =
    ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)] := by
  funext i
  fin_cases i <;> simp [bloch, qket]

theorem inv_sqrt_two_eq : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 / 2 : ℝ) : ℂ) := by
  have h : (√2 : ℝ) ≠ 0 := by positivity
  rw [← Complex.ofReal_inv]
  congr 1
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-! ### `cor:LOSQC-BB84` -/

/-- Bob's states `|0⟩, |1⟩, |n̂⟩, |-n̂⟩` with `|n̂⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩` and
`|-n̂⟩ = cos((θ - π)/2)|0⟩ + e^{iφ} sin((θ - π)/2)|1⟩`. -/
noncomputable def bbTheta (θ φ : ℝ) : Fin 4 → Fin 2 → ℂ :=
  ![qket 0, qket 1, bloch (qket 0) (qket 1) θ φ, bloch (qket 0) (qket 1) (θ - π) φ]

theorem norm_zOne_bb (θ φ : ℝ) : ‖zOne θ (θ - π) φ φ‖ = |Real.sin θ| := by
  have hz : zOne θ (θ - π) φ φ = (Real.sin θ : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I) := by
    rw [zOne, Real.sin_sub_pi, Complex.ofReal_neg, Complex.ofReal_neg]
    ring_nf
  rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem zTwo_bb (θ : ℝ) : zTwo θ (θ - π) = Real.cos θ := by
  rw [zTwo, Real.cos_sub_pi]; ring

variable {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁]
  [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]

/-- **`cor:LOSQC-BB84`, corrected**: if an LOSQC strategy identifies each of
`|0⟩|0⟩, |0⟩|1⟩, |1⟩|n̂⟩, |1⟩|-n̂⟩` with probability at least `1 - ε`, then
`ε ≥ (1 - |cos θ| - (√2 - 1) sin²θ) / (2 (1 + sin²θ))`. -/
theorem LOSQC_BB84 (S : LOSQCStrategy (Fin 2) (Fin 2) A₀ B₁ B₀ A₁ (Fin 4)) {θ φ ε : ℝ}
    (h : ∀ k, 1 - ε ≤ S.prob (qket (bbCls k)) (bbTheta θ φ k) k) :
    (1 - |Real.cos θ| - (√2 - 1) * Real.sin θ ^ 2) / (2 * (1 + Real.sin θ ^ 2)) ≤ ε := by
  have hd := discrimination_cond S (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3) (by decide)
    (by decide) (a₀ := qket 0) (a₁ := qket 0) (a₂ := qket 1) (a₃ := qket 1)
    (star_qket_dot_self 0) (star_qket_dot_self 0) (star_qket_dot_self 1)
    (star_qket_dot_self 1) (by rw [star_qket_dot_self]; exact one_ne_zero) (b₀ := qket 0)
    (b₁ := qket 1) (star_qket_dot_self 0) (star_qket_dot_self 1) (star_bloch_qket_dot θ φ)
    (star_bloch_qket_dot (θ - π) φ) (by simpa [bbCls, bbTheta] using h 0)
    (by simpa [bbCls, bbTheta] using h 1) (by simpa [bbCls, bbTheta] using h 2)
    (by simpa [bbCls, bbTheta] using h 3)
  rw [norm_zOne_bb, zTwo_bb, star_qket_dot_self, star_qket_dot_self, star_qket_dot_01] at hd
  norm_num at hd
  rw [← sq_abs (Real.sin θ)]
  exact bb84_root (abs_nonneg _) (by rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]) (by linarith)

/-- The bound of `LOSQC_BB84` at `θ = π/2` is `(2 - √2)/4 = 1 - cos²(π/8)`. -/
theorem bb84_bound_pi_div_two :
    (1 - |Real.cos (π / 2)| - (√2 - 1) * Real.sin (π / 2) ^ 2) /
      (2 * (1 + Real.sin (π / 2) ^ 2)) = (2 - √2) / 4 := by
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

theorem bbTheta_pi_div_two : bbTheta (π / 2) 0 = bbBob := by
  have hc : Real.cos (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four]
  have hs : Real.sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four]
  have hc' : Real.cos ((π / 2 - π) / 2) = √2 / 2 := by
    rw [show (π / 2 - π) / 2 = -(π / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have hs' : Real.sin ((π / 2 - π) / 2) = -(√2 / 2) := by
    rw [show (π / 2 - π) / 2 = -(π / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
  have hi : (√2)⁻¹ = √2 / 2 := by
    have h : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  simp only [bbTheta, bloch_qket]
  funext k i
  fin_cases k <;> fin_cases i <;>
    simp [bbBob, rvec, bbBobS, bbBobU, qket, hc, hs, hc', hs', hi]

/-- **`cor:LOSQC-BB84` is tight at `θ = π/2`**: Alice measures her bit and Bob the Breidbart
basis, identifying each state with probability exactly `1 - (2 - √2)/4`. -/
theorem LOSQC_BB84_tight (k : Fin 4) :
    (quantumLOSQC (realPOVM (breidbart _ _) (breidbart_complete cos_sin_pi_div_eight.1)) bbDec).prob
      (qket (bbCls k)) (bbTheta (π / 2) 0 k) k = 1 - (2 - √2) / 4 := by
  rw [bbTheta_pi_div_two, qket, bb84_breidbart]; ring

/-- **`eq:min-epsilon` as printed fails at `θ = π/2`**: the source's lower bound
`(1 - cos θ + (1 + √2) sin²θ) / (2 (1 + sin²θ))` on the error equals `(2 + √2)/4` there, but the
Breidbart strategy has error `(2 - √2)/4` on every state. -/
theorem not_LOSQC_BB84_source :
    (∀ k, 1 - (2 - √2) / 4 ≤
      (quantumLOSQC (realPOVM (breidbart _ _) (breidbart_complete cos_sin_pi_div_eight.1))
        bbDec).prob (qket (bbCls k)) (bbTheta (π / 2) 0 k) k) ∧
      (2 - √2) / 4 < (1 - Real.cos (π / 2) + (1 + √2) * Real.sin (π / 2) ^ 2) /
        (2 * (1 + Real.sin (π / 2) ^ 2)) := by
  refine ⟨fun k => (LOSQC_BB84_tight k).ge, ?_⟩
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have : 0 < √2 := by positivity
  linarith

/-! ### The generalized Breidbart measurement -/

/-- Bob's states of `bbTheta θ 0` as real vectors. -/
noncomputable def bbReal (θ : ℝ) : Fin 4 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1], ![Real.cos (θ / 2), Real.sin (θ / 2)],
    ![Real.cos ((θ - π) / 2), Real.sin ((θ - π) / 2)]]

theorem bbTheta_zero_eq (θ : ℝ) : bbTheta θ 0 = fun k => rvec (bbReal θ k) := by
  simp only [bbTheta, bloch_qket]
  funext k i
  fin_cases k <;> fin_cases i <;> simp [bbReal, rvec, qket]

/-- **The generalized Breidbart measurement** (the remark after `cor:LOSQC-BB84`): Bob measures
`cos(θ/4)|0⟩ + sin(θ/4)|1⟩` and its orthogonal vector; every state of `bbTheta θ 0` is then
identified with probability `cos²(θ/4)`, i.e. with error `sin²(θ/4)`. -/
theorem LOSQC_BB84_breidbart_general (θ : ℝ) (k : Fin 4) :
    (quantumLOSQC (realPOVM (breidbart (Real.cos (θ / 4)) (Real.sin (θ / 4)))
        (breidbart_complete (Real.cos_sq_add_sin_sq (θ / 4)))) bbDec).prob
      (qket (bbCls k)) (bbTheta θ 0 k) k = 1 - Real.sin (θ / 4) ^ 2 := by
  have hcs : Real.cos (θ / 4) ^ 2 + Real.sin (θ / 4) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 4)
  have hc2 : Real.cos (θ / 2) = Real.cos (θ / 4) ^ 2 - Real.sin (θ / 4) ^ 2 := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul]; linarith
  have hs2 : Real.sin (θ / 2) = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, Real.sin_two_mul]
  have hc3 : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
    rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
  have hs3 : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
    rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
  rw [bbTheta_zero_eq, qket, quantumLOSQC_prob]
  simp only [realPOVM, re_trace_pureState_rvec]
  fin_cases k <;> simp [Fin.sum_univ_two, bbCls, bbDec, bbReal, breidbart, hc3, hs3, hc2, hs2] <;>
    first
      | linear_combination hcs
      | linear_combination (Real.cos (θ / 4) ^ 2 *
          (Real.cos (θ / 4) ^ 2 + Real.sin (θ / 4) ^ 2 + 1) + 1) * hcs

/-! ### The Shifts example -/

/-- `|+⟩`, `|-⟩`. -/
noncomputable def qplus : Fin 2 → ℂ := ![invSqrtTwo, invSqrtTwo]

noncomputable def qminus : Fin 2 → ℂ := ![invSqrtTwo, -invSqrtTwo]

/-- Alice's states of the bipartite **Shifts** ensemble: `|00⟩, |+-⟩, |-1⟩, |1+⟩`. -/
noncomputable def shiftsAlice : Fin 4 → Fin 2 × Fin 2 → ℂ :=
  ![prod2 (qket 0) (qket 0), prod2 qplus qminus, prod2 qminus (qket 1), prod2 (qket 1) qplus]

/-- Bob's states `|0⟩, |1⟩, |+⟩, |-⟩` (`θ = ±π/2`, `φ = 0`; `shiftsBob_two`,
`shiftsBob_three`). -/
noncomputable def shiftsBob : Fin 4 → Fin 2 → ℂ :=
  ![qket 0, qket 1, bloch (qket 0) (qket 1) (π / 2) 0, bloch (qket 0) (qket 1) (-(π / 2)) 0]

theorem shiftsBob_two : shiftsBob 2 = qplus := by
  have h : Real.cos (π / 2 / 2) = √2 / 2 ∧ Real.sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨rfl, rfl⟩
  funext i
  fin_cases i <;> simp [shiftsBob, bloch_qket, qplus, invSqrtTwo, h, inv_sqrt_two_eq]

theorem shiftsBob_three : shiftsBob 3 = qminus := by
  have h : Real.cos (-(π / 2) / 2) = √2 / 2 ∧ Real.sin (-(π / 2) / 2) = -(√2 / 2) := by
    rw [show -(π / 2) / 2 = -(π / 4) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    exact ⟨rfl, rfl⟩
  funext i
  fin_cases i <;> simp [shiftsBob, bloch_qket, qminus, invSqrtTwo, h, inv_sqrt_two_eq]

theorem star_qplus_qminus :
    star qplus ⬝ᵥ qplus = 1 ∧ star qminus ⬝ᵥ qminus = 1 ∧ star (qket 0) ⬝ᵥ qplus = invSqrtTwo ∧
      star (qket 0) ⬝ᵥ qminus = invSqrtTwo ∧ star qminus ⬝ᵥ qket 1 = -invSqrtTwo ∧
      star (qket 1) ⬝ᵥ qplus = invSqrtTwo := by
  have h := invSqrtTwo_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [qplus, qminus, qket, dotProduct, Fin.sum_univ_two, conj_invSqrtTwo] <;>
    linear_combination 2 * h

/-- **The Shifts example**: if an LOSQC strategy identifies each of the four bipartite Shifts
states with probability at least `1 - ε`, then `ε > 5.52 × 10⁻⁴`. -/
theorem shifts_error (S : LOSQCStrategy (Fin 2 × Fin 2) (Fin 2) A₀ B₁ B₀ A₁ (Fin 4)) {ε : ℝ}
    (h : ∀ k, 1 - ε ≤ S.prob (shiftsAlice k) (shiftsBob k) k) : 0.000552 < ε := by
  obtain ⟨hpp, hmm, h0p, h0m, hm1, h1p⟩ := star_qplus_qminus
  have hsq := invSqrtTwo_sq
  have hd := discrimination_cond S (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3) (by decide)
    (by decide) (a₀ := prod2 (qket 0) (qket 0)) (a₁ := prod2 qplus qminus)
    (a₂ := prod2 qminus (qket 1)) (a₃ := prod2 (qket 1) qplus)
    (by rw [star_prod2_dot, star_qket_dot_self, one_mul])
    (by rw [star_prod2_dot, hpp, hmm, one_mul])
    (by rw [star_prod2_dot, hmm, star_qket_dot_self, one_mul])
    (by rw [star_prod2_dot, hpp, star_qket_dot_self, one_mul])
    (by rw [star_prod2_dot, h0p, h0m, hsq]; norm_num)
    (b₀ := qket 0) (b₁ := qket 1) (star_qket_dot_self 0) (star_qket_dot_self 1)
    (star_bloch_qket_dot (π / 2) 0) (star_bloch_qket_dot (-(π / 2)) 0) (h 0) (h 1) (h 2) (h 3)
  have hz1 : ‖zOne (π / 2) (-(π / 2)) 0 0‖ = 1 := by
    simp [zOne, Real.sin_neg]
  have hz2 : zTwo (π / 2) (-(π / 2)) = 0 := by simp [zTwo, Real.cos_neg]
  have h01 : ‖star (prod2 (qket 0) (qket 0)) ⬝ᵥ prod2 qplus qminus‖ = 1 / 2 := by
    rw [star_prod2_dot, h0p, h0m, hsq]; norm_num
  have h23 : ‖star (prod2 qminus (qket 1)) ⬝ᵥ prod2 (qket 1) qplus‖ ^ 2 = 1 / 4 := by
    rw [star_prod2_dot, hm1, h1p, neg_mul, hsq, norm_neg]; norm_num
  rw [hz1, hz2, h01, h23] at hd
  by_contra hε
  push Not at hε
  have hx : √(ε * (1 - ε)) ≤ 0.024 := by
    rw [show (0.024 : ℝ) = √(0.024 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : √(1 - 1 / 4 : ℝ) ≤ 0.8661 := by
    rw [show (0.8661 : ℝ) = √(0.8661 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith

/-! ### The Shifts example: uniform-average error -/

theorem star_qplus_dot_qminus : star qplus ⬝ᵥ qminus = 0 := by
  have h := invSqrtTwo_sq
  simp [qplus, qminus, dotProduct, Fin.sum_univ_two, conj_invSqrtTwo]

/-- `|0⟩ = cos(π/4)|+⟩ + sin(π/4)|-⟩` and `|1⟩ = cos(-π/4)|+⟩ + sin(-π/4)|-⟩`. -/
theorem bloch_qplus_qminus :
    bloch qplus qminus (π / 2) 0 = qket 0 ∧ bloch qplus qminus (-(π / 2)) 0 = qket 1 := by
  have h : Real.cos (π / 2 / 2) = √2 / 2 ∧ Real.sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨rfl, rfl⟩
  have h' : Real.cos (-(π / 2) / 2) = √2 / 2 ∧ Real.sin (-(π / 2) / 2) = -(√2 / 2) := by
    rw [show -(π / 2) / 2 = -(π / 4) by ring, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    exact ⟨rfl, rfl⟩
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  constructor <;> funext i <;> fin_cases i <;>
    simp [bloch, qplus, qminus, qket, invSqrtTwo, h, h', inv_sqrt_two_eq, Complex.ofReal_div] <;>
    linear_combination (1 / 2 : ℂ) * h2

theorem shiftsAlice_unit (k : Fin 4) : star (shiftsAlice k) ⬝ᵥ shiftsAlice k = 1 := by
  obtain ⟨hpp, hmm, -, -, -, -⟩ := star_qplus_qminus
  fin_cases k
  · change star (prod2 (qket 0) (qket 0)) ⬝ᵥ prod2 (qket 0) (qket 0) = 1
    rw [star_prod2_dot, star_qket_dot_self, one_mul]
  · change star (prod2 qplus qminus) ⬝ᵥ prod2 qplus qminus = 1
    rw [star_prod2_dot, hpp, hmm, one_mul]
  · change star (prod2 qminus (qket 1)) ⬝ᵥ prod2 qminus (qket 1) = 1
    rw [star_prod2_dot, hmm, star_qket_dot_self, one_mul]
  · change star (prod2 (qket 1) qplus) ⬝ᵥ prod2 (qket 1) qplus = 1
    rw [star_prod2_dot, hpp, star_qket_dot_self, one_mul]

theorem shiftsBob_unit (k : Fin 4) : star (shiftsBob k) ⬝ᵥ shiftsBob k = 1 := by
  fin_cases k
  · exact star_qket_dot_self 0
  · exact star_qket_dot_self 1
  · exact star_bloch_qket_dot _ _
  · exact star_bloch_qket_dot _ _

/-- **The Shifts threshold**: `(10 - √3 - 2√17)/20 > 69/125000 = 5.52 × 10⁻⁴`. -/
theorem shifts_threshold_gt : (69 : ℝ) / 125000 < (10 - √3 - 2 * √17) / 20 := by
  have h3 : √3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = √(1.7321 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h17 : √17 < 4.1232 := by
    rw [show (4.1232 : ℝ) = √(4.1232 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **The Shifts example, uniform-average error**: for every LOSQC strategy (no pre-shared
entanglement, arbitrary finite registers), the joint failure probability averaged over the four
equiprobable bipartite Shifts states is at least `(10 - √3 - 2√17)/20 ≈ 1.087 × 10⁻³`. -/
theorem shifts_average_error (S : LOSQCStrategy (Fin 2 × Fin 2) (Fin 2) A₀ B₁ B₀ A₁ (Fin 4)) :
    (10 - √3 - 2 * √17) / 20 ≤ (∑ k, (1 - S.prob (shiftsAlice k) (shiftsBob k) k)) / 4 := by
  obtain ⟨hpp, hmm, h0p, h0m, hm1, h1p⟩ := star_qplus_qminus
  obtain ⟨hb0, hb1⟩ := bloch_qplus_qminus
  have hsq := invSqrtTwo_sq
  set e : Fin 4 → ℝ := fun k => 1 - S.prob (shiftsAlice k) (shiftsBob k) k
  have hp : ∀ k, 1 - e k ≤ S.prob (shiftsAlice k) (shiftsBob k) k := fun k => by simp [e]
  have he0 : ∀ k, 0 ≤ e k := fun k => by
    simp only [e]; linarith [S.prob_le_one (shiftsAlice_unit k) (shiftsBob_unit k) k]
  rw [Fin.sum_univ_four]
  change (10 - √3 - 2 * √17) / 20 ≤ (e 0 + e 1 + e 2 + e 3) / 4
  have h17 : (4 : ℝ) < √17 := by
    rw [show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 := Real.sqrt_nonneg 3
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- if one pair fails with total probability above `1`, the average exceeds `1/4`
  by_cases hu : e 0 + e 1 ≤ 1
  swap
  · linarith [he0 2, he0 3]
  by_cases hv : e 2 + e 3 ≤ 1
  swap
  · linarith [he0 0, he0 1]
  have hz1 : ‖zOne (π / 2) (-(π / 2)) 0 0‖ = 1 := by simp [zOne, Real.sin_neg]
  have hz2 : zTwo (π / 2) (-(π / 2)) = 0 := by simp [zTwo, Real.cos_neg]
  have ho01 : ‖star (prod2 (qket 0) (qket 0)) ⬝ᵥ prod2 qplus qminus‖ = 1 / 2 := by
    rw [star_prod2_dot, h0p, h0m, hsq]; norm_num
  have ho23 : ‖star (prod2 qminus (qket 1)) ⬝ᵥ prod2 (qket 1) qplus‖ = 1 / 2 := by
    rw [star_prod2_dot, hm1, h1p, neg_mul, hsq, norm_neg]; norm_num
  have hs34 : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2) ^ 2 = (√3 / 2) ^ 2 by linear_combination (-1 / 4 : ℝ) * h33,
      Real.sqrt_sq (by positivity)]
  -- first pairing: Alice's computational pair, Bob's `±` pair
  have d1 := discrimination_cond_unequal_errors S (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
    (by decide) (by decide) (a₀ := prod2 (qket 0) (qket 0)) (a₁ := prod2 qplus qminus)
    (a₂ := prod2 qminus (qket 1)) (a₃ := prod2 (qket 1) qplus)
    (shiftsAlice_unit 0) (shiftsAlice_unit 1) (shiftsAlice_unit 2) (shiftsAlice_unit 3)
    (by rw [star_prod2_dot, h0p, h0m, hsq]; norm_num)
    (b₀ := qket 0) (b₁ := qket 1) (star_qket_dot_self 0) (star_qket_dot_self 1)
    (star_bloch_qket_dot (π / 2) 0) (star_bloch_qket_dot (-(π / 2)) 0) (hp 0) (hp 1) (hp 2)
    (hp 3) hu
  rw [hz1, hz2, ho01, ho23, hs34] at d1
  -- second pairing: the same strategy, with the `±` pair first
  have hq : star (bloch qplus qminus (π / 2) 0) ⬝ᵥ bloch qplus qminus (π / 2) 0 = 1 ∧
      star (bloch qplus qminus (-(π / 2)) 0) ⬝ᵥ bloch qplus qminus (-(π / 2)) 0 = 1 :=
    ⟨star_bloch_dot hpp hmm star_qplus_dot_qminus _ _,
      star_bloch_dot hpp hmm star_qplus_dot_qminus _ _⟩
  have p0 : 1 - e 0 ≤ S.prob (prod2 (qket 0) (qket 0)) (bloch qplus qminus (π / 2) 0) 0 := by
    rw [hb0]; exact hp 0
  have p1 : 1 - e 1 ≤ S.prob (prod2 qplus qminus) (bloch qplus qminus (-(π / 2)) 0) 1 := by
    rw [hb1]; exact hp 1
  have p2 : 1 - e 2 ≤ S.prob (prod2 qminus (qket 1)) qplus 2 := by
    rw [← shiftsBob_two]; exact hp 2
  have p3 : 1 - e 3 ≤ S.prob (prod2 (qket 1) qplus) qminus 3 := by
    rw [← shiftsBob_three]; exact hp 3
  have d2 := discrimination_cond_unequal_errors S (k₀ := 2) (k₁ := 3) (k₂ := 0) (k₃ := 1)
    (by decide) (by decide) (a₀ := prod2 qminus (qket 1)) (a₁ := prod2 (qket 1) qplus)
    (a₂ := prod2 (qket 0) (qket 0)) (a₃ := prod2 qplus qminus) (shiftsAlice_unit 2)
    (shiftsAlice_unit 3) (shiftsAlice_unit 0) (shiftsAlice_unit 1)
    (by rw [star_prod2_dot, hm1, h1p, neg_mul, hsq]; norm_num) hpp hmm hq.1 hq.2 p2 p3 p0 p1 hv
  rw [hz1, hz2, ho23, ho01, hs34] at d2
  -- average, then solve the quadratic
  simp only [one_mul, abs_zero, zero_mul, add_zero] at d1 d2
  have hδ := NLQC.Math.le_four_mul_sqrt_add_of_two_bounds (δ := 1 - √3 / 2) (u := e 0 + e 1)
    (v := e 2 + e 3) (by linarith [he0 0, he0 1]) (by linarith) (by linarith [he0 2, he0 3])
    (by linarith) (by linarith) (by linarith)
  have hroot := NLQC.Math.le_of_le_four_mul_sqrt_add_two_mul (by nlinarith) (by linarith) hδ
  have h174 : √(4 + 2 * (1 - √3 / 2) - (1 - √3 / 2) ^ 2) = √17 / 2 := by
    have h1717 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    rw [show 4 + 2 * (1 - √3 / 2) - (1 - √3 / 2) ^ 2 = (√17 / 2) ^ 2 by
      linear_combination (-1 / 4 : ℝ) * h33 + (-1 / 4 : ℝ) * h1717,
      Real.sqrt_sq (by positivity)]
  rw [h174] at hroot
  linarith

/-- **The Shifts example, worst case, exact threshold**: if an LOSQC strategy identifies each
Shifts state with probability at least `1 - ε`, then `ε ≥ (10 - √3 - 2√17)/20` (the worst-case
error is at least the average). This sharpens `shifts_error`. -/
theorem shifts_error_sharp (S : LOSQCStrategy (Fin 2 × Fin 2) (Fin 2) A₀ B₁ B₀ A₁ (Fin 4))
    {ε : ℝ} (h : ∀ k, 1 - ε ≤ S.prob (shiftsAlice k) (shiftsBob k) k) :
    (10 - √3 - 2 * √17) / 20 ≤ ε := by
  have := shifts_average_error S
  rw [Fin.sum_univ_four] at this
  linarith [h 0, h 1, h 2, h 3]

/-- **Uniform-prior value of Shifts**: `Pr_LOSQC ≤ 1 - (10 - √3 - 2√17)/20`, a supremum over
all LOSQC strategies with arbitrary finite registers. -/
theorem shifts_losqcValue_le :
    losqcValue (fun _ => 1 / 4) shiftsAlice shiftsBob ≤ 1 - (10 - √3 - 2 * √17) / 20 := by
  have h17 : √17 < 5 := by
    rw [show (5 : ℝ) = √(5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine Real.sSup_le ?_ (by linarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 17])
  rintro _ ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩
  have h := shifts_average_error S
  rw [Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four]
  linarith

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
