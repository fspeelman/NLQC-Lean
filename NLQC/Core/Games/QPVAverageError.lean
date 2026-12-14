module

public import NLQC.Core.Games.QPVPrograms

@[expose] public section

/-!
# `thm:discrimination-cond` with unequal errors
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

section Unequal

variable {ιA ιB A₀ B₁ B₀ A₁ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁] [Fintype B₀]
  [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K]

/-- **Fidelity from two joint errors**: if an LOSQC strategy identifies `|a₀⟩|b₀⟩` (outcome
`k₀`) and `|a₁⟩|b₁⟩` (outcome `k₁ ≠ k₀`) with probabilities at least `1 - e₀` and `1 - e₁`, and
`u = e₀ + e₁ ≤ 1`, then `|⟨a₀|a₁⟩| F(β₀^{A₁}, β₁^{A₁}) ≤ √(2u - u²)`, where `β = V|b⟩`. -/
theorem LOSQCStrategy.mul_rootFidelity_le_of_errors (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    [DecidableEq K] {k₀ k₁ : K} (h01 : k₀ ≠ k₁) {a₀ a₁ : ιA → ℂ} (ha₀ : star a₀ ⬝ᵥ a₀ = 1)
    (ha₁ : star a₁ ⬝ᵥ a₁ = 1) {b₀ b₁ : ιB → ℂ} (hb₀ : star b₀ ⬝ᵥ b₀ = 1)
    (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {e₀ e₁ : ℝ} (hp₀ : 1 - e₀ ≤ S.prob a₀ b₀ k₀)
    (hp₁ : 1 - e₁ ≤ S.prob a₁ b₁ k₁) (hu : e₀ + e₁ ≤ 1) :
    ‖star a₀ ⬝ᵥ a₁‖ *
        rootFidelity (margY (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margY (S.V *ᵥ b₁) (S.V *ᵥ b₁)) ≤
      √(2 * (e₀ + e₁) - (e₀ + e₁) ^ 2) := by
  have hx₀ := isDensity_margX (show star (S.U *ᵥ a₀) ⬝ᵥ (S.U *ᵥ a₀) = 1 by
    rw [star_mulVec_dot_isometry S.U_isometry, ha₀])
  have hx₁ := isDensity_margX (show star (S.U *ᵥ a₁) ⬝ᵥ (S.U *ᵥ a₁) = 1 by
    rw [star_mulVec_dot_isometry S.U_isometry, ha₁])
  have hv₀ := isDensity_margY (show star (S.V *ᵥ b₀) ⬝ᵥ (S.V *ᵥ b₀) = 1 by
    rw [star_mulVec_dot_isometry S.V_isometry, hb₀])
  have hv₁ := isDensity_margY (show star (S.V *ᵥ b₁) ⬝ᵥ (S.V *ᵥ b₁) = 1 by
    rw [star_mulVec_dot_isometry S.V_isometry, hb₁])
  set ρ₀ := margX (S.U *ᵥ a₀) (S.U *ᵥ a₀) ⊗ₖ margY (S.V *ᵥ b₀) (S.V *ᵥ b₀)
  set ρ₁ := margX (S.U *ᵥ a₁) (S.U *ᵥ a₁) ⊗ₖ margY (S.V *ᵥ b₁) (S.V *ᵥ b₁)
  have hρ₀ : ρ₀.PosSemidef ∧ trace ρ₀ = 1 :=
    ⟨hx₀.1.kronecker hv₀.1, by rw [trace_kronecker, hx₀.2, hv₀.2, one_mul]⟩
  have hρ₁ : ρ₁.PosSemidef ∧ trace ρ₁ = 1 :=
    ⟨hx₁.1.kronecker hv₁.1, by rw [trace_kronecker, hx₁.2, hv₁.2, one_mul]⟩
  -- Alice's final states are `1 - u` apart in trace distance
  have hD : 1 - (e₀ + e₁) ≤ traceDist ρ₀ ρ₁ := by
    have h := re_trace_pair_le S.alice h01 hρ₀.2 hρ₁.1 hρ₁.2
    rw [← S.margA_eq, ← S.margA_eq] at h
    linarith [S.prob_le_margA a₀ b₀ k₀, S.prob_le_margA a₁ b₁ k₁]
  -- overlaps and supermultiplicativity bound their fidelity from below
  have hF : ‖star a₀ ⬝ᵥ a₁‖ *
      rootFidelity (margY (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margY (S.V *ᵥ b₁) (S.V *ᵥ b₁)) ≤
        rootFidelity ρ₀ ρ₁ := by
    refine le_trans ?_ (mul_rootFidelity_le_kronecker (margX_psd _) (margX_psd _)
      (margY_psd _) (margY_psd _))
    refine mul_le_mul_of_nonneg_right ?_ (rootFidelity_nonneg _ _)
    rw [← star_mulVec_dot_mulVec_isometry S.U_isometry]
    exact norm_dot_le_rootFidelity_margX _ _
  -- Fuchs–van de Graaf
  refine (hF.trans (rootFidelity_le_sqrt hρ₀.1 hρ₁.1 hρ₀.2 hρ₁.2)).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hD1 := traceDist_le_one hρ₀.1 hρ₁.1 hρ₀.2 hρ₁.2
  nlinarith

/-- **`thm:discrimination-cond` with unequal errors**: if an LOSQC strategy identifies
`|a₀⟩|b₀⟩`, `|a₁⟩|b₁⟩`, `|a₂⟩|b_θ⟩`, `|a₃⟩|b_ω⟩` (outcomes `k₀ ≠ k₁`, `k₂ ≠ k₃`) with
probabilities at least `1 - e₀`, `1 - e₁`, `1 - e₂`, `1 - e₃`, and `u = e₀ + e₁ ≤ 1`, then
`1 ≤ |z₁| √(2u - u²) / |⟨a₀|a₁⟩| + |z₂| √(1 - |⟨b₀|b₁⟩|²) + √(1 - |⟨a₂|a₃⟩|²) + e₂ + e₃`. -/
theorem discrimination_cond_unequal_errors (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    [DecidableEq K] {k₀ k₁ k₂ k₃ : K} (h01 : k₀ ≠ k₁) (h23 : k₂ ≠ k₃) {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) (ha01 : star a₀ ⬝ᵥ a₁ ≠ 0) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {e₀ e₁ e₂ e₃ : ℝ}
    (hp₀ : 1 - e₀ ≤ S.prob a₀ b₀ k₀) (hp₁ : 1 - e₁ ≤ S.prob a₁ b₁ k₁)
    (hp₂ : 1 - e₂ ≤ S.prob a₂ (bloch b₀ b₁ θ φ) k₂)
    (hp₃ : 1 - e₃ ≤ S.prob a₃ (bloch b₀ b₁ ω φ') k₃) (hu : e₀ + e₁ ≤ 1) :
    1 ≤ ‖zOne θ ω φ φ'‖ * √(2 * (e₀ + e₁) - (e₀ + e₁) ^ 2) / ‖star a₀ ⬝ᵥ a₁‖ +
      |zTwo θ ω| * √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) + √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) + (e₂ + e₃) := by
  have hU : ∀ a : ιA → ℂ, star a ⬝ᵥ a = 1 → star (S.U *ᵥ a) ⬝ᵥ (S.U *ᵥ a) = 1 :=
    fun a ha => by rw [star_mulVec_dot_isometry S.U_isometry, ha]
  have hV : ∀ b : ιB → ℂ, star b ⬝ᵥ b = 1 → star (S.V *ᵥ b) ⬝ᵥ (S.V *ᵥ b) = 1 :=
    fun b hb => by rw [star_mulVec_dot_isometry S.V_isometry, hb]
  set Fβ := rootFidelity (margY (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margY (S.V *ᵥ b₁) (S.V *ᵥ b₁))
  have hFv := S.mul_rootFidelity_le_of_errors h01 ha₀ ha₁ hb₀ hb₁ hp₀ hp₁ hu
  -- Bob's pair
  set vθ := S.V *ᵥ bloch b₀ b₁ θ φ
  set vω := S.V *ᵥ bloch b₀ b₁ ω φ'
  have hx₂ := isDensity_margY (hU _ ha₂)
  have hx₃ := isDensity_margY (hU _ ha₃)
  have hvθ := isDensity_margX (hV _ hθ)
  have hvω := isDensity_margX (hV _ hω)
  have hB : 1 - (e₂ + e₃) ≤ traceDist
      (margX vθ vθ ⊗ₖ margY (S.U *ᵥ a₂) (S.U *ᵥ a₂))
      (margX vω vω ⊗ₖ margY (S.U *ᵥ a₃) (S.U *ᵥ a₃)) := by
    have h := re_trace_pair_le S.bob h23 (by rw [trace_kronecker, hvθ.2, hx₂.2, one_mul])
      (hvω.1.kronecker hx₃.1) (by rw [trace_kronecker, hvω.2, hx₃.2, one_mul])
    rw [← S.margB_eq, ← S.margB_eq] at h
    linarith [S.prob_le_margB a₂ (bloch b₀ b₁ θ φ) k₂, S.prob_le_margB a₃ (bloch b₀ b₁ ω φ') k₃]
  have hB2 := traceDist_kronecker_le (ρ := margX vθ vθ) (σ' := margY (S.U *ᵥ a₃) (S.U *ᵥ a₃))
    hvω.1 hx₂.1 hvω.2 hx₂.2
  have hα : traceDist (margY (S.U *ᵥ a₂) (S.U *ᵥ a₂)) (margY (S.U *ᵥ a₃) (S.U *ᵥ a₃)) ≤
      √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) := by
    refine traceDist_le_of_le_rootFidelity hx₂.1 hx₃.1 hx₂.2 hx₃.2 (norm_nonneg _) ?_
    rw [← star_mulVec_dot_mulVec_isometry S.U_isometry]
    exact norm_dot_le_rootFidelity_margY _ _
  have hβ : traceDist (margX (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margX (S.V *ᵥ b₁) (S.V *ᵥ b₁)) ≤
      √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) := by
    refine traceDist_le_of_le_rootFidelity (isDensity_margX (hV _ hb₀)).1
      (isDensity_margX (hV _ hb₁)).1 (isDensity_margX (hV _ hb₀)).2
      (isDensity_margX (hV _ hb₁)).2 (norm_nonneg _) ?_
    rw [← star_mulVec_dot_mulVec_isometry S.V_isometry]
    exact norm_dot_le_rootFidelity_margX _ _
  -- the uncertainty relation for Bob's broadcast
  have hUR := uncertainty_relation (swapV (S.V *ᵥ b₀)) (swapV (S.V *ᵥ b₁)) θ ω φ φ'
  rw [← swapV_mulVec_bloch, ← swapV_mulVec_bloch, margY_swapV, margY_swapV, margX_swapV,
    margX_swapV, margY_swapV, margY_swapV] at hUR
  change traceDist (margX vθ vθ) (margX vω vω) ≤ ‖zOne θ ω φ φ'‖ * Fβ + |zTwo θ ω| *
    traceDist (margX (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margX (S.V *ᵥ b₁) (S.V *ᵥ b₁)) at hUR
  -- combine
  have hz₁ := norm_nonneg (zOne θ ω φ φ')
  have hz₂ := abs_nonneg (zTwo θ ω)
  have hn : 0 < ‖star a₀ ⬝ᵥ a₁‖ := norm_pos_iff.mpr ha01
  have hFβ' : ‖zOne θ ω φ φ'‖ * Fβ ≤
      ‖zOne θ ω φ φ'‖ * √(2 * (e₀ + e₁) - (e₀ + e₁) ^ 2) / ‖star a₀ ⬝ᵥ a₁‖ := by
    rw [le_div_iff₀ hn]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hβ hz₂]

end Unequal

end NLQC.Core.Broadcast
