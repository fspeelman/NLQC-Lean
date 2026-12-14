module

public import NLQC.Core.Channels.CovariantChannelDiamond
public import NLQC.Core.PBT.PortBasedGeneral
public import NLQC.Math.YoungTrialWeights
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Optimized port-based teleportation: the finite bound, conditional on the construction
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math ClassicalCommunication

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Finite optimized-PBT bound, conditional on the covariant construction.** For `d ≥ 2` and
`m ≥ 2d(d-1)` there are unit nonnegative weights `w` on `𝕐^d_{m+1}` such that every unitarily
covariant channel `Φ = channelOf F` on `ℂ^d` with entanglement fidelity
`F_ent ≥ wᵀ (RᵀR/d²) w` has full diamond error `≤ 2(a_d/m)²`. -/
theorem exists_pbtWeights_fullDiamond_le {m : ℕ} (hd : 2 ≤ Fintype.card α)
    (hm : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m) :
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      ∀ {ε : Type} [Fintype ε] (F : Matrix (α × ε) α ℂ), IsIsometry F →
        IsUnitarilyCovariant (channelOf F) →
        w ⬝ᵥ (((youngIncidence (Fintype.card α) m)ᵀ * youngIncidence (Fintype.card α) m) *ᵥ w) /
            (Fintype.card α : ℝ) ^ 2 ≤ scoreU (1 : Matrix α α ℂ) (channelOf F) →
        diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) ≤
          2 * (pbtYrcConstant (Fintype.card α) / m) ^ 2 := by
  obtain ⟨w, hw0, hw1, hwq⟩ := exists_pbtTrialVec_le_sq hd hm
  refine ⟨w, hw0, hw1, fun {ε} _ F hF hcov hfid => ?_⟩
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have h := fullDiamondError_le_two_mul_of_covariant (by omega) hF hcov
  linarith

/-- The displayed constant: `‖Φ - id‖⋄ ≤ 4(a_d/m)²`. -/
theorem exists_pbtWeights_fullDiamond_le_four {m : ℕ} (hd : 2 ≤ Fintype.card α)
    (hm : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m) :
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      ∀ {ε : Type} [Fintype ε] (F : Matrix (α × ε) α ℂ), IsIsometry F →
        IsUnitarilyCovariant (channelOf F) →
        w ⬝ᵥ (((youngIncidence (Fintype.card α) m)ᵀ * youngIncidence (Fintype.card α) m) *ᵥ w) /
            (Fintype.card α : ℝ) ^ 2 ≤ scoreU (1 : Matrix α α ℂ) (channelOf F) →
        diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) ≤
          4 * (pbtYrcConstant (Fintype.card α) / m) ^ 2 := by
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pbtWeights_fullDiamond_le (α := α) hd hm
  refine ⟨w, hw0, hw1, fun F hF hcov hfid => (hw F hF hcov hfid).trans ?_⟩
  nlinarith [sq_nonneg (pbtYrcConstant (Fintype.card α) / m)]

/-- **The same bound for general port-based teleportation** (`genChannel`, `N = m + 1`
ports): if the resource `ψ` and instrument `I` give a covariant channel with entanglement
fidelity at least `wᵀ M_PBT w`, its full diamond error is at most `2(a_d/m)²`. -/
theorem exists_pbtWeights_genChannel_fullDiamond_le {m : ℕ} (hd : 2 ≤ Fintype.card α)
    (hm : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m) :
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      ∀ {κ ω : Type} [Fintype κ] [Fintype ω] (ψ : (Fin (m + 1) → α) × (Fin (m + 1) → α) → ℂ)
        (I : FiniteKrausInstrument (Alice α (m + 1)) ω (Fin (m + 1)) κ), IsUnitVector ψ →
        IsUnitarilyCovariant (genChannel ψ I) →
        w ⬝ᵥ (((youngIncidence (Fintype.card α) m)ᵀ * youngIncidence (Fintype.card α) m) *ᵥ w) /
            (Fintype.card α : ℝ) ^ 2 ≤ scoreU (1 : Matrix α α ℂ) (genChannel ψ I) →
        diamondNorm (genChannel ψ I - adConj (1 : Matrix α α ℂ)) ≤
          2 * (pbtYrcConstant (Fintype.card α) / m) ^ 2 := by
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pbtWeights_fullDiamond_le (α := α) hd hm
  exact ⟨w, hw0, hw1, fun ψ I hψ hcov hfid => hw _ (isIsometry_genStine hψ I) hcov hfid⟩

/-- `m ≥ 2a/√ε` gives `4(a/m)² ≤ ε`. -/
theorem four_mul_sq_div_le_of_le {a ε m : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hm0 : 0 < m)
    (hm : 2 * a / √ε ≤ m) : 4 * (a / m) ^ 2 ≤ ε := by
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  rw [div_le_iff₀ hs] at hm
  have h1 : a / m ≤ √ε / 2 := by
    rw [div_le_iff₀ hm0]; nlinarith
  have h0 : 0 ≤ a / m := div_nonneg ha hm0.le
  have h2 : (a / m) ^ 2 ≤ (√ε / 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
  rw [div_pow, div_pow (√ε), Real.sq_sqrt hε.le] at h2
  rw [div_pow]
  linarith

theorem pbtYrcConstant_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ pbtYrcConstant d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold pbtYrcConstant
  have : 0 ≤ 3 * (d : ℝ) - 2 := by linarith
  positivity

/-- **The integer port choice**: with `N - 1 = ⌈max(2d(d-1), 2a_d/√ε)⌉` ports every
covariant channel reaching the trial fidelity has full diamond error at most `ε`. -/
theorem exists_pbtWeights_fullDiamond_le_eps (hd : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 < ε) :
    let m := ⌈max ((2 * Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ)
      (2 * pbtYrcConstant (Fintype.card α) / √ε)⌉₊
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      ∀ {ε' : Type} [Fintype ε'] (F : Matrix (α × ε') α ℂ), IsIsometry F →
        IsUnitarilyCovariant (channelOf F) →
        w ⬝ᵥ (((youngIncidence (Fintype.card α) m)ᵀ * youngIncidence (Fintype.card α) m) *ᵥ w) /
            (Fintype.card α : ℝ) ^ 2 ≤ scoreU (1 : Matrix α α ℂ) (channelOf F) →
        diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) ≤ ε := by
  intro m
  have hmax := Nat.le_ceil (max ((2 * Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ)
    (2 * pbtYrcConstant (Fintype.card α) / √ε))
  have hm1 : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m := by
    have : ((2 * Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) ≤ m :=
      (le_max_left _ _).trans hmax
    exact_mod_cast this
  have hm2 : 2 * pbtYrcConstant (Fintype.card α) / √ε ≤ m := (le_max_right _ _).trans hmax
  have hm0 : (0 : ℝ) < m := by
    have : 0 < 2 * Fintype.card α * (Fintype.card α - 1) := by
      have : 0 < Fintype.card α - 1 := by omega
      positivity
    exact_mod_cast this.trans_le hm1
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pbtWeights_fullDiamond_le_four (α := α) hd hm1
  exact ⟨w, hw0, hw1, fun F hF hcov hfid => (hw F hF hcov hfid).trans
    (four_mul_sq_div_le_of_le (pbtYrcConstant_nonneg (by omega)) hε hm0 hm2)⟩

end NLQC.Core.PortBased
