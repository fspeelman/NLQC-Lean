module

public import NLQC.Core.PBT.OptimizedPBTCovariance
public import NLQC.Core.PBT.PortBasedOptimizedBound

@[expose] public section

/-!
# Unconditional finite optimized port-based teleportation
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math NLQC.Core NLQC.Core.PortBased NLQC ClassicalCommunication

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Optimized port-based teleportation, finite bound**: for
`d ≥ 2` and `m ≥ 2d(d-1)` there are unit nonnegative weights `w` on `𝕐^d_{m+1}` such that the
covariant protocol `genChannel ψ_w I` (`N = m + 1` ports, `ψ_w` normalized) has full diamond
error `≤ 2(a_d/m)²`. -/
theorem exists_optPBT_fullDiamond_le {m : ℕ} (hd : 2 ≤ Fintype.card α)
    (hm : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m) :
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      IsUnitVector (optResource (α := α) w) ∧
      IsUnitarilyCovariant (genChannel (optResource w) (optInstrument α m)) ∧
      diamondNorm (genChannel (optResource w) (optInstrument α m) -
        adConj (1 : Matrix α α ℂ)) ≤ 2 * (pbtYrcConstant (Fintype.card α) / m) ^ 2 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pbtWeights_genChannel_fullDiamond_le (α := α) hd hm
  have hψ := isUnitVector_optResource (α := α) hw1
  have hcov := isUnitarilyCovariant_optPBT (α := α) (m := m) w
  exact ⟨w, hw0, hw1, hψ, hcov, hw _ _ hψ hcov (scoreU_optPBT_ge w)⟩

/-- **Optimized PBT with full diamond error `≤ ε`**: any `m ≥ max(2d(d-1), 2a_d/√ε)`. -/
theorem exists_optPBT_fullDiamond_le_eps {m : ℕ} (hd : 2 ≤ Fintype.card α) {ε : ℝ}
    (hε : 0 < ε) (hm1 : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m)
    (hm2 : 2 * pbtYrcConstant (Fintype.card α) / √ε ≤ m) :
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      IsUnitVector (optResource (α := α) w) ∧
      IsUnitarilyCovariant (genChannel (optResource w) (optInstrument α m)) ∧
      diamondNorm (genChannel (optResource w) (optInstrument α m) -
        adConj (1 : Matrix α α ℂ)) ≤ ε := by
  obtain ⟨w, hw0, hw1, hψ, hcov, hbound⟩ := exists_optPBT_fullDiamond_le (α := α) hd hm1
  refine ⟨w, hw0, hw1, hψ, hcov, hbound.trans ?_⟩
  have hm0 : (0 : ℝ) < m := by
    have : 0 < 2 * Fintype.card α * (Fintype.card α - 1) := by
      have : 0 < Fintype.card α - 1 := by omega
      positivity
    exact_mod_cast this.trans_le hm1
  have h4 := four_mul_sq_div_le_of_le (pbtYrcConstant_nonneg (by omega)) hε hm0 hm2
  nlinarith [sq_nonneg (pbtYrcConstant (Fintype.card α) / m)]

/-- **The integer port choice**: with
`N - 1 = ⌈max(2d(d-1), 2a_d/√ε)⌉` ports the optimized protocol has full diamond error `≤ ε`. -/
theorem exists_optPBT_fullDiamond_le_eps_ceil (hd : 2 ≤ Fintype.card α) {ε : ℝ} (hε : 0 < ε) :
    let m := ⌈max ((2 * Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ)
      (2 * pbtYrcConstant (Fintype.card α) / √ε)⌉₊
    ∃ w : YoungRows (Fintype.card α) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      IsUnitVector (optResource (α := α) w) ∧
      IsUnitarilyCovariant (genChannel (optResource w) (optInstrument α m)) ∧
      diamondNorm (genChannel (optResource w) (optInstrument α m) -
        adConj (1 : Matrix α α ℂ)) ≤ ε := by
  intro m
  have hmax := Nat.le_ceil (max ((2 * Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ)
    (2 * pbtYrcConstant (Fintype.card α) / √ε))
  have hm1 : 2 * Fintype.card α * (Fintype.card α - 1) ≤ m := by
    have : ((2 * Fintype.card α * (Fintype.card α - 1) : ℕ) : ℝ) ≤ m :=
      (le_max_left _ _).trans hmax
    exact_mod_cast this
  exact exists_optPBT_fullDiamond_le_eps hd hε hm1 ((le_max_right _ _).trans hmax)

end NLQC.RepTheory
