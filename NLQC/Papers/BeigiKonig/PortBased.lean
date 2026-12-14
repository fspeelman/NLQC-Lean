module

public import NLQC.Core.PBT.PortBasedTeleportation

@[expose] public section

/-!
# Beigi–König: port-based teleportation (Section II, Appendix A)
-/

namespace NLQC.Papers.BeigiKonig

open Matrix NLQC NLQC.Core NLQC.Core.PortBased
open scoped ComplexOrder

/-- **[BK, Theorem II.1]** For every qudit dimension `d` and `N ≥ 1` ports there is a POVM on
`A ⊗ A'^N` whose port-based teleportation channel has entanglement fidelity
`F ≥ 1 - (d² - 1)/N`. -/
def TheoremII1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (N : ℕ), 0 < N →
    ∃ E : Fin N → Matrix (Alice α N) (Alice α N) ℂ, (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1 ∧
      1 - ((Fintype.card α : ℝ) ^ 2 - 1) / N ≤ scoreU (1 : Matrix α α ℂ) (channel E)

theorem theoremII1 : TheoremII1 := by
  intro α _ _ _ N hN
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨pgm, posSemidef_pgm, sum_pgm, one_sub_le_scoreU_pgm hN⟩

/-- **[BK, Corollary II.2]** The same POVM achieves `‖E - id‖⋄ ≤ 4d²/√N` (full diamond norm). -/
def CorollaryII2 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (N : ℕ), 0 < N →
    ∃ E : Fin N → Matrix (Alice α N) (Alice α N) ℂ, (∀ i, (E i).PosSemidef) ∧ ∑ i, E i = 1 ∧
      diamondNorm (channel E - adConj (1 : Matrix α α ℂ)) ≤ 4 * (Fintype.card α : ℝ) ^ 2 / √N

/-- The sharper bound behind Corollary II.2: `‖E - id‖⋄ ≤ 2d²/√N`. -/
theorem diamondNorm_pgm_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {N : ℕ}
    (hN : 0 < N) :
    diamondNorm (channel (pgm (α := α) (N := N)) - adConj (1 : Matrix α α ℂ)) ≤
      2 * (Fintype.card α : ℝ) ^ 2 / √N := by
  have h := diamondError_pgm_le_sq_div_sqrt (α := α) hN
  unfold diamondError at h
  rw [mul_div_assoc]
  linarith

theorem corollaryII2 : CorollaryII2 := by
  intro α _ _ _ N hN
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨pgm, posSemidef_pgm, sum_pgm, (diamondNorm_pgm_le hN).trans ?_⟩
  have : 0 ≤ (Fintype.card α : ℝ) ^ 2 / √N := by positivity
  rw [mul_div_assoc, mul_div_assoc]
  linarith

/-- **[BK, Lemma after Corollary II.2]** `‖Ω₁ - Ω₂‖⋄ ≤ 2 dim A ‖J(Ω₁) - J(Ω₂)‖₁` (normalized Choi
matrices). -/
def ChoiDiamondLemma : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ),
    diamondNorm (Φ - Ψ) ≤ 2 * Fintype.card ι * traceNorm (choiMatrix Φ - choiMatrix Ψ)

/-- The lemma holds, even without the factor `2` (`diamondNorm_le_card_mul_traceNorm_choiMatrix`),
and for all linear maps. -/
theorem choiDiamondLemma : ChoiDiamondLemma := by
  intro ι κ _ _ _ _ _ Φ Ψ
  have h := diamondNorm_le_card_mul_traceNorm_choiMatrix (Φ - Ψ)
  rw [choiMatrix_sub] at h
  have h0 := traceNorm_nonneg (choiMatrix Φ - choiMatrix Ψ)
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

end NLQC.Papers.BeigiKonig
