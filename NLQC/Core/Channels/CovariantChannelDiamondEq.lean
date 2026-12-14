module

public import NLQC.Core.Channels.CovariantChannelDiamond
public import NLQC.Core.PBT.PortBasedGeneral
public import NLQC.Core.Models.ChoiMetrics

@[expose] public section

/-!
# Covariant channels: diamond error **equals** one minus entanglement fidelity
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math ClassicalCommunication

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **The maximally entangled test input** (every isometric channel, no covariance):
`2(1 - F) ≤ ‖Φ - id‖⋄`. -/
theorem two_mul_one_sub_scoreU_le_diamondNorm {ε : Type} [Fintype ε] [Nonempty α]
    {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) :
    2 * (1 - scoreU (1 : Matrix α α ℂ) (channelOf F)) ≤
      diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) := by
  classical
  have h := one_sub_scoreU_channelOf_le_diamondError (U := (1 : Matrix α α ℂ))
    (by simp [IsIsometry]) hF
  unfold diamondError at h
  linarith

/-- **Diamond error of a covariant channel, equality** (`d ≥ 2`):
`½‖Φ - id‖⋄ = 1 - F` with `F = scoreU 𝟙 Φ` the entanglement fidelity. -/
theorem diamondError_eq_one_sub_scoreU_of_covariant {ε : Type} [Fintype ε] [Nonempty α]
    (hd : 1 < Fintype.card α) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F)
    (hcov : IsUnitarilyCovariant (channelOf F)) :
    diamondError (channelOf F) (adConj (1 : Matrix α α ℂ)) =
      1 - scoreU (1 : Matrix α α ℂ) (channelOf F) := by
  classical
  exact le_antisymm (diamondError_le_one_sub_scoreU_of_covariant hd hF hcov)
    (one_sub_scoreU_channelOf_le_diamondError (by simp [IsIsometry]) hF)

/-- **Full diamond error of a covariant channel, equality** (`d ≥ 2`):
`‖Φ - id‖⋄ = 2(1 - F)`. -/
theorem diamondNorm_sub_eq_two_mul_of_covariant {ε : Type} [Fintype ε] [Nonempty α]
    (hd : 1 < Fintype.card α) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F)
    (hcov : IsUnitarilyCovariant (channelOf F)) :
    diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) =
      2 * (1 - scoreU (1 : Matrix α α ℂ) (channelOf F)) := by
  have h := diamondError_eq_one_sub_scoreU_of_covariant hd hF hcov
  unfold diamondError at h
  linarith

/-! ### Dimension one -/

/-- **On `ℂ¹` every channel is the identity**: trace preservation fixes `1 × 1` matrices. -/
theorem channelOf_eq_adConj_one_of_card_eq_one {ε : Type} [Fintype ε]
    (h1 : Fintype.card α = 1) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) :
    channelOf F = adConj (1 : Matrix α α ℂ) := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp h1
  have e : ∀ M : Matrix α α ℂ, M.trace = M a a := fun M => by
    unfold Matrix.trace
    rw [Fintype.sum_eq_single a (fun b hb => (hb (ha b)).elim)]
    rfl
  ext1 X
  have htr := (isChannel_channelOf hF).trace_eq X
  rw [e, e] at htr
  ext i j
  rw [ha i, ha j, htr, adConj_apply, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- In dimension one the diamond error vanishes. -/
theorem diamondError_eq_zero_of_card_eq_one {ε : Type} [Fintype ε]
    (h1 : Fintype.card α = 1) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) :
    diamondError (channelOf F) (adConj (1 : Matrix α α ℂ)) = 0 := by
  rw [channelOf_eq_adConj_one_of_card_eq_one h1 hF, diamondError, sub_self, diamondNorm_zero,
    zero_div]

/-- In dimension one the entanglement fidelity is one. -/
theorem scoreU_eq_one_of_card_eq_one {ε : Type} [Fintype ε]
    (h1 : Fintype.card α = 1) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) :
    scoreU (1 : Matrix α α ℂ) (channelOf F) = 1 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [channelOf_eq_adConj_one_of_card_eq_one h1 hF]
  exact scoreU_adConj_self (by simp [IsIsometry])

/-- **Dimension one, stated separately**: `½‖Φ - id‖⋄ = 1 - F = 0` for every channel on `ℂ¹`. -/
theorem diamondError_eq_one_sub_scoreU_of_card_eq_one {ε : Type} [Fintype ε]
    (h1 : Fintype.card α = 1) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) :
    diamondError (channelOf F) (adConj (1 : Matrix α α ℂ)) =
      1 - scoreU (1 : Matrix α α ℂ) (channelOf F) := by
  rw [diamondError_eq_zero_of_card_eq_one h1 hF, scoreU_eq_one_of_card_eq_one h1 hF, sub_self]

/-- **Every dimension `d ≥ 1`**: a unitarily covariant channel has `½‖Φ - id‖⋄ = 1 - F`
(for `d = 1` covariance is not used). -/
theorem diamondError_channelOf_eq_one_sub_scoreU {ε : Type} [Fintype ε] [Nonempty α]
    {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) (hcov : IsUnitarilyCovariant (channelOf F)) :
    diamondError (channelOf F) (adConj (1 : Matrix α α ℂ)) =
      1 - scoreU (1 : Matrix α α ℂ) (channelOf F) := by
  rcases Nat.lt_or_ge 1 (Fintype.card α) with hd | hd
  · exact diamondError_eq_one_sub_scoreU_of_covariant hd hF hcov
  · exact diamondError_eq_one_sub_scoreU_of_card_eq_one
      (le_antisymm hd Fintype.card_pos) hF

/-- **Every dimension `d ≥ 1`, full norm**: `‖Φ - id‖⋄ = 2(1 - F)` for covariant `Φ`. -/
theorem diamondNorm_channelOf_sub_eq_two_mul {ε : Type} [Fintype ε] [Nonempty α]
    {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F) (hcov : IsUnitarilyCovariant (channelOf F)) :
    diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) =
      2 * (1 - scoreU (1 : Matrix α α ℂ) (channelOf F)) := by
  have h := diamondError_channelOf_eq_one_sub_scoreU hF hcov
  unfold diamondError at h
  linarith

/-! ### Port-based teleportation -/

section PBT

variable {N : ℕ} {κ ω : Type} [Fintype κ] [Fintype ω]

/-- **Covariant general PBT** (`genChannel ψ I`, normalized `ψ`, any `d ≥ 1`):
`½‖𝓔 - id‖⋄ = 1 - F`. -/
theorem diamondError_genChannel_eq_one_sub_scoreU [Nonempty α]
    {ψ : (Fin N → α) × (Fin N → α) → ℂ} (hψ : IsUnitVector ψ)
    (I : FiniteKrausInstrument (PortBased.Alice α N) ω (Fin N) κ)
    (hcov : IsUnitarilyCovariant (PortBased.genChannel ψ I)) :
    diamondError (PortBased.genChannel ψ I) (adConj (1 : Matrix α α ℂ)) =
      1 - scoreU (1 : Matrix α α ℂ) (PortBased.genChannel ψ I) :=
  diamondError_channelOf_eq_one_sub_scoreU (PortBased.isIsometry_genStine hψ I) hcov

/-- **Covariant general PBT, full norm**: `‖𝓔 - id‖⋄ = 2(1 - F)`. -/
theorem diamondNorm_genChannel_sub_eq [Nonempty α]
    {ψ : (Fin N → α) × (Fin N → α) → ℂ} (hψ : IsUnitVector ψ)
    (I : FiniteKrausInstrument (PortBased.Alice α N) ω (Fin N) κ)
    (hcov : IsUnitarilyCovariant (PortBased.genChannel ψ I)) :
    diamondNorm (PortBased.genChannel ψ I - adConj (1 : Matrix α α ℂ)) =
      2 * (1 - scoreU (1 : Matrix α α ℂ) (PortBased.genChannel ψ I)) :=
  diamondNorm_channelOf_sub_eq_two_mul (PortBased.isIsometry_genStine hψ I) hcov

/-- **EPR resource with the pretty good measurement** (`N ≥ 1` ports, any `d ≥ 1`):
`½‖𝓔 - id‖⋄ = 1 - F`. -/
theorem diamondError_pgm_eq_one_sub_scoreU [Nonempty α] [NeZero N] :
    diamondError (PortBased.channel (PortBased.pgm (α := α) (N := N)))
        (adConj (1 : Matrix α α ℂ)) =
      1 - scoreU (1 : Matrix α α ℂ) (PortBased.channel (PortBased.pgm (α := α) (N := N))) :=
  diamondError_channelOf_eq_one_sub_scoreU
    (PortBased.isIsometry_stine PortBased.posSemidef_pgm PortBased.sum_pgm)
    PortBased.isUnitarilyCovariant_channel_pgm

/-- **EPR resource with the pretty good measurement, full norm**: `‖𝓔 - id‖⋄ = 2(1 - F)`. -/
theorem diamondNorm_pgm_sub_eq [Nonempty α] [NeZero N] :
    diamondNorm (PortBased.channel (PortBased.pgm (α := α) (N := N)) -
        adConj (1 : Matrix α α ℂ)) =
      2 * (1 - scoreU (1 : Matrix α α ℂ)
        (PortBased.channel (PortBased.pgm (α := α) (N := N)))) := by
  have h := diamondError_pgm_eq_one_sub_scoreU (α := α) (N := N)
  unfold diamondError at h
  linarith

/-- **EPR/PGM, exact value and sharp bound** (`d ≥ 2`, `N ≥ 1`):
`‖𝓔 - id‖⋄ = 2(1 - F) ≤ 2(d² - 1)/(N + d² - 1)`. -/
theorem diamondNorm_pgm_sub_eq_le [Nonempty α] [NeZero N] (hd : 1 < Fintype.card α) :
    diamondNorm (PortBased.channel (PortBased.pgm (α := α) (N := N)) -
        adConj (1 : Matrix α α ℂ)) =
      2 * (1 - scoreU (1 : Matrix α α ℂ)
        (PortBased.channel (PortBased.pgm (α := α) (N := N)))) ∧
      2 * (1 - scoreU (1 : Matrix α α ℂ)
        (PortBased.channel (PortBased.pgm (α := α) (N := N)))) ≤
        2 * (((Fintype.card α : ℝ) ^ 2 - 1) / (N + (Fintype.card α : ℝ) ^ 2 - 1)) := by
  refine ⟨diamondNorm_pgm_sub_eq, ?_⟩
  have h1 := diamondError_pgm_eq_one_sub_scoreU (α := α) (N := N)
  have h2 := diamondError_pgm_le_linear_sharp (α := α) hd (Nat.pos_of_ne_zero (NeZero.ne N))
  linarith

end PBT

end NLQC.Core
