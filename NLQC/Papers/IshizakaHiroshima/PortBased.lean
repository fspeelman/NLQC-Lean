module

public import NLQC.Core.PBT.PortBasedTeleportation

@[expose] public section

/-!
# Ishizaka–Hiroshima: asymptotic (port-based) teleportation
-/

namespace NLQC.Papers.IshizakaHiroshima

open Matrix NLQC NLQC.Core NLQC.Core.PortBased
open scoped ComplexOrder

/-- **[IH, Eq. (3)]** The entanglement fidelity is `d⁻²` times the summed success
probabilities `Tr Πᵢ σ⁽ⁱ⁾` of discriminating the port signals. -/
def EntanglementFidelityFormula : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (N : ℕ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ), (∀ i, (E i).PosSemidef) →
    scoreU (1 : Matrix α α ℂ) (channel E) =
      ((Fintype.card α : ℝ) ^ 2)⁻¹ * ∑ i, (trace (E i * signal i)).re

theorem entanglementFidelityFormula : EntanglementFidelityFormula :=
  fun _ _ _ _ _ _ hE => scoreU_channel hE

/-- **[IH]** With maximally entangled ports, `F ≤ N/d²` for every POVM. -/
def FidelityUpperBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (N : ℕ)
    (E : Fin N → Matrix (Alice α N) (Alice α N) ℂ), (∀ i, (E i).PosSemidef) → ∑ i, E i = 1 →
    scoreU (1 : Matrix α α ℂ) (channel E) ≤ N / (Fintype.card α : ℝ) ^ 2

theorem fidelityUpperBound : FidelityUpperBound :=
  fun _ _ _ _ _ _ hE hsum => scoreU_channel_le hE hsum

/-- The average fidelity `f = (dF + 1)/(d + 1)` of a channel on `ℂ^α`. -/
noncomputable def averageFidelity {α : Type} [Fintype α] [DecidableEq α]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) : ℝ :=
  ((Fintype.card α : ℝ) * scoreU (1 : Matrix α α ℂ) Φ + 1) / ((Fintype.card α : ℝ) + 1)

/-- **[IH]** The square-root measurement has average fidelity `f ≥ 1 - d(d - 1)/N`. -/
def AverageFidelityBound : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (N : ℕ), 0 < N →
    1 - (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) / N ≤
      averageFidelity (channel (pgm (α := α) (N := N)))

theorem averageFidelityBound : AverageFidelityBound := by
  intro α _ _ _ N hN
  have hF := scoreU_pgm_ge (α := α) hN
  set d : ℝ := (Fintype.card α : ℝ)
  set F := scoreU (1 : Matrix α α ℂ) (channel (pgm (α := α) (N := N)))
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) + d ^ 2 - 1 := by nlinarith
  -- `f ≥ (N + d - 1)/(N + d² - 1) = 1 - d(d - 1)/(N + d² - 1)`
  have hf : (N + d - 1) / (N + d ^ 2 - 1) ≤ (d * F + 1) / (d + 1) := by
    rw [div_le_div_iff₀ hpos (by linarith)]
    have h1 : (N : ℝ) ≤ F * (N + d ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_right hF hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    nlinarith
  have hle : 1 - d * (d - 1) / N ≤ (N + d - 1) / (N + d ^ 2 - 1) := by
    have e : (N + d - 1) / (N + d ^ 2 - 1) = 1 - d * (d - 1) / (N + d ^ 2 - 1) := by
      field_simp; ring
    rw [e]
    have : d * (d - 1) / (N + d ^ 2 - 1) ≤ d * (d - 1) / N :=
      div_le_div_of_nonneg_left (by nlinarith) hNr (by nlinarith)
    linarith
  exact hle.trans hf

end NLQC.Papers.IshizakaHiroshima
