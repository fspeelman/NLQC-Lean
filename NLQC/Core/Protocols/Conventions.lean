module

public import NLQC.Core.Models.Metrics
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Diamond-error conventions
-/

namespace NLQC.Core

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

/-- A full-diamond error budget corresponds to half that budget in the
normalized error used by the underlying protocol library. -/
theorem fullDiamondError_le_iff
    (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (ε : ℝ) :
    NLQC.diamondNorm (Φ - Ψ) ≤ ε ↔
      NLQC.diamondError Φ Ψ ≤ ε / 2 := by
  unfold NLQC.diamondError
  constructor <;> intro h <;> linarith

end NLQC.Core
