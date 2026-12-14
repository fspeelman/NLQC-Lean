module

public import NLQC.Papers.BluhmComplexity.MeasureSuccess
public import NLQC.Core.Workspace.BoundedWorkspaceAdapter

@[expose] public section

/-!
# `def:qubitfbb84` and the BB84 test of bounded-workspace strategies
-/

namespace NLQC.Papers.BluhmComplexity

open NLQC.Core

variable {X Y : Type}

theorem bb84Vec_eq (q : Bool) (b : Fin 2) : bb84Vec q b = BoundedWorkspace.bb84Vec q b := rfl

theorem bb84State_eq (q : Bool) (b : Fin 2) :
    bb84State q b = BoundedWorkspace.bb84State q b := rfl

/-- **`measureSuccess` is the shared BB84 channel success.** -/
theorem measureSuccess_eq
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (q : Bool) : measureSuccess Φ q = BoundedWorkspace.bb84ChannelSuccess Φ q := rfl

/-- **`f`-measure in the success-probability form is worst-case BB84 success of the charged
dilation.** -/
theorem succeedsMeasure_iff_bb84Success {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) :
    SucceedsMeasure P f ε ↔
      ∀ x y, 1 - ε ≤ (BoundedWorkspaceStrategy.ofControlledNLQC P jA jB).bb84Success f x y := by
  simp only [SucceedsMeasure, BoundedWorkspaceStrategy.bb84Success_ofControlledNLQC,
    measureSuccess_eq]

end NLQC.Papers.BluhmComplexity
