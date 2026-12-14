module

public import NLQC.Core.Games.ParallelPMRouting

@[expose] public section

/-!
# Outcomes of the parallel prepare-and-measure test
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore NLQC.Core.BB84Game
open scoped ComplexOrder Kronecker

variable {m : ℕ}

/-! ### Failure patterns of the prepare-and-measure test -/

section Pattern

/-- One round of the prepare-and-measure test with outcome `a` (`false`: correct, `true`:
wrong): `M2_z` or `1 - M2_z`. -/
noncomputable def pmPatternSite (z a : Bool) :
    Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  if a then 1 - BoundedWorkspace.routePMTest z else BoundedWorkspace.routePMTest z

/-- **The failure-pattern effect** `⊗_i pmPatternSite z_i a_i`. -/
noncomputable def pmPatternCore (z a : Fin m → Bool) :
    Matrix (Core (Fin 2) m) (Core (Fin 2) m) ℂ :=
  coreOp fun i => pmPatternSite (z i) (a i)

/-- The all-correct pattern is the test `pmCore`. -/
theorem pmPatternCore_zero (z : Fin m → Bool) : pmPatternCore z (fun _ => false) = pmCore z := by
  simp [pmPatternCore, pmPatternSite, pmCore]

end Pattern

namespace ParallelStrategy

variable (S : ParallelStrategy (Fin 2) m)

/-- **The probability of the failure pattern `a`** of the prepare-and-measure test on the target
string `z`. -/
noncomputable def pmPatternSuccess (z a : Fin m → Bool) : ℝ :=
  effectScore (liftE (pmPatternCore z a)) (S.firstStage z * S.state * (S.firstStage z)ᴴ)

/-- **The error-tolerant prepare-and-measure acceptance probability**: at most `r` of the `m`
returned qubits give the wrong outcome. -/
noncomputable def pmRobustValue (r : ℕ) : ℝ :=
  (∑ z, ∑ a ∈ failurePatterns m r, S.pmPatternSuccess z a) / 2 ^ m

theorem pmRobustValue_zero : S.pmRobustValue 0 = S.pmValue := by
  have hF : failurePatterns m 0 = {fun _ => false} := by
    ext a
    simp [failurePatterns, funext_iff]
  rw [pmRobustValue, pmValue, hF]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_singleton, pmPatternSuccess, pmPatternCore_zero]
  rfl

end ParallelStrategy

end NLQC.Core.CloningGame
