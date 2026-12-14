module

public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.QPVExamples

@[expose] public section

/-!
# Classical broadcasting of non-commuting qutrit states
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped ComplexOrder

/-- The ensemble's vectors: `|0⟩, |1⟩` (`θ = 0`) and `|ψ₊⟩, |ψ₋⟩` (`θ = 1`). -/
noncomputable def qubitQutritVec : Fin 2 → Fin 2 → Fin 3 → ℝ :=
  ![![![1, 0, 0], ![0, 1, 0]], ![![1 / 2, 1 / 2, (√2)⁻¹], ![1 / 2, 1 / 2, -(√2)⁻¹]]]

/-- The ensemble of `prop:qubit-qutrit-example`. -/
noncomputable def qubitQutritEnsemble (θ i : Fin 2) : Matrix (Fin 3) (Fin 3) ℂ :=
  pureState (rvec (qubitQutritVec θ i))

/-- The vectors `w_x` with `Π_x = |w_x⟩⟨w_x|`. -/
noncomputable def qubitQutritPOVMVec : Fin 4 → Fin 3 → ℝ :=
  ![![(√2)⁻¹, 0, 1 / 2], ![(√2)⁻¹, 0, -1 / 2], ![0, (√2)⁻¹, 1 / 2], ![0, (√2)⁻¹, -1 / 2]]

theorem qubitQutritPOVMVec_complete (i j : Fin 3) :
    ∑ x, qubitQutritPOVMVec x i * qubitQutritPOVMVec x j = if i = j then 1 else 0 := by
  have ht := sqrt_two_inv_sq
  fin_cases i <;> fin_cases j <;> simp [qubitQutritPOVMVec, Fin.sum_univ_four] <;> ring_nf <;>
    rw [ht] <;> norm_num

/-- The POVM of the proof. -/
noncomputable def qubitQutritPOVM : FinitePOVM (Fin 3) (Fin 4) :=
  realPOVM qubitQutritPOVMVec qubitQutritPOVMVec_complete

theorem trace_pureState_rvec {ι : Type} [Fintype ι] [DecidableEq ι] (v u : ι → ℝ) :
    trace (pureState (rvec v) * pureState (rvec u)) = (((∑ i, v i * u i) ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_pureState_eq, pureState_mulVec, dotProduct_smul]
  have h1 : star (rvec v) ⬝ᵥ rvec u = ((∑ i, v i * u i : ℝ) : ℂ) := by
    simp [rvec, dotProduct]
  have h2 : star (rvec u) ⬝ᵥ rvec v = ((∑ i, v i * u i : ℝ) : ℂ) := by
    simp [rvec, dotProduct, mul_comm]
  rw [h1, h2, smul_eq_mul]
  push_cast
  ring

/-- Every outcome is possible for at most one state of each pair (`Eq:classical-broadcast-
condition`). -/
theorem qubitQutrit_separating : HasSeparatingPOVM qubitQutritEnsemble := by
  refine ⟨Fin 4, inferInstance, qubitQutritPOVM, fun θ x i j hij => ?_⟩
  simp only [qubitQutritPOVM, realPOVM, qubitQutritEnsemble, trace_pureState_rvec]
  fin_cases θ <;> fin_cases x <;> fin_cases i <;> fin_cases j <;>
    simp_all [qubitQutritPOVMVec, qubitQutritVec, Fin.sum_univ_three]
  all_goals first | (left; ring1) | (right; ring1)

theorem qubitQutritEnsemble_isDensity (θ i : Fin 2) : IsDensity (qubitQutritEnsemble θ i) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  have ht := sqrt_two_inv_sq
  rw [qubitQutritEnsemble, pureState, trace_vecMulVec, dotProduct_comm, star_rvec_dot]
  fin_cases θ <;> fin_cases i <;> simp [qubitQutritVec, Fin.sum_univ_three, ht] <;> norm_num

/-- **`prop:qubit-qutrit-example`**: the ensemble admits perfect classical orthogonality
broadcasting. -/
theorem qubitQutrit_classicallyBroadcastable : ClassicallyBroadcastable qubitQutritEnsemble :=
  (classicallyBroadcastable_iff qubitQutritEnsemble_isDensity).mpr qubitQutrit_separating

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
