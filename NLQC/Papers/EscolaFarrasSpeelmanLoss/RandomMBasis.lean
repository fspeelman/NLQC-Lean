module

public import NLQC.Core.Games.RandomMultiBasisLossCounting
public import NLQC.Papers.EscolaFarrasSpeelmanLoss.MBasis

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the `m`-basis lossy f-protocol against bounded workspaces
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanLoss

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Core.ParallelWorkspace NLQC.Core.LossMultiBasis Real

/-- **`theorem q>=n/2-5 for m-BB84 eta`, direct-score analogue for `(3,2,2)` at `η = 0.6`.** -/
theorem theorem_q_le_n_half_m_basis_direct {n q : ℕ} (hq : 2 * q + 17 ≤ n) :
    labelFunctionProb (fun f : (Fin n → Bool) × (Fin n → Bool) → Fin 3 =>
        MLossBeats sixState (lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹) q f (9719 / 10000)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 10000)) ∧
    ∀ f : (Fin n → Bool) × (Fin n → Bool) → Fin 3,
      ¬ MLossBeats sixState (lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹) q f (9719 / 10000) →
      ∀ (p : BoundedWorkspacePartition q) (S : MLossAtBudget (Fin n → Bool) (Fin n → Bool) q p),
        2 / 5 ≤ avgBoth S → avgCorr sixState S f ≤ 5993 / 10000 :=
  ⟨sixState_random_example (by simp) (by simp) hq,
    fun _ hf _ S hb => sixState_avgCorr_le_example hf S hb⟩

/-- The six-state referee effects are the bases `(3,2,2)` of the source. -/
theorem sixState_eq_srcBloch (x : Fin 3) : sixState x = blochBasis (srcBloch 2 2 x) := by
  rw [sixState, srcBloch_three_two_two]

end NLQC.Papers.EscolaFarrasSpeelmanLoss
