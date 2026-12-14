module

public import NLQC.Core.Games.RandomLossCounting

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the lossy f-BB84 protocol against bounded workspaces
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanLoss

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Core.LossBB84 NLQC.Core.BB84Game Real

theorem card_fin_bool_eq_two_pow (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- **The lossy random-function bound** (all partitions, any Lagrange multiplier `0 ≤ λ ≤ 1`). -/
theorem random_loss_le {n : ℕ} (q : ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : (Fin n → Bool) → (Fin n → Bool) → Bool =>
        LossBeats q lam f (lossValue lam + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  uniformFunctionProb_randomLossBeats_le (card_fin_bool_eq_two_pow n)
    (card_fin_bool_eq_two_pow n) q hlam0 hlam1 hδ hη

/-- **`theorem q>=n/2-5 for BB84 eta`, direct-score analogue at `η = 0.53`.** If `2q + 19 ≤ n`,
the set of functions `f` for which some `q`-qubit lossy strategy beats `0.862` in the Lagrangian
score has probability at most `exp(-4^n/20000)`; for every other `f`, every `q`-qubit strategy
(any partition) with mean `⊥` probability at least `0.47` has mean Correct probability at most
`0.5297 < 0.53`. -/
theorem theorem_q_le_n_half_direct {n q : ℕ} (hq : 2 * q + 19 ≤ n) :
    uniformFunctionProb (fun f : (Fin n → Bool) → (Fin n → Bool) → Bool =>
        LossBeats q (Real.sqrt 2)⁻¹ f (862 / 1000)) ≤ exp (-((2 : ℝ) ^ (2 * n) / 20000)) ∧
      ∀ f : (Fin n → Bool) → (Fin n → Bool) → Bool, ¬ LossBeats q (Real.sqrt 2)⁻¹ f (862 / 1000) →
        ∀ (p : BoundedWorkspacePartition q) (S : LossAtBudget (Fin n → Bool) (Fin n → Bool) q p),
          47 / 100 ≤ S.avgLossBoth → S.avgLossCorrect f ≤ 5297 / 10000 :=
  ⟨uniformFunctionProb_randomLossBeats_example (card_fin_bool_eq_two_pow n)
    (card_fin_bool_eq_two_pow n) hq, fun _ hf _ S hb => avgLossCorrect_le_example hf S hb⟩

end NLQC.Papers.EscolaFarrasSpeelmanLoss
