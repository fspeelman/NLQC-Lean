module

public import NLQC.Core.Workspace.WorkspaceGameAttacks

@[expose] public section

/-!
# Escolà-Farràs–Speelman: one-round random-function bounds near the game values
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanParallel

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Core.BB84Game Real

theorem card_fin_bool_eq_two_pow (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- **`coro:1_round`, direct-score analogue.** If `2q + 28 ≤ n` (`q ≤ n/2 - 14`), then except
with probability `≤ exp(-2^(2n)/(5 · 10⁷))` over a uniformly random `f`, every `q`-qubit strategy
(any partition, state, first stage and decoders) has average BB84 success `≤ 0.85391`. -/
theorem coro_1_round_direct {n q : ℕ} (hq : 2 * q + 28 ≤ n) :
    uniformFunctionProb (fun f : (Fin n → Bool) → (Fin n → Bool) → Bool =>
      BB84Beats q f (85391 / 100000)) ≤ exp (-((2 : ℝ) ^ (2 * n) / (5 * 10 ^ 7))) :=
  uniformFunctionProb_randomBB84Beats_example_near_beta (card_fin_bool_eq_two_pow n)
    (card_fin_bool_eq_two_pow n) hq

/-- **`coro:1_round_routing`, direct-score analogue.** If `2q + 28 ≤ n`, then except with
probability `≤ exp(-2^(2n)/10⁷)`, every `q`-qubit strategy has average routing success
`≤ 3/4 + 11/25000 = 0.75044`. -/
theorem coro_1_round_routing_direct {n q : ℕ} (hq : 2 * q + 28 ≤ n) :
    uniformFunctionProb (fun f : (Fin n → Bool) → (Fin n → Bool) → Bool =>
      RouteBeats q f (3 / 4 + 11 / 25000)) ≤ exp (-((2 : ℝ) ^ (2 * n) / 10 ^ 7)) :=
  uniformFunctionProb_randomRouteBeats_example_near_three_quarters (card_fin_bool_eq_two_pow n)
    (card_fin_bool_eq_two_pow n) hq

/-- **`rmk:Breidbart_attack` in the budget model** (`m = 1`): for every budget `q ≥ 2` and every
`f`, the padded Breidbart strategy (no pre-shared entanglement) has average BB84 success `β`. -/
theorem rmk_Breidbart_attack_budget {n q : ℕ} (hq : 2 ≤ q)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    (breidbartAtBudget (Fin n → Bool) (Fin n → Bool) hq).avgBB84Success f = beta :=
  avgBB84Success_breidbartAtBudget _ _ hq f

end NLQC.Papers.EscolaFarrasSpeelmanParallel
