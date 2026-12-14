module

public import NLQC.Core.Games.LossBB84Game
public import NLQC.Math.AdaptiveProcess

@[expose] public section

/-!
# Escolà-Farràs–Speelman: sequential repetition of the lossy BB84 protocol (No-PE)
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanLoss

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.BB84Game NLQC.Core.DecoderScore NLQC.Math
open scoped ComplexOrder

/-- The verifiers' record of one round. -/
inductive LossOutcome
  | correct
  | noPhoton
  | wrong
  | abort
  deriving DecidableEq

open LossOutcome

instance : Fintype LossOutcome :=
  ⟨{correct, noPhoton, wrong, abort}, fun x => by cases x <;> simp⟩

/-- **The payoff** `T` of `eq:score_BB84`, with an abort scored like a wrong answer. -/
noncomputable def lossPayoff : LossOutcome → ℝ
  | correct => 1 - beta
  | noPhoton => -(1 - beta)
  | wrong => -beta
  | abort => -beta

/-- **The outcome law of one No-PE round** (a state on `(A × B) × R` with the verifier's qubit,
three-outcome POVMs chosen for each basis, uniform basis). -/
def IsNoPERound (q : LossOutcome → ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype B) (_ : DecidableEq B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) (P₀ : FinitePOVM A Answer)
    (Q₀ : FinitePOVM B Answer) (P₁ : FinitePOVM A Answer) (Q₁ : FinitePOVM B Answer),
    ρ.PosSemidef ∧ trace ρ = 1 ∧
    q correct = (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ∧
    q noPhoton = (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2 ∧
    q wrong = (lossWrong false P₀ Q₀ ρ + lossWrong true P₁ Q₁ ρ) / 2 ∧
    q abort = (lossMismatch P₀ Q₀ ρ + lossMismatch P₁ Q₁ ρ) / 2

theorem sum_lossOutcome (g : LossOutcome → ℝ) :
    ∑ o, g o = g correct + g noPhoton + g wrong + g abort := by
  rw [show (Finset.univ : Finset LossOutcome) = {correct, noPhoton, wrong, abort} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  ring

/-- **Every No-PE round has non-positive expected payoff** (`E[T] ≤ 0`). -/
theorem mean_payoff_nonpos {q : LossOutcome → ℝ} (hq : IsNoPERound q) :
    ∑ o, q o * lossPayoff o ≤ 0 := by
  obtain ⟨A, B, _, _, _, _, ρ, P₀, Q₀, P₁, Q₁, hρ, hρ1, hc, hb, hw, ha⟩ := hq
  have h := lossScore_mean_le_beta P₀ Q₀ P₁ Q₁ hρ hρ1
  have h0 : lossAnswered P₀ Q₀ ρ = 1 - lossBoth P₀ Q₀ ρ - lossMismatch P₀ Q₀ ρ := by
    linarith [lossAnswered_add_both_add_mismatch P₀ Q₀ hρ1]
  have h1 : lossAnswered P₁ Q₁ ρ = 1 - lossBoth P₁ Q₁ ρ - lossMismatch P₁ Q₁ ρ := by
    linarith [lossAnswered_add_both_add_mismatch P₁ Q₁ hρ1]
  rw [sum_lossOutcome]
  simp only [lossPayoff, hc, hb, hw, ha, lossWrong, h0, h1]
  rw [lossScore, lossScore, ← two_mul_beta_sub_one] at h
  linarith

theorem lossPayoff_mem (o : LossOutcome) : -beta ≤ lossPayoff o ∧ lossPayoff o ≤ -beta + 1 := by
  have := half_lt_beta
  have := beta_lt_one
  cases o <;> simp only [lossPayoff] <;> constructor <;> linarith

/-- **Sequential repetition against adaptive No-PE attacks** (`thm sequential repetition
no-entanglement`, sharpened). If after every history the next round's outcome law is that of a
No-PE round, then for every `r` and `s ≥ 0`, `Pr[Γ_r ≥ r s] ≤ exp(-2 r s²)`. -/
theorem prob_payoff_ge_le {L : AdaptiveLaw LossOutcome} (hL : ∀ h, IsNoPERound (L.law h))
    (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    L.prob r (fun l => r * s ≤ AdaptiveLaw.scoreSum lossPayoff l) [] ≤
      Real.exp (-(2 * r * s ^ 2)) := by
  have h := L.prob_scoreSum_ge_le (T := lossPayoff) (a := -beta) (b := -beta + 1) (μ := 0)
    lossPayoff_mem (by linarith) (fun h => mean_payoff_nonpos (hL h)) hs r
  simp only [zero_add, add_sub_cancel_left, one_pow, div_one] at h
  exact h

/-- **The test `T^{rBB84}_{ε_h}` rejects adaptive No-PE attackers**: for `α - δ ≥ 0`, the
probability of no abort and `Γ_r ≥ r(α - δ)` is at most `exp(-2r(α - δ)²)`. -/
theorem thm_sequential_repetition_noPE {L : AdaptiveLaw LossOutcome}
    (hL : ∀ h, IsNoPERound (L.law h)) (r : ℕ) {α δ : ℝ} (hαδ : 0 ≤ α - δ) :
    L.prob r (fun l => (∀ o ∈ l, o ≠ abort) ∧
      r * (α - δ) ≤ AdaptiveLaw.scoreSum lossPayoff l) [] ≤
      Real.exp (-(2 * r * (α - δ) ^ 2)) := by
  classical
  refine le_trans ?_ (prob_payoff_ge_le hL r hαδ)
  unfold AdaptiveLaw.prob
  refine L.expect_mono fun l _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.2 h2
  · norm_num
  · exact le_rfl

end NLQC.Papers.EscolaFarrasSpeelmanLoss
