module

public import NLQC.Core.Protocols.CommitmentOneRound

@[expose] public section

/-!
# Escolà-Farràs–Škorić–Speelman: sequential commitment protocol
-/

namespace NLQC.Papers.EscolaFarrasSkoricSpeelman

open Matrix NLQC NLQC.Math NLQC.Core NLQC.Core.Commitment NLQC.Core.DecoderScore
open scoped ComplexOrder

/-- **`lem:seq-gentle`** (gentle measurement lemma), proved. -/
theorem lem_seq_gentle {H : Type} [Fintype H] [DecidableEq H] {ρ K : Matrix H H ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (hK : IsEffect K)
    (hp : 0 < effectScore (K * K) ρ) :
    traceNorm (ρ - ((effectScore (K * K) ρ : ℝ)⁻¹ : ℂ) • (K * ρ * K)) ≤
      2 * Real.sqrt (1 - effectScore (K * K) ρ) :=
  Gentle.traceNorm_sub_gentle_le hρ hρ1 hK hp

/-- **`lem:seq-hoeffding`** (Hoeffding's lemma for a binary variable with mean `p`), proved. -/
theorem lem_seq_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θ : ℝ) :
    p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p)) ≤ Real.exp (θ ^ 2 / 8) :=
  binary_exp_le hp0 hp1 θ

/-- **`eq:seq-commitment-risk`**. -/
theorem eq_seq_commitment_risk {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    t ≤ (t + u + v) * (1 - commitInconsistency t u v) :=
  le_mul_one_sub_commitInconsistency ht hu hv

variable {X Y H : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H]
  [DecidableEq H]

/-- **`lem:seq-one-round`**, sharp form `p* + 2√ε_A + √ε_B`. -/
theorem lem_seq_one_round_sharp (S : CommitRound X Y H) {pstar : ℝ}
    (hS : S.OriginalBound pstar) (ht : 0 < S.probBoth) :
    S.correctBoth ≤ (pstar + 2 * Real.sqrt (1 - S.probBoth / S.probB) +
      Real.sqrt (1 - S.probBoth / S.probA)) * S.probBoth :=
  S.correctBoth_le hS ht

/-- **`lem:seq-one-round`**: `p_con ≤ p* + 3√ε`. -/
theorem lem_seq_one_round (S : CommitRound X Y H) {pstar : ℝ} (hS : S.OriginalBound pstar)
    (ht : 0 < S.probBoth) :
    S.correctBoth / S.probBoth ≤ pstar + 3 * Real.sqrt (commitInconsistency S.probBoth
      (S.probA - S.probBoth) (S.probB - S.probBoth)) := by
  rw [div_le_iff₀ ht]
  exact S.correctBoth_le_commitInconsistency hS ht

omit [Fintype H] [DecidableEq H] in
/-- **`thm:seq-soundness`**, operational form. -/
theorem thm_seq_soundness {pstar γ : ℝ} {L : AdaptiveLaw CommitOutcome}
    (hL : RealizedByCommitRounds X Y pstar L) (hΔ : 0 < 1 - γ - pstar) (k m : ℕ) :
    L.prob m (Accepts k γ) [] ≤ Real.exp (-(2 * k * (1 - γ - pstar) ^ 2 / 19)) :=
  prob_accepts_le_of_realized hL hΔ k m

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] in
/-- **`thm:seq-soundness`** from the per-round conclusion of `lem:seq-one-round`. -/
theorem thm_seq_soundness_of_roundBound {pstar γ : ℝ} {L : AdaptiveLaw CommitOutcome}
    (hL : RoundCorrectnessBound pstar L) (hΔ : 0 < 1 - γ - pstar) (k m : ℕ) :
    L.prob m (Accepts k γ) [] ≤ Real.exp (-(2 * k * (1 - γ - pstar) ^ 2 / 19)) :=
  prob_accepts_le hL hΔ k m

end NLQC.Papers.EscolaFarrasSkoricSpeelman
