module

public import NLQC.Math.AdaptiveProcess

@[expose] public section

/-!
# Sequential commitment protocols: conclusive-round counting and adaptive soundness
-/

namespace NLQC.Core.Commitment

open NLQC.Math

/-- **The verifiers' record of one sequential round.** -/
inductive CommitOutcome
  /-- Both commitments `0`: inconclusive. -/
  | inconclusive
  /-- Only Alice commits: mismatch, rejection. -/
  | aliceOnly
  /-- Only Bob commits: mismatch, rejection. -/
  | bobOnly
  /-- Both commit and both answers are correct. -/
  | correct
  /-- Both commit and the answers are not both correct. -/
  | incorrect
  deriving DecidableEq

open CommitOutcome

instance : Fintype CommitOutcome :=
  ⟨{inconclusive, aliceOnly, bobOnly, correct, incorrect}, fun x => by cases x <;> simp⟩

/-- Conclusive rounds count `1`. -/
def conclusiveWeight : CommitOutcome → ℕ
  | correct => 1
  | incorrect => 1
  | _ => 0

/-- Correct conclusive rounds count `1`. -/
def correctWeight : CommitOutcome → ℕ
  | correct => 1
  | _ => 0

/-- The number `R` of conclusive rounds in a history. -/
def conclusiveCount (l : List CommitOutcome) : ℕ := (l.map conclusiveWeight).sum

/-- The number `W` of conclusive rounds with both answers correct. -/
def correctCount (l : List CommitOutcome) : ℕ := (l.map correctWeight).sum

/-- No commitment mismatch occurred. -/
def MismatchFree (l : List CommitOutcome) : Prop := ∀ o ∈ l, o ≠ aliceOnly ∧ o ≠ bobOnly

/-- **The acceptance condition**: no mismatch, `R ≥ k` and `W ≥ (1 - γ) R`. -/
def Accepts (k : ℕ) (γ : ℝ) (l : List CommitOutcome) : Prop :=
  MismatchFree l ∧ k ≤ conclusiveCount l ∧ (1 - γ) * conclusiveCount l ≤ correctCount l

/-! ### Commitment consistency -/

/-- **The inconsistency parameter** `ε = max(Pr[c_A = 0 | c_B = 1], Pr[c_B = 0 | c_A = 1])
= max(v/(t + v), u/(t + u))`. -/
noncomputable def commitInconsistency (t u v : ℝ) : ℝ := max (v / (t + v)) (u / (t + u))

theorem commitInconsistency_nonneg {t u v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    0 ≤ commitInconsistency t u v :=
  le_max_of_le_left (div_nonneg hv (by linarith))

/-- **Commitment risk** (`eq:seq-commitment-risk`): `t ≤ (t + u + v)(1 - ε)`. Among the rounds in
which at least one attacker commits, a mismatch occurs with probability at least `ε`. -/
theorem le_mul_one_sub_commitInconsistency {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    t ≤ (t + u + v) * (1 - commitInconsistency t u v) := by
  have hs : 0 < t + u + v := by linarith
  have h1 : v / (t + v) ≤ (u + v) / (t + u + v) := by
    rw [div_le_div_iff₀ (by linarith) hs]
    nlinarith [mul_nonneg hu ht.le]
  have h2 : u / (t + u) ≤ (u + v) / (t + u + v) := by
    rw [div_le_div_iff₀ (by linarith) hs]
    nlinarith
  have hε : commitInconsistency t u v ≤ (u + v) / (t + u + v) := max_le h1 h2
  have : (t + u + v) * (1 - (u + v) / (t + u + v)) = t := by
    field_simp
    ring
  nlinarith

/-! ### The one-round weight bound -/

/-- **The one-round bound in exponential form.** Let `u, v, c, d ≥ 0` and `z` sum to one (inconclusive,
Alice only, Bob only, conclusive correct, conclusive incorrect), `t = c + d`, and suppose that for
`t > 0` the conditional correctness is `c/t ≤ p* + 3√ε`, `ε = commitInconsistency t u v`. Then for
`Δ = 1 - γ - p* > 0`, `θ = 4Δ/19` and `κ = 2Δ²/19`,
`z + e^κ (c e^{θγ} + d e^{-θ(1-γ)}) ≤ 1`. -/
theorem commit_step_le_one {z u v c d pstar γ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hsum : z + u + v + c + d = 1)
    (hcon : 0 < c + d → c ≤ (pstar + 3 * Real.sqrt (commitInconsistency (c + d) u v)) * (c + d))
    (hΔ : 0 < 1 - γ - pstar) :
    z + Real.exp (2 * (1 - γ - pstar) ^ 2 / 19) *
      (c * Real.exp (4 * (1 - γ - pstar) / 19 * γ) +
        d * Real.exp (-(4 * (1 - γ - pstar) / 19 * (1 - γ)))) ≤ 1 := by
  set Δ := 1 - γ - pstar with hΔdef
  set θ := 4 * Δ / 19 with hθ
  set κ := 2 * Δ ^ 2 / 19 with hκ
  set t := c + d with htdef
  rcases eq_or_lt_of_le (show 0 ≤ t by positivity) with ht0 | ht
  · have hc0 : c = 0 := by linarith
    have hd0 : d = 0 := by linarith
    rw [hc0, hd0]
    simp only [zero_mul, add_zero, mul_zero]
    linarith
  set ε := commitInconsistency t u v
  have hε0 : 0 ≤ ε := commitInconsistency_nonneg ht.le hv
  have hrisk := le_mul_one_sub_commitInconsistency ht hu hv
  have hθ0 : 0 ≤ θ := by positivity
  -- conditional correctness `p = c/t`
  set p := c / t with hpdef
  have hp0 : 0 ≤ p := div_nonneg hc ht.le
  have hp1 : p ≤ 1 := by rw [div_le_one ht]; linarith
  have hcp : c = p * t := by rw [hpdef, div_mul_cancel₀ _ ht.ne']
  have hdp : d = (1 - p) * t := by rw [sub_mul, one_mul, ← hcp]; linarith
  have hpbound : p ≤ pstar + 3 * Real.sqrt ε := by
    rw [hpdef, div_le_iff₀ ht]
    exact hcon ht
  -- Hoeffding's lemma for the binary variable
  have hbin := binary_exp_le hp0 hp1 θ
  have hsplit : c * Real.exp (θ * γ) + d * Real.exp (-(θ * (1 - γ))) =
      t * Real.exp (θ * (p - (1 - γ))) *
        (p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p))) := by
    have e1 : θ * (p - (1 - γ)) + θ * (1 - p) = θ * γ := by ring
    have e2 : θ * (p - (1 - γ)) + -(θ * p) = -(θ * (1 - γ)) := by ring
    have hr : t * Real.exp (θ * (p - (1 - γ))) *
        (p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p))) =
        (p * t) * Real.exp (θ * (p - (1 - γ)) + θ * (1 - p)) +
          ((1 - p) * t) * Real.exp (θ * (p - (1 - γ)) + -(θ * p)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    rw [hr, e1, e2, ← hcp, ← hdp]
  have hA : c * Real.exp (θ * γ) + d * Real.exp (-(θ * (1 - γ))) ≤
      t * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) := by
    rw [hsplit]
    calc t * Real.exp (θ * (p - (1 - γ))) *
          (p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p)))
        ≤ t * Real.exp (θ * (p - (1 - γ))) * Real.exp (θ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hbin (by positivity)
      _ = t * Real.exp (θ * (p - (1 - γ)) + θ ^ 2 / 8) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ t * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht.le
          have : θ * (p - (1 - γ)) ≤ θ * (pstar + 3 * Real.sqrt ε - (1 - γ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hθ0
          rw [hΔdef]
          nlinarith
  -- the commitment risk absorbs the gain `3θ√ε`
  have hexp1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hsq : -ε + 3 * θ * Real.sqrt ε ≤ 9 * θ ^ 2 / 4 := by
    have h := Real.sq_sqrt hε0
    nlinarith [sq_nonneg (Real.sqrt ε - 3 * θ / 2)]
  have hB : t * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) ≤
      (t + u + v) * Real.exp (-θ * Δ + 19 * θ ^ 2 / 8) := by
    have h1 : t * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) ≤
        (t + u + v) * (1 - ε) * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) :=
      mul_le_mul_of_nonneg_right hrisk (Real.exp_pos _).le
    have h2 : (t + u + v) * (1 - ε) ≤ (t + u + v) * Real.exp (-ε) :=
      mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have h3 : (t + u + v) * Real.exp (-ε) * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) ≤
        (t + u + v) * Real.exp (-θ * Δ + 19 * θ ^ 2 / 8) := by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    calc t * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8)
        ≤ (t + u + v) * (1 - ε) * Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) := h1
      _ ≤ (t + u + v) * Real.exp (-ε) *
            Real.exp (-θ * Δ + 3 * θ * Real.sqrt ε + θ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ (t + u + v) * Real.exp (-θ * Δ + 19 * θ ^ 2 / 8) := h3
  have hzero : κ + (-θ * Δ + 19 * θ ^ 2 / 8) = 0 := by
    rw [hκ, hθ]
    ring
  have hfinal : Real.exp κ * (c * Real.exp (θ * γ) + d * Real.exp (-(θ * (1 - γ)))) ≤
      t + u + v := by
    calc Real.exp κ * (c * Real.exp (θ * γ) + d * Real.exp (-(θ * (1 - γ))))
        ≤ Real.exp κ * ((t + u + v) * Real.exp (-θ * Δ + 19 * θ ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left (hA.trans hB) (Real.exp_pos _).le
      _ = (t + u + v) * Real.exp (κ + (-θ * Δ + 19 * θ ^ 2 / 8)) := by
          rw [Real.exp_add κ]
          ring
      _ = t + u + v := by rw [hzero, Real.exp_zero, mul_one]
  linarith

/-! ### Adaptive soundness -/

/-- **The one-round hypothesis** (the conclusion of `lem:seq-one-round` with an
original-protocol bound `p*`): after every mismatch-free history, if both attackers commit with
probability `t > 0`, both answers are correct with probability at most `(p* + 3√ε) t`. -/
def RoundCorrectnessBound (pstar : ℝ) (L : AdaptiveLaw CommitOutcome) : Prop :=
  ∀ h, MismatchFree h → 0 < L.law h correct + L.law h incorrect →
    L.law h correct ≤ (pstar + 3 * Real.sqrt (commitInconsistency
      (L.law h correct + L.law h incorrect) (L.law h aliceOnly) (L.law h bobOnly))) *
        (L.law h correct + L.law h incorrect)

/-- The supermartingale weight `1[no mismatch] exp(θ(W - (1-γ)R) + κR)`. -/
noncomputable def commitWeight (θ κ γ : ℝ) (l : List CommitOutcome) : ℝ :=
  open Classical in
  if MismatchFree l then
    Real.exp (θ * (correctCount l - (1 - γ) * conclusiveCount l) + κ * conclusiveCount l)
  else 0

theorem commitWeight_nonneg (θ κ γ : ℝ) (l : List CommitOutcome) :
    0 ≤ commitWeight θ κ γ l := by
  unfold commitWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem mismatchFree_cons {o : CommitOutcome} {l : List CommitOutcome} :
    MismatchFree (o :: l) ↔ (o ≠ aliceOnly ∧ o ≠ bobOnly) ∧ MismatchFree l := by
  simp [MismatchFree]

/-- The weight after one more round. -/
theorem commitWeight_cons (θ κ γ : ℝ) (o : CommitOutcome) (l : List CommitOutcome) :
    commitWeight θ κ γ (o :: l) = commitWeight θ κ γ l *
      (match o with
        | inconclusive => 1
        | aliceOnly => 0
        | bobOnly => 0
        | correct => Real.exp (κ + θ * γ)
        | incorrect => Real.exp (κ - θ * (1 - γ))) := by
  classical
  unfold commitWeight
  by_cases hl : MismatchFree l
  · cases o <;>
      simp [mismatchFree_cons, hl, conclusiveCount, correctCount, conclusiveWeight,
        correctWeight, ← Real.exp_add] <;> ring_nf
  · simp [mismatchFree_cons, hl]

/-- **Adaptive sequential soundness** (`thm:seq-soundness`). Under the one-round hypothesis with
the same `p*` after every mismatch-free history, for every number `m` of rounds, `k ≥ 0` and
`γ` with `Δ = 1 - γ - p* > 0`, every adaptive attack is accepted with probability at most
`exp(-2kΔ²/19)`. No sign condition on `γ` is needed. -/
theorem prob_accepts_le {pstar γ : ℝ} {L : AdaptiveLaw CommitOutcome}
    (hL : RoundCorrectnessBound pstar L) (hΔ : 0 < 1 - γ - pstar) (k m : ℕ) :
    L.prob m (Accepts k γ) [] ≤ Real.exp (-(2 * k * (1 - γ - pstar) ^ 2 / 19)) := by
  classical
  set Δ := 1 - γ - pstar with hΔdef
  set θ := 4 * Δ / 19 with hθ
  set κ := 2 * Δ ^ 2 / 19 with hκ
  have hθ0 : 0 ≤ θ := by positivity
  have hsup : ∀ h, ∑ o, L.law h o * commitWeight θ κ γ (o :: h) ≤ commitWeight θ κ γ h := by
    intro h
    simp only [commitWeight_cons]
    have hsum : ∑ o, L.law h o *
        (commitWeight θ κ γ h * (match o with
          | inconclusive => 1
          | aliceOnly => 0
          | bobOnly => 0
          | correct => Real.exp (κ + θ * γ)
          | incorrect => Real.exp (κ - θ * (1 - γ)))) =
        commitWeight θ κ γ h * (L.law h inconclusive + Real.exp κ *
          (L.law h correct * Real.exp (θ * γ) +
            L.law h incorrect * Real.exp (-(θ * (1 - γ))))) := by
      rw [show (Finset.univ : Finset CommitOutcome) =
        {inconclusive, aliceOnly, bobOnly, correct, incorrect} from rfl]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_self, not_false_eq_true, Finset.sum_singleton, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hsum]
    by_cases hfree : MismatchFree h
    · have hstep := commit_step_le_one (z := L.law h inconclusive) (L.law_nonneg h aliceOnly)
        (L.law_nonneg h bobOnly) (L.law_nonneg h correct) (L.law_nonneg h incorrect)
        (by
          have := L.sum_law h
          rw [show (Finset.univ : Finset CommitOutcome) =
            {inconclusive, aliceOnly, bobOnly, correct, incorrect} from rfl] at this
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
            or_self, not_false_eq_true, Finset.sum_singleton] at this
          linarith)
        (hL h hfree) hΔ
      calc commitWeight θ κ γ h * (L.law h inconclusive + Real.exp κ *
            (L.law h correct * Real.exp (θ * γ) +
              L.law h incorrect * Real.exp (-(θ * (1 - γ)))))
          ≤ commitWeight θ κ γ h * 1 :=
            mul_le_mul_of_nonneg_left hstep (commitWeight_nonneg _ _ _ _)
        _ = commitWeight θ κ γ h := mul_one _
    · have h0 : commitWeight θ κ γ h = 0 := by simp [commitWeight, hfree]
      rw [h0, zero_mul]
  have hc : 0 < Real.exp (κ * k) := Real.exp_pos _
  have h := L.prob_le_of_supermartingale hsup (r := m) (h := []) (E := Accepts k γ) hc
    (fun l _ => commitWeight_nonneg _ _ _ _) (fun l _ hacc => by
      obtain ⟨hfree, hk, hW⟩ := hacc
      simp only [commitWeight, hfree, ↓reduceIte]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 0 ≤ θ * (correctCount l - (1 - γ) * conclusiveCount l) :=
        mul_nonneg hθ0 (by linarith)
      have h2 : κ * k ≤ κ * conclusiveCount l :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
      linarith)
  have hW : commitWeight θ κ γ [] = 1 := by
    simp [commitWeight, MismatchFree, conclusiveCount, correctCount]
  rw [hW, one_div, ← Real.exp_neg] at h
  refine h.trans_eq ?_
  rw [hκ]
  ring_nf

end NLQC.Core.Commitment
