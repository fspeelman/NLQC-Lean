module

public import NLQC.Papers.BluhmChristandlSpeelman.PrepareMeasure
public import NLQC.Core.Workspace.SequentialWorkspace

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: sequential repetition and noise robustness, per function
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Math Real

/-! ### Per-round conditional bounds outside the one-round exceptional sets -/

/-- **`prop:repitition`, per-round step.** For `f` outside the exceptional set of
`main_result_route_core` (`¬ RouteBeats q f 0.96`), after every history every sequential attack is
accepted by the Bell routing test with conditional probability `≤ 0.96`. -/
theorem prop_repitition_round {n q : ℕ} {f : Bits n → Bits n → Bool}
    (hf : ¬ RouteBeats q f (1 - 1 / 25)) (A : SequentialWorkspaceAttack (Bits n) (Bits n) q)
    (h : List (Bits n × Bits n × Bool)) :
    (A.adaptiveLaw .bell f).condProb (fun o => o.2.2 = true) h ≤ 96 / 100 :=
  (A.condAccept_bell_le f hf h).trans_eq (by norm_num)

/-- **`cor:M2-repetitions`, per-round step.** For `f` with `¬ RouteBeats q f 0.96`, after every
history every sequential attack passes the prepare-and-measure test `M2` with conditional
probability `≤ (1 + 0.96)/2 = 0.98`. -/
theorem cor_M2_repetitions_round {n q : ℕ} {f : Bits n → Bits n → Bool}
    (hf : ¬ RouteBeats q f (1 - 1 / 25)) (A : SequentialWorkspaceAttack (Bits n) (Bits n) q)
    (h : List (Bits n × Bits n × Bool)) :
    (A.adaptiveLaw .prepareMeasure f).condProb (fun o => o.2.2 = true) h ≤ 98 / 100 :=
  (A.condAccept_prepareMeasure_le f hf h).trans_eq (by norm_num)

/-- **`thm:second-main-result`, per-round step.** For `f` outside the exceptional set of
`second_main_result_bb84_core` (`¬ BB84Beats q f 0.98`), after every history every sequential
attack is accepted by the BB84 test with conditional probability `≤ 0.98`. -/
theorem thm_second_main_result_round {n q : ℕ} {f : Bits n → Bits n → Bool}
    (hf : ¬ BB84Beats q f (1 - 1 / 50)) (A : SequentialWorkspaceAttack (Bits n) (Bits n) q)
    (h : List (Bits n × Bits n × Bool)) :
    (A.adaptiveLaw .bb84 f).condProb (fun o => o.2.2 = true) h ≤ 98 / 100 :=
  (A.condAccept_bb84_le f hf h).trans_eq (by norm_num)

/-! ### Averaging over `f` -/

/-- **Averaging over a random function with an additive failure term**: if `0 ≤ val f ≤ 1`, `val f
≤ s₀ ∈ [0, 1]` outside an event of probability `≤ η`, then `avg_f val f ≤ s₀ + η`. -/
theorem fAverage_le_add {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : (X → Y → Bool) → Prop} {val : (X → Y → Bool) → ℝ} {s₀ η : ℝ} (hs₀0 : 0 ≤ s₀)
    (hs₀ : s₀ ≤ 1) (hη : 0 ≤ η) (hE : uniformFunctionProb E ≤ η) (h1 : ∀ f, val f ≤ 1)
    (hgood : ∀ f, ¬ E f → val f ≤ s₀) :
    (Fintype.card (X → Y → Bool) : ℝ)⁻¹ * ∑ f, val f ≤ s₀ + η := by
  refine (fAverage_le hs₀ hE h1 hgood).trans ?_
  nlinarith

/-! ### The constants of `thm:noise-robustness` -/

/-- **Attackers' threshold**: for `0 ≤ η ≤ 10⁻²`, `0.98 + 0.00604 ≤ 0.996 (1 - η)`
(equality at `η = 10⁻²`). -/
theorem noise_attack_level {η : ℝ} (hη : η ≤ 1 / 100) :
    (49 / 50 + 604 / 100000 : ℝ) ≤ 996 / 1000 * (1 - η) := by
  nlinarith

/-- **Attackers' exponent**: `exp(-2r · 0.00604²) ≤ exp(-8 · 10⁻⁶)^r`. -/
theorem noise_attack_exponent (r : ℕ) :
    exp (-(2 * r * (604 / 100000 : ℝ) ^ 2)) ≤ exp (-(8 / 10 ^ 6)) ^ r := by
  rw [← exp_nat_mul]
  refine exp_le_exp.mpr ?_
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

/-- **Honest prover's Hoeffding exponent**: for `0 ≤ η ≤ 10⁻²`,
`exp(-2r (0.004(1 - η))²) ≤ exp(-8 · 10⁻⁶)^r`. -/
theorem noise_honest_exponent {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 100) (r : ℕ) :
    exp (-(2 * r * (4 / 1000 * (1 - η)) ^ 2)) ≤ exp (-(8 / 10 ^ 6)) ^ r := by
  rw [← exp_nat_mul]
  refine exp_le_exp.mpr ?_
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (99 / 100 : ℝ) ≤ 1 - η := by linarith
  have h2 : (8 / 10 ^ 6 : ℝ) ≤ 2 * (4 / 1000 * (1 - η)) ^ 2 := by nlinarith
  nlinarith

/-- **The printed honest-prover exponent is too weak**: the Chernoff step of
`thm:noise-robustness` gives `exp(-r(1 - η) · 16 · 10⁻⁶/2) = exp(-8 · 10⁻⁶ (1 - η))^r`, which for
`η > 0` and `r ≥ 1` is strictly larger than the claimed `c^r = exp(-8 · 10⁻⁶)^r`. -/
theorem noise_honest_printed_exponent_lt {η : ℝ} (hη0 : 0 < η) {r : ℕ} (hr : 1 ≤ r) :
    exp (-(8 / 10 ^ 6)) ^ r < exp (-(r * (1 - η) * (16 / 10 ^ 6) / 2)) := by
  rw [← exp_nat_mul]
  refine exp_lt_exp.mpr ?_
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith

/-! ### `r` sequential rounds, per function -/

/-- **`prop:repitition`, corrected (per function).** Let `q ≤ n/2 - 5`. The exceptional set
`RouteBeats q f 0.96` has probability `≤ exp(-4^n/25) ≤ 2^(-2^n)`; for every `f` outside it and
every `r`-round sequential attack chosen after `f` (`q` qubits per laboratory at the start of each
round), the attackers pass all `r` rounds of `PV_route^mod` with probability `≤ 0.96^r`, i.e. are
caught with probability `≥ 1 - 0.96^r`. -/
theorem prop_repitition {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1 / 25)) ≤
        exp (-((2 : ℝ) ^ (2 * n) / 25)) ∧
      exp (-((2 : ℝ) ^ (2 * n) / 25)) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n)) ∧
      ∀ f : Bits n → Bits n → Bool, ¬ RouteBeats q f (1 - 1 / 25) →
        ∀ (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ),
          (A.adaptiveLaw .bell f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤ (96 / 100) ^ r :=
  ⟨main_result_route_core hq, exp_neg_four_pow_div_le_two_rpow (by omega),
    fun _ hf A r => A.prob_allAccept_le .bell _ (prop_repitition_round hf A) r⟩

/-- **`cor:M2-repetitions`, corrected (per function).** For `q ≤ n/2 - 5`, every `f` outside
`RouteBeats q f 0.96` (probability `≤ exp(-4^n/25) ≤ 2^(-2^n)`) and every sequential attack, the
attackers pass all `r` rounds of the prepare-and-measure protocol `\widetilde{PV}_route` with
probability `≤ 0.98^r`. -/
theorem cor_M2_repetitions {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1 / 25)) ≤
        exp (-((2 : ℝ) ^ (2 * n) / 25)) ∧
      exp (-((2 : ℝ) ^ (2 * n) / 25)) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n)) ∧
      ∀ f : Bits n → Bits n → Bool, ¬ RouteBeats q f (1 - 1 / 25) →
        ∀ (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ),
          (A.adaptiveLaw .prepareMeasure f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
            (98 / 100) ^ r :=
  ⟨main_result_route_core hq, exp_neg_four_pow_div_le_two_rpow (by omega),
    fun _ hf A r => A.prob_allAccept_le .prepareMeasure _ (cor_M2_repetitions_round hf A) r⟩

/-- **`thm:second-main-result` (`r` rounds), corrected (per function).** For `q ≤ n/2 - 5`, the
exceptional set `BB84Beats q f 0.98` has probability `≤ exp(-4^n/1000) ≤ 2^(-2^n)`; for every `f`
outside it and every sequential attack, the attackers pass all `r` rounds of `PV_BB84` with
probability `≤ 0.98^r`. -/
theorem thm_second_main_result {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (1 - 1 / 50)) ≤
        exp (-((2 : ℝ) ^ (2 * n) / 1000)) ∧
      exp (-((2 : ℝ) ^ (2 * n) / 1000)) ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n)) ∧
      ∀ f : Bits n → Bits n → Bool, ¬ BB84Beats q f (1 - 1 / 50) →
        ∀ (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ),
          (A.adaptiveLaw .bb84 f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤ (98 / 100) ^ r :=
  ⟨second_main_result_bb84_core hq, exp_neg_four_pow_div_thousand_le_two_rpow (by omega),
    fun _ hf A r => A.prob_allAccept_le .bb84 _ (thm_second_main_result_round hf A) r⟩

/-! ### `r` sequential rounds, averaged over `f` (corrected) -/

/-- The average over `f` of a pass probability, with a per-function bound `s₀` outside an
exceptional set of probability `≤ η`. -/
theorem seq_fAverage_le {n q : ℕ} {T : SequentialWorkspaceTest}
    (A : (Bits n → Bits n → Bool) → SequentialWorkspaceAttack (Bits n) (Bits n) q)
    {E : (Bits n → Bits n → Bool) → Prop} {s₀ η : ℝ} (hs₀0 : 0 ≤ s₀) (hs₀ : s₀ ≤ 1)
    (hη : 0 ≤ η) (hE : uniformFunctionProb E ≤ η) (r : ℕ)
    (hgood : ∀ f, ¬ E f → ((A f).adaptiveLaw T f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      s₀) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw T f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤ s₀ + η :=
  fAverage_le_add hs₀0 hs₀ hη hE (fun _ => AdaptiveLaw.prob_le_one _ r _ []) hgood

/-- **`prop:repitition`, corrected averaged form.** For every choice `A f` of a sequential attack
for each `f`, the pass probability averaged over `f` is at most `0.96^r + exp(-4^n/25)`, hence at
most `0.96^r + 2^(-2^n)` (the printed `0.96^r` alone is false: `prop_repitition_counterexample`). -/
theorem prop_repitition_avg {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    (A : (Bits n → Bits n → Bool) → SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw .bell f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      (96 / 100) ^ r + exp (-((2 : ℝ) ^ (2 * n) / 25)) ∧
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw .bell f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      (96 / 100) ^ r + (2 : ℝ) ^ (-((2 : ℝ) ^ n)) := by
  obtain ⟨hE, h2, hgood⟩ := prop_repitition hq
  have h := seq_fAverage_le A (T := .bell) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    (exp_pos _).le hE r fun f hf => hgood f hf (A f) r
  exact ⟨h, h.trans (by linarith)⟩

/-- **`cor:M2-repetitions`, corrected averaged form**: `≤ 0.98^r + exp(-4^n/25)` and
`≤ 0.98^r + 2^(-2^n)`. -/
theorem cor_M2_repetitions_avg {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    (A : (Bits n → Bits n → Bool) → SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw .prepareMeasure f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      (98 / 100) ^ r + exp (-((2 : ℝ) ^ (2 * n) / 25)) ∧
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw .prepareMeasure f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      (98 / 100) ^ r + (2 : ℝ) ^ (-((2 : ℝ) ^ n)) := by
  obtain ⟨hE, h2, hgood⟩ := cor_M2_repetitions hq
  have h := seq_fAverage_le A (T := .prepareMeasure) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (exp_pos _).le hE r fun f hf => hgood f hf (A f) r
  exact ⟨h, h.trans (by linarith)⟩

/-- **`thm:second-main-result` (`r` rounds), corrected averaged form**: `≤ 0.98^r +
exp(-4^n/1000)` and `≤ 0.98^r + 2^(-2^n)`. -/
theorem thm_second_main_result_avg {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    (A : (Bits n → Bits n → Bool) → SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw .bb84 f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      (98 / 100) ^ r + exp (-((2 : ℝ) ^ (2 * n) / 1000)) ∧
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((A f).adaptiveLaw .bb84 f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
      (98 / 100) ^ r + (2 : ℝ) ^ (-((2 : ℝ) ^ n)) := by
  obtain ⟨hE, h2, hgood⟩ := thm_second_main_result hq
  have h := seq_fAverage_le A (T := .bb84) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) (exp_pos _).le hE r fun f hf => hgood f hf (A f) r
  exact ⟨h, h.trans (by linarith)⟩

/-! ### `lem:bound-by-iid` -/

/-- **`lem:bound-by-iid`** (both parts): for any finite adaptive process and event `S` whose
conditional probability after every history is `≤ p` (resp. `≥ p`), the number of rounds in `S`
is dominated by (resp. dominates) `Bin(r, p)`: `Pr[count ≥ t] ≤ Pr[Bin(r, p) ≥ t]` (resp. `≥`).
The source's real `t` reduces to `⌈t⌉`. -/
theorem lem_bound_by_iid {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω) (S : Ω → Prop)
    [DecidablePred S] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r t : ℕ) :
    ((∀ h, L.condProb S h ≤ p) →
      L.prob r (fun l => t ≤ AdaptiveLaw.countIn S l) [] ≤ AdaptiveLaw.binomialTail r p t) ∧
    ((∀ h, p ≤ L.condProb S h) →
      AdaptiveLaw.binomialTail r p t ≤ L.prob r (fun l => t ≤ AdaptiveLaw.countIn S l) []) :=
  ⟨fun hS => L.prob_countIn_ge_le_binomialTail hp0 hp1 hS r t,
    fun hS => L.binomialTail_le_prob_countIn_ge hp0 hp1 hS r t⟩

/-! ### `thm:noise-robustness` -/

/-- **Attackers against the threshold test, from a per-round bound `0.98`**: for any finite
adaptive process whose acceptance has conditional probability `≤ 0.98` after every history and
`0 ≤ η ≤ 10⁻²`, the probability of strictly more than `0.996(1 - η) r` accepted rounds is at most
`c'^r = exp(-8 · 10⁻⁶)^r` (Hoeffding: `exp(-2r · 0.00604²)`). -/
theorem noise_attack_le {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω) (S : Ω → Prop)
    [DecidablePred S] (hS : ∀ h, L.condProb S h ≤ 98 / 100) {η : ℝ} (hη : η ≤ 1 / 100) (r : ℕ) :
    L.prob r (fun l => 996 / 1000 * (1 - η) * r < (AdaptiveLaw.countIn S l : ℝ)) [] ≤
      exp (-(8 / 10 ^ 6)) ^ r := by
  have hlev := noise_attack_level hη
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine le_trans (L.prob_mono fun l _ hl => ?_)
    ((L.prob_countIn_gt_le_hoeffding (p := 98 / 100) (s := 604 / 100000) hS (by norm_num)
      r).trans (noise_attack_exponent r))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hr) hl

/-- **`thm:noise-robustness`, attackers, prepare-and-measure routing (`# = route`), per
function.** For `q ≤ n/2 - 5`, every `f` outside `RouteBeats q f 0.96` (probability
`≤ exp(-4^n/25) ≤ 2^(-2^n)`), every sequential attack and `0 ≤ η ≤ 10⁻²`, the attackers pass
`PV_noisy,route(r)` (strictly more than `0.996(1 - η) r` accepted rounds) with probability at most
`c'^r`, `c' = exp(-8 · 10⁻⁶)`. -/
theorem thm_noise_robustness_attack_route {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1 / 25)) ≤
        exp (-((2 : ℝ) ^ (2 * n) / 25)) ∧
      ∀ f : Bits n → Bits n → Bool, ¬ RouteBeats q f (1 - 1 / 25) →
        ∀ (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) {η : ℝ}, η ≤ 1 / 100 → ∀ r : ℕ,
          (A.adaptiveLaw .prepareMeasure f).prob r (fun l => 996 / 1000 * (1 - η) * r <
            (AdaptiveLaw.countIn (fun o : Bits n × Bits n × Bool => o.2.2 = true) l : ℝ)) [] ≤
          exp (-(8 / 10 ^ 6)) ^ r :=
  ⟨main_result_route_core hq, fun _ hf A _ hη r =>
    noise_attack_le _ _ (cor_M2_repetitions_round hf A) hη r⟩

/-- **`thm:noise-robustness`, attackers, BB84 (`# = meas`), per function.** For `q ≤ n/2 - 5`,
every `f` outside `BB84Beats q f 0.98` (probability `≤ exp(-4^n/1000) ≤ 2^(-2^n)`), every
sequential attack and `0 ≤ η ≤ 10⁻²`, the attackers pass `PV_noisy,meas(r)` with probability at
most `c'^r`, `c' = exp(-8 · 10⁻⁶)`. -/
theorem thm_noise_robustness_attack_meas {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (1 - 1 / 50)) ≤
        exp (-((2 : ℝ) ^ (2 * n) / 1000)) ∧
      ∀ f : Bits n → Bits n → Bool, ¬ BB84Beats q f (1 - 1 / 50) →
        ∀ (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) {η : ℝ}, η ≤ 1 / 100 → ∀ r : ℕ,
          (A.adaptiveLaw .bb84 f).prob r (fun l => 996 / 1000 * (1 - η) * r <
            (AdaptiveLaw.countIn (fun o : Bits n × Bits n × Bool => o.2.2 = true) l : ℝ)) [] ≤
          exp (-(8 / 10 ^ 6)) ^ r :=
  ⟨second_main_result_bb84_core hq, fun _ hf A _ hη r =>
    noise_attack_le _ _ (thm_second_main_result_round hf A) hη r⟩

/-- **`thm:noise-robustness`, attackers, Bell routing (`PV_route^mod`), per function**: the same
bound `c'^r` from the per-round bound `0.96 ≤ 0.98`. -/
theorem thm_noise_robustness_attack_bell {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1 / 25)) ≤
        exp (-((2 : ℝ) ^ (2 * n) / 25)) ∧
      ∀ f : Bits n → Bits n → Bool, ¬ RouteBeats q f (1 - 1 / 25) →
        ∀ (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) {η : ℝ}, η ≤ 1 / 100 → ∀ r : ℕ,
          (A.adaptiveLaw .bell f).prob r (fun l => 996 / 1000 * (1 - η) * r <
            (AdaptiveLaw.countIn (fun o : Bits n × Bits n × Bool => o.2.2 = true) l : ℝ)) [] ≤
          exp (-(8 / 10 ^ 6)) ^ r :=
  ⟨main_result_route_core hq, fun _ hf A _ hη r =>
    noise_attack_le _ _ (fun h => (prop_repitition_round hf A h).trans (by norm_num)) hη r⟩

/-- **Attackers, Kullback–Leibler form**: under the per-round bound `0.98` and
`0 ≤ η ≤ 10⁻²`, the threshold test is passed with probability
`≤ exp(-r D(0.996(1 - η) ‖ 0.98))`. -/
theorem noise_attack_le_exp_binKL {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω) (S : Ω → Prop)
    [DecidablePred S] (hS : ∀ h, L.condProb S h ≤ 98 / 100) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 100) (r : ℕ) :
    L.prob r (fun l => 996 / 1000 * (1 - η) * r < (AdaptiveLaw.countIn S l : ℝ)) [] ≤
      exp (-(r * AdaptiveLaw.binKL (996 / 1000 * (1 - η)) (98 / 100))) :=
  L.prob_countIn_gt_le_exp_binKL (by norm_num) (by norm_num)
    (by linarith [noise_attack_level hη]) (by nlinarith) hS r

/-- **`thm:noise-robustness`, honest prover.** The honest prover is modelled as **any** finite
adaptive process whose round is accepted with conditional probability `≥ 1 - η` after every
history (no independence). For `0 ≤ η ≤ 10⁻²` it passes the threshold test (strictly more than
`0.996(1 - η) r` accepted rounds) with probability at least `1 - c^r`, `c = exp(-8 · 10⁻⁶)`
(Hoeffding for the lower tail at `1 - η`, exponent `2(0.004(1 - η))² ≥ 3.1 · 10⁻⁵`; the printed
derivation through `Bin(r, 0.99)` does not give this, `noise_honest_printed_step_fails`). -/
theorem thm_noise_robustness_honest {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω) (S : Ω → Prop)
    [DecidablePred S] {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 100)
    (hS : ∀ h, 1 - η ≤ L.condProb S h) (r : ℕ) :
    1 - exp (-(8 / 10 ^ 6)) ^ r ≤
      L.prob r (fun l => 996 / 1000 * (1 - η) * r < (AdaptiveLaw.countIn S l : ℝ)) [] := by
  have hc := adaptiveLaw_prob_add_prob_not L r
    (fun l => 996 / 1000 * (1 - η) * r < (AdaptiveLaw.countIn S l : ℝ)) []
  have hlow : L.prob r (fun l => ¬ (996 / 1000 * (1 - η) * r <
      (AdaptiveLaw.countIn S l : ℝ))) [] ≤ exp (-(8 / 10 ^ 6)) ^ r := by
    refine le_trans (L.prob_mono fun l _ hl => ?_)
      ((L.prob_countIn_le_le_hoeffding (p := 1 - η) (s := 4 / 1000 * (1 - η)) hS
        (by nlinarith) r).trans (noise_honest_exponent hη0 hη r))
    rw [not_lt] at hl
    linarith
  linarith

/-- **Honest prover, Kullback–Leibler form**: for `0 < η ≤ 10⁻²`, the honest prover fails the
threshold test with probability `≤ exp(-r D(0.996(1 - η) ‖ 1 - η))`. -/
theorem noise_honest_fail_le_exp_binKL {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω)
    (S : Ω → Prop) [DecidablePred S] {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 100)
    (hS : ∀ h, 1 - η ≤ L.condProb S h) (r : ℕ) :
    L.prob r (fun l => ¬ (996 / 1000 * (1 - η) * r < (AdaptiveLaw.countIn S l : ℝ))) [] ≤
      exp (-(r * AdaptiveLaw.binKL (996 / 1000 * (1 - η)) (1 - η))) :=
  le_trans (L.prob_mono fun l _ hl => not_lt.mp hl)
    (L.prob_countIn_le_le_exp_binKL (by linarith) (by linarith) (by nlinarith) (by nlinarith)
      hS r)

/-! ### The printed honest-prover step fails -/

/-- The i.i.d. process `X'` of the printed proof: each round accepted with probability `0.99`. -/
noncomputable def noiseHonestIidLaw : AdaptiveLaw Bool where
  law _ b := if b then 99 / 100 else 1 / 100
  law_nonneg _ b := by cases b <;> norm_num
  sum_law _ := by norm_num

theorem condProb_noiseHonestIidLaw (h : List Bool) :
    noiseHonestIidLaw.condProb (fun b => b = true) h = 99 / 100 := by
  simp [AdaptiveLaw.condProb, noiseHonestIidLaw, Finset.filter_eq']

/-- **Counterexample to the printed honest-prover step of `thm:noise-robustness`.** The proof
claims `P[X' > 0.996(1 - η) r] ≥ 1 - exp(-r(1 - η) · 16 · 10⁻⁶/2)` for `X' ~ Bin(r, 0.99)`. At
`η = 0` and `r = 10⁵` the left side is `≤ exp(-7.2)` (Hoeffding), while the right side is
`1 - exp(-0.8) > 0.44`. (The theorem itself holds: `thm_noise_robustness_honest`.) -/
theorem noise_honest_printed_step_fails :
    noiseHonestIidLaw.prob (10 ^ 5) (fun l => 996 / 1000 * (1 - 0) * ((10 ^ 5 : ℕ) : ℝ) <
        (AdaptiveLaw.countIn (fun b : Bool => b = true) l : ℝ)) [] <
      1 - exp (-(((10 ^ 5 : ℕ) : ℝ) * (1 - 0) * (16 / 10 ^ 6) / 2)) := by
  have h := noiseHonestIidLaw.prob_countIn_gt_le_hoeffding (S := fun b : Bool => b = true)
    (p := 99 / 100) (s := 6 / 1000) (fun h => (condProb_noiseHonestIidLaw h).le) (by norm_num)
    (10 ^ 5)
  have h1 : exp (-(2 * ((10 ^ 5 : ℕ) : ℝ) * (6 / 1000) ^ 2)) ≤ 1 / (1 + 72 / 10) := by
    rw [show -(2 * ((10 ^ 5 : ℕ) : ℝ) * (6 / 1000) ^ 2) = -(72 / 10) by norm_num, exp_neg,
      one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (72 / 10 : ℝ)])
  have h2 : exp (-(((10 ^ 5 : ℕ) : ℝ) * (1 - 0) * (16 / 10 ^ 6) / 2)) ≤ 1 / (1 + 8 / 10) := by
    rw [show -(((10 ^ 5 : ℕ) : ℝ) * (1 - 0) * (16 / 10 ^ 6) / 2) = -(8 / 10) by norm_num,
      exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (8 / 10 : ℝ)])
  have h3 : noiseHonestIidLaw.prob (10 ^ 5) (fun l => 996 / 1000 * (1 - 0) *
      ((10 ^ 5 : ℕ) : ℝ) < (AdaptiveLaw.countIn (fun b : Bool => b = true) l : ℝ)) [] ≤
      noiseHonestIidLaw.prob (10 ^ 5) (fun l => (99 / 100 + 6 / 1000) * ((10 ^ 5 : ℕ) : ℝ) <
        (AdaptiveLaw.countIn (fun b : Bool => b = true) l : ℝ)) [] :=
    noiseHonestIidLaw.prob_mono fun l _ hl => by linarith
  have : (1 : ℝ) / (1 + 72 / 10) < 1 - 1 / (1 + 8 / 10) := by norm_num
  linarith

end NLQC.Papers.BluhmChristandlSpeelman
