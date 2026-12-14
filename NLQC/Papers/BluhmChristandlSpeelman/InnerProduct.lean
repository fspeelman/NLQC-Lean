module

public import NLQC.Papers.BluhmChristandlSpeelman.Sequential
public import NLQC.Math.HadamardOneWay

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: the inner-product function
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Math Real

/-- **`eq:ip`**: the inner-product function `IP(x, y) = Σ_i x_i y_i mod 2`. -/
abbrev IP (n : ℕ) : Bits n → Bits n → Bool := innerProductBool n

/-- **`D^{∥,u}_{1/4}(IP) ≥ n - 1`** (longest message), the hypothesis of `thm:comm-complex` for
`IP` with `k = n - 1` (the source uses `k = n/2 - 3`). -/
theorem d_parallel_IP (n : ℕ) : UniformSMPLowerBound (IP n) (n - 1) (1 / 4) :=
  uniformSMPLowerBound_innerProductBool n

/-- **`D^{1,u}_{1/4}(IP) = D^{∥,u}_{1/4}(IP) = n - 1`** for `n ≥ 1`. -/
theorem d_IP_eq {n : ℕ} (hn : 1 ≤ n) :
    HasUniformSMPProtocol (IP n) (n - 1) (1 / 4) ∧ UniformSMPLowerBound (IP n) (n - 1) (1 / 4) ∧
      HasUniformOneWayProtocol (IP n) (n - 1) (1 / 4) ∧
      UniformOneWayLowerBound (IP n) (n - 1) (1 / 4) :=
  uniformSMP_innerProductBool_eq hn

/-- **One-way distributional complexity of `IP` at error `1/2 - ε`, sharp form**: a one-way
protocol with `c` bits and error `≤ 1/2 - ε` (`0 < ε`) has `c ≥ n` or
`c > n - 2 log₂(1/ε) + 2`. -/
theorem d_one_way_IP_sharp {n c : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (h : HasUniformOneWayProtocol (IP n) c (1 / 2 - ε)) :
    n ≤ c ∨ (n : ℝ) - 2 * logb 2 (1 / ε) + 2 < c := by
  rcases le_or_gt n c with hc | hc
  · exact Or.inl hc
  right
  have h1 := sq_mul_two_pow_lt_of_hasUniformOneWayProtocol_innerProductBool (by linarith) hc h
  have h2 : (1 - 2 * (1 / 2 - ε)) ^ 2 * 2 ^ n = 2 ^ 2 * ε ^ 2 * 2 ^ n := by ring
  rw [h2] at h1
  have hpos : 0 < (2 : ℝ) ^ 2 * ε ^ 2 * 2 ^ n := by positivity
  have h3 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos h1
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h3
  rw [one_div, Real.logb_inv]
  push_cast at h3
  linarith

/-- **The printed bound** `D^{1,u}_{1/2-ε}(IP) ≥ n/2 - log(1/ε) - 1` (cited from Kushilevitz–Nisan,
Example 3.29, via `D^μ ≤ D^{1,μ} + 1`) holds, as a consequence of `d_one_way_IP_sharp`. -/
theorem d_one_way_IP_printed {n c : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (h : HasUniformOneWayProtocol (IP n) c (1 / 2 - ε)) :
    (n : ℝ) / 2 - logb 2 (1 / ε) - 1 ≤ c := by
  have hL : 1 ≤ logb 2 (1 / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ hε0]
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rcases d_one_way_IP_sharp hε0 h with hc | hc
  · have : (n : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  · rcases le_or_gt ((n : ℝ) / 2 - logb 2 (1 / ε) - 1) 0 with h0 | h0
    · linarith
    · linarith

/-- **`prop:CC-lower-bounds` for `IP`** (`k = n - 1`): for `10 · 4^(q+1) + 1 < n` and
`0 ≤ ε ≤ 0.41` (routing) resp. `0 ≤ ε ≤ 0.3` (BB84) there is no `(ε, 3/4 · 2^(2n))`-perfect
`q`-qubit strategy. -/
theorem prop_CC_lower_bounds_IP {n q : ℕ} (hq : 10 * 4 ^ (q + 1) + 1 < n) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    (ε ≤ 41 / 100 → ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
      3 * 4 ^ n ≤ 4 * l → ¬ IsPerfectRoute S (IP n) ε l) ∧
    (ε ≤ 3 / 10 → ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
      3 * 4 ^ n ≤ 4 * l → ¬ IsPerfectBB84 S (IP n) ε l) :=
  prop_CC_lower_bounds_of_lt (d_parallel_IP n) (by omega) hε0

/-- **`thm:intro-IP-lower-bounds`, sharp budget.** For `10 · 4^(q+1) + 1 < n` (about
`q ≤ (1/2) log₂ n - 2.67`) and uniformly random `x, y`, every `q`-qubit strategy (any partition)
for `IP` has Bell-test routing success `≤ 1 - 0.41²/4`, and prepare-and-measure routing
(`\widetilde{PV}_route^{IP}`) and BB84 (`PV_meas^{IP}`) success `≤ 1 - 2 · 10⁻²`: attackers are
caught with probability at least `2 · 10⁻²`. -/
theorem thm_intro_IP_lower_bounds_sharp {n q : ℕ} (hq : 10 * 4 ^ (q + 1) + 1 < n)
    (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) :
    S.avgRouteSuccess (IP n) ≤ 1 - 1681 / 40000 ∧ S.avgRoutePMSuccess (IP n) ≤ 1 - 2 / 100 ∧
      S.avgBB84Success (IP n) ≤ 1 - 2 / 100 :=
  thm_comm_complex_of_lt (d_parallel_IP n) (by omega) p S

/-- **`thm:comm-complex` for `IP`** with `k = n - 1`: the budget `q ≤ (1/2) log₂(n - 1) - 3`
(`2^(2q+6) ≤ n - 1`). -/
theorem thm_comm_complex_IP {n q : ℕ} (hq : 2 ^ (2 * q + 6) ≤ n - 1)
    (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) :
    S.avgRouteSuccess (IP n) ≤ 1 - 1681 / 40000 ∧ S.avgRoutePMSuccess (IP n) ≤ 1 - 2 / 100 ∧
      S.avgBB84Success (IP n) ≤ 1 - 2 / 100 :=
  thm_comm_complex (d_parallel_IP n) hq p S

/-- The printed budget `q ≤ (1/2) log₂ n - 5` is `2^(2q+10) ≤ n`. -/
theorem two_pow_le_of_le_half_logb {n q : ℕ} (hn : 1 ≤ n)
    (hq : (q : ℝ) ≤ logb 2 n / 2 - 5) : 2 ^ (2 * q + 10) ≤ n := by
  have h : ((2 * q + 10 : ℕ) : ℝ) ≤ logb 2 n := by push_cast; linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast] at h
  exact_mod_cast h

/-- **`thm:intro-IP-lower-bounds`** as printed: for `n ≥ 10` and `q ≤ (1/2) log n - 5`, attackers
controlling `q` qubits each are caught during `\widetilde{PV}_route^{IP}` and `PV_meas^{IP}` with
probability at least `2 · 10⁻²` (and during the Bell-test version `PV_route^{IP,mod}` with
probability at least `0.41²/4`). (A natural `q` exists only for `n ≥ 2^10`.) -/
theorem thm_intro_IP_lower_bounds {n q : ℕ} (hn : 10 ≤ n) (hq : (q : ℝ) ≤ logb 2 n / 2 - 5)
    (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) :
    S.avgRouteSuccess (IP n) ≤ 1 - 1681 / 40000 ∧ S.avgRoutePMSuccess (IP n) ≤ 1 - 2 / 100 ∧
      S.avgBB84Success (IP n) ≤ 1 - 2 / 100 := by
  have h := two_pow_le_of_le_half_logb (by omega) hq
  have h16 : 2 ^ (2 * q + 10) = 16 * 2 ^ (2 * q + 6) := by
    rw [show 2 * q + 10 = (2 * q + 6) + 4 by ring, pow_add]
    ring
  have hpos : 0 < 2 ^ (2 * q + 6) := by positivity
  exact thm_comm_complex_IP (by omega) p S

/-- The Bell-test routing bound `1 - 0.41²/4` is below `0.96`. -/
theorem not_routeBeats_IP {n q : ℕ} (hq : 10 * 4 ^ (q + 1) + 1 < n) :
    ¬ RouteBeats q (IP n) (1 - 1 / 25) ∧ ¬ BB84Beats q (IP n) (1 - 1 / 50) := by
  constructor
  · rintro ⟨p, S, hS⟩
    have := (thm_intro_IP_lower_bounds_sharp hq p S).1
    linarith
  · rintro ⟨p, S, hS⟩
    have := (thm_intro_IP_lower_bounds_sharp hq p S).2.2
    linarith

/-- **Sequential repetition for `IP`** (closing remark of the concrete-functions section, with
`prop:repitition`, `cor:M2-repetitions`, `thm:second-main-result`): for `10 · 4^(q+1) + 1 < n`,
every `r`-round sequential attack (`q` qubits per laboratory at the start of each round) passes
all `r` rounds of the Bell-test routing protocol with probability `≤ 0.96^r`, and of the
prepare-and-measure routing and BB84 protocols with probability `≤ 0.98^r`. -/
theorem rem_IP_repetition {n q : ℕ} (hq : 10 * 4 ^ (q + 1) + 1 < n)
    (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) (r : ℕ) :
    (A.adaptiveLaw .bell (IP n)).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤ (96 / 100) ^ r ∧
      (A.adaptiveLaw .prepareMeasure (IP n)).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
        (98 / 100) ^ r ∧
      (A.adaptiveLaw .bb84 (IP n)).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤
        (98 / 100) ^ r :=
  ⟨A.prob_allAccept_le .bell _ (prop_repitition_round (not_routeBeats_IP hq).1 A) r,
    A.prob_allAccept_le .prepareMeasure _ (cor_M2_repetitions_round (not_routeBeats_IP hq).1 A) r,
    A.prob_allAccept_le .bb84 _ (thm_second_main_result_round (not_routeBeats_IP hq).2 A) r⟩

/-- **Noise robustness for `IP`, attackers** (closing remark, with `thm:noise-robustness`): for
`10 · 4^(q+1) + 1 < n`, every sequential attack and `0 ≤ η ≤ 10⁻²`, the noisy prepare-and-measure
routing and BB84 tests (strictly more than `0.996(1 - η) r` accepted rounds) are passed with
probability `≤ c'^r`, `c' = exp(-8 · 10⁻⁶)`. -/
theorem rem_IP_noise_robustness {n q : ℕ} (hq : 10 * 4 ^ (q + 1) + 1 < n)
    (A : SequentialWorkspaceAttack (Bits n) (Bits n) q) {η : ℝ} (hη : η ≤ 1 / 100) (r : ℕ) :
    (A.adaptiveLaw .prepareMeasure (IP n)).prob r (fun l => 996 / 1000 * (1 - η) * r <
        (AdaptiveLaw.countIn (fun o : Bits n × Bits n × Bool => o.2.2 = true) l : ℝ)) [] ≤
        exp (-(8 / 10 ^ 6)) ^ r ∧
      (A.adaptiveLaw .bb84 (IP n)).prob r (fun l => 996 / 1000 * (1 - η) * r <
        (AdaptiveLaw.countIn (fun o : Bits n × Bits n × Bool => o.2.2 = true) l : ℝ)) [] ≤
        exp (-(8 / 10 ^ 6)) ^ r :=
  ⟨noise_attack_le _ _ (cor_M2_repetitions_round (not_routeBeats_IP hq).1 A) hη r,
    noise_attack_le _ _ (thm_second_main_result_round (not_routeBeats_IP hq).2 A) hη r⟩

end NLQC.Papers.BluhmChristandlSpeelman
