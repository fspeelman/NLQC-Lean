module

public import NLQC.Papers.BluhmChristandlSpeelman.ClassicalRounding
public import NLQC.Core.Workspace.WorkspaceKeepAttack

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: prepare-and-measure routing and sequential repetition
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Math Real
open scoped ComplexOrder

/-! ### The conversion between the Bell test and the prepare-and-measure test -/

/-- **`prop:measurements-equivalent`.** For a state `σ` on the outputs and the reference (the
receiving output `b`): (1) if `M1` (the Bell projector) accepts with probability `≥ 1 - δ`, so
does `M2` (the prepare-and-measure test); (2) if `M2` accepts with probability `≥ 1 - δ`, then
`M1` accepts with probability `≥ 1 - 2δ`. -/
theorem prop_measurements_equivalent (b : Bool) {σ : Matrix TestIndex TestIndex ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) (δ : ℝ) :
    (1 - δ ≤ testScore (routeTest b) σ → 1 - δ ≤ testScore (routePMTest b) σ) ∧
    (1 - δ ≤ testScore (routePMTest b) σ → 1 - 2 * δ ≤ testScore (routeTest b) σ) := by
  have h1 := testScore_routeTest_le_routePMTest b hσ
  have h2 := testScore_routePMTest_le b hσ hσ1
  exact ⟨fun h => h.trans h1, fun h => by linarith⟩

/-- **`prop:protocols-equivalent`.** For every `q`-qubit strategy and `f`: if the attackers are
caught with probability `≥ p` in the Bell-test protocol `PV_route^f`, they are caught with
probability `≥ p/2` in the prepare-and-measure protocol `\widetilde{PV}_route^f`; conversely,
caught with probability `≥ p` in the prepare-and-measure protocol implies caught with probability
`≥ p` in the Bell-test protocol. -/
theorem prop_protocols_equivalent {n q : ℕ} {p : BoundedWorkspacePartition q}
    (S : QubitStrategy n q p) (f : Bits n → Bits n → Bool) (c : ℝ) :
    (c ≤ 1 - S.avgRouteSuccess f → c / 2 ≤ 1 - S.avgRoutePMSuccess f) ∧
    (c ≤ 1 - S.avgRoutePMSuccess f → c ≤ 1 - S.avgRouteSuccess f) := by
  have h1 := S.avgRouteSuccess_le_avgRoutePMSuccess f
  have h2 := S.avgRoutePMSuccess_le f
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-! ### The value of the prepare-and-measure routing test is `β`, not `3/4` -/

/-- **Random-function prepare-and-measure routing, explicit parameters**: `Pr_f[some q-qubit
strategy has average prepare-and-measure success > β + 3δ + η] ≤
min 1 ((q+1)² exp(4 · 4^q (2^n + 1) ln(1 + 2/δ) - 2 · 2^(2n) η²))`. -/
theorem random_routePM_le (n q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        RoutePMBeats q f (BB84Game.beta + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  uniformFunctionProb_randomRoutePMBeats_le (card_bits_eq_two_pow n) (card_bits_eq_two_pow n) q
    hδ hη

/-- **`β` is the limiting value of prepare-and-measure routing**: for `q ≥ 2`, every `f` and every
threshold `s < β`, the padded phase-covariant cloner attack (no pre-shared entanglement) has
average prepare-and-measure success `> s`. -/
theorem routePM_limit_value {n q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : s < BB84Game.beta) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RoutePMBeats q f s) = 1 :=
  uniformFunctionProb_routePMBeats_of_lt_beta hq hs

/-- `3/4 < β = (2 + √2)/4`. -/
theorem three_quarters_lt_beta : (3 / 4 : ℝ) < BB84Game.beta := by
  rw [BB84Game.beta_eq]
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **The Bell-test value `3/4` does not bound the prepare-and-measure protocol**: for `q ≥ 2`,
every `f` admits a `q`-qubit strategy with average prepare-and-measure routing success
`> 3/4` (indeed `= β ≈ 0.854`). -/
theorem routePM_beats_three_quarters {n q : ℕ} (hq : 2 ≤ q) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RoutePMBeats q f (3 / 4)) = 1 :=
  routePM_limit_value hq three_quarters_lt_beta

/-! ### Erratum: averaging over `f` and sequential repetition -/

theorem routeSuccess_nonneg {n q : ℕ} {p : BoundedWorkspacePartition q} (S : QubitStrategy n q p)
    (f : Bits n → Bits n → Bool) (x y : Bits n) : 0 ≤ S.routeSuccess f x y :=
  DecoderScore.effectScore_nonneg (isEffect_routeTest _).1
    (S.posSemidef_finalStateOf x y S.posSemidef_initialState)

theorem card_bits_fun (n : ℕ) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ) = 2 ^ (4 ^ n) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, card_bits_eq_two_pow]
  push_cast
  rw [← pow_mul, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- The constant function has probability `2^(-4^n)`. -/
theorem uniformFunctionProb_eq_const (n : ℕ) (f₀ : Bits n → Bits n → Bool) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => f = f₀) = ((2 : ℝ) ^ (4 ^ n))⁻¹ := by
  classical
  unfold uniformFunctionProb
  have hc : (Finset.univ.filter fun f : Bits n → Bits n → Bool => f = f₀).card = 1 :=
    Finset.card_eq_one.mpr ⟨f₀, Finset.ext fun f => by simp⟩
  rw [card_bits_fun, inv_eq_one_div]
  congr 1
  norm_cast
  convert hc

/-- **Counterexample to the averaged repetition statements** (`prop:repitition`,
`cor:M2-repetitions`, `thm:second-main-result`, `thm:noise-robustness` for attackers). For every
budget `q ≥ 1` there is a choice `σ(f)` of a `q`-qubit strategy for each `f` (the keep attack)
such that, running `σ(f)` independently in each of `r` sequential rounds, the pass probability
averaged over `f` is at least `2^(-4^n)` for every `r` (it is `1` for `f ≡ 0`); and
`0.96^(18 · 4^n) < 2^(-4^n)`. So "caught with probability at least `1 - 0.96^r`" fails for
`r = 18 · 4^n`: the bound holds only per function outside the exceptional set (or with an
additive `2^(-2^n)`). -/
theorem prop_repitition_counterexample {n q : ℕ} (hq : 1 ≤ q) :
    ∃ σ : (Bits n → Bits n → Bool) → Σ p : BoundedWorkspacePartition q, QubitStrategy n q p,
      (∀ r : ℕ, ((2 : ℝ) ^ (4 ^ n))⁻¹ ≤ (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ *
        ∑ f, ((σ f).2.avgRouteSuccess f) ^ r) ∧
      (96 / 100 : ℝ) ^ (18 * 4 ^ n) < ((2 : ℝ) ^ (4 ^ n))⁻¹ := by
  classical
  let S₀ := keepAtBudget (Bits n) (Bits n) hq
  refine ⟨fun _ => ⟨zeroPartition q, S₀⟩, fun r => ?_, ?_⟩
  · have hcard : (Fintype.card (Bits n → Bits n → Bool) : ℝ) = 2 ^ (4 ^ n) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, card_bits_eq_two_pow]
      push_cast
      rw [← pow_mul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [hcard]
    have hnn : ∀ f, 0 ≤ (S₀.avgRouteSuccess f) ^ r := fun f =>
      pow_nonneg (by
        unfold BoundedWorkspaceStrategy.avgRouteSuccess inputAverage
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
          Finset.sum_nonneg fun y _ => routeSuccess_nonneg S₀ f x y)) r
    have hone : (S₀.avgRouteSuccess (fun _ _ => false)) ^ r = 1 := by
      rw [avgRouteSuccess_keepAtBudget, one_pow]
    have hsum : (1 : ℝ) ≤ ∑ f, (S₀.avgRouteSuccess f) ^ r := by
      rw [← hone]
      exact Finset.single_le_sum (fun f _ => hnn f) (Finset.mem_univ _)
    exact mul_le_mul_of_nonneg_left hsum (by positivity) |>.trans_eq' (by ring)
  · rw [pow_mul, ← inv_pow]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by positivity)

end NLQC.Papers.BluhmChristandlSpeelman
