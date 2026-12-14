module

public import NLQC.Core.Workspace.RandomWorkspaceCounting
public import NLQC.Core.Workspace.BB84WorkspaceGame

@[expose] public section

/-!
# Random-function routing: the net/score counting theorem
-/

namespace NLQC.Core

open Matrix NLQC Real
open scoped Kronecker ComplexOrder

namespace BoundedWorkspace

/-! ### Fixed register types -/

section Fixed

variable {X Y KA MA KB MB : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

/-- **Random-function routing bound for fixed register types.** For `δ > 0` and `η ≥ 0`, a
uniformly random `f` admits a strategy (any state, first-stage unitaries and decoders, chosen
after `f`) with average routing success `> 3/4 + 3δ + η` with probability at most
`min 1 (M exp(-2|X||Y|η²))`, `M` the net size. The instance `b = 3/4` of
`uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound`. -/
theorem uniformFunctionProb_exists_avgRouteSuccess_gt_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
          3 / 4 + 3 * δ + η < S.avgRouteSuccess f) ≤
      min 1 ((1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y *
          exp (-(2 * (Fintype.card X * Fintype.card Y) * η ^ 2))) :=
  uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound
    CloningGame.isTwoTargetGameBound_successTest_qubit (fun S f => S.routeSuccess f)
    (fun S f x y => S.routeSuccess_le_optSuccess f x y) hδ hη

end Fixed

/-! ### Budget `q` -/

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **The routing tail at a fixed partition** (value `3/4`). -/
theorem randomWorkspaceTail_routeBeatsAt {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) :
    RandomWorkspaceTail (fun s (f : X → Y → Bool) => RouteBeatsAt q p f s) n q (3 / 4) :=
  randomWorkspaceTail_of_isTwoTargetGameBound hX hY q p
    CloningGame.isTwoTargetGameBound_successTest_qubit (fun S f => S.routeSuccess f)
    (fun S f x y => S.routeSuccess_le_optSuccess f x y)

omit [DecidableEq X] [DecidableEq Y] in
/-- A strategy beating `s'` beats every `s ≤ s'`. -/
theorem routeBeatsAt_mono {q : ℕ} {p : BoundedWorkspacePartition q} {f : X → Y → Bool}
    {s s' : ℝ} (hs : s ≤ s') (h : RouteBeatsAt q p f s') : RouteBeatsAt q p f s := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hs.trans_lt hS⟩

/-- **Fixed partition.** For `|X| = |Y| = 2^n`, budget `q`, partition `p`, `δ > 0`,
`η ≥ 0`: `Pr_f[RouteBeatsAt q p f (3/4 + 3δ + η)] ≤ min 1 (exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
theorem uniformFunctionProb_randomRouteBeatsAt_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeatsAt q p f (3 / 4 + 3 * δ + η)) ≤
      min 1 (exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  randomWorkspaceTail_routeBeatsAt hX hY q p hδ hη

/-- **All partitions.** `Pr_f[RouteBeats q f (3/4 + 3δ + η)] ≤
min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`, `L(q) = (q + 1)²`. -/
theorem uniformFunctionProb_randomRouteBeats_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  RandomWorkspaceTail.exists_le (fun p => randomWorkspaceTail_routeBeatsAt hX hY q p) hδ hη

/-- **All partitions, explicit failure exponent.** If
`A(n, q, δ) + ln L(q) ≤ 2 · 2^(2n) η² - c`, then `Pr_f[RouteBeats q f (3/4 + 3δ + η)] ≤ exp(-c)`. -/
theorem uniformFunctionProb_randomRouteBeats_le_exp {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {δ η c : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hA : randomRouteExponent n q δ + Real.log (boundedWorkspacePartitionCount q) ≤
      2 * 2 ^ (2 * n) * η ^ 2 - c) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + 3 * δ + η)) ≤
      exp (-c) :=
  RandomWorkspaceTail.exists_le_exp (fun p => randomWorkspaceTail_routeBeatsAt hX hY q p) hδ hη hA

/-! ### The choice `δ = t/6`, `η = t/2` -/

theorem randomRoute_threshold (t : ℝ) : 3 / 4 + 3 * (t / 6) + t / 2 = 3 / 4 + t := by ring

theorem randomRoute_exponent_rewrite {n : ℕ} {t A : ℝ} :
    A - 2 * 2 ^ (2 * n) * (t / 2) ^ 2 = A - (2 : ℝ) ^ (2 * n) * t ^ 2 / 2 := by ring

/-- **Fixed partition, `δ = t/6`, `η = t/2`**: if `A(n, q, t/6) ≤ 2^(2n) t²/4`, then
`Pr_f[RouteBeatsAt q p f (3/4 + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRouteBeatsAt_le_of_exponent {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ)
    (p : BoundedWorkspacePartition q) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) ≤ (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeatsAt q p f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (randomWorkspaceTail_routeBeatsAt hX hY q p).le_of_exponent ht hA

/-- **All partitions, `δ = t/6`, `η = t/2`**: if `A(n, q, t/6) + ln L(q) ≤ 2^(2n) t²/4`, then
`Pr_f[RouteBeats q f (3/4 + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRouteBeats_le_of_exponent {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) + Real.log (boundedWorkspacePartitionCount q) ≤
      (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_exponent (fun p => randomWorkspaceTail_routeBeatsAt hX hY q p)
    ht hA

/-! ### Sufficient budget conditions -/

/-- **Fixed partition, natural-number budget condition.** For `n ≥ 1`, `t > 0`, `k` with
`24 ln(1 + 12/t)/t² ≤ 2^k` and `2q + k ≤ n`:
`Pr_f[RouteBeatsAt q p f (3/4 + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRouteBeatsAt_le_of_pow {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q k : ℕ}
    (p : BoundedWorkspacePartition q) {t : ℝ} (ht : 0 < t)
    (hk : 24 * Real.log (1 + 12 / t) / t ^ 2 ≤ 2 ^ k) (hq : 2 * q + k ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeatsAt q p f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (randomWorkspaceTail_routeBeatsAt hX hY q p).le_of_pow hn ht hk hq

/-- **Fixed partition, real budget condition**: for `n ≥ 1`, `t > 0` and
`q ≤ n/2 - (1/2) log₂(24 ln(1 + 12/t)/t²)`,
`Pr_f[RouteBeatsAt q p f (3/4 + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRouteBeatsAt_le_of_logb {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q : ℕ}
    (p : BoundedWorkspacePartition q) {t : ℝ} (ht : 0 < t)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (24 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeatsAt q p f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (randomWorkspaceTail_routeBeatsAt hX hY q p).le_of_logb hn ht hq

/-- **All partitions, natural-number budget condition.** For `n ≥ 1`, `0 < t ≤ 6`, `k` with
`32 ln(1 + 12/t)/t² ≤ 2^k` and `2q + k ≤ n`:
`Pr_f[some budget-q strategy, any partition, has average routing success > 3/4 + t]
≤ exp(-2^(2n) t²/4)`. The partition count `L(q)` is absorbed (`ln L(q) ≤ 4^q`). -/
theorem uniformFunctionProb_randomRouteBeats_le_of_pow {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q k : ℕ}
    {t : ℝ} (ht : 0 < t) (ht6 : t ≤ 6)
    (hk : 32 * Real.log (1 + 12 / t) / t ^ 2 ≤ 2 ^ k) (hq : 2 * q + k ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_pow (fun p => randomWorkspaceTail_routeBeatsAt hX hY q p) hn
    ht ht6 hk hq

/-- **All partitions, real budget condition**: for `n ≥ 1`, `0 < t ≤ 6` and
`q ≤ n/2 - (1/2) log₂(32 ln(1 + 12/t)/t²)`,
`Pr_f[RouteBeats q f (3/4 + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRouteBeats_le_of_logb {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q : ℕ} {t : ℝ}
    (ht : 0 < t) (ht6 : t ≤ 6)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (32 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_logb (fun p => randomWorkspaceTail_routeBeatsAt hX hY q p) hn
    ht ht6 hq

/-! ### Checked examples -/

/-- **Example, `t = 1/10`.** If `2q + 14 ≤ n` (i.e. `q ≤ n/2 - 7`), then for a uniformly random
`f` on `2^n × 2^n` inputs, the probability that some `q`-qubit strategy (any message partition,
state, first-stage unitaries and decoders) has average routing success `> 3/4 + 1/10` is at most
`exp(-2^(2n)/400)`. The check is `32 ln 121 / (1/10)² ≤ 3200 · 5 ≤ 2^14`. -/
theorem uniformFunctionProb_randomRouteBeats_example {n q : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 14 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + 1 / 10)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 400)) := by
  have hk : 32 * Real.log (1 + 12 / (1 / 10 : ℝ)) / (1 / 10 : ℝ) ^ 2 ≤ 2 ^ 14 := by
    have h121 : (1 : ℝ) + 12 / (1 / 10) = 121 := by norm_num
    rw [h121]
    have := log_one_hundred_twenty_one_le
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  have h := uniformFunctionProb_randomRouteBeats_le_of_pow hX hY (by omega) (by norm_num)
    (by norm_num) hk hq
  convert h using 3
  ring

/-- **Example in the BCS regime, `q ≤ n/2 - 5`.** If `2q + 10 ≤ n`, then the probability over a
uniformly random `f` that some `q`-qubit strategy (any partition, state, first stage and
decoders) has average routing success `> 3/4 + 21/100 = 0.96`, i.e. is caught with average
probability `< 0.04`, is at most `exp(-2^(2n)/25)`. Split `δ = 1/100`, `η = 9/50`, `ln 201 ≤ 6`;
the check (`RandomWorkspaceTail.exists_le_of_split`) is
`24/2^10 + 25/4^10 ≤ 2 (9/50)² - 1/25`. -/
theorem uniformFunctionProb_randomRouteBeats_example_n_div_two_sub_five {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + 21 / 100)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 25)) := by
  have hlam : Real.log (1 + 2 / (1 / 100 : ℝ)) ≤ 6 := by
    norm_num
    exact log_two_hundred_one_le
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_routeBeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => routeBeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 3 / 4 + 21 / 100) (η := 9 / 50) (γ := 1 / 25) (by norm_num) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

/-- **The BCS budget at success `0.96`, one more qubit for odd `n`.** If `2q + 9 ≤ n`
(`q ≤ n/2 - 9/2`), then `Pr_f[some q-qubit strategy has average routing success
> 3/4 + 21/100 = 0.96] ≤ exp(-2^(2n)/40)`. Split `δ = 1/200`, `η = 39/200`, `ln 401 ≤ 6`; the
check is `24/2^9 + 25/4^9 ≤ 2 (39/200)² - 1/40`. -/
theorem uniformFunctionProb_randomRouteBeats_example_two_mul_add_nine {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 9 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + 21 / 100)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 40)) := by
  have hlam : Real.log (1 + 2 / (1 / 200 : ℝ)) ≤ 6 := by
    norm_num
    exact log_four_hundred_one_le
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_routeBeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => routeBeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 3 / 4 + 21 / 100) (η := 39 / 200) (γ := 1 / 40) (by norm_num) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

/-- **Near the limiting value `3/4`** (Escolà-Farràs–Speelman `coro:1_round_routing` regime).
If `2q + 28 ≤ n` (`q ≤ n/2 - 14`), then `Pr_f[some q-qubit strategy has average routing success
> 3/4 + 11/25000 = 0.75044] ≤ exp(-2^(2n)/10⁷)`. Split `δ = 1/600000`, `η = 43/100000`,
`ln 1200001 ≤ 14`; the check is `56/2^28 + 57/4^28 ≤ 2 (43/100000)² - 1/10⁷`. -/
theorem uniformFunctionProb_randomRouteBeats_example_near_three_quarters {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 28 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (3 / 4 + 11 / 25000)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 10 ^ 7)) := by
  have hlam : Real.log (1 + 2 / (1 / 600000 : ℝ)) ≤ 14 := by
    norm_num
    exact log_one_million_two_hundred_thousand_one_le
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_routeBeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => routeBeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 3 / 4 + 11 / 25000) (η := 43 / 100000) (γ := 1 / 10 ^ 7) (by norm_num) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

/-! ### Mixed states and shared randomness on the same exceptional set -/

omit [DecidableEq X] [DecidableEq Y] in
/-- **Outside the exceptional set, mixed initial states are bounded too.** If no budget-`q`
strategy with partition `p` has average routing success `> s`, then neither does any such
strategy run on a mixed initial state of the same dimension. -/
theorem avgRouteSuccessOf_le_of_not_routeBeatsAt {q : ℕ} {p : BoundedWorkspacePartition q}
    {f : X → Y → Bool} {s : ℝ} (h : ¬ RouteBeatsAt q p f s)
    (S : BoundedWorkspaceStrategy.AtBudget X Y q p)
    {ρ : Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : S.avgRouteSuccessOf f ρ ≤ s := by
  refine S.avgRouteSuccessOf_le_of_pure f (fun ψ hψ => ?_) hρ htr
  by_contra hlt
  exact h ⟨S.withState ψ hψ, lt_of_not_ge hlt⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- **Outside the exceptional set, shared randomness does not help**: a convex combination of
budget-`q` strategies with partition `p` has average routing success `≤ s`. -/
theorem sum_mul_avgRouteSuccess_le_of_not_routeBeatsAt {q : ℕ}
    {p : BoundedWorkspacePartition q} {f : X → Y → Bool} {s : ℝ} (h : ¬ RouteBeatsAt q p f s)
    {ι : Type} [Fintype ι] (S : ι → BoundedWorkspaceStrategy.AtBudget X Y q p) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : ∑ i, w i * (S i).avgRouteSuccess f ≤ s :=
  BoundedWorkspaceStrategy.sum_mul_avgRouteSuccess_le S f hw hw1 fun i => by
    by_contra hlt
    exact h ⟨S i, lt_of_not_ge hlt⟩

/-- **Some budget-`q` strategy on a (possibly mixed) initial state, for some partition, has
average routing success `> s`.** -/
def RouteBeatsMixed (q : ℕ) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p,
    ∃ ρ : Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ s < S.avgRouteSuccessOf f ρ

omit [DecidableEq X] [DecidableEq Y] in
theorem routeBeats_of_routeBeatsMixed {q : ℕ} {f : X → Y → Bool} {s : ℝ}
    (h : RouteBeatsMixed q f s) : RouteBeats q f s := by
  obtain ⟨p, S, ρ, hρ, htr, hlt⟩ := h
  by_contra hn
  exact absurd (avgRouteSuccessOf_le_of_not_routeBeatsAt (fun h' => hn ⟨p, h'⟩) S hρ htr)
    (not_le.mpr hlt)

/-- **All partitions, mixed initial states.** Under `A(n, q, t/6) + ln L(q) ≤ 2^(2n) t²/4`, the
probability that some budget-`q` strategy on a mixed initial state has average routing success
`> 3/4 + t` is at most `exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRouteBeatsMixed_le_of_exponent {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) + Real.log (boundedWorkspacePartitionCount q) ≤
      (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeatsMixed q f (3 / 4 + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (uniformFunctionProb_mono fun _ => routeBeats_of_routeBeatsMixed).trans
    (uniformFunctionProb_randomRouteBeats_le_of_exponent hX hY q ht hA)

end BoundedWorkspace

end NLQC.Core
