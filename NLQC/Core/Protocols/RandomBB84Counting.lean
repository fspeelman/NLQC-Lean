module

public import NLQC.Core.Workspace.RandomWorkspaceCounting
public import NLQC.Core.Workspace.BB84WorkspaceGame

@[expose] public section

/-!
# Random-function BB84: the net/score counting theorem
-/

namespace NLQC.Core

open Matrix NLQC Real DecoderScore
open scoped Kronecker ComplexOrder

/-! ### The pure pre-decoding state -/

namespace BB84Game

variable {X Y KA MA KB MB OA OB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [Fintype OA] [Fintype OB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [DecidableEq OA] [DecidableEq OB]

/-- **The post-exchange state of a pure initial state** is the pure pre-decoding state
`|φ⟩⟨φ|`, `φ = ((U_x ⊗ V_y) ⊗ 1)ψ` after the fixed exchange. -/
theorem postExchangeState_vecMulVec (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) :
    postExchangeState S x y (vecMulVec ψ (star ψ)) =
      vecMulVec (BoundedWorkspace.workspaceNetVec (S.encA x) (S.encB y) ψ)
        (star (BoundedWorkspace.workspaceNetVec (S.encA x) (S.encB y) ψ)) := by
  rw [postExchangeState, kronMap_id_right]
  exact BoundedWorkspace.amplify_exchange_vecMulVec _ _ _

end BB84Game

namespace BoundedWorkspaceStrategy

open BB84Game BoundedWorkspace

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

/-- **The decoders are optimized out (BB84)**: the BB84 success on `(x, y)` is at most the
decoder-optimized BB84 score in the basis `f x y` of the pure pre-decoding state. -/
theorem bb84Success_le_optScore_workspaceNetVec [Fintype X] [Fintype Y]
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool) (x : X)
    (y : Y) :
    S.bb84Success f x y ≤ optScore (channelTest (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) := by
  have h := bb84SuccessOf_le_optScore S f x y S.initialState
  rwa [initialState, postExchangeState_vecMulVec] at h

end BoundedWorkspaceStrategy

namespace BoundedWorkspace

open BB84Game

/-! ### Fixed register types -/

section Fixed

variable {X Y KA MA KB MB : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

/-- **Random-function BB84 bound for fixed register types.** For `δ > 0` and `η ≥ 0`, a
uniformly random `f` admits a strategy (any state, first-stage unitaries and decoders, chosen
after `f`) with average BB84 success `> β + 3δ + η` with probability at most
`min 1 (M exp(-2|X||Y|η²))`, `M` the net size. -/
theorem uniformFunctionProb_exists_avgBB84Success_gt_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
          beta + 3 * δ + η < S.avgBB84Success f) ≤
      min 1 ((1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y *
          exp (-(2 * (Fintype.card X * Fintype.card Y) * η ^ 2))) :=
  uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound isTwoTargetGameBound_channelTest
    (fun S f => S.bb84Success f) (fun S f x y => S.bb84Success_le_optScore_workspaceNetVec f x y)
    hδ hη

end Fixed

/-! ### Budget `q` -/

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **The BB84 tail at a fixed partition** (value `β`). -/
theorem randomWorkspaceTail_bb84BeatsAt {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) :
    RandomWorkspaceTail (fun s (f : X → Y → Bool) => BB84BeatsAt q p f s) n q beta :=
  randomWorkspaceTail_of_isTwoTargetGameBound hX hY q p isTwoTargetGameBound_channelTest
    (fun S f => S.bb84Success f) (fun S f x y => S.bb84Success_le_optScore_workspaceNetVec f x y)

omit [DecidableEq X] [DecidableEq Y] in
/-- A strategy beating `s'` beats every `s ≤ s'`. -/
theorem bb84BeatsAt_mono {q : ℕ} {p : BoundedWorkspacePartition q} {f : X → Y → Bool}
    {s s' : ℝ} (hs : s ≤ s') (h : BB84BeatsAt q p f s') : BB84BeatsAt q p f s := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hs.trans_lt hS⟩

/-- **BB84, fixed partition.** For `|X| = |Y| = 2^n`, budget `q`, partition `p`,
`δ > 0`, `η ≥ 0`:
`Pr_f[BB84BeatsAt q p f (β + 3δ + η)] ≤ min 1 (exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
theorem uniformFunctionProb_randomBB84BeatsAt_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84BeatsAt q p f (beta + 3 * δ + η)) ≤
      min 1 (exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  randomWorkspaceTail_bb84BeatsAt hX hY q p hδ hη

/-- **BB84, all partitions.** `Pr_f[BB84Beats q f (β + 3δ + η)] ≤
min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`, `L(q) = (q + 1)²`. -/
theorem uniformFunctionProb_randomBB84Beats_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (beta + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  RandomWorkspaceTail.exists_le (fun p => randomWorkspaceTail_bb84BeatsAt hX hY q p) hδ hη

/-- **All partitions, explicit failure exponent.** If
`A(n, q, δ) + ln L(q) ≤ 2 · 2^(2n) η² - c`, then `Pr_f[BB84Beats q f (β + 3δ + η)] ≤ exp(-c)`. -/
theorem uniformFunctionProb_randomBB84Beats_le_exp {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {δ η c : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hA : randomRouteExponent n q δ + Real.log (boundedWorkspacePartitionCount q) ≤
      2 * 2 ^ (2 * n) * η ^ 2 - c) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (beta + 3 * δ + η)) ≤
      exp (-c) :=
  RandomWorkspaceTail.exists_le_exp (fun p => randomWorkspaceTail_bb84BeatsAt hX hY q p) hδ hη hA

/-- **Fixed partition, `δ = t/6`, `η = t/2`**: if `A(n, q, t/6) ≤ 2^(2n) t²/4`, then
`Pr_f[BB84BeatsAt q p f (β + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84BeatsAt_le_of_exponent {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ)
    (p : BoundedWorkspacePartition q) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) ≤ (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84BeatsAt q p f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (randomWorkspaceTail_bb84BeatsAt hX hY q p).le_of_exponent ht hA

/-- **All partitions, `δ = t/6`, `η = t/2`**: if `A(n, q, t/6) + ln L(q) ≤ 2^(2n) t²/4`, then
`Pr_f[BB84Beats q f (β + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84Beats_le_of_exponent {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) + Real.log (boundedWorkspacePartitionCount q) ≤
      (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_exponent (fun p => randomWorkspaceTail_bb84BeatsAt hX hY q p)
    ht hA

/-- **Fixed partition, natural-number budget condition.** For `n ≥ 1`, `t > 0`, `k` with
`24 ln(1 + 12/t)/t² ≤ 2^k` and `2q + k ≤ n`:
`Pr_f[BB84BeatsAt q p f (β + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84BeatsAt_le_of_pow {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q k : ℕ}
    (p : BoundedWorkspacePartition q) {t : ℝ} (ht : 0 < t)
    (hk : 24 * Real.log (1 + 12 / t) / t ^ 2 ≤ 2 ^ k) (hq : 2 * q + k ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84BeatsAt q p f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (randomWorkspaceTail_bb84BeatsAt hX hY q p).le_of_pow hn ht hk hq

/-- **Fixed partition, real budget condition**: for `n ≥ 1`, `t > 0` and
`q ≤ n/2 - (1/2) log₂(24 ln(1 + 12/t)/t²)`,
`Pr_f[BB84BeatsAt q p f (β + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84BeatsAt_le_of_logb {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q : ℕ}
    (p : BoundedWorkspacePartition q) {t : ℝ} (ht : 0 < t)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (24 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84BeatsAt q p f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (randomWorkspaceTail_bb84BeatsAt hX hY q p).le_of_logb hn ht hq

/-- **All partitions, natural-number budget condition.** For `n ≥ 1`, `0 < t ≤ 6`, `k` with
`32 ln(1 + 12/t)/t² ≤ 2^k` and `2q + k ≤ n`:
`Pr_f[some budget-q strategy, any partition, has average BB84 success > β + t]
≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84Beats_le_of_pow {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q k : ℕ}
    {t : ℝ} (ht : 0 < t) (ht6 : t ≤ 6)
    (hk : 32 * Real.log (1 + 12 / t) / t ^ 2 ≤ 2 ^ k) (hq : 2 * q + k ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_pow (fun p => randomWorkspaceTail_bb84BeatsAt hX hY q p) hn
    ht ht6 hk hq

/-- **All partitions, real budget condition**: for `n ≥ 1`, `0 < t ≤ 6` and
`q ≤ n/2 - (1/2) log₂(32 ln(1 + 12/t)/t²)`,
`Pr_f[BB84Beats q f (β + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84Beats_le_of_logb {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q : ℕ} {t : ℝ}
    (ht : 0 < t) (ht6 : t ≤ 6)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (32 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_logb (fun p => randomWorkspaceTail_bb84BeatsAt hX hY q p) hn
    ht ht6 hq

/-! ### Checked examples -/

/-- `β ≤ 0.853555`, from `√2 ≤ 1.41422`. -/
theorem beta_le_853555 : beta ≤ 853555 / 1000000 := by
  have h : Real.sqrt 2 ≤ 141422 / 100000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [beta_eq]
  linarith

/-- **Example, `t = 1/10`.** If `2q + 14 ≤ n`, the probability over a uniformly random `f` that
some `q`-qubit strategy (any partition, state, first stage and decoders) has average BB84 success
`> β + 1/10` is at most `exp(-2^(2n)/400)`. -/
theorem uniformFunctionProb_randomBB84Beats_example {n q : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 14 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (beta + 1 / 10)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 400)) := by
  have hk : 32 * Real.log (1 + 12 / (1 / 10 : ℝ)) / (1 / 10 : ℝ) ^ 2 ≤ 2 ^ 14 := by
    have h121 : (1 : ℝ) + 12 / (1 / 10) = 121 := by norm_num
    rw [h121]
    have := log_one_hundred_twenty_one_le
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith
  have h := uniformFunctionProb_randomBB84Beats_le_of_pow hX hY (by omega) (by norm_num)
    (by norm_num) hk hq
  exact h.trans_eq (by congr 1; ring)

/-- **The BCS regime, `q ≤ n/2 - 5`.** If `2q + 10 ≤ n`, then except with probability
`≤ exp(-2^(2n)/1000)` over `f`, no `q`-qubit strategy (any partition) has average BB84 success
`> 0.98`, i.e. every one is caught with average probability `≥ 2 · 10⁻²`. Split `δ = 1/200`,
`η = 111/1000`, `ln 401 ≤ 6`, `β ≤ 0.854`; the check is `24/2^10 + 25/4^10 ≤ 2 (111/1000)² -
1/1000`. -/
theorem uniformFunctionProb_randomBB84Beats_example_n_div_two_sub_five {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (98 / 100)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 1000)) := by
  have hlam : Real.log (1 + 2 / (1 / 200 : ℝ)) ≤ 6 := by
    norm_num
    exact log_four_hundred_one_le
  have hb := beta_le_853555
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_bb84BeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => bb84BeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 98 / 100) (η := 111 / 1000) (γ := 1 / 1000) (by linarith) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

/-- **Near the limiting value `β`** (Escolà-Farràs–Speelman `coro:1_round` regime). If
`2q + 28 ≤ n` (`q ≤ n/2 - 14`), then `Pr_f[some q-qubit strategy has average BB84 success
> 0.85391] ≤ exp(-2^(2n)/(5 · 10⁷))`. Split `δ = 1/600000`, `η = 35/100000`, `ln 1200001 ≤ 14`,
`β ≤ 0.853555`; the check is `56/2^28 + 57/4^28 ≤ 2 (35/100000)² - 1/(5 · 10⁷)`. -/
theorem uniformFunctionProb_randomBB84Beats_example_near_beta {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 28 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f (85391 / 100000)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / (5 * 10 ^ 7))) := by
  have hlam : Real.log (1 + 2 / (1 / 600000 : ℝ)) ≤ 14 := by
    norm_num
    exact log_one_million_two_hundred_thousand_one_le
  have hb := beta_le_853555
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_bb84BeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => bb84BeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 85391 / 100000) (η := 35 / 100000) (γ := 1 / (5 * 10 ^ 7)) (by linarith) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

/-! ### Mixed states and shared randomness on the same exceptional set -/

omit [DecidableEq X] [DecidableEq Y] in
/-- **Outside the exceptional set, mixed initial states are bounded too.** If no budget-`q`
strategy with partition `p` has average BB84 success `> s`, then neither does any such strategy
run on a mixed initial state of the same dimension. -/
theorem avgBB84SuccessOf_le_of_not_bb84BeatsAt {q : ℕ} {p : BoundedWorkspacePartition q}
    {f : X → Y → Bool} {s : ℝ} (h : ¬ BB84BeatsAt q p f s)
    (S : BoundedWorkspaceStrategy.AtBudget X Y q p)
    {ρ : Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : S.avgBB84SuccessOf f ρ ≤ s := by
  refine S.avgBB84SuccessOf_le_of_pure f (fun ψ hψ => ?_) hρ htr
  by_contra hlt
  exact h ⟨S.withState ψ hψ, lt_of_not_ge hlt⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- **Outside the exceptional set, shared randomness does not help**: a convex combination of
budget-`q` strategies with partition `p` has average BB84 success `≤ s`. -/
theorem sum_mul_avgBB84Success_le_of_not_bb84BeatsAt {q : ℕ}
    {p : BoundedWorkspacePartition q} {f : X → Y → Bool} {s : ℝ} (h : ¬ BB84BeatsAt q p f s)
    {ι : Type} [Fintype ι] (S : ι → BoundedWorkspaceStrategy.AtBudget X Y q p) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : ∑ i, w i * (S i).avgBB84Success f ≤ s :=
  BoundedWorkspaceStrategy.sum_mul_avgBB84Success_le S f hw hw1 fun i => by
    by_contra hlt
    exact h ⟨S i, lt_of_not_ge hlt⟩

/-- **Some budget-`q` strategy on a (possibly mixed) initial state, for some partition, has
average BB84 success `> s`.** -/
def BB84BeatsMixed (q : ℕ) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p,
    ∃ ρ : Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ s < S.avgBB84SuccessOf f ρ

omit [DecidableEq X] [DecidableEq Y] in
theorem bb84Beats_of_bb84BeatsMixed {q : ℕ} {f : X → Y → Bool} {s : ℝ}
    (h : BB84BeatsMixed q f s) : BB84Beats q f s := by
  obtain ⟨p, S, ρ, hρ, htr, hlt⟩ := h
  by_contra hn
  exact absurd (avgBB84SuccessOf_le_of_not_bb84BeatsAt (fun h' => hn ⟨p, h'⟩) S hρ htr)
    (not_le.mpr hlt)

/-- **All partitions, mixed initial states.** Under `A(n, q, t/6) + ln L(q) ≤ 2^(2n) t²/4`, the
probability that some budget-`q` strategy on a mixed initial state has average BB84 success
`> β + t` is at most `exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomBB84BeatsMixed_le_of_exponent {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) + Real.log (boundedWorkspacePartitionCount q) ≤
      (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84BeatsMixed q f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  (uniformFunctionProb_mono fun _ => bb84Beats_of_bb84BeatsMixed).trans
    (uniformFunctionProb_randomBB84Beats_le_of_exponent hX hY q ht hA)

end BoundedWorkspace

end NLQC.Core
