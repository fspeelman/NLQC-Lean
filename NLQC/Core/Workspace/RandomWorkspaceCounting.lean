module

public import NLQC.Core.Workspace.WorkspaceNet
public import NLQC.Math.FiniteScoreCounting
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Random functions against bounded workspaces: the counting theorem for any two-target game
-/

namespace NLQC.Core

open Matrix NLQC Real DecoderScore
open scoped Kronecker ComplexOrder

namespace BoundedWorkspace

/-! ### Probabilities over random functions -/

section Prob

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem uniformFunctionProb_nonneg (E : (X → Y → Bool) → Prop) : 0 ≤ uniformFunctionProb E := by
  unfold uniformFunctionProb
  positivity

theorem uniformFunctionProb_le_one (E : (X → Y → Bool) → Prop) : uniformFunctionProb E ≤ 1 := by
  classical
  unfold uniformFunctionProb
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast Finset.card_le_univ _

theorem uniformFunctionProb_mono {E E' : (X → Y → Bool) → Prop} (h : ∀ f, E f → E' f) :
    uniformFunctionProb E ≤ uniformFunctionProb E' := by
  classical
  unfold uniformFunctionProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun f hf => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact h f hf

/-- **Curried and uncurried truth tables.** If every `f` in `E` has its uncurried table in `P`,
then `Pr_f[E] ≤ #{g : X × Y → Bool | P g} / |X × Y → Bool|`. -/
theorem uniformFunctionProb_le_of_uncurry {E : (X → Y → Bool) → Prop}
    {P : (X × Y → Bool) → Prop} [DecidablePred P] (h : ∀ f, E f → P (Function.uncurry f)) :
    uniformFunctionProb E ≤
      ((Finset.univ.filter P).card : ℝ) / Fintype.card (X × Y → Bool) := by
  classical
  unfold uniformFunctionProb
  rw [Fintype.card_congr (Equiv.curry X Y Bool).symm]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn Function.uncurry ?_ ?_)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    exact h f hf
  · intro f _ g _ hfg
    exact (Equiv.curry X Y Bool).symm.injective hfg

end Prob

/-! ### Fixed register types, any two-target game -/

section Fixed

variable {X Y KA MA KB MB : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

/-- **Random-function bound for fixed register types and any two-target game.** Let `s` be a
two-target game on the pre-decoding register with bound `b`, and let the success `v S f x y` of
every strategy be at most the optimized score `s_{f x y}` of its pure pre-decoding state. For
`δ > 0` and `η ≥ 0`, a uniformly random `f` admits a strategy (chosen after `f`) with average
success `> b + 3δ + η` with probability at most `min 1 (M exp(-2|X||Y|η²))`, `M` the net
size. -/
theorem uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound {D : Type}
    {s : Bool → D → Matrix (((KA × MB) × (KB × MA)) × Fin 2) (((KA × MB) × (KB × MA)) × Fin 2) ℂ →
      ℝ} {b : ℝ} (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2) → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
          b + 3 * δ + η < inputAverage (v S f)) ≤
      min 1 ((1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y *
          exp (-(2 * (Fintype.card X * Fintype.card Y) * η ^ 2))) := by
  classical
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_workspaceNet_avg_le_gameScore (X := X) (Y := Y)
    (KA := KA) (MA := MA) (KB := KB) (MB := MB) hs hδ
  have h := NLQC.Math.scoreCount_prob_exists_avg_ge_le_of_card_le C (workspaceNetGameScore s)
    (fun c hc i x => (workspaceNetGameScore_mem_Icc hs (hcen c hc) i x).1)
    (fun c hc i x => (workspaceNetGameScore_mem_Icc hs (hcen c hc) i x).2)
    (fun c hc i => workspaceNetGameScore_mean_le hs (hcen c hc) i) hη hcard
  have hN : ((Fintype.card (X × Y) : ℕ) : ℝ) = (Fintype.card X : ℝ) * Fintype.card Y := by
    rw [Fintype.card_prod]
    push_cast
    ring
  rw [hN] at h
  refine (uniformFunctionProb_le_of_uncurry fun f hf => ?_).trans h
  obtain ⟨S, hS⟩ := hf
  obtain ⟨c, hc, hle⟩ := hnet S f (v S f) (hv S f)
  refine ⟨c, hc, ?_⟩
  rw [hN] at hle
  change b + η ≤ (∑ i : X × Y, workspaceNetGameScore s c i (f i.1 i.2)) /
    ((Fintype.card X : ℝ) * Fintype.card Y)
  linarith

end Fixed

/-! ### Budget `q`: the exponent `A(n, q, δ)` -/

/-- **The net exponent** `A(n, q, δ) = 4 · 4^q · (2^n + 1) · ln(1 + 2/δ)`: the logarithm of
`|N_state| |N_A|^(2^n) |N_B|^(2^n)` for `d = 2^q` (the same for every game). -/
noncomputable def randomRouteExponent (n q : ℕ) (δ : ℝ) : ℝ :=
  4 * 4 ^ q * (2 ^ n + 1) * Real.log (1 + 2 / δ)

theorem randomRouteNetCount_eq_exp {n q : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (1 + 2 / δ) ^ (2 * (2 ^ q * 2 ^ q * 2)) * ((1 + 2 / δ) ^ (2 * (2 ^ q) ^ 2)) ^ (2 ^ n) *
        ((1 + 2 / δ) ^ (2 * (2 ^ q) ^ 2)) ^ (2 ^ n) =
      exp (randomRouteExponent n q δ) := by
  have hr : 0 < 1 + 2 / δ := by positivity
  have h4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← Real.exp_log hr, ← Real.exp_nat_mul,
    randomRouteExponent, h4]
  congr 1
  push_cast
  ring

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The net size at every partition**: for `|X| = |Y| = 2^n` and budget `q`, the bound of the
fixed-type theorem is `exp(A(n, q, δ) - 2 · 2^(2n) η²)`. -/
theorem randomWorkspaceNetCount_atBudget_eq_exp {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {δ : ℝ} (hδ : 0 < δ)
    (η : ℝ) :
    (1 + 2 / δ) ^ (2 * Fintype.card (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
        (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2)) *
      ((1 + 2 / δ) ^ (2 * Fintype.card (Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ^ 2)) ^
        Fintype.card X *
      ((1 + 2 / δ) ^ (2 * Fintype.card (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ))) ^ 2)) ^
        Fintype.card Y *
      exp (-(2 * (Fintype.card X * Fintype.card Y) * η ^ 2)) =
    exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2) := by
  rw [Fintype.card_prod (((Fin _ × Fin _) × (Fin _ × Fin _))), Fintype.card_prod (Fin _ × Fin _),
    card_boundedWorkspaceA_atBudget, card_boundedWorkspaceB_atBudget, Fintype.card_fin,
    hX, hY, randomRouteNetCount_eq_exp hδ, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-! ### Random-function tails at budget `q` -/

/-- **A random-function tail at budget `q` with game value `b`**: for all `δ > 0`, `η ≥ 0`, the
event `E (b + 3δ + η)` (typically: some attack has average success `> b + 3δ + η`) has
probability at most `min 1 (exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
def RandomWorkspaceTail (E : ℝ → (X → Y → Bool) → Prop) (n q : ℕ) (b : ℝ) : Prop :=
  ∀ ⦃δ η : ℝ⦄, 0 < δ → 0 ≤ η →
    uniformFunctionProb (E (b + 3 * δ + η)) ≤
      min 1 (exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2))

/-- **Fixed partition, any two-target game.** For `|X| = |Y| = 2^n`, budget `q` and
partition `p`: if the success `v` of every strategy is dominated by the optimized scores of a
two-target game with bound `b`, the events "some strategy has average success `> s`" form a
random-function tail with value `b`. -/
theorem randomWorkspaceTail_of_isTwoTargetGameBound {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {D : Type}
    {s : Bool → D → Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2) ℂ → ℝ} {b : ℝ}
    (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy.AtBudget X Y q p → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state)))) :
    RandomWorkspaceTail (fun t (f : X → Y → Bool) =>
      ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p, t < inputAverage (v S f)) n q b :=
  fun _ _ hδ hη => by
    have h := uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound (X := X) (Y := Y) hs v
      hv hδ hη
    rwa [randomWorkspaceNetCount_atBudget_eq_exp hX hY q p hδ] at h

namespace RandomWorkspaceTail

variable {n q : ℕ} {b : ℝ}

theorem threshold_split (b t : ℝ) : b + 3 * (t / 6) + t / 2 = b + t := by ring

theorem exponent_split {n : ℕ} {t A : ℝ} :
    A - 2 * 2 ^ (2 * n) * (t / 2) ^ 2 = A - (2 : ℝ) ^ (2 * n) * t ^ 2 / 2 := by ring

/-- **Fixed partition, `δ = t/6`, `η = t/2`**: if `A(n, q, t/6) ≤ 2^(2n) t²/4`, the event at
`b + t` has probability `≤ exp(-2^(2n) t²/4)`. -/
theorem le_of_exponent {E : ℝ → (X → Y → Bool) → Prop} (h : RandomWorkspaceTail E n q b)
    {t : ℝ} (ht : 0 < t) (hA : randomRouteExponent n q (t / 6) ≤ (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (E (b + t)) ≤ exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) := by
  have h' := h (δ := t / 6) (η := t / 2) (by positivity) (by positivity)
  rw [threshold_split, exponent_split] at h'
  refine h'.trans ((min_le_right _ _).trans (exp_le_exp.mpr ?_))
  linarith

/-- **All partitions.** If every partition has a tail with value `b`, then
`Pr_f[∃ p, E p (b + 3δ + η)] ≤ min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`,
`L(q) = (q + 1)²`. -/
theorem exists_le {E : BoundedWorkspacePartition q → ℝ → (X → Y → Bool) → Prop}
    (h : ∀ p, RandomWorkspaceTail (E p) n q b) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f => ∃ p, E p (b + 3 * δ + η) f) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) := by
  refine le_min (uniformFunctionProb_le_one _) ((uniformFunctionProb_exists_le _).trans ?_)
  refine (Finset.sum_le_sum fun p _ => (h p hδ hη).trans (min_le_right _ _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

theorem boundedWorkspacePartitionCount_pos (q : ℕ) :
    (0 : ℝ) < boundedWorkspacePartitionCount q := by
  unfold boundedWorkspacePartitionCount
  positivity

/-- **All partitions, explicit failure exponent.** If
`A(n, q, δ) + ln L(q) ≤ 2 · 2^(2n) η² - c`, then `Pr_f[∃ p, E p (b + 3δ + η)] ≤ exp(-c)`. -/
theorem exists_le_exp {E : BoundedWorkspacePartition q → ℝ → (X → Y → Bool) → Prop}
    (h : ∀ p, RandomWorkspaceTail (E p) n q b) {δ η c : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hA : randomRouteExponent n q δ + Real.log (boundedWorkspacePartitionCount q) ≤
      2 * 2 ^ (2 * n) * η ^ 2 - c) :
    uniformFunctionProb (fun f => ∃ p, E p (b + 3 * δ + η) f) ≤ exp (-c) := by
  refine (exists_le h hδ hη).trans ((min_le_right _ _).trans ?_)
  rw [← Real.exp_log (boundedWorkspacePartitionCount_pos q), ← Real.exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- **All partitions, `δ = t/6`, `η = t/2`**: if `A(n, q, t/6) + ln L(q) ≤ 2^(2n) t²/4`, then
`Pr_f[∃ p, E p (b + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem exists_le_of_exponent {E : BoundedWorkspacePartition q → ℝ → (X → Y → Bool) → Prop}
    (h : ∀ p, RandomWorkspaceTail (E p) n q b) {t : ℝ} (ht : 0 < t)
    (hA : randomRouteExponent n q (t / 6) + Real.log (boundedWorkspacePartitionCount q) ≤
      (2 : ℝ) ^ (2 * n) * t ^ 2 / 4) :
    uniformFunctionProb (fun f => ∃ p, E p (b + t) f) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) := by
  have h' := exists_le_exp h (δ := t / 6) (η := t / 2) (c := (2 : ℝ) ^ (2 * n) * t ^ 2 / 4)
    (by positivity) (by positivity) (by nlinarith)
  rwa [threshold_split] at h'

end RandomWorkspaceTail

/-! ### Sufficient budget conditions -/

/-- `ln(1 + 12/t) ≥ 1` for `0 < t ≤ 6`. -/
theorem one_le_log_one_add_twelve_div {t : ℝ} (ht : 0 < t) (ht6 : t ≤ 6) :
    1 ≤ Real.log (1 + 12 / t) := by
  have h2 : 2 ≤ 12 / t := by rw [le_div_iff₀ ht]; linarith
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]

/-- `ln L(q) = 2 ln(q + 1) ≤ 4^q`. -/
theorem log_boundedWorkspacePartitionCount_le (q : ℕ) :
    Real.log (boundedWorkspacePartitionCount q) ≤ 4 ^ q := by
  unfold boundedWorkspacePartitionCount
  push_cast
  rw [Real.log_pow]
  have hq1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by positivity)
  have h2q : (2 * q : ℝ) ≤ 4 ^ q := by
    have : 2 * q < 2 ^ (2 * q) := Nat.lt_two_pow_self
    rw [pow_mul] at this
    exact_mod_cast this.le
  push_cast
  linarith

/-- **Arithmetic core (fixed partition).** If `n ≥ 1` and
`4^q · 24 ln(1 + 12/t)/t² ≤ 2^n`, then `A(n, q, t/6) ≤ 2^(2n) t²/4`. -/
theorem randomRouteExponent_le_of_four_pow_mul_le {n q : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (h : (4 : ℝ) ^ q * (24 * Real.log (1 + 12 / t) / t ^ 2) ≤ 2 ^ n) :
    randomRouteExponent n q (t / 6) ≤ (2 : ℝ) ^ (2 * n) * t ^ 2 / 4 := by
  have h12 : 2 / (t / 6) = 12 / t := by field_simp; norm_num
  have h12t : 0 < 12 / t := by positivity
  have hL : 0 ≤ Real.log (1 + 12 / t) := Real.log_nonneg (by linarith)
  have hP : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hQ : (0 : ℝ) < 4 ^ q := by positivity
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  have h' : (4 : ℝ) ^ q * (24 * Real.log (1 + 12 / t)) ≤ 2 ^ n * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right h ht2.le
    rwa [mul_assoc, div_mul_cancel₀ _ ht2.ne'] at this
  have h2n : (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  rw [randomRouteExponent, h12, h2n]
  set L := Real.log (1 + 12 / t)
  set P : ℝ := 2 ^ n
  set Q : ℝ := 4 ^ q
  -- `16 Q (P + 1) L ≤ 24 Q P L ≤ P · P t²`
  have h1 : 16 * Q * (P + 1) * L ≤ 24 * Q * P * L := by
    have : 16 * (P + 1) ≤ 24 * P := by linarith
    have hQL : 0 ≤ Q * L := mul_nonneg hQ.le hL
    nlinarith
  have h2 : 24 * Q * P * L ≤ P * P * t ^ 2 := by
    have hP0 : 0 ≤ P := by linarith
    nlinarith
  nlinarith

/-- **Arithmetic core (all partitions).** If `n ≥ 1`, `0 < t ≤ 6` and
`4^q · 32 ln(1 + 12/t)/t² ≤ 2^n`, then `A(n, q, t/6) + ln L(q) ≤ 2^(2n) t²/4`. -/
theorem randomRouteExponent_add_log_le_of_four_pow_mul_le {n q : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 < t) (ht6 : t ≤ 6)
    (h : (4 : ℝ) ^ q * (32 * Real.log (1 + 12 / t) / t ^ 2) ≤ 2 ^ n) :
    randomRouteExponent n q (t / 6) + Real.log (boundedWorkspacePartitionCount q) ≤
      (2 : ℝ) ^ (2 * n) * t ^ 2 / 4 := by
  have h12 : 2 / (t / 6) = 12 / t := by field_simp; norm_num
  have hL1 := one_le_log_one_add_twelve_div ht ht6
  have hP : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hQ : (0 : ℝ) < 4 ^ q := by positivity
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  have h' : (4 : ℝ) ^ q * (32 * Real.log (1 + 12 / t)) ≤ 2 ^ n * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right h ht2.le
    rwa [mul_assoc, div_mul_cancel₀ _ ht2.ne'] at this
  have hlogL := log_boundedWorkspacePartitionCount_le q
  have h2n : (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  rw [randomRouteExponent, h12, h2n]
  set L := Real.log (1 + 12 / t)
  set P : ℝ := 2 ^ n
  set Q : ℝ := 4 ^ q
  -- `16 Q (P + 1) L + 4 Q ≤ 16 Q (P + 1) L + 4 Q L ≤ 32 Q P L ≤ P · P t²`
  have h1 : 16 * Q * (P + 1) * L + 4 * Q ≤ 32 * Q * P * L := by
    have hQL : Q ≤ Q * L := by nlinarith
    have : 16 * (P + 1) + 4 ≤ 32 * P := by linarith
    have hQL0 : 0 ≤ Q * L := by nlinarith
    nlinarith
  have h2 : 32 * Q * P * L ≤ P * P * t ^ 2 := by
    have hP0 : 0 ≤ P := by linarith
    nlinarith
  nlinarith

/-- **Natural-number rounding.** If `c ln(1 + 12/t)/t² ≤ 2^k` and `2q + k ≤ n`, then
`4^q · c ln(1 + 12/t)/t² ≤ 2^n`. -/
theorem four_pow_mul_le_of_pow {n q k : ℕ} {K : ℝ} (hk : K ≤ 2 ^ k) (hq : 2 * q + k ≤ n) :
    (4 : ℝ) ^ q * K ≤ 2 ^ n := by
  calc (4 : ℝ) ^ q * K ≤ 4 ^ q * 2 ^ k := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 2 ^ (2 * q + k) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hq

/-- **Real rounding.** If `K > 0` and `q ≤ n/2 - (1/2) log₂ K`, then `4^q K ≤ 2^n`. -/
theorem four_pow_mul_le_of_le_logb {n q : ℕ} {K : ℝ} (hK : 0 < K)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 K) : (4 : ℝ) ^ q * K ≤ 2 ^ n := by
  have hlog : Real.logb 2 K ≤ (n : ℝ) - 2 * q := by linarith
  rw [Real.logb_le_iff_le_rpow (by norm_num) hK, Real.rpow_sub (by norm_num),
    Real.rpow_natCast, show (2 : ℝ) * q = ((2 * q : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, le_div_iff₀ (by positivity), pow_mul] at hlog
  norm_num at hlog
  linarith

/-- **Arithmetic core for any split.** If `2q + k ≤ n`, `ln(1 + 2/δ) ≤ λ` and
`4λ/2^k + (4λ + 1)/4^k ≤ 2η² - γ`, then
`A(n, q, δ) + ln L(q) ≤ 2 · 2^(2n) η² - γ 2^(2n)`. Proof: `4^q ≤ 2^n/2^k`, `2^k ≤ 2^n` and
`ln L(q) ≤ 4^q`. -/
theorem randomRouteExponent_add_log_le_of_split {n q k : ℕ} (hq : 2 * q + k ≤ n) {δ lam η γ : ℝ}
    (hδ : 0 < δ) (hlam : Real.log (1 + 2 / δ) ≤ lam)
    (h : 4 * lam / 2 ^ k + (4 * lam + 1) / 4 ^ k ≤ 2 * η ^ 2 - γ) :
    randomRouteExponent n q δ + Real.log (boundedWorkspacePartitionCount q) ≤
      2 * 2 ^ (2 * n) * η ^ 2 - γ * 2 ^ (2 * n) := by
  have h2δ : 0 < 2 / δ := by positivity
  have hl0 : 0 ≤ Real.log (1 + 2 / δ) := Real.log_nonneg (by linarith)
  have hlam0 : 0 ≤ lam := hl0.trans hlam
  have hlogL := log_boundedWorkspacePartitionCount_le q
  have hQK : (4 : ℝ) ^ q * 2 ^ k ≤ 2 ^ n := four_pow_mul_le_of_pow le_rfl hq
  have hK : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n : (2 : ℝ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  have h4k : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [randomRouteExponent, h2n]
  rw [h4k] at h
  set P : ℝ := 2 ^ n
  set Q : ℝ := 4 ^ q
  set K : ℝ := 2 ^ k
  have hK0 : 0 < K := by positivity
  have hQ0 : 0 < Q := by positivity
  -- `4 Q (P + 1) ln + ln L ≤ Q (4λ P + 4λ + 1) ≤ (P/K)(4λ P + 4λ + 1) ≤ P² (4λ/K + (4λ+1)/K²)`
  have h1 : 4 * Q * (P + 1) * Real.log (1 + 2 / δ) + Real.log (boundedWorkspacePartitionCount q)
      ≤ Q * (4 * lam * P + 4 * lam + 1) := by
    have : 0 ≤ 4 * Q * (P + 1) := by positivity
    nlinarith
  have h2 : Q * (4 * lam * P + 4 * lam + 1) * K ≤ P * (4 * lam * P + 4 * lam + 1) := by
    have : 0 ≤ 4 * lam * P + 4 * lam + 1 := by positivity
    nlinarith
  have h3 : P * (4 * lam * P + 4 * lam + 1) ≤
      P * P * K * (4 * lam / K + (4 * lam + 1) / (K * K)) := by
    have e : P * P * K * (4 * lam / K + (4 * lam + 1) / (K * K)) =
        4 * lam * P * P + P * P * (4 * lam + 1) / K := by
      field_simp
    rw [e]
    have hPK : P ≤ P * P / K := by
      rw [le_div_iff₀ hK0]
      have hP0 : 0 ≤ P := by positivity
      nlinarith
    have : P * (4 * lam + 1) ≤ P * P * (4 * lam + 1) / K := by
      rw [mul_comm P (4 * lam + 1), mul_comm (P * P) (4 * lam + 1), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hPK (by positivity)
    nlinarith
  have h4 : P * P * K * (4 * lam / K + (4 * lam + 1) / (K * K)) ≤
      P * P * K * (2 * η ^ 2 - γ) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : Q * (4 * lam * P + 4 * lam + 1) * K ≤ P * P * K * (2 * η ^ 2 - γ) := by linarith
  have h6 : Q * (4 * lam * P + 4 * lam + 1) ≤ P * P * (2 * η ^ 2 - γ) := by
    have := h5
    rw [show P * P * K * (2 * η ^ 2 - γ) = P * P * (2 * η ^ 2 - γ) * K by ring] at this
    exact le_of_mul_le_mul_right this hK0
  nlinarith

namespace RandomWorkspaceTail

variable {n q : ℕ} {b : ℝ}

/-- **Fixed partition, natural-number budget condition.** For `n ≥ 1`, `t > 0` and `k` with
`24 ln(1 + 12/t)/t² ≤ 2^k`, `2q + k ≤ n`: the event at `b + t` has probability
`≤ exp(-2^(2n) t²/4)`. -/
theorem le_of_pow {E : ℝ → (X → Y → Bool) → Prop} (h : RandomWorkspaceTail E n q b)
    (hn : 1 ≤ n) {k : ℕ} {t : ℝ} (ht : 0 < t) (hk : 24 * Real.log (1 + 12 / t) / t ^ 2 ≤ 2 ^ k)
    (hq : 2 * q + k ≤ n) :
    uniformFunctionProb (E (b + t)) ≤ exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  h.le_of_exponent ht
    (randomRouteExponent_le_of_four_pow_mul_le hn ht (four_pow_mul_le_of_pow hk hq))

/-- **Fixed partition, real budget condition**: for `n ≥ 1`, `t > 0` and
`q ≤ n/2 - (1/2) log₂(24 ln(1 + 12/t)/t²)`, the event at `b + t` has probability
`≤ exp(-2^(2n) t²/4)`. -/
theorem le_of_logb {E : ℝ → (X → Y → Bool) → Prop} (h : RandomWorkspaceTail E n q b)
    (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (24 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (E (b + t)) ≤ exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) := by
  have h12t : 0 < 12 / t := by positivity
  have hL : 0 < Real.log (1 + 12 / t) := Real.log_pos (by linarith)
  exact h.le_of_exponent ht (randomRouteExponent_le_of_four_pow_mul_le hn ht
    (four_pow_mul_le_of_le_logb (by positivity) hq))

/-- **All partitions, natural-number budget condition.** For `n ≥ 1`, `0 < t ≤ 6` and `k` with
`32 ln(1 + 12/t)/t² ≤ 2^k`, `2q + k ≤ n`: `Pr_f[∃ p, E p (b + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem exists_le_of_pow {E : BoundedWorkspacePartition q → ℝ → (X → Y → Bool) → Prop}
    (h : ∀ p, RandomWorkspaceTail (E p) n q b) (hn : 1 ≤ n) {k : ℕ} {t : ℝ} (ht : 0 < t)
    (ht6 : t ≤ 6) (hk : 32 * Real.log (1 + 12 / t) / t ^ 2 ≤ 2 ^ k) (hq : 2 * q + k ≤ n) :
    uniformFunctionProb (fun f => ∃ p, E p (b + t) f) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  exists_le_of_exponent h ht
    (randomRouteExponent_add_log_le_of_four_pow_mul_le hn ht ht6 (four_pow_mul_le_of_pow hk hq))

/-- **All partitions, real budget condition**: for `n ≥ 1`, `0 < t ≤ 6` and
`q ≤ n/2 - (1/2) log₂(32 ln(1 + 12/t)/t²)`, `Pr_f[∃ p, E p (b + t)] ≤ exp(-2^(2n) t²/4)`. -/
theorem exists_le_of_logb {E : BoundedWorkspacePartition q → ℝ → (X → Y → Bool) → Prop}
    (h : ∀ p, RandomWorkspaceTail (E p) n q b) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (ht6 : t ≤ 6)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (32 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f => ∃ p, E p (b + t) f) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) := by
  have hL := one_le_log_one_add_twelve_div ht ht6
  exact exists_le_of_exponent h ht (randomRouteExponent_add_log_le_of_four_pow_mul_le hn ht ht6
    (four_pow_mul_le_of_le_logb (by positivity) hq))

/-- **All partitions, any split** (for events monotone in the threshold). If `2q + k ≤ n`,
`δ > 0`, `η ≥ 0`, `ln(1 + 2/δ) ≤ λ`, `b + 3δ + η ≤ s` and
`4λ/2^k + (4λ + 1)/4^k ≤ 2η² - γ`, then `Pr_f[∃ p, E p s] ≤ exp(-γ 2^(2n))`. -/
theorem exists_le_of_split {E : BoundedWorkspacePartition q → ℝ → (X → Y → Bool) → Prop}
    (h : ∀ p, RandomWorkspaceTail (E p) n q b)
    (hE : ∀ p s s' f, s ≤ s' → E p s' f → E p s f) {k : ℕ} (hq : 2 * q + k ≤ n)
    {δ η lam γ s : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hlam : Real.log (1 + 2 / δ) ≤ lam)
    (hs : b + 3 * δ + η ≤ s) (hγ : 4 * lam / 2 ^ k + (4 * lam + 1) / 4 ^ k ≤ 2 * η ^ 2 - γ) :
    uniformFunctionProb (fun f => ∃ p, E p s f) ≤ exp (-(γ * 2 ^ (2 * n))) :=
  (uniformFunctionProb_mono fun _ ⟨p, hp⟩ => ⟨p, hE p _ _ _ hs hp⟩).trans
    (exists_le_exp h hδ hη (randomRouteExponent_add_log_le_of_split hq hδ hlam hγ))

end RandomWorkspaceTail

/-! ### Logarithm bounds for the checked examples -/

theorem log_le_of_le_exp_one_pow {x : ℝ} (hx : 0 < x) (k : ℕ) (h : x ≤ 2.7182818283 ^ k) :
    Real.log x ≤ k := by
  rw [Real.log_le_iff_le_exp hx]
  have he := Real.exp_one_gt_d9
  have hk : Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul]; norm_num
  rw [hk]
  exact h.trans (pow_le_pow_left₀ (by norm_num) he.le k)

/-- `ln 121 ≤ 5`, from `e > 2.7182818283`. -/
theorem log_one_hundred_twenty_one_le : Real.log 121 ≤ 5 := by
  exact_mod_cast log_le_of_le_exp_one_pow (by norm_num) 5 (by norm_num)

/-- `ln 201 ≤ 6`, from `e > 2.7182818283`. -/
theorem log_two_hundred_one_le : Real.log 201 ≤ 6 := by
  exact_mod_cast log_le_of_le_exp_one_pow (by norm_num) 6 (by norm_num)

/-- `ln 401 ≤ 6`, from `e > 2.7182818283` (`e⁶ > 403.4`). -/
theorem log_four_hundred_one_le : Real.log 401 ≤ 6 := by
  exact_mod_cast log_le_of_le_exp_one_pow (by norm_num) 6 (by norm_num)

/-- `ln 1200001 ≤ 14`, from `e > 2.7182818283` (`e¹⁴ > 1202604`). -/
theorem log_one_million_two_hundred_thousand_one_le : Real.log 1200001 ≤ 14 := by
  exact_mod_cast log_le_of_le_exp_one_pow (by norm_num) 14 (by norm_num)

end BoundedWorkspace

end NLQC.Core
