module

public import NLQC.Core.CDQS.RoutePrepareMeasure
public import NLQC.Math.AdaptiveChernoff

@[expose] public section

/-!
# Sequential repetition of bounded-workspace attacks
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math DecoderScore
open scoped ComplexOrder

/-! ### Finite adaptive processes: monotonicity and complements -/

section AdaptiveHelpers

variable {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω)

/-- **Complement rule**: `Pr[E] + Pr[¬E] = 1`. -/
theorem adaptiveLaw_prob_add_prob_not (r : ℕ) (E : List Ω → Prop) (h : List Ω) :
    L.prob r E h + L.prob r (fun l => ¬ E l) h = 1 := by
  classical
  unfold AdaptiveLaw.prob
  induction r generalizing h with
  | zero =>
    rcases Classical.em (E h) with hE | hE <;> simp [AdaptiveLaw.expect, hE]
  | succ r ih =>
    simp only [AdaptiveLaw.expect_succ, ← Finset.sum_add_distrib, ← mul_add]
    refine (Finset.sum_congr rfl fun o _ => ?_).trans (L.sum_law h)
    rw [ih (o :: h), mul_one]

end AdaptiveHelpers

namespace BoundedWorkspace

/-! ### The three one-round tests -/

/-- **The one-round tests**: the Bell routing test (`PV_route^mod`), the prepare-and-measure
routing test `M2` (`\widetilde{PV}_route`) and the BB84 test (`PV_BB84`). -/
inductive SequentialWorkspaceTest
  | bell
  | prepareMeasure
  | bb84
  deriving DecidableEq

namespace SequentialWorkspaceTest

/-- The test operator for the receiving party / basis `b = f x y`. -/
noncomputable def op : SequentialWorkspaceTest → Bool → Matrix TestIndex TestIndex ℂ
  | bell, b => routeTest b
  | prepareMeasure, b => routePMTest b
  | bb84, b => bb84Test b

theorem isEffect_op : ∀ (T : SequentialWorkspaceTest) (b : Bool), IsEffect (T.op b)
  | bell, b => isEffect_routeTest b
  | prepareMeasure, b => isEffect_routePMTest b
  | bb84, b => BB84Game.isEffect_bb84Test b

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

/-- **The success probability of a test** for the strategy `S` on inputs `(x, y)` from the
(possibly mixed) initial density matrix `ρ`. -/
noncomputable def successOf (T : SequentialWorkspaceTest)
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool) (x : X)
    (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore (T.op (f x y)) (S.finalStateOf x y ρ)

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem successOf_bell (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    bell.successOf S f x y ρ = S.routeSuccessOf f x y ρ := rfl

omit [Fintype X] [Fintype Y] in
theorem successOf_prepareMeasure (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    prepareMeasure.successOf S f x y ρ = S.routePMSuccessOf f x y ρ := rfl

omit [Fintype X] [Fintype Y] in
theorem successOf_bb84 (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    bb84.successOf S f x y ρ = S.bb84SuccessOf f x y ρ := rfl

omit [Fintype X] [Fintype Y] in
theorem successOf_nonneg (T : SequentialWorkspaceTest)
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool) (x : X)
    (y : Y)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ T.successOf S f x y ρ :=
  effectScore_nonneg (T.isEffect_op _).1 (S.posSemidef_finalStateOf x y hρ)

omit [Fintype X] [Fintype Y] in
theorem successOf_le_one (T : SequentialWorkspaceTest)
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool) (x : X)
    (y : Y)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) : T.successOf S f x y ρ ≤ 1 :=
  effectScore_le_one (T.isEffect_op _) (S.posSemidef_finalStateOf x y hρ)
    (by rw [S.trace_finalStateOf, hρ1])

end SequentialWorkspaceTest

/-! ### One round after a history: a finite mixture of strategies on mixed states -/

/-- The joint register `((K_A × M_A) × (K_B × M_B)) × R` of a budget-`q` strategy with message
partition `p`. -/
abbrev SequentialWorkspaceRegister (q : ℕ) (p : BoundedWorkspacePartition q) : Type :=
  ((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) × (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) ×
    Fin 2

/-- **One round of a sequential attack after a fixed history**: a finite convex mixture (weights
`w_j`) of budget-`q` strategies (any message partitions) on mixed initial states of the
workspaces and the round's reference qubit. -/
structure SequentialWorkspaceRound (X Y : Type) (q : ℕ) where
  /-- The number of mixture components. -/
  size : ℕ
  /-- The mixture weights. -/
  weight : Fin size → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j
  sum_weight : ∑ j, weight j = 1
  /-- The message partition of each component. -/
  part : Fin size → BoundedWorkspacePartition q
  /-- The strategy of each component. -/
  strategy : ∀ j, BoundedWorkspaceStrategy.AtBudget X Y q (part j)
  /-- The initial density matrix of each component. -/
  state : ∀ j, Matrix (SequentialWorkspaceRegister q (part j))
    (SequentialWorkspaceRegister q (part j)) ℂ
  state_posSemidef : ∀ j, (state j).PosSemidef
  state_trace : ∀ j, (state j).trace = 1

namespace SequentialWorkspaceRound

variable {X Y : Type} [Fintype X] [Fintype Y] {q : ℕ} (R : SequentialWorkspaceRound X Y q)
  (T : SequentialWorkspaceTest) (f : X → Y → Bool)

/-- The success probability `s_j(x, y)` of the `j`-th component. -/
noncomputable def successAt (j : Fin R.size) (x : X) (y : Y) : ℝ :=
  T.successOf (R.strategy j) f x y (R.state j)

/-- **The round's acceptance probability** `Σ_j w_j avg_{x,y} s_j(x, y)`. -/
noncomputable def acceptProb : ℝ := ∑ j, R.weight j * inputAverage (R.successAt T f j)

/-- **The round's outcome law** on `(x, y, accept)`:
`|X|⁻¹ |Y|⁻¹ Σ_j w_j (if accept then s_j(x, y) else 1 - s_j(x, y))`. -/
noncomputable def outcomeLaw (o : X × Y × Bool) : ℝ :=
  ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
    ∑ j, R.weight j * (if o.2.2 then R.successAt T f j o.1 o.2.1
      else 1 - R.successAt T f j o.1 o.2.1)

omit [Fintype X] [Fintype Y] in
theorem successAt_nonneg (j : Fin R.size) (x : X) (y : Y) : 0 ≤ R.successAt T f j x y :=
  T.successOf_nonneg _ f x y (R.state_posSemidef j)

omit [Fintype X] [Fintype Y] in
theorem successAt_le_one (j : Fin R.size) (x : X) (y : Y) : R.successAt T f j x y ≤ 1 :=
  T.successOf_le_one _ f x y (R.state_posSemidef j) (R.state_trace j)

theorem outcomeLaw_nonneg (o : X × Y × Bool) : 0 ≤ R.outcomeLaw T f o := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (R.weight_nonneg j) ?_)
  split_ifs
  · exact R.successAt_nonneg T f j _ _
  · linarith [R.successAt_le_one T f j o.1 o.2.1]

theorem sum_outcomeLaw [Nonempty X] [Nonempty Y] : ∑ o, R.outcomeLaw T f o = 1 := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : ∀ x y, ∑ b : Bool, ∑ j, R.weight j * (if b then R.successAt T f j x y
      else 1 - R.successAt T f j x y) = 1 := fun x y => by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib, ← mul_add,
      add_sub_cancel, mul_one, R.sum_weight]
  simp only [outcomeLaw, Fintype.sum_prod_type, ← Finset.mul_sum, hb, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- **The acceptance probability is the probability of `accept = true`.** -/
theorem sum_filter_accept_outcomeLaw :
    ∑ o ∈ Finset.univ.filter (fun o : X × Y × Bool => o.2.2 = true), R.outcomeLaw T f o =
      R.acceptProb T f := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    add_zero, outcomeLaw, acceptProb, inputAverage, ← Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  calc ∑ x : X, ∑ y : Y, ∑ j, ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
        (R.weight j * R.successAt T f j x y)
      = ∑ x : X, ∑ j, ∑ y : Y, ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
        (R.weight j * R.successAt T f j x y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun y _ => by ring

theorem acceptProb_nonneg : 0 ≤ R.acceptProb T f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (R.weight_nonneg j) (by
    unfold inputAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      R.successAt_nonneg T f j x y))

/-! #### Per-round bounds outside the one-round exceptional sets -/

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **Bell routing test**: if no budget-`q` strategy beats `s` (`¬ RouteBeats q f s`), every round
mixture is accepted with probability `≤ s`. -/
theorem acceptProb_bell_le {s : ℝ} (hf : ¬ RouteBeats q f s) :
    R.acceptProb .bell f ≤ s :=
  BoundedWorkspace.sum_mul_le_of_le R.weight_nonneg R.sum_weight fun j =>
    avgRouteSuccessOf_le_of_not_routeBeatsAt (fun h' => hf ⟨R.part j, h'⟩) (R.strategy j)
      (R.state_posSemidef j) (R.state_trace j)

omit [DecidableEq X] [DecidableEq Y] in
/-- **BB84 test**: if no budget-`q` strategy beats `s` (`¬ BB84Beats q f s`), every round
mixture is accepted with probability `≤ s`. -/
theorem acceptProb_bb84_le {s : ℝ} (hf : ¬ BB84Beats q f s) :
    R.acceptProb .bb84 f ≤ s :=
  BoundedWorkspace.sum_mul_le_of_le R.weight_nonneg R.sum_weight fun j =>
    avgBB84SuccessOf_le_of_not_bb84BeatsAt (fun h' => hf ⟨R.part j, h'⟩) (R.strategy j)
      (R.state_posSemidef j) (R.state_trace j)

omit [DecidableEq X] [DecidableEq Y] in
/-- **`M2 ≤ (1 + M1)/2` for a round mixture** (mixed initial states,
`prop:protocols-equivalent`). -/
theorem acceptProb_prepareMeasure_le_half [Nonempty X] [Nonempty Y] :
    R.acceptProb .prepareMeasure f ≤ (1 + R.acceptProb .bell f) / 2 := by
  have hN : (0 : ℝ) < Fintype.card X * Fintype.card Y := by positivity
  have hj : ∀ j, inputAverage (R.successAt .prepareMeasure f j) ≤
      (1 + inputAverage (R.successAt .bell f j)) / 2 := fun j => by
    have hsum : ∑ x, ∑ y, R.successAt .prepareMeasure f j x y ≤
        ∑ x : X, ∑ y : Y, (1 + R.successAt .bell f j x y) / 2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        (R.strategy j).routePMSuccessOf_le f x y (R.state_posSemidef j) (R.state_trace j)
    have hrhs : ∑ x : X, ∑ y : Y, (1 + R.successAt .bell f j x y) / 2 =
        ((Fintype.card X : ℝ) * Fintype.card Y + ∑ x, ∑ y, R.successAt .bell f j x y) / 2 := by
      simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.sum_div]
      ring
    rw [hrhs] at hsum
    unfold inputAverage
    rw [inv_mul_le_iff₀ hN]
    refine hsum.trans (le_of_eq ?_)
    field_simp
  calc R.acceptProb .prepareMeasure f
      ≤ ∑ j, R.weight j * ((1 + inputAverage (R.successAt .bell f j)) / 2) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (R.weight_nonneg j)
    _ = (1 + R.acceptProb .bell f) / 2 := by
        simp only [acceptProb, mul_div_assoc', mul_add, mul_one, ← Finset.sum_div,
          Finset.sum_add_distrib, R.sum_weight]

omit [DecidableEq X] [DecidableEq Y] in
/-- **Prepare-and-measure routing test**: if no budget-`q` strategy beats `s` in the Bell test,
every round mixture passes `M2` with probability `≤ (1 + s)/2`. -/
theorem acceptProb_prepareMeasure_le [Nonempty X] [Nonempty Y] {s : ℝ}
    (hf : ¬ RouteBeats q f s) : R.acceptProb .prepareMeasure f ≤ (1 + s) / 2 :=
  (R.acceptProb_prepareMeasure_le_half f).trans (by linarith [R.acceptProb_bell_le f hf])

end SequentialWorkspaceRound

/-! ### Sequential attacks and their adaptive laws -/

/-- **An `r`-round sequential attack**: after every classical history (most recent round first),
a finite mixture of budget-`q` strategies on mixed initial states. -/
structure SequentialWorkspaceAttack (X Y : Type) (q : ℕ) where
  /-- The round mixture after each history. -/
  round : List (X × Y × Bool) → SequentialWorkspaceRound X Y q

namespace SequentialWorkspaceAttack

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {q : ℕ}
  (A : SequentialWorkspaceAttack X Y q) (T : SequentialWorkspaceTest) (f : X → Y → Bool)

/-- **The adaptive law of a sequential attack** for the test `T` and the function `f`: after the
history `h`, the next outcome `(x, y, accept)` has the law of the round mixture `A.round h`. -/
noncomputable def adaptiveLaw : AdaptiveLaw (X × Y × Bool) where
  law h o := (A.round h).outcomeLaw T f o
  law_nonneg h o := (A.round h).outcomeLaw_nonneg T f o
  sum_law h := (A.round h).sum_outcomeLaw T f

/-- **The conditional acceptance probability after the history `h`** is the round's acceptance
probability. -/
theorem condProb_accept (h : List (X × Y × Bool)) :
    (A.adaptiveLaw T f).condProb (fun o => o.2.2 = true) h = (A.round h).acceptProb T f :=
  (A.round h).sum_filter_accept_outcomeLaw T f

/-- **Repetition**: if every round is accepted with conditional probability `≤ s`, all `r` rounds
are accepted with probability `≤ s^r`. -/
theorem prob_allAccept_le {s : ℝ}
    (hs : ∀ h, (A.adaptiveLaw T f).condProb (fun o => o.2.2 = true) h ≤ s) (r : ℕ) :
    (A.adaptiveLaw T f).prob r (fun l => ∀ o ∈ l, o.2.2 = true) [] ≤ s ^ r :=
  (A.adaptiveLaw T f).prob_forall_le_pow hs r

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **Per-round bound, Bell routing**: for `f` with `¬ RouteBeats q f s`, after every history the
round is accepted with conditional probability `≤ s`. -/
theorem condAccept_bell_le {s : ℝ} (hf : ¬ RouteBeats q f s) (h : List (X × Y × Bool)) :
    (A.adaptiveLaw .bell f).condProb (fun o => o.2.2 = true) h ≤ s := by
  rw [condProb_accept]
  exact (A.round h).acceptProb_bell_le f hf

omit [DecidableEq X] [DecidableEq Y] in
/-- **Per-round bound, prepare-and-measure routing**: for `f` with `¬ RouteBeats q f s`, after
every history the round passes `M2` with conditional probability `≤ (1 + s)/2`. -/
theorem condAccept_prepareMeasure_le {s : ℝ} (hf : ¬ RouteBeats q f s)
    (h : List (X × Y × Bool)) :
    (A.adaptiveLaw .prepareMeasure f).condProb (fun o => o.2.2 = true) h ≤ (1 + s) / 2 := by
  rw [condProb_accept]
  exact (A.round h).acceptProb_prepareMeasure_le f hf

omit [DecidableEq X] [DecidableEq Y] in
/-- **Per-round bound, BB84**: for `f` with `¬ BB84Beats q f s`, after every history the round is
accepted with conditional probability `≤ s`. -/
theorem condAccept_bb84_le {s : ℝ} (hf : ¬ BB84Beats q f s) (h : List (X × Y × Bool)) :
    (A.adaptiveLaw .bb84 f).condProb (fun o => o.2.2 = true) h ≤ s := by
  rw [condProb_accept]
  exact (A.round h).acceptProb_bb84_le f hf

end SequentialWorkspaceAttack

end BoundedWorkspace

end NLQC.Core
