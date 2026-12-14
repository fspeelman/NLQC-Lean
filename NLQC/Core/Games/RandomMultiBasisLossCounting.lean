module

public import NLQC.Core.Games.LossSixStateGame
public import NLQC.Core.Workspace.ParallelBB84Workspace
public import NLQC.Core.Workspace.RandomWorkspaceCounting

@[expose] public section

/-!
# Random functions against bounded workspaces: the lossy `m`-basis game
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math DecoderScore BB84Game LossBB84
  LossMultiBasis ParallelWorkspace BoundedWorkspace
open scoped ComplexOrder Kronecker

namespace LossMultiBasis

/-! ### The Lagrangian decoder test -/

section Test

variable {A B Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The Lagrangian test of label `z`** for POVM decoders `d = (P, Q)`:
`Pr[C] + λ Pr[⊥]` in the basis `E z`. -/
noncomputable def mLossTest (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℝ) (z : Z)
    (d : FinitePOVM A Answer × FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (guessOp (mLossEffect (E z) lam) d.1 d.2) ρ

theorem mLossTest_eq (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℝ) (z : Z)
    (d : FinitePOVM A Answer × FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    mLossTest E lam z d ρ = corr (E z) d.1 d.2 ρ + lam * lossBoth d.1 d.2 ρ := by
  rw [mLossTest, guessOp_mLossEffect, effectScore_add, effectScore_smul]
  rfl

theorem isEffect_mLossEffect {E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hE : ∀ a, IsEffect (E a))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (o : Answer) :
    IsEffect (mLossEffect E lam o) := by
  cases o with
  | none =>
    refine ⟨PosSemidef.one.smul (Complex.zero_le_real.mpr hlam0), ?_⟩
    have h : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (lam : ℂ) • 1 = ((1 - lam : ℝ) : ℂ) • 1 := by
      push_cast
      rw [sub_smul, one_smul]
    simp only [mLossEffect]
    rw [h]
    exact PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))
  | some a => exact hE a

theorem isDecoderTest_mLossTest {E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hE : ∀ z a, IsEffect (E z a)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (z : Z) :
    IsDecoderTest (mLossTest (A := A) (B := B) E lam z) := fun d =>
  ⟨_, isEffect_guessOp (isEffect_mLossEffect (hE z) hlam0 hlam1) d.1 d.2, fun _ => rfl⟩

theorem lamM_le_one {m c : ℝ} (hm : 1 ≤ m) (hc : c < 1) : lamM m c ≤ 1 := (lamM_lt_one hm hc).le

/-- **The `m`-basis label-game bound** (`m ≤ 4`): at `λ = λ_m` the decoder-optimized Lagrangian
scores of every density matrix have mean at most `(1 + (m - 1) λ_m)/m`. -/
theorem isLabelGameBound_mLossTest [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (hZ : Fintype.card Z ≤ 4) (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ z a, IsEffect (E z a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef) :
    IsLabelGameBound (mLossTest (A := A) (B := B) E (lamM (Fintype.card Z) c))
      ((1 + ((Fintype.card Z : ℝ) - 1) * lamM (Fintype.card Z) c) / Fintype.card Z) := by
  have hm : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hl0 := lamM_nonneg hm hc1
  refine IsLabelGameBound.of_forall
    (isDecoderTest_mLossTest hE hl0 (lamM_le_one hm hc1)) (by positivity)
    fun ρ hρ hρ1 g => ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [mLossTest_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact sum_corr_add_lamM_mul_le E hE hc1 hpair (fun z => (g z).1) (fun z => (g z).2) hρ hρ1
    (isBesselStrategy_of_card_le_four hZ _ _ hρ hρ1)

end Test

/-! ### Strategies at a qubit budget -/

section Budget

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Nonempty Z]

/-- **A `q`-qubit strategy for `QPV^{η,f}_{m_θφ}`** with message partition `p`: the workspaces of
`BoundedWorkspaceStrategy.AtBudget`, the referee's qubit, and POVM decoders on the pre-decoding
systems with answers `Option (Fin 2)`. -/
abbrev MLossAtBudget (X Y : Type) (q : ℕ) (p : BoundedWorkspacePartition q) : Type :=
  Strategy X Y (Fin 2) (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ))) (Fin (2 ^ (q - p.2)))
    (Fin (2 ^ (p.2 : ℕ)))
    (FinitePOVM (Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) Answer ×
      FinitePOVM (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ))) Answer)

/-- **Mean Correct** of a strategy for the basis function `f` (unconditional). -/
noncomputable def avgCorr {q : ℕ} {p : BoundedWorkspacePartition q}
    (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (S : MLossAtBudget X Y q p) (f : X × Y → Z) : ℝ :=
  (∑ i, corr (E (f i)) (S.dec i.1 i.2).1 (S.dec i.1 i.2).2 (S.preState i)) /
    Fintype.card (X × Y)

/-- **Mean `⊥`** of a strategy. -/
noncomputable def avgBoth {q : ℕ} {p : BoundedWorkspacePartition q} (S : MLossAtBudget X Y q p) :
    ℝ :=
  (∑ i, lossBoth (S.dec i.1 i.2).1 (S.dec i.1 i.2).2 (S.preState i)) / Fintype.card (X × Y)

omit [DecidableEq X] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
theorem avgSuccess_mLossTest {q : ℕ} {p : BoundedWorkspacePartition q}
    (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℝ) (S : MLossAtBudget X Y q p)
    (f : X × Y → Z) :
    S.avgSuccess (mLossTest E lam) f = avgCorr E S f + lam * avgBoth S := by
  simp only [Strategy.avgSuccess, Strategy.successAt, mLossTest_eq, avgCorr, avgBoth,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Some budget-`q` strategy with partition `p` has mean Lagrangian score `≥ s`. -/
def MLossBeatsAt (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℝ) (q : ℕ)
    (p : BoundedWorkspacePartition q) (f : X × Y → Z) (s : ℝ) : Prop :=
  ∃ S : MLossAtBudget X Y q p, s ≤ S.avgSuccess (mLossTest E lam) f

/-- Some budget-`q` strategy (any partition) has mean Lagrangian score `≥ s`. -/
def MLossBeats (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (lam : ℝ) (q : ℕ) (f : X × Y → Z)
    (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, MLossBeatsAt E lam q p f s

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty Z] in
theorem netBound_mul_exp_atBudget {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {δ : ℝ} (hδ : 0 < δ)
    (η : ℝ) :
    netBound X Y (Fin 2) (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ))) (Fin (2 ^ (q - p.2)))
        (Fin (2 ^ (p.2 : ℕ))) δ * Real.exp (-(2 * Fintype.card (X × Y) * η ^ 2)) =
      Real.exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2) := by
  rw [netBound, Fintype.card_prod X Y]
  push_cast
  exact randomWorkspaceNetCount_atBudget_eq_exp hX hY q p hδ η

/-- **Fixed partition**: `Pr_f[MLossBeatsAt (b + η + 3δ)] ≤ exp(A(n, q, δ) - 2 · 4^n η²)` for a
label-game bound `b` of the Lagrangian test. -/
theorem labelFunctionProb_mLossBeatsAt_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) {lam b : ℝ}
    (hb : ∀ q (p : BoundedWorkspacePartition q),
      IsLabelGameBound (mLossTest (A := Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ)))
        (B := Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ))) E lam) b)
    (q : ℕ) (p : BoundedWorkspacePartition q) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    labelFunctionProb (fun f : X × Y → Z => MLossBeatsAt E lam q p f (b + η + 3 * δ)) ≤
      Real.exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2) := by
  have h := labelFunctionProb_exists_avgSuccess_ge_le_add (X := X) (Y := Y) (R := Fin 2)
    (KA := Fin (2 ^ (q - p.1))) (MA := Fin (2 ^ (p.1 : ℕ))) (KB := Fin (2 ^ (q - p.2)))
    (MB := Fin (2 ^ (p.2 : ℕ))) (Z := Z) (hb q p) hδ hη
  rw [← netBound_mul_exp_atBudget hX hY q p hδ η]
  exact h.trans (min_le_right _ _)

/-- **All partitions**: `Pr_f[MLossBeats (b + η + 3δ)] ≤ (q + 1)² exp(A(n, q, δ) - 2 · 4^n η²)`. -/
theorem labelFunctionProb_mLossBeats_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) {lam b : ℝ}
    (hb : ∀ q (p : BoundedWorkspacePartition q),
      IsLabelGameBound (mLossTest (A := Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ)))
        (B := Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ))) E lam) b)
    (q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    labelFunctionProb (fun f : X × Y → Z => MLossBeats E lam q f (b + η + 3 * δ)) ≤
      boundedWorkspacePartitionCount q *
        Real.exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2) := by
  refine (labelFunctionProb_exists_le _).trans ?_
  calc ∑ p : BoundedWorkspacePartition q,
        labelFunctionProb (fun f : X × Y → Z => MLossBeatsAt E lam q p f (b + η + 3 * δ))
      ≤ ∑ _p : BoundedWorkspacePartition q,
          Real.exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2) :=
        Finset.sum_le_sum fun p _ => labelFunctionProb_mLossBeatsAt_le hX hY E hb q p hδ hη
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

/-- **Explicit split**: if `2q + k ≤ n`, `ln(1 + 2/δ) ≤ λ'`, `b + η + 3δ ≤ s` and
`4λ'/2^k + (4λ' + 1)/4^k ≤ 2η² - γ`, then `Pr_f[MLossBeats s] ≤ exp(-γ 4^n)`. -/
theorem labelFunctionProb_mLossBeats_le_of_split {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) {lam b : ℝ}
    (hb : ∀ q (p : BoundedWorkspacePartition q),
      IsLabelGameBound (mLossTest (A := Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ)))
        (B := Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ))) E lam) b)
    {q k : ℕ} (hq : 2 * q + k ≤ n) {δ η lam' γ s : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hlam : Real.log (1 + 2 / δ) ≤ lam') (hs : b + η + 3 * δ ≤ s)
    (hγ : 4 * lam' / 2 ^ k + (4 * lam' + 1) / 4 ^ k ≤ 2 * η ^ 2 - γ) :
    labelFunctionProb (fun f : X × Y → Z => MLossBeats E lam q f s) ≤
      Real.exp (-(γ * 2 ^ (2 * n))) := by
  have hmono : labelFunctionProb (fun f : X × Y → Z => MLossBeats E lam q f s) ≤
      labelFunctionProb (fun f : X × Y → Z => MLossBeats E lam q f (b + η + 3 * δ)) :=
    labelFunctionProb_mono fun f ⟨p, S, hS⟩ => ⟨p, S, hs.trans hS⟩
  refine hmono.trans ((labelFunctionProb_mLossBeats_le hX hY E hb q hδ hη).trans ?_)
  have hL : (0 : ℝ) < boundedWorkspacePartitionCount q := by
    unfold boundedWorkspacePartitionCount
    positivity
  have hsplit := randomRouteExponent_add_log_le_of_split hq hδ hlam hγ
  rw [← Real.exp_log hL, ← Real.exp_add, Real.exp_le_exp]
  linarith

omit [DecidableEq X] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Nonempty Z] in
/-- **The response-rate constraint, after the counting.** If no budget-`q` strategy has mean
Lagrangian score `≥ s`, every strategy with mean `⊥` probability at least `1 - η` has mean
Correct probability below `s - λ(1 - η)`. -/
theorem avgCorr_le_of_not_mLossBeats (E : Z → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) {q : ℕ} {f : X × Y → Z} {s : ℝ} (hf : ¬ MLossBeats E lam q f s)
    {p : BoundedWorkspacePartition q} (S : MLossAtBudget X Y q p) {η : ℝ}
    (hb : 1 - η ≤ avgBoth S) :
    avgCorr E S f ≤ s - lam * (1 - η) := by
  have h : S.avgSuccess (mLossTest E lam) f < s := not_le.mp fun h => hf ⟨p, S, h⟩
  rw [avgSuccess_mLossTest] at h
  nlinarith

end Budget

/-! ### The six-state example -/

section SixState

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- `λ₃ = λ_m(3, 1/√2) = 4/(5 - 1/√2)`. -/
theorem lamM_sixState : lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹ =
    4 / (5 - (Real.sqrt 2)⁻¹) := by
  rw [lamM, Fintype.card_fin]
  norm_num

theorem lamM_sixState_bounds :
    (931771 / 1000000 : ℝ) ≤ lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹ ∧
      lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹ ≤ 931794 / 1000000 := by
  rw [lamM_sixState]
  have h1 : (7071 / 10000 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 : (Real.sqrt 2)⁻¹ ≤ 7072 / 10000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num), Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem isLabelGameBound_sixState {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] :
    IsLabelGameBound (mLossTest (A := A) (B := B) sixState
        (lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹))
      ((1 + ((Fintype.card (Fin 3) : ℝ) - 1) * lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹) /
        Fintype.card (Fin 3)) :=
  isLabelGameBound_mLossTest (by simp) sixState isEffect_sixState inv_sqrt_two_lt_one sixState_pair

theorem log_twenty_thousand_one_le : Real.log 20001 ≤ 10 := by
  exact_mod_cast log_le_of_le_exp_one_pow (by norm_num) 10 (by norm_num)

/-- **Checked six-state example (counting).** If `2q + 17 ≤ n`, then
`Pr_f[some q-qubit strategy has mean Lagrangian score ≥ 0.9719] ≤ exp(-4^n/10000)` for a uniformly
random basis function `f : X × Y → {X, Y, Z}` and `λ = λ₃`. Split: `δ = 1/10000`, `η = 17/1000`,
`ln 20001 ≤ 10`; the game value is `(1 + 2λ₃)/3 ≤ 0.954530`. -/
theorem sixState_random_example {n q : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 17 ≤ n) :
    labelFunctionProb (fun f : X × Y → Fin 3 =>
        MLossBeats sixState (lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹) q f (9719 / 10000)) ≤
      Real.exp (-((2 : ℝ) ^ (2 * n) / 10000)) := by
  obtain ⟨_, hl2⟩ := lamM_sixState_bounds
  have h := labelFunctionProb_mLossBeats_le_of_split (X := X) (Y := Y) hX hY sixState
    (fun _ _ => isLabelGameBound_sixState) hq (δ := 1 / 10000) (η := 17 / 1000) (lam' := 10)
    (γ := 1 / 10000) (s := 9719 / 10000) (by norm_num) (by norm_num)
    (by norm_num; exact log_twenty_thousand_one_le)
    (by simp only [Fintype.card_fin]; push_cast; simp only [Fintype.card_fin] at hl2; nlinarith)
    (by norm_num)
  refine h.trans_eq ?_
  congr 1
  ring

omit [DecidableEq X] [DecidableEq Y] in
/-- **Checked six-state example (operational).** Outside the exceptional set of
`sixState_random_example`, every budget-`q` strategy with mean `⊥` probability at least `2/5`
(response rate at most `3/5`) is Correct with mean probability at most `5993/10000 < 3/5`. -/
theorem sixState_avgCorr_le_example {q : ℕ} {f : X × Y → Fin 3}
    (hf : ¬ MLossBeats sixState (lamM (Fintype.card (Fin 3)) (Real.sqrt 2)⁻¹) q f
      (9719 / 10000)) {p : BoundedWorkspacePartition q} (S : MLossAtBudget X Y q p)
    (hb : 2 / 5 ≤ avgBoth S) :
    avgCorr sixState S f ≤ 5993 / 10000 := by
  obtain ⟨hl1, _⟩ := lamM_sixState_bounds
  have h := avgCorr_le_of_not_mLossBeats sixState (by linarith) hf S (η := 3 / 5)
    (by linarith)
  nlinarith

end SixState

end LossMultiBasis

end NLQC.Core
