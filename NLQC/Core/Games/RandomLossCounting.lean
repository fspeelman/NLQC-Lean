module

public import NLQC.Core.Games.LossBB84Game
public import NLQC.Core.Protocols.RandomBB84Counting

@[expose] public section

/-!
# Random functions against bounded workspaces: the lossy BB84 game
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication Real DecoderScore BB84Game
open scoped Kronecker ComplexOrder

namespace LossBB84

/-! ### Channel decoders into answers -/

/-- The computational-basis readout of the answer register. -/
noncomputable def answerReadout : FinitePOVM Answer Answer := flagPOVM id

/-- **The lossy test** on `((Answer × Answer) × R)`: `Σ_a (|a a⟩⟨a a|) ⊗ |θ_a⟩⟨θ_a| + λ |⊥⊥⟩⟨⊥⊥| ⊗ 1`. -/
noncomputable def lossTest (θ : Bool) (lam : ℝ) :
    Matrix ((Answer × Answer) × Fin 2) ((Answer × Answer) × Fin 2) ℂ :=
  guessOp (lossEffect θ lam) answerReadout answerReadout

theorem isEffect_lossTest (θ : Bool) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsEffect (lossTest θ lam) :=
  isEffect_guessOp (isEffect_lossEffect θ hlam0 hlam1) _ _

/-- The `⊥⊥` test `(|⊥⟩⟨⊥| ⊗ |⊥⟩⟨⊥|) ⊗ 1`. -/
noncomputable def bothTest : Matrix ((Answer × Answer) × Fin 2) ((Answer × Answer) × Fin 2) ℂ :=
  bothOp answerReadout answerReadout

theorem lossTest_eq (θ : Bool) (lam : ℝ) :
    lossTest θ lam = lossTest θ 0 + (lam : ℂ) • bothTest := by
  rw [lossTest, lossTest, guessOp_lossEffect, guessOp_lossEffect, bothTest]
  simp

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The lossy test after channel decoders** `A → Answer`, `B → Answer` (arbitrary Stinespring
environments). -/
noncomputable def lossChannelTest (lam : ℝ) (θ : Bool) (d : CloningGame.Recovery Answer A B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (lossTest θ lam) (kronMap (kronMap d.1.1 d.2.1) LinearMap.id ρ)

/-- **Channel decoders reduce to POVM decoders** (the dual POVMs of the readout). -/
theorem lossChannelTest_eq_lossScore (lam : ℝ) (θ : Bool) (d : CloningGame.Recovery Answer A B)
    {P : FinitePOVM A Answer} {Q : FinitePOVM B Answer}
    (hP : ∀ o M, trace (answerReadout.effect o * d.1.1 M) = trace (P.effect o * M))
    (hQ : ∀ o N, trace (answerReadout.effect o * d.2.1 N) = trace (Q.effect o * N))
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    lossChannelTest lam θ d ρ = lossScore θ lam P Q ρ := by
  rw [lossScore_eq_effectScore]
  let L₁ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (lossTest θ lam)) ∘ₗ
      kronMap (kronMap d.1.1 d.2.1) LinearMap.id
  let L₂ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (guessOp (lossEffect θ lam) P Q))
  have h : L₁ = L₂ := linearMap_ext_kronecker₃ fun M N Z => by
    simp only [L₁, L₂, LinearMap.comp_apply, kronMap_kronecker, LinearMap.id_apply,
      LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, lossTest,
      trace_guessOp_mul_kronecker, hP, hQ]
  exact congrArg Complex.re (LinearMap.congr_fun h ρ)

theorem exists_lossPOVMDecoder (d : CloningGame.Recovery Answer A B) :
    ∃ P : FinitePOVM A Answer, ∃ Q : FinitePOVM B Answer,
      ∀ lam θ ρ, lossChannelTest lam θ d ρ = lossScore θ lam P Q ρ := by
  obtain ⟨P, hP⟩ := exists_dualPOVM answerReadout d.1.2
  obtain ⟨Q, hQ⟩ := exists_dualPOVM answerReadout d.2.2
  exact ⟨P, Q, fun lam θ ρ => lossChannelTest_eq_lossScore lam θ d hP hQ ρ⟩

theorem isDecoderTest_lossChannelTest {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (θ : Bool) : IsDecoderTest (lossChannelTest (A := A) (B := B) lam θ) :=
  isDecoderTest_channelScore (isEffect_lossTest θ hlam0 hlam1) fun d =>
    (d.1.2.kronMap d.2.2).kronMap isChannel_id

theorem lossValue_nonneg (lam : ℝ) : 0 ≤ lossValue lam :=
  (half_lt_beta.le.trans' (by norm_num)).trans (beta_le_lossValue lam)

/-- **The lossy two-target game bound**: for `0 ≤ λ ≤ 1`, the decoder-optimized Lagrangian
scores of every density matrix on `(A × B) × R` satisfy `(s_0(ρ) + s_1(ρ))/2 ≤ max(β, (1+λ)/2, λ)`;
each lies in `[0, 1]` and is 1-Lipschitz in the trace distance. -/
theorem isTwoTargetGameBound_lossChannelTest {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    IsTwoTargetGameBound (lossChannelTest (A := A) (B := B) lam) (lossValue lam) := by
  refine IsTwoTargetGameBound.of_forall (isDecoderTest_lossChannelTest hlam0 hlam1)
    (lossValue_nonneg lam) fun ρ hρ hρ1 d₀ d₁ => ?_
  obtain ⟨P₀, Q₀, h₀⟩ := exists_lossPOVMDecoder d₀
  obtain ⟨P₁, Q₁, h₁⟩ := exists_lossPOVMDecoder d₁
  rw [h₀, h₁]
  exact lossScore_mean_le hlam0 P₀ Q₀ P₁ Q₁ hρ hρ1

end LossBB84

/-! ### Strategy scores -/

namespace BoundedWorkspaceStrategy

open LossBB84 BoundedWorkspace

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
variable (S : BoundedWorkspaceStrategy X Y KA MA KB MB Answer Answer) (f : X → Y → Bool)

/-- **Correct** on inputs `(x, y)` from the initial density matrix `ρ` (unconditional). -/
noncomputable def lossCorrectOf (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore (lossTest (f x y) 0) (S.finalStateOf x y ρ)

/-- **No photon** (both answer `⊥`) on inputs `(x, y)` from `ρ`. -/
noncomputable def lossBothOf (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore bothTest (S.finalStateOf x y ρ)

/-- **The Lagrangian score** `correct + λ both` on inputs `(x, y)` from `ρ`. -/
noncomputable def lossScoreOf (lam : ℝ) (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore (lossTest (f x y) lam) (S.finalStateOf x y ρ)

theorem lossScoreOf_eq (lam : ℝ) (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.lossScoreOf f lam x y ρ = S.lossCorrectOf f x y ρ + lam * S.lossBothOf x y ρ := by
  rw [lossScoreOf, lossCorrectOf, lossBothOf, lossTest_eq]
  exact (effectScore_add _ _ _).trans (by rw [effectScore_smul]; rfl)

variable [Fintype X] [Fintype Y]

/-- Mean probability of Correct over uniform inputs. -/
noncomputable def avgLossCorrect : ℝ := inputAverage fun x y => S.lossCorrectOf f x y S.initialState

/-- Mean probability of `⊥` over uniform inputs (one minus the response rate). -/
noncomputable def avgLossBoth : ℝ := inputAverage fun x y => S.lossBothOf x y S.initialState

/-- Mean Lagrangian score over uniform inputs. -/
noncomputable def avgLossScore (lam : ℝ) : ℝ :=
  inputAverage fun x y => S.lossScoreOf f lam x y S.initialState

theorem avgLossScore_eq (lam : ℝ) :
    S.avgLossScore f lam = S.avgLossCorrect f + lam * S.avgLossBoth := by
  simp only [avgLossScore, avgLossCorrect, avgLossBoth, inputAverage, lossScoreOf_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fintype X] [Fintype Y] in
/-- **The decoders are optimized out (lossy game)**: the Lagrangian score on `(x, y)` is at most
the decoder-optimized score of the pure pre-decoding state. -/
theorem lossScore_le_optScore_workspaceNetVec (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (x : X) (y : Y) :
    S.lossScoreOf f lam x y S.initialState ≤ optScore (lossChannelTest lam (f x y))
      (vecMulVec (BoundedWorkspace.workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (BoundedWorkspace.workspaceNetVec (S.encA x) (S.encB y) S.state))) := by
  have h : S.lossScoreOf f lam x y S.initialState =
      lossChannelTest lam (f x y) (finalDecoder S x y) (postExchangeState S x y S.initialState) := by
    rw [lossScoreOf, finalStateOf_eq_kronMap]
    rfl
  rw [h, initialState, postExchangeState_vecMulVec]
  exact (isDecoderTest_lossChannelTest hlam0 hlam1 _).le_optScore _ _

end BoundedWorkspaceStrategy

namespace BoundedWorkspace

open LossBB84

/-! ### Constraints after the net perturbation -/

section NetFeasible

variable {X Y KA MA KB MB OA OB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB]

/-- **Response and mismatch constraints survive the net perturbation.** Let a net description
`c` (normalized state, unitary first stage) be `δ`-close to a strategy `S` in the state and in
the first-stage unitaries on `(x, y)`. Decoders (POVMs on the pre-decoding registers) feasible
at `(η, ξ)` on the strategy's pure pre-decoding state are feasible at `(η, ξ + 3δ)` on the
centre's, and every Correct probability moves by at most `3δ`. -/
theorem lossFeasible_workspaceNetDescVec (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB)
    {c : WorkspaceNetDesc X Y KA MA KB MB} (hc : IsWorkspaceNetCentre c) {δ : ℝ} (x : X) (y : Y)
    (hψ : vecNorm (S.state - c.1) ≤ δ) (hU : opNorm (S.encA x - c.2.1 x) ≤ δ)
    (hV : opNorm (S.encB y - c.2.2 y) ≤ δ) {η ξ : ℝ} {P : FinitePOVM (KA × MB) Answer}
    {Q : FinitePOVM (KB × MA) Answer}
    (h : LossFeasible η ξ P Q (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
      (star (workspaceNetVec (S.encA x) (S.encB y) S.state)))) :
    LossFeasible η (ξ + 3 * δ) P Q (vecMulVec (workspaceNetDescVec c (x, y))
        (star (workspaceNetDescVec c (x, y)))) ∧
      ∀ θ, |lossCorrect θ P Q (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
          (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) -
        lossCorrect θ P Q (vecMulVec (workspaceNetDescVec c (x, y))
          (star (workspaceNetDescVec c (x, y))))| ≤ 3 * δ := by
  set φ := workspaceNetVec (S.encA x) (S.encB y) S.state
  set φ' := workspaceNetDescVec c (x, y)
  have hφ : IsUnitVector φ := isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y)
    S.state_unit
  have hφ' : IsUnitVector φ' := isUnitVector_workspaceNetDescVec hc (x, y)
  have htr : trace (vecMulVec φ (star φ)) = trace (vecMulVec φ' (star φ')) := by
    rw [trace_vecMulVec_star_self_of_isUnitVector hφ, trace_vecMulVec_star_self_of_isUnitVector hφ']
  have h3 := traceDist_vecMulVec_le_vecNorm_sub hφ hφ'
  have h4 : vecNorm (φ - φ') ≤ 3 * δ := by
    refine (vecNorm_workspaceNetVec_sub_le (S.encA_unitary x) (S.encB_unitary y) (hc.2.1 x)
      hc.1).trans ?_
    linarith
  refine ⟨h.of_traceDist_le htr (h3.trans h4), fun θ => ?_⟩
  exact (abs_lossCorrect_sub_le θ P Q htr).trans (h3.trans h4)

end NetFeasible

/-! ### Counting for any output types -/

section Fixed

variable {X Y KA MA KB MB OA OB : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]
  [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB]

/-- **Random-function bound for fixed register types, any output types and any two-target game**
(the qubit-output theorem `uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound` with
arbitrary decoder outputs). -/
theorem uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound_outputs {D : Type}
    {s : Bool → D → Matrix (((KA × MB) × (KB × MA)) × Fin 2) (((KA × MB) × (KB × MA)) × Fin 2) ℂ →
      ℝ} {b : ℝ} (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB,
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

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **Tail bound, fixed partition, any output types and any two-target game.** -/
theorem randomWorkspaceTail_of_isTwoTargetGameBound_outputs {OA OB : Type} [Fintype OA]
    [Fintype OB] [DecidableEq OA] [DecidableEq OB] {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {D : Type}
    {s : Bool → D → Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2) ℂ → ℝ} {b : ℝ}
    (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy X Y (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ)))
      (Fin (2 ^ (q - p.2))) (Fin (2 ^ (p.2 : ℕ))) OA OB → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state)))) :
    RandomWorkspaceTail (fun t (f : X → Y → Bool) =>
      ∃ S : BoundedWorkspaceStrategy X Y (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ)))
        (Fin (2 ^ (q - p.2))) (Fin (2 ^ (p.2 : ℕ))) OA OB, t < inputAverage (v S f)) n q b :=
  fun _ _ hδ hη => by
    have h := uniformFunctionProb_exists_avg_gt_le_of_isTwoTargetGameBound_outputs (X := X)
      (Y := Y) hs v hv hδ hη
    rwa [randomWorkspaceNetCount_atBudget_eq_exp hX hY q p hδ] at h

/-! ### The lossy game at budget `q` -/

/-- **Lossy strategies at budget `q` with partition `p`**: the workspaces of
`BoundedWorkspaceStrategy.AtBudget`, with answers `Option (Fin 2)` (`⊥` allowed). -/
abbrev LossAtBudget (X Y : Type) (q : ℕ) (p : BoundedWorkspacePartition q) :=
  BoundedWorkspaceStrategy X Y (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ))) (Fin (2 ^ (q - p.2)))
    (Fin (2 ^ (p.2 : ℕ))) Answer Answer

/-- **Some budget-`q` lossy strategy with partition `p` has mean Lagrangian score `> s`.** -/
def LossBeatsAt (q : ℕ) (p : BoundedWorkspacePartition q) (lam : ℝ) (f : X → Y → Bool)
    (s : ℝ) : Prop :=
  ∃ S : LossAtBudget X Y q p, s < S.avgLossScore f lam

/-- **Some budget-`q` lossy strategy (any partition) has mean Lagrangian score `> s`.** -/
def LossBeats (q : ℕ) (lam : ℝ) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, LossBeatsAt q p lam f s

omit [DecidableEq X] [DecidableEq Y] in
theorem lossBeatsAt_mono {q : ℕ} {p : BoundedWorkspacePartition q} {lam : ℝ}
    {f : X → Y → Bool} {s s' : ℝ} (hs : s ≤ s') (h : LossBeatsAt q p lam f s') :
    LossBeatsAt q p lam f s := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, lt_of_le_of_lt hs hS⟩

/-- **The lossy tail at a fixed partition** (value `max(β, (1 + λ)/2, λ)`, `0 ≤ λ ≤ 1`). -/
theorem randomWorkspaceTail_lossBeatsAt {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    RandomWorkspaceTail (fun s (f : X → Y → Bool) => LossBeatsAt q p lam f s) n q
      (lossValue lam) :=
  randomWorkspaceTail_of_isTwoTargetGameBound_outputs hX hY q p
    (isTwoTargetGameBound_lossChannelTest hlam0 hlam1)
    (fun S f x y => S.lossScoreOf f lam x y S.initialState)
    (fun S f x y => S.lossScore_le_optScore_workspaceNetVec f lam hlam0 hlam1 x y)

/-- **All partitions**: `Pr_f[some q-qubit lossy strategy has mean Lagrangian score
> max(β, (1+λ)/2, λ) + 3δ + η] ≤ min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
theorem uniformFunctionProb_randomLossBeats_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool => LossBeats q lam f (lossValue lam + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  RandomWorkspaceTail.exists_le
    (fun p => randomWorkspaceTail_lossBeatsAt hX hY q p hlam0 hlam1) hδ hη

omit [DecidableEq X] [DecidableEq Y] in
/-- **The response-rate constraint, applied after the counting.** Outside the exceptional set of
`LossBeats q λ f s`, every budget-`q` lossy strategy whose mean probability of `⊥` is at least
`1 - η - ξ` is Correct with mean probability at most `s - λ(1 - η - ξ)` (unconditional). -/
theorem avgLossCorrect_le_of_not_lossBeats {q : ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam)
    {f : X → Y → Bool} {s : ℝ} (hf : ¬ LossBeats q lam f s) {p : BoundedWorkspacePartition q}
    (S : LossAtBudget X Y q p) {η ξ : ℝ} (hb : 1 - η - ξ ≤ S.avgLossBoth) :
    S.avgLossCorrect f ≤ s - lam * (1 - η - ξ) := by
  have h : S.avgLossScore f lam ≤ s := not_lt.mp fun h => hf ⟨p, S, h⟩
  rw [S.avgLossScore_eq] at h
  nlinarith

/-- **Checked example near the loss threshold `η = 0.53`** (`λ = 1/√2`, value `β`). If
`2q + 19 ≤ n`, then `Pr_f[some q-qubit lossy strategy has mean `correct + both/√2` > 0.862]
≤ exp(-2^(2n)/20000)`. Split `δ = 1/12000`, `η = 1639/200000`, `ln 24001 ≤ 11`; the check is
`44/2^19 + 45/4^19 ≤ 2 (1639/200000)² - 1/20000`. -/
theorem uniformFunctionProb_randomLossBeats_example {n q : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 19 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => LossBeats q (Real.sqrt 2)⁻¹ f (862 / 1000)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 20000)) := by
  have hlam : Real.log (1 + 2 / (1 / 12000 : ℝ)) ≤ 11 := by
    norm_num
    exact log_le_of_le_exp_one_pow (by norm_num) 11 (by norm_num)
  have hb := beta_le_853555
  have hv : lossValue (Real.sqrt 2)⁻¹ = beta := by
    unfold lossValue
    have h1 : (1 + (Real.sqrt 2)⁻¹) / 2 = beta := rfl
    have h2 : (Real.sqrt 2)⁻¹ ≤ beta := by
      have := two_mul_inv_sqrt_two_le
      rw [beta]
      linarith
    rw [h1, max_self, max_eq_left h2]
  have hs : 0 ≤ (Real.sqrt 2)⁻¹ := inv_sqrt_two_pos.le
  have hs1 : (Real.sqrt 2)⁻¹ ≤ 1 := by
    have := two_mul_inv_sqrt_two_le
    linarith
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_lossBeatsAt (X := X) (Y := Y) hX hY q p hs hs1)
    (fun _ _ _ _ hs h => lossBeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 862 / 1000) (η := 1639 / 200000) (γ := 1 / 20000) (by rw [hv]; linarith)
    (by norm_num)
  exact h.trans_eq (by congr 1; ring)

theorem inv_sqrt_two_ge : (7071 / 10000 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) (by positivity), Real.sqrt_le_left (by norm_num)]
  norm_num

omit [DecidableEq X] [DecidableEq Y] in
/-- **The operational consequence of the example.** Outside its exceptional set, every
budget-`q` lossy strategy with mean `⊥` probability at least `0.47` (response rate at most `0.53`)
is Correct with mean probability at most `0.5297`, below `0.53`, the mean Correct probability of
an honest prover with transmission `0.53` and no error. -/
theorem avgLossCorrect_le_example {q : ℕ} {f : X → Y → Bool}
    (hf : ¬ LossBeats q (Real.sqrt 2)⁻¹ f (862 / 1000)) {p : BoundedWorkspacePartition q}
    (S : LossAtBudget X Y q p) (hb : 47 / 100 ≤ S.avgLossBoth) :
    S.avgLossCorrect f ≤ 5297 / 10000 := by
  have h := avgLossCorrect_le_of_not_lossBeats inv_sqrt_two_pos.le hf S (η := 53 / 100) (ξ := 0)
    (by linarith)
  have := inv_sqrt_two_ge
  nlinarith

end BoundedWorkspace

end NLQC.Core
