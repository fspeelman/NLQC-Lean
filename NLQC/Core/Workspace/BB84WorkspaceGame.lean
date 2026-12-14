module

public import NLQC.Core.Games.BB84MoEGame
public import NLQC.Core.Workspace.BoundedWorkspaceAdapter
public import NLQC.Core.Games.QuantumCloningGame

@[expose] public section

/-!
# BB84 and routing game bounds for bounded-workspace strategies
-/

namespace NLQC.Core.BB84Game

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BoundedWorkspace
open scoped ComplexOrder Kronecker

/-! ### Channel decoders -/

section Dual

variable {ι κ O : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype O]

/-- **Heisenberg picture for POVMs**: a POVM measured after a channel `Φ` is the POVM
`Φ†(E_o)`. -/
theorem exists_dualPOVM (E : FinitePOVM κ O) {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : IsChannel Φ) :
    ∃ P : FinitePOVM ι O, ∀ o X, trace (E.effect o * Φ X) = trace (P.effect o * X) := by
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  refine ⟨⟨fun o => Fᴴ * (E.effect o ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * F,
    fun o => ((E.positive o).kronecker PosSemidef.one).conjTranspose_mul_mul_same F, ?_⟩,
    fun o X => ?_⟩
  · show ∑ o, Fᴴ * (E.effect o ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * F = 1
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← sum_kronecker, E.normalized, one_kronecker_one,
      Matrix.mul_one]
    exact hF
  · rw [channelOf_apply, trace_mul_ptraceB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]

end Dual

section Trace

variable {A B R X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [Fintype X]

/-- `Tr[Π ((X ⊗ Y) ⊗ Z)] = Σ_x Tr(P_x X) Tr(Q_x Y) Tr(F_x Z)`. -/
theorem trace_guessOp_mul_kronecker (F : X → Matrix R R ℂ) (P : FinitePOVM A X)
    (Q : FinitePOVM B X) (M : Matrix A A ℂ) (N : Matrix B B ℂ) (Z : Matrix R R ℂ) :
    trace (guessOp F P Q * ((M ⊗ₖ N) ⊗ₖ Z)) =
      ∑ x, trace (P.effect x * M) * trace (Q.effect x * N) * trace (F x * Z) := by
  simp only [guessOp, Finset.sum_mul, trace_sum, ← mul_kronecker_mul, trace_kronecker]

end Trace

/-- The computational-basis readout of a qubit. -/
noncomputable def compPOVM : FinitePOVM (Fin 2) (Fin 2) :=
  rankOnePOVM (qubitBasis false) (pureState_qubitBasis_sum false)

/-- **The BB84 test is the winning operator of computational readouts**:
`bb84Test θ = Σ_b (|b⟩⟨b| ⊗ |b⟩⟨b|) ⊗ |θ_b⟩⟨θ_b|`. -/
theorem bb84Test_eq_bb84GuessOp (θ : Bool) : bb84Test θ = bb84GuessOp θ compPOVM compPOVM := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [bb84Test, bb84GuessOp, guessOp, compPOVM, bb84Effect, Matrix.sum_apply,
      kroneckerMap_apply, pureState, vecMulVec_apply, qubitBasis, compVec, Fin.sum_univ_two]

theorem isEffect_bb84Test (θ : Bool) : IsEffect (bb84Test θ) := by
  rw [bb84Test_eq_bb84GuessOp]
  exact isEffect_bb84GuessOp θ _ _

section ChannelTest

open CloningGame

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The BB84 test after channel decoders**: Alice and Bob apply channels `A → qubit`,
`B → qubit` (`CloningGame.Recovery`, arbitrary Stinespring environments) and both outputs are
read out in the computational basis; the referee measures in basis `θ`. -/
noncomputable def channelTest (θ : Bool) (d : Recovery (Fin 2) A B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (bb84Test θ) (kronMap (kronMap d.1.1 d.2.1) LinearMap.id ρ)

/-- **Channel decoders reduce to POVM decoders**: with the dual POVMs of the two readouts,
the channel test equals the POVM test for both bases. -/
theorem channelTest_eq_povmTest (θ : Bool) (d : Recovery (Fin 2) A B)
    {P : FinitePOVM A (Fin 2)} {Q : FinitePOVM B (Fin 2)}
    (hP : ∀ o M, trace (compPOVM.effect o * d.1.1 M) = trace (P.effect o * M))
    (hQ : ∀ o N, trace (compPOVM.effect o * d.2.1 N) = trace (Q.effect o * N))
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    channelTest θ d ρ = povmTest θ (P, Q) ρ := by
  let L₁ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (bb84Test θ)) ∘ₗ
      kronMap (kronMap d.1.1 d.2.1) LinearMap.id
  let L₂ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (bb84GuessOp θ P Q))
  have h : L₁ = L₂ := linearMap_ext_kronecker₃ fun M N Z => by
    simp only [L₁, L₂, LinearMap.comp_apply, kronMap_kronecker, LinearMap.id_apply,
      LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, bb84Test_eq_bb84GuessOp,
      bb84GuessOp, trace_guessOp_mul_kronecker, hP, hQ]
  exact congrArg Complex.re (LinearMap.congr_fun h ρ)

/-- Every channel decoder has a POVM decoder with the same success in both bases. -/
theorem exists_povmDecoder (d : Recovery (Fin 2) A B) :
    ∃ d' : POVMDecoder A B, ∀ θ ρ, channelTest θ d ρ = povmTest θ d' ρ := by
  obtain ⟨P, hP⟩ := exists_dualPOVM compPOVM d.1.2
  obtain ⟨Q, hQ⟩ := exists_dualPOVM compPOVM d.2.2
  exact ⟨(P, Q), fun θ ρ => channelTest_eq_povmTest θ d hP hQ ρ⟩

theorem isDecoderTest_channelTest (θ : Bool) :
    IsDecoderTest (channelTest (A := A) (B := B) θ) :=
  isDecoderTest_channelScore (isEffect_bb84Test θ) fun d => isChannel_recovery d.1.2 d.2.2

/-- **The sharp BB84 bound for channel decoders**: for every density matrix `ρ` on
`(A × B) × R` and all channel decoders chosen separately for each basis,
`(p_0 + p_1)/2 ≤ β`; the optimized scores satisfy the same mean bound, lie in `[0, 1]` and are
1-Lipschitz in the trace distance. -/
theorem isTwoTargetGameBound_channelTest :
    IsTwoTargetGameBound (channelTest (A := A) (B := B)) beta := by
  refine IsTwoTargetGameBound.of_forall isDecoderTest_channelTest
    (half_lt_beta.le.trans' (by norm_num)) fun ρ hρ hρ1 d₀ d₁ => ?_
  obtain ⟨d₀', h₀⟩ := exists_povmDecoder d₀
  obtain ⟨d₁', h₁⟩ := exists_povmDecoder d₁
  rw [h₀, h₁]
  exact isTwoTargetGameBound_povmTest.mean_le hρ hρ1 d₀' d₁'

theorem optScore_channelTest_mean_le {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (optScore (channelTest false) ρ + optScore (channelTest true) ρ) / 2 ≤ beta :=
  isTwoTargetGameBound_channelTest.optScore_mean_le ρ hρ hρ1

end ChannelTest

end NLQC.Core.BB84Game

/-! ### The routing instance -/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Core.DecoderScore

variable {Q A B : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B]

/-- **The routing (cloning) game bound** (In the two-target interface): for every
pre-decoding state, `(s_A(ρ) + s_B(ρ))/2 ≤ (1 + 1/d)/2` for the recovery-optimized Bell-test
scores. -/
theorem isTwoTargetGameBound_successTest [Nonempty Q] :
    IsTwoTargetGameBound (successTest (Q := Q) (A := A) (B := B))
      ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) := by
  refine ⟨isDecoderTest_successTest, fun ρ hρ hρ1 => ?_⟩
  have h := optSuccess_add_le (A := A) (B := B) hρ hρ1
  unfold optSuccess at h
  linarith

/-- **Qubit routing**: the two-target bound `3/4`. -/
theorem isTwoTargetGameBound_successTest_qubit :
    IsTwoTargetGameBound (successTest (Q := Fin 2) (A := A) (B := B)) (3 / 4) := by
  have h := isTwoTargetGameBound_successTest (Q := Fin 2) (A := A) (B := B)
  norm_num at h
  exact h

end NLQC.Core.CloningGame

/-! ### The adapter to bounded-workspace strategies -/

namespace NLQC.Core.BB84Game

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BoundedWorkspace
open scoped ComplexOrder Kronecker

section Adapter

variable {X Y KA MA KB MB OA OB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [Fintype OA] [Fintype OB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [DecidableEq OA] [DecidableEq OB]

/-- The first stage and the exchange: `ρ ↦ Ex (U_x ⊗ V_y) ρ (U_x ⊗ V_y)† Ex†`, from the
workspaces `(K_A × M_A) × (K_B × M_B)` to the decoders' inputs `(K_A × M_B) × (K_B × M_A)`. -/
noncomputable def exchangeStage (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) : Matrix ((KA × MA) × (KB × MB)) ((KA × MA) × (KB × MB)) ℂ →ₗ[ℂ]
      Matrix ((KA × MB) × (KB × MA)) ((KA × MB) × (KB × MA)) ℂ :=
  (reindexMap (exchangeEquiv KA MA KB MB).symm).comp (adConj (S.encA x ⊗ₖ S.encB y))

theorem isChannel_exchangeStage (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) : IsChannel (exchangeStage S x y) :=
  (isChannel_reindexMap _).comp (isChannel_adConj ((S.encA_unitary x).kronecker
    (S.encB_unitary y)))

/-- **The post-exchange (pre-decoding) state** on `((K_A × M_B) × (K_B × M_A)) × R` for an
initial density matrix `ρ`. -/
noncomputable def postExchangeState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    Matrix (((KA × MB) × (KB × MA)) × Fin 2) (((KA × MB) × (KB × MA)) × Fin 2) ℂ :=
  kronMap (exchangeStage S x y) LinearMap.id ρ

theorem posSemidef_postExchangeState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB)
    (x : X) (y : Y) {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2)
      (((KA × MA) × (KB × MB)) × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (postExchangeState S x y ρ).PosSemidef :=
  ((isChannel_exchangeStage S x y).kronMap isChannel_id).posSemidef hρ

theorem trace_postExchangeState (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB)
    (x : X) (y : Y) (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2)
      (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    trace (postExchangeState S x y ρ) = trace ρ :=
  ((isChannel_exchangeStage S x y).kronMap isChannel_id).trace_eq ρ

/-- The strategy's final decoders on input `(x, y)` as channels (environments discarded). -/
noncomputable def finalDecoder (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) :
    {𝒜 : Matrix (KA × MB) (KA × MB) ℂ →ₗ[ℂ] Matrix OA OA ℂ // IsChannel 𝒜} ×
      {ℬ : Matrix (KB × MA) (KB × MA) ℂ →ₗ[ℂ] Matrix OB OB ℂ // IsChannel ℬ} :=
  (⟨channelOf (S.decA x y), isChannel_channelOf (S.decA_isometry x y)⟩,
    ⟨channelOf (S.decB x y), isChannel_channelOf (S.decB_isometry x y)⟩)

/-- **The final state is the decoders applied to the post-exchange state.** -/
theorem finalStateOf_eq_kronMap (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.finalStateOf x y ρ = kronMap (kronMap (finalDecoder S x y).1.1 (finalDecoder S x y).2.1)
      LinearMap.id (postExchangeState S x y ρ) := by
  have hc : S.channel x y =
      (kronMap (channelOf (S.decA x y)) (channelOf (S.decB x y))).comp (exchangeStage S x y) :=
    rfl
  have hid : (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) =
      LinearMap.id.comp LinearMap.id := rfl
  rw [BoundedWorkspaceStrategy.finalStateOf, ← kronMap_id_right, hc, hid, kronMap_comp]
  rfl

theorem routeTest_eq_targetProj (b : Bool) : routeTest b = CloningGame.targetProj (Fin 2) b := by
  cases b <;>
  · ext ⟨⟨o, o'⟩, r⟩ ⟨⟨u, u'⟩, s⟩
    simp [routeTest, CloningGame.projA, CloningGame.projB]

variable (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)

/-- **BB84 success is a channel-decoder test of the post-exchange state.** -/
theorem bb84SuccessOf_eq_channelTest (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.bb84SuccessOf f x y ρ =
      channelTest (f x y) (finalDecoder S x y) (postExchangeState S x y ρ) := by
  rw [BoundedWorkspaceStrategy.bb84SuccessOf, finalStateOf_eq_kronMap]
  rfl

/-- **Routing success is a recovery test of the post-exchange state.** -/
theorem routeSuccessOf_eq_successTest (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.routeSuccessOf f x y ρ =
      CloningGame.successTest (f x y) (finalDecoder S x y) (postExchangeState S x y ρ) := by
  rw [BoundedWorkspaceStrategy.routeSuccessOf, finalStateOf_eq_kronMap, routeTest_eq_targetProj]
  rfl

/-- The BB84 success is at most the decoder-optimized score of the post-exchange state. -/
theorem bb84SuccessOf_le_optScore (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.bb84SuccessOf f x y ρ ≤ optScore (channelTest (f x y)) (postExchangeState S x y ρ) := by
  rw [bb84SuccessOf_eq_channelTest]
  exact (isDecoderTest_channelTest _).le_optScore _ _

/-- The routing success is at most the recovery-optimized score of the post-exchange state. -/
theorem routeSuccessOf_le_optScore (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.routeSuccessOf f x y ρ ≤
      optScore (CloningGame.successTest (f x y)) (postExchangeState S x y ρ) := by
  rw [routeSuccessOf_eq_successTest]
  exact (CloningGame.isDecoderTest_successTest _).le_optScore _ _

/-- **Average BB84 success against the score table** `a (x, y) θ = s_θ(σ_{xy})` of the
post-exchange states; the table has entries in `[0, 1]` and mean `≤ β`
(`isTwoTargetGameBound_channelTest`, `IsTwoTargetGameBound.scoreTable_mean_le`). -/
theorem avgBB84SuccessOf_le_scoreTable [Fintype X] [Fintype Y]
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.avgBB84SuccessOf f ρ ≤ inputAverage fun x y =>
      IsTwoTargetGameBound.scoreTable channelTest
        (fun p : X × Y => postExchangeState S p.1 p.2 ρ) (x, y) (f x y) := by
  unfold BoundedWorkspaceStrategy.avgBB84SuccessOf inputAverage
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    bb84SuccessOf_le_optScore S f x y ρ) (by positivity)

/-- **Average routing success against the score table** of the post-exchange states (mean
`≤ 3/4`, `CloningGame.isTwoTargetGameBound_successTest_qubit`). -/
theorem avgRouteSuccessOf_le_scoreTable [Fintype X] [Fintype Y]
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.avgRouteSuccessOf f ρ ≤ inputAverage fun x y =>
      IsTwoTargetGameBound.scoreTable CloningGame.successTest
        (fun p : X × Y => postExchangeState S p.1 p.2 ρ) (x, y) (f x y) := by
  unfold BoundedWorkspaceStrategy.avgRouteSuccessOf inputAverage
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    routeSuccessOf_le_optScore S f x y ρ) (by positivity)

/-- **Two bases on the same first stage**: strategies `S`, `S'` with the same first-stage
unitaries on input `(x, y)` (any decoders), asked in different bases (`f x y ≠ f' x y`), satisfy
`p + p' ≤ 1 + 1/√2` from every initial density matrix. -/
theorem bb84SuccessOf_add_le (S' : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f' : X → Y → Bool) {x : X} {y : Y} (hA : S.encA x = S'.encA x) (hB : S.encB y = S'.encB y)
    (hf : f x y ≠ f' x y)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    S.bb84SuccessOf f x y ρ + S'.bb84SuccessOf f' x y ρ ≤ 1 + (Real.sqrt 2)⁻¹ := by
  have hst : postExchangeState S' x y ρ = postExchangeState S x y ρ := by
    simp only [postExchangeState, exchangeStage, hA, hB]
  rw [bb84SuccessOf_eq_channelTest, bb84SuccessOf_eq_channelTest, hst]
  have hσ := posSemidef_postExchangeState S x y hρ
  have hσ1 : trace (postExchangeState S x y ρ) = 1 := by
    rw [trace_postExchangeState, hρ1]
  have h := isTwoTargetGameBound_channelTest.mean_le hσ hσ1
  have hb : 2 * beta = 1 + (Real.sqrt 2)⁻¹ := by rw [beta]; ring
  have h₀ := h (finalDecoder S x y) (finalDecoder S' x y)
  have h₁ := h (finalDecoder S' x y) (finalDecoder S x y)
  cases hfx : f x y <;> cases hfx' : f' x y
  · exact absurd (hfx.trans hfx'.symm) hf
  · linarith
  · linarith
  · exact absurd (hfx.trans hfx'.symm) hf

end Adapter

/-! ### The Breidbart attack -/

section Breidbart

/-- The Breidbart basis `|φ_0⟩ = (cos(π/8), sin(π/8))`, `|φ_1⟩ = (-sin(π/8), cos(π/8))`. -/
noncomputable def breidbartBasis : Fin 2 → Fin 2 → ℂ :=
  ![![(breidbartCos : ℂ), (breidbartSin : ℂ)], ![-(breidbartSin : ℂ), (breidbartCos : ℂ)]]

/-- Alice's coherent Breidbart measure-and-copy `|q⟩ ↦ Σ_c ⟨φ_c|q⟩ |c⟩_K |c⟩_M`. -/
noncomputable def breidbartCopy : Matrix (Fin 2 × Fin 2) (Fin 2 × Unit) ℂ :=
  fun p q => if p.1 = p.2 then breidbartBasis p.1 q.1 else 0

theorem isIsometry_breidbartCopy : IsIsometry breidbartCopy := by
  have h' : (breidbartCos : ℂ) * breidbartCos + (breidbartSin : ℂ) * breidbartSin = 1 := by
    exact_mod_cast (show breidbartCos * breidbartCos + breidbartSin * breidbartSin = 1 by
      nlinarith [breidbartCos_sq_add_sin_sq])
  unfold IsIsometry
  ext ⟨q, u⟩ ⟨q', u'⟩
  fin_cases q <;> fin_cases q' <;>
    simp [breidbartCopy, breidbartBasis, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.conj_ofReal] <;>
    first | ring1 | linear_combination h'

variable (X Y : Type)

/-- **The Breidbart attack** as a classically controlled LOSQC protocol without pre-shared
entanglement: Alice measures the intercepted qubit coherently in the Breidbart basis, keeps the
outcome and sends a copy to Bob; both output it, for every input. -/
noncomputable def breidbartProtocol : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) where
  RA := Unit
  RB := Unit
  KA := Fin 2
  KB := Unit
  MA := Fin 2
  MB := Unit
  EA := Unit
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := breidbartCopy
  encB _ := 1
  decA _ _ := 1
  decB _ _ := (1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix (Equiv.prodPUnit _) (Equiv.punitProd _)
  encA_isometry _ := isIsometry_breidbartCopy
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one
  decB_isometry _ _ := isIsometry_one.submatrix_equiv _ _

/-- The global isometry of the Breidbart attack, `|q⟩ ↦ Σ_c ⟨φ_c|q⟩ |c c⟩`. -/
noncomputable def breidbartGlobal : Matrix ((Fin 2 × Fin 2) × (Unit × Unit)) (Fin 2 × Unit) ℂ :=
  fun p q => if p.1.1 = p.1.2 then breidbartBasis p.1.1 q.1 else 0

theorem breidbartGlobal_eq :
    globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ)) breidbartCopy
      (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ)
      ((1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix (Equiv.prodPUnit _) (Equiv.punitProd _)) =
      breidbartGlobal := by
  ext ⟨⟨o, o'⟩, ⟨e, e'⟩⟩ ⟨q, u⟩
  simp [globalIsometryRegrouped, globalIsometry, decoder, encodedState, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, exchangeMatrix, insertResource, breidbartCopy,
    breidbartGlobal, Matrix.one_apply]
  fin_cases o <;> fin_cases o' <;> simp

theorem channel_breidbartProtocol (x : X) (y : Y) :
    (breidbartProtocol X Y).channel x y = channelOf breidbartGlobal := by
  show channelOf (globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ)) breidbartCopy
      (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ)
      ((1 : Matrix (Fin 2) (Fin 2) ℂ).submatrix (Equiv.prodPUnit _) (Equiv.punitProd _))) = _
  rw [breidbartGlobal_eq]

/-- **Each BB84 state is identified with probability `cos²(π/8)`**:
`⟨b b| Φ(|θ_b⟩⟨θ_b|) |b b⟩ = |⟨φ_b|θ_b⟩|² = β`. -/
theorem re_channelOf_breidbartGlobal (θ : Bool) (b : Fin 2) :
    (channelOf breidbartGlobal (bb84State θ b) (b, b) (b, b)).re = beta := by
  have hc := breidbartCos_sq
  have hs := breidbartSin_sq
  have hcs := breidbartCos_mul_sin
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, h2]; norm_num
  rw [beta_eq]
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Fintype.sum_prod_type, bb84State,
    bb84Vec, vecMulVec_apply, breidbartGlobal, conjTranspose_apply]
  cases θ <;> fin_cases b <;>
    simp [bb84Vec, breidbartBasis, qubitBasis, compVec, hadVec, Fin.sum_univ_two,
      ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg] <;>
    nlinarith

/-- **The Breidbart attack succeeds with probability `β` in both bases.** -/
theorem bb84ChannelSuccess_breidbartProtocol (x : X) (y : Y) (θ : Bool) :
    bb84ChannelSuccess ((breidbartProtocol X Y).channel x y) θ = beta := by
  rw [bb84ChannelSuccess, channel_breidbartProtocol, Fin.sum_univ_two,
    re_channelOf_breidbartGlobal, re_channelOf_breidbartGlobal]
  ring

/-- Alice's input qubit placed in her two-qubit workspace (the copy register starts in `|0⟩`). -/
def breidbartEmbA : Fin 2 × Unit ↪ Fin 2 × Fin 2 :=
  ⟨fun p => (p.1, 0), fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Subsingleton.elim _ _)⟩

/-- **The Breidbart attack as a bounded coherent-workspace strategy**: the charged dilation
(`BoundedWorkspaceStrategy.ofControlledNLQC`) of `breidbartProtocol`, with Alice's workspace
`K_A × M_A = Fin 2 × Fin 2` (input and copy qubits) and Bob's trivial workspace; its initial
state is the Bell input on the intercepted qubit and the referee's qubit. -/
noncomputable def breidbartStrategy :
    BoundedWorkspaceStrategy X Y (Fin 2) (Fin 2) Unit Unit (Fin 2) (Fin 2) :=
  BoundedWorkspaceStrategy.ofControlledNLQC (breidbartProtocol X Y) breidbartEmbA
    (Function.Embedding.refl _)

/-- **The Breidbart strategy attains `β` on every input, for every `f`.** -/
theorem bb84Success_breidbartStrategy [Fintype X] [Fintype Y] (f : X → Y → Bool) (x : X)
    (y : Y) : (breidbartStrategy X Y).bb84Success f x y = beta := by
  exact (BoundedWorkspaceStrategy.bb84Success_ofControlledNLQC (breidbartProtocol X Y)
    breidbartEmbA (Function.Embedding.refl _) f x y).trans
      (bb84ChannelSuccess_breidbartProtocol X Y x y (f x y))

theorem avgBB84Success_breidbartStrategy [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) : (breidbartStrategy X Y).avgBB84Success f = beta := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [BoundedWorkspaceStrategy.avgBB84Success, inputAverage]
  simp only [bb84Success_breidbartStrategy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Breidbart

end NLQC.Core.BB84Game
