module

public import NLQC.Core.Protocols.ParallelBB84Game
public import NLQC.Core.Protocols.LabelGameBound
public import NLQC.Core.Workspace.WorkspaceNet
public import NLQC.Core.Workspace.RandomWorkspaceCounting
public import NLQC.Math.FiniteAlphabetScoreCounting

@[expose] public section

/-!
# Parallel f-BB84 against bounded quantum workspaces
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

namespace BB84Game

/-! ### The common-answer operator is an effect -/

section Effect

variable {A B R X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

omit [Fintype A] [Fintype B] [DecidableEq X] in
/-- `Σ_x M_x ⊗ F_x` is an effect when every `M_x` is an effect and `F` is a POVM. -/
theorem isEffect_sum_kron_of_isEffect {M : X → Matrix (A × B) (A × B) ℂ}
    (hM : ∀ x, IsEffect (M x)) (F : FinitePOVM R X) :
    IsEffect (∑ x, M x ⊗ₖ F.effect x) := by
  refine ⟨posSemidef_sum _ fun x _ => (hM x).1.kronecker (F.positive x), ?_⟩
  have h : 1 - ∑ x, M x ⊗ₖ F.effect x = ∑ x, (1 - M x) ⊗ₖ F.effect x := by
    simp only [parallel_sub_kronecker, Finset.sum_sub_distrib]
    rw [← kronecker_sum, F.normalized, one_kronecker_one]
  rw [h]
  exact posSemidef_sum _ fun x _ => (hM x).2.kronecker (F.positive x)

/-- `Σ_{a' ∈ S} P_{a'} ⊗ Q_{a'}` is an effect: both attackers answer `a' ∈ S`. -/
theorem isEffect_sum_filter_kron (P : FinitePOVM A X) (Q : FinitePOVM B X) (S : Finset X) :
    IsEffect (∑ a ∈ S, P.effect a ⊗ₖ Q.effect a) := by
  refine ⟨posSemidef_sum _ fun a _ => (P.positive a).kronecker (Q.positive a), ?_⟩
  have h : 1 - ∑ a ∈ S, P.effect a ⊗ₖ Q.effect a =
      ∑ a, P.effect a ⊗ₖ (1 - if a ∈ S then Q.effect a else 0) := by
    have hk : ∀ a, P.effect a ⊗ₖ (if a ∈ S then Q.effect a else 0) =
        if a ∈ S then P.effect a ⊗ₖ Q.effect a else 0 := fun a => by
      split_ifs <;> simp
    simp only [parallel_kronecker_sub, Finset.sum_sub_distrib, hk]
    rw [← sum_kronecker, P.normalized, one_kronecker_one, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h]
  refine posSemidef_sum _ fun a _ => (P.positive a).kronecker ?_
  split_ifs
  · exact posSemidef_one_sub_effect Q a
  · rw [sub_zero]
    exact PosSemidef.one

end Effect

section Test

variable {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The `n`-qubit referee basis `θ` as a POVM. -/
noncomputable def parallelBB84POVM (θ : Fin n → Bool) :
    FinitePOVM (Fin n → Fin 2) (Fin n → Fin 2) :=
  rankOnePOVM (parallelBB84Vec θ) (sum_pureState_parallelBB84Vec θ)

theorem isEffect_sameAnswerBB84GuessOp (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) (r : ℕ) :
    IsEffect (sameAnswerBB84GuessOp θ P Q r) :=
  isEffect_sum_kron_of_isEffect (fun _ => isEffect_sum_filter_kron P Q _) (parallelBB84POVM θ)

variable (A B) in
/-- A pair of POVM decoders with outcomes `{0,1}^n`. -/
abbrev ParallelDecoder (n : ℕ) : Type :=
  FinitePOVM A (Fin n → Fin 2) × FinitePOVM B (Fin n → Fin 2)

variable (n) in
/-- **The parallel f-BB84 decoder test** (`eq:w_S`): basis string `θ`, decoders `d`, common answer
within Hamming distance `r`. -/
noncomputable def sameAnswerTest (r : ℕ) (θ : Fin n → Bool) (d : ParallelDecoder A B n)
    (ρ : Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ) : ℝ :=
  effectScore (sameAnswerBB84GuessOp θ d.1 d.2 r) ρ

theorem isDecoderTest_sameAnswerTest (r : ℕ) (θ : Fin n → Bool) :
    IsDecoderTest (sameAnswerTest (A := A) (B := B) n r θ) :=
  fun d => ⟨_, isEffect_sameAnswerBB84GuessOp θ d.1 d.2 r, fun _ => rfl⟩

/-- **The parallel BB84 label-game bound** (TFKW `th:perfect`/`th:gen` through `lemma:w_FS`): for
every density matrix, the optimized common-answer scores satisfy
`2^{-n} Σ_θ s_θ(ρ) ≤ |B_r| β^n`. -/
theorem isLabelGameBound_sameAnswerTest (r : ℕ) :
    IsLabelGameBound (sameAnswerTest (A := A) (B := B) n r)
      ((errorPatterns n r).card * beta ^ n) := by
  refine IsLabelGameBound.of_forall (isDecoderTest_sameAnswerTest r)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (half_lt_beta.le.trans' (by norm_num)) n))
    fun ρ hρ hρ1 g => ?_
  have h := sameAnswerBB84Score_mean_le hρ hρ1 (fun θ => (g θ).1) (fun θ => (g θ).2) r
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact h

/-- Error-free acceptance (`r = 0`) is the perfect-guessing operator. -/
theorem sameAnswerBB84GuessOp_zero (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) :
    sameAnswerBB84GuessOp θ P Q 0 = parallelBB84GuessOp θ P Q := by
  rw [sameAnswerBB84GuessOp_eq_sum, errorPatterns_zero, Finset.sum_singleton]
  have hP : shiftPOVM P 0 = P := by cases P; simp [shiftPOVM]
  have hQ : shiftPOVM Q 0 = Q := by cases Q; simp [shiftPOVM]
  rw [hP, hQ]

end Test

end BB84Game

/-! ### Strategies with an arbitrary referee system -/

namespace ParallelWorkspace

section PreDecoding

variable {R KA MA KB MB : Type} [Fintype R] [DecidableEq R] [Fintype KA] [Fintype MA]
  [Fintype KB] [Fintype MB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

variable (R KA MA KB MB) in
/-- The fixed exchange of the message registers, extended by the referee's system `R`. -/
def preEquiv : ((KA × MB) × (KB × MA)) × R ≃ ((KA × MA) × (KB × MB)) × R :=
  Equiv.prodCongr (exchangeEquiv KA MA KB MB) (Equiv.refl R)

/-- **The pre-decoding vector** `((U ⊗ V) ⊗ 1_R)ψ` after the exchange, on
`((K_A × M_B) × (K_B × M_A)) × R`. -/
noncomputable def preVec (U : Matrix (KA × MA) (KA × MA) ℂ) (V : Matrix (KB × MB) (KB × MB) ℂ)
    (ψ : ((KA × MA) × (KB × MB)) × R → ℂ) : ((KA × MB) × (KB × MA)) × R → ℂ :=
  (((U ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) ∘ preEquiv R KA MA KB MB

theorem isUnitVector_preVec {U : Matrix (KA × MA) (KA × MA) ℂ}
    {V : Matrix (KB × MB) (KB × MB) ℂ} {ψ : ((KA × MA) × (KB × MB)) × R → ℂ}
    (hU : IsIsometry U) (hV : IsIsometry V) (hψ : IsUnitVector ψ) :
    IsUnitVector (preVec U V ψ) := by
  rw [isUnitVector_iff_vecNorm, preVec, vecNorm_comp_equiv, ← isUnitVector_iff_vecNorm,
    isUnitVector_iff_star_dotProduct_self]
  have hM : IsIsometry ((U ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) :=
    (hU.kronecker hV).kronecker isIsometry_one
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show _ = (1 : Matrix _ _ ℂ) from hM,
    vecMul_one]
  exact (isUnitVector_iff_star_dotProduct_self ψ).mp hψ

/-- **Telescoping**: `‖φ(U, V, ψ) - φ(U', V', ψ')‖ ≤ ‖ψ - ψ'‖ + ‖U - U'‖ + ‖V - V'‖`. -/
theorem vecNorm_preVec_sub_le {U U' : Matrix (KA × MA) (KA × MA) ℂ}
    {V V' : Matrix (KB × MB) (KB × MB) ℂ} {ψ ψ' : ((KA × MA) × (KB × MB)) × R → ℂ}
    (hU : IsIsometry U) (hV : IsIsometry V) (hU' : IsIsometry U') (hψ' : IsUnitVector ψ') :
    vecNorm (preVec U V ψ - preVec U' V' ψ') ≤
      vecNorm (ψ - ψ') + opNorm (U - U') + opNorm (V - V') := by
  have h : preVec U V ψ - preVec U' V' ψ' =
      (((U ⊗ₖ V) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ - ((U' ⊗ₖ V') ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ') ∘
        preEquiv R KA MA KB MB := rfl
  rw [h, vecNorm_comp_equiv]
  exact vecNorm_kronecker_mulVec_sub_le hU.opNorm_le_one hV.opNorm_le_one hU'.opNorm_le_one
    ψ ψ' (vecNorm_of_isUnitVector hψ').le

end PreDecoding

/-- **A bounded-workspace strategy with referee system `R`** (Escolà-Farràs–Speelman, the general
attack on `QPV^{f,m}_BB84`): an arbitrary unit vector on `((K_A × M_A) × (K_B × M_B)) × R`,
first-stage unitaries `U_x`, `V_y` on the whole (charged) workspaces, the fixed exchange of `M_A`
and `M_B`, and a decoder `dec x y : D` (for BB84: POVMs `A^{xy}`, `B^{xy}`). -/
structure Strategy (X Y R KA MA KB MB D : Type) [Fintype R] [Fintype KA] [Fintype MA]
    [Fintype KB] [Fintype MB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB]
    [DecidableEq MB] where
  state : ((KA × MA) × (KB × MB)) × R → ℂ
  state_unit : IsUnitVector state
  encA : X → Matrix (KA × MA) (KA × MA) ℂ
  encB : Y → Matrix (KB × MB) (KB × MB) ℂ
  encA_unitary : ∀ x, IsIsometry (encA x)
  encB_unitary : ∀ y, IsIsometry (encB y)
  dec : X → Y → D

section Success

variable {X Y R KA MA KB MB D Z : Type} [Fintype X] [Fintype Y] [Fintype R] [DecidableEq R]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB] [DecidableEq KA] [DecidableEq MA]
  [DecidableEq KB] [DecidableEq MB]

/-- The pure pre-decoding state on input `(x, y)`. -/
noncomputable def Strategy.preState (S : Strategy X Y R KA MA KB MB D) (i : X × Y) :
    Matrix (((KA × MB) × (KB × MA)) × R) (((KA × MB) × (KB × MA)) × R) ℂ :=
  vecMulVec (preVec (S.encA i.1) (S.encB i.2) S.state)
    (star (preVec (S.encA i.1) (S.encB i.2) S.state))

/-- **The success on input `i = (x, y)`** for a label function `f : X × Y → Z` and decoder tests
`s z`: the decoder `dec x y` applied to the pre-decoding state on label `f (x, y)`. -/
noncomputable def Strategy.successAt
    (s : Z → D → Matrix (((KA × MB) × (KB × MA)) × R) (((KA × MB) × (KB × MA)) × R) ℂ → ℝ)
    (S : Strategy X Y R KA MA KB MB D) (f : X × Y → Z) (i : X × Y) : ℝ :=
  s (f i) (S.dec i.1 i.2) (S.preState i)

/-- **The average success** over uniform inputs `(x, y)`. -/
noncomputable def Strategy.avgSuccess
    (s : Z → D → Matrix (((KA × MB) × (KB × MA)) × R) (((KA × MB) × (KB × MA)) × R) ℂ → ℝ)
    (S : Strategy X Y R KA MA KB MB D) (f : X × Y → Z) : ℝ :=
  (∑ i, S.successAt s f i) / Fintype.card (X × Y)

end Success

/-! ### Nets of strategies and score tables -/

section Net

variable {X Y R KA MA KB MB D Z : Type} [Fintype X] [Fintype Y] [Fintype R] [DecidableEq R]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB] [DecidableEq KA] [DecidableEq MA]
  [DecidableEq KB] [DecidableEq MB] [Fintype Z]
  {s : Z → D → Matrix (((KA × MB) × (KB × MA)) × R) (((KA × MB) × (KB × MA)) × R) ℂ → ℝ}
  {b : ℝ}

variable (X Y R KA MA KB MB) in
/-- A net description: an initial state and first-stage matrices for every input. -/
abbrev Desc : Type :=
  ((((KA × MA) × (KB × MB)) × R) → ℂ) × (X → Matrix (KA × MA) (KA × MA) ℂ) ×
    (Y → Matrix (KB × MB) (KB × MB) ℂ)

/-- A description with a normalized state and unitary first-stage matrices. -/
def IsCentre (c : Desc X Y R KA MA KB MB) : Prop :=
  IsUnitVector c.1 ∧ (∀ x, IsIsometry (c.2.1 x)) ∧ ∀ y, IsIsometry (c.2.2 y)

/-- The pre-decoding vector of a description on input `i`. -/
noncomputable def descVec (c : Desc X Y R KA MA KB MB) (i : X × Y) :
    ((KA × MB) × (KB × MA)) × R → ℂ :=
  preVec (c.2.1 i.1) (c.2.2 i.2) c.1

variable (s) in
/-- **The score table of a description**: the decoder-optimized score `s_z` of its pure
pre-decoding state on input `i`. -/
noncomputable def descScore (c : Desc X Y R KA MA KB MB) (i : X × Y) (z : Z) : ℝ :=
  optScore (s z) (vecMulVec (descVec c i) (star (descVec c i)))

omit [Fintype X] [Fintype Y] in
theorem isUnitVector_descVec {c : Desc X Y R KA MA KB MB} (hc : IsCentre c) (i : X × Y) :
    IsUnitVector (descVec c i) :=
  isUnitVector_preVec (hc.2.1 i.1) (hc.2.2 i.2) hc.1

omit [Fintype X] [Fintype Y] in
theorem descScore_mem_Icc (hs : IsLabelGameBound s b) {c : Desc X Y R KA MA KB MB}
    (hc : IsCentre c) (i : X × Y) (z : Z) : descScore s c i z ∈ Set.Icc (0 : ℝ) 1 :=
  hs.optScore_mem_Icc (vecMulVec_star_self_posSemidef _)
    (trace_vecMulVec_star_self_of_isUnitVector (isUnitVector_descVec hc i)) z

omit [Fintype X] [Fintype Y] in
/-- **Per-input label mean `≤ b`** for a centre. -/
theorem descScore_mean_le (hs : IsLabelGameBound s b) {c : Desc X Y R KA MA KB MB}
    (hc : IsCentre c) (i : X × Y) : (∑ z, descScore s c i z) / Fintype.card Z ≤ b :=
  hs.optScore_mean_le _ (vecMulVec_star_self_posSemidef _)
    (trace_vecMulVec_star_self_of_isUnitVector (isUnitVector_descVec hc i))

omit [Fintype X] [Fintype Y] in
/-- **Continuity**: a strategy `δ`-close to a centre `c` (state in the Euclidean norm, first-stage
unitaries for `(x, y)` in the operator norm) has success at most `c`'s score plus `3δ`. -/
theorem successAt_le_descScore_add (hs : IsLabelGameBound s b)
    (S : Strategy X Y R KA MA KB MB D) (f : X × Y → Z) {c : Desc X Y R KA MA KB MB}
    (hc : IsCentre c) {δ : ℝ} (i : X × Y) (hψ : vecNorm (S.state - c.1) ≤ δ)
    (hU : opNorm (S.encA i.1 - c.2.1 i.1) ≤ δ) (hV : opNorm (S.encB i.2 - c.2.2 i.2) ≤ δ) :
    S.successAt s f i ≤ descScore s c i (f i) + 3 * δ := by
  set φ := preVec (S.encA i.1) (S.encB i.2) S.state
  set φ' := descVec c i
  have hφ : IsUnitVector φ := isUnitVector_preVec (S.encA_unitary i.1) (S.encB_unitary i.2)
    S.state_unit
  have hφ' : IsUnitVector φ' := isUnitVector_descVec hc i
  have htr : trace (vecMulVec φ (star φ)) = trace (vecMulVec φ' (star φ')) := by
    rw [trace_vecMulVec_star_self_of_isUnitVector hφ, trace_vecMulVec_star_self_of_isUnitVector hφ']
  have h1 : S.successAt s f i ≤ optScore (s (f i)) (vecMulVec φ (star φ)) :=
    (hs.isDecoderTest (f i)).le_optScore _ _
  have h2 := hs.abs_optScore_sub_le_traceDist (f i) htr
  have h3 := traceDist_vecMulVec_le_vecNorm_sub hφ hφ'
  have h4 : vecNorm (φ - φ') ≤ 3 * δ := by
    refine (vecNorm_preVec_sub_le (S.encA_unitary i.1) (S.encB_unitary i.2) (hc.2.1 i.1)
      hc.1).trans ?_
    linarith
  have h5 := le_abs_self (optScore (s (f i)) (vecMulVec φ (star φ)) -
    optScore (s (f i)) (vecMulVec φ' (star φ')))
  unfold descScore
  linarith

variable [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

omit [DecidableEq R] in
/-- **The net of strategies** (with referee system `R`): for `δ > 0` a finite family `C` of
centres with `|C| ≤ (1 + 2/δ)^(2|ι|) ((1 + 2/δ)^(2 d_A²))^|X| ((1 + 2/δ)^(2 d_B²))^|Y|`,
`ι = ((K_A × M_A) × (K_B × M_B)) × R`, such that every strategy is `δ`-close to some `c ∈ C`. -/
theorem exists_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (Desc X Y R KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × R)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsCentre c) ∧
      ∀ (S : Strategy X Y R KA MA KB MB D), ∃ c ∈ C,
        vecNorm (S.state - c.1) ≤ δ ∧ (∀ x, opNorm (S.encA x - c.2.1 x) ≤ δ) ∧
          ∀ y, opNorm (S.encB y - c.2.2 y) ≤ δ := by
  classical
  obtain ⟨FS, hFS, hFScard, hFSnet⟩ := exists_unitVector_net (((KA × MA) × (KB × MB)) × R) hδ
  obtain ⟨FA, hFA, hFAcard, hFAnet⟩ := exists_unitary_net (KA × MA) hδ
  obtain ⟨FB, hFB, hFBcard, hFBnet⟩ := exists_unitary_net (KB × MB) hδ
  refine ⟨FS ×ˢ (Fintype.piFinset fun _ : X => FA) ×ˢ (Fintype.piFinset fun _ : Y => FB),
    ?_, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ]
    push_cast
    rw [← mul_assoc]
    gcongr
  · intro c hc
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hc
    exact ⟨hFS _ hc.1, fun x => BoundedWorkspace.workspaceNet_isIsometry_of_mem (hFA _ (hc.2.1 x)),
      fun y => BoundedWorkspace.workspaceNet_isIsometry_of_mem (hFB _ (hc.2.2 y))⟩
  · intro S
    obtain ⟨w, hw, hwd⟩ := hFSnet S.state S.state_unit
    choose gA hgA hgAd using fun x => hFAnet (S.encA x)
      (BoundedWorkspace.workspaceNet_mem_unitaryGroup_of_isIsometry (S.encA_unitary x))
    choose gB hgB hgBd using fun y => hFBnet (S.encB y)
      (BoundedWorkspace.workspaceNet_mem_unitaryGroup_of_isIsometry (S.encB_unitary y))
    refine ⟨(w, gA, gB), ?_, hwd, hgAd, hgBd⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hw, hgA, hgB⟩

/-- **Score form of the net**: every strategy's average success is at most the average score of a
centre plus `3δ`. -/
theorem exists_net_avgSuccess_le (hs : IsLabelGameBound s b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (Desc X Y R KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × R)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsCentre c) ∧
      ∀ (S : Strategy X Y R KA MA KB MB D) (f : X × Y → Z), ∃ c ∈ C,
        S.avgSuccess s f ≤ (∑ i, descScore s c i (f i)) / Fintype.card (X × Y) + 3 * δ := by
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_net (X := X) (Y := Y) (R := R) (KA := KA) (MA := MA)
    (KB := KB) (MB := MB) (D := D) hδ
  refine ⟨C, hcard, hcen, fun S f => ?_⟩
  obtain ⟨c, hc, hψ, hU, hV⟩ := hnet S
  refine ⟨c, hc, ?_⟩
  have h : ∀ i, S.successAt s f i ≤ descScore s c i (f i) + 3 * δ := fun i =>
    successAt_le_descScore_add hs S f (hcen c hc) i hψ (hU i.1) (hV i.2)
  rw [Strategy.avgSuccess]
  rcases (Fintype.card (X × Y)).eq_zero_or_pos with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero, zero_add]
    positivity
  · have hN : (0 : ℝ) < Fintype.card (X × Y) := by exact_mod_cast hpos
    rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    calc ∑ i, S.successAt s f i ≤ ∑ i, (descScore s c i (f i) + 3 * δ) :=
          Finset.sum_le_sum fun i _ => h i
      _ = ∑ i, descScore s c i (f i) + 3 * δ * Fintype.card (X × Y) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Net

/-! ### Uniformly random label functions -/

section Prob

variable {X Y R KA MA KB MB D Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype R] [DecidableEq R] [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB] [Fintype Z] [DecidableEq Z]
  {s : Z → D → Matrix (((KA × MB) × (KB × MA)) × R) (((KA × MB) × (KB × MA)) × R) ℂ → ℝ}
  {b : ℝ}

/-- **The probability of an event for a uniformly random `f : X × Y → Z`** (for `Z = {0,1}^m`:
`2^m` equiprobable labels per input pair), the fraction of the `|Z|^{|X||Y|}` functions. -/
noncomputable def labelFunctionProb (E : (X × Y → Z) → Prop) : ℝ :=
  open Classical in
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card (X × Y → Z) : ℝ)

omit [DecidableEq Z] in
theorem labelFunctionProb_mono {E E' : (X × Y → Z) → Prop} (h : ∀ f, E f → E' f) :
    labelFunctionProb E ≤ labelFunctionProb E' := by
  classical
  unfold labelFunctionProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun f hf => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact h f hf

/-- **Union bound** over a finite index type. -/
theorem labelFunctionProb_exists_le {ι : Type} [Fintype ι] (E : ι → (X × Y → Z) → Prop) :
    labelFunctionProb (fun f => ∃ i, E i f) ≤ ∑ i, labelFunctionProb (E i) := by
  classical
  unfold labelFunctionProb
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun f : X × Y → Z => ∃ i, E i f) ⊆
      Finset.univ.biUnion fun i => Finset.univ.filter (E i) := by
    intro f hf
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by simp, hi⟩⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h' : ((Finset.univ.filter fun f : X × Y → Z => ∃ i, E i f).card : ℝ) ≤
      ((∑ i, (Finset.univ.filter (E i)).card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  convert h' using 3
  ext f
  simp

omit [DecidableEq Z] in
theorem labelFunctionProb_le_one (E : (X × Y → Z) → Prop) : labelFunctionProb E ≤ 1 := by
  classical
  unfold labelFunctionProb
  rcases isEmpty_or_nonempty (X × Y → Z) with h | h
  · simp
  · rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast Finset.card_le_univ _

variable (X Y R KA MA KB MB) in
/-- The net count `(1 + 2/δ)^(2|ι|) ((1 + 2/δ)^(2 d_A²))^|X| ((1 + 2/δ)^(2 d_B²))^|Y|`. -/
noncomputable def netBound (δ : ℝ) : ℝ :=
  (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × R)) *
    ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
    ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y

variable [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB] [Nonempty Z]

omit [DecidableEq Z] [Nonempty Z] in
/-- From strategies to centres: if some strategy has average success `≥ t + 3δ`, some centre of
the net has average score `≥ t`. -/
theorem labelFunctionProb_exists_avgSuccess_le_centres (hs : IsLabelGameBound s b) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C : Finset (Desc X Y R KA MA KB MB),
      (C.card : ℝ) ≤ netBound X Y R KA MA KB MB δ ∧ (∀ c ∈ C, IsCentre c) ∧ ∀ t : ℝ,
      labelFunctionProb (fun f : X × Y → Z =>
          ∃ S : Strategy X Y R KA MA KB MB D, t + 3 * δ ≤ S.avgSuccess s f) ≤
        ((Finset.univ.filter fun f : X × Y → Z =>
          ∃ c ∈ C, t ≤ (∑ i, descScore s c i (f i)) / Fintype.card (X × Y)).card : ℝ) /
          Fintype.card (X × Y → Z) := by
  classical
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_net_avgSuccess_le (X := X) (Y := Y) (R := R)
    (KA := KA) (MA := MA) (KB := KB) (MB := MB) (D := D) (Z := Z) hs hδ
  refine ⟨C, hcard, hcen, fun t => ?_⟩
  unfold labelFunctionProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  obtain ⟨S, hS⟩ := hf
  obtain ⟨c, hc, hle⟩ := hnet S f
  exact ⟨c, hc, by linarith⟩

/-- **The random-function theorem for any label game, multiplicative form.** For a label-game
bound `b`, every `δ > 0`, `λ ≥ 0` and threshold `t`:
`Pr_f[∃ strategy with average success ≥ t + 3δ] ≤ min 1 (M_δ e^{-N(λ t - b(e^λ - 1))})`,
`N = |X × Y|`, `M_δ` the net count. -/
theorem labelFunctionProb_exists_avgSuccess_ge_le_mgf (hs : IsLabelGameBound s b) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 ≤ lam) (t : ℝ) :
    labelFunctionProb (fun f : X × Y → Z =>
        ∃ S : Strategy X Y R KA MA KB MB D, t + 3 * δ ≤ S.avgSuccess s f) ≤
      min 1 (netBound X Y R KA MA KB MB δ *
        Real.exp (-(Fintype.card (X × Y) * (lam * t - b * (Real.exp lam - 1))))) := by
  obtain ⟨C, hcard, hcen, hev⟩ := labelFunctionProb_exists_avgSuccess_le_centres
    (X := X) (Y := Y) (R := R) (KA := KA) (MA := MA) (KB := KB) (MB := MB) (D := D) (Z := Z)
    hs hδ
  refine (hev t).trans ((alphabetScore_prob_exists_avg_ge_le_mgf C (fun c => descScore s c)
    (fun c hc i z => (descScore_mem_Icc hs (hcen c hc) i z).1)
    (fun c hc i z => (descScore_mem_Icc hs (hcen c hc) i z).2)
    (fun c hc i => descScore_mean_le hs (hcen c hc) i) hlam).trans ?_)
  exact min_le_min_left _ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

/-- **The random-function theorem for any label game, additive form**:
`Pr_f[∃ strategy with average success ≥ b + η + 3δ] ≤ min 1 (M_δ e^{-2Nη²})`. -/
theorem labelFunctionProb_exists_avgSuccess_ge_le_add (hs : IsLabelGameBound s b) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) :
    labelFunctionProb (fun f : X × Y → Z =>
        ∃ S : Strategy X Y R KA MA KB MB D, b + η + 3 * δ ≤ S.avgSuccess s f) ≤
      min 1 (netBound X Y R KA MA KB MB δ *
        Real.exp (-(2 * Fintype.card (X × Y) * η ^ 2))) := by
  obtain ⟨C, hcard, hcen, hev⟩ := labelFunctionProb_exists_avgSuccess_le_centres
    (X := X) (Y := Y) (R := R) (KA := KA) (MA := MA) (KB := KB) (MB := MB) (D := D) (Z := Z)
    hs hδ
  refine (hev (b + η)).trans ((alphabetScore_prob_exists_avg_ge_le C (fun c => descScore s c)
    (fun c hc i z => (descScore_mem_Icc hs (hcen c hc) i z).1)
    (fun c hc i z => (descScore_mem_Icc hs (hcen c hc) i z).2)
    (fun c hc i => descScore_mean_le hs (hcen c hc) i) hη).trans ?_)
  exact min_le_min_left _ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

end Prob

/-! ### Parallel f-BB84 at a qubit budget -/

section Budget

open BB84Game

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **A `q`-qubit strategy for `QPV^{f,m}_BB84`** with message partition `p`: workspaces of
`2^q` dimensions split as `2^(q - p_A) × 2^(p_A)` and `2^(q - p_B) × 2^(p_B)`, the referee's `m`
qubits, and POVM decoders with outcomes `{0,1}^m`. -/
abbrev ParallelBB84Strategy (X Y : Type) (q m : ℕ) (p : BoundedWorkspacePartition q) : Type :=
  Strategy X Y (Fin m → Fin 2) (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ))) (Fin (2 ^ (q - p.2)))
    (Fin (2 ^ (p.2 : ℕ)))
    (ParallelDecoder (Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ)))
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ))) m)

/-- **The average acceptance probability** of a strategy for the basis function
`f : X × Y → {0,1}^m` with error parameter `r` (accept iff the common answer is within Hamming
distance `r` of the referee's outcome; `r = ⌊γ m⌋`). -/
noncomputable def ParallelBB84Strategy.avgAccept {q m : ℕ} {p : BoundedWorkspacePartition q}
    (S : ParallelBB84Strategy X Y q m p) (r : ℕ) (f : X × Y → (Fin m → Bool)) : ℝ :=
  S.avgSuccess (sameAnswerTest m r) f

/-- Some `q`-qubit strategy with partition `p` is accepted with average probability `> t`. -/
def ParallelBB84BeatsAt (q m r : ℕ) (p : BoundedWorkspacePartition q)
    (f : X × Y → (Fin m → Bool)) (t : ℝ) : Prop :=
  ∃ S : ParallelBB84Strategy X Y q m p, t < S.avgAccept r f

/-- Some `q`-qubit strategy (any partition) is accepted with average probability `> t`. -/
def ParallelBB84Beats (q m r : ℕ) (f : X × Y → (Fin m → Bool)) (t : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, ParallelBB84BeatsAt q m r p f t

/-- **The net exponent** `A(n, q, m, δ) = 2 · 4^q · (2^m + 2 · 2^n) · ln(1 + 2/δ)`: the logarithm
of the net count for `|X| = |Y| = 2^n`, `2^q`-dimensional workspaces and `m` referee qubits. -/
noncomputable def parallelNetExponent (n q m : ℕ) (δ : ℝ) : ℝ :=
  2 * 4 ^ q * (2 ^ m + 2 * 2 ^ n) * Real.log (1 + 2 / δ)

omit [DecidableEq X] [DecidableEq Y] in
theorem netBound_atBudget_eq_exp {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m : ℕ) (p : BoundedWorkspacePartition q) {δ : ℝ}
    (hδ : 0 < δ) :
    netBound X Y (Fin m → Fin 2) (Fin (2 ^ (q - p.1))) (Fin (2 ^ (p.1 : ℕ)))
        (Fin (2 ^ (q - p.2))) (Fin (2 ^ (p.2 : ℕ))) δ =
      Real.exp (parallelNetExponent n q m δ) := by
  have hr : 0 < 1 + 2 / δ := by positivity
  rw [netBound, Fintype.card_prod (((Fin _ × Fin _) × (Fin _ × Fin _))),
    Fintype.card_prod (Fin _ × Fin _), card_boundedWorkspaceA_atBudget,
    card_boundedWorkspaceB_atBudget, hX, hY, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← Real.exp_log hr,
    ← Real.exp_nat_mul, parallelNetExponent]
  have h4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  rw [h4]
  congr 1
  push_cast
  ring

/-- **The parallel f-BB84 random-function theorem at a fixed partition, multiplicative form.**
For `|X| = |Y| = 2^n`, budget `q`, partition `p`, error radius `r`, `δ > 0`, `λ ≥ 0`, threshold
`t`, and `b = |B_r| β^m` (`errorPatterns`):
`Pr_f[∃ q-qubit strategy accepted with average probability > t + 3δ]
  ≤ min 1 (exp(A(n, q, m, δ) - 4^n (λ t - b (e^λ - 1))))`. -/
theorem labelFunctionProb_parallelBB84BeatsAt_le_mgf {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r : ℕ) (p : BoundedWorkspacePartition q) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 ≤ lam) (t : ℝ) :
    labelFunctionProb (fun f => ParallelBB84BeatsAt (X := X) (Y := Y) q m r p f (t + 3 * δ)) ≤
      min 1 (Real.exp (parallelNetExponent n q m δ - 4 ^ n * (lam * t -
        (errorPatterns m r).card * beta ^ m * (Real.exp lam - 1)))) := by
  have h := labelFunctionProb_exists_avgSuccess_ge_le_mgf (X := X) (Y := Y)
    (R := Fin m → Fin 2) (KA := Fin (2 ^ (q - p.1))) (MA := Fin (2 ^ (p.1 : ℕ)))
    (KB := Fin (2 ^ (q - p.2))) (MB := Fin (2 ^ (p.2 : ℕ))) (Z := Fin m → Bool)
    (isLabelGameBound_sameAnswerTest r) hδ hlam t
  rw [netBound_atBudget_eq_exp hX hY q m p hδ, ← Real.exp_add, Fintype.card_prod, hX, hY] at h
  refine (labelFunctionProb_mono fun f hf => ?_).trans (h.trans (le_of_eq ?_))
  · obtain ⟨S, hS⟩ := hf
    exact ⟨S, hS.le⟩
  · congr 2
    push_cast
    rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring

/-- **All partitions** (`L(q) = (q + 1)²`): the bound is multiplied by `(q + 1)²`. -/
theorem labelFunctionProb_parallelBB84Beats_le_mgf {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r : ℕ) {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam) (t : ℝ) :
    labelFunctionProb (fun f => ParallelBB84Beats (X := X) (Y := Y) q m r f (t + 3 * δ)) ≤
      boundedWorkspacePartitionCount q *
        Real.exp (parallelNetExponent n q m δ - 4 ^ n * (lam * t -
          (errorPatterns m r).card * beta ^ m * (Real.exp lam - 1))) := by
  refine (labelFunctionProb_exists_le _).trans ?_
  calc ∑ p : BoundedWorkspacePartition q,
        labelFunctionProb (fun f => ParallelBB84BeatsAt (X := X) (Y := Y) q m r p f (t + 3 * δ))
      ≤ ∑ _p : BoundedWorkspacePartition q, Real.exp (parallelNetExponent n q m δ - 4 ^ n *
          (lam * t - (errorPatterns m r).card * beta ^ m * (Real.exp lam - 1))) :=
        Finset.sum_le_sum fun p _ =>
          (labelFunctionProb_parallelBB84BeatsAt_le_mgf hX hY q m r p hδ hlam t).trans
            (min_le_right _ _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

/-- **Relative-entropy form** (`λ = log(t/b)`, `b = |B_r| β^m ≤ t`):
`Pr_f[∃ q-qubit strategy accepted with probability > t + 3δ]
  ≤ (q + 1)² exp(A(n, q, m, δ) - 4^n (t log(t/b) - t + b))`. -/
theorem labelFunctionProb_parallelBB84Beats_le_rel {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : (errorPatterns m r).card * beta ^ m ≤ t) :
    labelFunctionProb (fun f => ParallelBB84Beats (X := X) (Y := Y) q m r f (t + 3 * δ)) ≤
      boundedWorkspacePartitionCount q *
        Real.exp (parallelNetExponent n q m δ - 4 ^ n *
          (t * Real.log (t / ((errorPatterns m r).card * beta ^ m)) - t +
            (errorPatterns m r).card * beta ^ m)) := by
  set b := ((errorPatterns m r).card : ℝ) * beta ^ m
  have hc : (0 : ℝ) < (errorPatterns m r).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_errorPatterns r⟩
  have hb0 : 0 < b := mul_pos hc (pow_pos (half_lt_beta.trans' (by norm_num)) m)
  have ht0 : 0 < t := hb0.trans_le ht
  have hlam : 0 ≤ Real.log (t / b) := Real.log_nonneg ((one_le_div hb0).mpr ht)
  have h := labelFunctionProb_parallelBB84Beats_le_mgf hX hY q m r hδ hlam t (X := X) (Y := Y)
  rwa [Real.exp_log (div_pos ht0 hb0),
    show Real.log (t / b) * t - b * (t / b - 1) = t * Real.log (t / b) - t + b by
      field_simp; ring] at h

/-- **Additive (Hoeffding) form**: `Pr_f[∃ q-qubit strategy accepted with probability
> |B_r| β^m + η + 3δ] ≤ (q + 1)² exp(A(n, q, m, δ) - 2 · 4^n η²)`. -/
theorem labelFunctionProb_parallelBB84Beats_le_add {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    labelFunctionProb (fun f => ParallelBB84Beats (X := X) (Y := Y) q m r f
        ((errorPatterns m r).card * beta ^ m + η + 3 * δ)) ≤
      boundedWorkspacePartitionCount q *
        Real.exp (parallelNetExponent n q m δ - 2 * 4 ^ n * η ^ 2) := by
  refine (labelFunctionProb_exists_le _).trans ?_
  calc ∑ p : BoundedWorkspacePartition q, labelFunctionProb (fun f =>
        ParallelBB84BeatsAt (X := X) (Y := Y) q m r p f
          ((errorPatterns m r).card * beta ^ m + η + 3 * δ))
      ≤ ∑ _p : BoundedWorkspacePartition q,
          Real.exp (parallelNetExponent n q m δ - 2 * 4 ^ n * η ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h := labelFunctionProb_exists_avgSuccess_ge_le_add (X := X) (Y := Y)
          (R := Fin m → Fin 2) (KA := Fin (2 ^ (q - p.1))) (MA := Fin (2 ^ (p.1 : ℕ)))
          (KB := Fin (2 ^ (q - p.2))) (MB := Fin (2 ^ (p.2 : ℕ))) (Z := Fin m → Bool)
          (isLabelGameBound_sameAnswerTest r) hδ hη
        rw [netBound_atBudget_eq_exp hX hY q m p hδ, ← Real.exp_add, Fintype.card_prod, hX,
          hY] at h
        refine (labelFunctionProb_mono fun f hf => ?_).trans (h.trans ((min_le_right _ _).trans
          (le_of_eq ?_)))
        · obtain ⟨S, hS⟩ := hf
          exact ⟨S, hS.le⟩
        · congr 1
          push_cast
          rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
          ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul]

/-- **The arithmetic of the explicit qubit condition.** If `0 < b`, `e² b ≤ t ≤ 1`, `m ≤ n` and
`2q + k ≤ n` with `14 ln(1 + 6/t)/t ≤ 2^k`, then
`(q + 1)² exp(A(n, q, m, t/3) - 4^n (t log(t/b) - t + b)) ≤ exp(-4^n t/2)`. -/
theorem partitionCount_mul_exp_rel_le {n q m k : ℕ} (hmn : m ≤ n) (hq : 2 * q + k ≤ n)
    {t b : ℝ} (hb0 : 0 < b) (ht1 : t ≤ 1) (htb : Real.exp 2 * b ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    boundedWorkspacePartitionCount q * Real.exp (parallelNetExponent n q m (t / 3) -
      4 ^ n * (t * Real.log (t / b) - t + b)) ≤ Real.exp (-(4 ^ n * t / 2)) := by
  have hbt : b ≤ t := le_trans (le_mul_of_one_le_left hb0.le
    (Real.one_le_exp (by norm_num))) htb
  have ht0 : 0 < t := hb0.trans_le hbt
  -- the relative entropy is at least `t`
  have hlog : 2 ≤ Real.log (t / b) := by
    rw [Real.le_log_iff_exp_le (div_pos ht0 hb0), le_div_iff₀ hb0]
    exact htb
  have hrel : t ≤ t * Real.log (t / b) - t + b := by nlinarith
  -- the net exponent and the partitions
  have hL := BoundedWorkspace.log_boundedWorkspacePartitionCount_le q
  have hLpos : (0 : ℝ) < boundedWorkspacePartitionCount q := by
    unfold boundedWorkspacePartitionCount; positivity
  have hlog7 : 1 ≤ Real.log (1 + 6 / t) := by
    have h6 : 6 ≤ 6 / t := by rw [le_div_iff₀ ht0]; linarith
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have h2mn : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hmn
  have hA : parallelNetExponent n q m (t / 3) ≤ 6 * 4 ^ q * 2 ^ n * Real.log (1 + 6 / t) := by
    rw [parallelNetExponent, show 2 / (t / 3) = 6 / t by field_simp; ring]
    have h0 : 0 ≤ Real.log (1 + 6 / t) := by linarith
    have h4 : (0 : ℝ) ≤ 4 ^ q := by positivity
    nlinarith [mul_nonneg h4 h0]
  have hpow : (4 : ℝ) ^ q * (14 * Real.log (1 + 6 / t) / t) ≤ 2 ^ n :=
    BoundedWorkspace.four_pow_mul_le_of_pow hk hq
  have h4n : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hkey : (4 : ℝ) ^ q * 2 ^ n * Real.log (1 + 6 / t) * 14 ≤ 4 ^ n * t := by
    rw [h4n]
    have := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ 2 ^ n * t by positivity)
    rw [show (4 : ℝ) ^ q * (14 * Real.log (1 + 6 / t) / t) * (2 ^ n * t) =
      4 ^ q * 2 ^ n * Real.log (1 + 6 / t) * 14 by field_simp] at this
    linarith
  have h4q : (4 : ℝ) ^ q ≤ 4 ^ q * 2 ^ n * Real.log (1 + 6 / t) := by
    have h1 : (1 : ℝ) ≤ 2 ^ n * Real.log (1 + 6 / t) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hlog7
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 ^ q by positivity)
    linarith
  rw [← Real.exp_log hLpos, ← Real.exp_add, Real.exp_le_exp]
  have h4n0 : (0 : ℝ) ≤ 4 ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hrel h4n0]

/-- **Exponentially small soundness with an explicit qubit condition.** Let
`b = |B_r| β^m`, `e² b ≤ t ≤ 1`, `m ≤ n` and `2q + k ≤ n` with `14 ln(1 + 6/t)/t ≤ 2^k`. Then
for all but a fraction `exp(-4^n t/2)` of the basis functions `f : X × Y → {0,1}^m`, every
`q`-qubit strategy (every partition, decoders and shared state) is accepted with average
probability at most `2t`. For `t = e² |B_r| β^m` this is soundness `2e² |B_r| β^m` whenever
`2q + log₂(14 ln(1 + 6/t)/t) ≤ n`, i.e. `2q ≤ n - log₂(1/t) - log₂ ln(1 + 6/t) - log₂ 14`; the
middle term is `log₂ m + O(1)`. -/
theorem labelFunctionProb_parallelBB84Beats_le_of_pow {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m r k : ℕ) (hmn : m ≤ n) (hq : 2 * q + k ≤ n) {t : ℝ}
    (ht1 : t ≤ 1) (htb : Real.exp 2 * ((errorPatterns m r).card * beta ^ m) ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    labelFunctionProb (fun f => ParallelBB84Beats (X := X) (Y := Y) q m r f (2 * t)) ≤
      Real.exp (-(4 ^ n * t / 2)) := by
  set b := ((errorPatterns m r).card : ℝ) * beta ^ m
  have hc : (0 : ℝ) < (errorPatterns m r).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_errorPatterns r⟩
  have hb0 : 0 < b := mul_pos hc (pow_pos (half_lt_beta.trans' (by norm_num)) m)
  have hbt : b ≤ t := le_trans (le_mul_of_one_le_left hb0.le
    (Real.one_le_exp (by norm_num))) htb
  have ht0 : 0 < t := hb0.trans_le hbt
  have h := labelFunctionProb_parallelBB84Beats_le_rel hX hY q m r (δ := t / 3)
    (by positivity) hbt (X := X) (Y := Y)
  rw [show t + 3 * (t / 3) = 2 * t by ring] at h
  exact h.trans (partitionCount_mul_exp_rel_le hmn hq hb0 ht1 htb hk)

end Budget

end ParallelWorkspace

end NLQC.Core
