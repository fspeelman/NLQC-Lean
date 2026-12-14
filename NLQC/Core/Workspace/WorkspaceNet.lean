module

public import NLQC.Core.Workspace.BoundedWorkspaceStrategy
public import NLQC.Core.Games.QuantumCloningGame
public import NLQC.Core.Unitaries.UnitaryNet
public import NLQC.Core.Unitaries.QubitMixedUnitary
public import NLQC.Core.Games.TwoTargetGameBound

@[expose] public section

/-!
# Nets of bounded-workspace strategies with normalized centres
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker ComplexOrder

/-! ### Euclidean norms of vectors -/

section VecNorm

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem vecNorm_eq_norm_toLp (v : ι → ℂ) :
    vecNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq, vecNorm]
  simp [Complex.normSq_eq_norm_sq]

theorem vecNorm_nonneg (v : ι → ℂ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

theorem vecNorm_of_isUnitVector {v : ι → ℂ} (hv : IsUnitVector v) : vecNorm v = 1 := by
  rw [vecNorm, hv, Real.sqrt_one]

theorem vecNorm_add_le (v w : ι → ℂ) : vecNorm (v + w) ≤ vecNorm v + vecNorm w := by
  simp only [vecNorm_eq_norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

theorem vecNorm_sub_comm (v w : ι → ℂ) : vecNorm (v - w) = vecNorm (w - v) := by
  simp only [vecNorm_eq_norm_toLp, WithLp.toLp_sub]
  exact norm_sub_rev _ _

theorem vecNorm_star (v : ι → ℂ) : vecNorm (star v) = vecNorm v := by
  simp [vecNorm, Complex.normSq_conj]

theorem vecNorm_mulVec_le [DecidableEq ι] (A : Matrix κ ι ℂ) (v : ι → ℂ) :
    vecNorm (A *ᵥ v) ≤ opNorm A * vecNorm v := by
  rw [vecNorm_eq_norm_toLp, vecNorm_eq_norm_toLp]
  exact norm_toCLM_le A (WithLp.toLp 2 v)

theorem vecNorm_comp_equiv (v : ι → ℂ) (e : κ ≃ ι) : vecNorm (v ∘ e) = vecNorm v := by
  simp only [vecNorm, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i => Complex.normSq (v i))]

theorem isUnitVector_iff_vecNorm (v : ι → ℂ) : IsUnitVector v ↔ vecNorm v = 1 := by
  refine ⟨vecNorm_of_isUnitVector, fun h => ?_⟩
  have h0 : 0 ≤ ∑ i, Complex.normSq (v i) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [vecNorm, Real.sqrt_eq_one] at h
  exact h

theorem isUnitVector_iff_star_dotProduct_self (v : ι → ℂ) : IsUnitVector v ↔ star v ⬝ᵥ v = 1 := by
  have h : star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h, IsUnitVector]
  exact_mod_cast Iff.rfl

end VecNorm

/-! ### A net of unit vectors with unit centres -/

section SphereNet

variable (ι : Type) [Fintype ι]

/-- **Net of the unit sphere with normalized centres.** For `δ > 0`, the unit vectors of `ℂ^ι`
have a `δ`-net (in the Euclidean norm) of at most `(1 + 2/δ)^(2|ι|)` unit vectors. -/
theorem exists_unitVector_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (ι → ℂ), (∀ w ∈ F, IsUnitVector w) ∧
      (F.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card ι) ∧
      ∀ v, IsUnitVector v → ∃ w ∈ F, vecNorm (v - w) ≤ δ := by
  classical
  obtain ⟨F, hFA, hcard, hnet⟩ := exists_finset_net_of_subset_closedBall
    (E := EuclideanSpace ℂ ι) (A := {x | IsUnitVector (WithLp.ofLp x)})
    (fun x hx => by
      have h := vecNorm_of_isUnitVector hx
      rw [vecNorm_eq_norm_toLp, WithLp.toLp_ofLp] at h
      exact h.le) hδ
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
  refine ⟨F.image WithLp.ofLp, ?_, ?_, fun v hv => ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact hFA x hx
  · calc ((F.image WithLp.ofLp).card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_image_le
      _ ≤ _ := by rwa [hdim] at hcard
  · obtain ⟨y, hy, hxy⟩ := hnet (WithLp.toLp 2 v) (by simpa using hv)
    refine ⟨WithLp.ofLp y, Finset.mem_image_of_mem _ hy, ?_⟩
    rw [vecNorm_eq_norm_toLp]
    simpa using hxy

end SphereNet

/-! ### Telescoping and pure-state trace distance -/

section Telescoping

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem vecNorm_mulVec_sub_mulVec_le (M M' : Matrix κ ι ℂ) (ψ ψ' : ι → ℂ) :
    vecNorm (M *ᵥ ψ - M' *ᵥ ψ') ≤
      opNorm M * vecNorm (ψ - ψ') + opNorm (M - M') * vecNorm ψ' := by
  have h : M *ᵥ ψ - M' *ᵥ ψ' = M *ᵥ (ψ - ψ') + (M - M') *ᵥ ψ' := by
    rw [mulVec_sub, sub_mulVec]
    abel
  rw [h]
  exact (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_mulVec_le _ _))

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem workspaceNet_sub_kronecker (A₁ A₂ : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem workspaceNet_kronecker_sub (A : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

/-- `‖U ⊗ V - U' ⊗ V'‖ ≤ ‖U - U'‖ ‖V‖ + ‖U'‖ ‖V - V'‖`. -/
theorem opNorm_kronecker_sub_kronecker_le (U U' : Matrix α α ℂ) (V V' : Matrix β β ℂ) :
    opNorm (U ⊗ₖ V - U' ⊗ₖ V') ≤ opNorm (U - U') * opNorm V + opNorm U' * opNorm (V - V') := by
  have h : U ⊗ₖ V - U' ⊗ₖ V' = (U - U') ⊗ₖ V + U' ⊗ₖ (V - V') := by
    rw [workspaceNet_sub_kronecker, workspaceNet_kronecker_sub]
    abel
  rw [h]
  exact (opNorm_add_le _ _).trans (add_le_add (opNorm_kronecker_le _ _) (opNorm_kronecker_le _ _))

/-- **Telescoping estimate.** For contractions `U`, `V`, `U'` and `‖ψ'‖ ≤ 1`,
`‖((U ⊗ V) ⊗ 1)ψ - ((U' ⊗ V') ⊗ 1)ψ'‖ ≤ ‖ψ - ψ'‖ + ‖U - U'‖ + ‖V - V'‖`. -/
theorem vecNorm_kronecker_mulVec_sub_le {U U' : Matrix α α ℂ} {V V' : Matrix β β ℂ}
    (hU : opNorm U ≤ 1) (hV : opNorm V ≤ 1) (hU' : opNorm U' ≤ 1) (ψ ψ' : (α × β) × γ → ℂ)
    (hψ' : vecNorm ψ' ≤ 1) :
    vecNorm (((U ⊗ₖ V) ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ ψ - ((U' ⊗ₖ V') ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ ψ') ≤
      vecNorm (ψ - ψ') + opNorm (U - U') + opNorm (V - V') := by
  have h1 := vecNorm_mulVec_sub_mulVec_le ((U ⊗ₖ V) ⊗ₖ (1 : Matrix γ γ ℂ))
    ((U' ⊗ₖ V') ⊗ₖ (1 : Matrix γ γ ℂ)) ψ ψ'
  rw [← workspaceNet_sub_kronecker] at h1
  have hM : opNorm ((U ⊗ₖ V) ⊗ₖ (1 : Matrix γ γ ℂ)) ≤ 1 := by
    refine (opNorm_kronecker_one_le _).trans ((opNorm_kronecker_le _ _).trans ?_)
    nlinarith [opNorm_nonneg U, opNorm_nonneg V]
  have hD : opNorm ((U ⊗ₖ V - U' ⊗ₖ V') ⊗ₖ (1 : Matrix γ γ ℂ)) ≤
      opNorm (U - U') + opNorm (V - V') := by
    refine (opNorm_kronecker_one_le _).trans ((opNorm_kronecker_sub_kronecker_le _ _ _ _).trans ?_)
    nlinarith [opNorm_nonneg (U - U'), opNorm_nonneg (V - V'), opNorm_nonneg U',
      opNorm_nonneg V]
  have h0 := vecNorm_nonneg (ψ - ψ')
  have h0' := vecNorm_nonneg ψ'
  have hD0 := opNorm_nonneg ((U ⊗ₖ V - U' ⊗ₖ V') ⊗ₖ (1 : Matrix γ γ ℂ))
  nlinarith [opNorm_nonneg (U - U'), opNorm_nonneg (V - V')]

end Telescoping

section PureTraceDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Trace distance of pure states**: `D(|a⟩⟨a|, |b⟩⟨b|) ≤ ‖a - b‖` for unit vectors. -/
theorem traceDist_vecMulVec_le_vecNorm_sub {a b : ι → ℂ} (ha : IsUnitVector a)
    (hb : IsUnitVector b) :
    Broadcast.traceDist (vecMulVec a (star a)) (vecMulVec b (star b)) ≤ vecNorm (a - b) := by
  have h : vecMulVec a (star a) - vecMulVec b (star b) =
      vecMulVec a (star (a - b)) + vecMulVec (a - b) (star b) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Pi.sub_apply,
      star_sub]
    ring
  rw [Broadcast.traceDist, h]
  have h1 := traceNorm_add_le (vecMulVec a (star (a - b))) (vecMulVec (a - b) (star b))
  rw [traceNorm_vecMulVec, traceNorm_vecMulVec, vecNorm_star, vecNorm_star,
    vecNorm_of_isUnitVector ha, vecNorm_of_isUnitVector hb] at h1
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem vecMulVec_star_self_posSemidef (a : ι → ℂ) : (vecMulVec a (star a)).PosSemidef := by
  have h : vecMulVec a (star a) = (Matrix.of fun i (_ : Unit) => a i) *
      (Matrix.of fun i (_ : Unit) => a i)ᴴ := by
    ext i j
    simp [vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq ι] in
theorem trace_vecMulVec_star_self_of_isUnitVector {a : ι → ℂ} (ha : IsUnitVector a) :
    trace (vecMulVec a (star a)) = 1 := by
  rw [trace_vecMulVec, dotProduct_comm]
  exact (isUnitVector_iff_star_dotProduct_self a).mp ha

end PureTraceDist

/-! ### The pre-decoding state of a strategy -/

namespace BoundedWorkspace

section PreDecoding

variable {KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

variable (KA MA KB MB) in
/-- The fixed exchange of the message registers, extended by the reference. -/
def workspaceNetEquiv : ((KA × MB) × (KB × MA)) × Fin 2 ≃ ((KA × MA) × (KB × MB)) × Fin 2 :=
  Equiv.prodCongr (exchangeEquiv KA MA KB MB) (Equiv.refl (Fin 2))

/-- **The pre-decoding vector** `((U ⊗ V) ⊗ 1_R)ψ` after the exchange of the messages, on
`((K_A × M_B) × (K_B × M_A)) × R`: Alice holds `K_A × M_B`, Bob `K_B × M_A`. -/
noncomputable def workspaceNetVec (U : Matrix (KA × MA) (KA × MA) ℂ)
    (V : Matrix (KB × MB) (KB × MB) ℂ) (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) :
    ((KA × MB) × (KB × MA)) × Fin 2 → ℂ :=
  (((U ⊗ₖ V) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ) ∘ workspaceNetEquiv KA MA KB MB

omit [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB] in
theorem workspaceNetVec_eq_mulVec (U : Matrix (KA × MA) (KA × MA) ℂ)
    (V : Matrix (KB × MB) (KB × MB) ℂ) (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) :
    workspaceNetVec U V ψ = (((U ⊗ₖ V).submatrix (exchangeEquiv KA MA KB MB) id) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ := by
  ext p
  rfl

theorem isUnitVector_workspaceNetVec {U : Matrix (KA × MA) (KA × MA) ℂ}
    {V : Matrix (KB × MB) (KB × MB) ℂ} {ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ}
    (hU : IsIsometry U) (hV : IsIsometry V) (hψ : IsUnitVector ψ) :
    IsUnitVector (workspaceNetVec U V ψ) := by
  rw [isUnitVector_iff_vecNorm, workspaceNetVec, vecNorm_comp_equiv, ← isUnitVector_iff_vecNorm,
    isUnitVector_iff_star_dotProduct_self]
  have hM : IsIsometry ((U ⊗ₖ V) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (hU.kronecker hV).kronecker isIsometry_one
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show _ = (1 : Matrix _ _ ℂ) from hM,
    vecMul_one]
  exact (isUnitVector_iff_star_dotProduct_self ψ).mp hψ

/-- **Telescoping for pre-decoding vectors**:
`‖φ(U, V, ψ) - φ(U', V', ψ')‖ ≤ ‖ψ - ψ'‖ + ‖U - U'‖ + ‖V - V'‖` for unitaries `U`, `V`, `U'`
and a unit vector `ψ'`. -/
theorem vecNorm_workspaceNetVec_sub_le {U U' : Matrix (KA × MA) (KA × MA) ℂ}
    {V V' : Matrix (KB × MB) (KB × MB) ℂ} {ψ ψ' : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ}
    (hU : IsIsometry U) (hV : IsIsometry V) (hU' : IsIsometry U') (hψ' : IsUnitVector ψ') :
    vecNorm (workspaceNetVec U V ψ - workspaceNetVec U' V' ψ') ≤
      vecNorm (ψ - ψ') + opNorm (U - U') + opNorm (V - V') := by
  have h : workspaceNetVec U V ψ - workspaceNetVec U' V' ψ' =
      (((U ⊗ₖ V) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ -
        ((U' ⊗ₖ V') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ') ∘
        workspaceNetEquiv KA MA KB MB := rfl
  rw [h, vecNorm_comp_equiv]
  exact vecNorm_kronecker_mulVec_sub_le hU.opNorm_le_one hV.opNorm_le_one hU'.opNorm_le_one
    ψ ψ' (vecNorm_of_isUnitVector hψ').le

/-- The first stage and the exchange map `|ψ⟩⟨ψ| ⊗`-amplified to the pre-decoding pure state. -/
theorem amplify_exchange_vecMulVec (U : Matrix (KA × MA) (KA × MA) ℂ)
    (V : Matrix (KB × MB) (KB × MB) ℂ) (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) :
    amplify ((reindexMap (exchangeEquiv KA MA KB MB).symm).comp (adConj (U ⊗ₖ V))) (Fin 2)
        (vecMulVec ψ (star ψ)) =
      vecMulVec (workspaceNetVec U V ψ) (star (workspaceNetVec U V ψ)) := by
  rw [← adConj_submatrix_left, ClassicalCommunication.amplify_adConj,
    mul_vecMulVec_mul_conjTranspose, workspaceNetVec_eq_mulVec]

/-- The routing Bell test is the cloning-game target projector for a qubit reference. -/
theorem routeTest_eq_targetProj (b : Bool) : routeTest b = CloningGame.targetProj (Fin 2) b := by
  cases b <;> ext p q <;> simp [routeTest, CloningGame.projA, CloningGame.projB]

end PreDecoding

end BoundedWorkspace

/-! ### Routing success through the optimized cloning score -/

namespace BoundedWorkspaceStrategy

open BoundedWorkspace

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

/-- **Routing success is a cloning-game success**: the Bell test after the decoders `D_A^{xy}`,
`D_B^{xy}` of the pre-decoding state `|φ⟩⟨φ|`, `φ = ((U_x ⊗ V_y) ⊗ 1)ψ` after the exchange,
with the recovery channels of the two decoders. -/
theorem routeSuccess_eq_cloningSuccess [Fintype X] [Fintype Y]
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool) (x : X)
    (y : Y) :
    S.routeSuccess f x y = CloningGame.success
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state)))
      (channelOf (S.decA x y)) (channelOf (S.decB x y)) (f x y) := by
  simp only [routeSuccess, routeSuccessOf, finalStateOf, channel, exchangeRound, initialState,
    testScore, CloningGame.success, DecoderScore.effectScore, routeTest_eq_targetProj]
  rw [amplify_comp, amplify_exchange_vecMulVec, ← kronMap_id_right]

/-- **The decoders are optimized out**: the routing success on `(x, y)` is at most the
decoder-optimized cloning score `optSuccess` of the pre-decoding state. -/
theorem routeSuccess_le_optSuccess [Fintype X] [Fintype Y]
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool) (x : X)
    (y : Y) :
    S.routeSuccess f x y ≤ CloningGame.optSuccess
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) (f x y) := by
  rw [routeSuccess_eq_cloningSuccess]
  exact (CloningGame.isDecoderTest_successTest (f x y)).le_optScore
    (⟨channelOf (S.decA x y), isChannel_channelOf (S.decA_isometry x y)⟩,
      ⟨channelOf (S.decB x y), isChannel_channelOf (S.decB_isometry x y)⟩) _

end BoundedWorkspaceStrategy

/-! ### Net descriptions and their scores -/

namespace BoundedWorkspace

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

variable (X Y KA MA KB MB) in
/-- **A net description**: an initial state and first-stage matrices for every input. -/
abbrev WorkspaceNetDesc : Type :=
  ((((KA × MA) × (KB × MB)) × Fin 2) → ℂ) × (X → Matrix (KA × MA) (KA × MA) ℂ) ×
    (Y → Matrix (KB × MB) (KB × MB) ℂ)

/-- A description with a normalized state and unitary first-stage matrices. -/
def IsWorkspaceNetCentre (c : WorkspaceNetDesc X Y KA MA KB MB) : Prop :=
  IsUnitVector c.1 ∧ (∀ x, IsIsometry (c.2.1 x)) ∧ ∀ y, IsIsometry (c.2.2 y)

/-- The pre-decoding vector of a description on the input pair `i = (x, y)`. -/
noncomputable def workspaceNetDescVec (c : WorkspaceNetDesc X Y KA MA KB MB) (i : X × Y) :
    ((KA × MB) × (KB × MA)) × Fin 2 → ℂ :=
  workspaceNetVec (c.2.1 i.1) (c.2.2 i.2) c.1

/-- **The score table of a description**: the decoder-optimized cloning score of its
pre-decoding state on input pair `i` and target `b`. -/
noncomputable def workspaceNetScore (c : WorkspaceNetDesc X Y KA MA KB MB) (i : X × Y)
    (b : Bool) : ℝ :=
  CloningGame.optSuccess (vecMulVec (workspaceNetDescVec c i) (star (workspaceNetDescVec c i))) b

theorem isUnitVector_workspaceNetDescVec {c : WorkspaceNetDesc X Y KA MA KB MB}
    (hc : IsWorkspaceNetCentre c) (i : X × Y) : IsUnitVector (workspaceNetDescVec c i) :=
  isUnitVector_workspaceNetVec (hc.2.1 i.1) (hc.2.2 i.2) hc.1

theorem workspaceNetScore_mem_Icc {c : WorkspaceNetDesc X Y KA MA KB MB}
    (hc : IsWorkspaceNetCentre c) (i : X × Y) (b : Bool) :
    workspaceNetScore c i b ∈ Set.Icc (0 : ℝ) 1 :=
  CloningGame.optSuccess_mem_Icc (vecMulVec_star_self_posSemidef _)
    (trace_vecMulVec_star_self_of_isUnitVector (isUnitVector_workspaceNetDescVec hc i)) b

/-- **Per-input mean `≤ 3/4`** (the sharp cloning bound `1 + 1/2` for the two targets). -/
theorem workspaceNetScore_mean_le {c : WorkspaceNetDesc X Y KA MA KB MB}
    (hc : IsWorkspaceNetCentre c) (i : X × Y) :
    (workspaceNetScore c i false + workspaceNetScore c i true) / 2 ≤ 3 / 4 := by
  have h := CloningGame.optSuccess_add_le (Q := Fin 2) (vecMulVec_star_self_posSemidef _)
    (trace_vecMulVec_star_self_of_isUnitVector (isUnitVector_workspaceNetDescVec hc i))
  rw [Fintype.card_fin] at h
  unfold workspaceNetScore
  norm_num at h ⊢
  linarith

/-- **Continuity**: a strategy `δ`-close to a centre `c` in the state and in the first-stage
unitaries for `(x, y)` has routing success at most `c`'s score plus `3δ`. -/
theorem routeSuccess_le_workspaceNetScore_add [Fintype X] [Fintype Y]
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)
    {c : WorkspaceNetDesc X Y KA MA KB MB} (hc : IsWorkspaceNetCentre c) {δ : ℝ} (x : X) (y : Y)
    (hψ : vecNorm (S.state - c.1) ≤ δ) (hU : opNorm (S.encA x - c.2.1 x) ≤ δ)
    (hV : opNorm (S.encB y - c.2.2 y) ≤ δ) :
    S.routeSuccess f x y ≤ workspaceNetScore c (x, y) (f x y) + 3 * δ := by
  set φ := workspaceNetVec (S.encA x) (S.encB y) S.state
  set φ' := workspaceNetDescVec c (x, y)
  have hφ : IsUnitVector φ := isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y)
    S.state_unit
  have hφ' : IsUnitVector φ' := isUnitVector_workspaceNetDescVec hc (x, y)
  have h1 := S.routeSuccess_le_optSuccess f x y
  have htr : trace (vecMulVec φ (star φ)) = trace (vecMulVec φ' (star φ')) := by
    rw [trace_vecMulVec_star_self_of_isUnitVector hφ, trace_vecMulVec_star_self_of_isUnitVector hφ']
  have h2 := CloningGame.abs_optSuccess_sub_le (Q := Fin 2) htr (f x y)
  have h3 := traceDist_vecMulVec_le_vecNorm_sub hφ hφ'
  have h4 : vecNorm (φ - φ') ≤ 3 * δ := by
    refine (vecNorm_workspaceNetVec_sub_le (S.encA_unitary x) (S.encB_unitary y) (hc.2.1 x)
      hc.1).trans ?_
    linarith
  have h5 := le_abs_self (CloningGame.optSuccess (vecMulVec φ (star φ)) (f x y) -
    CloningGame.optSuccess (vecMulVec φ' (star φ')) (f x y))
  unfold workspaceNetScore
  linarith

omit [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB] in
/-- An input average of values `≤ aᵢ + e` is at most the average of `a` plus `e`. -/
theorem inputAverage_le_sum_div_add [Fintype X] [Fintype Y] {s : X → Y → ℝ} {a : X × Y → ℝ}
    {e : ℝ} (he : 0 ≤ e) (h : ∀ x y, s x y ≤ a (x, y) + e) :
    inputAverage s ≤ (∑ i, a i) / Fintype.card (X × Y) + e := by
  have hsum : ∑ x, ∑ y, s x y ≤ ∑ i, a i + Fintype.card (X × Y) * e := by
    calc ∑ x, ∑ y, s x y ≤ ∑ x, ∑ y, (a (x, y) + e) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
      _ = ∑ i, a i + Fintype.card (X × Y) * e := by
          rw [← Fintype.sum_prod_type' (fun x y => a (x, y) + e), Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [inputAverage, ← Nat.cast_mul, ← Fintype.card_prod]
  rcases (Fintype.card (X × Y)).eq_zero_or_pos with h0 | hpos
  · rw [h0]
    simp [he]
  · have hN : (0 : ℝ) < Fintype.card (X × Y) := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hN, mul_add, mul_div_cancel₀ _ hN.ne']
    linarith

theorem workspaceNet_isIsometry_of_mem {n : Type} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (h : U ∈ unitaryGroup n ℂ) : IsIsometry U :=
  Matrix.mem_unitaryGroup_iff'.mp h

theorem workspaceNet_mem_unitaryGroup_of_isIsometry {n : Type} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (h : IsIsometry U) : U ∈ unitaryGroup n ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr h

variable [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

/-- **The net of strategies.** For `δ > 0` there is a finite family `C` of descriptions
with a normalized state and unitary first-stage matrices (`IsWorkspaceNetCentre`),
`|C| ≤ (1 + 2/δ)^(2|ι|) ((1 + 2/δ)^(2 d_A²))^|X| ((1 + 2/δ)^(2 d_B²))^|Y|`,
`ι = ((K_A × M_A) × (K_B × M_B)) × R`, `d_A = |K_A × M_A|`, `d_B = |K_B × M_B|`, such that every
strategy (any outputs and decoders) is `δ`-close to some `c ∈ C` in its initial state
(Euclidean norm) and in each first-stage unitary (operator norm). Final decoders are not netted. -/
theorem exists_workspaceNet [Fintype X] [Fintype Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (WorkspaceNetDesc X Y KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsWorkspaceNetCentre c) ∧
      ∀ {OA OB : Type} [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB]
        (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB), ∃ c ∈ C,
        vecNorm (S.state - c.1) ≤ δ ∧ (∀ x, opNorm (S.encA x - c.2.1 x) ≤ δ) ∧
          ∀ y, opNorm (S.encB y - c.2.2 y) ≤ δ := by
  classical
  obtain ⟨FS, hFS, hFScard, hFSnet⟩ :=
    exists_unitVector_net (((KA × MA) × (KB × MB)) × Fin 2) hδ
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
    exact ⟨hFS _ hc.1, fun x => workspaceNet_isIsometry_of_mem (hFA _ (hc.2.1 x)),
      fun y => workspaceNet_isIsometry_of_mem (hFB _ (hc.2.2 y))⟩
  · intro OA OB _ _ _ _ S
    obtain ⟨w, hw, hwd⟩ := hFSnet S.state S.state_unit
    choose gA hgA hgAd using fun x =>
      hFAnet (S.encA x) (workspaceNet_mem_unitaryGroup_of_isIsometry (S.encA_unitary x))
    choose gB hgB hgBd using fun y =>
      hFBnet (S.encB y) (workspaceNet_mem_unitaryGroup_of_isIsometry (S.encB_unitary y))
    refine ⟨(w, gA, gB), ?_, hwd, hgAd, hgBd⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hw, hgA, hgB⟩

/-- **Score form.** The same net bounds the average routing success of every strategy by
the average score of a description plus `3δ`: for every strategy `S` and every `f`, some
`c ∈ C` has `avg_{x,y} success_S ≤ avg_{x,y} s_c((x, y), f x y) + 3δ`, where `s_c` is the
decoder-optimized cloning score of `c`'s pre-decoding state. -/
theorem exists_workspaceNet_avgRouteSuccess_le [Fintype X] [Fintype Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (WorkspaceNetDesc X Y KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsWorkspaceNetCentre c) ∧
      ∀ (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool),
        ∃ c ∈ C, S.avgRouteSuccess f ≤
          (∑ i : X × Y, workspaceNetScore c i (f i.1 i.2)) / Fintype.card (X × Y) + 3 * δ := by
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_workspaceNet (X := X) (Y := Y) (KA := KA) (MA := MA)
    (KB := KB) (MB := MB) hδ
  refine ⟨C, hcard, hcen, fun S f => ?_⟩
  obtain ⟨c, hc, hψ, hU, hV⟩ := hnet S
  exact ⟨c, hc, inputAverage_le_sum_div_add (by linarith) fun x y =>
    routeSuccess_le_workspaceNetScore_add S f (hcen c hc) x y hψ (hU x) (hV y)⟩

end BoundedWorkspace

/-! ### Net descriptions scored by any two-target game -/

namespace BoundedWorkspace

open DecoderScore

variable {X Y KA MA KB MB D : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  {s : Bool → D → Matrix (((KA × MB) × (KB × MA)) × Fin 2) (((KA × MB) × (KB × MA)) × Fin 2) ℂ →
    ℝ} {b : ℝ}

variable (s) in
/-- **The score table of a description for a two-target game** `s`: the decoder-optimized score
`s_z` of the description's pure pre-decoding state on input pair `i`. -/
noncomputable def workspaceNetGameScore (c : WorkspaceNetDesc X Y KA MA KB MB) (i : X × Y)
    (z : Bool) : ℝ :=
  optScore (s z) (vecMulVec (workspaceNetDescVec c i) (star (workspaceNetDescVec c i)))

/-- The routing score table is the cloning-game instance. -/
theorem workspaceNetScore_eq_gameScore (c : WorkspaceNetDesc X Y KA MA KB MB) (i : X × Y)
    (z : Bool) :
    workspaceNetScore c i z = workspaceNetGameScore CloningGame.successTest c i z := rfl

theorem workspaceNetGameScore_mem_Icc (hs : IsTwoTargetGameBound s b)
    {c : WorkspaceNetDesc X Y KA MA KB MB} (hc : IsWorkspaceNetCentre c) (i : X × Y) (z : Bool) :
    workspaceNetGameScore s c i z ∈ Set.Icc (0 : ℝ) 1 :=
  hs.optScore_mem_Icc (vecMulVec_star_self_posSemidef _)
    (trace_vecMulVec_star_self_of_isUnitVector (isUnitVector_workspaceNetDescVec hc i)) z

/-- **Per-input mean `≤ b`** for a centre. -/
theorem workspaceNetGameScore_mean_le (hs : IsTwoTargetGameBound s b)
    {c : WorkspaceNetDesc X Y KA MA KB MB} (hc : IsWorkspaceNetCentre c) (i : X × Y) :
    (workspaceNetGameScore s c i false + workspaceNetGameScore s c i true) / 2 ≤ b :=
  hs.optScore_mean_le _ (vecMulVec_star_self_posSemidef _)
    (trace_vecMulVec_star_self_of_isUnitVector (isUnitVector_workspaceNetDescVec hc i))

/-- **Continuity for any two-target game.** If a strategy is `δ`-close to a centre `c` in the
state and in the first-stage unitaries for `(x, y)`, every value `v` bounded by the optimized
score `s_z` of the strategy's pure pre-decoding state is at most `c`'s score plus `3δ`. -/
theorem le_workspaceNetGameScore_add (hs : IsTwoTargetGameBound s b) {OA OB : Type} [Fintype OA]
    [Fintype OB] [DecidableEq OA] [DecidableEq OB]
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) {c : WorkspaceNetDesc X Y KA MA KB MB}
    (hc : IsWorkspaceNetCentre c) {δ : ℝ} (x : X) (y : Y) (z : Bool)
    (hψ : vecNorm (S.state - c.1) ≤ δ) (hU : opNorm (S.encA x - c.2.1 x) ≤ δ)
    (hV : opNorm (S.encB y - c.2.2 y) ≤ δ) {v : ℝ}
    (hv : v ≤ optScore (s z) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
      (star (workspaceNetVec (S.encA x) (S.encB y) S.state)))) :
    v ≤ workspaceNetGameScore s c (x, y) z + 3 * δ := by
  set φ := workspaceNetVec (S.encA x) (S.encB y) S.state
  set φ' := workspaceNetDescVec c (x, y)
  have hφ : IsUnitVector φ := isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y)
    S.state_unit
  have hφ' : IsUnitVector φ' := isUnitVector_workspaceNetDescVec hc (x, y)
  have htr : trace (vecMulVec φ (star φ)) = trace (vecMulVec φ' (star φ')) := by
    rw [trace_vecMulVec_star_self_of_isUnitVector hφ, trace_vecMulVec_star_self_of_isUnitVector hφ']
  have h2 := hs.abs_optScore_sub_le_traceDist z htr
  have h3 := traceDist_vecMulVec_le_vecNorm_sub hφ hφ'
  have h4 : vecNorm (φ - φ') ≤ 3 * δ := by
    refine (vecNorm_workspaceNetVec_sub_le (S.encA_unitary x) (S.encB_unitary y) (hc.2.1 x)
      hc.1).trans ?_
    linarith
  have h5 := le_abs_self (optScore (s z) (vecMulVec φ (star φ)) -
    optScore (s z) (vecMulVec φ' (star φ')))
  unfold workspaceNetGameScore
  linarith

variable [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

/-- **For any two-target game.** The net of `exists_workspaceNet` bounds the average of
every value table `v` dominated by the optimized scores `s_{f x y}` of a strategy's pure
pre-decoding states: some `c ∈ C` has `avg v ≤ avg_{x,y} s_c((x, y), f x y) + 3δ`. -/
theorem exists_workspaceNet_avg_le_gameScore [Fintype X] [Fintype Y]
    (hs : IsTwoTargetGameBound s b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (WorkspaceNetDesc X Y KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsWorkspaceNetCentre c) ∧
      ∀ {OA OB : Type} [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB]
        (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (f : X → Y → Bool) (v : X → Y → ℝ),
        (∀ x y, v x y ≤ optScore (s (f x y))
          (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
            (star (workspaceNetVec (S.encA x) (S.encB y) S.state)))) →
        ∃ c ∈ C, inputAverage v ≤
          (∑ i : X × Y, workspaceNetGameScore s c i (f i.1 i.2)) / Fintype.card (X × Y) +
            3 * δ := by
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_workspaceNet (X := X) (Y := Y) (KA := KA) (MA := MA)
    (KB := KB) (MB := MB) hδ
  refine ⟨C, hcard, hcen, fun S f v hv => ?_⟩
  obtain ⟨c, hc, hψ, hU, hV⟩ := hnet S
  exact ⟨c, hc, inputAverage_le_sum_div_add (by linarith) fun x y =>
    le_workspaceNetGameScore_add hs S (hcen c hc) x y (f x y) hψ (hU x) (hV y) (hv x y)⟩

end BoundedWorkspace

end NLQC.Core
