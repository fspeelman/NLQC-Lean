module

public import NLQC.Core.Workspace.BoundedWorkspaceStrategy
public import NLQC.Core.Protocols.DephasedMeasure
public import NLQC.Core.CDQS.RouteRank
public import NLQC.Core.Protocols.StateTests
public import NLQC.Math.UnitaryExtension
public import NLQC.Math.PsdFunctions
public import NLQC.Math.LinearAlgebra.IsometricCompletion
public import NLQC.Math.LinearAlgebra.SupportFactorization
public import NLQC.Core.Models.ChoiMetrics

@[expose] public section

/-!
# Bounded-workspace strategies and the shared LOSQC task layer
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker ComplexOrder

namespace BoundedWorkspace

/-! ### The Bell input and the scores of a channel -/

/-- The Bell input `|Ω⟩ = (|00⟩ + |11⟩)/√2` on Alice's input qubit (with Bob's trivial input)
and the reference qubit. -/
noncomputable def bellInput : (Fin 2 × Unit) × Fin 2 → ℂ :=
  fun p => if p.1.1 = p.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem bellInput_density_apply (p q : (Fin 2 × Unit) × Fin 2) :
    vecMulVec bellInput (star bellInput) p q =
      if p.1.1 = p.2 ∧ q.1.1 = q.2 then 1 / 2 else 0 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  by_cases hp : p.1.1 = p.2 <;> by_cases hq : q.1.1 = q.2 <;>
    simp [vecMulVec_apply, bellInput, hp, hq, hs, h]

theorem isUnitVector_bellInput : IsUnitVector bellInput := by
  rw [isUnitVector_iff_sum]
  have h := sqrt_two_inv_mul_self
  simp [bellInput, Fintype.sum_prod_type, h]

/-- **The test state of a channel**: `(Φ ⊗ id_R)(|Ω⟩⟨Ω|)`. -/
noncomputable def channelTestState {O : Type} [Fintype O] [DecidableEq O]
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix O O ℂ) :
    Matrix (O × Fin 2) (O × Fin 2) ℂ :=
  amplify Φ (Fin 2) (vecMulVec bellInput (star bellInput))

theorem channelTestState_apply {O : Type} [Fintype O] [DecidableEq O]
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix O O ℂ) (p q : O × Fin 2) :
    channelTestState Φ p q = (1 / 2) * Φ (Matrix.single (p.2, ()) (q.2, ()) 1) p.1 q.1 := by
  simp only [channelTestState, amplify_apply, bellInput_density_apply, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton, mul_ite, mul_zero, ite_and]
  simp [Finset.sum_ite_eq', mul_comm]

theorem single_submatrix_prodUnique (i j : Fin 2) :
    (Matrix.single i j (1 : ℂ)).submatrix (Equiv.prodUnique (Fin 2) Unit)
      (Equiv.prodUnique (Fin 2) Unit) = Matrix.single (i, ()) (j, ()) 1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp [Matrix.single_apply]

/-- The entanglement fidelity of a qubit map: `scoreU 1 Ψ = ¼ Σ_{i,j} Re Ψ(|i⟩⟨j|)_{ij}`. -/
theorem scoreU_one_fin_two (Ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    scoreU 1 Ψ = (1 / 4) * ∑ i : Fin 2, ∑ j : Fin 2, (Ψ (Matrix.single i j 1) i j).re := by
  simp only [scoreU, choiMatrix_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.card_fin]
  simp [Fin.sum_univ_two, Complex.add_re, Complex.mul_re]
  ring

/-- **The routing Bell test of a channel is the entanglement fidelity of the receiving
party's output map.** -/
theorem testScore_routeTest_channelTestState
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (b : Bool) :
    testScore (routeTest b) (channelTestState Φ) =
      scoreU 1 (((if b then ptraceA (Fin 2) (Fin 2) else ptraceB (Fin 2) (Fin 2)).comp Φ).comp
        (reindexMap (Equiv.prodUnique (Fin 2) Unit).symm)) := by
  rw [scoreU_one_fin_two]
  cases b
  · rw [testScore_routeTest_false]
    simp only [channelTestState_apply, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
      reindexMap_apply, Equiv.symm_symm, single_submatrix_prodUnique, ptraceB_apply]
    simp [Fin.sum_univ_two, Complex.add_re]
    ring
  · simp only [testScore, trace, diag, Matrix.mul_apply, routeTest, Matrix.of_apply,
      ↓reduceIte, channelTestState_apply, LinearMap.comp_apply, reindexMap_apply,
      Equiv.symm_symm, single_submatrix_prodUnique, ptraceA_apply]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.add_re]
    ring

/-! ### BB84 states and the success-probability form -/

/-- The BB84 vector `|θ_b⟩ = H^θ |b⟩` on Alice's input (Bob's quantum input is trivial). -/
noncomputable def bb84Vec (θ : Bool) (b : Fin 2) : Fin 2 × Unit → ℂ :=
  fun p => qubitBasis θ b p.1

/-- The BB84 state `|θ_b⟩⟨θ_b|`. -/
noncomputable def bb84State (θ : Bool) (b : Fin 2) : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  vecMulVec (bb84Vec θ b) (star (bb84Vec θ b))

/-- **The BB84 success of a channel**: `½ Σ_b ⟨b b|Φ(|θ_b⟩⟨θ_b|)|b b⟩`, the probability that
both outputs equal the bit `b` encoded in the basis `θ`. -/
noncomputable def bb84ChannelSuccess
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (θ : Bool) : ℝ :=
  (1 / 2) * ∑ b : Fin 2, (Φ (bb84State θ b) (b, b) (b, b)).re

/-- The BB84 amplitudes are real. -/
theorem star_qubitBasis (θ : Bool) (b r : Fin 2) : star (qubitBasis θ b r) = qubitBasis θ b r := by
  have hs := star_sqrt_two_inv
  cases θ <;> fin_cases b <;> fin_cases r <;> simp [qubitBasis, compVec, hadVec, hs]

/-- **The BB84 test of a channel is its BB84 success.** Since the BB84 amplitudes are real,
the referee's projection `|θ_b⟩⟨θ_b|` on the reference of `Ω` prepares `|θ_b⟩` on the input. -/
theorem testScore_bb84Test_channelTestState
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (θ : Bool) : testScore (bb84Test θ) (channelTestState Φ) = bb84ChannelSuccess Φ θ := by
  have hb : ∀ b : Fin 2, Φ (bb84State θ b) (b, b) (b, b) = ∑ i, ∑ j,
      Φ (Matrix.single i j 1) (b, b) (b, b) * bb84State θ b i j := fun b =>
    linearMap_matrix_apply Φ _ _ _
  have key : trace (bb84Test θ * channelTestState Φ) =
      (1 / 2 : ℂ) * ∑ b : Fin 2, Φ (bb84State θ b) (b, b) (b, b) := by
    simp only [hb]
    simp only [bb84State, vecMulVec_apply, bb84Vec, Pi.star_apply, star_qubitBasis, trace, diag,
      Matrix.mul_apply, bb84Test, Matrix.of_apply, channelTestState_apply]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [testScore, key, bb84ChannelSuccess, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.re_sum]

theorem bb84Vec_orth (θ : Bool) (a b : Fin 2) :
    ∑ p, star (bb84Vec θ a p) * bb84Vec θ b p = if a = b then 1 else 0 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  cases θ <;> fin_cases a <;> fin_cases b <;>
    simp [bb84Vec, qubitBasis, compVec, hadVec, Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
    linear_combination 2 * h

theorem measureIH_eq_measureMap_bb84Vec (θ : Bool) :
    measureIH Unit θ = measureMap (bb84Vec θ) (fun b => (b, b)) := by
  rw [measureIH, measureCopy_eq_measureMap, ptraceB_unit_eq_adConj, measureMap_comp_adConj]
  congr 1
  funext b
  rw [dropUnit_conjTranspose_mulVec]
  cases θ <;> rfl

/-- The ideal `f`-measure`(I, H)` channel maps `|θ_b⟩⟨θ_b|` to `|b b⟩⟨b b|`. -/
theorem measureIH_bb84State (θ : Bool) (b : Fin 2) :
    measureIH Unit θ (bb84State θ b) = Matrix.single (b, b) (b, b) 1 := by
  ext o o'
  rw [measureIH_eq_measureMap_bb84Vec, Matrix.single_apply]
  by_cases h : o = o'
  · subst h
    rw [bb84State, measureMap_vecMulVec_basis (bb84Vec_orth θ)]
    simp only [true_and, and_self]
  · rw [measureMap_apply]
    simp only [h, ↓reduceIte]
    symm
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl h

theorem trace_bb84State (θ : Bool) (b : Fin 2) : trace (bb84State θ b) = 1 := by
  have h := bb84Vec_orth θ b b
  simp only [↓reduceIte] at h
  rw [← h]
  simp only [bb84State, trace, diag, vecMulVec_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem traceNorm_bb84State (θ : Bool) (b : Fin 2) : traceNorm (bb84State θ b) = 1 := by
  have h := trace_bb84State θ b
  rw [bb84State] at h ⊢
  rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star _), h, Complex.one_re]


/-! ### Two-outcome POVMs as isometric decoders -/

/-- **A two-outcome POVM is a computational-basis readout after an isometric decoder.** For
`0 ≤ E ≤ 1` on `K`, the decoder `D(o, e) k = (√E_o)_{e k}`, `E_0 = E`, `E_1 = 1 - E`, is an
isometry `K → Fin 2 × K` with `D†(|o⟩⟨o| ⊗ 1)D = E_o`. Hence the BCS strategies for the BB84
protocol (`defi:strategy-BB84`, final two-outcome POVMs) are strategies with isometric
decoders and qubit outputs. -/
theorem exists_decoder_of_twoOutcomePOVM {K : Type} [Fintype K] [DecidableEq K]
    {E : Matrix K K ℂ} (h0 : E.PosSemidef) (h1 : (1 - E).PosSemidef) :
    ∃ D : Matrix (Fin 2 × K) K ℂ, IsIsometry D ∧
      (∀ k k', ∑ e, star (D (0, e) k) * D (0, e) k' = E k k') ∧
      (∀ k k', ∑ e, star (D (1, e) k) * D (1, e) k' = (1 - E) k k') := by
  set D : Matrix (Fin 2 × K) K ℂ := fun p k =>
    if p.1 = 0 then NLQC.Math.msqrt E p.2 k else NLQC.Math.msqrt (1 - E) p.2 k
  have hgram : ∀ (F : Matrix K K ℂ), F.PosSemidef → ∀ k k',
      ∑ e, star (NLQC.Math.msqrt F e k) * NLQC.Math.msqrt F e k' = F k k' := fun F hF k k' => by
    have hH := (NLQC.Math.msqrt_psd (σ := F)).isHermitian
    have h := congrFun (congrFun (NLQC.Math.msqrt_mul_self hF) k) k'
    rw [← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Matrix.conjTranspose_apply, hH.eq]
  have hD0 : ∀ k k', ∑ e, star (D (0, e) k) * D (0, e) k' = E k k' := fun k k' => by
    simpa [D] using hgram E h0 k k'
  have hD1 : ∀ k k', ∑ e, star (D (1, e) k) * D (1, e) k' = (1 - E) k k' := fun k k' => by
    simpa [D] using hgram (1 - E) h1 k k'
  refine ⟨D, ?_, hD0, hD1⟩
  ext k k'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, hD0, hD1]
  simp

/-! ### Half-diamond error implies test success -/

section Diamond

variable {X Y : Type}

theorem ptraceB_comp_reindexMap_prodUnique_symm :
    (ptraceB (Fin 2) Unit).comp (reindexMap (Equiv.prodUnique (Fin 2) Unit).symm) =
      adConj (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext Z i j
  simp

theorem isChannel_routeOutput (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (b : Bool)
    (x : X) (y : Y) : IsChannel (P.routeOutput b x y) :=
  ((isChannel_routeMarginal b).comp (P.isChannel_channel x y)).comp (isChannel_reindexMap _)

/-- **Routing: half-diamond error `δ` gives entanglement fidelity `≥ 1 - δ`** on every input,
for the receiving party selected by `f`. -/
theorem one_sub_le_scoreU_routeOutput_of_isRoute
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (h : IsRoute P f δ) (x : X) (y : Y) : 1 - δ ≤ scoreU 1 (P.routeOutput (f x y) x y) := by
  have htr : (choiMatrix (P.routeOutput (f x y) x y)).trace = 1 := by
    obtain ⟨n, F, hF, hΦ⟩ := isChannel_routeOutput P (f x y) x y
    rw [hΦ]
    exact trace_choiMatrix_channelOf_eq_one hF
  have h1 := one_sub_scoreU_le_diamondError isIsometry_one _ htr
  have h2 : diamondError (P.routeOutput (f x y) x y) (adConj 1) ≤ δ := by
    rw [ControlledNLQC.routeOutput, ← ptraceB_comp_reindexMap_prodUnique_symm]
    exact (diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans (h x y)
  linarith

/-- **BB84: half-diamond error `δ` for `f`-measure`(I, H)` gives BB84 success `≥ 1 - δ`** on
every input. -/
theorem one_sub_le_bb84ChannelSuccess_of_implements
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (h : ImplementsControlled P f (measureIH Unit) δ) (x : X) (y : Y) :
    1 - δ ≤ bb84ChannelSuccess (P.channel x y) (f x y) := by
  have hb : ∀ b : Fin 2, 1 - δ ≤ (P.channel x y (bb84State (f x y) b) (b, b) (b, b)).re :=
    fun b => by
      have h1 := one_sub_re_le_traceDist_single
        (by rw [(P.isChannel_channel x y).trace_eq, trace_bb84State] :
          trace (P.channel x y (bb84State (f x y) b)) = 1) (b, b)
      rw [← measureIH_bb84State (f x y) b, traceDist_comm] at h1
      have h2 := traceDist_apply_le_diamondError (P.channel x y) (measureIH Unit (f x y))
        (traceNorm_bb84State (f x y) b)
      linarith [h x y]
  unfold bb84ChannelSuccess
  rw [Fin.sum_univ_two]
  linarith [hb 0, hb 1]

end Diamond

/-- An average of values `≥ c` over nonempty input sets is `≥ c`. -/
theorem le_inputAverage {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {s : X → Y → ℝ} {c : ℝ} (h : ∀ x y, c ≤ s x y) : c ≤ inputAverage s := by
  unfold inputAverage
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ _x : X, ∑ _y : Y, c ≤ ∑ x, ∑ y, s x y :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hX hY)]
  linarith

end BoundedWorkspace

open BoundedWorkspace

/-! ### The charged dilation of an LOSQC protocol -/

namespace BoundedWorkspaceStrategy

variable {X Y : Type} (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))

/-- The input qubit and Alice's resource fit in her first-stage output: an embedding exists. -/
theorem exists_embeddings [Nonempty X] [Nonempty Y] :
    Nonempty (Fin 2 × P.RA ↪ P.KA × P.MA) ∧ Nonempty (Unit × P.RB ↪ P.KB × P.MB) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ⟨Function.Embedding.nonempty_of_card_le (P.encA_isometry x).card_le,
    Function.Embedding.nonempty_of_card_le (P.encB_isometry y).card_le⟩

/-- **The intercepted qubit is charged to Alice**: her workspace has dimension at least
`2 |R_A|`. -/
theorem two_mul_card_resourceA_le (jA : Fin 2 × P.RA ↪ P.KA × P.MA) :
    2 * Fintype.card P.RA ≤ Fintype.card P.KA * Fintype.card P.MA := by
  simpa using Fintype.card_le_of_embedding jA

/-- Bob's workspace has dimension at least `|R_B|`. -/
theorem card_resourceB_le (jB : Unit × P.RB ↪ P.KB × P.MB) :
    Fintype.card P.RB ≤ Fintype.card P.KB * Fintype.card P.MB := by
  simpa using Fintype.card_le_of_embedding jB

/-- Alice's first-stage unitary: an extension of `P.encA x` along `jA`. -/
noncomputable def dilationA (jA : Fin 2 × P.RA ↪ P.KA × P.MA) (x : X) :
    Matrix (P.KA × P.MA) (P.KA × P.MA) ℂ :=
  Classical.choose (NLQC.Math.exists_unitary_extension (P.encA x) (P.encA_isometry x) jA)

/-- Bob's first-stage unitary: an extension of `P.encB y` along `jB`. -/
noncomputable def dilationB (jB : Unit × P.RB ↪ P.KB × P.MB) (y : Y) :
    Matrix (P.KB × P.MB) (P.KB × P.MB) ℂ :=
  Classical.choose (NLQC.Math.exists_unitary_extension (P.encB y) (P.encB_isometry y) jB)

theorem isIsometry_dilationA (jA : Fin 2 × P.RA ↪ P.KA × P.MA) (x : X) :
    IsIsometry (dilationA P jA x) :=
  (Classical.choose_spec
    (NLQC.Math.exists_unitary_extension (P.encA x) (P.encA_isometry x) jA)).1

theorem isIsometry_dilationB (jB : Unit × P.RB ↪ P.KB × P.MB) (y : Y) :
    IsIsometry (dilationB P jB y) :=
  (Classical.choose_spec
    (NLQC.Math.exists_unitary_extension (P.encB y) (P.encB_isometry y) jB)).1

theorem dilationA_mul (jA : Fin 2 × P.RA ↪ P.KA × P.MA) (x : X) :
    dilationA P jA x * coordinateInclusion jA = P.encA x := by
  have h := (Classical.choose_spec
    (NLQC.Math.exists_unitary_extension (P.encA x) (P.encA_isometry x) jA)).2
  ext a i
  simp only [Matrix.mul_apply, coordinateInclusion, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact h a i

theorem dilationB_mul (jB : Unit × P.RB ↪ P.KB × P.MB) (y : Y) :
    dilationB P jB y * coordinateInclusion jB = P.encB y := by
  have h := (Classical.choose_spec
    (NLQC.Math.exists_unitary_extension (P.encB y) (P.encB_isometry y) jB)).2
  ext a i
  simp only [Matrix.mul_apply, coordinateInclusion, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact h a i

/-- The embedding of Alice's input qubit (with Bob's trivial input) into the workspaces, with
the resource: `(ι_A ⊗ ι_B) J_η`. -/
noncomputable def inputEmbedding (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) :
    Matrix ((P.KA × P.MA) × (P.KB × P.MB)) (Fin 2 × Unit) ℂ :=
  (coordinateInclusion jA ⊗ₖ coordinateInclusion jB) * insertResource (Fin 2) Unit P.resource

theorem isIsometry_inputEmbedding (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) : IsIsometry (inputEmbedding P jA jB) :=
  ((isIsometry_coordinateInclusion jA).kronecker (isIsometry_coordinateInclusion jB)).mul
    (isIsometry_insertResource _ P.resource_unit)

/-- **The charged dilation of an LOSQC protocol** as a bounded coherent-workspace strategy on
the workspaces `K_A × M_A`, `K_B × M_B`: initial state `(ι_A ⊗ ι_B) (|Ω⟩_{Q R} ⊗ |η⟩)`,
first-stage unitaries extending `P.encA x`, `P.encB y`, and the decoders of `P`. -/
noncomputable def ofControlledNLQC (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) :
    BoundedWorkspaceStrategy X Y P.KA P.MA P.KB P.MB (Fin 2) (Fin 2) where
  EA := P.EA
  EB := P.EB
  state := (inputEmbedding P jA jB ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellInput
  state_unit := (((isIsometry_inputEmbedding P jA jB).kronecker
    isIsometry_one).isUnitVector_mulVec_iff _).mpr isUnitVector_bellInput
  encA := dilationA P jA
  encB := dilationB P jB
  decA := P.decA
  decB := P.decB
  encA_unitary := isIsometry_dilationA P jA
  encB_unitary := isIsometry_dilationB P jB
  decA_isometry := P.decA_isometry
  decB_isometry := P.decB_isometry

/-- **The dilation implements the protocol on the embedded input.** -/
theorem channel_ofControlledNLQC_comp (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) (x : X) (y : Y) :
    ((ofControlledNLQC P jA jB).channel x y).comp (adConj (inputEmbedding P jA jB)) =
      P.channel x y := by
  rw [ControlledNLQC.channel_eq_comp, adConj_comp_adConj]
  change ((kronMap (channelOf (P.decA x y)) (channelOf (P.decB x y))).comp
    ((reindexMap (exchangeEquiv P.KA P.MA P.KB P.MB).symm).comp
      (adConj (dilationA P jA x ⊗ₖ dilationB P jB y)))).comp
        (adConj (inputEmbedding P jA jB)) = _
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, adConj_comp_adConj, inputEmbedding,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, dilationA_mul, dilationB_mul]

/-- **The final states agree**: on outputs and reference, the dilation's final state is
`(P.channel x y ⊗ id_R)(|Ω⟩⟨Ω|)`. -/
theorem finalState_ofControlledNLQC (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) (x : X) (y : Y) :
    (ofControlledNLQC P jA jB).finalState x y = channelTestState (P.channel x y) := by
  have hv : (ofControlledNLQC P jA jB).initialState =
      amplify (adConj (inputEmbedding P jA jB)) (Fin 2) (vecMulVec bellInput (star bellInput)) := by
    rw [ClassicalCommunication.amplify_adConj]
    ext p q
    simp only [initialState, ofControlledNLQC, vecMulVec_apply, Pi.star_apply, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [finalState, finalStateOf, hv, ← amplify_comp, channel_ofControlledNLQC_comp]
  rfl

/-- **The routing success is preserved**: it is the entanglement fidelity of `P`. -/
theorem routeSuccess_ofControlledNLQC (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) (f : X → Y → Bool) (x : X) (y : Y) :
    (ofControlledNLQC P jA jB).routeSuccess f x y = scoreU 1 (P.routeOutput (f x y) x y) := by
  change testScore (routeTest (f x y)) ((ofControlledNLQC P jA jB).finalState x y) = _
  rw [finalState_ofControlledNLQC, testScore_routeTest_channelTestState]
  rfl

/-- **The BB84 success is preserved**: it is the success-probability form for `P`. -/
theorem bb84Success_ofControlledNLQC (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) (f : X → Y → Bool) (x : X) (y : Y) :
    (ofControlledNLQC P jA jB).bb84Success f x y = bb84ChannelSuccess (P.channel x y) (f x y) := by
  change testScore (bb84Test (f x y)) ((ofControlledNLQC P jA jB).finalState x y) = _
  rw [finalState_ofControlledNLQC, testScore_bb84Test_channelTestState]

/-- **Routing error transfers to the dilation**: `IsRoute P f δ` gives routing success
`≥ 1 - δ` on every input. -/
theorem routeSuccess_ofControlledNLQC_of_isRoute {f : X → Y → Bool} {δ : ℝ}
    (h : IsRoute P f δ) (jA : Fin 2 × P.RA ↪ P.KA × P.MA) (jB : Unit × P.RB ↪ P.KB × P.MB)
    (x : X) (y : Y) : 1 - δ ≤ (ofControlledNLQC P jA jB).routeSuccess f x y := by
  rw [routeSuccess_ofControlledNLQC]
  exact one_sub_le_scoreU_routeOutput_of_isRoute h x y

/-- **`f`-measure error transfers to the dilation**: half-diamond error `δ` for `measureIH`
gives BB84 success `≥ 1 - δ` on every input. -/
theorem bb84Success_ofControlledNLQC_of_implements {f : X → Y → Bool} {δ : ℝ}
    (h : ImplementsControlled P f (measureIH Unit) δ) (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) (x : X) (y : Y) :
    1 - δ ≤ (ofControlledNLQC P jA jB).bb84Success f x y := by
  rw [bb84Success_ofControlledNLQC]
  exact one_sub_le_bb84ChannelSuccess_of_implements h x y

theorem avgRouteSuccess_ofControlledNLQC_of_isRoute [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y]
    {f : X → Y → Bool} {δ : ℝ} (h : IsRoute P f δ) (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) : 1 - δ ≤ (ofControlledNLQC P jA jB).avgRouteSuccess f :=
  le_inputAverage fun x y => routeSuccess_ofControlledNLQC_of_isRoute P h jA jB x y

theorem avgBB84Success_ofControlledNLQC_of_implements [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y]
    {f : X → Y → Bool} {δ : ℝ} (h : ImplementsControlled P f (measureIH Unit) δ)
    (jA : Fin 2 × P.RA ↪ P.KA × P.MA) (jB : Unit × P.RB ↪ P.KB × P.MB) :
    1 - δ ≤ (ofControlledNLQC P jA jB).avgBB84Success f :=
  le_inputAverage fun x y => bb84Success_ofControlledNLQC_of_implements P h jA jB x y

end BoundedWorkspaceStrategy

end NLQC.Core
