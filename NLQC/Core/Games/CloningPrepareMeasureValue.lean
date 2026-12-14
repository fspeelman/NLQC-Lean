module

public import NLQC.Core.Games.CloningPrepareMeasure
public import NLQC.Core.Workspace.BB84WorkspaceGame

@[expose] public section

/-!
# The exact No-PE value of prepare-and-measure routing

Escolà-Farràs–Colisson Palais–Speelman, arXiv:2410.22157v1, `thm:routing_3/4`, for the protocol
as printed: the verifier sends one of the BB84 states and the receiving verifier measures the
returned qubit in its basis (`NLQC.Core.CloningGame.bb84RoutingValue`). Without pre-shared
entanglement its value is **exactly** `β = 1/2 + √2/4 = (1 + 1/√2)/2`, the BB84 monogamy value,
attained by the phase-covariant cloning attack `pcProtocol`.

* `bb84Fidelity_eq`: the prepare-and-measure acceptance as `¼ Σ_{θ,x} Tr(F^θ_x Λ(F^θ_x))`.
* `trace_kronecker_mul_choiMatrix`: `Tr[(M ⊗ F) J(Φ)] = d⁻¹ Tr[M Φ(Fᵀ)]`.
* `bb84Fidelity_add_le`: for every channel `W : Q → K × M` (Alice's first stage) and recovery
  channels `𝒜 : K → Q`, `ℬ : M → Q`, the two acceptances sum to at most `1 + 1/√2`. Proof:
  pass to the Choi state of `W` and dual POVMs of the receivers; pair Alice's basis-`0` term
  with Bob's basis-`1` term and vice versa, each pair bounded by the marginal Loewner bound
  `NLQC.Core.BB84Game.posSemidef_smul_one_sub_marginal_add`.
* `NoPE.bb84RoutingValue_le`, `isGreatest_bb84RoutingValue_noPE`: the exact value.
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.BB84Game
  NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

/-- The BB84 states of the routing protocol are the bases `qubitBasis`. -/
theorem bb84State_eq_qubitBasis (θ b : Bool) :
    bb84State (θ, b) = qubitBasis θ (if b then 1 else 0) := by
  funext q
  cases θ <;> cases b <;> fin_cases q <;>
    simp [bb84State, qubitBasis, compVec, hadVec, pmCoeff, ← Complex.ofReal_inv]

theorem star_dotProduct_mulVec_eq_trace (v : Fin 2 → ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = trace (pureState v * M) := by
  simp only [dotProduct, mulVec, trace, diag, Matrix.mul_apply, pureState, vecMulVec_apply,
    Pi.star_apply, Fin.sum_univ_two]
  ring

/-- **The prepare-and-measure acceptance** `¼ Σ_{θ,x} Tr(F^θ_x Λ(F^θ_x))`. -/
theorem bb84Fidelity_eq (Λ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    bb84Fidelity Λ = (∑ θ, ∑ x, (trace (bb84Effect θ x * Λ (bb84Effect θ x))).re) / 4 := by
  simp only [bb84Fidelity, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two,
    star_dotProduct_mulVec_eq_trace, bb84State_eq_qubitBasis, bb84Effect, Bool.false_eq_true,
    ↓reduceIte]
  ring

/-- **Pairing with a Choi matrix**: `Tr[(M ⊗ F) J(Φ)] = d⁻¹ Tr[M Φ(Fᵀ)]`. -/
theorem trace_kronecker_mul_choiMatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (M : Matrix κ κ ℂ)
    (F : Matrix ι ι ℂ) :
    trace ((M ⊗ₖ F) * choiMatrix Φ) = (Fintype.card ι : ℂ)⁻¹ * trace (M * Φ Fᵀ) := by
  have hF : Fᵀ = ∑ i, ∑ j, F j i • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hF, choiMatrix_eq_sum]
  simp only [map_sum, map_smul, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, ← mul_kronecker_mul, trace_kronecker, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : trace (F * Matrix.single i j (1 : ℂ)) = F j i := by
    simp [trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  rw [this]
  ring

theorem bb84Effect_transpose (θ : Bool) (x : Fin 2) : (bb84Effect θ x)ᵀ = bb84Effect θ x := by
  ext i j
  simp only [transpose_apply, bb84Effect, pureState, vecMulVec_apply, Pi.star_apply,
    BoundedWorkspace.star_qubitBasis]
  ring

variable {K M : Type} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

/-- **Each prepare-and-measure acceptance on the Choi state**: with the dual POVM `P^θ` of the
receiver's basis-`θ` readout, `Tr(F^θ_x Λ(F^θ_x)) = 2 Tr[((P^θ_x ⊗ 1) ⊗ F^θ_x) J(W)]`. -/
theorem trace_bb84Effect_comp_ptraceB (W : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (K × M) (K × M) ℂ)
    (𝒜 : Matrix K K ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (θ : Bool) (x : Fin 2)
    {P : Matrix K K ℂ} (hP : ∀ Y, trace (bb84Effect θ x * 𝒜 Y) = trace (P * Y)) :
    trace (bb84Effect θ x * (𝒜 ∘ₗ ptraceB K M ∘ₗ W) (bb84Effect θ x)) =
      2 * trace (((P ⊗ₖ (1 : Matrix M M ℂ)) ⊗ₖ bb84Effect θ x) * choiMatrix W) := by
  rw [trace_kronecker_mul_choiMatrix, bb84Effect_transpose, LinearMap.comp_apply,
    LinearMap.comp_apply, hP, Broadcast.trace_mul_ptraceB]
  simp

theorem trace_bb84Effect_comp_ptraceA (W : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (K × M) (K × M) ℂ)
    (ℬ : Matrix M M ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (θ : Bool) (x : Fin 2)
    {Q : Matrix M M ℂ} (hQ : ∀ Y, trace (bb84Effect θ x * ℬ Y) = trace (Q * Y)) :
    trace (bb84Effect θ x * (ℬ ∘ₗ ptraceA K M ∘ₗ W) (bb84Effect θ x)) =
      2 * trace ((((1 : Matrix K K ℂ) ⊗ₖ Q) ⊗ₖ bb84Effect θ x) * choiMatrix W) := by
  rw [trace_kronecker_mul_choiMatrix, bb84Effect_transpose, LinearMap.comp_apply,
    LinearMap.comp_apply, hQ, Broadcast.trace_mul_ptraceA]
  simp

/-- The referee's BB84 measurement in basis `θ` as a POVM. -/
noncomputable def bb84POVM (θ : Bool) : FinitePOVM (Fin 2) (Fin 2) :=
  rankOnePOVM (qubitBasis θ) (pureState_qubitBasis_sum θ)

/-- **The prepare-and-measure cloning bound**: for every channel `W : Q → K × M` and recovery
channels `𝒜 : K → Q`, `ℬ : M → Q` (arbitrary environments), the BB84 acceptances of the two
marginal channels sum to at most `1 + 1/√2`. -/
theorem bb84Fidelity_add_le {W : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (K × M) (K × M) ℂ}
    (hW : IsChannel W) {𝒜 : Matrix K K ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    {ℬ : Matrix M M ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ} (h𝒜 : IsChannel 𝒜) (hℬ : IsChannel ℬ) :
    bb84Fidelity (𝒜 ∘ₗ ptraceB K M ∘ₗ W) + bb84Fidelity (ℬ ∘ₗ ptraceA K M ∘ₗ W) ≤
      1 + (Real.sqrt 2)⁻¹ := by
  obtain ⟨n, F, hF, rfl⟩ := hW
  have hω := posSemidef_choiMatrix_channelOf F
  have hω1 := trace_choiMatrix_channelOf_eq_one hF
  set ω := choiMatrix (channelOf F)
  choose P hP using fun θ => BB84Game.exists_dualPOVM (bb84POVM θ) h𝒜
  choose Q hQ using fun θ => BB84Game.exists_dualPOVM (bb84POVM θ) hℬ
  -- the four marginal scores `a θ` (Alice) and `b θ` (Bob)
  set a : Bool → ℝ := fun θ => (trace ((∑ x, ((P θ).effect x ⊗ₖ (1 : Matrix M M ℂ)) ⊗ₖ
    bb84Effect θ x) * ω)).re
  set b : Bool → ℝ := fun θ => (trace ((∑ x, ((1 : Matrix K K ℂ) ⊗ₖ (Q θ).effect x) ⊗ₖ
    bb84Effect θ x) * ω)).re
  have hA' : ∀ θ, ∑ x, (trace (bb84Effect θ x *
      (𝒜 ∘ₗ ptraceB K M ∘ₗ channelOf F) (bb84Effect θ x))).re = 2 * a θ := fun θ => by
    simp only [a, Finset.sum_mul, trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [trace_bb84Effect_comp_ptraceB (channelOf F) 𝒜 θ x (hP θ x)]
    simp [Complex.mul_re, ω]
  have hB' : ∀ θ, ∑ x, (trace (bb84Effect θ x *
      (ℬ ∘ₗ ptraceA K M ∘ₗ channelOf F) (bb84Effect θ x))).re = 2 * b θ := fun θ => by
    simp only [b, Finset.sum_mul, trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [trace_bb84Effect_comp_ptraceA (channelOf F) ℬ θ x (hQ θ x)]
    simp [Complex.mul_re, ω]
  have hA : bb84Fidelity (𝒜 ∘ₗ ptraceB K M ∘ₗ channelOf F) = (a false + a true) / 2 := by
    rw [bb84Fidelity_eq, Fintype.sum_bool, hA', hA']
    ring
  have hB : bb84Fidelity (ℬ ∘ₗ ptraceA K M ∘ₗ channelOf F) = (b false + b true) / 2 := by
    rw [bb84Fidelity_eq, Fintype.sum_bool, hB', hB']
    ring
  have key : ∀ θ : Bool, a θ + b (!θ) ≤ 1 + (Real.sqrt 2)⁻¹ := fun θ => by
    have hc : ∀ x y, ((((1 + (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (bb84Effect θ x + bb84Effect (!θ) y)).PosSemidef := fun x y => by
      cases θ
      · exact posSemidef_bb84Effect_add x y
      · have h := posSemidef_bb84Effect_add y x
        rwa [add_comm (bb84Effect false y)] at h
    have h := effectScore_nonneg (posSemidef_smul_one_sub_marginal_add hc (P θ) (Q (!θ))) hω
    rw [effectScore, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, Matrix.smul_mul,
      Matrix.one_mul, trace_smul, hω1, smul_eq_mul, mul_one, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re] at h
    simp only [a, b]
    linarith
  have k0 := key false
  have k1 := key true
  simp only [Bool.not_false, Bool.not_true] at k0 k1
  rw [hA, hB]
  linarith

/-- **The exact upper bound for prepare-and-measure routing without pre-shared entanglement**:
every No-PE attack has `bb84RoutingValue ≤ 1/2 + √2/4`. -/
theorem NoPE.bb84RoutingValue_le {P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : NoPE P) : bb84RoutingValue P ≤ 1 / 2 + √2 / 4 := by
  obtain ⟨a, b, ha, hb, hab⟩ := hP
  have hA : P.routeOutput false () false =
      (channelOf (P.decA () false) ∘ₗ channelOf (appendBob P b false)) ∘ₗ
        ptraceB P.KA P.MA ∘ₗ adConj (aliceIso P a ()) := by
    rw [ControlledNLQC.routeOutput_false, aliceMid_noPE P hab, channelOf_eq_comp (aliceIso P a ())]
    simp only [LinearMap.comp_assoc]
  have hB : P.routeOutput true () true =
      (channelOf (P.decB () true) ∘ₗ channelOf (prependBob P b true)) ∘ₗ
        ptraceA P.KA P.MA ∘ₗ adConj (aliceIso P a ()) := by
    rw [ControlledNLQC.routeOutput_true, bobMid_noPE P hab]
    simp only [LinearMap.comp_assoc]
  have h := bb84Fidelity_add_le (isChannel_adConj (isIsometry_aliceIso P ha ()))
    ((isChannel_channelOf (P.decA_isometry () false)).comp
      (isChannel_channelOf (isIsometry_appendBob P hb false)))
    ((isChannel_channelOf (P.decB_isometry () true)).comp
      (isChannel_channelOf (isIsometry_prependBob P hb true)))
  rw [bb84RoutingValue, hA, hB, ← one_half_add_sqrt_two_div_four, pmCoeff]
  linarith

/-- **The exact No-PE value of the printed prepare-and-measure routing protocol**:
`1/2 + √2/4 = (1 + 1/√2)/2`, the BB84 monogamy value `β`, attained by the phase-covariant
cloning attack. -/
theorem isGreatest_bb84RoutingValue_noPE :
    IsGreatest {v | ∃ P : ControlledNLQC Unit Bool (Fin 2) Unit (Fin 2) (Fin 2), NoPE P ∧
      bb84RoutingValue P = v} (1 / 2 + √2 / 4) :=
  ⟨⟨pcProtocol, pcProtocol_noPE, pcProtocol_bb84RoutingValue⟩, by
    rintro _ ⟨P, hP, rfl⟩
    exact hP.bb84RoutingValue_le⟩

end NLQC.Core.CloningGame
