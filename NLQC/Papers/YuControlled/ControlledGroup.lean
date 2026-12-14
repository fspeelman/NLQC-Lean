module

public import NLQC.Core.Protocols.ProjectiveGroupProtocol
public import NLQC.Core.Protocols.MaxEntangledRank

@[expose] public section

/-!
# Yu, Section II: fast protocols for controlled projective-group unitaries
-/

namespace NLQC.Papers.YuControlled

open Matrix NLQC NLQC.Core NLQC.Math
open scoped Kronecker

variable {G ιA ιB : Type} [Group G] [Fintype G] [DecidableEq G]
variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable (V : UnitaryProjectiveRep G ιB)

section FullGroup

/-- The controlled unitary `𝒰 = ∑_{k ∈ G} |k⟩⟨k| ⊗ V k` [Yu, `eqn2`] with `S = G`. -/
noncomputable def controlledUnitary : Matrix (G × ιB) (G × ιB) ℂ :=
  ∑ k, single k k (1 : ℂ) ⊗ₖ V k

theorem controlledUnitary_eq_controlledGate :
    controlledUnitary V = controlledGate (computationalBasis G) fun k => V (id k) := rfl

/-- **The protocol of [Yu, Fig. 1]** for a labelling `lab` of `G` by `0, …, N - 1`. -/
noncomputable def protocol (lab : G ≃ Fin (Fintype.card G)) :
    NLQC.ClassicalCommunication.FiniteClassicalProtocol G ιB G G G ιB Unit Unit G
      (Fin (Fintype.card G)) Unit Unit G ιB Unit Unit :=
  projectiveGroupProtocol V (computationalBasis G) id (FlatReadout.fourier lab)

/-- The resource is `N^{-1/2} ∑ⱼ |j⟩_a |j⟩_b` [Yu, `eqn4`]. -/
theorem resource_protocol (lab : G ≃ Fin (Fintype.card G)) :
    (protocol V lab).resource = maxEntangled G := rfl

/-- The resource has Schmidt rank exactly `N = |G|`, i.e. `log₂ N` ebits. -/
theorem schmidtRank_resource_protocol (lab : G ≃ Fin (Fintype.card G)) :
    schmidtRank (protocol V lab).resource = Fintype.card G := by
  rw [resource_protocol]
  exact schmidtRank_maxEntangled

omit [Fintype G] in
/-- Alice's gate `R_k` of [Yu, `eqn5`]: `R_k |j⟩ = λ(k, j⁻¹)/λ(j⁻¹, j) |j k⁻¹⟩`. -/
theorem twistedShift_apply' (k l j : G) :
    twistedShift V k l j =
      if l = j * k⁻¹ then V.factor k j⁻¹ / V.factor j⁻¹ j else 0 :=
  twistedShift_apply V k l j

/-- Alice's correction is the diagonal gate `D_{lm} = ∑ₖ e^{-2πi m ⌜l k⌝/N} |k⟩⟨k|` of
[Yu, `eqn5`]. -/
theorem yuCorrectionA_eq_diagonal (lab : G ≃ Fin (Fintype.card G)) (l : G)
    (m : Fin (Fintype.card G)) :
    yuCorrectionA (computationalBasis G) id (FlatReadout.fourier lab) l m =
      diagonal fun k => star (fourierPhase (Fintype.card G) m (lab (l * k))) := by
  rw [yuCorrectionA, ProjectiveResolution.spectral, ← sum_single_eq_diagonal]
  simp [computationalBasis, FlatReadout.fourier, smul_single]

/-- **The state evolution [Yu, `eqn7`]**: after the exchange of `(l, m)` and the corrections
`D_{lm}` and `V_{l⁻¹}`, the branch is `N⁻¹ 𝒰`, for every outcome. -/
theorem correctedBranch_protocol (lab : G ≃ Fin (Fintype.card G)) (l : G)
    (m : Fin (Fintype.card G)) :
    (yuCorrectionA (computationalBasis G) id (FlatReadout.fourier lab) l m ⊗ₖ V l⁻¹) *
        (projectiveGroupMeasurement V (computationalBasis G) id (FlatReadout.fourier lab)).branch
          l m =
      (Fintype.card G : ℂ)⁻¹ • controlledUnitary V :=
  correctedBranch_projectiveGroupMeasurement V _ _ _ l m

/-- Each outcome pair `(l, m)` occurs with probability `N⁻²` for every input [Yu, after
`eqn7`]. -/
theorem conjTranspose_branch_mul_branch_protocol (lab : G ≃ Fin (Fintype.card G)) (l : G)
    (m : Fin (Fintype.card G)) :
    ((projectiveGroupMeasurement V (computationalBasis G) id
        (FlatReadout.fourier lab)).branch l m)ᴴ *
      (projectiveGroupMeasurement V (computationalBasis G) id
        (FlatReadout.fourier lab)).branch l m =
      ((Fintype.card G : ℂ) ^ 2)⁻¹ • (1 : Matrix (G × ιB) (G × ιB) ℂ) :=
  conjTranspose_branch_mul_branch_projectiveGroupMeasurement V _ _ _ l m

/-- The protocol of [Yu, Fig. 1] implements `𝒰` exactly. -/
theorem operationalChannel_protocol (lab : G ≃ Fin (Fintype.card G)) :
    (protocol V lab).operationalChannel = adConj (controlledUnitary V) :=
  operationalChannel_projectiveGroupProtocol V _ _ _

/-- **[Yu, Sec. II.A]** The controlled projective-group unitary
`∑_{k ∈ G} |k⟩⟨k| ⊗ V k` has an exact LOSCC protocol whose resource is maximally entangled
of Schmidt rank `|G|`. -/
theorem controlledProjectiveGroup_hasExactLOSCC :
    HasExactLOSCC (controlledUnitary V) (Fintype.card G) :=
  hasExactLOSCC_controlledProjectiveRep V (computationalBasis G) id

/-- **[Yu, `eqn1`], `S = G`**: with orthogonal projectors `Pₖ` of any rank on Alice's
space, `∑ₖ Pₖ ⊗ V k` has an exact LOSCC protocol with Schmidt rank `|G|`. -/
theorem controlledProjectiveGroup_projectors_hasExactLOSCC (P : ProjectiveResolution G ιA) :
    HasExactLOSCC (∑ k, P.proj k ⊗ₖ V k) (Fintype.card G) :=
  hasExactLOSCC_controlledProjectiveRep V P id

end FullGroup

section Subset

variable (S : Finset G)

/-- The subset-controlled unitary `∑_{k ∈ S} |k⟩⟨k| ⊗ V k` [Yu, `eqn2`, Sec. II.B]; Alice's
space has the basis `{|k⟩ : k ∈ S}`. -/
noncomputable def subsetControlledUnitary : Matrix (S × ιB) (S × ιB) ℂ :=
  ∑ k : S, single k k (1 : ℂ) ⊗ₖ V k

/-- **[Yu, Sec. II.B]** For any subset `S` of `G`, `∑_{k ∈ S} |k⟩⟨k| ⊗ V k` has an exact
LOSCC protocol (the protocol of Fig. 1 with `R_k` restricted to `k ∈ S`) whose resource is
maximally entangled of Schmidt rank `|G|`. -/
theorem subsetControlledProjectiveGroup_hasExactLOSCC :
    HasExactLOSCC (subsetControlledUnitary V S) (Fintype.card G) :=
  hasExactLOSCC_controlledProjectiveRep V (computationalBasis S) Subtype.val

/-- **[Yu, `eqn1`, Sec. II.B]** With orthogonal projectors `Pₖ` (`k ∈ S`) of any rank,
`∑_{k ∈ S} Pₖ ⊗ V k` has an exact LOSCC protocol with Schmidt rank `|G|`. -/
theorem subsetControlledProjectiveGroup_projectors_hasExactLOSCC
    (P : ProjectiveResolution S ιA) :
    HasExactLOSCC (∑ k : S, P.proj k ⊗ₖ V k) (Fintype.card G) :=
  hasExactLOSCC_controlledProjectiveRep V P Subtype.val

end Subset

end NLQC.Papers.YuControlled
