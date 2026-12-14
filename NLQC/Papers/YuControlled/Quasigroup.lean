module

public import NLQC.Core.Protocols.QuasigroupProtocol

@[expose] public section

/-!
# Yu, Section III: the approximate right-quasigroup protocol (Theorem 1)
-/

namespace NLQC.Papers.YuControlled

open Matrix NLQC NLQC.Core NLQC.Math
open scoped Kronecker

variable {Q ιB : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
variable [Fintype ιB] [DecidableEq ιB]
variable (q : RightQuasigroup Q) (V : Q → Matrix ιB ιB ℂ) (hV : ∀ k, V k ∈ unitaryGroup ιB ℂ)

section Subset

variable (S : Finset Q)

omit [Fintype Q] [Nonempty Q] [Fintype ιB] [DecidableEq ιB] in
/-- The controlled unitary `𝒰 = ∑_{k ∈ S} |k⟩⟨k| ⊗ V_k` of [Yu, `eqn12`]. -/
theorem subsetControlledQuasigroup_eq :
    (∑ k : S, single k k (1 : ℂ) ⊗ₖ V k) =
      controlledGate (computationalBasis S) fun k => V (Subtype.val k) := rfl

include hV in
/-- **[Yu, Theorem 1]** For a subset `S` of a finite right quasigroup `Q` and an
`(η, δ)`-approximate unitary representation `V` of `Q`, the protocol of [Yu, Fig. 2] (with
the Fourier readout for any labelling `lab` of `Q`) implements `∑_{k ∈ S} |k⟩⟨k| ⊗ V_k` with
`‖ℰ - ℰ_𝒰‖⋄ ≤ 2√(η² + 4δ)`. -/
theorem subsetControlledUnitary_quasigroup_theoremOne {η δ : ℝ}
    (hrep : IsApproxUnitaryRep q V η δ) (lab : Q ≃ Fin (Fintype.card Q)) :
    diamondNorm ((quasigroupProtocol q V hV (computationalBasis S) Subtype.val
        (FlatReadout.fourier lab)).operationalChannel -
      adConj (∑ k : S, single k k (1 : ℂ) ⊗ₖ V k)) ≤ 2 * √(η ^ 2 + 4 * δ) :=
  diamondNorm_quasigroupProtocol_sub_le q V hV _ _ _ hrep

include hV in
/-- **[Yu, Theorem 1], LOSCC form**: `∑_{k ∈ S} |k⟩⟨k| ⊗ V_k` has an approximate LOSCC protocol
with normalized diamond error `√(η² + 4δ)` and a maximally entangled resource of Schmidt rank
`|Q|`. -/
theorem subsetControlledQuasigroup_hasApproxLOSCC {η δ : ℝ}
    (hrep : IsApproxUnitaryRep q V η δ) :
    HasApproxLOSCC (∑ k : S, single k k (1 : ℂ) ⊗ₖ V k) (Fintype.card Q) (√(η ^ 2 + 4 * δ)) :=
  hasApproxLOSCC_controlledQuasigroup q V hV (computationalBasis S) Subtype.val hrep

end Subset

include hV in
/-- **[Yu, `eqn33`]** Redundant terms: for any labels `k : I → Q`,
`∑ᵢ |i⟩⟨i| ⊗ V_{k(i)}` has an approximate LOSCC protocol with normalized diamond error
`√(η² + 4δ)` and Schmidt rank `|Q|`. -/
theorem redundantControlledQuasigroup_hasApproxLOSCC {I : Type} [Fintype I] [DecidableEq I]
    (k : I → Q) {η δ : ℝ} (hrep : IsApproxUnitaryRep q V η δ) :
    HasApproxLOSCC (∑ i, single i i (1 : ℂ) ⊗ₖ V (k i)) (Fintype.card Q) (√(η ^ 2 + 4 * δ)) :=
  hasApproxLOSCC_controlledQuasigroup q V hV (computationalBasis I) k hrep

open scoped Matrix.Norms.L2Operator in
omit [Nonempty Q] in
/-- A linear unitary representation of a finite group (factor system `1`) is an
`(η, 0)`-approximate unitary representation of the group as a right quasigroup, for every
`η > 0`: `V_{j k⁻¹} V_k = V_j` for all `j, k`. -/
theorem isApproxUnitaryRep_ofGroup {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (W : UnitaryProjectiveRep G ιB) (hW : ∀ g h, W.factor g h = 1) {η : ℝ} (hη : 0 < η) :
    IsApproxUnitaryRep (RightQuasigroup.ofGroup G) (fun g => W g) η 0 := by
  intro k
  have h : ∀ j, opNorm (W ((RightQuasigroup.ofGroup G).ldiv j k) * W k - W j) < η := by
    intro j
    rw [RightQuasigroup.ofGroup_ldiv]
    rw [W.map_mul, hW, one_smul, inv_mul_cancel_right, sub_self, opNorm_eq_l2_opNorm, norm_zero]
    exact hη
  rw [Finset.filter_true_of_mem fun j _ => h j, Finset.card_univ, sub_zero, mul_one]

end NLQC.Papers.YuControlled
