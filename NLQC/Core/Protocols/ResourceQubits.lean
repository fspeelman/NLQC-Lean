module

public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.LOSCCDefs
public import NLQC.Core.Models.ClassicalCommunication.ResourceSupport

@[expose] public section

/-!
# Resource qubits from Schmidt rank

A protocol whose resource has Schmidt rank `r ≤ R` can be run with a resource
on exactly `r × r` coordinates: the support inclusions are absorbed into the
instruments (`exists_resource_support_factorization`), the complete
operational channel is unchanged, and the resource entropy is unchanged
because the Schmidt weights are (`resourceEntropy_kronecker_mulVec`). Hence
`HasApproxLOSCCS U R ε E` gives an implementation within the joint dimension
budget `2⌈log₂ R⌉` (`HasApproxLOSCCS.toQubits`). Conversely, a resource within
the dimension budget `q` has Schmidt rank at most `⌊√(2^q)⌋`
(`HasApproxLOSCCQ.toRank`).

`HasApproxLOSCCQ` bounds the product `|R_A| |R_B|` of the two register
dimensions, not the physical qubits of each laboratory; those are counted by
`HasApproxLOSCCPhys` and `HasApproxLOSCCPhysQ` (`PhysicalQubits`).
-/

namespace NLQC.Core

open Matrix Complex NLQC ClassicalCommunication
open scoped Kronecker

section Entropy

/-- The resource matrix of `(J_A ⊗ J_B) η` is `J_A M J_Bᵀ`. -/
theorem resourceMatrix_kronecker_mulVec {ρA ρB ρA' ρB' : Type} [Fintype ρA'] [Fintype ρB']
    (JA : Matrix ρA ρA' ℂ) (JB : Matrix ρB ρB' ℂ) (η : ρA' × ρB' → ℂ) :
    resourceMatrix ((JA ⊗ₖ JB) *ᵥ η) = JA * resourceMatrix η * JBᵀ := by
  have h := kronecker_mulVec_coefficients JA JB (resourceMatrix η)
  have hη : (fun p : ρA' × ρB' => resourceMatrix η p.1 p.2) = η := rfl
  rw [hη] at h
  ext i j
  rw [resourceMatrix_apply, h]

/-- **Local isometric inclusions do not change the resource entropy**: the
Schmidt weights of `(J_A ⊗ J_B) η` are those of `η`, padded by zeros. -/
theorem resourceEntropy_kronecker_mulVec {ρA ρB ρA' ρB' : Type} [Fintype ρA] [Fintype ρB]
    [Fintype ρA'] [Fintype ρB'] [DecidableEq ρA] [DecidableEq ρA'] [DecidableEq ρB']
    (JA : Matrix ρA ρA' ℂ) (JB : Matrix ρB ρB' ℂ) (hJA : IsIsometry JA) (hJB : IsIsometry JB)
    (η : ρA' × ρB' → ℂ) :
    resourceEntropy ((JA ⊗ₖ JB) *ᵥ η) = resourceEntropy η := by
  set B := resourceMatrix η
  set H := B * Bᴴ
  have hH : H.IsHermitian := isHermitian_mul_conjTranspose_self B
  set U : Matrix ρA' ρA' ℂ := (hH.eigenvectorUnitary : Matrix ρA' ρA' ℂ)
  set D : Matrix ρA' ρA' ℂ := diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ))
  have hHU : H = U * D * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hJB' : JBᵀ * JBᵀᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      hJB.conjTranspose_mul_self, transpose_one]
  have hM : resourceMatrix ((JA ⊗ₖ JB) *ᵥ η) * (resourceMatrix ((JA ⊗ₖ JB) *ᵥ η))ᴴ =
      (JA * U) * D * (JA * U)ᴴ := by
    rw [resourceMatrix_kronecker_mulVec, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_assoc (JA * B), ← Matrix.mul_assoc JBᵀ, hJB',
      Matrix.one_mul, Matrix.mul_assoc JA, ← Matrix.mul_assoc B, ← Matrix.mul_assoc JA]
    change JA * H * JAᴴ = _
    rw [hHU]
    simp only [Matrix.mul_assoc]
  have hP : (JA * U)ᴴ * (JA * U) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc JAᴴ,
      hJA.conjTranspose_mul_self, Matrix.one_mul, hUU]
  have h := sum_eigenvalues_isometry_conj (isHermitian_mul_conjTranspose_self _) (JA * U) hP
    hH.eigenvalues hM Real.negMulLog
  simp only [Real.negMulLog_zero, mul_zero, add_zero] at h
  unfold resourceEntropy schmidtWeights
  rw [h]

end Entropy

section Support

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB : Type}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
variable [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
variable [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
variable [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
variable [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]

/-- **Rank-sized resource registers with the same entropy.** Every finite
classical protocol has a version with resource registers of dimension exactly
`r = schmidtRank`, the same operational channel and the same resource
entropy. -/
theorem exists_resource_support_protocol_entropy
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB) :
    ∃ Q : FiniteClassicalProtocol ιA ιB
        (Fin (schmidtRank P.resource)) (Fin (schmidtRank P.resource))
        κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB,
      P.operationalChannel = Q.operationalChannel ∧
        resourceEntropy Q.resource = resourceEntropy P.resource := by
  obtain ⟨JA, JB, γ, hJA, hJB, hγ, hresource⟩ :=
    exists_resource_support_factorization P.resource P.resource_unit
  let Q : FiniteClassicalProtocol ιA ιB
      (Fin (schmidtRank P.resource)) (Fin (schmidtRank P.resource))
      κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB :=
    { resource := γ
      resource_unit := hγ
      instrumentA := P.instrumentA.precomposeIsometry
        ((1 : Matrix ιA ιA ℂ) ⊗ₖ JA) (isIsometry_one.kronecker hJA)
      instrumentB := P.instrumentB.precomposeIsometry
        ((1 : Matrix ιB ιB ℂ) ⊗ₖ JB) (isIsometry_one.kronecker hJB)
      decA := P.decA
      decB := P.decB
      decA_isometry := P.decA_isometry
      decB_isometry := P.decB_isometry }
  refine ⟨Q, ?_, ?_⟩
  · have hbranch (x : σA) (y : σB) (e : ηA) (f : ηB) :
        P.branchAmplitude x y e f = Q.branchAmplitude x y e f := by
      change NLQC.globalIsometry P.resource _ _ _ _ = _
      conv_lhs => rw [hresource]
      rw [globalIsometry_resource_inclusions]
      rfl
    simp only [FiniteClassicalProtocol.operationalChannel, hbranch]
  · change resourceEntropy γ = resourceEntropy P.resource
    have h := resourceEntropy_kronecker_mulVec JA JB hJA hJB γ
    rw [← hresource] at h
    exact h.symm

/-- A protocol without quantum messages has quantum footprint at most the
smaller resource register dimension. -/
theorem hasQuantumFootprint_min_card
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA' ιB' εA εB) :
    P.HasQuantumFootprint (min (Fintype.card ρA) (Fintype.card ρB)) := by
  change HasFootprint _ P.resource Unit Unit
  rw [hasFootprint_iff, Fintype.card_unit, mul_one, mul_one]
  exact le_min (schmidtRank_le_card_left _) (schmidtRank_le_card_right _)

end Support

section Qubits

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- `U` has an LOSCC implementation (one simultaneous classical round, no
quantum messages) with normalized diamond error at most `ε`, resource entropy
at most `E` bits, and resource registers within the **joint dimension budget**
`q`: `|R_A| |R_B| ≤ 2^q`, i.e. `q ≥ ⌈log₂(dim R_A · dim R_B)⌉`.

This counts both laboratories but rounds only once. It is not the physical
qubit count `q = q_A + q_B`, with `|R_A| ≤ 2^{q_A}` and
`|R_B| ≤ 2^{q_B}` (`HasApproxLOSCCPhys`, `HasApproxLOSCCPhysQ` in
`PhysicalQubits`). A physical count `q` meets the dimension budget `q`
(`HasApproxLOSCCPhysQ.toQ`); a dimension budget `q` gives a physical count
`q + 1` (`HasApproxLOSCCQ.toPhysQ`), and the extra qubit can be needed: a
rank-five resource has `⌈log₂ 25⌉ = 5` but `2⌈log₂ 5⌉ = 6`. -/
def HasApproxLOSCCQ (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (q : ℕ) (ε E : ℝ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (P : FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit ιA ιB Unit Unit),
    diamondError P.operationalChannel (adConj U) ≤ ε ∧
      Fintype.card ρA * Fintype.card ρB ≤ 2 ^ q ∧ resourceEntropy P.resource ≤ E

theorem HasApproxLOSCCQ.mono {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {q q' : ℕ} {ε ε' E E' : ℝ}
    (h : HasApproxLOSCCQ U q ε E) (hq : q ≤ q') (hε : ε ≤ ε') (hE : E ≤ E') :
    HasApproxLOSCCQ U q' ε' E' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hc, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he.trans hε,
    hc.trans (Nat.pow_le_pow_right two_pos hq), hS.trans hE⟩

/-- **Schmidt rank `R` fits the dimension budget `2⌈log₂ R⌉`** (`eq:Q`), with
the same error and the same resource entropy. The physical count, `⌈log₂ R⌉`
qubits in each laboratory, is `HasApproxLOSCCS.toPhys`. -/
theorem HasApproxLOSCCS.toQubits {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCS U R ε E) : HasApproxLOSCCQ U (2 * Nat.clog 2 R) ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hfoot, hS⟩ := h
  obtain ⟨Q, hch, hent⟩ := exists_resource_support_protocol_entropy P
  have hr : schmidtRank P.resource ≤ R := by
    have := (hasFootprint_iff R P.resource).mp hfoot
    simpa only [Fintype.card_unit, mul_one] using this
  refine ⟨_, _, σA, σB, inferInstance, inferInstance, i3, i4, inferInstance, inferInstance, Q,
    hch ▸ he, ?_, hent ▸ hS⟩
  rw [Fintype.card_fin, pow_mul', sq]
  have hR : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog one_lt_two R
  exact Nat.mul_le_mul (hr.trans hR) (hr.trans hR)

/-- **Converse:** a resource within the dimension budget `q` has Schmidt rank at
most `⌊√(2^q)⌋`. -/
theorem HasApproxLOSCCQ.toRank {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {q : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCQ U q ε E) : HasApproxLOSCCS U (Nat.sqrt (2 ^ q)) ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hc, hS⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, ?_, hS⟩
  have hmin := hasQuantumFootprint_min_card P
  change HasFootprint _ P.resource Unit Unit at hmin ⊢
  rw [hasFootprint_iff, Fintype.card_unit, mul_one, mul_one] at hmin ⊢
  refine hmin.trans (Nat.le_sqrt.mpr ?_)
  exact (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hc

end Qubits

end NLQC.Core
