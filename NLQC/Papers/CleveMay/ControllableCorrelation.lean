module

public import NLQC.Core.Protocols.Truncation
public import NLQC.Math.VonNeumann

@[expose] public section

/-!
# Cleve–May: the controllable-correlation lower bound (statement)
-/

namespace NLQC.Papers.CleveMay

open Matrix NLQC ClassicalCommunication NLQC.Math NLQC.Core
open scoped Kronecker ComplexOrder

section Information

variable {q a : Type} [Fintype q] [Fintype a] [DecidableEq q] [DecidableEq a]

/-- The quantum mutual information `I(Q : A) = S(Q) + S(A) − S(QA)` in bits. -/
noncomputable def mutualInformation (ρ : Matrix (q × a) (q × a) ℂ) : ℝ :=
  vonNeumannEntropy (ptraceB q a ρ) + vonNeumannEntropy (ptraceA q a ρ) - vonNeumannEntropy ρ

end Information

section Correlation

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The input `P_{QA} ⊗ |φ⟩⟨φ|_B` on `Q × (A × B)`, with `Q` a copy of `A`. -/
def correlationInput (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (φ : ιB → ℂ) :
    Matrix (ιA × (ιA × ιB)) (ιA × (ιA × ιB)) ℂ :=
  of fun x y => P (x.1, x.2.1) (y.1, y.2.1) * (φ x.2.2 * star (φ y.2.2))

/-- `ρ_{QA} = tr_B[(I_Q ⊗ U)(P_{QA} ⊗ |φ⟩⟨φ|)(I_Q ⊗ U)†]` ([CM], definition of
controllable correlation). -/
noncomputable def correlationState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (φ : ιB → ℂ) : Matrix (ιA × ιA) (ιA × ιA) ℂ :=
  ptraceB (ιA × ιA) ιB
    ((((1 : Matrix ιA ιA ℂ) ⊗ₖ U) * correlationInput P φ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ U)ᴴ).submatrix
      (Equiv.prodAssoc ιA ιA ιB) (Equiv.prodAssoc ιA ιA ιB))

end Correlation

/-- **[CM, `eq:SRlowerboundCC`] at `ε = 0`, LOSCC with a pure resource**: if a protocol implements `U` exactly,
then for every state `P_{QA}` and input states `φ₁, φ₂` of `B`, the resource
entropy is at least
`(λ₁ − λ₂)/2`, `λᵢ = I(Q : A)` of `correlationState U P φᵢ`. -/
def ControllableCorrelationExact : Prop :=
  ∀ (ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type) [Fintype ιA] [Fintype ιB] [Fintype ρA]
    [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
    [Fintype εA] [Fintype εB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA]
    [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ), U ∈ unitaryGroup (ιA × ιB) ℂ →
    ∀ (P : Matrix (ιA × ιA) (ιA × ιA) ℂ), P.PosSemidef → P.trace = 1 →
    ∀ (φ₁ φ₂ : ιB → ℂ), IsUnitVector φ₁ → IsUnitVector φ₂ →
    ∀ (Pr : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB),
      Pr.operationalChannel = adConj U →
      (mutualInformation (correlationState U P φ₁) -
          mutualInformation (correlationState U P φ₂)) / 2 ≤ resourceEntropy Pr.resource

section Adapter

variable {ρA ρB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA]

omit [Fintype ρA] [DecidableEq ρA] in
theorem ptraceB_vecMulVec (η : ρA × ρB → ℂ) :
    ptraceB ρA ρB (vecMulVec η (star η)) = resourceMatrix η * (resourceMatrix η)ᴴ := by
  ext r r'
  simp [ptraceB, vecMulVec, Matrix.mul_apply, resourceMatrix]

/-- The entropy of Alice's reduced resource state is `resourceEntropy`. -/
theorem vonNeumannEntropy_ptraceB_eq_resourceEntropy (η : ρA × ρB → ℂ) :
    vonNeumannEntropy (ptraceB ρA ρB (vecMulVec η (star η))) = resourceEntropy η := by
  rw [ptraceB_vecMulVec, vonNeumannEntropy_of_isHermitian
    (isHermitian_mul_conjTranspose_self _)]
  rfl

end Adapter

end NLQC.Papers.CleveMay
