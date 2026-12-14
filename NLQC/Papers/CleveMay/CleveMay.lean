module

public import NLQC.Core.Entropy.ReferenceStates
public import NLQC.Papers.CleveMay.ControllableCorrelation
public import NLQC.Core.Protocols.MixedTail

@[expose] public section

/-!
# Cleve–May: the controllable-correlation bound at zero error
-/

namespace NLQC.Entropy.CleveMay

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core
open scoped Kronecker

section Insert

variable {q a b r s : Type*} [Fintype q] [DecidableEq q] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b]

/-- Inserting a pure resource `η` multiplies the entries by `η η̄`. -/
theorem refConj_insertResource_apply (η : r × s → ℂ) (X : Matrix (q × (a × b)) (q × (a × b)) ℂ)
    (i i' : q) (x x' : a) (u u' : r) (y y' : b) (v v' : s) :
    refConj (insertResource a b η) X (i, ((x, u), (y, v))) (i', ((x', u'), (y', v'))) =
      η (u, v) * star (η (u', v')) * X (i, (x, y)) (i', (x', y')) := by
  simp only [refConj, Matrix.mul_apply, kronecker_apply, conjTranspose_apply, insertResource, of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  ring

variable [Fintype s]

/-- Tracing out Bob's side of an inserted pure resource leaves its reduced state
on Alice's side as an uncorrelated factor. -/
theorem traceLast_refConj_insertResource (η : r × s → ℂ)
    (X : Matrix (q × (a × b)) (q × (a × b)) ℂ) :
    traceLast (refConj (insertResource a b η) X) =
      (traceLast X ⊗ₖ ptraceB r s (vecMulVec η (star η))).submatrix
        (Equiv.prodAssoc q a r).symm (Equiv.prodAssoc q a r).symm := by
  ext ⟨i, x, u⟩ ⟨i', x', u'⟩
  simp only [traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, kronecker_apply, Fintype.sum_prod_type,
    refConj_insertResource_apply,
    vecMulVec_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by ring

end Insert

section Column

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `1_A ⊗ |φ⟩`: Bob's input state `φ` appended to Alice's system. -/
def colVec (φ : ιB → ℂ) : Matrix (ιA × ιB) ιA ℂ := of fun p a => if p.1 = a then φ p.2 else 0

omit [DecidableEq ιB] in
theorem colVec_isometry {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    (colVec (ιA := ιA) φ)ᴴ * colVec (ιA := ιA) φ = 1 := by
  have h1 : ∑ b, star (φ b) * φ b = 1 := by
    have := sum_mul_star_eq_normSq φ
    rw [hφ] at this
    simpa [mul_comm] using this
  ext a a'
  simp only [Matrix.mul_apply, conjTranspose_apply, colVec, of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases h : a = a'
  · subst h; simpa [Complex.star_def] using h1
  · simp [h, Ne.symm h]

omit [Fintype ιB] [DecidableEq ιB] in
/-- The input `P_{QA} ⊗ |φ⟩⟨φ|_B` of [CM]'s definition of controllable correlation. -/
theorem refConj_colVec (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (φ : ιB → ℂ) :
    refConj (colVec (ιA := ιA) φ) P = NLQC.Papers.CleveMay.correlationInput P φ := by
  ext ⟨i, a, b⟩ ⟨i', a', b'⟩
  simp only [refConj, Matrix.mul_apply, kronecker_apply, conjTranspose_apply, colVec, of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, NLQC.Papers.CleveMay.correlationInput]
  simp [ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  ring

omit [DecidableEq ιB] in
/-- [CM]'s state `ρ_{QA} = tr_B[(I ⊗ U)(P ⊗ φ)(I ⊗ U)†]` as a marginal. -/
theorem correlationState_eq (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (P : Matrix (ιA × ιA) (ιA × ιA) ℂ)
    (φ : ιB → ℂ) :
    NLQC.Papers.CleveMay.correlationState U P φ = traceLast (refConj (U * colVec (ιA := ιA) φ) P) := by
  rw [← refConj_refConj, refConj_colVec]
  rfl

omit [DecidableEq ιB] in
/-- With a unit vector `φ`, tracing Bob's input out of `P ⊗ φ` gives back `P`. -/
theorem traceLast_refConj_colVec (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) {φ : ιB → ℂ}
    (hφ : IsUnitVector φ) : traceLast (refConj (colVec (ιA := ιA) φ) P) = P := by
  have h1 : ∑ b, φ b * star (φ b) = 1 := by
    have := sum_mul_star_eq_normSq φ
    rw [hφ] at this
    simpa using this
  rw [refConj_colVec]
  ext ⟨i, a⟩ ⟨i', a'⟩
  simp only [traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    NLQC.Papers.CleveMay.correlationInput, of_apply, ← Finset.mul_sum, h1, mul_one]

end Column

section Protocol

variable {ιA ιB ρA ρB κA κB μA μB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq εA] [DecidableEq εB]
  (Pr : PureProtocol ιA ιB ρA ρB κA κB μA μB ιA ιB εA εB)
  (P : Matrix (ιA × ιA) (ιA × ιA) ℂ)

/-- The reference `Q` and both encoder outputs, before the exchange:
`(1 ⊗ V_A ⊗ V_B)(P_{QA} ⊗ ψ_{LR} ⊗ φ_B)(…)†` on `Q × ((K_A × M_A) × (K_B × M_B))`. -/
noncomputable def encoderOutputs (φ : ιB → ℂ) :
    Matrix (ιA × ((κA × μA) × (κB × μB))) (ιA × ((κA × μA) × (κB × μB))) ℂ :=
  refConj (Pr.encA ⊗ₖ Pr.encB)
    (refConj (insertResource ιA ιB Pr.resource) (refConj (colVec (ιA := ιA) φ) P))

/-- The reference and both decoder inputs, after the exchange. -/
noncomputable def decoderInputs (φ : ιB → ℂ) :
    Matrix (ιA × ((κA × μB) × (κB × μA))) (ιA × ((κA × μB) × (κB × μA))) ℂ :=
  refConj (Pr.encodedState * colVec (ιA := ιA) φ) P

/-- The reference and Alice's decoder input `K_A × M_B` ([CM]'s `Q M₁ M₂`). -/
noncomputable def aliceInput (φ : ιB → ℂ) :
    Matrix (ιA × (κA × μB)) (ιA × (κA × μB)) ℂ :=
  traceLast (decoderInputs Pr P φ)

theorem decoderInputs_eq (φ : ιB → ℂ) :
    decoderInputs Pr P φ = (encoderOutputs Pr P φ).submatrix
      (Prod.map id (exchangeEquiv κA μA κB μB)) (Prod.map id (exchangeEquiv κA μA κB μB)) := by
  unfold decoderInputs encoderOutputs
  rw [PureProtocol.encodedState, NLQC.encodedState, exchangeMatrix_def,
    refConj_refConj, refConj_refConj, ← refConj_submatrix_one, refConj_refConj]
  simp only [Matrix.mul_assoc]

omit [Fintype ιA] [Fintype κA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq εA] [DecidableEq εB] in
theorem traceLast_traceLast_exchange
    (X : Matrix (ιA × ((κA × μA) × (κB × μB))) (ιA × ((κA × μA) × (κB × μB))) ℂ) :
    traceLast (traceLast (X.submatrix (Prod.map id (exchangeEquiv κA μA κB μB))
      (Prod.map id (exchangeEquiv κA μA κB μB)))) = traceLast (traceLast X) := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply, Prod.map,
    id, exchangeEquiv_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **No signalling** ([CM]: "the state on `M₁Q` cannot depend on the input on
`B`"): the reference and Alice's kept register do not depend on `φ`. -/
theorem traceLast_aliceInput {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    traceLast (aliceInput Pr P φ) = traceLast (refConj Pr.encA
      ((P ⊗ₖ ptraceB ρA ρB (vecMulVec Pr.resource (star Pr.resource))).submatrix
        (Equiv.prodAssoc ιA ιA ρA).symm (Equiv.prodAssoc ιA ιA ρA).symm)) := by
  rw [aliceInput, decoderInputs_eq, traceLast_traceLast_exchange, encoderOutputs,
    traceLast_refConj_kronecker _ Pr.encB_isometry, traceLast_refConj_insertResource,
    traceLast_refConj_colVec P hφ]

theorem isDensity_aliceInput (hP : IsDensity P) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    IsDensity (aliceInput Pr P φ) :=
  (hP.refConj ((isIsometry_encodedState Pr.resource_unit Pr.encA_isometry
    Pr.encB_isometry).mul (colVec_isometry hφ))).traceLast

theorem isDensity_correlationState (hP : IsDensity P) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : Uᴴ * U = 1) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    IsDensity (NLQC.Papers.CleveMay.correlationState U P φ) := by
  rw [correlationState_eq]
  exact (hP.refConj ((show IsIsometry U from hU).mul (colVec_isometry hφ))).traceLast

/-- Alice's decoder applied to her input gives the reference and her final
output with environment. -/
theorem refConj_decA_aliceInput (φ : ιB → ℂ) :
    refConj Pr.decA (aliceInput Pr P φ) =
      traceLast (refConj (Pr.globalIsometry * colVec (ιA := ιA) φ) P) := by
  rw [aliceInput, ← traceLast_refConj_kronecker _ Pr.decB_isometry, decoderInputs, refConj_refConj,
    PureProtocol.globalIsometry_eq_decoder_mul_encodedState, Matrix.mul_assoc]
  rfl

/-- **Exactness** ([CM]: `I(Q : M₁M₂) = I(Q : A)`): if the protocol implements
`U` exactly, the mutual information between the reference and Alice's decoder
input is that of [CM]'s state `ρ_{QA}`. -/
theorem qmi_aliceInput [Nonempty ιA] [Nonempty ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) (hch : Pr.operationalChannel = adConj U)
    (hP : IsDensity P) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    qmi (aliceInput Pr P φ) = qmi (NLQC.Papers.CleveMay.correlationState U P φ) := by
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hU2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  obtain ⟨γ, hγ, hG⟩ := Pr.exists_frozen hU1 hU2 hch
  have hA := isDensity_aliceInput Pr P hP hφ
  rw [← qmi_conj hA (W := (1 : Matrix ιA ιA ℂ)) (by simp) Pr.decA_isometry]
  change qmi (refConj Pr.decA (aliceInput Pr P φ)) = _
  rw [refConj_decA_aliceInput, hG, Matrix.mul_assoc, ← refConj_refConj,
    traceLast_refConj_insertResource, ← correlationState_eq]
  exact qmi_kronecker (isDensity_correlationState P hP hU1 hφ) (IsDensity.vecMulVec hγ).ptraceB

/-- The inputs `P_{QA} ⊗ ψ_{LR} ⊗ φ_B`, grouped as `(Q × (A × L)) × (B × R)`. -/
noncomputable def inputSplit (φ : ιB → ℂ) :
    Matrix ((ιA × (ιA × ρA)) × (ιB × ρB)) ((ιA × (ιA × ρA)) × (ιB × ρB)) ℂ :=
  (refConj (insertResource ιA ιB Pr.resource) (refConj (colVec (ιA := ιA) φ) P)).submatrix
    (Equiv.prodAssoc ιA (ιA × ρA) (ιB × ρB)) (Equiv.prodAssoc ιA (ιA × ρA) (ιB × ρB))

theorem ptraceA_inputSplit (hP : IsDensity P) (φ : ιB → ℂ) :
    ptraceA (ιA × (ιA × ρA)) (ιB × ρB) (inputSplit Pr P φ) =
      vecMulVec φ (star φ) ⊗ₖ ptraceA ρA ρB (vecMulVec Pr.resource (star Pr.resource)) := by
  have htr : ∑ i, ∑ a, P (i, a) (i, a) = 1 := by
    have := hP.trace_eq
    simp only [trace, diag, Fintype.sum_prod_type] at this
    exact this
  ext ⟨b, v⟩ ⟨b', v'⟩
  simp only [inputSplit, ptraceA_apply, submatrix_apply, Equiv.prodAssoc_apply,
    Fintype.sum_prod_type, refConj_insertResource_apply, refConj_colVec,
    NLQC.Papers.CleveMay.correlationInput, of_apply, kronecker_apply, vecMulVec_apply, Pi.star_apply]
  have key : ∀ x x₁, ∑ y, Pr.resource (y, v) * star (Pr.resource (y, v')) *
      (P (x, x₁) (x, x₁) * (φ b * star (φ b'))) = P (x, x₁) (x, x₁) *
        (φ b * star (φ b') * ∑ a, Pr.resource (a, v) * star (Pr.resource (a, v'))) := by
    intro x x₁
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [key, ← Finset.sum_mul, htr, one_mul]

theorem isIsometry_insertResource_colVec {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    (insertResource ιA ιB Pr.resource * colVec (ιA := ιA) φ)ᴴ *
      (insertResource ιA ιB Pr.resource * colVec (ιA := ιA) φ) = 1 :=
  (isIsometry_insertResource Pr.resource Pr.resource_unit).mul (colVec_isometry hφ)

/-- The input mutual information: `I(QAL : BR) = I(L : R) = 2 S(R)` for the
product input `P_{QA} ⊗ ψ_{LR} ⊗ φ_B`. -/
theorem qmi_inputSplit (hP : IsDensity P) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    qmi (inputSplit Pr P φ) = 2 * resourceEntropy Pr.resource := by
  have hT := isIsometry_insertResource_colVec Pr hφ
  have hX : IsDensity (refConj (insertResource ιA ιB Pr.resource)
      (refConj (colVec (ιA := ιA) φ) P)) := by
    rw [refConj_refConj]; exact hP.refConj hT
  have hη := IsDensity.vecMulVec Pr.resource_unit
  have hB : ptraceB (ιA × (ιA × ρA)) (ιB × ρB) (inputSplit Pr P φ) =
      (P ⊗ₖ ptraceB ρA ρB (vecMulVec Pr.resource (star Pr.resource))).submatrix
        (Equiv.prodAssoc ιA ιA ρA).symm (Equiv.prodAssoc ιA ιA ρA).symm := by
    change traceLast _ = _
    rw [traceLast_refConj_insertResource, traceLast_refConj_colVec P hφ]
  have hS : vonNeumannEntropy (inputSplit Pr P φ) = vonNeumannEntropy P := by
    rw [inputSplit, vonNeumannEntropy_submatrix hX, refConj_refConj]
    exact vonNeumannEntropy_conj_isometry hP (isometry_kronecker (by simp) hT)
  unfold qmi
  rw [hB, ptraceA_inputSplit Pr P hP, hS, vonNeumannEntropy_submatrix (hP.kronecker hη.ptraceB),
    vonNeumannEntropy_kronecker hP hη.ptraceB,
    vonNeumannEntropy_kronecker (IsDensity.vecMulVec hφ) hη.ptraceA, vonNeumannEntropy_pure hφ,
    vonNeumannEntropy_ptraceA_pure Pr.resource_unit,
    NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy]
  ring

/-- [CM]'s `I(QM₁ : M₂)` is the input of a marginal of the encoder outputs. -/
theorem margOuter_encoderOutputs (φ : ιB → ℂ) :
    margOuter (((encoderOutputs Pr P φ).submatrix
        (Equiv.prodAssoc ιA (κA × μA) (κB × μB))
        (Equiv.prodAssoc ιA (κA × μA) (κB × μB))).submatrix
          (Prod.map (Equiv.prodAssoc ιA κA μA) (Equiv.prodComm μB κB))
          (Prod.map (Equiv.prodAssoc ιA κA μA) (Equiv.prodComm μB κB))) =
      (aliceInput Pr P φ).submatrix (Equiv.prodAssoc ιA κA μB) (Equiv.prodAssoc ιA κA μB) := by
  ext ⟨⟨i, k⟩, m⟩ ⟨⟨i', k'⟩, m'⟩
  rw [aliceInput, decoderInputs_eq]
  simp only [margOuter, of_apply, submatrix_apply, Prod.map, Equiv.prodAssoc_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, traceLast, ptraceB_apply, id, exchangeEquiv_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **Data processing** ([CM]: `I(M₁ : M₂ | Q) ≤ I(L : R)`, here with `I(Q : M₂) = 0`
absorbed): `I(QM₁ : M₂) ≤ 2 S(R)`. -/
theorem qmi_aliceInput_assoc_le (hP : IsDensity P) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    qmi ((aliceInput Pr P φ).submatrix (Equiv.prodAssoc ιA κA μB) (Equiv.prodAssoc ιA κA μB)) ≤
      2 * resourceEntropy Pr.resource := by
  have hX : IsDensity (refConj (insertResource ιA ιB Pr.resource)
      (refConj (colVec (ιA := ιA) φ) P)) := by
    rw [refConj_refConj]; exact hP.refConj (isIsometry_insertResource_colVec Pr hφ)
  have hE : IsDensity (encoderOutputs Pr P φ) :=
    hX.refConj (isometry_kronecker Pr.encA_isometry Pr.encB_isometry)
  have hΩ₂ : IsDensity ((encoderOutputs Pr P φ).submatrix
      (Equiv.prodAssoc ιA (κA × μA) (κB × μB)) (Equiv.prodAssoc ιA (κA × μA) (κB × μB))) :=
    hE.submatrix _
  have hΩ₃ : IsDensity (((encoderOutputs Pr P φ).submatrix
      (Equiv.prodAssoc ιA (κA × μA) (κB × μB))
      (Equiv.prodAssoc ιA (κA × μA) (κB × μB))).submatrix
        (Prod.map (Equiv.prodAssoc ιA κA μA) (Equiv.prodComm μB κB))
        (Prod.map (Equiv.prodAssoc ιA κA μA) (Equiv.prodComm μB κB))) :=
    hΩ₂.submatrix (Equiv.prodCongr (Equiv.prodAssoc ιA κA μA) (Equiv.prodComm μB κB))
  rw [← margOuter_encoderOutputs]
  refine (qmi_margOuter_le hΩ₃).trans (le_of_eq ?_)
  rw [qmi_submatrix hΩ₂, encoderOutputs, refConj_kronecker_submatrix,
    qmi_conj (hX.submatrix _) (isometry_kronecker (by simp) Pr.encA_isometry) Pr.encB_isometry]
  exact qmi_inputSplit Pr P hP hφ

/-- **[CM, `eq:SRlowerboundCC`] at `ε = 0`, for one-round protocols with quantum
messages**: if a pure-resource protocol implements the unitary `U` exactly, then
for every state `P_{QA}` and inputs `φ₁, φ₂` of `B`,
`S(R) ≥ (λ₁ − λ₂)/2` with `λᵢ = I(Q : A)` of [CM]'s state `ρ^i_{QA}`. -/
theorem resourceEntropy_ge_controllableCorrelation [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (hch : Pr.operationalChannel = adConj U) (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 ≤ resourceEntropy Pr.resource := by
  have hA₁ := isDensity_aliceInput Pr P hP h₁
  have hd := qmi_aliceInput_assoc_le Pr P hP h₁
  rw [qmi_prodAssoc hA₁, traceLast_aliceInput Pr P h₁, ← traceLast_aliceInput Pr P h₂] at hd
  have h0 := qmi_nonneg hA₁.ptraceA
  have hm := qmi_traceLast_le (isDensity_aliceInput Pr P hP h₂)
  rw [qmi_aliceInput Pr P hU hch hP h₁] at hd
  rw [qmi_aliceInput Pr P hU hch hP h₂] at hm
  linarith

end Protocol

section Mixed

open ClassicalCommunication

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB]
  (Pr : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB)

theorem scoreU_le_one_protocol [Nonempty ιA] [Nonempty ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : IsIsometry U) : scoreU U Pr.operationalChannel ≤ 1 := by
  rw [← Pr.coherentProtocol_operationalChannel]
  exact scoreU_le_one hU (Pr.coherentProtocol.isIsometry_globalIsometry.submatrix_equiv
    (outputRegroup _ _ _ _) (Equiv.refl _))

/-- A mixture of protocol channels equal to a unitary channel has every component
of positive weight equal to it (unitary channels are extreme). -/
theorem componentProtocol_exact [Nonempty ιA] [Nonempty ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : IsIsometry U) {n : ℕ} (m : MixedResource ρA ρB n)
    (hch : Pr.mixedOperationalChannel m = adConj U) {c : Fin n} (hc : 0 < m.weight c) :
    (Pr.componentProtocol m c).operationalChannel = adConj U := by
  set s : Fin n → ℝ := fun k => scoreU U (Pr.componentProtocol m k).operationalChannel
  have hs : ∀ k, s k ≤ 1 := fun k => scoreU_le_one_protocol (Pr.componentProtocol m k) hU
  have hsum : ∑ k, m.weight k * s k = 1 := by
    have := scoreU_adConj_self hU
    rw [← hch, FiniteClassicalProtocol.mixedOperationalChannel, scoreU_sum_smul] at this
    exact this
  have hzero : ∑ k, m.weight k * (1 - s k) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, m.weight_sum, hsum, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (m.weight_nonneg k) (by linarith [hs k])).mp hzero c (Finset.mem_univ c)
  have hsc : s c = 1 := by
    rcases mul_eq_zero.mp hterm with h | h
    · linarith
    · linarith
  have hsc' : scoreU U (Pr.componentProtocol m c).coherentProtocol.operationalChannel = 1 := by
    rw [(Pr.componentProtocol m c).coherentProtocol_operationalChannel]; exact hsc
  have hF := (Pr.componentProtocol m c).coherentProtocol.isIsometry_globalIsometry.submatrix_equiv
    (outputRegroup _ _ _ _) (Equiv.refl _)
  rw [← (Pr.componentProtocol m c).coherentProtocol_operationalChannel]
  exact (scoreU_eq_one_iff_channelOf_eq hU hF).mp hsc'

/-- **[CM, `thm:controllablecorrelation`] at `ε = 0` for LOSCC, mixed resource**:
if the mixed channel implements `U` exactly, the resource has
`E_F ≥ (λ₁ − λ₂)/2`. -/
theorem entanglementOfFormation_ge_controllableCorrelation
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) {n : ℕ} (m : MixedResource ρA ρB n)
    (hch : Pr.mixedOperationalChannel m = adConj U) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 ≤
      entanglementOfFormation (mixedDensity m) := by
  have : Nonempty ιA := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.trace_eq
    simp [trace] at this
  have : Nonempty ιB := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [IsUnitVector] at h₁
  have hUi : IsIsometry U := mem_unitaryGroup_iff'.mp hU
  refine le_entanglementOfFormation ⟨n, m, rfl⟩ fun n' m' hm' => ?_
  rw [mixedOperationalChannel_congr Pr hm'.symm] at hch
  set B := (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
    qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2
  calc B = ∑ k, m'.weight k * B := by rw [← Finset.sum_mul, m'.weight_sum, one_mul]
    _ ≤ ∑ k, m'.weight k * resourceEntropy (m'.component k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rcases (m'.weight_nonneg k).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          have hk := componentProtocol_exact Pr hUi m' hch hpos
          have hk' :
              (Pr.componentProtocol m' k).coherentProtocol.operationalChannel = adConj U := by
            rw [(Pr.componentProtocol m' k).coherentProtocol_operationalChannel, hk]
          exact resourceEntropy_ge_controllableCorrelation
            (Pr.componentProtocol m' k).coherentProtocol P hU hk' hP h₁ h₂
    _ = averageEntropy m' := rfl

end Mixed

/-- **[CM, `eq:SRlowerboundCC`] at `ε = 0`, proved** for LOSCC protocols with a
pure resource (any Kraus labels and decoder environments), through the coherent
form of the protocol (`FiniteClassicalProtocol.coherentProtocol`). -/
theorem controllableCorrelationExact : NLQC.Papers.CleveMay.ControllableCorrelationExact := by
  intro ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U hU P hPpsd hPtr
    φ₁ φ₂ h₁ h₂ Pr hch
  classical
  have : Nonempty ιA := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [trace] at hPtr
  have : Nonempty ιB := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [IsUnitVector] at h₁
  have hch' : Pr.coherentProtocol.operationalChannel = adConj U := by
    rw [Pr.coherentProtocol_operationalChannel, hch]
  exact resourceEntropy_ge_controllableCorrelation Pr.coherentProtocol P hU hch' ⟨hPpsd, hPtr⟩
    h₁ h₂

end NLQC.Entropy.CleveMay
