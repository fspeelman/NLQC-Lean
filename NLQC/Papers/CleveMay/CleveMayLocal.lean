module

public import NLQC.Papers.CleveMay.CleveMayCartan

@[expose] public section

/-!
# Local invariance of the Cleve–May controllable-correlation bound
-/

namespace NLQC.Entropy.CleveMay

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core
open scoped Kronecker

section Transport

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

omit [DecidableEq ιB] in
theorem kronecker_mul_colVec (C : Matrix ιA ιA ℂ) (D : Matrix ιB ιB ℂ) (φ : ιB → ℂ) :
    (C ⊗ₖ D) * colVec (ιA := ιA) φ = colVec (ιA := ιA) (D *ᵥ φ) * C := by
  ext ⟨a, b⟩ a'
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a',
    Finset.sum_eq_single a]
  · simp only [kronecker_apply, colVec, of_apply, ite_true, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  · intro c _ hc
    simp [colVec, Ne.symm hc]
  · simp
  · intro c _ hc
    simp [colVec, hc]
  · simp

/-- **Transport of [CM]'s state under local unitaries**:
`ρ_{QA}((L ⊗ M) U (C ⊗ D), P, φ) = (1 ⊗ L) ρ_{QA}(U, (1 ⊗ C) P (1 ⊗ C)†, D φ) (1 ⊗ L)†` for an
isometry `M`. -/
theorem correlationState_local (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (L C : Matrix ιA ιA ℂ)
    {M : Matrix ιB ιB ℂ} (hM : Mᴴ * M = 1) (D : Matrix ιB ιB ℂ)
    (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (φ : ιB → ℂ) :
    NLQC.Papers.CleveMay.correlationState ((L ⊗ₖ M) * U * (C ⊗ₖ D)) P φ =
      refConj L (NLQC.Papers.CleveMay.correlationState U (refConj C P) (D *ᵥ φ)) := by
  rw [correlationState_eq, correlationState_eq]
  have e : (L ⊗ₖ M) * U * (C ⊗ₖ D) * colVec (ιA := ιA) φ =
      (L ⊗ₖ M) * ((U * colVec (ιA := ιA) (D *ᵥ φ)) * C) := by
    simp only [Matrix.mul_assoc, kronecker_mul_colVec]
  rw [e, ← refConj_refConj, ← refConj_refConj, traceLast_refConj_kronecker _ hM]

theorem refConj_one_left {q : Type} [Fintype q] [DecidableEq q]
    (ρ : Matrix (q × ιA) (q × ιA) ℂ) : refConj (1 : Matrix ιA ιA ℂ) ρ = ρ := by
  rw [refConj, one_kronecker_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- **`λ` is invariant under local unitaries**:
`I(Q : A)` of `ρ_{QA}((L ⊗ M) U (C ⊗ D), P, φ)` equals that of
`ρ_{QA}(U, (1 ⊗ C) P (1 ⊗ C)†, D φ)`. -/
theorem qmi_correlationState_local {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1)
    {L C : Matrix ιA ιA ℂ} {M D : Matrix ιB ιB ℂ} (hL : Lᴴ * L = 1) (hM : Mᴴ * M = 1)
    (hC : Cᴴ * C = 1) (hD : Dᴴ * D = 1) {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P)
    {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    qmi (NLQC.Papers.CleveMay.correlationState ((L ⊗ₖ M) * U * (C ⊗ₖ D)) P φ) =
      qmi (NLQC.Papers.CleveMay.correlationState U (refConj C P) (D *ᵥ φ)) := by
  rw [correlationState_local U L C hM D P φ]
  exact qmi_conj (isDensity_correlationState (refConj C P) (hP.refConj hC) hU
    (isUnitVector_mulVec hD hφ)) (by simp) hL

/-- The inputs for `U` pulled back through the local unitaries: `refConj C (refConj C† P) = P`
and `D (D† φ) = φ`. -/
theorem qmi_correlationState_local_pullback {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : Uᴴ * U = 1) {L C : Matrix ιA ιA ℂ} {M D : Matrix ιB ιB ℂ}
    (hL : L ∈ unitaryGroup ιA ℂ) (hM : M ∈ unitaryGroup ιB ℂ) (hC : C ∈ unitaryGroup ιA ℂ)
    (hD : D ∈ unitaryGroup ιB ℂ) {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P)
    {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    qmi (NLQC.Papers.CleveMay.correlationState ((L ⊗ₖ M) * U * (C ⊗ₖ D)) (refConj Cᴴ P)
        (Dᴴ *ᵥ φ)) = qmi (NLQC.Papers.CleveMay.correlationState U P φ) := by
  have hCC : Cᴴ * C = 1 := mem_unitaryGroup_iff'.mp hC
  have hC' : C * Cᴴ = 1 := mem_unitaryGroup_iff.mp hC
  have hD' : D * Dᴴ = 1 := mem_unitaryGroup_iff.mp hD
  have hCt : (Cᴴ)ᴴ * Cᴴ = 1 := by rw [conjTranspose_conjTranspose, hC']
  have hDt : (Dᴴ)ᴴ * Dᴴ = 1 := by rw [conjTranspose_conjTranspose, hD']
  rw [qmi_correlationState_local hU (mem_unitaryGroup_iff'.mp hL) (mem_unitaryGroup_iff'.mp hM)
      hCC (mem_unitaryGroup_iff'.mp hD) (hP.refConj hCt) (isUnitVector_mulVec hDt hφ),
    refConj_refConj, hC', refConj_one_left, mulVec_mulVec, hD', one_mulVec]

theorem localEquiv_mem_unitaryGroup {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {L C : Matrix ιA ιA ℂ} {M D : Matrix ιB ιB ℂ}
    (hL : L ∈ unitaryGroup ιA ℂ) (hM : M ∈ unitaryGroup ιB ℂ) (hC : C ∈ unitaryGroup ιA ℂ)
    (hD : D ∈ unitaryGroup ιB ℂ) : (L ⊗ₖ M) * U * (C ⊗ₖ D) ∈ unitaryGroup (ιA × ιB) ℂ :=
  mul_mem (mul_mem (kronecker_mem_unitaryGroup hL hM) hU) (kronecker_mem_unitaryGroup hC hD)

end Transport

section Bounds

open ClassicalCommunication

variable {ιA ιB ρA ρB κA κB μA μB εA εB σA σB ηA ηB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype εA] [Fintype εB] [Fintype σA] [Fintype σB]
  [Fintype ηA] [Fintype ηB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq εA] [DecidableEq εB]
  [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]

/-- **Local invariance, one round with quantum messages**: if a pure-resource protocol
implements `c (L ⊗ M) U (C ⊗ D)` (`|c| = 1`, local unitaries) up to diamond error `ε`, then
for every state `P_{QA}` and inputs `φ₁, φ₂` the controllable correlation of `U` gives
`S(R) ≥ (λ₁ − λ₂)/2 − Δ(|A|, ε)`. -/
theorem resourceEntropy_ge_controllableCorrelation_localEquiv [Nonempty ιA] [Nonempty ιB]
    (Pr : PureProtocol ιA ιB ρA ρB κA κB μA μB ιA ιB εA εB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {L C : Matrix ιA ιA ℂ} {M D : Matrix ιB ιB ℂ} (hL : L ∈ unitaryGroup ιA ℂ)
    (hM : M ∈ unitaryGroup ιB ℂ) (hC : C ∈ unitaryGroup ιA ℂ) (hD : D ∈ unitaryGroup ιB ℂ)
    {c : ℂ} (hc : Complex.normSq c = 1) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj (c • ((L ⊗ₖ M) * U * (C ⊗ₖ D)))) ≤ ε)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 - robustError (Fintype.card ιA) ε ≤
      resourceEntropy Pr.resource := by
  rw [adConj_smul_of_normSq_eq_one c hc] at hε
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hCt : (Cᴴ)ᴴ * Cᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hC
  have hDt : (Dᴴ)ᴴ * Dᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hD
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr (refConj Cᴴ P)
    (localEquiv_mem_unitaryGroup hU hL hM hC hD) hε (hP.refConj hCt)
    (isUnitVector_mulVec hDt h₁) (isUnitVector_mulVec hDt h₂)
  rwa [qmi_correlationState_local_pullback hU1 hL hM hC hD hP h₁,
    qmi_correlationState_local_pullback hU1 hL hM hC hD hP h₂] at h

/-- **Local invariance, LOSCC with a pure resource.** -/
theorem resourceEntropy_ge_controllableCorrelation_loscc_localEquiv
    (Pr : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {L C : Matrix ιA ιA ℂ} {M D : Matrix ιB ιB ℂ} (hL : L ∈ unitaryGroup ιA ℂ)
    (hM : M ∈ unitaryGroup ιB ℂ) (hC : C ∈ unitaryGroup ιA ℂ) (hD : D ∈ unitaryGroup ιB ℂ)
    {c : ℂ} (hc : Complex.normSq c = 1) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj (c • ((L ⊗ₖ M) * U * (C ⊗ₖ D)))) ≤ ε)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 - robustError (Fintype.card ιA) ε ≤
      resourceEntropy Pr.resource := by
  rw [adConj_smul_of_normSq_eq_one c hc] at hε
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hCt : (Cᴴ)ᴴ * Cᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hC
  have hDt : (Dᴴ)ᴴ * Dᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hD
  have h := resourceEntropy_ge_controllableCorrelation_loscc
    (localEquiv_mem_unitaryGroup hU hL hM hC hD) (hP.refConj hCt)
    (isUnitVector_mulVec hDt h₁) (isUnitVector_mulVec hDt h₂) Pr hε
  rwa [qmi_correlationState_local_pullback hU1 hL hM hC hD hP h₁,
    qmi_correlationState_local_pullback hU1 hL hM hC hD hP h₂] at h

/-- **Local invariance, LOSCC with a mixed resource** (entanglement of formation). -/
theorem entanglementOfFormation_ge_controllableCorrelation_localEquiv
    (Pr : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {L C : Matrix ιA ιA ℂ} {M D : Matrix ιB ιB ℂ} (hL : L ∈ unitaryGroup ιA ℂ)
    (hM : M ∈ unitaryGroup ιB ℂ) (hC : C ∈ unitaryGroup ιA ℂ) (hD : D ∈ unitaryGroup ιB ℂ)
    {c : ℂ} (hc : Complex.normSq c = 1) {n : ℕ} (m : MixedResource ρA ρB n) {ε : ℝ}
    (hε : diamondError (Pr.mixedOperationalChannel m)
      (adConj (c • ((L ⊗ₖ M) * U * (C ⊗ₖ D)))) ≤ ε)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 - robustError (Fintype.card ιA) ε ≤
      entanglementOfFormation (mixedDensity m) := by
  rw [adConj_smul_of_normSq_eq_one c hc] at hε
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hCt : (Cᴴ)ᴴ * Cᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hC
  have hDt : (Dᴴ)ᴴ * Dᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hD
  have h := entanglementOfFormation_ge_controllableCorrelation_robust Pr
    (localEquiv_mem_unitaryGroup hU hL hM hC hD) (hP.refConj hCt)
    (isUnitVector_mulVec hDt h₁) (isUnitVector_mulVec hDt h₂) m hε
  rwa [qmi_correlationState_local_pullback hU1 hL hM hC hD hP h₁,
    qmi_correlationState_local_pullback hU1 hL hM hC hD hP h₂] at h

/-! ### Cartan cores up to local unitaries and a phase -/

/-- **Every gate locally equivalent to a Cartan core, quantum messages**:
`S(R) ≥ (λ₊ − λ₀)/2 − 3√(2ε) − 2g(√(2ε))` for `c (L ⊗ M) U(a, b, c') (C ⊗ D)`. -/
theorem resourceEntropy_ge_cartan_localEquiv (a b c' : ℝ)
    (Pr : PureProtocol (Fin 2) (Fin 2) ρA ρB κA κB μA μB (Fin 2) (Fin 2) εA εB)
    {L C M D : Matrix (Fin 2) (Fin 2) ℂ} (hL : L ∈ unitaryGroup (Fin 2) ℂ)
    (hM : M ∈ unitaryGroup (Fin 2) ℂ) (hC : C ∈ unitaryGroup (Fin 2) ℂ)
    (hD : D ∈ unitaryGroup (Fin 2) ℂ) {c : ℂ} (hc : Complex.normSq c = 1) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel
      (adConj (c • ((L ⊗ₖ M) * cartanCore a b c' * (C ⊗ₖ D)))) ≤ ε) :
    (cartanLambdaPlus a b c' - cartanLambdaZero a b) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  have h := resourceEntropy_ge_controllableCorrelation_localEquiv Pr
    (cartanCore_mem_unitaryGroup a b c') hL hM hC hD hc hε isDensity_rhoCC isUnitVector_ketPlus
    isUnitVector_ket0
  rwa [qmi_cartanCore_ketPlus, qmi_cartanCore_ket0, robustError_card_two] at h

/-- **Every gate locally equivalent to a Cartan core, LOSCC with a pure resource.** -/
theorem resourceEntropy_ge_cartan_loscc_localEquiv (a b c' : ℝ)
    (Pr : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2)
      (Fin 2) εA εB)
    {L C M D : Matrix (Fin 2) (Fin 2) ℂ} (hL : L ∈ unitaryGroup (Fin 2) ℂ)
    (hM : M ∈ unitaryGroup (Fin 2) ℂ) (hC : C ∈ unitaryGroup (Fin 2) ℂ)
    (hD : D ∈ unitaryGroup (Fin 2) ℂ) {c : ℂ} (hc : Complex.normSq c = 1) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel
      (adConj (c • ((L ⊗ₖ M) * cartanCore a b c' * (C ⊗ₖ D)))) ≤ ε) :
    (cartanLambdaPlus a b c' - cartanLambdaZero a b) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  have h := resourceEntropy_ge_controllableCorrelation_loscc_localEquiv Pr
    (cartanCore_mem_unitaryGroup a b c') hL hM hC hD hc hε isDensity_rhoCC isUnitVector_ketPlus
    isUnitVector_ket0
  rwa [qmi_cartanCore_ketPlus, qmi_cartanCore_ket0, robustError_card_two] at h

/-- **Every gate locally equivalent to a Cartan core, LOSCC with a mixed resource.** -/
theorem entanglementOfFormation_ge_cartan_localEquiv (a b c' : ℝ)
    (Pr : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2)
      (Fin 2) εA εB)
    {L C M D : Matrix (Fin 2) (Fin 2) ℂ} (hL : L ∈ unitaryGroup (Fin 2) ℂ)
    (hM : M ∈ unitaryGroup (Fin 2) ℂ) (hC : C ∈ unitaryGroup (Fin 2) ℂ)
    (hD : D ∈ unitaryGroup (Fin 2) ℂ) {c : ℂ} (hc : Complex.normSq c = 1) {n : ℕ}
    (m : MixedResource ρA ρB n) {ε : ℝ}
    (hε : diamondError (Pr.mixedOperationalChannel m)
      (adConj (c • ((L ⊗ₖ M) * cartanCore a b c' * (C ⊗ₖ D)))) ≤ ε) :
    (cartanLambdaPlus a b c' - cartanLambdaZero a b) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
      entanglementOfFormation (mixedDensity m) := by
  have h := entanglementOfFormation_ge_controllableCorrelation_localEquiv Pr
    (cartanCore_mem_unitaryGroup a b c') hL hM hC hD hc m hε isDensity_rhoCC
    isUnitVector_ketPlus isUnitVector_ket0
  rwa [qmi_cartanCore_ketPlus, qmi_cartanCore_ket0, robustError_card_two] at h

end Bounds

end NLQC.Entropy.CleveMay
