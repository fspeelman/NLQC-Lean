module

public import NLQC.Core.Protocols.Teleportation
public import NLQC.Core.Protocols.Truncation
public import NLQC.Core.Protocols.LOSCCDefs
public import NLQC.Core.Protocols.EntropyRank

@[expose] public section

/-!
# Gate teleportation: exact LOSCC protocols for Clifford-type gates
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

section BellKraus

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- Bell measurement of the input `α` with the first half `a` of a pair `(a, k)`;
the second half `k` is kept: `⟨k'| ⟨β_s|_{αa} = δ_{k'k} W_s(a, α)/√|A|`. -/
noncomputable def bellKraus (E : UnitaryErrorBasis A S) (s : S) : Matrix A (A × (A × A)) ℂ :=
  of fun k' p => if k' = p.2.2 then E.W s p.2.1 p.1 * invSqrtCard A else 0

theorem bellKraus_apply (E : UnitaryErrorBasis A S) (s : S) (k' : A) (p : A × (A × A)) :
    bellKraus E s k' p = if k' = p.2.2 then E.W s p.2.1 p.1 * invSqrtCard A else 0 := rfl

theorem bellKraus_normalized [Nonempty A] (E : UnitaryErrorBasis A S) :
    ∑ s, (bellKraus E s)ᴴ * bellKraus E s = 1 := by
  ext ⟨α, a, k⟩ ⟨α', a', k'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, bellKraus_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    simp only [ite_true, and_true, star_mul', star_invSqrtCard]
    have h : ∀ s, star (E.W s a α) * (invSqrtCard A : ℂ) * (E.W s a' α' * invSqrtCard A) =
        (invSqrtCard A : ℂ) ^ 2 * (E.W s a' α' * star (E.W s a α)) := fun s => by ring
    simp only [h, ← Finset.mul_sum, E.complete]
    by_cases h1 : a' = a <;> by_cases h2 : α' = α
    · subst h1 h2; simp [invSqrtCard_sq_complex]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  · simp [hk]

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Bell measurement of a pair `(c, b)` with outcome `t`, keeping the data `k`:
`⟨β_t|_{cb} = W_t(b, c)/√|A|`. -/
noncomputable def pairKraus (E : UnitaryErrorBasis A S) (t : S) : Matrix K (K × (A × A)) ℂ :=
  of fun k' p => if k' = p.1 then E.W t p.2.2 p.2.1 * invSqrtCard A else 0

theorem pairKraus_normalized [Nonempty A] (E : UnitaryErrorBasis A S) :
    ∑ t, (pairKraus (K := K) E t)ᴴ * pairKraus E t = 1 := by
  ext ⟨k, c, b⟩ ⟨k', c', b'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, pairKraus, of_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk
    simp only [ite_true, true_and, star_mul', star_invSqrtCard]
    have h : ∀ t, star (E.W t b c) * (invSqrtCard A : ℂ) * (E.W t b' c' * invSqrtCard A) =
        (invSqrtCard A : ℂ) ^ 2 * (E.W t b' c' * star (E.W t b c)) := fun t => by ring
    simp only [h, ← Finset.mul_sum, E.complete]
    by_cases h1 : b' = b <;> by_cases h2 : c' = c
    · subst h1 h2; simp [invSqrtCard_sq_complex]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  · simp [hk]

end BellKraus

theorem invSqrtCard_pow_four (A : Type) [Fintype A] [Nonempty A] :
    ((invSqrtCard A : ℂ)) ^ 4 = ((Fintype.card A : ℂ) ^ 2)⁻¹ := by
  have h : ((invSqrtCard A : ℂ)) ^ 2 = (Fintype.card A : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left invSqrtCard_sq_complex
  rw [show 4 = 2 * 2 by rfl, pow_mul, h, inv_pow]

section U2E

variable {A B S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype S] [DecidableEq S] [Nonempty A]

/-- Regroup Bob's registers `(β, (b₁, b₂))` as `((b₁, β), b₂)`. -/
def u2eRegroup (A B : Type) : B × (A × A) ≃ (A × B) × A where
  toFun q := ((q.2.1, q.1), q.2.2)
  invFun q := (q.1.2, (q.1.1, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's step in U2E: apply `U` to the received register `b₁` and his input,
then Bell-measure `b₁` with his half `b₂` of the second pair. -/
noncomputable def u2eKrausB (E : UnitaryErrorBasis A S) (U : Matrix (A × B) (A × B) ℂ) (t : S) :
    Matrix B (B × (A × A)) ℂ :=
  pairKraus E t * (U ⊗ₖ (1 : Matrix A A ℂ)).submatrix (u2eRegroup A B) (u2eRegroup A B)

omit [Nonempty A] in
theorem u2eKrausB_apply (E : UnitaryErrorBasis A S) (U : Matrix (A × B) (A × B) ℂ) (t : S)
    (β' : B) (q : B × (A × A)) :
    u2eKrausB E U t β' q = ∑ c, E.W t q.2.2 c * invSqrtCard A * U (c, β') (q.2.1, q.1) := by
  obtain ⟨β, b₁, b₂⟩ := q
  simp only [u2eKrausB, Matrix.mul_apply, pairKraus, of_apply, submatrix_apply, kronecker_apply,
    u2eRegroup, Equiv.coe_fn_mk, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem u2eKrausB_normalized (E : UnitaryErrorBasis A S) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) : ∑ t, (u2eKrausB E U t)ᴴ * u2eKrausB E U t = 1 := by
  set V := (U ⊗ₖ (1 : Matrix A A ℂ)).submatrix (u2eRegroup A B) (u2eRegroup A B)
  have hV : Vᴴ * V = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU,
      one_kronecker_one, submatrix_one_equiv]
  have h : ∀ t, (u2eKrausB E U t)ᴴ * u2eKrausB E U t = Vᴴ * ((pairKraus E t)ᴴ * pairKraus E t) * V :=
    fun t => by simp only [V, u2eKrausB, conjTranspose_mul, Matrix.mul_assoc]
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, pairKraus_normalized, Matrix.mul_one, hV]

/-- The U2E shared measurement: resource `Φ_A ⊗ Φ_A`, Alice Bell-measures her
input with `a₁` and keeps `a₂`; Bob applies `U` on `b₁` and his input and
Bell-measures `b₁` with `b₂`. -/
noncomputable def u2eMeasurement (E : UnitaryErrorBasis A S) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) : SharedMeasurement A B (A × A) (A × A) S S where
  resource := prodResource (maxEntangled A) (maxEntangled A)
  resource_unit := isUnitVector_prodResource isUnitVector_maxEntangled' isUnitVector_maxEntangled'
  krausA := bellKraus E
  krausB := u2eKrausB E U
  normalizedA := bellKraus_normalized E
  normalizedB := u2eKrausB_normalized E hU

/-- **U2E branches**: `K_{st} = |A|⁻² (W_t ⊗ I) U (W_s ⊗ I)`. -/
theorem u2eMeasurement_branch (E : UnitaryErrorBasis A S) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (s t : S) :
    (u2eMeasurement E hU).branch s t = ((Fintype.card A : ℂ) ^ 2)⁻¹ •
      ((E.W t ⊗ₖ (1 : Matrix B B ℂ)) * U * (E.W s ⊗ₖ (1 : Matrix B B ℂ))) := by
  ext ⟨α', β'⟩ ⟨α, β⟩
  simp only [SharedMeasurement.branch, u2eMeasurement, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, insertResource_apply, bellKraus_apply, u2eKrausB_apply, prodResource,
    maxEntangled, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum, Finset.sum_mul]
  rw [← invSqrtCard_pow_four]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Alice-covariance** (GC's class `L` with the rotated Pauli basis replaced by
any unitary error basis): conjugating Alice's error operators through `U` gives
local unitaries, `U (W_s ⊗ I) = c_s (P_s ⊗ Q_s) U`. -/
def IsAliceCovariant (E : UnitaryErrorBasis A S) (U : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∀ s, ∃ (c : ℂ) (P : Matrix A A ℂ) (Q : Matrix B B ℂ), P ∈ unitaryGroup A ℂ ∧
    Q ∈ unitaryGroup B ℂ ∧ U * (E.W s ⊗ₖ (1 : Matrix B B ℂ)) = c • ((P ⊗ₖ Q) * U)

/-- The byproducts of U2E for an Alice-covariant gate. -/
theorem nonempty_byproductForm_u2e (E : UnitaryErrorBasis A S) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (h : IsAliceCovariant E U) :
    Nonempty (ByproductForm (u2eMeasurement E hU) U) := by
  choose c P Q hP hQ hc using h
  refine ⟨{ coeff := fun s _ => ((Fintype.card A : ℂ) ^ 2)⁻¹ * c s
            byproductA := fun s t => E.W t * P s
            byproductB := fun s _ => Q s
            byproductA_mem := fun s t => mul_mem (E.mem t) (hP s)
            byproductB_mem := fun s _ => hQ s
            branch_eq := fun s t => ?_ }⟩
  rw [u2eMeasurement_branch, Matrix.mul_assoc, hc, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, Matrix.one_mul, smul_smul]

/-- **U2E** (GC Prop. 1, any dimension): an Alice-covariant gate is implemented
exactly with two maximally entangled pairs of dimension `|A|`. -/
theorem hasExactLOSCC_u2e (E : UnitaryErrorBasis A S) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (h : IsAliceCovariant E U) :
    HasExactLOSCC U (Fintype.card A ^ 2) := by
  obtain ⟨F⟩ := nonempty_byproductForm_u2e E hU h
  refine ⟨A × A, A × A, S, S, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.protocol, F.operationalChannel_protocol hU,
    (F.hasQuantumFootprint_protocol _).mpr ?_⟩
  have := schmidtRank_le_card_left (u2eMeasurement E hU).resource
  rwa [Fintype.card_prod, ← sq] at this

theorem resourceEntropy_maxEntangled (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    resourceEntropy (maxEntangled A) = Real.logb 2 (Fintype.card A) := by
  rw [resourceEntropy_of_decomp (maxEntangled A) (1 : Matrix A A ℂ) (1 : Matrix A A ℂ)
    (by simp) (by simp) (fun _ => (invSqrtCard A : ℂ))]
  · have hn : Complex.normSq (invSqrtCard A : ℂ) = (Fintype.card A : ℝ)⁻¹ := by
      rw [Complex.normSq_ofReal, ← sq]
      exact eq_inv_of_mul_eq_one_left invSqrtCard_sq'
    simp only [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      Real.log_inv]
    rw [Real.logb]
    have hd : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · ext i j
    simp [resourceMatrix_apply, maxEntangled, Matrix.one_apply]

/-- U2E with resource entropy `2 log₂ |A|`. -/
theorem hasApproxLOSCCS_u2e (E : UnitaryErrorBasis A S) {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) (h : IsAliceCovariant E U) :
    HasApproxLOSCCS U (Fintype.card A ^ 2) 0 (2 * Real.logb 2 (Fintype.card A)) := by
  obtain ⟨F⟩ := nonempty_byproductForm_u2e E hU h
  refine ⟨A × A, A × A, S, S, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.protocol, ?_, (F.hasQuantumFootprint_protocol _).mpr ?_, ?_⟩
  · rw [F.operationalChannel_protocol hU, (diamondError_eq_zero_iff _ _).mpr rfl]
  · have := schmidtRank_le_card_left (u2eMeasurement E hU).resource
    rwa [Fintype.card_prod, ← sq] at this
  · change resourceEntropy (prodResource (maxEntangled A) (maxEntangled A)) ≤ _
    rw [resourceEntropy_prodResource isUnitVector_maxEntangled' isUnitVector_maxEntangled',
      resourceEntropy_maxEntangled]
    linarith

end U2E

section Choi

variable {A B SA SB : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB]

/-- The Choi vector of `U`, `(U ⊗ I)|Φ_A⟩|Φ_B⟩`, with Alice holding `(a, ã)` and
Bob `(b, b̃)`: `Ψ((a, ã), (b, b̃)) = U((ã, b̃), (a, b))/√(|A| |B|)`. -/
noncomputable def choiVector (U : Matrix (A × B) (A × B) ℂ) : (A × A) × (B × B) → ℂ :=
  fun q => U (q.1.2, q.2.2) (q.1.1, q.2.1) * invSqrtCard A * invSqrtCard B

/-- The entanglement entropy of the Choi state of `U` across Alice and Bob. -/
noncomputable def choiEntropy (U : Matrix (A × B) (A × B) ℂ) : ℝ := resourceEntropy (choiVector U)

theorem sum_normSq_of_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : ∑ i, ∑ j, Complex.normSq (U i j) = Fintype.card ι := by
  have h : ∀ j, ∑ i, Complex.normSq (U i j) = 1 := fun j => by
    have := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) j) j
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq]
      at this
    have h2 := congrArg Complex.re this
    simpa [Complex.mul_re, Complex.normSq_apply, Complex.conj_re, Complex.conj_im] using h2
  rw [Finset.sum_comm]
  simp [h]

/-- Regroup `((a, ã), (b, b̃))` as `((ã, b̃), (a, b))`. -/
def choiRegroup (A B : Type) : (A × A) × (B × B) ≃ (A × B) × (A × B) where
  toFun q := ((q.1.2, q.2.2), (q.1.1, q.2.1))
  invFun p := ((p.2.1, p.1.1), (p.2.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem isUnitVector_choiVector [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) : IsUnitVector (choiVector U) := by
  unfold IsUnitVector
  have hA := invSqrtCard_sq' (A := A)
  have hB := invSqrtCard_sq' (A := B)
  rw [Fintype.sum_equiv (choiRegroup A B) _ (fun p => Complex.normSq (U p.1 p.2) *
    (invSqrtCard A ^ 2 * invSqrtCard B ^ 2)) (fun q => by
      simp only [choiVector, choiRegroup, Equiv.coe_fn_mk, Complex.normSq_mul,
        Complex.normSq_ofReal]
      ring)]
  rw [← Finset.sum_mul, Fintype.sum_prod_type, sum_normSq_of_mem_unitaryGroup hU,
    Fintype.card_prod, Nat.cast_mul]
  linear_combination (Fintype.card B : ℝ) * invSqrtCard B ^ 2 * hA + hB

/-- The Choi-state shared measurement: each party Bell-measures its input with
the first half of its share of the Choi state and keeps the second half. -/
noncomputable def choiMeasurement [Nonempty A] [Nonempty B] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ) :
    SharedMeasurement A B (A × A) (B × B) SA SB where
  resource := choiVector U
  resource_unit := isUnitVector_choiVector hU
  krausA := bellKraus EA
  krausB := bellKraus EB
  normalizedA := bellKraus_normalized EA
  normalizedB := bellKraus_normalized EB

/-- **Choi-state branches**: `K_{st} = (|A| |B|)⁻¹ U (W_s ⊗ V_t)`. -/
theorem choiMeasurement_branch [Nonempty A] [Nonempty B] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    (s : SA) (t : SB) :
    (choiMeasurement EA EB hU).branch s t =
      ((Fintype.card A : ℂ) * Fintype.card B)⁻¹ • (U * (EA.W s ⊗ₖ EB.W t)) := by
  ext ⟨α', β'⟩ ⟨α, β⟩
  simp only [SharedMeasurement.branch, choiMeasurement, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, insertResource_apply, bellKraus_apply, choiVector, Matrix.smul_apply,
    smul_eq_mul]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  have hA : ((invSqrtCard A : ℂ)) ^ 2 = (Fintype.card A : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left invSqrtCard_sq_complex
  have hB : ((invSqrtCard B : ℂ)) ^ 2 = (Fintype.card B : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left invSqrtCard_sq_complex
  rw [← hA, ← hB]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Generalized Clifford form** (Wakakuwa–Soeda–Murao, eq. (makimodoshi)):
`U (W_s ⊗ V_t) = c (P ⊗ Q) U` with local unitaries `P`, `Q`, for every pair of
error operators. -/
def IsCliffordForm (EA : UnitaryErrorBasis A SA) (EB : UnitaryErrorBasis B SB)
    (U : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∀ s t, ∃ (c : ℂ) (P : Matrix A A ℂ) (Q : Matrix B B ℂ), P ∈ unitaryGroup A ℂ ∧
    Q ∈ unitaryGroup B ℂ ∧ U * (EA.W s ⊗ₖ EB.W t) = c • ((P ⊗ₖ Q) * U)

theorem nonempty_byproductForm_choi [Nonempty A] [Nonempty B] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    (h : IsCliffordForm EA EB U) : Nonempty (ByproductForm (choiMeasurement EA EB hU) U) := by
  choose c P Q hP hQ hc using h
  exact ⟨{ coeff := fun s t => ((Fintype.card A : ℂ) * Fintype.card B)⁻¹ * c s t
           byproductA := P
           byproductB := Q
           byproductA_mem := hP
           byproductB_mem := hQ
           branch_eq := fun s t => by rw [choiMeasurement_branch, hc, smul_smul] }⟩

/-- **Wakakuwa–Soeda–Murao**: a generalized Clifford gate is implemented exactly
with its Choi state as resource; Schmidt rank `schmidtRank (choiVector U)` and
entropy `choiEntropy U`. -/
theorem hasApproxLOSCCS_choi [Nonempty A] [Nonempty B] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    (h : IsCliffordForm EA EB U) :
    HasApproxLOSCCS U (schmidtRank (choiVector U)) 0 (choiEntropy U) := by
  obtain ⟨F⟩ := nonempty_byproductForm_choi EA EB hU h
  exact ⟨A × A, B × B, SA, SB, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.protocol,
    by rw [F.operationalChannel_protocol hU, (diamondError_eq_zero_iff _ _).mpr rfl],
    (F.hasQuantumFootprint_protocol _).mpr le_rfl, le_rfl⟩

theorem hasExactLOSCC_choi [Nonempty A] [Nonempty B] (EA : UnitaryErrorBasis A SA)
    (EB : UnitaryErrorBasis B SB) {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    (h : IsCliffordForm EA EB U) : HasExactLOSCC U (schmidtRank (choiVector U)) := by
  obtain ⟨F⟩ := nonempty_byproductForm_choi EA EB hU h
  exact ⟨A × A, B × B, SA, SB, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F.protocol, F.operationalChannel_protocol hU,
    (F.hasQuantumFootprint_protocol _).mpr le_rfl⟩

end Choi

section Swap

variable {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- The swap of two `A`-dimensional systems. -/
def swapGate (A : Type) [DecidableEq A] : Matrix (A × A) (A × A) ℂ :=
  of fun p q => if p = (q.2, q.1) then 1 else 0

theorem swapGate_mul_kronecker (X Y : Matrix A A ℂ) :
    swapGate A * (X ⊗ₖ Y) = (Y ⊗ₖ X) * swapGate A := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [swapGate, Matrix.mul_apply, Fintype.sum_prod_type, ite_and, mul_comm]

theorem swapGate_mem_unitaryGroup : swapGate A ∈ unitaryGroup (A × A) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, swapGate, of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, ite_and, eq_comm]

theorem isAliceCovariant_swapGate (E : UnitaryErrorBasis A S) :
    IsAliceCovariant E (swapGate A) := fun s =>
  ⟨1, 1, E.W s, one_mem _, E.mem s, by rw [swapGate_mul_kronecker, one_smul]⟩

theorem isCliffordForm_swapGate [Nonempty A] (E : UnitaryErrorBasis A S) :
    IsCliffordForm E E (swapGate A) := fun s t =>
  ⟨1, E.W t, E.W s, E.mem t, E.mem s, by rw [swapGate_mul_kronecker, one_smul]⟩

/-- **SWAP by U2E**: exact with two maximally entangled pairs, entropy `2 log₂ |A|`. -/
theorem hasApproxLOSCCS_swapGate [Nonempty A] :
    HasApproxLOSCCS (swapGate A) (Fintype.card A ^ 2) 0 (2 * Real.logb 2 (Fintype.card A)) :=
  hasApproxLOSCCS_u2e (stdErrorBasis A) swapGate_mem_unitaryGroup
    (isAliceCovariant_swapGate _)

end Swap

end NLQC.Core
