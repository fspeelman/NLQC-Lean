module

public import NLQC.Core.Protocols.LOSCC
public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.HermitianInvolution

@[expose] public section

/-!
# Deferred corrections and protocol composition

Two shared measurements on independent resources can both be performed in
each laboratory before the single classical exchange (`SharedMeasurement.comp`).
Operations in different laboratories commute, so the joint branch is the
product of the individual branches (`branch_comp`). If the byproducts of the
first measurement commute with the target of the second, the byproducts can
be moved to the left and inverted locally after the exchange
(`ByproductForm.comp`).
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.ClassicalCommunication
open scoped Kronecker

section Sequential

variable {ι ρ₁ ρ₂ σ₁ σ₂ : Type*} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] [Fintype σ₁] [Fintype σ₂]
variable [DecidableEq ι] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- Apply `K₁` using the first resource register, then `K₂` using the second. -/
def seqKraus (K₁ : σ₁ → Matrix ι (ι × ρ₁) ℂ) (K₂ : σ₂ → Matrix ι (ι × ρ₂) ℂ)
    (x : σ₁ × σ₂) : Matrix ι (ι × (ρ₁ × ρ₂)) ℂ :=
  K₂ x.2 * ((K₁ x.1 ⊗ₖ (1 : Matrix ρ₂ ρ₂ ℂ)).submatrix id (Equiv.prodAssoc ι ρ₁ ρ₂).symm)

omit [Fintype σ₁] [Fintype σ₂] [DecidableEq ρ₁] [Fintype ρ₁] [DecidableEq ι] in
theorem seqKraus_slice (K₁ : σ₁ → Matrix ι (ι × ρ₁) ℂ) (K₂ : σ₂ → Matrix ι (ι × ρ₂) ℂ)
    (x : σ₁ × σ₂) (r : ρ₁ × ρ₂) :
    (seqKraus K₁ K₂ x).submatrix id (fun a => (a, r)) =
      (K₂ x.2).submatrix id (fun a => (a, r.2)) * (K₁ x.1).submatrix id (fun a => (a, r.1)) := by
  ext a' a
  simp only [seqKraus, submatrix_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, Equiv.prodAssoc_symm_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single r.2 (fun t _ ht => by simp [ht]) (by simp)]
  simp

theorem submatrix_sum {m n m' n' γ : Type*} (s : Finset γ) (f : γ → Matrix m n ℂ)
    (r : m' → m) (c : n' → n) :
    (∑ g ∈ s, f g).submatrix r c = ∑ g ∈ s, (f g).submatrix r c := by
  ext i j
  simp [Matrix.sum_apply]

omit [Fintype ρ₁] in
theorem seqKraus_normalized {K₁ : σ₁ → Matrix ι (ι × ρ₁) ℂ} {K₂ : σ₂ → Matrix ι (ι × ρ₂) ℂ}
    (h₁ : ∑ x, (K₁ x)ᴴ * K₁ x = 1) (h₂ : ∑ x, (K₂ x)ᴴ * K₂ x = 1) :
    ∑ x, (seqKraus K₁ K₂ x)ᴴ * seqKraus K₁ K₂ x = 1 := by
  let e := (Equiv.prodAssoc ι ρ₁ ρ₂).symm
  let L : σ₁ → Matrix (ι × ρ₂) (ι × (ρ₁ × ρ₂)) ℂ :=
    fun x₁ => (K₁ x₁ ⊗ₖ (1 : Matrix ρ₂ ρ₂ ℂ)).submatrix id e
  have h1 : ∀ x₁ x₂, (seqKraus K₁ K₂ (x₁, x₂))ᴴ * seqKraus K₁ K₂ (x₁, x₂) =
      (L x₁)ᴴ * ((K₂ x₂)ᴴ * K₂ x₂) * L x₁ := by
    intro x₁ x₂
    simp only [seqKraus, conjTranspose_mul, Matrix.mul_assoc]
    rfl
  have h2 : ∀ x₁, ∑ x₂, (L x₁)ᴴ * ((K₂ x₂)ᴴ * K₂ x₂) * L x₁ = (L x₁)ᴴ * L x₁ := by
    intro x₁
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h₂, Matrix.mul_one]
  have h3 : ∀ x₁, (L x₁)ᴴ * L x₁ = (((K₁ x₁)ᴴ * K₁ x₁) ⊗ₖ (1 : Matrix ρ₂ ρ₂ ℂ)).submatrix e e := by
    intro x₁
    simp only [L]
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.mul_one]
  rw [Fintype.sum_prod_type]
  simp only [h1, h2, h3]
  rw [← submatrix_sum, ← sum_kronecker, h₁, one_kronecker_one, submatrix_one_equiv]

end Sequential

section Compose

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
variable {ρA₁ ρB₁ σA₁ σB₁ ρA₂ ρB₂ σA₂ σB₂ : Type*}
variable [Fintype ρA₁] [Fintype ρB₁] [Fintype σA₁] [Fintype σB₁]
variable [Fintype ρA₂] [Fintype ρB₂] [Fintype σA₂] [Fintype σB₂]
variable [DecidableEq ρA₁] [DecidableEq ρB₁] [DecidableEq ρA₂] [DecidableEq ρB₂]

/-- The product of two resource vectors, regrouped by laboratory. -/
def prodResource (η₁ : ρA₁ × ρB₁ → ℂ) (η₂ : ρA₂ × ρB₂ → ℂ) :
    (ρA₁ × ρA₂) × (ρB₁ × ρB₂) → ℂ :=
  fun q => η₁ (q.1.1, q.2.1) * η₂ (q.1.2, q.2.2)

omit [DecidableEq ρA₁] [DecidableEq ρB₁] [DecidableEq ρA₂] [DecidableEq ρB₂] in
theorem isUnitVector_prodResource {η₁ : ρA₁ × ρB₁ → ℂ} {η₂ : ρA₂ × ρB₂ → ℂ}
    (h₁ : IsUnitVector η₁) (h₂ : IsUnitVector η₂) : IsUnitVector (prodResource η₁ η₂) := by
  unfold IsUnitVector at *
  rw [← Fintype.sum_equiv (Equiv.prodProdProdComm ρA₁ ρA₂ ρB₁ ρB₂).symm
    (fun q : (ρA₁ × ρB₁) × (ρA₂ × ρB₂) => Complex.normSq (η₁ q.1) * Complex.normSq (η₂ q.2))
    _ (fun q => by simp [prodResource, Complex.normSq_mul])]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h₁, h₂, one_mul]

namespace SharedMeasurement

/-- Perform `M₁` and then `M₂` in each laboratory, on independent resources,
before the single classical exchange. -/
def comp (M₂ : SharedMeasurement ιA ιB ρA₂ ρB₂ σA₂ σB₂)
    (M₁ : SharedMeasurement ιA ιB ρA₁ ρB₁ σA₁ σB₁) :
    SharedMeasurement ιA ιB (ρA₁ × ρA₂) (ρB₁ × ρB₂) (σA₁ × σA₂) (σB₁ × σB₂) where
  resource := prodResource M₁.resource M₂.resource
  resource_unit := isUnitVector_prodResource M₁.resource_unit M₂.resource_unit
  krausA := seqKraus M₁.krausA M₂.krausA
  krausB := seqKraus M₁.krausB M₂.krausB
  normalizedA := seqKraus_normalized M₁.normalizedA M₂.normalizedA
  normalizedB := seqKraus_normalized M₁.normalizedB M₂.normalizedB

/-- **Reordering across laboratories.** The joint branch of the composed
measurement is the product of the two branches. -/
theorem branch_comp (M₂ : SharedMeasurement ιA ιB ρA₂ ρB₂ σA₂ σB₂)
    (M₁ : SharedMeasurement ιA ιB ρA₁ ρB₁ σA₁ σB₁) (x : σA₁ × σA₂) (y : σB₁ × σB₂) :
    (M₂.comp M₁).branch x y = M₂.branch x.2 y.2 * M₁.branch x.1 y.1 := by
  simp only [branch, kronecker_mul_insertResource, comp, seqKraus_slice, prodResource]
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← mul_kronecker_mul]
  simp only [Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  conv_lhs => arg 2; ext r₁; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s₂ _ => Finset.sum_congr rfl fun r₁ _ =>
    Finset.sum_congr rfl fun s₁ _ => by rw [mul_comm]

end SharedMeasurement

namespace ByproductForm

variable {M₁ : SharedMeasurement ιA ιB ρA₁ ρB₁ σA₁ σB₁} {M₂ : SharedMeasurement ιA ιB ρA₂ ρB₂ σA₂ σB₂}
variable {U₁ U₂ : Matrix (ιA × ιB) (ιA × ιB) ℂ}

/-- **Deferred corrections.** If the byproducts of the first measurement
commute with the target of the second, the composed measurement has
byproduct form for `U₂ U₁`, with the product byproducts. -/
def comp (F₂ : ByproductForm M₂ U₂) (F₁ : ByproductForm M₁ U₁)
    (h : ∀ x y, Commute (F₁.byproductA x y ⊗ₖ F₁.byproductB x y) U₂) :
    ByproductForm (M₂.comp M₁) (U₂ * U₁) where
  coeff x y := F₁.coeff x.1 y.1 * F₂.coeff x.2 y.2
  byproductA x y := F₂.byproductA x.2 y.2 * F₁.byproductA x.1 y.1
  byproductB x y := F₂.byproductB x.2 y.2 * F₁.byproductB x.1 y.1
  byproductA_mem x y := mul_mem (F₂.byproductA_mem _ _) (F₁.byproductA_mem _ _)
  byproductB_mem x y := mul_mem (F₂.byproductB_mem _ _) (F₁.byproductB_mem _ _)
  branch_eq x y := by
    rw [SharedMeasurement.branch_comp, F₂.branch_eq, F₁.branch_eq, mul_kronecker_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (F₂.coeff _ _)]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂, ← (h x.1 y.1).eq, Matrix.mul_assoc]

theorem comp_byproduct (F₂ : ByproductForm M₂ U₂) (F₁ : ByproductForm M₁ U₁)
    (h : ∀ x y, Commute (F₁.byproductA x y ⊗ₖ F₁.byproductB x y) U₂) (x y) :
    (F₂.comp F₁ h).byproductA x y ⊗ₖ (F₂.comp F₁ h).byproductB x y =
      (F₂.byproductA x.2 y.2 ⊗ₖ F₂.byproductB x.2 y.2) *
        (F₁.byproductA x.1 y.1 ⊗ₖ F₁.byproductB x.1 y.1) :=
  mul_kronecker_mul _ _ _ _

/-- A nonzero scalar can be moved into the branch coefficients. -/
noncomputable def smul (F : ByproductForm M₁ U₁) {ε : ℂ} (hε : ε ≠ 0) : ByproductForm M₁ (ε • U₁) where
  coeff x y := F.coeff x y / ε
  byproductA := F.byproductA
  byproductB := F.byproductB
  byproductA_mem := F.byproductA_mem
  byproductB_mem := F.byproductB_mem
  branch_eq x y := by
    rw [F.branch_eq, Matrix.mul_smul, smul_smul, div_mul_cancel₀ _ hε]

end ByproductForm

end Compose

section Implementations

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The trivial shared measurement: a one-point resource and no measurement. -/
def SharedMeasurement.trivial : SharedMeasurement ιA ιB Unit Unit Unit Unit where
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  krausA _ := (1 : Matrix ιA ιA ℂ).submatrix id Prod.fst
  krausB _ := (1 : Matrix ιB ιB ℂ).submatrix id Prod.fst
  normalizedA := by
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff]
  normalizedB := by
    ext p q
    simp [Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff]

theorem SharedMeasurement.branch_trivial (x y : Unit) :
    (SharedMeasurement.trivial (ιA := ιA) (ιB := ιB)).branch x y = 1 := by
  rw [branch, kronecker_mul_insertResource]
  ext p q
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [trivial, Matrix.one_apply, Prod.ext_iff, h1, h2]

/-- `U` is a byproduct-form branch target of some shared measurement whose
Alice resource register has dimension at most `R`, with all joint byproducts
in `S`. Resource and outcome types are existentially quantified. -/
def HasByproductImpl (S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ))
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB) (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (F : ByproductForm M U),
    Fintype.card ρA ≤ R ∧ ∀ x y, F.byproductA x y ⊗ₖ F.byproductB x y ∈ S

/-- `U` is implemented exactly by an actual finite LOSCC protocol (both quantum
messages one-dimensional) whose resource has Schmidt rank at most `R`. -/
def HasExactLOSCC (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (P : FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit ιA ιB Unit Unit),
    P.operationalChannel = adConj U ∧ P.HasQuantumFootprint R

namespace HasByproductImpl

variable {S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}

theorem one : HasByproductImpl S 1 1 := by
  refine ⟨Unit, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, SharedMeasurement.trivial,
    { coeff := fun _ _ => 1, byproductA := fun _ _ => 1, byproductB := fun _ _ => 1,
      byproductA_mem := fun _ _ => one_mem _, byproductB_mem := fun _ _ => one_mem _,
      branch_eq := fun x y => by
        rw [SharedMeasurement.branch_trivial, one_kronecker_one, Matrix.one_mul, one_smul] },
    by simp, fun _ _ => by rw [one_kronecker_one]; exact one_mem _⟩

theorem mono {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R R' : ℕ} (h : HasByproductImpl S U R)
    (hR : R ≤ R') : HasByproductImpl S U R' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc.trans hR, hS⟩

theorem smul {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} (h : HasByproductImpl S U R)
    {ε : ℂ} (hε : ε ≠ 0) : HasByproductImpl S (ε • U) R := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F.smul hε, hc, hS⟩

/-- Composition before one exchange, when the earlier byproducts (all in `S`)
commute with the later target. -/
theorem comp {U₁ U₂ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R₁ R₂ : ℕ}
    (h₂ : HasByproductImpl S U₂ R₂) (h₁ : HasByproductImpl S U₁ R₁)
    (hc : ∀ z ∈ S, Commute z U₂) : HasByproductImpl S (U₂ * U₁) (R₂ * R₁) := by
  obtain ⟨ρA₂, ρB₂, σA₂, σB₂, i1, i2, i3, i4, i5, i6, M₂, F₂, hc₂, hS₂⟩ := h₂
  obtain ⟨ρA₁, ρB₁, σA₁, σB₁, j1, j2, j3, j4, j5, j6, M₁, F₁, hc₁, hS₁⟩ := h₁
  refine ⟨ρA₁ × ρA₂, ρB₁ × ρB₂, σA₁ × σA₂, σB₁ × σB₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M₂.comp M₁,
    F₂.comp F₁ (fun x y => hc _ (hS₁ x y)), ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, mul_comm R₂]
    exact Nat.mul_le_mul hc₁ hc₂
  · rw [ByproductForm.comp_byproduct]
    exact mul_mem (hS₂ _ _) (hS₁ _ _)

/-- **Deferred corrections for a finite family.** Products of byproduct-form
targets compose before one exchange when every byproduct commutes with every
target. -/
theorem noncommProd {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (U : γ → Matrix (ιA × ιB) (ιA × ιB) ℂ) (comm) (R : γ → ℕ)
    (hc : ∀ x ∈ s, ∀ z ∈ S, Commute z (U x)) (h : ∀ x ∈ s, HasByproductImpl S (U x) (R x)) :
    HasByproductImpl S (s.noncommProd U comm) (∏ x ∈ s, R x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one : HasByproductImpl S 1 1)
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).comp
      (ih (comm.mono fun _ => Finset.mem_insert_of_mem)
        (fun x hx => hc x (Finset.mem_insert_of_mem hx))
        (fun x hx => h x (Finset.mem_insert_of_mem hx)))
      (hc a (Finset.mem_insert_self a s))

/-- Inverting the byproducts after the exchange, followed by any local
unitary `V_A ⊗ V_B`, gives an exact LOSCC implementation. -/
theorem toExact {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} (h : HasByproductImpl S U R)
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {VA : Matrix ιA ιA ℂ} {VB : Matrix ιB ιB ℂ}
    (hVA : VA ∈ unitaryGroup ιA ℂ) (hVB : VB ∈ unitaryGroup ιB ℂ) :
    HasExactLOSCC ((VA ⊗ₖ VB) * U) R := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, _⟩ := h
  have hcA : ∀ x y, VA * star (F.byproductA x y) ∈ unitaryGroup ιA ℂ :=
    fun x y => mul_mem hVA (Unitary.star_mem (F.byproductA_mem x y))
  have hcB : ∀ x y, VB * star (F.byproductB x y) ∈ unitaryGroup ιB ℂ :=
    fun x y => mul_mem hVB (Unitary.star_mem (F.byproductB_mem x y))
  have hVU : (VA ⊗ₖ VB) * U ∈ unitaryGroup (ιA × ιB) ℂ := by
    refine mul_mem ?_ hU
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      ← mul_kronecker_mul]
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hVA hVB
    rw [hVA, hVB, one_kronecker_one]
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M.toProtocol _ _ hcA hcB, ?_, ?_⟩
  · refine SharedMeasurement.operationalChannel_toProtocol_eq_adConj hVU F.coeff fun x y => ?_
    rw [F.branch_eq, Matrix.mul_smul, ← Matrix.mul_assoc, ← mul_kronecker_mul]
    rw [Matrix.mul_assoc VA, Matrix.mul_assoc VB,
      mem_unitaryGroup_iff'.mp (F.byproductA_mem x y),
      mem_unitaryGroup_iff'.mp (F.byproductB_mem x y), Matrix.mul_one, Matrix.mul_one]
  · rw [SharedMeasurement.hasQuantumFootprint_toProtocol]
    exact (schmidtRank_le_card_left _).trans hc

end HasByproductImpl

theorem HasExactLOSCC.mono {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R R' : ℕ} (h : HasExactLOSCC U R)
    (hR : R ≤ R') : HasExactLOSCC U R' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, ?_⟩
  obtain ⟨R₀, mA, mB, hle, h1, h2, h3⟩ := hK
  exact ⟨R₀, mA, mB, hle.trans hR, h1, h2, h3⟩

/-- A global phase does not change the implemented channel. -/
theorem HasExactLOSCC.smul {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} (h : HasExactLOSCC U R)
    {ε : ℂ} (hε : ‖ε‖ = 1) : HasExactLOSCC (ε • U) R := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, ?_, hK⟩
  rw [hP, SharedMeasurement.adConj_smul, Complex.normSq_eq_norm_sq, hε]
  simp

end Implementations

section Rotations

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

theorem IsHermitianInvolution.smul_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsHermitianInvolution A) {σ : ℝ} (hσ : σ * σ = 1) :
    IsHermitianInvolution ((σ : ℂ) • A) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_smul, hA.isHermitian.eq, Complex.star_def,
      Complex.conj_ofReal]
  mul_self := by
    rw [smul_mul_smul_comm, hA.mul_self, ← Complex.ofReal_mul, hσ, Complex.ofReal_one,
      one_smul]

theorem cosSinRotation_sign {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ)
    {a b : ℝ} (ha : a * a = 1) (c s : ℝ) :
    cosSinRotation T (a * c) (b * s) = (a : ℂ) • cosSinRotation (((a * b : ℝ) : ℂ) • T) c s := by
  have ha' : (a : ℂ) * a = 1 := by exact_mod_cast ha
  simp only [cosSinRotation, smul_add, smul_smul]
  push_cast
  linear_combination (norm := module) (-((b : ℂ) * I * s)) • (ha' • T)

private def twoSliceKraus {ι : Type*} (M₀ M₁ : Matrix ι ι ℂ) (x : Fin 2) :
    Matrix ι (ι × Fin 2) ℂ :=
  of fun i p => if p.2 = 0 then M₀ i p.1 else (if x = 0 then (1 : ℂ) else -1) * M₁ i p.1

private theorem twoSliceKraus_normalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ M₁ : Matrix ι ι ℂ} (h₀ : M₀ᴴ * M₀ = (1 / 2 : ℂ) • 1) (h₁ : M₁ᴴ * M₁ = (1 / 2 : ℂ) • 1) :
    ∑ x : Fin 2, (twoSliceKraus M₀ M₁ x)ᴴ * twoSliceKraus M₀ M₁ x = 1 := by
  have h0' : ∀ i j, ∑ k, star (M₀ k i) * M₀ k j = (1 / 2 : ℂ) * (1 : Matrix ι ι ℂ) i j := by
    intro i j
    have := congrFun (congrFun h₀ i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simpa [conjTranspose_apply] using this
  have h1' : ∀ i j, ∑ k, star (M₁ k i) * M₁ k j = (1 / 2 : ℂ) * (1 : Matrix ι ι ℂ) i j := by
    intro i j
    have := congrFun (congrFun h₁ i) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simpa [conjTranspose_apply] using this
  ext ⟨i, r₁⟩ ⟨j, r₂⟩
  rw [Matrix.sum_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, conjTranspose_apply, twoSliceKraus, of_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases hfin2 r₁ with rfl | rfl <;> rcases hfin2 r₂ with rfl | rfl
  · simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, and_true, h0']
    ring
  · simp only [↓reduceIte, h10, h01, one_mul, neg_one_mul, mul_neg, Finset.sum_neg_distrib,
      add_neg_cancel, Matrix.one_apply, Prod.mk.injEq, and_false]
  · simp only [↓reduceIte, h10, one_mul, star_neg, neg_mul, Finset.sum_neg_distrib,
      add_neg_cancel, Matrix.one_apply, Prod.mk.injEq, and_false]
  · simp only [↓reduceIte, h10, one_mul, star_neg, neg_mul, mul_neg, neg_neg, h1',
      Matrix.one_apply, Prod.mk.injEq, and_true]
    ring

/-- Elementary 1-ebit exact LOSCC gadget (Eisert–Jacobs–Papadopoulos–Plenio 2000):
for Hermitian involutions `A` and `B`, `exp(i (π/4) A ⊗ B)` has a byproduct-form
implementation using one Bell pair (`R = 2`) with byproducts `1` and `A ⊗ B`. -/
theorem hasByproductImpl_rotation_pi_div_four {A : Matrix ιA ιA ℂ} {B : Matrix ιB ιB ℂ}
    (hA : IsHermitianInvolution A) (hB : IsHermitianInvolution B)
    {S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)} (hS : A ⊗ₖ B ∈ S) :
    HasByproductImpl S (involutionRotation (A ⊗ₖ B) (Real.pi / 4)) 2 := by
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) with hcdef
  have hc_star : star c = c := by
    rw [hcdef, Complex.star_def, Complex.conj_ofReal]
  have hc2 : c * c = (1 / 2 : ℂ) := by
    rw [hcdef, ← Complex.ofReal_mul]
    have h : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [h]; push_cast; ring
  have hc_normSq : Complex.normSq c = 1 / 2 := by
    rw [hcdef, Complex.normSq_ofReal, div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hA_unit : A ∈ unitaryGroup ιA ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hA.isHermitian.eq, hA.mul_self]
  have hB_unit : B ∈ unitaryGroup ιB ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hB.isHermitian.eq, hB.mul_self]
  have hMA0 : (c • (1 : Matrix ιA ιA ℂ))ᴴ * (c • 1) = (1 / 2 : ℂ) • 1 := by
    rw [conjTranspose_smul, hc_star, conjTranspose_one, smul_mul_smul_comm, hc2, Matrix.one_mul]
  have hMA1 : ((c * I) • A)ᴴ * ((c * I) • A) = (1 / 2 : ℂ) • 1 := by
    rw [conjTranspose_smul, star_mul', hc_star, Complex.star_def, Complex.conj_I,
      hA.isHermitian.eq, smul_mul_smul_comm, hA.mul_self]
    congr 1
    linear_combination hc2 - (c * c) * Complex.I_sq
  have hMB0 : (c • (1 : Matrix ιB ιB ℂ))ᴴ * (c • 1) = (1 / 2 : ℂ) • 1 := by
    rw [conjTranspose_smul, hc_star, conjTranspose_one, smul_mul_smul_comm, hc2, Matrix.one_mul]
  have hMB1 : (c • B)ᴴ * (c • B) = (1 / 2 : ℂ) • 1 := by
    rw [conjTranspose_smul, hc_star, hB.isHermitian.eq, smul_mul_smul_comm, hc2, hB.mul_self]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  let M : SharedMeasurement ιA ιB (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    { resource := fun p => if p.1 = p.2 then c else 0
      resource_unit := by
        simp only [IsUnitVector, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
          h01, h10, Complex.normSq_zero, hc_normSq]
        norm_num
      krausA := twoSliceKraus (c • 1) ((c * I) • A)
      krausB := twoSliceKraus (c • 1) (c • B)
      normalizedA := twoSliceKraus_normalized hMA0 hMA1
      normalizedB := twoSliceKraus_normalized hMB0 hMB1 }
  have hrot : involutionRotation (A ⊗ₖ B) (Real.pi / 4) =
      c • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) + (c * I) • (A ⊗ₖ B) := by
    rw [involutionRotation_eq_cos_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [hcdef, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf
  have hAB2 : (A ⊗ₖ B) * (A ⊗ₖ B) = 1 := by
    rw [← mul_kronecker_mul, hA.mul_self, hB.mul_self, one_kronecker_one]
  refine ⟨Fin 2, Fin 2, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, M,
    { coeff := fun x y => if x = y then (1 / 2 : ℂ) else -(I / 2)
      byproductA := fun x y => if x = y then 1 else A
      byproductB := fun x y => if x = y then 1 else B
      byproductA_mem := fun x y => by split_ifs <;> [exact one_mem _; exact hA_unit]
      byproductB_mem := fun x y => by split_ifs <;> [exact one_mem _; exact hB_unit]
      branch_eq := fun x y => by
        rw [SharedMeasurement.branch, kronecker_mul_insertResource]
        simp only [M, Fin.sum_univ_two, ↓reduceIte, h01, h10, zero_smul, add_zero, zero_add]
        have hsA0 : (twoSliceKraus (c • (1 : Matrix ιA ιA ℂ)) ((c * I) • A) x).submatrix id
            (fun a => (a, (0 : Fin 2))) = c • 1 := by
          ext a' a; simp [twoSliceKraus]
        have hsA1 : (twoSliceKraus (c • (1 : Matrix ιA ιA ℂ)) ((c * I) • A) x).submatrix id
            (fun a => (a, (1 : Fin 2))) = ((if x = 0 then (1 : ℂ) else -1) * (c * I)) • A := by
          ext a' a; simp [twoSliceKraus, mul_assoc]
        have hsB0 : (twoSliceKraus (c • (1 : Matrix ιB ιB ℂ)) (c • B) y).submatrix id
            (fun b => (b, (0 : Fin 2))) = c • 1 := by
          ext b' b; simp [twoSliceKraus]
        have hsB1 : (twoSliceKraus (c • (1 : Matrix ιB ιB ℂ)) (c • B) y).submatrix id
            (fun b => (b, (1 : Fin 2))) = ((if y = 0 then (1 : ℂ) else -1) * c) • B := by
          ext b' b; simp [twoSliceKraus]
        rw [hsA0, hsA1, hsB0, hsB1, smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul,
          one_kronecker_one, hrot]
        rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
        · simp only [↓reduceIte, one_kronecker_one, Matrix.one_mul, smul_add, smul_smul]
          congr 2 <;> [linear_combination c * hc2; linear_combination c * I * hc2]
        · simp only [h01, h10, ↓reduceIte, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
            smul_add, smul_smul]
          rw [hAB2]
          conv_rhs => rw [add_comm]
          congr 2
          · linear_combination c * hc2 + (1 / 2 : ℂ) * c * Complex.I_sq
          · linear_combination -(c * I) * hc2
        · simp only [h10, ↓reduceIte, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
            smul_add, smul_smul]
          rw [hAB2]
          conv_rhs => rw [add_comm]
          congr 2
          · linear_combination c * hc2 + (1 / 2 : ℂ) * c * Complex.I_sq
          · linear_combination -(c * I) * hc2
        · simp only [h10, ↓reduceIte, one_kronecker_one, Matrix.one_mul, smul_add, smul_smul]
          congr 2 <;> [linear_combination c * hc2; linear_combination c * I * hc2] },
    by simp, fun x y => by
      dsimp only
      split_ifs
      · rw [one_kronecker_one]; exact one_mem _
      · exact hS⟩

end Rotations

end NLQC.Core
