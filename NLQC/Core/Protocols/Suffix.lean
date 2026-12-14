module

public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.LOSCCDefs
public import NLQC.Core.Protocols.Randomized

@[expose] public section

/-!
# Compatible suffixes: transporting local corrections
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.ClassicalCommunication
open scoped Kronecker

section Convexity

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem diamondNorm_sum_le {K : Type*} (s : Finset K)
    (Φ : K → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    diamondNorm (∑ k ∈ s, Φ k) ≤ ∑ k ∈ s, diamondNorm (Φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (diamondNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Convexity for unitary mixtures.** If every unitary `Vₖ` of a mixture is
within `η` of `C` in operator norm, the mixture is within normalized diamond
error `η` of `Ad_C`. -/
theorem diamondError_mixChannel_le_of_forall {K : Type*} [Fintype K] (w : K → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (V : K → Matrix n n ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup n ℂ) {C : Matrix n n ℂ} (hC : C ∈ unitaryGroup n ℂ)
    {η : ℝ} (hη : ∀ k, opNorm (V k - C) ≤ η) :
    diamondError (mixChannel w V) (adConj C) ≤ η := by
  have hdiff : mixChannel w V - adConj C = ∑ k, (w k : ℂ) • (adConj (V k) - adConj C) := by
    simp only [mixChannel, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  unfold diamondError
  rw [hdiff]
  have h1 := diamondNorm_sum_le Finset.univ fun k => (w k : ℂ) • (adConj (V k) - adConj C)
  have h2 : ∀ k, diamondNorm ((w k : ℂ) • (adConj (V k) - adConj C)) ≤ w k * (2 * η) := by
    intro k
    rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k)]
    refine mul_le_mul_of_nonneg_left ?_ (hw k)
    refine (diamondNorm_adConj_sub_le (SharedMeasurement.isIsometry_of_mem_unitaryGroup (hV k))
      (SharedMeasurement.isIsometry_of_mem_unitaryGroup hC)).trans ?_
    linarith [hη k]
  have h3 : ∑ k, w k * (2 * η) = 2 * η := by rw [← Finset.sum_mul, hsum, one_mul]
  have := (h1.trans (Finset.sum_le_sum fun k _ => h2 k)).trans_eq h3
  linarith

end Convexity

namespace SharedMeasurement

variable {ιA ιB ρA ρB σA σB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
variable {M : SharedMeasurement ιA ιB ρA ρB σA σB}
variable {corrA : σA → σB → Matrix ιA ιA ℂ} {corrB : σA → σB → Matrix ιB ιB ℂ}
variable {hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ} {hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ}

/-- **Branchwise-unitary protocols, convex form.** If every corrected branch is
`a • Y` with `Y` unitary and `‖Y - C‖ ≤ η`, the protocol has normalized diamond
error at most `η` with respect to `Ad_C`. -/
theorem diamondError_toProtocol_le_of_forall (a : σA → σB → ℂ)
    (Y : σA → σB → Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hY : ∀ x y, Y x y ∈ unitaryGroup (ιA × ιB) ℂ)
    (hbr : ∀ x y, (corrA x y ⊗ₖ corrB x y) * M.branch x y = a x y • Y x y)
    {C : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hC : C ∈ unitaryGroup (ιA × ιB) ℂ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : ∀ x y, opNorm (Y x y - C) ≤ η) :
    diamondError (M.toProtocol corrA corrB hA hB).operationalChannel (adConj C) ≤ η := by
  classical
  by_cases he : IsEmpty (ιA × ιB)
  · have : (M.toProtocol corrA corrB hA hB).operationalChannel = adConj C := by
      ext X i
      exact (he.false i).elim
    rw [this, (diamondError_eq_zero_iff _ _).mpr rfl]
    exact hη0
  obtain ⟨i⟩ := not_isEmpty_iff.mp he
  have hsum : ∑ x, ∑ y, ((corrA x y ⊗ₖ corrB x y) * M.branch x y)ᴴ *
      ((corrA x y ⊗ₖ corrB x y) * M.branch x y) = 1 := by
    have hcorr : ∀ x y, (corrA x y ⊗ₖ corrB x y)ᴴ * (corrA x y ⊗ₖ corrB x y) = 1 := fun x y =>
      (isIsometry_of_mem_unitaryGroup (hA x y)).kronecker (isIsometry_of_mem_unitaryGroup (hB x y))
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (corrA _ _ ⊗ₖ corrB _ _)ᴴ, hcorr, Matrix.one_mul]
    exact M.sum_conjTranspose_branch_mul_branch
  have hYY : ∀ x y, (Y x y)ᴴ * Y x y = 1 := fun x y => isIsometry_of_mem_unitaryGroup (hY x y)
  simp only [hbr, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hYY] at hsum
  have hw : ∑ q : σA × σB, Complex.normSq (a q.1 q.2) = 1 := by
    have := congrFun (congrFun hsum i) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.star_def, Complex.mul_conj] at this
    rw [Fintype.sum_prod_type]
    exact_mod_cast this
  have hch : (M.toProtocol corrA corrB hA hB).operationalChannel =
      mixChannel (fun q : σA × σB => Complex.normSq (a q.1 q.2)) (fun q => Y q.1 q.2) := by
    rw [operationalChannel_toProtocol, mixChannel, Fintype.sum_prod_type]
    simp only [hbr, adConj_smul]
  rw [hch]
  exact diamondError_mixChannel_le_of_forall _ (fun _ => Complex.normSq_nonneg _) hw _
    (fun q => hY q.1 q.2) hC fun q => hη q.1 q.2

end SharedMeasurement

section Transport

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
variable {ρA₁ ρB₁ σA₁ σB₁ ρA₂ ρB₂ σA₂ σB₂ : Type*}
variable [Fintype ρA₁] [Fintype ρB₁] [Fintype σA₁] [Fintype σB₁]
variable [Fintype ρA₂] [Fintype ρB₂] [Fintype σA₂] [Fintype σB₂]
variable [DecidableEq ρA₁] [DecidableEq ρB₁] [DecidableEq ρA₂] [DecidableEq ρB₂]

namespace ByproductForm

variable {M₁ : SharedMeasurement ιA ιB ρA₁ ρB₁ σA₁ σB₁}
variable {M₂ : SharedMeasurement ιA ιB ρA₂ ρB₂ σA₂ σB₂}
variable {V W : Matrix (ιA × ιB) (ιA × ιB) ℂ}

/-- **Compatible suffix** (`lem:suffix`, `lem:transport`, exact form). If the
second target `W` transports every first byproduct `B` to a local unitary,
`W B = B̃ W` with `B̃ = B̃_A ⊗ B̃_B`, then the composed measurement has
byproduct form for `W V`, with byproducts `B' B̃`. This generalizes
`ByproductForm.comp`, where `B̃ = B`. -/
def transport (F₂ : ByproductForm M₂ W) (F₁ : ByproductForm M₁ V)
    (tA : σA₁ → σB₁ → Matrix ιA ιA ℂ) (tB : σA₁ → σB₁ → Matrix ιB ιB ℂ)
    (htA : ∀ x y, tA x y ∈ unitaryGroup ιA ℂ) (htB : ∀ x y, tB x y ∈ unitaryGroup ιB ℂ)
    (h : ∀ x y, W * (F₁.byproductA x y ⊗ₖ F₁.byproductB x y) = (tA x y ⊗ₖ tB x y) * W) :
    ByproductForm (M₂.comp M₁) (W * V) where
  coeff x y := F₁.coeff x.1 y.1 * F₂.coeff x.2 y.2
  byproductA x y := F₂.byproductA x.2 y.2 * tA x.1 y.1
  byproductB x y := F₂.byproductB x.2 y.2 * tB x.1 y.1
  byproductA_mem x y := mul_mem (F₂.byproductA_mem _ _) (htA _ _)
  byproductB_mem x y := mul_mem (F₂.byproductB_mem _ _) (htB _ _)
  branch_eq x y := by
    rw [SharedMeasurement.branch_comp, F₂.branch_eq, F₁.branch_eq, mul_kronecker_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (F₂.coeff _ _)]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W, h x.1 y.1, Matrix.mul_assoc]

theorem transport_byproduct (F₂ : ByproductForm M₂ W) (F₁ : ByproductForm M₁ V)
    (tA : σA₁ → σB₁ → Matrix ιA ιA ℂ) (tB : σA₁ → σB₁ → Matrix ιB ιB ℂ) (htA htB h) (x y) :
    (F₂.transport F₁ tA tB htA htB h).byproductA x y ⊗ₖ
        (F₂.transport F₁ tA tB htA htB h).byproductB x y =
      (F₂.byproductA x.2 y.2 ⊗ₖ F₂.byproductB x.2 y.2) * (tA x.1 y.1 ⊗ₖ tB x.1 y.1) :=
  mul_kronecker_mul _ _ _ _

end ByproductForm

end Transport

section Packaged

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The transport hypothesis of `lem:suffix` for all product unitaries in `S₁`:
`W (a ⊗ b) W† = a' ⊗ b'` with `a' ⊗ b' ∈ S`. -/
def TransportsInto (W : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (S₁ S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)) : Prop :=
  ∀ (a : Matrix ιA ιA ℂ) (b : Matrix ιB ιB ℂ), a ∈ unitaryGroup ιA ℂ → b ∈ unitaryGroup ιB ℂ →
    a ⊗ₖ b ∈ S₁ → ∃ (a' : Matrix ιA ιA ℂ) (b' : Matrix ιB ιB ℂ), a' ∈ unitaryGroup ιA ℂ ∧
      b' ∈ unitaryGroup ιB ℂ ∧ a' ⊗ₖ b' ∈ S ∧ W * (a ⊗ₖ b) = (a' ⊗ₖ b') * W

/-- Commutation is the special case `a' ⊗ b' = a ⊗ b`. -/
theorem transportsInto_of_commute {W : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    {S₁ S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)} (hS : S₁ ≤ S)
    (hc : ∀ z ∈ S₁, Commute z W) : TransportsInto W S₁ S :=
  fun a b ha hb hab => ⟨a, b, ha, hb, hS hab, ((hc _ hab).eq).symm⟩

namespace ByproductForm

variable {ρA₁ ρB₁ σA₁ σB₁ ρA₂ ρB₂ σA₂ σB₂ : Type}
variable [Fintype ρA₁] [Fintype ρB₁] [Fintype σA₁] [Fintype σB₁]
variable [Fintype ρA₂] [Fintype ρB₂] [Fintype σA₂] [Fintype σB₂]
variable [DecidableEq ρA₁] [DecidableEq ρB₁] [DecidableEq ρA₂] [DecidableEq ρB₂]

/-- Choose the transported byproducts of `F₁` from `TransportsInto`. -/
theorem exists_transport {M₁ : SharedMeasurement ιA ιB ρA₁ ρB₁ σA₁ σB₁}
    {V W : Matrix (ιA × ιB) (ιA × ιB) ℂ} {S₁ S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}
    (F₁ : ByproductForm M₁ V) (hS₁ : ∀ x y, F₁.byproductA x y ⊗ₖ F₁.byproductB x y ∈ S₁)
    (htr : TransportsInto W S₁ S) :
    ∃ (tA : σA₁ → σB₁ → Matrix ιA ιA ℂ) (tB : σA₁ → σB₁ → Matrix ιB ιB ℂ),
      (∀ x y, tA x y ∈ unitaryGroup ιA ℂ) ∧ (∀ x y, tB x y ∈ unitaryGroup ιB ℂ) ∧
      (∀ x y, tA x y ⊗ₖ tB x y ∈ S) ∧
      ∀ x y, W * (F₁.byproductA x y ⊗ₖ F₁.byproductB x y) = (tA x y ⊗ₖ tB x y) * W := by
  choose tA tB htA htB htS hW using fun x y =>
    htr _ _ (F₁.byproductA_mem x y) (F₁.byproductB_mem x y) (hS₁ x y)
  exact ⟨tA, tB, htA, htB, htS, hW⟩

end ByproductForm

namespace HasByproductImpl

variable {S₁ S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}

/-- **Compatible suffix, exact packaged form.** -/
theorem transport {V W : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R₁ R₂ : ℕ}
    (h₂ : HasByproductImpl S W R₂) (h₁ : HasByproductImpl S₁ V R₁)
    (htr : TransportsInto W S₁ S) : HasByproductImpl S (W * V) (R₂ * R₁) := by
  obtain ⟨ρA₂, ρB₂, σA₂, σB₂, i1, i2, i3, i4, i5, i6, M₂, F₂, hc₂, hS₂⟩ := h₂
  obtain ⟨ρA₁, ρB₁, σA₁, σB₁, j1, j2, j3, j4, j5, j6, M₁, F₁, hc₁, hS₁⟩ := h₁
  obtain ⟨tA, tB, htA, htB, htS, hW⟩ := F₁.exists_transport hS₁ htr
  refine ⟨ρA₁ × ρA₂, ρB₁ × ρB₂, σA₁ × σA₂, σB₁ × σB₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M₂.comp M₁,
    F₂.transport F₁ tA tB htA htB hW, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, mul_comm R₂]
    exact Nat.mul_le_mul hc₁ hc₂
  · rw [ByproductForm.transport_byproduct]
    exact mul_mem (hS₂ _ _) (htS _ _)

end HasByproductImpl

/-- **`lem:suffix`, exact LOSCC form.** -/
theorem hasExactLOSCC_transport {S₁ S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}
    {V W : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R₁ R₂ : ℕ}
    (h₂ : HasByproductImpl S W R₂) (h₁ : HasByproductImpl S₁ V R₁)
    (htr : TransportsInto W S₁ S) (hV : V ∈ unitaryGroup (ιA × ιB) ℂ)
    (hW : W ∈ unitaryGroup (ιA × ιB) ℂ) : HasExactLOSCC (W * V) (R₂ * R₁) := by
  have := (h₂.transport h₁ htr).toExact (mul_mem hW hV) (one_mem _) (one_mem _)
  rwa [one_kronecker_one, Matrix.one_mul] at this

namespace HasByproductImplS

variable {S₁ S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}

/-- **Compatible suffix with entropy.** Ranks multiply and entropies add. -/
theorem transport {V W : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R₁ R₂ : ℕ} {E₁ E₂ : ℝ}
    (h₂ : HasByproductImplS S W R₂ E₂) (h₁ : HasByproductImplS S₁ V R₁ E₁)
    (htr : TransportsInto W S₁ S) : HasByproductImplS S (W * V) (R₂ * R₁) (E₂ + E₁) := by
  obtain ⟨ρA₂, ρB₂, σA₂, σB₂, i1, i2, i3, i4, i5, i6, M₂, F₂, hc₂, he₂, hS₂⟩ := h₂
  obtain ⟨ρA₁, ρB₁, σA₁, σB₁, j1, j2, j3, j4, j5, j6, M₁, F₁, hc₁, he₁, hS₁⟩ := h₁
  obtain ⟨tA, tB, htA, htB, htS, hW⟩ := F₁.exists_transport hS₁ htr
  refine ⟨ρA₁ × ρA₂, ρB₁ × ρB₂, σA₁ × σA₂, σB₁ × σB₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M₂.comp M₁,
    F₂.transport F₁ tA tB htA htB hW, ?_, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, mul_comm R₂]
    exact Nat.mul_le_mul hc₁ hc₂
  · show resourceEntropy (prodResource M₁.resource M₂.resource) ≤ _
    rw [resourceEntropy_prodResource M₁.resource_unit M₂.resource_unit]
    linarith
  · rw [ByproductForm.transport_byproduct]
    exact mul_mem (hS₂ _ _) (htS _ _)

theorem opNorm_unitary_mul_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P ∈ unitaryGroup n ℂ) (hQ : Q ∈ unitaryGroup n ℂ)
    (X : Matrix n n ℂ) : opNorm (P * X * Q) ≤ opNorm X :=
  (opNorm_mul_isometry_le _ (SharedMeasurement.isIsometry_of_mem_unitaryGroup hQ)).trans
    (opNorm_isometry_mul_le (SharedMeasurement.isIsometry_of_mem_unitaryGroup hP) X)

/-- **Approximate compatible suffix** (`lem:suffix`). The layers implement
`Vh` and `Wh` exactly; the transport hypothesis is for the exact suffix `W`.
Then `W V` has an LOSCC implementation with normalized diamond error at most
`‖Wh - W‖ + ‖Vh - V‖`, rank `R₂ R₁` and entropy `E₂ + E₁`. -/
theorem transport_approx {V Vh W Wh : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R₁ R₂ : ℕ} {E₁ E₂ : ℝ}
    (h₂ : HasByproductImplS S Wh R₂ E₂) (h₁ : HasByproductImplS S₁ Vh R₁ E₁)
    (hV : V ∈ unitaryGroup (ιA × ιB) ℂ) (hVh : Vh ∈ unitaryGroup (ιA × ιB) ℂ)
    (hW : W ∈ unitaryGroup (ιA × ιB) ℂ) (hWh : Wh ∈ unitaryGroup (ιA × ιB) ℂ)
    (htr : TransportsInto W S₁ S) :
    HasApproxLOSCCS (W * V) (R₂ * R₁) (opNorm (Wh - W) + opNorm (Vh - V)) (E₂ + E₁) := by
  obtain ⟨ρA₂, ρB₂, σA₂, σB₂, i1, i2, i3, i4, i5, i6, M₂, F₂, hc₂, he₂, -⟩ := h₂
  obtain ⟨ρA₁, ρB₁, σA₁, σB₁, j1, j2, j3, j4, j5, j6, M₁, F₁, hc₁, he₁, hS₁⟩ := h₁
  obtain ⟨tA, tB, htA, htB, -, hWt⟩ := F₁.exists_transport hS₁ htr
  set B₁ := fun (x : σA₁) (y : σB₁) => F₁.byproductA x y ⊗ₖ F₁.byproductB x y
  set t := fun (x : σA₁) (y : σB₁) => tA x y ⊗ₖ tB x y
  have ht : ∀ x y, t x y ∈ unitaryGroup (ιA × ιB) ℂ := fun x y =>
    kronecker_mem_unitaryGroup (htA x y) (htB x y)
  have hB₁ : ∀ x y, B₁ x y ∈ unitaryGroup (ιA × ιB) ℂ := fun x y =>
    kronecker_mem_unitaryGroup (F₁.byproductA_mem x y) (F₁.byproductB_mem x y)
  let corrA : σA₁ × σA₂ → σB₁ × σB₂ → Matrix ιA ιA ℂ :=
    fun x y => star (tA x.1 y.1) * star (F₂.byproductA x.2 y.2)
  let corrB : σA₁ × σA₂ → σB₁ × σB₂ → Matrix ιB ιB ℂ :=
    fun x y => star (tB x.1 y.1) * star (F₂.byproductB x.2 y.2)
  have hcA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ := fun x y =>
    mul_mem (Unitary.star_mem (htA _ _)) (Unitary.star_mem (F₂.byproductA_mem _ _))
  have hcB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ := fun x y =>
    mul_mem (Unitary.star_mem (htB _ _)) (Unitary.star_mem (F₂.byproductB_mem _ _))
  set Y := fun (x : σA₁ × σA₂) (y : σB₁ × σB₂) => star (t x.1 y.1) * Wh * B₁ x.1 y.1 * Vh
  have hY : ∀ x y, Y x y ∈ unitaryGroup (ιA × ιB) ℂ := fun x y =>
    mul_mem (mul_mem (mul_mem (Unitary.star_mem (ht _ _)) hWh) (hB₁ _ _)) hVh
  refine ⟨ρA₁ × ρA₂, ρB₁ × ρB₂, σA₁ × σA₂, σB₁ × σB₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (M₂.comp M₁).toProtocol corrA corrB hcA hcB, ?_, ?_, ?_⟩
  · refine SharedMeasurement.diamondError_toProtocol_le_of_forall
      (fun x y => F₁.coeff x.1 y.1 * F₂.coeff x.2 y.2) Y hY (fun x y => ?_) (mul_mem hW hV)
      (add_nonneg (opNorm_nonneg _) (opNorm_nonneg _)) (fun x y => ?_)
    · rw [SharedMeasurement.branch_comp, F₂.branch_eq, F₁.branch_eq]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      have hstar : (corrA x y ⊗ₖ corrB x y) =
          star (t x.1 y.1) * star (F₂.byproductA x.2 y.2 ⊗ₖ F₂.byproductB x.2 y.2) := by
        simp only [corrA, corrB, t, star_eq_conjTranspose, conjTranspose_kronecker,
          mul_kronecker_mul]
      have hB₂ := mem_unitaryGroup_iff'.mp
        (kronecker_mem_unitaryGroup (F₂.byproductA_mem x.2 y.2) (F₂.byproductB_mem x.2 y.2))
      rw [hstar]
      simp only [Y, B₁, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (F₂.byproductA x.2 y.2 ⊗ₖ F₂.byproductB x.2 y.2)), hB₂,
        Matrix.one_mul]
    · -- `t† Wh B Vh - W V = t† (Wh - W) B Vh + W (Vh - V)`, using `t† W B = W`.
      have htW : star (t x.1 y.1) * W * B₁ x.1 y.1 = W := by
        rw [Matrix.mul_assoc, hWt x.1 y.1, ← Matrix.mul_assoc,
          mem_unitaryGroup_iff'.mp (ht x.1 y.1), Matrix.one_mul]
      have e : Y x y - W * V =
          star (t x.1 y.1) * (Wh - W) * (B₁ x.1 y.1 * Vh) + W * (Vh - V) := by
        have : star (t x.1 y.1) * W * (B₁ x.1 y.1 * Vh) = W * Vh := by
          rw [← Matrix.mul_assoc, htW]
        simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at this ⊢
        rw [this]
        abel
      rw [e]
      refine (opNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact opNorm_unitary_mul_mul_le (Unitary.star_mem (ht _ _)) (mul_mem (hB₁ _ _) hVh) _
      · exact opNorm_isometry_mul_le (SharedMeasurement.isIsometry_of_mem_unitaryGroup hW) _
  · rw [SharedMeasurement.hasQuantumFootprint_toProtocol]
    refine (schmidtRank_le_card_left _).trans ?_
    rw [Fintype.card_prod, mul_comm R₂]
    exact Nat.mul_le_mul hc₁ hc₂
  · show resourceEntropy (prodResource M₁.resource M₂.resource) ≤ _
    rw [resourceEntropy_prodResource M₁.resource_unit M₂.resource_unit]
    linarith

end HasByproductImplS

end Packaged

end NLQC.Core
