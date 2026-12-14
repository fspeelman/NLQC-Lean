module

public import NLQC.Core.Protocols.Composition

@[expose] public section

/-!
# Local basis changes and exact 1-ebit controlled-Z

General local-unitary composition lemmas (`SharedMeasurement.ofLocal`,
`HasByproductImpl.ofLocal`, `HasByproductImpl.mul_local`,
`HasByproductImpl.toExact_conj`), block-diagonal operators (`IsBlockDiag`),
and the exact 1-ebit LOSCC protocol for controlled-`Z` (`hasExactLOSCC_controlledZ`).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

section Unitary

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem kronecker_mem_unitaryGroup {U : Matrix n n ℂ} {V : Matrix m m ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (hV : V ∈ unitaryGroup m ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (n × m) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU hV ⊢
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

theorem smul_mem_unitaryGroup {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {c : ℂ}
    (hc : ‖c‖ = 1) : c • U ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff'] at hU ⊢
  have h : star c * c = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [star_smul, smul_mul_smul_comm, hU, h, one_smul]

end Unitary

section Local

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

private theorem fst_injective (ι : Type*) : Function.Injective (Prod.fst : ι × Unit → ι) :=
  fun _ _ h => Prod.ext h (Subsingleton.elim _ _)

theorem unit_kraus_normalized {VA : Matrix ιA ιA ℂ} (hVA : VA ∈ unitaryGroup ιA ℂ) :
    ∑ _x : Unit, (VA.submatrix id (Prod.fst : ιA × Unit → ιA))ᴴ *
      VA.submatrix id (Prod.fst : ιA × Unit → ιA) = 1 := by
  rw [Fintype.sum_unique, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hVA
  rw [hVA, submatrix_one _ (fst_injective ιA)]

/-- A local unitary `V_A ⊗ V_B` as a shared measurement with a one-point
resource and a single outcome. -/
def SharedMeasurement.ofLocal {VA : Matrix ιA ιA ℂ} {VB : Matrix ιB ιB ℂ}
    (hVA : VA ∈ unitaryGroup ιA ℂ) (hVB : VB ∈ unitaryGroup ιB ℂ) :
    SharedMeasurement ιA ιB Unit Unit Unit Unit where
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  krausA _ := VA.submatrix id Prod.fst
  krausB _ := VB.submatrix id Prod.fst
  normalizedA := unit_kraus_normalized hVA
  normalizedB := unit_kraus_normalized hVB

theorem SharedMeasurement.branch_ofLocal {VA : Matrix ιA ιA ℂ} {VB : Matrix ιB ιB ℂ}
    (hVA : VA ∈ unitaryGroup ιA ℂ) (hVB : VB ∈ unitaryGroup ιB ℂ) (x y : Unit) :
    (SharedMeasurement.ofLocal hVA hVB).branch x y = VA ⊗ₖ VB := by
  rw [branch, kronecker_mul_insertResource]
  simp [ofLocal, submatrix_submatrix]
  rfl

theorem HasByproductImpl.ofLocal {S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}
    {VA : Matrix ιA ιA ℂ} {VB : Matrix ιB ιB ℂ}
    (hVA : VA ∈ unitaryGroup ιA ℂ) (hVB : VB ∈ unitaryGroup ιB ℂ) :
    HasByproductImpl S (VA ⊗ₖ VB) 1 := by
  refine ⟨Unit, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, SharedMeasurement.ofLocal hVA hVB,
    { coeff := fun _ _ => 1, byproductA := fun _ _ => 1, byproductB := fun _ _ => 1,
      byproductA_mem := fun _ _ => one_mem _, byproductB_mem := fun _ _ => one_mem _,
      branch_eq := fun x y => by
        rw [SharedMeasurement.branch_ofLocal, one_kronecker_one, Matrix.one_mul, one_smul] },
    by simp, fun _ _ => by rw [one_kronecker_one]; exact one_mem _⟩

/-- A local unitary applied before the measurement keeps the byproduct form. -/
theorem HasByproductImpl.mul_local {S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} (h : HasByproductImpl S U R)
    {WA : Matrix ιA ιA ℂ} {WB : Matrix ιB ιB ℂ}
    (hWA : WA ∈ unitaryGroup ιA ℂ) (hWB : WB ∈ unitaryGroup ιB ℂ) :
    HasByproductImpl S (U * (WA ⊗ₖ WB)) R := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, hS⟩ := h
  let FL : ByproductForm (SharedMeasurement.ofLocal hWA hWB) (WA ⊗ₖ WB) :=
    { coeff := fun _ _ => 1, byproductA := fun _ _ => 1, byproductB := fun _ _ => 1,
      byproductA_mem := fun _ _ => one_mem _, byproductB_mem := fun _ _ => one_mem _,
      branch_eq := fun x y => by
        rw [SharedMeasurement.branch_ofLocal, one_kronecker_one, Matrix.one_mul, one_smul] }
  refine ⟨Unit × ρA, Unit × ρB, Unit × σA, Unit × σB, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M.comp _,
    F.comp FL (fun _ _ => by simp [FL]), ?_, fun x y => ?_⟩
  · simpa using hc
  · rw [ByproductForm.comp_byproduct]
    simpa [FL, one_kronecker_one] using hS x.2 y.2

/-- **Local basis changes.** Exact implementations are preserved by local
unitaries before and after the gate. -/
theorem HasByproductImpl.toExact_conj {S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} (h : HasByproductImpl S U R)
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {VA WA : Matrix ιA ιA ℂ} {VB WB : Matrix ιB ιB ℂ}
    (hVA : VA ∈ unitaryGroup ιA ℂ) (hVB : VB ∈ unitaryGroup ιB ℂ)
    (hWA : WA ∈ unitaryGroup ιA ℂ) (hWB : WB ∈ unitaryGroup ιB ℂ) :
    HasExactLOSCC ((VA ⊗ₖ VB) * U * (WA ⊗ₖ WB)) R := by
  rw [Matrix.mul_assoc]
  exact (h.mul_local hWA hWB).toExact (mul_mem hU (kronecker_mem_unitaryGroup hWA hWB)) hVA hVB

end Local

section Diagonal

variable {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : ProjectiveResolution ι α) (Q : ProjectiveResolution κ β)

/-- Operators that are block diagonal for the product resolution `Pᵢ ⊗ Qⱼ`. -/
def IsBlockDiag (X : Matrix (α × β) (α × β) ℂ) : Prop :=
  ∃ g, X = (P.prod Q).spectral g

variable {P Q}

theorem IsBlockDiag.commute {X Y : Matrix (α × β) (α × β) ℂ} (hX : IsBlockDiag P Q X)
    (hY : IsBlockDiag P Q Y) : Commute X Y := by
  obtain ⟨g, rfl⟩ := hX
  obtain ⟨h, rfl⟩ := hY
  exact ProjectiveResolution.commute_spectral _ _ _

variable (P Q)

theorem isBlockDiag_reflection (i : ι) (j : κ) :
    IsBlockDiag P Q (P.reflection i ⊗ₖ Q.reflection j) :=
  ⟨_, by rw [P.reflection_eq_spectral, Q.reflection_eq_spectral, P.kronecker_spectral]⟩

theorem isBlockDiag_neg_reflection (i : ι) (j : κ) :
    IsBlockDiag P Q (-(P.reflection i ⊗ₖ Q.reflection j)) := by
  obtain ⟨g, hg⟩ := isBlockDiag_reflection P Q i j
  exact ⟨(-1 : ℂ) • g, by rw [hg, ← ProjectiveResolution.smul_spectral, neg_one_smul]⟩

theorem isBlockDiag_localRotation (i : ι) (j : κ) (φ ψ : ℝ) :
    IsBlockDiag P Q (involutionRotation (P.reflection i) φ ⊗ₖ
      involutionRotation (Q.reflection j) ψ) :=
  ⟨_, by rw [P.reflection_eq_spectral, Q.reflection_eq_spectral,
    P.involutionRotation_spectral, Q.involutionRotation_spectral, P.kronecker_spectral]⟩

theorem isBlockDiag_factor (i : ι) (j : κ) (δ : ℝ) :
    IsBlockDiag P Q (exp ((δ / 4 : ℝ) * I) •
      ((involutionRotation (P.reflection i) (-(δ / 4)) ⊗ₖ
          involutionRotation (Q.reflection j) (-(δ / 4))) *
        involutionRotation (P.reflection i ⊗ₖ Q.reflection j) (δ / 4))) :=
  ⟨_, by rw [← projectorPhase_kronecker, projectorPhase_kronecker_eq_spectral P Q (i, j)]⟩

theorem ProjectiveResolution.isHermitianInvolution_reflection {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] [DecidableEq α] (P : ProjectiveResolution ι α) (i : ι) :
    IsHermitianInvolution (P.reflection i) :=
  ⟨P.isHermitian_reflection i, P.reflection_mul_self i⟩

theorem isBlockDiag_local (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) :
    IsBlockDiag P Q (P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I)) ⊗ₖ
      Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))) :=
  ⟨_, P.kronecker_spectral Q _ _⟩

/-- The monoid of operators commuting with every block-diagonal operator. -/
def blockDiagCommutant : Submonoid (Matrix (α × β) (α × β) ℂ) :=
  Submonoid.centralizer {X | IsBlockDiag P Q X}

theorem mem_blockDiagCommutant {X : Matrix (α × β) (α × β) ℂ} (hX : IsBlockDiag P Q X) :
    X ∈ blockDiagCommutant P Q := by
  rw [blockDiagCommutant, Submonoid.mem_centralizer_iff]
  exact fun g hg => ((show IsBlockDiag P Q g from hg).commute hX).eq

end Diagonal

section Corollaries

theorem offReferencePairs_fin_two :
    offReferencePairs (0 : Fin 2) (0 : Fin 2) = {((1 : Fin 2), (1 : Fin 2))} := by
  decide

/-- The controlled-`Z` gate `diag(1, 1, 1, -1)`. -/
noncomputable def controlledZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal fun x => if x = (1, 1) then -1 else 1

/-- Controlled-`Z` is implemented exactly with Schmidt rank at most `2` (one Bell pair). -/
theorem hasExactLOSCC_controlledZ : HasExactLOSCC controlledZ 2 := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i => if i = 0 then 1 else -1
  have hZ : IsHermitianInvolution Z := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Z]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two]
  have hZZ : IsHermitianInvolution (Z ⊗ₖ Z) := hZ.kronecker hZ
  have hL : involutionRotation Z (-(Real.pi / 4)) ∈ unitaryGroup (Fin 2) ℂ :=
    cosSinRotation_mem_unitaryGroup_of hZ _
  have hR : involutionRotation (Z ⊗ₖ Z) (Real.pi / 4) ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
    cosSinRotation_mem_unitaryGroup_of hZZ _
  have himpl : HasByproductImpl ⊤ (involutionRotation (Z ⊗ₖ Z) (Real.pi / 4)) 2 :=
    hasByproductImpl_rotation_pi_div_four hZ hZ (Submonoid.mem_top _)
  have hex := himpl.toExact hR hL hL
  have hw : ‖exp ((Real.pi / 4 : ℝ) * I)‖ = 1 := norm_exp_ofReal_mul_I (Real.pi / 4)
  have hcz : exp ((Real.pi / 4 : ℝ) * I) •
      ((involutionRotation Z (-(Real.pi / 4)) ⊗ₖ involutionRotation Z (-(Real.pi / 4))) *
        involutionRotation (Z ⊗ₖ Z) (Real.pi / 4)) = controlledZ := by
    have hZ_rot : ∀ φ : ℝ, involutionRotation Z φ =
        diagonal (fun i : Fin 2 => (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I * (if i = 0 then 1 else -1)) := by
      intro φ
      rw [involutionRotation_eq_cos_sin]
      ext i j
      by_cases h : i = j
      · subst h; simp [Z]; split_ifs <;> ring
      · simp [Z, h]
    have hZZ_eq : Z ⊗ₖ Z = diagonal (fun p : Fin 2 × Fin 2 =>
        (if p.1 = 0 then (1 : ℂ) else -1) * (if p.2 = 0 then 1 else -1)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      by_cases h : (a, b) = (a', b')
      · cases h; simp [Z]
      · simp only [Z, kronecker_apply, diagonal_apply, h, ↓reduceIte]
        by_cases h1 : a = a'
        · have h2 : b ≠ b' := fun h2 => h (Prod.ext h1 h2)
          simp [h2]
        · simp [h1]
    have hZZ_rot : involutionRotation (Z ⊗ₖ Z) (Real.pi / 4) =
        diagonal (fun p : Fin 2 × Fin 2 =>
          (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * I *
            ((if p.1 = 0 then (1 : ℂ) else -1) * (if p.2 = 0 then 1 else -1))) := by
      rw [involutionRotation_eq_cos_sin, hZZ_eq]
      ext p q
      by_cases h : p = q
      · subst h; simp; split_ifs <;> ring
      · simp [h]
    have hkron_diag : ∀ f g : Fin 2 → ℂ,
        diagonal f ⊗ₖ diagonal g = diagonal (fun p : Fin 2 × Fin 2 => f p.1 * g p.2) := by
      intro f g; ext ⟨a, b⟩ ⟨a', b'⟩
      by_cases h : (a, b) = (a', b')
      · cases h; simp
      · simp only [kronecker_apply, diagonal_apply, h, ↓reduceIte]
        by_cases h1 : a = a'
        · have h2 : b ≠ b' := fun h2 => h (Prod.ext h1 h2)
          simp [h2]
        · simp [h1]
    have hsmul_diag : ∀ (a : ℂ) (f : Fin 2 × Fin 2 → ℂ),
        a • diagonal f = diagonal (fun p => a * f p) := by
      intro a f; ext p q; by_cases h : p = q <;> simp [h]
    rw [hZ_rot, hZZ_rot, hkron_diag, diagonal_mul_diagonal, hsmul_diag, controlledZ]
    congr 1
    ext ⟨a, b⟩
    set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
    have hc2 : c * c = 1 / 2 := by
      rw [show c = ((Real.sqrt 2 / 2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, div_mul_div_comm,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hexp : exp ((Real.pi / 4 : ℝ) * I) = c + c * I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hcos : (Real.cos (Real.pi / 4) : ℂ) = c := by rw [Real.cos_pi_div_four]
    have hsin : (Real.sin (Real.pi / 4) : ℂ) = c := by rw [Real.sin_pi_div_four]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
    have h1 : (c + c * I) * (c - c * I) = 1 := by
      linear_combination 2 * hc2 - c * c * Complex.I_sq
    have h2 : (c + c * I) * (c + c * I) = I := by
      linear_combination 2 * I * hc2 + c * c * Complex.I_sq
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hcos, hsin, hexp]
    rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
    · simp only [↓reduceIte, Prod.mk.injEq, h10.symm, and_self]
      linear_combination ((c + c * I) * (c - c * I) + 1) * h1
    · simp only [↓reduceIte, h10, Prod.mk.injEq, h10.symm, false_and]
      linear_combination ((c + c * I) * (c - c * I) + 1) * h1
    · simp only [↓reduceIte, h10, Prod.mk.injEq, h10.symm, and_false]
      linear_combination ((c + c * I) * (c - c * I) + 1) * h1
    · simp only [↓reduceIte, h10]
      linear_combination ((c + c * I) * (c + c * I) + I) * h2 + Complex.I_sq
  rw [← hcz]
  exact hex.smul hw

end Corollaries

end NLQC.Core
