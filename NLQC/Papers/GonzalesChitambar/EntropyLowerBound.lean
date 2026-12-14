module

public import NLQC.Core.Models.ClassicalCommunication.CoherentConversion
public import NLQC.Core.Rigidity.FrozenDilation
public import NLQC.Core.Protocols.EntropyRank
public import NLQC.Core.Protocols.ProtocolSlices
public import NLQC.Papers.GonzalesChitambar.SchmidtBound

@[expose] public section

/-!
# Gonzales–Chitambar, Theorem 3: entropy lower bound for controlled phases
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC ClassicalCommunication NLQC.Core
open scoped Kronecker

/-- `U_τ = ∑ⱼ e^{iτⱼ} |j⟩⟨j|` on `ℂ^s` [GC, Eq. (13)]. -/
noncomputable def phaseDiag {s : ℕ} (τ : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℂ :=
  diagonal fun j => Complex.exp (τ j * Complex.I)

/-- `U_c = |0⟩⟨0| ⊗ I_s + |1⟩⟨1| ⊗ U_τ` on `2 ⊗ s` [GC, Eq. (14)], as a
diagonal matrix. -/
noncomputable def controlledPhaseDiag {s : ℕ} (τ : Fin s → ℝ) :
    Matrix (Fin 2 × Fin s) (Fin 2 × Fin s) ℂ :=
  diagonal fun p => if p.1 = 0 then 1 else Complex.exp (τ p.2 * Complex.I)

/-- The diagonal form agrees with GC's Eq. (14). -/
theorem controlledPhaseDiag_eq_kronecker {s : ℕ} (τ : Fin s → ℝ) :
    controlledPhaseDiag τ =
      (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ) +
        (diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ phaseDiag τ := by
  ext ⟨a, j⟩ ⟨b, k⟩
  fin_cases a <;> fin_cases b <;>
    by_cases hjk : j = k <;> simp [controlledPhaseDiag, phaseDiag, diagonal, hjk]

theorem controlledPhaseDiag_mem_unitaryGroup {s : ℕ} (τ : Fin s → ℝ) :
    controlledPhaseDiag τ ∈ unitaryGroup (Fin 2 × Fin s) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, controlledPhaseDiag, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  by_cases h : p.1 = 0
  · simp [h]
  · simp [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]

/-- **[GC, Theorem 3]**, as a statement in GC's model (see the module
docstring). If the phases `e^{iτⱼ}` are pairwise distinct, every protocol
of this shape that implements `U_c` exactly has a resource of entanglement
entropy at least `log₂ s` bits. -/
def EntropyLowerBound : Prop :=
  ∀ (s : ℕ) (τ : Fin s → ℝ), Function.Injective (fun j => Complex.exp (τ j * Complex.I)) →
    ∀ (ρA ρB σA σB : Type) [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
      [DecidableEq ρA] [DecidableEq ρB]
      (P : FiniteClassicalProtocol (Fin 2) (Fin s) ρA ρB (Fin 2) (Fin s) Unit Unit σA σB
        Unit Unit (Fin 2) (Fin s) Unit Unit),
      P.operationalChannel = adConj (controlledPhaseDiag τ) →
      Real.logb 2 s ≤ resourceEntropy P.resource

section Protocol

variable {s : ℕ} {ρA ρB σA σB : Type} [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
  [DecidableEq ρA] [DecidableEq ρB]
  (P : FiniteClassicalProtocol (Fin 2) (Fin s) ρA ρB (Fin 2) (Fin s) Unit Unit σA σB
    Unit Unit (Fin 2) (Fin s) Unit Unit)

/-- **Branch identity** [GC, Eq. (69)]. If the protocol implements a
unitary `U` exactly, each branch is a multiple `c_{xy} U`, and the branch
probabilities `|c_{xy}|²` sum to at most one. -/
theorem exists_branch_eq (hs : 0 < s) {U : Matrix (Fin 2 × Fin s) (Fin 2 × Fin s) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2 × Fin s) ℂ) (hex : P.operationalChannel = adConj U) :
    ∃ c : σA → σB → ℂ, ∑ x, ∑ y, ‖c x y‖ ^ 2 ≤ 1 ∧
      ∀ x y k l a b, P.branchAmplitude x y () () ((k, ()), (l, ())) (a, b) =
        c x y * U (k, l) (a, b) := by
  classical
  have : Nonempty (Fin 2 × Fin s) := ⟨(0, ⟨0, hs⟩)⟩
  have hUU : Uᴴ * U = 1 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU; exact hU
  have hUU' : U * Uᴴ = 1 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU; exact hU
  have hF : channelOf (P.coherentProtocol.globalIsometry.submatrix
      (outputRegroup _ _ _ _) id) = adConj U := by
    rw [← hex, ← P.coherentProtocol_operationalChannel]; rfl
  obtain ⟨γ, hγ, hFγ⟩ := exists_frozen_unitary hUU hUU' hF
  let e : σA → σB → (Unit × (σA × (σB × Unit))) × (Unit × (σA × (σB × Unit))) :=
    fun x y => (((), (x, (y, ()))), ((), (x, (y, ()))))
  refine ⟨fun x y => γ (e x y), ?_, ?_⟩
  · have he : Function.Injective fun p : σA × σB => e p.1 p.2 := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ h
      simp only [e, Prod.mk.injEq, and_true, true_and] at h
      rw [h.1.1, h.1.2]
    calc ∑ x, ∑ y, ‖γ (e x y)‖ ^ 2
        = ∑ q ∈ Finset.univ.image fun p : σA × σB => e p.1 p.2, ‖γ q‖ ^ 2 := by
          rw [Finset.sum_image fun p _ q _ h => he h, ← Finset.univ_product_univ,
            Finset.sum_product]
      _ ≤ ∑ q, ‖γ q‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      _ = 1 := by
          rw [← hγ]
          exact Finset.sum_congr rfl fun q _ => (Complex.normSq_eq_norm_sq _).symm
  · intro x y k l a b
    have h := congrFun (congrFun hFγ ((k, l), e x y)) (a, b)
    rw [submatrix_apply, outputRegroup_apply, id, P.coherentProtocol_globalIsometry_apply,
      ite_eq_left ⟨rfl, rfl⟩] at h
    rw [h, Matrix.mul_apply, Finset.sum_eq_single (k, l)]
    · simp
    · intro j _ hj
      rw [insertVector_apply, ite_eq_right (Ne.symm hj), zero_mul, zero_mul]
    · intro hkl; exact absurd (Finset.mem_univ _) hkl

/-- The slices of a branch equal to `c U_c` [GC, Eqs. (70)–(72)]:
`α_{x,a} R β_{y,b}ᵀ = c φ_{ab} (W† eₐ)(V† e_b)ᵀ`. -/
theorem slices_apply {τ : Fin s → ℝ} {c : ℂ} {x : σA} {y : σB} {a : Fin 2} {b : Fin s}
    (h : ∀ k l, P.branchAmplitude x y () () ((k, ()), (l, ())) (a, b) =
      c * controlledPhaseDiag τ (k, l) (a, b)) (k' : Fin 2) (l' : Fin s) :
    (krausSliceA P x a * resourceMatrix P.resource * (krausSliceB P y b)ᵀ) k' l' =
      c * branchPhase (fun j => Complex.exp (τ j * Complex.I)) a b *
        star (correctionA P x y a k') * star (correctionB P x y b l') := by
  set W := correctionA P x y
  set V := correctionB P x y
  set M := krausSliceA P x a * resourceMatrix P.resource * (krausSliceB P y b)ᵀ
  have hN : W * M * Vᵀ = c • of fun k l => controlledPhaseDiag τ (k, l) (a, b) := by
    ext k l
    rw [← branchAmplitude_eq_slices, h, Matrix.smul_apply, of_apply, smul_eq_mul]
  have hVt : Vᵀ * (Vᵀ)ᴴ = 1 := by
    have : (Vᵀ)ᴴ = (Vᴴ)ᵀ := by ext; simp
    rw [this, ← transpose_mul, correctionB_isometry, transpose_one]
  have hM : M = Wᴴ * (W * M * Vᵀ) * (Vᵀ)ᴴ := by
    calc M = (Wᴴ * W) * M * (Vᵀ * (Vᵀ)ᴴ) := by
          rw [correctionA_isometry, hVt, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hM, hN]
  simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.smul_apply, of_apply,
    controlledPhaseDiag, diagonal_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_zero,
    ite_mul, zero_mul, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, branchPhase]
  ring_nf

/-- **Every Schmidt weight is at most `1/s`**, which implies [GC, Theorem 3]
and also Schmidt rank `≥ s`. -/
theorem schmidtWeights_le (hs : 0 < s) {τ : Fin s → ℝ}
    (hτ : Function.Injective fun j => Complex.exp (τ j * Complex.I))
    (hex : P.operationalChannel = adConj (controlledPhaseDiag τ)) (i : ρA) :
    schmidtWeights (resourceMatrix P.resource) i ≤ 1 / s := by
  obtain ⟨c, hc, hbr⟩ := exists_branch_eq P hs (controlledPhaseDiag_mem_unitaryGroup τ) hex
  have hdata : BranchData (resourceMatrix P.resource) (krausSliceA P) (krausSliceB P) c
      (correctionA P) (correctionB P) (fun j => Complex.exp (τ j * Complex.I)) :=
    { α_complete := sum_krausSliceA_self P
      β_complete := sum_krausSliceB_self P
      W_unitary := fun x y => mul_eq_one_comm.mp (correctionA_isometry P x y)
      V_unitary := fun x y => mul_eq_one_comm.mp (correctionB_isometry P x y)
      c_sum := hc
      z_norm := fun _ => Complex.norm_exp_ofReal_mul_I _
      z_injective := hτ
      branch := fun x y a b k l => slices_apply P (hbr x y · · a b) k l }
  exact NLQC.Math.IsHermitian.eigenvalues_le_of_forall _ (hdata.re_quadratic_le hs) i

end Protocol

/-- **[GC, Theorem 3].** -/
theorem entropyLowerBound : EntropyLowerBound := by
  intro s τ hτ ρA ρB σA σB _ _ _ _ _ _ P hex
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h := logb_le_resourceEntropy P.resource_unit (n := 1) fun i => by
      rw [div_one, ← sum_schmidtWeights_resourceMatrix P.resource_unit]
      exact Finset.single_le_sum (fun j _ => schmidtWeights_nonneg _ j) (Finset.mem_univ i)
    simpa using h
  · exact logb_le_resourceEntropy P.resource_unit (schmidtWeights_le P hs hτ hex)

end NLQC.Papers.GonzalesChitambar
