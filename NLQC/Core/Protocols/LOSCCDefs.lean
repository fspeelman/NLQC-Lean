module

public import NLQC.Core.Protocols.HermitianInvolution
public import NLQC.Core.Protocols.Composition
public import NLQC.Core.Protocols.Truncation
public import NLQC.Math.LinearAlgebra.TensorOperatorNorm

@[expose] public section

/-!
# Core LOSCC resource predicates and spectral helpers

Shared definitions for entropy-bounded one-round LOSCC protocols (`HasApproxLOSCCS`,
`HasByproductImplS`), operator-norm rotation bounds, and spectral sum identities
(`sum_eigenvalues_isometry_conj`, `resourceEntropy_of_decomp`).
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.ClassicalCommunication
open scoped Kronecker

section Spectral

variable {m K : Type} [Fintype m] [DecidableEq m] [Fintype K] [DecidableEq K]

/-- Spectral sums of `P diag(w) P†` for an isometry `P`, padded by zeros. -/
theorem sum_eigenvalues_isometry_conj {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (P : Matrix m K ℂ) (hP : Pᴴ * P = 1) (w : K → ℝ)
    (hAw : A = P * diagonal (fun k => (w k : ℂ)) * Pᴴ) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) + Fintype.card K * g 0 =
      ∑ k, g (w k) + Fintype.card m * g 0 := by
  have hc := charpoly_mul_comm' (P * diagonal (fun k => (w k : ℂ))) Pᴴ
  rw [← hAw, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, charpoly_diagonal,
    hA.charpoly_eq] at hc
  have hr := congrArg Polynomial.roots hc
  rw [Polynomial.roots_mul (by
      refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _),
    Polynomial.roots_mul (by
      refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
      exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _),
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
    at hr
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
  have h := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) hr
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_map, Function.comp_def,
    Complex.zero_re, Complex.ofReal_re] at h
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  simp only [nsmul_eq_mul] at h
  rw [Multiset.map_congr rfl (fun x _ => by simp : ∀ x ∈ Finset.univ.val,
    g ((RCLike.ofReal (hA.eigenvalues x) : ℂ)).re = g (hA.eigenvalues x))] at h
  linarith

/-- The entropy of a resource with an explicit Schmidt-type decomposition
`M = P diag(c) Q†` (`P`, `Q` isometries) is the Shannon entropy of `|c|²`. -/
theorem resourceEntropy_of_decomp {ρA ρB K : Type} [Fintype ρA] [DecidableEq ρA] [Fintype ρB]
    [Fintype K] [DecidableEq K] (η : ρA × ρB → ℂ) (P : Matrix ρA K ℂ) (Q : Matrix ρB K ℂ)
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) (c : K → ℂ)
    (hM : resourceMatrix η = P * diagonal c * Qᴴ) :
    resourceEntropy η = (∑ k, Real.negMulLog (Complex.normSq (c k))) / Real.log 2 := by
  have hMM : resourceMatrix η * (resourceMatrix η)ᴴ =
      P * diagonal (fun k => ((Complex.normSq (c k) : ℝ) : ℂ)) * Pᴴ := by
    rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal c), diagonal_conjTranspose, diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    congr 3
    funext k
    rw [Complex.normSq_eq_conj_mul_self, Pi.star_apply, Complex.star_def, mul_comm]
  have h := sum_eigenvalues_isometry_conj (isHermitian_mul_conjTranspose_self _) P hP
    (fun k => Complex.normSq (c k)) hMM Real.negMulLog
  simp only [Real.negMulLog_zero, mul_zero, add_zero] at h
  rw [resourceEntropy]
  unfold schmidtWeights
  rw [h]

end Spectral

section Rotation

variable {n : Type} [Fintype n] [DecidableEq n]

theorem opNorm_involutionRotation_sub_one_le {T : Matrix n n ℂ} (hT : IsHermitianInvolution T)
    (φ : ℝ) : opNorm (involutionRotation T φ - 1) ≤ |φ| := by
  have hc : 0 ≤ 2 - 2 * Real.cos φ := by linarith [Real.cos_le_one φ]
  have hgram : (involutionRotation T φ - 1)ᴴ * (involutionRotation T φ - 1) =
      ((√(2 - 2 * Real.cos φ)) ^ 2) • (1 : Matrix n n ℂ) := by
    rw [Real.sq_sqrt hc, involutionRotation_eq_cos_sin]
    have hTh : Tᴴ = T := hT.isHermitian.eq
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hTh,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hT.mul_self]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hs := Real.sin_sq_add_cos_sq φ
    split_ifs
    · rw [Complex.real_smul]; push_cast
      ring_nf; rw [I_sq]
      linear_combination Complex.sin_sq_add_cos_sq (φ : ℂ)
    · simp; ring
  have h := opNorm_le_of_gram_scalar (Real.sqrt_nonneg _) hgram
  refine h.trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := φ)]

theorem opNorm_involutionRotation_sub_le {T : Matrix n n ℂ} (hT : IsHermitianInvolution T)
    (a b : ℝ) : opNorm (involutionRotation T a - involutionRotation T b) ≤ |a - b| := by
  have e : involutionRotation T a - involutionRotation T b =
      involutionRotation T b * (involutionRotation T (a - b) - 1) := by
    rw [Matrix.mul_sub, involutionRotation_mul hT.mul_self, Matrix.mul_one, add_sub_cancel]
  rw [e]
  have hU : IsIsometry (involutionRotation T b) :=
    SharedMeasurement.isIsometry_of_mem_unitaryGroup (cosSinRotation_mem_unitaryGroup_of hT b)
  calc opNorm (involutionRotation T b * (involutionRotation T (a - b) - 1))
      ≤ opNorm (involutionRotation T b) * opNorm (involutionRotation T (a - b) - 1) :=
        opNorm_mul_le _ _
    _ ≤ 1 * |a - b| := mul_le_mul hU.opNorm_le_one (opNorm_involutionRotation_sub_one_le hT _)
        (opNorm_nonneg _) zero_le_one
    _ = |a - b| := one_mul _

/-- Errors of commuting unitary products add up. -/
theorem opNorm_noncommProd_sub_le {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (U V : γ → Matrix n n ℂ) (cU) (cV) (hU : ∀ x, U x ∈ unitaryGroup n ℂ)
    (hV : ∀ x, V x ∈ unitaryGroup n ℂ) :
    opNorm (s.noncommProd U cU - s.noncommProd V cV) ≤ ∑ x ∈ s, opNorm (U x - V x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.noncommProd_empty, sub_self, Finset.sum_empty]
    rw [opNorm]; simp [toCLM]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha]
    have hPU : s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem) ∈ unitaryGroup n ℂ :=
      Submonoid.noncommProd_mem _ _ _ _ fun x _ => hU x
    have hVa : IsIsometry (V a) := SharedMeasurement.isIsometry_of_mem_unitaryGroup (hV a)
    have hPU' : IsIsometry (s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem)) :=
      SharedMeasurement.isIsometry_of_mem_unitaryGroup hPU
    have e : U a * s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem) -
        V a * s.noncommProd V (cV.mono fun _ => Finset.mem_insert_of_mem) =
        (U a - V a) * s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem) +
          V a * (s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem) -
            s.noncommProd V (cV.mono fun _ => Finset.mem_insert_of_mem)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have ih' := ih (cU.mono fun _ => Finset.mem_insert_of_mem) (cV.mono fun _ => Finset.mem_insert_of_mem)
    calc opNorm ((U a - V a) * s.noncommProd U _ + V a * (s.noncommProd U _ - s.noncommProd V _))
        ≤ opNorm ((U a - V a) * s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem)) +
          opNorm (V a * (s.noncommProd U (cU.mono fun _ => Finset.mem_insert_of_mem) -
            s.noncommProd V (cV.mono fun _ => Finset.mem_insert_of_mem))) := opNorm_add_le _ _
      _ ≤ opNorm (U a - V a) * 1 + 1 * ∑ x ∈ s, opNorm (U x - V x) := by
        gcongr
        · exact (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hPU'.opNorm_le_one
            (opNorm_nonneg _))
        · exact (opNorm_mul_le _ _).trans (mul_le_mul hVa.opNorm_le_one ih' (opNorm_nonneg _)
            zero_le_one)
      _ = _ := by ring

end Rotation

section Entropy

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- `HasByproductImpl` with a bound `E` on the entanglement entropy of the
resource. -/
def HasByproductImplS (S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ))
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) (E : ℝ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB) (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (F : ByproductForm M U), Fintype.card ρA ≤ R ∧ resourceEntropy M.resource ≤ E ∧
      ∀ x y, F.byproductA x y ⊗ₖ F.byproductB x y ∈ S

/-- `HasApproxLOSCC` with a bound `E` on the entanglement entropy of the resource. -/
def HasApproxLOSCCS (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) (ε E : ℝ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (P : ClassicalCommunication.FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit
      Unit ιA ιB Unit Unit),
    diamondError P.operationalChannel (adConj U) ≤ ε ∧ P.HasQuantumFootprint R ∧
      resourceEntropy P.resource ≤ E

theorem HasApproxLOSCCS.mono {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R R' : ℕ} {ε ε' E E' : ℝ}
    (h : HasApproxLOSCCS U R ε E) (hR : R ≤ R') (hε : ε ≤ ε') (hE : E ≤ E') :
    HasApproxLOSCCS U R' ε' E' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP.trans hε, hK.mono hR, hS.trans hE⟩

namespace HasByproductImplS

variable {S : Submonoid (Matrix (ιA × ιB) (ιA × ιB) ℂ)}

theorem resourceEntropy_trivial :
    resourceEntropy (SharedMeasurement.trivial (ιA := ιA) (ιB := ιB)).resource = 0 := by
  rw [resourceEntropy_of_decomp _ (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ)
    (by simp) (by simp) (fun _ => 1)]
  · simp
  · ext; simp [SharedMeasurement.trivial]

theorem one : HasByproductImplS S 1 1 0 := by
  refine ⟨Unit, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, SharedMeasurement.trivial,
    { coeff := fun _ _ => 1, byproductA := fun _ _ => 1, byproductB := fun _ _ => 1,
      byproductA_mem := fun _ _ => one_mem _, byproductB_mem := fun _ _ => one_mem _,
      branch_eq := fun x y => by
        rw [SharedMeasurement.branch_trivial, one_kronecker_one, Matrix.one_mul, one_smul] },
    by simp, resourceEntropy_trivial.le, fun _ _ => by rw [one_kronecker_one]; exact one_mem _⟩

theorem mono {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R R' : ℕ} {E E' : ℝ}
    (h : HasByproductImplS S U R E) (hR : R ≤ R') (hE : E ≤ E') : HasByproductImplS S U R' E' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, he, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc.trans hR, he.trans hE, hS⟩

theorem smul {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {E : ℝ} (h : HasByproductImplS S U R E)
    {ε : ℂ} (hε : ε ≠ 0) : HasByproductImplS S (ε • U) R E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, he, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F.smul hε, hc, he, hS⟩

theorem comp {U₁ U₂ : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R₁ R₂ : ℕ} {E₁ E₂ : ℝ}
    (h₂ : HasByproductImplS S U₂ R₂ E₂) (h₁ : HasByproductImplS S U₁ R₁ E₁)
    (hc : ∀ z ∈ S, Commute z U₂) : HasByproductImplS S (U₂ * U₁) (R₂ * R₁) (E₂ + E₁) := by
  obtain ⟨ρA₂, ρB₂, σA₂, σB₂, i1, i2, i3, i4, i5, i6, M₂, F₂, hc₂, he₂, hS₂⟩ := h₂
  obtain ⟨ρA₁, ρB₁, σA₁, σB₁, j1, j2, j3, j4, j5, j6, M₁, F₁, hc₁, he₁, hS₁⟩ := h₁
  refine ⟨ρA₁ × ρA₂, ρB₁ × ρB₂, σA₁ × σA₂, σB₁ × σB₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M₂.comp M₁,
    F₂.comp F₁ (fun x y => hc _ (hS₁ x y)), ?_, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, mul_comm R₂]
    exact Nat.mul_le_mul hc₁ hc₂
  · show resourceEntropy (prodResource M₁.resource M₂.resource) ≤ _
    rw [resourceEntropy_prodResource M₁.resource_unit M₂.resource_unit]
    linarith
  · rw [ByproductForm.comp_byproduct]
    exact mul_mem (hS₂ _ _) (hS₁ _ _)

theorem noncommProd {γ : Type*} [DecidableEq γ] (s : Finset γ)
    (U : γ → Matrix (ιA × ιB) (ιA × ιB) ℂ) (comm) (R : γ → ℕ) (E : γ → ℝ)
    (hc : ∀ x ∈ s, ∀ z ∈ S, Commute z (U x)) (h : ∀ x ∈ s, HasByproductImplS S (U x) (R x) (E x)) :
    HasByproductImplS S (s.noncommProd U comm) (∏ x ∈ s, R x) (∑ x ∈ s, E x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one : HasByproductImplS S 1 1 0)
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha,
      Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).comp
      (ih (comm.mono fun _ => Finset.mem_insert_of_mem)
        (fun x hx => hc x (Finset.mem_insert_of_mem hx))
        (fun x hx => h x (Finset.mem_insert_of_mem hx)))
      (hc a (Finset.mem_insert_self a s))

/-- Inverting the byproducts gives an exact protocol; compare with any
unitary `C` in operator norm. -/
theorem toApprox {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {E : ℝ}
    (h : HasByproductImplS S U R E) (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {C : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hC : C ∈ unitaryGroup (ιA × ιB) ℂ) :
    HasApproxLOSCCS C R (opNorm (U - C)) E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, M, F, hc, he, _⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, F.protocol, ?_, ?_, he⟩
  · rw [F.operationalChannel_protocol hU]
    exact diamondError_adConj_le (SharedMeasurement.isIsometry_of_mem_unitaryGroup hU)
      (SharedMeasurement.isIsometry_of_mem_unitaryGroup hC)
  · rw [ByproductForm.hasQuantumFootprint_protocol]
    exact (schmidtRank_le_card_left _).trans hc

end HasByproductImplS

end Entropy

end NLQC.Core
