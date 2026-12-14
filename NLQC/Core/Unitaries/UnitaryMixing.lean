module

public import NLQC.Core.Unitaries.UnitaryError
public import NLQC.Core.Protocols.DiagonalProtocol
public import NLQC.Core.Models.StinespringDiamondContractivity

@[expose] public section

/-!
# The unitary mixing bound

For a finite probability distribution `w` over unitaries `Vₖ` and a fixed
unitary `C`, the normalized diamond error of the mixture satisfies
`½‖∑ wₖ Ad_{Vₖ} - Ad_C‖⋄ ≤ 2‖∑ wₖ Vₖ - C‖` (`diamondError_mixChannel_le`).
The error is controlled by the *mean* unitary, so first-order errors that
average out cancel. The completely positive remainder is bounded through its
Stinespring matrix (`traceNorm_sum_sandwich_le`).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

variable {n K : Type*} [Fintype n] [DecidableEq n] [Fintype K] [DecidableEq K]

/-- The Stinespring matrix `∑ₖ √wₖ Zₖ ⊗ |k⟩` of `X ↦ ∑ wₖ Zₖ X Zₖ†`. -/
noncomputable def stackedKraus (w : K → ℝ) (Z : K → Matrix n n ℂ) : Matrix (n × K) n ℂ :=
  Matrix.of fun p j => ((√(w p.2) : ℝ) : ℂ) * Z p.2 p.1 j

omit [DecidableEq n] [DecidableEq K] in
theorem ptraceB_stackedKraus (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (Z : K → Matrix n n ℂ)
    (X : Matrix n n ℂ) :
    ptraceB n K (stackedKraus w Z * X * (stackedKraus w Z)ᴴ) =
      ∑ k, (w k : ℂ) • (Z k * X * (Z k)ᴴ) := by
  ext i i'
  simp only [ptraceB_apply, Matrix.mul_apply, conjTranspose_apply, stackedKraus, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => ?_
  have h : ((√(w k) : ℝ) : ℂ) * ((√(w k) : ℝ) : ℂ) = (w k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
  linear_combination (Z k i a * X a b * (starRingEnd ℂ) (Z k i' b)) * h

omit [DecidableEq n] [DecidableEq K] in
theorem stackedKraus_gram (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (Z : K → Matrix n n ℂ) :
    (stackedKraus w Z)ᴴ * stackedKraus w Z = ∑ k, (w k : ℂ) • ((Z k)ᴴ * Z k) := by
  ext j j'
  simp only [Matrix.mul_apply, conjTranspose_apply, stackedKraus, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  have h : ((√(w k) : ℝ) : ℂ) * ((√(w k) : ℝ) : ℂ) = (w k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw k)]
  linear_combination ((starRingEnd ℂ) (Z k i j) * Z k i j') * h

/-- A completely positive sum is bounded by its Kraus Gram operator:
`‖∑ wₖ Zₖ X Zₖ†‖₁ ≤ ‖∑ wₖ Zₖ†Zₖ‖ ‖X‖₁`. -/
theorem traceNorm_sum_sandwich_le (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (Z : K → Matrix n n ℂ)
    (X : Matrix n n ℂ) :
    traceNorm (∑ k, (w k : ℂ) • (Z k * X * (Z k)ᴴ)) ≤
      opNorm (∑ k, (w k : ℂ) • ((Z k)ᴴ * Z k)) * traceNorm X := by
  rw [← ptraceB_stackedKraus w hw, ← stackedKraus_gram w hw, opNorm_adjoint_mul_self]
  refine (traceNorm_ptraceB_le _).trans ((traceNorm_mul_mul_le _ _ _).trans ?_)
  rw [opNorm_conjTranspose]
  nlinarith [traceNorm_nonneg X, opNorm_nonneg (stackedKraus w Z)]

omit [Fintype K] [DecidableEq K] in
theorem opNorm_neg' (A : Matrix n n ℂ) : opNorm (-A) = opNorm A := by
  rw [show -A = (-1 : ℝ) • A by simp, opNorm_smul_real]
  simp

/-- Trace-norm form of the mixing bound, for one matrix `X`. -/
theorem traceNorm_mix_sub_le (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (V : K → Matrix n n ℂ) (hV : ∀ k, V k ∈ unitaryGroup n ℂ) {C : Matrix n n ℂ}
    (hC : C ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    traceNorm (∑ k, (w k : ℂ) • (V k * X * (V k)ᴴ) - C * X * Cᴴ) ≤
      4 * opNorm (∑ k, (w k : ℂ) • V k - C) * traceNorm X := by
  have hCC : Cᴴ * C = 1 := by
    have := mem_unitaryGroup_iff'.mp hC; rwa [star_eq_conjTranspose] at this
  have hCC' : C * Cᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hC; rwa [star_eq_conjTranspose] at this
  have hwC : (∑ k, (w k : ℂ)) = 1 := by exact_mod_cast hsum
  set Z : K → Matrix n n ℂ := fun k => Cᴴ * V k - 1
  set T : Matrix n n ℂ := ∑ k, (w k : ℂ) • Z k
  have hVZ : ∀ k, V k = C * (1 + Z k) := fun k => by
    simp only [Z, add_sub_cancel, ← Matrix.mul_assoc, hCC', Matrix.one_mul]
  have hT : T = Cᴴ * (∑ k, (w k : ℂ) • V k - C) := by
    simp only [T, Z, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul, hCC, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hwC, one_smul]
  have hZZ : ∀ k, (Z k)ᴴ * Z k = -(Z k) - (Z k)ᴴ := fun k => by
    have hVV : (V k)ᴴ * V k = 1 := by
      have := mem_unitaryGroup_iff'.mp (hV k); rwa [star_eq_conjTranspose] at this
    have h1 : (1 + Z k)ᴴ * (1 + Z k) = 1 := by
      rw [show (1 + Z k) = Cᴴ * V k by simp [Z], conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc C, hCC', Matrix.one_mul, hVV]
    rw [conjTranspose_add, conjTranspose_one, add_mul, mul_add, mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul] at h1
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]
    abel
  have hgram : ∑ k, (w k : ℂ) • ((Z k)ᴴ * Z k) = -T - Tᴴ := by
    simp only [hZZ, smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, T,
      conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have hdecomp : ∑ k, (w k : ℂ) • (V k * X * (V k)ᴴ) - C * X * Cᴴ =
      C * (T * X + X * Tᴴ + ∑ k, (w k : ℂ) • (Z k * X * (Z k)ᴴ)) * Cᴴ := by
    have hterm : ∀ k, V k * X * (V k)ᴴ =
        C * (X + Z k * X + X * (Z k)ᴴ + Z k * X * (Z k)ᴴ) * Cᴴ := fun k => by
      rw [hVZ k, conjTranspose_mul, conjTranspose_add, conjTranspose_one]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc]
      abel
    have h2 : ∑ k, (w k : ℂ) • (C * (X + Z k * X + X * (Z k)ᴴ + Z k * X * (Z k)ᴴ) * Cᴴ) -
        C * X * Cᴴ =
        C * (∑ k, (w k : ℂ) • (X + Z k * X + X * (Z k)ᴴ + Z k * X * (Z k)ᴴ) - X) * Cᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have h3 : ∑ k, (w k : ℂ) • (X + Z k * X + X * (Z k)ᴴ + Z k * X * (Z k)ᴴ) - X =
        T * X + X * Tᴴ + ∑ k, (w k : ℂ) • (Z k * X * (Z k)ᴴ) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hwC, one_smul, T,
        Matrix.sum_mul, Matrix.mul_sum, conjTranspose_sum, conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul]
      abel
    simp only [hterm]
    rw [h2, h3]
  have hT' : opNorm T ≤ opNorm (∑ k, (w k : ℂ) • V k - C) := by
    rw [hT]
    refine (opNorm_mul_le _ _).trans ?_
    have h1 : opNorm Cᴴ ≤ 1 := by
      rw [opNorm_conjTranspose]
      exact (SharedMeasurement.isIsometry_of_mem_unitaryGroup hC).opNorm_le_one
    calc opNorm Cᴴ * opNorm (∑ k, (w k : ℂ) • V k - C)
        ≤ 1 * opNorm (∑ k, (w k : ℂ) • V k - C) := mul_le_mul_of_nonneg_right h1 (opNorm_nonneg _)
      _ = _ := one_mul _
  have hCn : opNorm C ≤ 1 := (SharedMeasurement.isIsometry_of_mem_unitaryGroup hC).opNorm_le_one
  have hCn' : opNorm Cᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hCn
  have hX := traceNorm_nonneg X
  have hTn := opNorm_nonneg T
  rw [hdecomp]
  set R := ∑ k, (w k : ℂ) • (Z k * X * (Z k)ᴴ)
  set D := ∑ k, (w k : ℂ) • V k - C
  have hR : traceNorm R ≤ 2 * opNorm T * traceNorm X := by
    refine (traceNorm_sum_sandwich_le w hw Z X).trans ?_
    rw [hgram]
    refine mul_le_mul_of_nonneg_right ?_ hX
    calc opNorm (-T - Tᴴ) ≤ opNorm (-T) + opNorm (-Tᴴ) := by
          rw [sub_eq_add_neg]; exact opNorm_add_le _ _
      _ = 2 * opNorm T := by rw [opNorm_neg', opNorm_neg', opNorm_conjTranspose]; ring
  have h1 : traceNorm (T * X) ≤ opNorm T * traceNorm X := traceNorm_mul_left_le _ _
  have h2 : traceNorm (X * Tᴴ) ≤ traceNorm X * opNorm T := by
    rw [← opNorm_conjTranspose T]; exact traceNorm_mul_right_le _ _
  have hY : traceNorm (T * X + X * Tᴴ + R) ≤ 4 * opNorm T * traceNorm X := by
    have := traceNorm_add_le (T * X + X * Tᴴ) R
    have := traceNorm_add_le (T * X) (X * Tᴴ)
    nlinarith
  have hsand : traceNorm (C * (T * X + X * Tᴴ + R) * Cᴴ) ≤ traceNorm (T * X + X * Tᴴ + R) := by
    have h0 := traceNorm_nonneg (T * X + X * Tᴴ + R)
    refine (traceNorm_mul_mul_le _ _ _).trans ?_
    calc opNorm C * traceNorm (T * X + X * Tᴴ + R) * opNorm Cᴴ
        ≤ 1 * traceNorm (T * X + X * Tᴴ + R) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCn h0) hCn' (opNorm_nonneg _)
            (mul_nonneg zero_le_one h0)
      _ = _ := by ring
  have hfin : 4 * opNorm T * traceNorm X ≤ 4 * opNorm D * traceNorm X := by
    have := mul_le_mul_of_nonneg_right hT' hX
    linarith
  linarith

/-- The channel `X ↦ ∑ wₖ Vₖ X Vₖ†`. -/
noncomputable def mixChannel (w : K → ℝ) (V : K → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ∑ k, (w k : ℂ) • adConj (V k)

omit [Fintype K] in
theorem amplify_sum {α : Type*} [Fintype α] [DecidableEq α] (s : Finset K)
    (Φ : K → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix (n × α) (n × α) ℂ) :
    amplify (∑ k ∈ s, Φ k) α X = ∑ k ∈ s, amplify (Φ k) α X := by
  induction s using Finset.induction_on with
  | empty =>
    ext p q
    simp [amplify_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, amplify_add, ih]

/-- **Unitary mixing bound** (`lem:mixing`):
`diamondError (∑ wₖ Ad_{Vₖ}) (Ad_C) ≤ 2 ‖∑ wₖ Vₖ - C‖`. -/
theorem diamondError_mixChannel_le (w : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (V : K → Matrix n n ℂ) (hV : ∀ k, V k ∈ unitaryGroup n ℂ) {C : Matrix n n ℂ}
    (hC : C ∈ unitaryGroup n ℂ) :
    diamondError (mixChannel w V) (adConj C) ≤ 2 * opNorm (∑ k, (w k : ℂ) • V k - C) := by
  unfold diamondError
  have hdn : diamondNorm (mixChannel w V - adConj C) ≤
      4 * opNorm (∑ k, (w k : ℂ) • V k - C) := by
    apply diamondNorm_le
    intro a X hX
    have hamp : amplify (mixChannel w V - adConj C) (Fin a) X =
        ∑ k, (w k : ℂ) • ((V k ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * X *
          (V k ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))ᴴ) -
        (C ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * X * (C ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))ᴴ := by
      rw [amplify_sub, mixChannel, amplify_sum]
      simp only [amplify_smul, ClassicalCommunication.amplify_adConj]
    rw [hamp]
    have hone : (1 : Matrix (Fin a) (Fin a) ℂ) ∈ unitaryGroup (Fin a) ℂ := one_mem _
    refine (traceNorm_mix_sub_le w hw hsum _ (fun k => kronecker_mem_unitaryGroup (hV k) hone)
      (kronecker_mem_unitaryGroup hC hone) X).trans ?_
    have hdiff : ∑ k, (w k : ℂ) • (V k ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) -
        C ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ) =
        (∑ k, (w k : ℂ) • V k - C) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ) := by
      rw [sub_kronecker', sum_kronecker]
      simp only [smul_kronecker]
    rw [hdiff]
    have h1 := opNorm_kronecker_one_le (∑ k, (w k : ℂ) • V k - C) (p := Fin a)
    have h0 := opNorm_nonneg ((∑ k, (w k : ℂ) • V k - C) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))
    have hX0 := traceNorm_nonneg X
    nlinarith
  linarith

end NLQC.Core
