module

public import NLQC.Core.Protocols.Composition
public import NLQC.Core.Protocols.DiagonalProtocol

@[expose] public section

/-!
# Gonzales–Chitambar, Theorem 2: Hermitian binary controlled gates
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC.Core
open scoped Kronecker

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The Hermitian binary controlled gate `(I − P) ⊗ I + P ⊗ V` [GC, Eq. (11)]. -/
def hermitianControlled (P : Matrix ιA ιA ℂ) (V : Matrix ιB ιB ℂ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  (1 - P) ⊗ₖ 1 + P ⊗ₖ V

/-- `A = I − 2P` is a Hermitian involution for a Hermitian projector `P`. -/
theorem isHermitianInvolution_one_sub_two_smul {P : Matrix ιA ιA ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) : IsHermitianInvolution (1 - (2 : ℂ) • P) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP.eq]
    simp
  mul_self := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP]
    module

/-- The scalar-free core: `(1 − iA) ⊗ (1 − iV) (1 + i A ⊗ V) = (1 − i)(1 + A⊗1 + 1⊗V − A⊗V)`
for involutions `A`, `V`. -/
theorem kronecker_mul_core {A : Matrix ιA ιA ℂ} {V : Matrix ιB ιB ℂ} (hA : A * A = 1)
    (hV : V * V = 1) :
    ((1 + (-Complex.I) • A) ⊗ₖ (1 + (-Complex.I) • V)) * (1 + Complex.I • (A ⊗ₖ V)) =
      (1 - Complex.I) • ((1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) + A ⊗ₖ 1 + 1 ⊗ₖ V +
        (-1 : ℂ) • (A ⊗ₖ V)) := by
  simp only [add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, one_kronecker_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, ← mul_kronecker_mul, hA, hV]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **The decomposition.** `U_c = w (L_A ⊗ L_B) e^{iπ/4 A ⊗ V}` with `A = I − 2P`,
`L_A = e^{−iπ/4 A}`, `L_B = e^{−iπ/4 V}` and the phase `w = e^{iπ/4}`. -/
theorem hermitianControlled_eq {P : Matrix ιA ιA ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    {V : Matrix ιB ιB ℂ} (hV : IsHermitianInvolution V) :
    hermitianControlled P V =
      ((Real.sqrt 2 / 2 : ℝ) * (1 + Complex.I) : ℂ) •
        ((involutionRotation (1 - (2 : ℂ) • P) (-(Real.pi / 4)) ⊗ₖ
            involutionRotation V (-(Real.pi / 4))) *
          involutionRotation ((1 - (2 : ℂ) • P) ⊗ₖ V) (Real.pi / 4)) := by
  set A := 1 - (2 : ℂ) • P with hAdef
  have hA := isHermitianInvolution_one_sub_two_smul hP hPP
  set c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) with hcdef
  have hc2 : c * c = 1 / 2 := by
    rw [hcdef, ← Complex.ofReal_mul]
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [this]; push_cast; ring
  have hnegA : involutionRotation A (-(Real.pi / 4)) = c • (1 + (-Complex.I) • A) := by
    rw [involutionRotation_eq_cos_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, smul_add, smul_smul]
    push_cast
    rw [hcdef]; push_cast
    module
  have hnegV : involutionRotation V (-(Real.pi / 4)) = c • (1 + (-Complex.I) • V) := by
    rw [involutionRotation_eq_cos_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, smul_add, smul_smul]
    push_cast
    rw [hcdef]; push_cast
    module
  have hpos : involutionRotation (A ⊗ₖ V) (Real.pi / 4) = c • (1 + Complex.I • (A ⊗ₖ V)) := by
    rw [involutionRotation_eq_cos_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_add,
      smul_smul, hcdef]
    push_cast
    module
  have h1P : 1 - P = (1 / 2 : ℂ) • (1 + A) := by rw [hAdef]; module
  have hPA : P = (1 / 2 : ℂ) • (1 + (-1 : ℂ) • A) := by rw [hAdef]; module
  rw [hnegA, hnegV, hpos, smul_kronecker, kronecker_smul, smul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, kronecker_mul_core (A := A) hA.mul_self hV.mul_self,
    smul_smul, hermitianControlled, h1P]
  rw [hPA]
  simp only [add_kronecker, smul_kronecker, one_kronecker_one]
  have hw : c * (1 + Complex.I) * (c * c) * c * (1 - Complex.I) = 1 / 2 := by
    have : c * (1 + Complex.I) * (c * c) * c * (1 - Complex.I) =
        (c * c) * (c * c) * ((1 + Complex.I) * (1 - Complex.I)) := by ring
    rw [this, hc2]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  rw [hw]
  module

/-- **[GC, Theorem 2].** `(I − P) ⊗ I + P ⊗ V` with `P` a Hermitian projector
and `V` a Hermitian unitary has an exact LOSCC implementation with a
Schmidt-rank-two resource (one Bell pair). -/
theorem hasExactLOSCC_hermitianControlled {P : Matrix ιA ιA ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) {V : Matrix ιB ιB ℂ} (hV : IsHermitianInvolution V) :
    HasExactLOSCC (hermitianControlled P V) 2 := by
  have hA := isHermitianInvolution_one_sub_two_smul hP hPP
  have himpl := hasByproductImpl_rotation_pi_div_four hA hV (S := ⊤) (Submonoid.mem_top _)
  have hexact := himpl.toExact (cosSinRotation_mem_unitaryGroup_of (hA.kronecker hV) _)
    (cosSinRotation_mem_unitaryGroup_of hA (-(Real.pi / 4)))
    (cosSinRotation_mem_unitaryGroup_of hV (-(Real.pi / 4)))
  have hw : ‖((Real.sqrt 2 / 2 : ℝ) * (1 + Complex.I) : ℂ)‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; norm_num
    rw [this, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hermitianControlled_eq hP hPP hV]
  exact hexact.smul hw

end NLQC.Papers.GonzalesChitambar
