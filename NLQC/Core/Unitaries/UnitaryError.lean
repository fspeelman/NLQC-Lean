module

public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.LOSCC
public import NLQC.Core.Models.Metrics
public import NLQC.Math.LinearAlgebra.TensorOperatorNorm
public import NLQC.Math.LinearAlgebra.TraceNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Diamond error between unitary channels

`diamondNorm_adConj_sub_le`: for isometries `U`, `V`,
`‖Ad_U - Ad_V‖⋄ ≤ 2 ‖U - V‖_op`, so `diamondError (Ad_U) (Ad_V) ≤ ‖U - V‖_op`.
`opNorm_spectral_le`: an operator block diagonal for a projective resolution
has operator norm at most the largest modulus of its coefficients.
`norm_exp_sub_exp_le`: `|e^{ia} - e^{ib}| ≤ |a - b|`.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

section Diamond

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem amplify_sub {α : Type*} [Fintype α] [DecidableEq α]
    (Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix (n × α) (n × α) ℂ) :
    amplify (Φ - Ψ) α X = amplify Φ α X - amplify Ψ α X := by
  rw [sub_eq_add_neg, amplify_add, ← neg_one_smul ℂ Ψ, amplify_smul, neg_one_smul,
    ← sub_eq_add_neg]

theorem opNorm_kronecker_one_le_of_isometry {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix n n ℂ} (hU : IsIsometry U) : opNorm (U ⊗ₖ (1 : Matrix α α ℂ)) ≤ 1 :=
  (opNorm_kronecker_one_le U).trans hU.opNorm_le_one

/-- `‖Ad_U - Ad_V‖⋄ ≤ 2 ‖U - V‖_op` for isometries. -/
theorem diamondNorm_adConj_sub_le {U V : Matrix n n ℂ} (hU : IsIsometry U) (hV : IsIsometry V) :
    diamondNorm (adConj U - adConj V) ≤ 2 * opNorm (U - V) := by
  apply diamondNorm_le
  intro a X hX
  rw [amplify_sub, ClassicalCommunication.amplify_adConj, ClassicalCommunication.amplify_adConj]
  set A := U ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  set B := V ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  have hD : A - B = (U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [A, B, sub_mul]
  have hsplit : A * X * Aᴴ - B * X * Bᴴ = (A - B) * X * Aᴴ + B * X * (A - B)ᴴ := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit, hD]
  have hDn : opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) ≤ opNorm (U - V) :=
    opNorm_kronecker_one_le _
  have hA : opNorm Aᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact opNorm_kronecker_one_le_of_isometry hU
  have hB : opNorm B ≤ 1 := opNorm_kronecker_one_le_of_isometry hV
  have h0 := opNorm_nonneg (U - V)
  have hX0 := traceNorm_nonneg X
  calc traceNorm (((U - V) ⊗ₖ 1) * X * Aᴴ + B * X * ((U - V) ⊗ₖ 1)ᴴ)
      ≤ traceNorm (((U - V) ⊗ₖ 1) * X * Aᴴ) + traceNorm (B * X * ((U - V) ⊗ₖ 1)ᴴ) :=
        traceNorm_add_le _ _
    _ ≤ opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * traceNorm X * opNorm Aᴴ +
          opNorm B * traceNorm X * opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))ᴴ :=
        add_le_add (traceNorm_mul_mul_le _ _ _) (traceNorm_mul_mul_le _ _ _)
    _ ≤ opNorm (U - V) * 1 * 1 + 1 * 1 * opNorm (U - V) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul hDn hX hX0 h0) hA (opNorm_nonneg _)
            (mul_nonneg h0 zero_le_one)
        · refine mul_le_mul (mul_le_mul hB hX hX0 zero_le_one) ?_ (opNorm_nonneg _)
            (by norm_num)
          rw [opNorm_conjTranspose]
          exact hDn
    _ = 2 * opNorm (U - V) := by ring

/-- `diamondError (Ad_U) (Ad_V) ≤ ‖U - V‖_op` for isometries. -/
theorem diamondError_adConj_le {U V : Matrix n n ℂ} (hU : IsIsometry U) (hV : IsIsometry V) :
    diamondError (adConj U) (adConj V) ≤ opNorm (U - V) := by
  unfold diamondError
  linarith [diamondNorm_adConj_sub_le hU hV]

end Diamond

section Spectral

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- An operator block diagonal for a projective resolution has operator norm
at most any bound on the moduli of its coefficients. -/
theorem ProjectiveResolution.opNorm_spectral_le (P : ProjectiveResolution ι α) {a : ι → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ‖a i‖ ≤ c) : opNorm (P.spectral a) ≤ c := by
  set b : ι → ℂ := fun i => ((√(c ^ 2 - ‖a i‖ ^ 2) : ℝ) : ℂ)
  set B := fromRows (P.spectral a) (P.spectral b)
  have hab : star a * a + star b * b = fun _ => ((c ^ 2 : ℝ) : ℂ) := by
    funext i
    have hi : ‖a i‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha i) 2
    simp only [Pi.add_apply, Pi.mul_apply, Pi.star_apply, b, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 hi)]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hgram : Bᴴ * B = (c ^ 2) • (1 : Matrix α α ℂ) := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
      P.conjTranspose_spectral, P.conjTranspose_spectral, P.spectral_mul, P.spectral_mul,
      P.spectral_add, hab, P.spectral_const]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (c ^ 2) (1 : Matrix α α ℂ)).symm
  have hB : opNorm B ≤ c := opNorm_le_of_gram_scalar hc hgram
  have hsel : P.spectral a = fromCols (1 : Matrix α α ℂ) (0 : Matrix α α ℂ) * B := by
    rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hE : opNorm (fromCols (1 : Matrix α α ℂ) (0 : Matrix α α ℂ)) ≤ 1 := by
    rw [← opNorm_conjTranspose]
    apply IsIsometry.opNorm_le_one
    unfold IsIsometry
    rw [conjTranspose_conjTranspose, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows, conjTranspose_one, conjTranspose_zero, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  rw [hsel]
  calc opNorm (fromCols (1 : Matrix α α ℂ) 0 * B)
      ≤ opNorm (fromCols (1 : Matrix α α ℂ) 0) * opNorm B := opNorm_mul_le _ _
    _ ≤ 1 * c := mul_le_mul hE hB (opNorm_nonneg _) zero_le_one
    _ = c := one_mul c

theorem norm_exp_sub_exp_le (x y : ℝ) :
    ‖exp ((x : ℂ) * I) - exp ((y : ℂ) * I)‖ ≤ |x - y| := by
  have h : exp ((x : ℂ) * I) - exp ((y : ℂ) * I) =
      exp ((y : ℂ) * I) * (exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

end Spectral

end NLQC.Core
