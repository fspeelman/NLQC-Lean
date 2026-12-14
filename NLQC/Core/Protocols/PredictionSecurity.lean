module

public import NLQC.Core.Protocols.StateTests
public import NLQC.Core.Protocols.QubitBases

@[expose] public section

/-!
# Predicting the computational basis hides the Hadamard basis
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Kronecker

variable {K M E : Type} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M] [Fintype E]
  [DecidableEq E]

/-- The block of Alice's outcome `o`. -/
def outBlock (E : Type) [DecidableEq E] (o : Fin 2) : Matrix (Fin 2 × E) E ℂ :=
  Matrix.of fun p e => if p.1 = o ∧ p.2 = e then 1 else 0

theorem sum_outBlock_mul : ∑ o, outBlock E o * (outBlock E o)ᴴ = 1 := by
  ext ⟨o1, e1⟩ ⟨o2, e2⟩
  simp only [outBlock, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_and]
  fin_cases o1 <;> fin_cases o2 <;> by_cases h : e1 = e2 <;> simp [h]

omit [Fintype M] [DecidableEq M] in
theorem mul_outBlock_apply (B : Matrix M (Fin 2 × E) ℂ) (o : Fin 2) (m : M) (e : E) :
    (B * outBlock E o) m e = B m (o, e) := by
  simp only [outBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq']

/-- Bob's reshaped state matrix for the input vector `v`. -/
def bobMat (G : Matrix (K × M) (Fin 2) ℂ) (D : Matrix (Fin 2 × E) K ℂ) (v : Fin 2 → ℂ) :
    Matrix M (Fin 2 × E) ℂ :=
  (D * Matrix.of fun k m => ∑ z, G (k, m) z * v z)ᵀ

omit [DecidableEq K] [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] in
theorem bobMat_add (G : Matrix (K × M) (Fin 2) ℂ) (D : Matrix (Fin 2 × E) K ℂ)
    (v w : Fin 2 → ℂ) : bobMat G D (v + w) = bobMat G D v + bobMat G D w := by
  ext m p
  simp only [bobMat, Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq K] [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] in
theorem bobMat_smul (G : Matrix (K × M) (Fin 2) ℂ) (D : Matrix (Fin 2 × E) K ℂ) (c : ℂ)
    (v : Fin 2 → ℂ) : bobMat G D (c • v) = c • bobMat G D v := by
  ext m p
  simp only [bobMat, Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring

omit [Fintype M] [DecidableEq M] [DecidableEq E] in
/-- **Bob's state**: `Tr_K (G v v† G†) = B_v B_v†`. -/
theorem channelOf_swap_eq_bobMat (G : Matrix (K × M) (Fin 2) ℂ) {D : Matrix (Fin 2 × E) K ℂ}
    (hD : IsIsometry D) (v : Fin 2 → ℂ) :
    channelOf (G.submatrix (Equiv.prodComm M K) id) (vecMulVec v (star v)) =
      bobMat G D v * (bobMat G D v)ᴴ := by
  rw [channelOf_vecMulVec]
  have hDD : Dᵀ * (Dᵀ)ᴴ = 1 := by
    have e : Dᵀ * (Dᵀ)ᴴ = (Dᴴ * D)ᵀ := by
      ext i j; simp [Matrix.mul_apply, mul_comm]
    rw [e, hD.conjTranspose_mul_self, transpose_one]
  simp only [bobMat, transpose_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dᵀ, hDD, Matrix.one_mul]
  rfl

omit [DecidableEq K] [DecidableEq M] in
/-- **Alice's outcome probability** is the squared norm of a block of `B_v`. -/
theorem channelOf_channelOf_apply_eq (G : Matrix (K × M) (Fin 2) ℂ) (D : Matrix (Fin 2 × E) K ℂ)
    (v : Fin 2 → ℂ) (o : Fin 2) :
    channelOf D (channelOf G (vecMulVec v (star v))) o o =
      ((‖bobMat G D v * outBlock E o‖ ^ 2 : ℝ) : ℂ) := by
  rw [channelOf_vecMulVec, ← frobInner_self_eq_norm_sq, frobInner]
  simp only [mul_outBlock_apply, bobMat, Matrix.transpose_apply]
  set W := D * Matrix.of fun k m => ∑ z, G (k, m) z * v z
  have e : D * ((Matrix.of fun k m => ∑ z, G (k, m) z * v z) *
      (Matrix.of fun k m => ∑ z, G (k, m) z * v z)ᴴ) * Dᴴ = W * Wᴴ := by
    simp only [W, conjTranspose_mul, Matrix.mul_assoc]
  rw [channelOf_apply, e, ptraceB_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem hadVec_zero_eq : hadVec 0 = ((Real.sqrt 2)⁻¹ : ℂ) • (compVec 0 + compVec 1) := by
  funext q; fin_cases q <;> simp [hadVec, compVec]

theorem hadVec_one_eq :
    hadVec 1 = ((Real.sqrt 2)⁻¹ : ℂ) • (compVec 0 + (-1 : ℂ) • compVec 1) := by
  funext q; fin_cases q <;> simp [hadVec, compVec]

theorem single_eq_compVec (z : Fin 2) :
    Matrix.single z z (1 : ℂ) = vecMulVec (compVec z) (star (compVec z)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> fin_cases z <;> simp [compVec, vecMulVec_apply]

omit [Fintype M] [DecidableEq M] [DecidableEq E] in
theorem gram_smul (c : ℂ) (X : Matrix M (Fin 2 × E) ℂ) :
    (c • X) * (c • X)ᴴ = (c * star c) • (X * Xᴴ) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- **Predicting the computational basis hides the Hadamard basis.** If Alice's decoded output
reads the computational-basis input `|z⟩` with probability at least `1 - δ` for both `z`, Bob's
reduced states for `H|0⟩` and `H|1⟩` satisfy `‖ρ_M(+) - ρ_M(-)‖₁ ≤ 4 √δ`. -/
theorem traceNorm_bob_hadamard_sub_le {G : Matrix (K × M) (Fin 2) ℂ} (hG : IsIsometry G)
    {D : Matrix (Fin 2 × E) K ℂ} (hD : IsIsometry D) {δ : ℝ}
    (hδ : ∀ z, 1 - δ ≤ (channelOf D (channelOf G (Matrix.single z z 1)) z z).re) :
    traceNorm (channelOf (G.submatrix (Equiv.prodComm M K) id)
        (vecMulVec (hadVec 0) (star (hadVec 0))) -
      channelOf (G.submatrix (Equiv.prodComm M K) id)
        (vecMulVec (hadVec 1) (star (hadVec 1)))) ≤ 4 * √δ := by
  set B : Fin 2 → Matrix M (Fin 2 × E) ℂ := fun z => bobMat G D (compVec z)
  -- outcome probabilities
  have hq : ∀ z o, channelOf D (channelOf G (Matrix.single z z 1)) o o =
      ((‖B z * outBlock E o‖ ^ 2 : ℝ) : ℂ) := fun z o => by
    rw [single_eq_compVec]; exact channelOf_channelOf_apply_eq G D _ o
  have hsum : ∀ z, ‖B z * outBlock E 0‖ ^ 2 + ‖B z * outBlock E 1‖ ^ 2 = 1 := by
    intro z
    have htr := ((isChannel_channelOf hD).comp (isChannel_channelOf hG)).trace_eq
      (Matrix.single z z (1 : ℂ))
    rw [LinearMap.comp_apply, trace_single_eq_same, Matrix.trace, Fin.sum_univ_two] at htr
    simp only [diag, hq] at htr
    exact_mod_cast htr
  have hgood : ∀ z, 1 - δ ≤ ‖B z * outBlock E z‖ ^ 2 := fun z => by
    have := hδ z
    rwa [hq, Complex.ofReal_re] at this
  have hb01 : ‖B 0 * outBlock E 1‖ ≤ √δ := by
    have h1 := hsum 0; have h2 := hgood 0
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hb10 : ‖B 1 * outBlock E 0‖ ≤ √δ := by
    have h1 := hsum 1; have h2 := hgood 1
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hle1 : ∀ z o, ‖B z * outBlock E o‖ ≤ 1 := fun z o => by
    have h1 := hsum z
    have : ‖B z * outBlock E o‖ ^ 2 ≤ 1 := by
      fin_cases o <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg ‖B z * outBlock E 0‖, sq_nonneg ‖B z * outBlock E 1‖]
    nlinarith [norm_nonneg (B z * outBlock E o)]
  -- the Hadamard states
  have hc : ((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [star_sqrt_two_inv, sqrt_two_inv_mul_self]
  have hplus : bobMat G D (hadVec 0) = ((Real.sqrt 2)⁻¹ : ℂ) • (B 0 + B 1) := by
    rw [hadVec_zero_eq, bobMat_smul, bobMat_add]
  have hminus : bobMat G D (hadVec 1) = ((Real.sqrt 2)⁻¹ : ℂ) • (B 0 + (-1 : ℂ) • B 1) := by
    rw [hadVec_one_eq, bobMat_smul, bobMat_add, bobMat_smul]
  have hdiff : channelOf (G.submatrix (Equiv.prodComm M K) id)
        (vecMulVec (hadVec 0) (star (hadVec 0))) -
      channelOf (G.submatrix (Equiv.prodComm M K) id)
        (vecMulVec (hadVec 1) (star (hadVec 1))) =
      ∑ o, ((B 0 * outBlock E o) * (B 1 * outBlock E o)ᴴ +
        (B 1 * outBlock E o) * (B 0 * outBlock E o)ᴴ) := by
    rw [channelOf_swap_eq_bobMat G hD, channelOf_swap_eq_bobMat G hD, hplus, hminus, gram_smul,
      gram_smul, hc]
    have hJ : ∀ X Y : Matrix M (Fin 2 × E) ℂ,
        X * Yᴴ = ∑ o, (X * outBlock E o) * (Y * outBlock E o)ᴴ := fun X Y => by
      conv_lhs => rw [← Matrix.mul_one X, ← sum_outBlock_mul (E := E)]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_add_distrib, ← hJ, ← hJ]
    simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, star_neg, star_one]
    module
  rw [hdiff]
  refine (traceNorm_sum_le _ _).trans ?_
  have hXY : ∀ X Y : Matrix M E ℂ, traceNorm (X * Yᴴ) ≤ ‖X‖ * ‖Y‖ := fun X Y => by
    have h := traceNorm_conjTranspose_mul_le Xᴴ Yᴴ
    rwa [conjTranspose_conjTranspose, Matrix.frobenius_norm_conjTranspose,
      Matrix.frobenius_norm_conjTranspose] at h
  have hterm : ∀ o, traceNorm ((B 0 * outBlock E o) * (B 1 * outBlock E o)ᴴ +
      (B 1 * outBlock E o) * (B 0 * outBlock E o)ᴴ) ≤
        2 * (‖B 0 * outBlock E o‖ * ‖B 1 * outBlock E o‖) := fun o => by
    have h1 := hXY (B 0 * outBlock E o) (B 1 * outBlock E o)
    have h2 := hXY (B 1 * outBlock E o) (B 0 * outBlock E o)
    linarith [traceNorm_add_le ((B 0 * outBlock E o) * (B 1 * outBlock E o)ᴴ)
      ((B 1 * outBlock E o) * (B 0 * outBlock E o)ᴴ)]
  refine (Finset.sum_le_sum fun o _ => hterm o).trans ?_
  rw [Fin.sum_univ_two]
  have hs := Real.sqrt_nonneg δ
  have e0 := mul_le_mul (hle1 0 0) hb10 (norm_nonneg _) zero_le_one
  have e1 := mul_le_mul hb01 (hle1 1 1) (norm_nonneg _) hs
  linarith

end NLQC.Core
