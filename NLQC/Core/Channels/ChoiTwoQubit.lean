module

public import NLQC.Core.Channels.ChoiEntropy
public import NLQC.Core.Protocols.ISwap

@[expose] public section

/-!
# Choi entropy of two-qubit gates

The Cartan core `U(a, b, c) = exp(i(a XX + b YY + c ZZ))` is `∑ₖ cₖ σₖ ⊗ σₖ`
with the Pauli family `σ = (I, X, Y, Z)` (`cartanCore_eq_sum`), so its Choi
entropy is the Shannon entropy of the weights `|cₖ|²` (`choiEntropy_cartanCore`):

* `p_I = cos²a cos²b cos²c + sin²a sin²b sin²c`,
* `p_X = sin²a cos²b cos²c + cos²a sin²b sin²c`,
* `p_Y = cos²a sin²b cos²c + sin²a cos²b sin²c`,
* `p_Z = cos²a cos²b sin²c + sin²a sin²b cos²c`.

By local invariance (`choiEntropy_local`) this is the Choi entropy of every
two-qubit gate with Cartan coordinates `(a, b, c)`. Examples: iSWAP and DCNOT
have Choi entropy `2` (`choiEntropy_iSWAP`, `choiEntropy_DCNOT`).
-/

namespace NLQC.Core

open Matrix NLQC Complex
open scoped Kronecker

/-- The Pauli family `(I, X, Y, Z)`. -/
def pauliFam : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, pauliX, pauliY, pauliZ]

theorem pauliFam_orth (k l : Fin 4) :
    ∑ i, ∑ j, star (pauliFam k i j) * pauliFam l i j =
      if k = l then (Fintype.card (Fin 2) : ℂ) else 0 := by
  fin_cases k <;> fin_cases l <;>
    simp [pauliFam, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num

/-- The Pauli coefficients of the Cartan core. -/
noncomputable def cartanCoeff (a b c : ℝ) : Fin 4 → ℂ :=
  ![(Real.cos a * Real.cos b * Real.cos c : ℝ) + (Real.sin a * Real.sin b * Real.sin c : ℝ) * I,
    (Real.cos a * Real.sin b * Real.sin c : ℝ) + (Real.sin a * Real.cos b * Real.cos c : ℝ) * I,
    (Real.sin a * Real.cos b * Real.sin c : ℝ) + (Real.cos a * Real.sin b * Real.cos c : ℝ) * I,
    (Real.sin a * Real.sin b * Real.cos c : ℝ) + (Real.cos a * Real.cos b * Real.sin c : ℝ) * I]

/-- The weights `|cₖ|²`. -/
noncomputable def cartanWeight (a b c : ℝ) : Fin 4 → ℝ :=
  ![Real.cos a ^ 2 * Real.cos b ^ 2 * Real.cos c ^ 2 + Real.sin a ^ 2 * Real.sin b ^ 2 * Real.sin c ^ 2,
    Real.sin a ^ 2 * Real.cos b ^ 2 * Real.cos c ^ 2 + Real.cos a ^ 2 * Real.sin b ^ 2 * Real.sin c ^ 2,
    Real.cos a ^ 2 * Real.sin b ^ 2 * Real.cos c ^ 2 + Real.sin a ^ 2 * Real.cos b ^ 2 * Real.sin c ^ 2,
    Real.cos a ^ 2 * Real.cos b ^ 2 * Real.sin c ^ 2 + Real.sin a ^ 2 * Real.sin b ^ 2 * Real.cos c ^ 2]

theorem normSq_cartanCoeff (a b c : ℝ) (k : Fin 4) :
    Complex.normSq (cartanCoeff a b c k) = cartanWeight a b c k := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cartanCoeff, cartanWeight, Fin.isValue,
      Matrix.cons_val, Complex.normSq_add_mul_I] <;>
    ring

theorem I_pow_three : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring

/-- **Pauli expansion of the Cartan core.** -/
theorem cartanCore_eq_sum (a b c : ℝ) :
    cartanCore a b c = ∑ k, cartanCoeff a b c k • (pauliFam k ⊗ₖ pauliFam k) := by
  rw [cartanCore, involutionRotation_eq_cos_sin, involutionRotation_eq_cos_sin,
    involutionRotation_eq_cos_sin]
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [cartanCoeff, pauliFam, pauliXX, pauliYY, pauliZZ, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.one_apply]
  all_goals
    first
    | (ring_nf; simp only [Complex.I_sq, I_pow_three]; ring1)

/-- **Choi entropy of the Cartan core**: the Shannon entropy of the Pauli weights. -/
theorem choiEntropy_cartanCore (a b c : ℝ) :
    choiEntropy (cartanCore a b c) =
      (∑ k, Real.negMulLog (cartanWeight a b c k)) / Real.log 2 := by
  rw [choiEntropy_of_decomp pauliFam pauliFam pauliFam_orth pauliFam_orth (cartanCoeff a b c)
    (cartanCore_eq_sum a b c)]
  simp only [normSq_cartanCoeff]

theorem cartanCore_iSWAP : cartanCore (Real.pi / 4) (Real.pi / 4) 0 = iSWAP := by
  rw [cartanCore, ← iSWAP_eq_rotations, involutionRotation_eq_cos_sin pauliZZ 0]
  simp

/-- **iSWAP has Choi entropy `2`.** -/
theorem choiEntropy_iSWAP : choiEntropy iSWAP = 2 := by
  rw [← cartanCore_iSWAP, choiEntropy_cartanCore]
  have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hs : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  simp only [cartanWeight, Fin.sum_univ_four, Matrix.cons_val, hc, hs, Real.cos_zero,
    Real.sin_zero]
  norm_num [Real.negMulLog]
  have hl : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hl]
  field_simp
  ring

/-- **DCNOT has Choi entropy `2`** (locally equivalent to iSWAP). -/
theorem choiEntropy_DCNOT : choiEntropy DCNOT = 2 := by
  rw [DCNOT_eq_local_iSWAP, choiEntropy_local _ (one_mem _) hadamardGate_mem_unitaryGroup
    dcnotPre_mem_unitaryGroup phaseMinusI_mem_unitaryGroup, choiEntropy_iSWAP]

end NLQC.Core
