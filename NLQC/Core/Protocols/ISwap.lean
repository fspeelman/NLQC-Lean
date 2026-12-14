module

public import NLQC.Core.Protocols.EntropyRank
public import NLQC.Core.Unitaries.MagicBasis
public import NLQC.Core.Unitaries.TwoQubit

@[expose] public section

/-!
# iSWAP and DCNOT: exact LOSCC with two Bell pairs

Gate matrices as in Cleve–May (arXiv:2602.00255v4, appendix `sec:gates`), basis
`|a b⟩` with `A` first:

* `iSWAP |a b⟩ = i^{[a ≠ b]} |b a⟩` and `DCNOT |a b⟩ = |b, a + b⟩`;
* `iSWAP_eq_rotations`: `iSWAP = exp(iπ/4 X⊗X) exp(iπ/4 Y⊗Y)`, a product of two
  commuting rotations about product reflections with `sin²(π/4) = 1/2`;
* `hasExactLOSCC_iSWAP`: an exact LOSCC protocol with Schmidt rank `4`
  (`hasApproxLOSCCS_iSWAP`: resource entropy at most `2`);
* `DCNOT_eq_local_iSWAP`: `DCNOT = (I ⊗ H) iSWAP (M_A ⊗ diag(1, −i))` with
  local Cliffords, so DCNOT has the same protocol (`hasApproxLOSCCS_DCNOT`).

With `NLQC.Entropy.CleveMay.resourceEntropy_ge_iSWAP` this gives the sandwich
`1/2 − O(√ε) ≤ S ≤ 2` for both gates.
-/

namespace NLQC.Core

open Matrix NLQC Complex
open scoped Kronecker

/-- `iSWAP |a b⟩ = i^{[a ≠ b]} |b a⟩`. -/
def iSWAP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y => if x = (y.2, y.1) then (if y.1 = y.2 then 1 else I) else 0

/-- `DCNOT |a b⟩ = |b, a + b⟩`. -/
def DCNOT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y => if x = (y.2, y.1 + y.2) then 1 else 0

theorem cos_pi_div_four_eq : (Real.cos (Real.pi / 4) : ℂ) = invSqrtTwo := by
  rw [Real.cos_pi_div_four, invSqrtTwo]
  have h : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  rw [h]
  push_cast
  rfl

theorem sin_pi_div_four_eq : (Real.sin (Real.pi / 4) : ℂ) = invSqrtTwo := by
  rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, cos_pi_div_four_eq]

/-- `iSWAP = exp(iπ/4 X⊗X) exp(iπ/4 Y⊗Y)`. -/
theorem iSWAP_eq_rotations :
    involutionRotation pauliXX (Real.pi / 4) * involutionRotation pauliYY (Real.pi / 4) =
      iSWAP := by
  rw [involutionRotation_eq_cos_sin, involutionRotation_eq_cos_sin, cos_pi_div_four_eq,
    sin_pi_div_four_eq]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [iSWAP, pauliXX, pauliYY, pauliX, pauliY, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]
  all_goals
    first
    | ring1
    | linear_combination (1 - I ^ 2) * invSqrtTwo_sq - (1 / 2 : ℂ) * I_sq
    | linear_combination (I ^ 2 + 1) * invSqrtTwo_sq + (1 / 2 : ℂ) * I_sq
    | linear_combination 2 * I * invSqrtTwo_sq

theorem sin_pi_div_four_sq : Real.sin (Real.pi / 4) ^ 2 = ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- **iSWAP with two Bell pairs**: an exact LOSCC protocol whose resource has
Schmidt rank `4`. -/
theorem hasExactLOSCC_iSWAP : HasExactLOSCC iSWAP 4 := by
  set U₁ := involutionRotation pauliXX (Real.pi / 4)
  set U₂ := involutionRotation pauliYY (Real.pi / 4)
  set S := Submonoid.centralizer ({U₁, U₂} : Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
  have hmem : ∀ T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Commute T pauliXX →
      Commute T pauliYY → T ∈ S := fun T h1 h2 => by
    rw [Submonoid.mem_centralizer_iff]
    rintro _ (rfl | rfl)
    · exact (commute_involutionRotation_of_commute h1 _).eq.symm
    · exact (commute_involutionRotation_of_commute h2 _).eq.symm
  have hXY := commute_pauliXX_pauliYY
  have h₁ : HasByproductImpl S U₁ 2 := hasByproductImpl_rotation_pi_div_four
    pauliX_isHermitianInvolution pauliX_isHermitianInvolution (hmem _ (Commute.refl _) hXY)
  have h₂ : HasByproductImpl S U₂ 2 := hasByproductImpl_rotation_pi_div_four
    pauliY_isHermitianInvolution pauliY_isHermitianInvolution (hmem _ hXY.symm (Commute.refl _))
  have himpl := h₂.comp h₁ fun z hz => Submonoid.mem_centralizer_iff.mp hz U₂ (by simp) |>.symm
  have hU : U₂ * U₁ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
    mul_mem (cosSinRotation_mem_unitaryGroup_of pauliYY_isHermitianInvolution _)
      (cosSinRotation_mem_unitaryGroup_of pauliXX_isHermitianInvolution _)
  have h := himpl.toExact hU (one_mem _) (one_mem _)
  rwa [one_kronecker_one, Matrix.one_mul, ← (commute_involutionRotation hXY _ _).eq,
    iSWAP_eq_rotations] at h

/-- iSWAP: resource entropy at most `2`, exactly. -/
theorem hasApproxLOSCCS_iSWAP : HasApproxLOSCCS iSWAP 4 0 2 := by
  have h := hasExactLOSCC_iSWAP.toEntropy
  have h4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rwa [h4] at h

/-- The Hadamard gate. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => if i = 1 ∧ j = 1 then -invSqrtTwo else invSqrtTwo

/-- The local Clifford `(|0⟩⟨0| + |0⟩⟨1| − i|1⟩⟨0| + i|1⟩⟨1|)/√2`. -/
noncomputable def dcnotPre : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => if i = 0 then invSqrtTwo else if j = 0 then -(I * invSqrtTwo) else I * invSqrtTwo

/-- `diag(1, −i)`. -/
def phaseMinusI : Matrix (Fin 2) (Fin 2) ℂ := of fun i j => if i = j then (if i = 0 then 1 else -I) else 0

theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, Matrix.mul_apply, Fin.sum_univ_two, star_apply, conj_invSqrtTwo, invSqrtTwo_sq]
  norm_num

theorem dcnotPre_mem_unitaryGroup : dcnotPre ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dcnotPre, Matrix.mul_apply, Fin.sum_univ_two, star_apply, conj_invSqrtTwo]
  all_goals
    first
    | linear_combination (1 - I ^ 2) * invSqrtTwo_sq - (1 / 2 : ℂ) * I_sq
    | linear_combination (I ^ 2 + 1) * invSqrtTwo_sq + (1 / 2 : ℂ) * I_sq

theorem phaseMinusI_mem_unitaryGroup : phaseMinusI ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMinusI, Matrix.mul_apply, star_apply]

/-- `DCNOT = (I ⊗ H) iSWAP (M_A ⊗ diag(1, −i))`: DCNOT and iSWAP are locally
equivalent (Cartan coordinates `(π/4, π/4, 0)`). -/
theorem DCNOT_eq_local_iSWAP :
    DCNOT = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hadamardGate) * iSWAP * (dcnotPre ⊗ₖ phaseMinusI) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [DCNOT, iSWAP, hadamardGate, dcnotPre, phaseMinusI, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply]
  all_goals
    first
    | ring1
    | linear_combination (1 - I ^ 2) * invSqrtTwo_sq - (1 / 2 : ℂ) * I_sq
    | linear_combination (I ^ 2 + 1) * invSqrtTwo_sq + (1 / 2 : ℂ) * I_sq
    | linear_combination -(1 - I ^ 2) * invSqrtTwo_sq + (1 / 2 : ℂ) * I_sq
    | linear_combination -(I ^ 2 + 1) * invSqrtTwo_sq - (1 / 2 : ℂ) * I_sq
    | linear_combination 2 * invSqrtTwo_sq
    | linear_combination -2 * invSqrtTwo_sq
    | linear_combination 2 * I ^ 2 * invSqrtTwo_sq + I_sq

/-- DCNOT: resource entropy at most `2`, exactly (locally equivalent to iSWAP). -/
theorem hasApproxLOSCCS_DCNOT : HasApproxLOSCCS DCNOT 4 0 2 := by
  rw [DCNOT_eq_local_iSWAP]
  exact hasApproxLOSCCS_iSWAP.local_mul (one_mem _) hadamardGate_mem_unitaryGroup
    dcnotPre_mem_unitaryGroup phaseMinusI_mem_unitaryGroup

end NLQC.Core
