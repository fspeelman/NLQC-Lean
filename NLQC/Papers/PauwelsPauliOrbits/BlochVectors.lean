module

public import NLQC.Papers.PauwelsPauliOrbits.TwoQubit

@[expose] public section

/-!
# Pauwels et al.: local Bloch vectors of two-qubit tetrahedral bases
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math NLQC.Core NLQC Complex

/-! ### Local Pauli expectations on two qubits -/

/-- `⟨ψ|P|ψ⟩` (real part). -/
noncomputable def expect (P : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ)
    (ψ : (Fin 2 → ZMod 2) → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (P *ᵥ ψ)).re

/-- Pauli `X` on qubit `i`. -/
noncomputable def pauliX (i : Fin 2) : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  piWeyl 2 (Fin 2) (Pi.single i 1) 0

/-- Pauli `Y = i X Z` on qubit `i`. -/
noncomputable def pauliY (i : Fin 2) : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  I • piWeyl 2 (Fin 2) (Pi.single i 1) (Pi.single i 1)

/-- Pauli `Z` on qubit `i`. -/
noncomputable def pauliZ (i : Fin 2) : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  piWeyl 2 (Fin 2) 0 (Pi.single i 1)

/-- The Bloch vector of qubit `i` of the two-qubit vector `ψ`. -/
noncomputable def bloch (ψ : (Fin 2 → ZMod 2) → ℂ) (i : Fin 2) : Fin 3 → ℝ :=
  ![expect (pauliX i) ψ, expect (pauliY i) ψ, expect (pauliZ i) ψ]

theorem single_zero_two : (Pi.single 0 1 : Fin 2 → ZMod 2) = ![1, 0] := by
  funext i
  fin_cases i <;> rfl

theorem single_one_two : (Pi.single 1 1 : Fin 2 → ZMod 2) = ![0, 1] := by
  funext i
  fin_cases i <;> rfl

theorem sum_two_qubits (f : (Fin 2 → ZMod 2) → ℂ) :
    ∑ y, f y = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, zmod_two_sum]
  ring

theorem chi_one_two : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
  rw [stdAddChar_zmod_two]
  rfl

/-- **Bloch vector of qubit 1** in coordinates `ψ_{y₁y₂}`. -/
theorem bloch_zero (ψ : (Fin 2 → ZMod 2) → ℂ) :
    bloch ψ 0 = ![2 * (star (ψ ![0, 0]) * ψ ![1, 0] + star (ψ ![0, 1]) * ψ ![1, 1]).re,
      2 * (star (ψ ![0, 0]) * ψ ![1, 0] + star (ψ ![0, 1]) * ψ ![1, 1]).im,
      normSq (ψ ![0, 0]) + normSq (ψ ![0, 1]) - normSq (ψ ![1, 0]) - normSq (ψ ![1, 1])] := by
  simp only [bloch, expect, pauliX, pauliY, pauliZ, single_zero_two, dotProduct, Pi.star_apply,
    smul_mulVec, Pi.smul_apply, smul_eq_mul, piWeyl_mulVec_apply, sum_two_qubits]
  simp [Matrix.vecHead, Matrix.vecTail, chi_one_two]
  rw [show (0 : Fin 2 → ZMod 2) = ![0, 0] by funext i; fin_cases i <;> rfl]
  simp only [normSq_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- **Bloch vector of qubit 2** in coordinates `ψ_{y₁y₂}`. -/
theorem bloch_one (ψ : (Fin 2 → ZMod 2) → ℂ) :
    bloch ψ 1 = ![2 * (star (ψ ![0, 0]) * ψ ![0, 1] + star (ψ ![1, 0]) * ψ ![1, 1]).re,
      2 * (star (ψ ![0, 0]) * ψ ![0, 1] + star (ψ ![1, 0]) * ψ ![1, 1]).im,
      normSq (ψ ![0, 0]) - normSq (ψ ![0, 1]) + normSq (ψ ![1, 0]) - normSq (ψ ![1, 1])] := by
  simp only [bloch, expect, pauliX, pauliY, pauliZ, single_one_two, dotProduct, Pi.star_apply,
    smul_mulVec, Pi.smul_apply, smul_eq_mul, piWeyl_mulVec_apply, sum_two_qubits]
  simp [Matrix.vecHead, Matrix.vecTail, chi_one_two]
  rw [show (0 : Fin 2 → ZMod 2) = ![0, 0] by funext i; fin_cases i <;> rfl]
  simp only [normSq_apply]
  refine ⟨by ring, by ring, by ring⟩

/-! ### Equal-weight Bell superpositions -/

/-- **`eq:bell-superposition`**: the normal-form fiducial of the diagonal `e^{iα}`, where
`α ![z, x] = α_{z,x}`. -/
noncomputable def bellSup (α : (Fin 2 → ZMod 2) → ℝ) : (Fin 2 → ZMod 2) → ℂ :=
  fiducial 2 1 (fun h => Complex.exp (α h * I))

/-- `bellSup α = ½ ∑_{z,x} e^{iα_{z,x}} Φ_{z,x}` with the Bell basis `eigenvec 2 1`
(`eigenvec_two`). -/
theorem bellSup_eq_sum (α : (Fin 2 → ZMod 2) → ℝ) :
    bellSup α = (1 / 2 : ℂ) • ∑ h, Complex.exp (α h * I) • eigenvec 2 1 h := by
  rw [bellSup, fiducial_eq_sum, card_two_qubits, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- The paper's `r₊`. -/
noncomputable def rPlus (α : (Fin 2 → ZMod 2) → ℝ) : Fin 3 → ℝ :=
  ![Real.cos (α ![1, 0] - α ![0, 0]), Real.sin (α ![1, 0] - α ![0, 1]),
    Real.cos (α ![0, 1] - α ![0, 0])]

/-- The paper's `r₋`. -/
noncomputable def rMinus (α : (Fin 2 → ZMod 2) → ℝ) : Fin 3 → ℝ :=
  ![Real.cos (α ![1, 1] - α ![0, 1]), Real.sin (α ![1, 1] - α ![0, 0]),
    -Real.cos (α ![1, 1] - α ![1, 0])]

section components

variable (α : (Fin 2 → ZMod 2) → ℝ)

theorem rPlus_zero : rPlus α 0 = Real.cos (α ![1, 0] - α ![0, 0]) := rfl
theorem rPlus_one : rPlus α 1 = Real.sin (α ![1, 0] - α ![0, 1]) := rfl
theorem rPlus_two : rPlus α 2 = Real.cos (α ![0, 1] - α ![0, 0]) := rfl
theorem rMinus_zero : rMinus α 0 = Real.cos (α ![1, 1] - α ![0, 1]) := rfl
theorem rMinus_one : rMinus α 1 = Real.sin (α ![1, 1] - α ![0, 0]) := rfl
theorem rMinus_two : rMinus α 2 = -Real.cos (α ![1, 1] - α ![1, 0]) := rfl

end components

/-- The coordinates of `bellSup α`, with `c = (2√2)⁻¹` and `e_{z,x} = e^{iα_{z,x}}`. -/
theorem bellSup_values (α : (Fin 2 → ZMod 2) → ℝ) :
    bellSup α ![0, 0] = ((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
        (Complex.exp (α ![0, 0] * I) + Complex.exp (α ![0, 1] * I)) ∧
      bellSup α ![0, 1] = ((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
        (Complex.exp (α ![1, 0] * I) - Complex.exp (α ![1, 1] * I)) ∧
      bellSup α ![1, 0] = ((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
        (Complex.exp (α ![1, 0] * I) + Complex.exp (α ![1, 1] * I)) ∧
      bellSup α ![1, 1] = ((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
        (Complex.exp (α ![0, 0] * I) - Complex.exp (α ![0, 1] * I)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [bellSup, fiducial_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_self, sub_zero, show (0 : ZMod 2) - 1 = 1 from rfl,
    AddChar.map_zero_eq_one, chi_one_two, one_mul, neg_one_mul, ← sub_eq_add_neg]

theorem star_c_mul_c_mul (x y : ℂ) :
    star (((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * x) *
        (((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * y) = ((1 / 8 : ℝ) : ℂ) * (star x * y) := by
  have h2 := sqrt_two_ne_zero
  have hs := sqrt_two_mul_self
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
    show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofNat 2]
  push_cast
  field_simp
  linear_combination (-4 * (starRingEnd ℂ) x * y) * hs

theorem normSq_c_mul (x : ℂ) :
    normSq (((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * x) = 1 / 8 * normSq x := by
  rw [map_mul, map_inv₀, map_mul, normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- **The local Bloch vectors of a two-qubit tetrahedral basis**: for the fiducial
`eq:bell-superposition`, `r₁ = ½(r₊ + r₋)` and `r₂ = ½(r₊ - r₋)`. -/
theorem bloch_bellSup (α : (Fin 2 → ZMod 2) → ℝ) :
    bloch (bellSup α) 0 = (1 / 2 : ℝ) • (rPlus α + rMinus α) ∧
      bloch (bellSup α) 1 = (1 / 2 : ℝ) • (rPlus α - rMinus α) := by
  obtain ⟨h00, h01, h10, h11⟩ := bellSup_values α
  rw [bloch_zero, bloch_one, h00, h01, h10, h11]
  simp only [star_c_mul_c_mul, normSq_c_mul, ← mul_add, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, normSq_apply, rPlus, rMinus,
    Real.cos_sub, Real.sin_sub]
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp <;> ring

/-- `‖r₁‖ = ‖r₂‖`: both local tetrahedra have the same circumradius. -/
theorem norm_bloch_eq (α : (Fin 2 → ZMod 2) → ℝ) :
    ∑ i, bloch (bellSup α) 0 i ^ 2 = ∑ i, bloch (bellSup α) 1 i ^ 2 := by
  obtain ⟨h0, h1⟩ := bloch_bellSup α
  rw [h0, h1]
  simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    rPlus_zero, rPlus_one, rPlus_two, rMinus_zero, rMinus_one, rMinus_two, Real.cos_sub,
    Real.sin_sub]
  ring

/-- `x₁y₁z₁ + x₂y₂z₂ = 0`: both local tetrahedra have the same volume `8|xyz|/3`. -/
theorem bloch_volume (α : (Fin 2 → ZMod 2) → ℝ) :
    bloch (bellSup α) 0 0 * bloch (bellSup α) 0 1 * bloch (bellSup α) 0 2 +
      bloch (bellSup α) 1 0 * bloch (bellSup α) 1 1 * bloch (bellSup α) 1 2 = 0 := by
  obtain ⟨h0, h1⟩ := bloch_bellSup α
  rw [h0, h1]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    rPlus_zero, rPlus_one, rPlus_two, rMinus_zero, rMinus_one, rMinus_two]
  generalize α ![0, 0] = a0
  generalize α ![0, 1] = a1
  generalize α ![1, 0] = a2
  generalize α ![1, 1] = a3
  rw [show a2 - a1 = (a2 - a0) - (a1 - a0) by ring, show a3 - a1 = (a3 - a0) - (a1 - a0) by ring,
    show a3 - a2 = (a3 - a0) - (a2 - a0) by ring]
  generalize a2 - a0 = u
  generalize a1 - a0 = w
  generalize a3 - a0 = y
  have hu := Real.cos_sq_add_sin_sq u
  have hw := Real.cos_sq_add_sin_sq w
  have hy := Real.cos_sq_add_sin_sq y
  simp only [Real.cos_sub, Real.sin_sub]
  set cu := Real.cos u
  set su := Real.sin u
  set cw := Real.cos w
  set sw := Real.sin w
  set cy := Real.cos y
  set sy := Real.sin y
  linear_combination (1 / 4 * (cw * cy ^ 2 * sw - cw * sw + cy * sw ^ 2 * sy - cy * sy)) * hu +
    (1 / 4 * (-cu * cy ^ 2 * su + cu * su - cy * su ^ 2 * sy + cy * sy)) * hw +
    (1 / 4 * (cu * su * sw ^ 2 - cu * su - cw * su ^ 2 * sw + cw * sw)) * hy

/-- **`eq:equal-bloch`**: aligned Bloch vectors `r₁ = r₂` vanish. -/
theorem equal_bloch (α : (Fin 2 → ZMod 2) → ℝ) (h : bloch (bellSup α) 0 = bloch (bellSup α) 1) :
    bloch (bellSup α) 0 = 0 ∧ bloch (bellSup α) 1 = 0 := by
  obtain ⟨h0, h1⟩ := bloch_bellSup α
  rw [h0, h1] at h ⊢
  have hm : ∀ i, rMinus α i = 0 := by
    intro i
    have := congrFun h i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at this
    linarith
  have hB := hm 0
  have hA := hm 1
  have hC := hm 2
  rw [rMinus_zero] at hB
  rw [rMinus_one] at hA
  rw [rMinus_two, neg_eq_zero] at hC
  have hp : rPlus α = 0 := by
    funext i
    fin_cases i
    · change rPlus α 0 = 0
      rw [rPlus_zero,
        show α ![1, 0] - α ![0, 0] = (α ![1, 1] - α ![0, 0]) - (α ![1, 1] - α ![1, 0]) by ring,
        Real.cos_sub, hA, hC]
      ring
    · change rPlus α 1 = 0
      rw [rPlus_one,
        show α ![1, 0] - α ![0, 1] = (α ![1, 1] - α ![0, 1]) - (α ![1, 1] - α ![1, 0]) by ring,
        Real.sin_sub, hB, hC]
      ring
    · change rPlus α 2 = 0
      rw [rPlus_two,
        show α ![0, 1] - α ![0, 0] = (α ![1, 1] - α ![0, 0]) - (α ![1, 1] - α ![0, 1]) by ring,
        Real.cos_sub, hA, hB]
      ring
  have hm' : rMinus α = 0 := funext hm
  rw [hp, hm']
  simp

/-- **`eq:opposite-bloch`**: `r₁ = -r₂` iff `r₊ = 0`. -/
theorem opposite_bloch_iff (α : (Fin 2 → ZMod 2) → ℝ) :
    bloch (bellSup α) 0 = -bloch (bellSup α) 1 ↔ rPlus α = 0 := by
  obtain ⟨h0, h1⟩ := bloch_bellSup α
  rw [h0, h1]
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at this
    simp only [Pi.zero_apply]
    linarith
  · intro h
    rw [h]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul,
      Pi.zero_apply]
    ring

/-- **`eq:opposite-bloch`, regular tetrahedra**: if `r₊ = 0`, then `r₁ = -r₂ = ½ r₋` and the
three coordinates of `r₁` have equal absolute value, so `r₁` lies on a body diagonal of the
Bloch cube and the Pauli reflections of `r₁` (and of `r₂`) form regular tetrahedra. -/
theorem opposite_bloch_diagonal (α : (Fin 2 → ZMod 2) → ℝ) (h : rPlus α = 0) :
    bloch (bellSup α) 0 = (1 / 2 : ℝ) • rMinus α ∧
      bloch (bellSup α) 1 = -bloch (bellSup α) 0 ∧
      rMinus α 0 ^ 2 = rMinus α 1 ^ 2 ∧ rMinus α 2 ^ 2 = rMinus α 1 ^ 2 := by
  obtain ⟨h0, h1⟩ := bloch_bellSup α
  have hx : Real.cos (α ![1, 0] - α ![0, 0]) = 0 := by rw [← rPlus_zero, h]; rfl
  have hz : Real.cos (α ![0, 1] - α ![0, 0]) = 0 := by rw [← rPlus_two, h]; rfl
  have hsx := Real.sin_sq_add_cos_sq (α ![1, 0] - α ![0, 0])
  have hsz := Real.sin_sq_add_cos_sq (α ![0, 1] - α ![0, 0])
  rw [hx] at hsx
  rw [hz] at hsz
  refine ⟨by rw [h0, h, zero_add], by rw [h0, h1, h, zero_add, zero_sub, smul_neg], ?_, ?_⟩
  · rw [rMinus_zero, rMinus_one,
      show α ![1, 1] - α ![0, 1] = (α ![1, 1] - α ![0, 0]) - (α ![0, 1] - α ![0, 0]) by ring,
      Real.cos_sub, hz]
    linear_combination (Real.sin (α ![1, 1] - α ![0, 0]) ^ 2) * hsz
  · rw [rMinus_two, rMinus_one,
      show α ![1, 1] - α ![1, 0] = (α ![1, 1] - α ![0, 0]) - (α ![1, 0] - α ![0, 0]) by ring,
      Real.cos_sub, hx]
    linear_combination (Real.sin (α ![1, 1] - α ![0, 0]) ^ 2) * hsx

/-! ### The EJM family -/

/-- The EJM-family fiducial is the Bell superposition with phases
`α = (0, π/2, -π/2, θ + π/2)` (`eq:cyril-family-phases`). -/
theorem cyrilVec_eq_bellSup (θ : ℝ) :
    cyrilVec θ = bellSup (fun h => 2 * Real.pi * phiTheta θ h) := by
  rw [← fiducial_dTheta, bellSup]
  congr 1
  funext h
  rw [dTheta, expPhase_eq_exp]

/-- **The EJM family's local Bloch vectors**: `r₁ = -r₂ = (cos θ / 2)(1, 1, 1)`. -/
theorem bloch_cyrilVec (θ : ℝ) :
    bloch (cyrilVec θ) 0 = ![Real.cos θ / 2, Real.cos θ / 2, Real.cos θ / 2] ∧
      bloch (cyrilVec θ) 1 = ![-(Real.cos θ / 2), -(Real.cos θ / 2), -(Real.cos θ / 2)] := by
  obtain ⟨p0, p1, p2, p3⟩ := phiTheta_values θ
  rw [cyrilVec_eq_bellSup]
  obtain ⟨h0, h1⟩ := bloch_bellSup (fun h => 2 * Real.pi * phiTheta θ h)
  have e3 : 2 * Real.pi * tTheta θ = θ + Real.pi / 2 := by
    rw [tTheta]
    field_simp
    ring
  rw [h0, h1]
  refine ⟨?_, ?_⟩ <;> funext i <;> fin_cases i <;>
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, rPlus_zero, rPlus_one, rPlus_two, rMinus_zero, rMinus_one, rMinus_two,
    p0, p1, p2, p3, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    show 2 * Real.pi * -(1 / 4) - 2 * Real.pi * 0 = -(Real.pi / 2) by ring,
    show θ + Real.pi / 2 - 2 * Real.pi * (1 / 4) = θ by ring,
    show 2 * Real.pi * -(1 / 4) - 2 * Real.pi * (1 / 4) = -Real.pi by ring,
    show θ + Real.pi / 2 - 2 * Real.pi * 0 = θ + Real.pi / 2 by ring,
    show 2 * Real.pi * (1 / 4) - 2 * Real.pi * 0 = Real.pi / 2 by ring,
    show θ + Real.pi / 2 - 2 * Real.pi * -(1 / 4) = θ + Real.pi by ring,
    Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi, Real.sin_add_pi_div_two,
    Real.cos_add_pi, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] <;>
  ring

end NLQC.Papers.PauwelsPauliOrbits
