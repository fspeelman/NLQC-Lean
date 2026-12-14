module

public import NLQC.Core.Unitaries.TwoQubitCore
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.LOSCCDefs

@[expose] public section

/-!
# Wakakuwa–Soeda–Murao: the single-shot protocol (P1) behind `E_3(U_θ) < 1`
-/

namespace NLQC.Papers.WakakuwaSoedaMurao

open Matrix Complex NLQC.Core
open scoped Kronecker

/-- `U_θ = cos(θ/2) I + i sin(θ/2) Z ⊗ Z` ([WSM], eq. (atarimae)). -/
noncomputable def wsmU (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 + (I * Real.sin (θ / 2)) • pauliZZ

/-- `Z^a`. -/
def wsmZPow (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := if a = 0 then 1 else pauliZ

/-- The resource amplitude `⟨ab|φ_α⟩`. -/
noncomputable def wsmPhi (α : ℝ) (a b : Fin 2) : ℂ :=
  if a = b then (if a = 0 then (Real.cos (α / 2) : ℂ) else I * Real.sin (α / 2)) else 0

/-- Bob's (unnormalized) measurement vectors: `χ` (`y = 0`) and `χ^⊥` (`y = 1`). -/
noncomputable def wsmChi (α θ : ℝ) (y b : Fin 2) : ℝ :=
  if y = 0 then
    (if b = 0 then Real.cos (θ / 2) / Real.cos (α / 2) else Real.sin (θ / 2) / Real.sin (α / 2))
  else
    (if b = 0 then Real.sin (θ / 2) / Real.sin (α / 2) else -(Real.cos (θ / 2) / Real.cos (α / 2)))

/-- **The branch `(x, y)` of (P1)**: `⟨χ_y|_b CZ_{bB} Z_b^x ⟨±_x|_a CZ_{aA} |φ_α⟩_{ab}`, with
the ancillas expanded in the computational basis (`CZ_{aA}` acts as `Z^a` on `A`, `CZ_{bB}`
as `Z^b` on `B`, `⟨±_x|a⟩ = (-1)^{xa}/√2`, `Z_b^x` contributes `(-1)^{xb}`). -/
noncomputable def wsmP1Branch (α θ : ℝ) (x y : Fin 2) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, (wsmPhi α a b * (((Real.sqrt 2)⁻¹ : ℝ) * (-1) ^ (x.val * a.val)) *
    (-1) ^ (x.val * b.val) * (wsmChi α θ y b : ℂ)) • (wsmZPow a ⊗ₖ wsmZPow b)

theorem wsmP1Branch_eq (α θ : ℝ) (x y : Fin 2) :
    wsmP1Branch α θ x y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (((Real.cos (α / 2) * wsmChi α θ y 0 : ℝ) : ℂ) • 1 +
        (I * (Real.sin (α / 2) * wsmChi α θ y 1 : ℝ)) • pauliZZ) := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [wsmP1Branch, Fin.sum_univ_two, wsmPhi, wsmZPow, pauliZZ, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  fin_cases x <;> fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [pauliZ] <;> ring

/-- **(P1) succeeds as printed**: outcome `χ` gives `U_θ/√2`, for both outcomes of Alice. -/
theorem wsmP1Branch_success {α θ : ℝ} (hc : Real.cos (α / 2) ≠ 0) (hs : Real.sin (α / 2) ≠ 0)
    (x : Fin 2) : wsmP1Branch α θ x 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • wsmU θ := by
  rw [wsmP1Branch_eq, wsmU]
  have h0 : Real.cos (α / 2) * wsmChi α θ 0 0 = Real.cos (θ / 2) := by
    simp only [wsmChi, ite_true]; field_simp
  have h1 : Real.sin (α / 2) * wsmChi α θ 0 1 = Real.sin (θ / 2) := by
    simp only [wsmChi, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    field_simp
  rw [h0, h1]

theorem wsmU_eq_involutionRotation (θ : ℝ) : wsmU θ = involutionRotation pauliZZ (θ / 2) := by
  rw [wsmU, involutionRotation_eq_cos_sin]

/-- `U_θ U_φ = U_{θ+φ}`; in particular the corrected (P2) target: `U_{θ+θ'} U_{−θ'} = U_θ`. -/
theorem wsmU_mul (θ φ : ℝ) : wsmU θ * wsmU φ = wsmU (θ + φ) := by
  rw [wsmU_eq_involutionRotation, wsmU_eq_involutionRotation, wsmU_eq_involutionRotation,
    involutionRotation_mul pauliZZ_isHermitianInvolution.mul_self]
  ring_nf

section Failure

variable {α θ : ℝ}

/-- The coefficients of the failure branch: `a = cos(α/2) sin(θ/2)/sin(α/2)`,
`b = sin(α/2) cos(θ/2)/cos(α/2)`. -/
noncomputable def wsmFailA (α θ : ℝ) : ℝ := Real.cos (α / 2) * Real.sin (θ / 2) / Real.sin (α / 2)

/-- . -/
noncomputable def wsmFailB (α θ : ℝ) : ℝ := Real.sin (α / 2) * Real.cos (θ / 2) / Real.cos (α / 2)

/-- `θ'` with `tan(θ'/2) = b/a = tan²(α/2) / tan(θ/2)`. -/
noncomputable def wsmThetaPrime (α θ : ℝ) : ℝ := 2 * Real.arctan (wsmFailB α θ / wsmFailA α θ)

theorem half_angle_pos {x : ℝ} (h0 : 0 < x) (hπ : x < Real.pi) :
    0 < Real.cos (x / 2) ∧ 0 < Real.sin (x / 2) :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩,
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

theorem wsmFail_pos (hα : 0 < α ∧ α < Real.pi) (hθ : 0 < θ ∧ θ < Real.pi) :
    0 < wsmFailA α θ ∧ 0 < wsmFailB α θ := by
  obtain ⟨hcα, hsα⟩ := half_angle_pos hα.1 hα.2
  obtain ⟨hcθ, hsθ⟩ := half_angle_pos hθ.1 hθ.2
  exact ⟨div_pos (mul_pos hcα hsθ) hsα, div_pos (mul_pos hsα hcθ) hcα⟩

theorem wsmP1Branch_failure_eq (hα : 0 < α ∧ α < Real.pi) (x : Fin 2) :
    wsmP1Branch α θ x 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      ((wsmFailA α θ : ℂ) • 1 - (I * wsmFailB α θ) • pauliZZ) := by
  obtain ⟨hcα, hsα⟩ := half_angle_pos hα.1 hα.2
  rw [wsmP1Branch_eq]
  have h0 : Real.cos (α / 2) * wsmChi α θ 1 0 = wsmFailA α θ := by
    simp only [wsmChi, wsmFailA, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, ite_true]
    ring
  have h1 : Real.sin (α / 2) * wsmChi α θ 1 1 = -wsmFailB α θ := by
    simp only [wsmChi, wsmFailB, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    ring
  rw [h0, h1]
  push_cast
  rw [mul_neg, neg_smul, sub_eq_add_neg]

/-- `tan(θ'/2) = tan²(α/2) / tan(θ/2)`, as in [WSM]. -/
theorem tan_wsmThetaPrime (hα : 0 < α ∧ α < Real.pi) (hθ : 0 < θ ∧ θ < Real.pi) :
    Real.tan (wsmThetaPrime α θ / 2) = Real.tan (α / 2) ^ 2 / Real.tan (θ / 2) := by
  obtain ⟨hcα, hsα⟩ := half_angle_pos hα.1 hα.2
  obtain ⟨hcθ, hsθ⟩ := half_angle_pos hθ.1 hθ.2
  rw [wsmThetaPrime, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan, wsmFailA, wsmFailB,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp

theorem sqrt_mul_cos_arctan_div {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (Real.arctan (b / a)) = a ∧
      Real.sqrt (a ^ 2 + b ^ 2) * Real.sin (Real.arctan (b / a)) = b := by
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) = a * Real.sqrt (1 + (b / a) ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) by rw [div_pow]; field_simp,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hpos : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.cos_arctan, Real.sin_arctan, hsq]
  constructor <;> field_simp

theorem pauliZZ_apply_zero_zero : pauliZZ (0, 0) (0, 0) = 1 := by simp [pauliZZ, pauliZ]

theorem pauliZZ_apply_zero_one : pauliZZ (0, 1) (0, 1) = -1 := by simp [pauliZZ, pauliZ]

/-- **The failure branch is `λ U_{−θ'}/√2`** with `λ = √(a² + b²) > 0`. -/
theorem wsmP1Branch_failure (hα : 0 < α ∧ α < Real.pi) (hθ : 0 < θ ∧ θ < Real.pi) (x : Fin 2) :
    wsmP1Branch α θ x 1 = (((Real.sqrt 2)⁻¹ * Real.sqrt (wsmFailA α θ ^ 2 + wsmFailB α θ ^ 2) :
      ℝ) : ℂ) • wsmU (-wsmThetaPrime α θ) := by
  obtain ⟨ha, -⟩ := wsmFail_pos hα hθ
  obtain ⟨hc, hs⟩ := sqrt_mul_cos_arctan_div (b := wsmFailB α θ) ha
  have hc' : (wsmFailA α θ : ℂ) = ((Real.sqrt (wsmFailA α θ ^ 2 + wsmFailB α θ ^ 2) *
      Real.cos (Real.arctan (wsmFailB α θ / wsmFailA α θ)) : ℝ) : ℂ) := by rw [hc]
  have hs' : (wsmFailB α θ : ℂ) = ((Real.sqrt (wsmFailA α θ ^ 2 + wsmFailB α θ ^ 2) *
      Real.sin (Real.arctan (wsmFailB α θ / wsmFailA α θ)) : ℝ) : ℂ) := by rw [hs]
  rw [wsmP1Branch_failure_eq hα, wsmU, neg_div, Real.cos_neg, Real.sin_neg, wsmThetaPrime,
    mul_div_cancel_left₀ _ two_ne_zero, hc', hs']
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

/-- **Erratum in [WSM]**: the failure branch of (P1) is not proportional to `U_{θ'}` (as
printed, tex lines 368–373 and 252) but to `U_{−θ'}` (`wsmP1Branch_failure`). -/
theorem wsmP1Branch_failure_ne (hα : 0 < α ∧ α < Real.pi) (hθ : 0 < θ ∧ θ < Real.pi)
    (x : Fin 2) (μ : ℂ) : wsmP1Branch α θ x 1 ≠ μ • wsmU (wsmThetaPrime α θ) := by
  obtain ⟨ha, hb⟩ := wsmFail_pos hα hθ
  have hc' : 0 < Real.cos (wsmThetaPrime α θ / 2) := by
    rw [wsmThetaPrime, mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.cos_arctan_pos _
  have hs' : 0 < Real.sin (wsmThetaPrime α θ / 2) := by
    rw [wsmThetaPrime, mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.sin_arctan_pos.mpr (div_pos hb ha)
  intro h
  rw [wsmP1Branch_failure_eq hα] at h
  have e1 := congrFun (congrFun h (0, 0)) (0, 0)
  have e2 := congrFun (congrFun h (0, 1)) (0, 1)
  simp only [wsmU, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
    pauliZZ_apply_zero_zero, pauliZZ_apply_zero_one, smul_eq_mul] at e1 e2
  set a := wsmFailA α θ
  set b := wsmFailB α θ
  set c' := Real.cos (wsmThetaPrime α θ / 2)
  set s' := Real.sin (wsmThetaPrime α θ / 2)
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hr : r ≠ 0 := by simp [r]
  have key : r * ((a - I * b) * (c' - I * s')) = r * ((a + I * b) * (c' + I * s')) := by
    linear_combination (c' - I * s') * e1 - (c' + I * s') * e2
  have key' := congrArg Complex.im (mul_left_cancel₀ hr key)
  simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im] at key'
  nlinarith [mul_pos ha hs', mul_pos hb hc']

end Failure

/-- **(P1)'s success probability** ([WSM], tex line 364):
`1/⟨χ|χ⟩ = sin²α / (2(1 − cos θ cos α))`. -/
theorem wsmP1_success_prob {α θ : ℝ} (hα : 0 < α ∧ α < Real.pi) :
    1 / ((Real.cos (θ / 2) / Real.cos (α / 2)) ^ 2 + (Real.sin (θ / 2) / Real.sin (α / 2)) ^ 2) =
      Real.sin α ^ 2 / (2 * (1 - Real.cos θ * Real.cos α)) := by
  obtain ⟨hcα, hsα⟩ := half_angle_pos hα.1 hα.2
  have hpα := Real.sin_sq_add_cos_sq (α / 2)
  have hpθ := Real.sin_sq_add_cos_sq (θ / 2)
  have hα2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hcα2 : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul]
    simp only [show 2 * (α / 2) / 2 = α / 2 by ring]
    linarith
  have hcθ2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    simp only [show 2 * (θ / 2) / 2 = θ / 2 by ring]
    linarith
  have hlt : |Real.cos α| < 1 := by
    rw [abs_lt, hcα2]
    constructor <;> nlinarith [mul_pos hcα hcα, mul_pos hsα hsα]
  have hden : 0 < 1 - Real.cos θ * Real.cos α := by
    have h1 : Real.cos θ * Real.cos α ≤ |Real.cos θ| * |Real.cos α| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |Real.cos θ| * |Real.cos α| ≤ |Real.cos α| :=
      mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith
  rw [hα2]
  field_simp
  rw [hcθ2, hcα2]
  have hD : 0 < Real.cos (θ / 2) ^ 2 * Real.sin (α / 2) ^ 2 +
      Real.cos (α / 2) ^ 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := mul_pos (pow_pos hsα 2) (pow_pos hcα 2)
    nlinarith [sq_nonneg (Real.cos (θ / 2)), sq_nonneg (Real.sin (θ / 2)),
      mul_nonneg (sq_nonneg (Real.cos (θ / 2))) (sq_nonneg (Real.sin (α / 2))),
      mul_nonneg (sq_nonneg (Real.sin (θ / 2))) (sq_nonneg (Real.cos (α / 2))),
      sq_nonneg (Real.sin (α / 2) ^ 2 - Real.cos (α / 2) ^ 2)]
  rw [div_eq_iff hD.ne']
  linear_combination (-(Real.sin (α / 2) ^ 2 + Real.cos (α / 2) ^ 2)) * hpθ - hpα

end NLQC.Papers.WakakuwaSoedaMurao
