module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Square roots, pseudo-inverses and support projectors of positive matrices

For a positive semidefinite complex matrix `σ`, the continuous functional calculus gives
`√σ`, the pseudo-inverse `σ⁺`, the inverse square root `√σ⁺` on the support and the support
projector `Π_σ`, with the expected algebra (`PsdFunctions`). The range lemma
`supp_mul_eq_of_mul_conjTranspose`: if `M M† = σ` then `Π_σ M = M`; with it, every `M` factors as
`M = √(M M†) V` with `V V† = Π ≤ 1` (`exists_polar`).
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem continuousOn_spectrum (A : Matrix n n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  A.finite_real_spectrum.continuousOn f

/-- `√σ`. -/
noncomputable def msqrt (σ : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.sqrt σ

/-- The pseudo-inverse `σ⁺` (inverse on the support, zero on the kernel). -/
noncomputable def pinv (σ : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => x⁻¹) σ

/-- The inverse square root on the support. -/
noncomputable def pinvSqrt (σ : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => (√x)⁻¹) σ

/-- The support projector `Π_σ`. -/
noncomputable def supp (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else 1) σ

section Algebra

variable {σ : Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
theorem selfAdjoint_of_psd (hσ : σ.PosSemidef) : IsSelfAdjoint σ := hσ.isHermitian

theorem spectrum_nonneg (hσ : σ.PosSemidef) {x : ℝ} (hx : x ∈ spectrum ℝ σ) : 0 ≤ x :=
  spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hσ) hx

theorem cfc_mul_cfc (f g : ℝ → ℝ) : cfc f σ * cfc g σ = cfc (fun x => f x * g x) σ :=
  (cfc_mul f g σ (continuousOn_spectrum σ f) (continuousOn_spectrum σ g)).symm

theorem cfc_id_eq (hσ : σ.PosSemidef) : cfc (fun x : ℝ => x) σ = σ :=
  cfc_id' ℝ σ (selfAdjoint_of_psd hσ)

theorem cfc_eq_self (hσ : σ.PosSemidef) {f : ℝ → ℝ} (hf : ∀ x ∈ spectrum ℝ σ, f x = x) :
    cfc f σ = σ := by
  rw [cfc_congr hf]
  exact cfc_id_eq hσ

theorem psd_cfc {f : ℝ → ℝ} (hf : ∀ x ∈ spectrum ℝ σ, 0 ≤ f x) : (cfc f σ).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg hf)

theorem msqrt_psd : (msqrt σ).PosSemidef := psd_cfc fun x _ => Real.sqrt_nonneg x

theorem msqrt_mul_self (hσ : σ.PosSemidef) : msqrt σ * msqrt σ = σ := by
  rw [msqrt, cfc_mul_cfc]
  exact cfc_eq_self hσ fun x hx => Real.mul_self_sqrt (spectrum_nonneg hσ hx)

theorem supp_psd : (supp σ).PosSemidef := psd_cfc fun x _ => by split_ifs <;> norm_num

theorem one_sub_supp_psd (hσ : σ.PosSemidef) : (1 - supp σ).PosSemidef := by
  have h : 1 - supp σ = cfc (fun x : ℝ => if x = 0 then 1 else 0) σ := by
    rw [supp, ← cfc_one ℝ σ (selfAdjoint_of_psd hσ), ← cfc_sub _ _ σ (continuousOn_spectrum σ _)
      (continuousOn_spectrum σ _)]
    refine cfc_congr fun x _ => ?_
    split_ifs <;> norm_num
  rw [h]
  exact psd_cfc fun x _ => by split_ifs <;> norm_num

theorem supp_mul_self (hσ : σ.PosSemidef) : supp σ * σ = σ := by
  calc supp σ * σ = supp σ * cfc (fun x : ℝ => x) σ := by rw [cfc_id_eq hσ]
    _ = σ := by
      rw [supp, cfc_mul_cfc]
      exact cfc_eq_self hσ fun x _ => by split_ifs with h <;> simp [h]

theorem mul_pinv (hσ : σ.PosSemidef) : σ * pinv σ = supp σ := by
  calc σ * pinv σ = cfc (fun x : ℝ => x) σ * pinv σ := by rw [cfc_id_eq hσ]
    _ = supp σ := by
      rw [pinv, cfc_mul_cfc, supp]
      refine cfc_congr fun x _ => ?_
      split_ifs with h
      · simp [h]
      · exact mul_inv_cancel₀ h

theorem pinv_mul_mul_pinv (hσ : σ.PosSemidef) : pinv σ * σ * pinv σ = pinv σ := by
  calc pinv σ * σ * pinv σ = pinv σ * cfc (fun x : ℝ => x) σ * pinv σ := by rw [cfc_id_eq hσ]
    _ = pinv σ := by
      rw [pinv, cfc_mul_cfc, cfc_mul_cfc]
      refine cfc_congr fun x _ => ?_
      by_cases h : x = 0
      · simp [h]
      · field_simp

theorem pinvSqrt_mul_mul_pinvSqrt (hσ : σ.PosSemidef) :
    pinvSqrt σ * σ * pinvSqrt σ = supp σ := by
  calc pinvSqrt σ * σ * pinvSqrt σ = pinvSqrt σ * cfc (fun x : ℝ => x) σ * pinvSqrt σ := by
        rw [cfc_id_eq hσ]
    _ = supp σ := by
      rw [pinvSqrt, cfc_mul_cfc, cfc_mul_cfc, supp]
      refine cfc_congr fun x hx => ?_
      have h0 := spectrum_nonneg hσ hx
      split_ifs with h
      · simp [h]
      · have hs : 0 < √x := Real.sqrt_pos.mpr (lt_of_le_of_ne h0 (Ne.symm h))
        field_simp
        rw [Real.sq_sqrt h0]

theorem msqrt_mul_pinvSqrt (hσ : σ.PosSemidef) : msqrt σ * pinvSqrt σ = supp σ := by
  rw [msqrt, pinvSqrt, cfc_mul_cfc, supp]
  refine cfc_congr fun x hx => ?_
  have h0 := spectrum_nonneg hσ hx
  split_ifs with h
  · simp [h]
  · have hs : 0 < √x := Real.sqrt_pos.mpr (lt_of_le_of_ne h0 (Ne.symm h))
    exact mul_inv_cancel₀ hs.ne'

theorem pinvSqrt_isHermitian : (pinvSqrt σ).IsHermitian :=
  (cfc_predicate (fun x : ℝ => (√x)⁻¹) σ : IsSelfAdjoint _)

theorem pinv_isHermitian : (pinv σ).IsHermitian :=
  (cfc_predicate (fun x : ℝ => x⁻¹) σ : IsSelfAdjoint _)

theorem supp_isHermitian : (supp σ).IsHermitian := supp_psd.isHermitian

/-- **Range lemma**: if `M M† = σ`, the support projector of `σ` fixes `M`. -/
theorem supp_mul_eq_of_mul_conjTranspose {k : Type*} [Fintype k] {M : Matrix n k ℂ}
    (h : M * Mᴴ = σ) : supp σ * M = M := by
  have hσ : σ.PosSemidef := h ▸ posSemidef_self_mul_conjTranspose M
  set D := (1 - supp σ) * M
  have hD : D * Dᴴ = 0 := by
    simp only [D, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      (supp_isHermitian (σ := σ)).eq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h, Matrix.sub_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (supp σ), supp_mul_self hσ, sub_self]
  have h0 : D = 0 := by
    have : (Dᴴ)ᴴ * Dᴴ = 0 := by rw [conjTranspose_conjTranspose]; exact hD
    simpa using Matrix.conjTranspose_mul_self_eq_zero.mp this
  simp only [D, Matrix.sub_mul, Matrix.one_mul] at h0
  exact (sub_eq_zero.mp h0).symm

/-- **Polar factor**: `M = √(M M†) V` with `V V† ≤ 1`. -/
theorem exists_polar {k : Type*} [Fintype k] (M : Matrix n k ℂ) :
    ∃ V : Matrix n k ℂ, M = msqrt (M * Mᴴ) * V ∧ (1 - V * Vᴴ).PosSemidef := by
  set σ := M * Mᴴ
  have hσ : σ.PosSemidef := posSemidef_self_mul_conjTranspose M
  refine ⟨pinvSqrt σ * M, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, msqrt_mul_pinvSqrt hσ, supp_mul_eq_of_mul_conjTranspose rfl]
  · have : pinvSqrt σ * M * (pinvSqrt σ * M)ᴴ = supp σ := by
      rw [conjTranspose_mul, (pinvSqrt_isHermitian (σ := σ)).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc M, ← Matrix.mul_assoc, pinvSqrt_mul_mul_pinvSqrt hσ]
    rw [this]
    exact one_sub_supp_psd hσ

end Algebra

end NLQC.Math
