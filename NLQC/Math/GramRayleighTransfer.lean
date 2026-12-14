module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Rayleigh quotients of `RRᵀ` and `RᵀR`

For a real matrix `R` and a unit vector `v`, the vector `w = Rᵀv/‖Rᵀv‖` (`gramTransferVec`; a
fixed unit vector `e_{n₀}` when `Rᵀv = 0`) is a unit vector (`gramTransferVec_dotProduct_self`)
with

`vᵀ (RRᵀ) v ≤ wᵀ (RᵀR) w`  (`dotProduct_mul_transpose_mulVec_le_gramTransferVec`),

by Cauchy–Schwarz: `‖Rᵀv‖² = ⟨v, RRᵀv⟩ ≤ ‖RRᵀv‖`, so `‖RRᵀv‖²/‖Rᵀv‖² ≥ ‖Rᵀv‖²`. It is
nonnegative when `R` and `v` are (`gramTransferVec_nonneg`). This is the elementary transfer of
Yoshida–Koizumi–Studziński–Quintino–Murao (arXiv:2408.11902v3, Appendix D, Eq.
`untiary_estimation_to_PBT`), with the zero case handled; applied to `Rᵀ` it gives the reverse
transfer (Eq. `PBT_to_untiary_estimation`).
-/

namespace NLQC.Math

open Matrix Finset

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `vᵀ (RRᵀ) v = ‖Rᵀv‖²`. -/
theorem dotProduct_mul_transpose_mulVec (R : Matrix m n ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((R * Rᵀ) *ᵥ v) = (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- `wᵀ (RᵀR) w = ‖Rw‖²`. -/
theorem dotProduct_transpose_mul_mulVec (R : Matrix m n ℝ) (w : n → ℝ) :
    w ⬝ᵥ ((Rᵀ * R) *ᵥ w) = (R *ᵥ w) ⬝ᵥ (R *ᵥ w) := by
  simpa using dotProduct_mul_transpose_mulVec Rᵀ w

theorem dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Cauchy–Schwarz for real dot products: `(v ⬝ u)² ≤ (v ⬝ v)(u ⬝ u)`. -/
theorem sq_dotProduct_le {ι : Type*} [Fintype ι] (v u : ι → ℝ) :
    (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
  simp only [dotProduct, ← pow_two] at h ⊢
  exact h

/-- The transferred vector `Rᵀv/‖Rᵀv‖`, or `e_{n₀}` if `Rᵀv = 0`. -/
noncomputable def gramTransferVec [DecidableEq n] (R : Matrix m n ℝ) (v : m → ℝ) (n₀ : n) :
    n → ℝ :=
  if Rᵀ *ᵥ v = 0 then Pi.single n₀ 1 else (√((Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v)))⁻¹ • (Rᵀ *ᵥ v)

theorem gramTransferVec_dotProduct_self [DecidableEq n] (R : Matrix m n ℝ) (v : m → ℝ)
    (n₀ : n) : gramTransferVec R v n₀ ⬝ᵥ gramTransferVec R v n₀ = 1 := by
  unfold gramTransferVec
  by_cases hu : Rᵀ *ᵥ v = 0
  · simp only [hu, ↓reduceIte]
    simp [dotProduct, Pi.single_apply]
  · simp only [hu, ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hpos : 0 < (Rᵀ *ᵥ v) ⬝ᵥ (Rᵀ *ᵥ v) := by
      rcases (dotProduct_self_nonneg' (Rᵀ *ᵥ v)).lt_or_eq with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **Rayleigh transfer**: `vᵀ (RRᵀ) v ≤ wᵀ (RᵀR) w` for the transferred unit vector `w`. -/
theorem dotProduct_mul_transpose_mulVec_le_gramTransferVec [DecidableEq n] (R : Matrix m n ℝ)
    {v : m → ℝ} (hv : v ⬝ᵥ v = 1) (n₀ : n) :
    v ⬝ᵥ ((R * Rᵀ) *ᵥ v) ≤
      gramTransferVec R v n₀ ⬝ᵥ ((Rᵀ * R) *ᵥ gramTransferVec R v n₀) := by
  rw [dotProduct_mul_transpose_mulVec, dotProduct_transpose_mul_mulVec]
  unfold gramTransferVec
  by_cases hu : Rᵀ *ᵥ v = 0
  · simp only [hu, ↓reduceIte, dotProduct_zero]
    exact dotProduct_self_nonneg' _
  · simp only [hu, ↓reduceIte, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    set u := Rᵀ *ᵥ v
    set c := u ⬝ᵥ u
    have hpos : 0 < c := by
      rcases (dotProduct_self_nonneg' u).lt_or_eq with h | h
      · exact h
      · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu
    -- `c = v ⬝ (R u)` and Cauchy–Schwarz
    have hc : c = v ⬝ᵥ (R *ᵥ u) := by
      simp only [c, u]
      rw [dotProduct_mulVec v R, mulVec_transpose]
    have hcs := sq_dotProduct_le v (R *ᵥ u)
    rw [hv, one_mul, ← hc] at hcs
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le]
    rw [le_inv_mul_iff₀ hpos]
    nlinarith

/-- The transferred vector is nonnegative when `R` and `v` are. -/
theorem gramTransferVec_nonneg [DecidableEq n] {R : Matrix m n ℝ} {v : m → ℝ}
    (hR : ∀ i j, 0 ≤ R i j) (hv : ∀ i, 0 ≤ v i) (n₀ : n) (j : n) :
    0 ≤ gramTransferVec R v n₀ j := by
  unfold gramTransferVec
  by_cases hu : Rᵀ *ᵥ v = 0
  · simp only [hu, ↓reduceIte, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [hu, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hR i j) (hv i)

/-- **Transfer from `RRᵀ` to `RᵀR`**: every unit (nonnegative) vector `v` gives a unit
(nonnegative) vector `w` with `vᵀ (RRᵀ) v ≤ wᵀ (RᵀR) w`. -/
theorem exists_dotProduct_transpose_mul_mulVec_ge [Nonempty n] (R : Matrix m n ℝ)
    {v : m → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ w : n → ℝ, w ⬝ᵥ w = 1 ∧ v ⬝ᵥ ((R * Rᵀ) *ᵥ v) ≤ w ⬝ᵥ ((Rᵀ * R) *ᵥ w) ∧
      ((∀ i j, 0 ≤ R i j) → (∀ i, 0 ≤ v i) → ∀ j, 0 ≤ w j) := by
  classical
  obtain ⟨n₀⟩ := ‹Nonempty n›
  exact ⟨gramTransferVec R v n₀, gramTransferVec_dotProduct_self R v n₀,
    dotProduct_mul_transpose_mulVec_le_gramTransferVec R hv n₀,
    fun hR hv' j => gramTransferVec_nonneg hR hv' n₀ j⟩

end NLQC.Math
