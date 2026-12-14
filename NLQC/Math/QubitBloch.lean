module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Qubit matrices in Bloch form

`blochMatrix k n = k · 1 + n₀ X + n₁ Y + n₂ Z` for `k ∈ ℝ`, `n ∈ ℝ³` (Pauli matrices
`X, Y, Z`), written out as the Hermitian `2 × 2` matrix
`[[k + n₂, n₀ - i n₁], [n₀ + i n₁, k - n₂]]`.

* `posSemidef_blochMatrix`: `k · 1 + n · σ ≥ 0` whenever `|n| ≤ k` (the quadratic form is
  `k ‖x‖² + n · w(x)` with `|w(x)| = ‖x‖²`, the Bloch vector of `x`, and Cauchy–Schwarz).
* Algebra: `blochMatrix_add`, `smul_one_sub_blochMatrix`, `blochMatrix_one`; traces
  `trace_blochMatrix = 2k`, `re_trace_blochMatrix_mul = 2(k k' + n · n')`.
* `blochEffect r = (1 + r · σ)/2`: an effect for `|r| ≤ 1` (`posSemidef_blochEffect`,
  `one_sub_blochEffect`), the projector onto the pure state with Bloch vector `r` for `|r| = 1`;
  `Re Tr(blochEffect r · blochEffect s) = (1 + r · s)/2` (`re_trace_blochEffect_mul`).
* **Two-effect Loewner bound** (`posSemidef_smul_one_sub_blochEffect_add`):
  `blochEffect r + blochEffect s ≤ (1 + c) · 1` whenever `|r + s|² ≤ 4c²`, `c ≥ 0`; for unit
  Bloch vectors `|r + s|² = 2 + 2 r · s`, i.e. `c` is the amplitude overlap `√((1 + r · s)/2)`.
-/

namespace NLQC.Math

open Matrix Complex
open scoped ComplexOrder

/-- The squared Euclidean norm of a Bloch vector. -/
def blochNormSq (n : Fin 3 → ℝ) : ℝ := n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2

/-- The Euclidean inner product of Bloch vectors. -/
def blochDot (n n' : Fin 3 → ℝ) : ℝ := n 0 * n' 0 + n 1 * n' 1 + n 2 * n' 2

/-- **`k · 1 + n · σ`** as an explicit `2 × 2` matrix. -/
noncomputable def blochMatrix (k : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(k : ℂ) + n 2, (n 0 : ℂ) - n 1 * I; (n 0 : ℂ) + n 1 * I, (k : ℂ) - n 2]

theorem isHermitian_blochMatrix (k : ℝ) (n : Fin 3 → ℝ) : (blochMatrix k n).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochMatrix, conjTranspose_apply, Complex.ext_iff]

/-- **Positivity**: `k · 1 + n · σ ≥ 0` if `k ≥ 0` and `|n|² ≤ k²`. -/
theorem posSemidef_blochMatrix {k : ℝ} {n : Fin 3 → ℝ} (hk : 0 ≤ k)
    (hn : blochNormSq n ≤ k ^ 2) : (blochMatrix k n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_blochMatrix k n) fun x => ?_
  set a := (x 0).re
  set b := (x 0).im
  set c := (x 1).re
  set d := (x 1).im
  have hre : (star x ⬝ᵥ (blochMatrix k n *ᵥ x)).re =
      k * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) +
        (n 0 * (2 * (a * c + b * d)) + n 1 * (2 * (a * d - b * c)) +
          n 2 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) := by
    simp only [blochMatrix, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.sub_im]
    ring
  have him : (star x ⬝ᵥ (blochMatrix k n *ᵥ x)).im = 0 := by
    simp only [blochMatrix, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.sub_im]
    ring
  rw [Complex.nonneg_iff, hre, him]
  refine ⟨?_, rfl⟩
  set N := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  set w0 := 2 * (a * c + b * d)
  set w1 := 2 * (a * d - b * c)
  set w2 := a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
  set t := n 0 * w0 + n 1 * w1 + n 2 * w2
  have hw : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = N ^ 2 := by
    simp only [w0, w1, w2, N]
    ring
  have hN : 0 ≤ N := by positivity
  have hlag : t ^ 2 + ((n 0 * w1 - n 1 * w0) ^ 2 + (n 0 * w2 - n 2 * w0) ^ 2 +
      (n 1 * w2 - n 2 * w1) ^ 2) = blochNormSq n * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) := by
    simp only [t, blochNormSq]
    ring
  have ht : t ^ 2 ≤ (k * N) ^ 2 := by
    have h1 : blochNormSq n * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) ≤ k ^ 2 * N ^ 2 := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right hn (sq_nonneg N)
    nlinarith [sq_nonneg (n 0 * w1 - n 1 * w0), sq_nonneg (n 0 * w2 - n 2 * w0),
      sq_nonneg (n 1 * w2 - n 2 * w1)]
  have hkN : 0 ≤ k * N := mul_nonneg hk hN
  by_contra hneg
  rw [not_le] at hneg
  have hpos : 0 < k * N - t := by linarith
  nlinarith [mul_pos (neg_pos.mpr hneg) hpos]

theorem blochMatrix_add (k k' : ℝ) (n n' : Fin 3 → ℝ) :
    blochMatrix k n + blochMatrix k' n' = blochMatrix (k + k') (n + n') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix] <;> ring

theorem blochMatrix_one : blochMatrix 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix]

theorem smul_one_sub_blochMatrix (c k : ℝ) (n : Fin 3 → ℝ) :
    (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - blochMatrix k n = blochMatrix (c - k) (-n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix] <;> ring

theorem trace_blochMatrix (k : ℝ) (n : Fin 3 → ℝ) : trace (blochMatrix k n) = 2 * k := by
  simp [blochMatrix, trace, Fin.sum_univ_two]
  ring

theorem re_trace_blochMatrix_mul (k k' : ℝ) (n n' : Fin 3 → ℝ) :
    (trace (blochMatrix k n * blochMatrix k' n')).re = 2 * (k * k' + blochDot n n') := by
  simp [blochMatrix, trace, Fin.sum_univ_two, blochDot]
  ring

/-- **The qubit effect `(1 + r · σ)/2`.** -/
noncomputable def blochEffect (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochMatrix (1 / 2) ((1 / 2 : ℝ) • r)

theorem posSemidef_blochEffect {r : Fin 3 → ℝ} (hr : blochNormSq r ≤ 1) :
    (blochEffect r).PosSemidef := by
  refine posSemidef_blochMatrix (by norm_num) ?_
  simp only [blochNormSq, Pi.smul_apply, smul_eq_mul] at hr ⊢
  nlinarith

theorem one_sub_blochEffect (r : Fin 3 → ℝ) : 1 - blochEffect r = blochEffect (-r) := by
  have h := smul_one_sub_blochMatrix 1 (1 / 2) ((1 / 2 : ℝ) • r)
  rw [Complex.ofReal_one, one_smul] at h
  rw [blochEffect, h, blochEffect, smul_neg]
  norm_num

theorem trace_blochEffect (r : Fin 3 → ℝ) : trace (blochEffect r) = 1 := by
  rw [blochEffect, trace_blochMatrix]
  norm_num

theorem re_trace_blochEffect_mul (r s : Fin 3 → ℝ) :
    (trace (blochEffect r * blochEffect s)).re = (1 + blochDot r s) / 2 := by
  rw [blochEffect, blochEffect, re_trace_blochMatrix_mul]
  simp only [blochDot, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Two qubit effects**: `blochEffect r + blochEffect s ≤ (1 + c) · 1` if `|r + s|² ≤ 4c²`. -/
theorem posSemidef_smul_one_sub_blochEffect_add {r s : Fin 3 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : blochNormSq (r + s) ≤ 4 * c ^ 2) :
    (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (blochEffect r + blochEffect s)).PosSemidef := by
  rw [blochEffect, blochEffect, blochMatrix_add, smul_one_sub_blochMatrix]
  refine posSemidef_blochMatrix (by linarith) ?_
  simp only [blochNormSq, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  nlinarith

theorem blochNormSq_add (u v : Fin 3 → ℝ) :
    blochNormSq (u + v) = blochNormSq u + blochNormSq v + 2 * blochDot u v := by
  simp only [blochNormSq, blochDot, Pi.add_apply]
  ring

theorem blochNormSq_neg (u : Fin 3 → ℝ) : blochNormSq (-u) = blochNormSq u := by
  simp only [blochNormSq, Pi.neg_apply]
  ring

theorem blochDot_neg_left (u v : Fin 3 → ℝ) : blochDot (-u) v = -blochDot u v := by
  simp only [blochDot, Pi.neg_apply]
  ring

theorem blochDot_neg_right (u v : Fin 3 → ℝ) : blochDot u (-v) = -blochDot u v := by
  simp only [blochDot, Pi.neg_apply]
  ring

theorem blochDot_self (u : Fin 3 → ℝ) : blochDot u u = blochNormSq u := by
  simp only [blochDot, blochNormSq]
  ring

/-- **Unit Bloch vectors**: `blochEffect (± r) + blochEffect (± s) ≤ (1 + c) · 1` whenever
`1 + |r · s| ≤ 2c²` (`c` the largest amplitude overlap of the two bases). -/
theorem posSemidef_smul_one_sub_blochEffect_add_of_dot {r s : Fin 3 → ℝ} (hr : blochNormSq r = 1)
    (hs : blochNormSq s = 1) {c : ℝ} (hc : 0 ≤ c) (h : 1 + |blochDot r s| ≤ 2 * c ^ 2)
    (ε ε' : ℝ) (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) :
    (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (blochEffect (ε • r) + blochEffect (ε' • s))).PosSemidef := by
  refine posSemidef_smul_one_sub_blochEffect_add hc ?_
  have h1 : blochNormSq (ε • r + ε' • s) = ε ^ 2 * blochNormSq r + ε' ^ 2 * blochNormSq s +
      2 * (ε * ε') * blochDot r s := by
    simp only [blochNormSq, blochDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : (ε * ε') * blochDot r s ≤ |blochDot r s| := by
    have : |ε * ε'| = 1 := by
      rw [abs_mul]
      have h3 : |ε| = 1 := by
        have := sq_abs ε
        nlinarith [abs_nonneg ε]
      have h4 : |ε'| = 1 := by
        have := sq_abs ε'
        nlinarith [abs_nonneg ε']
      rw [h3, h4, one_mul]
    calc (ε * ε') * blochDot r s ≤ |(ε * ε') * blochDot r s| := le_abs_self _
      _ = |blochDot r s| := by rw [abs_mul, this, one_mul]
  rw [h1, hr, hs, hε, hε']
  nlinarith

end NLQC.Math
