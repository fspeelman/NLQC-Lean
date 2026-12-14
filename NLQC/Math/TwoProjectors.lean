module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import NLQC.Math.Spectrum
public import NLQC.Math.KyFan

@[expose] public section

/-!
# The sum of two rank-one projectors

For unit vectors `u, v ∈ ℂⁿ`, the largest eigenvalue of `|u⟩⟨u| + |v⟩⟨v|` is `1 + |⟨u|v⟩|`.

* `norm_sq_dotProduct_add_le`: `|⟨u|w⟩|² + |⟨v|w⟩|² ≤ (1 + |⟨u|v⟩|) ‖w‖²` for every `w`.
* `posSemidef_smul_one_sub_vecMulVec_add`: `|u⟩⟨u| + |v⟩⟨v| ≤ (1 + |⟨u|v⟩|) I` in the Loewner
  order.
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n]

theorem sum_normSq_eq_sum_norm_sq (w : n → ℂ) :
    ∑ i, Complex.normSq (w i) = ∑ i, ‖w i‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_norm_sq _

/-- **Two rank-one projectors, as quadratic forms**: for unit vectors `u, v` and every `w`,
`|⟨u|w⟩|² + |⟨v|w⟩|² ≤ (1 + |⟨u|v⟩|) ‖w‖²`. -/
theorem norm_sq_dotProduct_add_le {u v : n → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (w : n → ℂ) :
    ‖star u ⬝ᵥ w‖ ^ 2 + ‖star v ⬝ᵥ w‖ ^ 2 ≤ (1 + ‖star u ⬝ᵥ v‖) * (star w ⬝ᵥ w).re := by
  obtain ⟨α, hα⟩ : ∃ α, star u ⬝ᵥ w = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, star v ⬝ᵥ w = β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, star u ⬝ᵥ v = c := ⟨_, rfl⟩
  rw [hα, hβ, hc]
  set S := ‖α‖ ^ 2 + ‖β‖ ^ 2
  set z := α • u + β • v
  have hwu : star w ⬝ᵥ u = star α := by rw [star_dotProduct, hα]
  have hwv : star w ⬝ᵥ v = star β := by rw [star_dotProduct, hβ]
  have hvu : star v ⬝ᵥ u = star c := by rw [star_dotProduct, hc]
  have hα2 : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hβ2 : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hwz : star w ⬝ᵥ z = (S : ℂ) := by
    simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul, hwu, hwv, hα2, hβ2, S]
    push_cast
    ring
  have hzz : star z ⬝ᵥ z = (S : ℂ) + (star α * β * c + star (star α * β * c)) := by
    simp only [z, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hu, hv, hc, hvu, star_mul', star_star, S,
      Complex.ofReal_add]
    linear_combination hα2 + hβ2
  have hN : (star z ⬝ᵥ z).re ≤ (1 + ‖c‖) * S := by
    have hre : (star α * β * c).re ≤ ‖α‖ * ‖β‖ * ‖c‖ :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, norm_mul, norm_star])
    have hab : 2 * (‖α‖ * ‖β‖) ≤ S := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    have hst : (star (star α * β * c)).re = (star α * β * c).re := by
      rw [Complex.star_def, Complex.conj_re]
    rw [hzz, Complex.add_re, Complex.add_re, Complex.ofReal_re, hst]
    nlinarith [norm_nonneg c]
  have hS0 : 0 ≤ S := by positivity
  have hCS : S ^ 2 ≤ (star w ⬝ᵥ w).re * (star z ⬝ᵥ z).re := by
    have h := norm_dotProduct_star_sq_le z w
    rw [dotProduct_comm, hwz, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    rw [re_star_dotProduct_self, re_star_dotProduct_self, sum_normSq_eq_sum_norm_sq,
      sum_normSq_eq_sum_norm_sq, mul_comm]
    exact h
  have hW : 0 ≤ (star w ⬝ᵥ w).re := re_star_dotProduct_self_nonneg w
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : S * S ≤ S * ((1 + ‖c‖) * (star w ⬝ᵥ w).re) := by
      nlinarith [mul_le_mul_of_nonneg_left hN hW]
    nlinarith

/-- **Two rank-one projectors in the Loewner order**: for unit vectors `u, v`,
`|u⟩⟨u| + |v⟩⟨v| ≤ (1 + |⟨u|v⟩|) I`. -/
theorem posSemidef_smul_one_sub_vecMulVec_add [DecidableEq n] {u v : n → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    (((1 + ‖star u ⬝ᵥ v‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      (vecMulVec u (star u) + vecMulVec v (star v))).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ((posSemidef_vecMulVec_self_star u).isHermitian.add
      (posSemidef_vecMulVec_self_star v).isHermitian)
    simp [IsHermitian, conjTranspose_smul]
  · have hx : star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℂ) :=
      Complex.ext rfl (by simp [← (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).2])
    have hq : ∀ y : n → ℂ, star x ⬝ᵥ (vecMulVec y (star y) *ᵥ x) =
        ((‖star y ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := fun y => by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
        smul_eq_mul, star_dotProduct x y, Complex.star_def, Complex.mul_conj',
        Complex.ofReal_pow]
    rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hq, hq, smul_mulVec,
      one_mulVec, dotProduct_smul, hx, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.zero_le_real]
    linarith [norm_sq_dotProduct_add_le hu hv x]

end NLQC.Math
