module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

/-!
# A flat orthonormal basis

`exists_flat_unitary`: on every finite index type of size `s` there is a
unitary matrix all of whose entries have squared modulus `1/s`, namely the
discrete Fourier matrix `F_{jt} = s^{-1/2} e^{2πi jt/s}` (after enumerating the
index type). Its orthogonality is the geometric sum of an `s`-th root of unity.

Root-of-unity identities for the cyclic spectrum: `fourierPhase_add_left`,
`fourierPhase_add_right`, `fourierPhase_mod`, `fourierPhase_fin_add`,
`fourierPhase_ne_one` and `sum_fourierPhase`.
-/

namespace NLQC.Math

open Matrix Complex
open scoped Real
open scoped ComplexConjugate

/-- The Fourier phase `e^{2πi jt/s}`. -/
noncomputable def fourierPhase (s j t : ℕ) : ℂ := exp (2 * π * I * (j * t / s))

theorem norm_fourierPhase (s j t : ℕ) : ‖fourierPhase s j t‖ = 1 := by
  rw [fourierPhase, show 2 * π * I * (j * t / s) = ((2 * π * (j * t / s) : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- The distinct Fourier phases are orthogonal. -/
theorem sum_star_fourierPhase_mul (s : ℕ) (t t' : Fin s) :
    ∑ j : Fin s, star (fourierPhase s j t) * fourierPhase s j t' =
      if t = t' then (s : ℂ) else 0 := by
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (t.pos))
  set z : ℂ := exp (2 * π * I * (((t' : ℕ) : ℂ) - (t : ℕ)) / s)
  have hterm : ∀ j : ℕ, star (fourierPhase s j t) * fourierPhase s j t' = z ^ j := by
    intro j
    rw [fourierPhase, fourierPhase, Complex.star_def, ← exp_conj, ← exp_add, ← exp_nat_mul]
    congr 1
    simp only [map_mul, map_div₀, map_natCast, conj_ofReal, conj_I, map_ofNat]
    field_simp
    ring
  rw [Fintype.sum_congr _ _ fun j : Fin s => hterm j,
    Fin.sum_univ_eq_sum_range (fun j => z ^ j) s]
  split_ifs with htt
  · subst htt
    have hz : z = 1 := by simp [z]
    simp [hz]
  · have hz1 : z ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
      have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have h3 : (((t' : ℕ) : ℂ) - (t : ℕ)) = n * s := by
        have : 2 * π * I * (((t' : ℕ) : ℂ) - (t : ℕ)) / s = (2 * π * I) * (n * s) / s := by
          rw [hn]; field_simp
        rw [mul_div_assoc, mul_div_assoc] at this
        have := mul_left_cancel₀ h2 this
        field_simp at this
        rw [this, mul_comm]
      have h4 : ((t' : ℕ) : ℤ) - (t : ℕ) = n * s := by exact_mod_cast h3
      have ht := t.isLt
      have ht' := t'.isLt
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with hn | hn | hn
        · have : n * (s : ℤ) ≤ -s := by nlinarith
          omega
        · exact hn
        · have : (s : ℤ) ≤ n * s := by nlinarith
          omega
      apply htt
      ext
      rw [hn0, zero_mul] at h4
      omega
    have hzs : z ^ s = 1 := by
      rw [← exp_nat_mul]
      exact exp_eq_one_iff.mpr ⟨(t' : ℕ) - (t : ℕ), by push_cast; field_simp⟩
    rw [geom_sum_eq hz1, hzs, sub_self, zero_div]

/-- **A flat unitary**: the Fourier matrix on any finite index type. -/
theorem exists_flat_unitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ F : Matrix ι ι ℂ, Fᴴ * F = 1 ∧ ∀ j t, ‖F j t‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  set s := Fintype.card ι
  let e := Fintype.equivFin ι
  let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  have hc : star c * c = (s : ℂ)⁻¹ := by
    rw [show star c = c from Complex.conj_ofReal _, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
  refine ⟨of fun j t => c * fourierPhase s (e j) (e t), ?_, ?_⟩
  · ext t t'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply, of_apply, star_mul']
    calc ∑ j, star c * star (fourierPhase s (e j) (e t)) * (c * fourierPhase s (e j) (e t'))
        = (star c * c) * ∑ j : Fin s, star (fourierPhase s j (e t)) * fourierPhase s j (e t') := by
          rw [Finset.mul_sum, ← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = _ := by
          rw [sum_star_fourierPhase_mul, hc]
          by_cases h : t = t'
          · subst h
            have : Nonempty ι := ⟨t⟩
            have : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            simp [this]
          · simp [h, e.injective.ne h]
  · intro j t
    rw [of_apply, norm_mul, norm_fourierPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem fourierPhase_add_left (s a b t : ℕ) :
    fourierPhase s (a + b) t = fourierPhase s a t * fourierPhase s b t := by
  unfold fourierPhase
  rw [← exp_add]
  congr 1
  push_cast
  ring

theorem fourierPhase_add_right (s j t u : ℕ) :
    fourierPhase s j (t + u) = fourierPhase s j t * fourierPhase s j u := by
  unfold fourierPhase
  rw [← exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem fourierPhase_zero_left (s t : ℕ) : fourierPhase s 0 t = 1 := by
  simp [fourierPhase]

@[simp] theorem fourierPhase_zero_right (s j : ℕ) : fourierPhase s j 0 = 1 := by
  simp [fourierPhase]

theorem fourierPhase_mul_left {s : ℕ} (hs : s ≠ 0) (q t : ℕ) : fourierPhase s (s * q) t = 1 := by
  unfold fourierPhase
  have : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  exact exp_eq_one_iff.mpr ⟨q * t, by push_cast; field_simp⟩

theorem fourierPhase_mod {s : ℕ} (hs : s ≠ 0) (a t : ℕ) :
    fourierPhase s (a % s) t = fourierPhase s a t := by
  conv_rhs => rw [← Nat.mod_add_div a s, fourierPhase_add_left, fourierPhase_mul_left hs, mul_one]

theorem fourierPhase_fin_add {s : ℕ} [NeZero s] (j d : Fin s) (t : ℕ) :
    fourierPhase s ((j + d : Fin s) : ℕ) t = fourierPhase s j t * fourierPhase s d t := by
  rw [Fin.val_add, fourierPhase_mod (NeZero.ne s), fourierPhase_add_left]

theorem star_fourierPhase_mul_self (s j t : ℕ) :
    star (fourierPhase s j t) * fourierPhase s j t = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', norm_fourierPhase]
  simp

/-- `e^{2πi d/s} ≠ 1` for `0 < d < s`. -/
theorem fourierPhase_ne_one {s d : ℕ} (hd0 : 0 < d) (hds : d < s) : fourierPhase s d 1 ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : ((d : ℕ) : ℂ) = n * s := by
    have e : (2 * π * I) * ((d : ℂ) * (1 : ℕ) / s) = (2 * π * I) * n := by rw [hn]; ring
    have := mul_left_cancel₀ h2 e
    field_simp at this
    simp only [Nat.cast_one, mul_one] at this
    rw [this, mul_comm]
  have h4 : (d : ℤ) = n * s := by exact_mod_cast h3
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have : n * (s : ℤ) ≤ -s := by nlinarith
    omega
  · subst hn; omega
  · have : (s : ℤ) ≤ n * s := by nlinarith
    omega

/-- `∑_d e^{2πi dt/s} = s [t = 0]` for `t < s`. -/
theorem sum_fourierPhase {s t : ℕ} (ht : t < s) :
    ∑ d : Fin s, fourierPhase s d t = if t = 0 then (s : ℂ) else 0 := by
  have h := sum_star_fourierPhase_mul s ⟨0, by omega⟩ ⟨t, ht⟩
  simp only [fourierPhase_zero_right, star_one, one_mul] at h
  rw [h]
  simp only [Fin.mk.injEq]
  split_ifs <;> first | rfl | omega

end NLQC.Math
