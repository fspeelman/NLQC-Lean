module

public import NLQC.Math.PsdFunctions
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# The pretty good measurement

For positive semidefinite signals `η_i` with sum `Y = ∑ᵢ ηᵢ`, the pretty good (square-root)
measurement has effects `Y^{-1/2} ηᵢ Y^{-1/2}` on the support of `Y`; `pgmEffect` completes them
by `(1 - Π_Y)/|I|` to a POVM (`posSemidef_pgmEffect`, `sum_pgmEffect`).

Main estimate (Beigi–König, arXiv:1101.1065v3, Lemmas A.2 and A.3, for signals proportional to
projections): if `ηᵢ = c Πᵢ` with `Πᵢ` orthogonal projections of trace at most `r`, then
`(Tr Y)³ ≤ |I| · r · Tr Y² · ∑ᵢ Tr(Y^{-1/2} ηᵢ Y^{-1/2} ηᵢ)` (`trace_cube_le_pgm`).

Proof, as in the source: with `Kᵢ = Y^{-1/4} ηᵢ Y^{-1/4}`, `∑ᵢ Tr Kᵢ² ` is the success sum,
`(Tr Kᵢ)² ≤ r Tr Kᵢ²` (Cauchy–Schwarz against the projection, `re_trace_sq_le_of_projection`),
`∑ᵢ Kᵢ = √Y` (`pinvQuarter_mul_mul_pinvQuarter`), and `(Tr Y)³ ≤ (Tr √Y)² Tr Y²`
(`re_trace_cube_le`, from the scalar inequality `2√y ≥ 3sy - s³y²`).
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse fourth root on the support. -/
noncomputable def pinvQuarter (σ : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => (√(√x))⁻¹) σ

section Quarter

variable {σ : Matrix n n ℂ}

theorem pinvQuarter_isHermitian : (pinvQuarter σ).IsHermitian :=
  (cfc_predicate (fun x : ℝ => (√(√x))⁻¹) σ : IsSelfAdjoint _)

theorem pinvQuarter_mul_self : pinvQuarter σ * pinvQuarter σ = pinvSqrt σ := by
  rw [pinvQuarter, cfc_mul_cfc, pinvSqrt]
  refine cfc_congr fun x _ => ?_
  rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg x)]

theorem pinvQuarter_mul_mul_pinvQuarter (hσ : σ.PosSemidef) :
    pinvQuarter σ * σ * pinvQuarter σ = msqrt σ := by
  calc pinvQuarter σ * σ * pinvQuarter σ
        = pinvQuarter σ * cfc (fun x : ℝ => x) σ * pinvQuarter σ := by rw [cfc_id_eq hσ]
    _ = msqrt σ := by
      rw [pinvQuarter, cfc_mul_cfc, cfc_mul_cfc, msqrt]
      refine cfc_congr fun x hx => ?_
      have h0 := spectrum_nonneg hσ hx
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      · have h1 : √(√x) * √(√x) = √x := Real.mul_self_sqrt (Real.sqrt_nonneg x)
        have h2 : √x * √x = x := Real.mul_self_sqrt h0
        have hs : 0 < √(√x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h)
        field_simp
        nlinarith [h1, h2]

end Quarter

section Traces

omit [DecidableEq n] in
/-- The real part of the trace of a positive semidefinite matrix is nonnegative. -/
theorem re_trace_nonneg_of_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ (trace A).re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

omit [DecidableEq n] in
/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing: `|Tr AB|² ≤ Tr AA† · Tr BB†`. -/
theorem norm_trace_mul_sq_le (A B : Matrix n n ℂ) :
    ‖trace (A * B)‖ ^ 2 ≤ (trace (A * Aᴴ)).re * (trace (B * Bᴴ)).re := by
  have hA : (trace (A * Aᴴ)).re = ∑ p : n × n, ‖A p.1 p.2‖ ^ 2 := by
    simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hB : (trace (B * Bᴴ)).re = ∑ p : n × n, ‖B p.2 p.1‖ ^ 2 := by
    simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htr : trace (A * B) = ∑ p : n × n, A p.1 p.2 * B p.2 p.1 := by
    simp only [trace, diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hA, hB, htr]
  have h1 : ‖∑ p : n × n, A p.1 p.2 * B p.2 p.1‖ ≤ ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × n => ‖A p.1 p.2‖)
    (fun p : n × n => ‖B p.2 p.1‖)
  calc ‖∑ p : n × n, A p.1 p.2 * B p.2 p.1‖ ^ 2
      ≤ (∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 := by gcongr
    _ ≤ _ := h2

omit [DecidableEq n] in
/-- **Cauchy–Schwarz against a projection.** For an orthogonal projection `P` and Hermitian
`Z`, `(Tr ZPZ)² ≤ Tr P · Tr (ZPZ)²`. -/
theorem re_trace_sq_le_of_projection {P Z : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) (hZ : Z.IsHermitian) :
    (trace (Z * P * Z)).re ^ 2 ≤ (trace P).re * (trace (Z * P * Z * (Z * P * Z))).re := by
  obtain ⟨G, hG⟩ : ∃ G, G = P * (Z * Z) * P := ⟨_, rfl⟩
  have hGh : Gᴴ = G := by
    rw [hG, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hP.eq, hZ.eq]
    simp only [Matrix.mul_assoc]
  have h1 : trace (Z * P * Z) = trace (P * G) := by
    have e : P * G = (P * P) * (Z * Z) * P := by rw [hG]; simp only [Matrix.mul_assoc]
    rw [e, hPP, trace_mul_comm (P * (Z * Z)) P, ← Matrix.mul_assoc, hPP, trace_mul_comm (Z * P) Z,
      ← Matrix.mul_assoc, trace_mul_comm (Z * Z) P]
  have h2 : trace (Z * P * Z * (Z * P * Z)) = trace (G * G) := by
    have eL : trace (Z * P * Z * (Z * P * Z)) = trace (P * (Z * Z) * P * (Z * Z)) := by
      have e1 : Z * P * Z * (Z * P * Z) = (Z * P * Z * Z * P) * Z := by simp only [Matrix.mul_assoc]
      rw [e1, trace_mul_comm]
      have e2 : Z * (Z * P * Z * Z * P) = (Z * Z * P * Z * Z) * P := by
        simp only [Matrix.mul_assoc]
      rw [e2, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have eR : trace (G * G) = trace (P * (Z * Z) * P * (Z * Z)) := by
      have e1 : G * G = (P * (Z * Z) * P * (Z * Z)) * P := by
        rw [hG]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P, hPP]
      rw [e1, trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hPP]
    rw [eL, eR]
  have hcs := norm_trace_mul_sq_le P G
  rw [hP.eq, hPP, hGh] at hcs
  rw [h1, h2]
  calc (trace (P * G)).re ^ 2 ≤ ‖trace (P * G)‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    _ ≤ _ := hcs

end Traces

section TraceInequality

variable {Y : Matrix n n ℂ}

/-- The scalar inequality `3sy - s³y² ≤ 2√y` for `y ≥ 0`, `s > 0`. -/
theorem three_mul_sub_le_two_sqrt {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    3 * s * y - s ^ 3 * (y * y) ≤ 2 * √y := by
  set t := √y with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg y
  have hty : t * t = y := Real.mul_self_sqrt hy
  set u := s * t with hu
  have hu0 : 0 ≤ u := mul_nonneg hs.le ht0
  have key : 0 ≤ u * ((u - 1) ^ 2 * (u + 2)) :=
    mul_nonneg hu0 (mul_nonneg (sq_nonneg _) (by linarith))
  have e : s * (2 * t - (3 * s * y - s ^ 3 * (y * y))) = u * ((u - 1) ^ 2 * (u + 2)) := by
    rw [hu, ← hty]; ring
  have : 0 ≤ s * (2 * t - (3 * s * y - s ^ 3 * (y * y))) := e ▸ key
  have := nonneg_of_mul_nonneg_right (by linarith [this] : 0 ≤ s * _) hs
  nlinarith [mul_nonneg hs.le this]

/-- The linear form of the trace inequality: `3s Tr Y - s³ Tr Y² ≤ 2 Tr √Y`. -/
theorem three_mul_re_trace_sub_le (hY : Y.PosSemidef) {s : ℝ} (hs : 0 < s) :
    3 * s * (trace Y).re - s ^ 3 * (trace (Y * Y)).re ≤ 2 * (trace (msqrt Y)).re := by
  have hpsd : (cfc (fun x : ℝ => 2 * √x - 3 * s * x + s ^ 3 * (x * x)) Y).PosSemidef :=
    psd_cfc fun x hx => by
      have := three_mul_sub_le_two_sqrt hs (spectrum_nonneg hY hx)
      linarith
  have heq : cfc (fun x : ℝ => 2 * √x - 3 * s * x + s ^ 3 * (x * x)) Y =
      (2 : ℝ) • msqrt Y - (3 * s) • Y + (s ^ 3) • (Y * Y) := by
    rw [cfc_add (a := Y) (fun x : ℝ => 2 * √x - 3 * s * x) (fun x : ℝ => s ^ 3 * (x * x))
        (continuousOn_spectrum Y _) (continuousOn_spectrum Y _),
      cfc_sub (fun x : ℝ => 2 * √x) (fun x : ℝ => 3 * s * x) Y (continuousOn_spectrum Y _)
        (continuousOn_spectrum Y _),
      cfc_const_mul (2 : ℝ) Real.sqrt Y (continuousOn_spectrum Y _),
      cfc_const_mul (3 * s) (fun x : ℝ => x) Y (continuousOn_spectrum Y _),
      cfc_const_mul (s ^ 3) (fun x : ℝ => x * x) Y (continuousOn_spectrum Y _),
      ← cfc_mul_cfc, cfc_id_eq hY]
    rfl
  have h := re_trace_nonneg_of_posSemidef hpsd
  rw [heq, trace_add, trace_sub, trace_smul, trace_smul, trace_smul] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  linarith

/-- **Hölder for the spectrum**: `(Tr Y)³ ≤ (Tr √Y)² · Tr Y²` for `Y ≥ 0`. -/
theorem re_trace_cube_le (hY : Y.PosSemidef) :
    (trace Y).re ^ 3 ≤ (trace (msqrt Y)).re ^ 2 * (trace (Y * Y)).re := by
  set T1 := (trace Y).re
  set T2 := (trace (Y * Y)).re
  set R := (trace (msqrt Y)).re
  have hT1 : 0 ≤ T1 := re_trace_nonneg_of_posSemidef hY
  have hT2 : 0 ≤ T2 := by
    have := re_trace_nonneg_of_posSemidef (posSemidef_self_mul_conjTranspose Y)
    rwa [hY.isHermitian.eq] at this
  have hR : 0 ≤ R := re_trace_nonneg_of_posSemidef msqrt_psd
  rcases hT1.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]
    positivity
  rcases hT2.eq_or_lt with h2 | h2
  · -- `Tr Y² = 0` contradicts `3 s Tr Y ≤ 2 Tr √Y` for large `s`
    exfalso
    have hs : 0 < (2 * R + 1) / (3 * T1) := by positivity
    have h := three_mul_re_trace_sub_le hY hs
    have h2' : (trace (Y * Y)).re = 0 := h2.symm
    rw [h2'] at h
    have e : 3 * ((2 * R + 1) / (3 * T1)) * T1 = 2 * R + 1 := by field_simp
    linarith
  set s := √(T1 / T2) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hpos h2)
  have hss : s * s = T1 / T2 := Real.mul_self_sqrt (div_pos hpos h2).le
  have h := three_mul_re_trace_sub_le hY hs
  have hs3 : s ^ 3 * T2 = s * T1 := by
    rw [pow_succ, pow_two, hss]; field_simp
  have hsR : s * T1 ≤ R := by nlinarith
  have := mul_le_mul hsR hsR (by positivity) hR
  have e : s * T1 * (s * T1) * T2 = T1 ^ 3 := by
    rw [show s * T1 * (s * T1) * T2 = s * s * T2 * T1 ^ 2 by ring, hss]; field_simp
  nlinarith [mul_le_mul_of_nonneg_right this hT2]

end TraceInequality

section PGM

variable {ι : Type*} [Fintype ι]

/-- The completed pretty good measurement: `Y^{-1/2} ηᵢ Y^{-1/2} + (1 - Π_Y)/|I|` with
`Y = ∑ⱼ ηⱼ`. -/
noncomputable def pgmEffect (η : ι → Matrix n n ℂ) (i : ι) : Matrix n n ℂ :=
  pinvSqrt (∑ j, η j) * η i * pinvSqrt (∑ j, η j) +
    ((Fintype.card ι : ℂ)⁻¹) • (1 - supp (∑ j, η j))

variable {η : ι → Matrix n n ℂ}

theorem posSemidef_pgmEffect (hη : ∀ i, (η i).PosSemidef) (i : ι) :
    (pgmEffect η i).PosSemidef := by
  have hY : (∑ j, η j).PosSemidef := posSemidef_sum _ fun j _ => hη j
  refine Matrix.PosSemidef.add ?_ ((one_sub_supp_psd hY).smul ?_)
  · have h := (hη i).conjTranspose_mul_mul_same (pinvSqrt (∑ j, η j))
    rwa [(pinvSqrt_isHermitian (σ := ∑ j, η j)).eq] at h
  · have e : ((Fintype.card ι : ℂ))⁻¹ = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact Complex.zero_le_real.mpr (by positivity)

theorem sum_pgmEffect [Nonempty ι] (hη : ∀ i, (η i).PosSemidef) : ∑ i, pgmEffect η i = 1 := by
  have hY : (∑ j, η j).PosSemidef := posSemidef_sum _ fun j _ => hη j
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pgmEffect, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.sum_mul, ← Finset.mul_sum, pinvSqrt_mul_mul_pinvSqrt hY]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]

omit [DecidableEq n] in
/-- `Re Tr(AB) ≥ 0` for positive semidefinite `A`, `B`. -/
theorem re_trace_mul_nonneg_of_posSemidef {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (trace (A * B)).re := by
  classical
  have hS := msqrt_mul_self hB
  have hSh : (msqrt B)ᴴ = msqrt B := (msqrt_psd (σ := B)).isHermitian.eq
  have h := hA.conjTranspose_mul_mul_same (msqrt B)
  rw [hSh] at h
  have e : trace (A * B) = trace (msqrt B * A * msqrt B) := by
    calc trace (A * B) = trace (A * (msqrt B * msqrt B)) := by rw [hS]
      _ = _ := by rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  rw [e]
  exact re_trace_nonneg_of_posSemidef h

/-- The completion term only adds success probability. -/
theorem re_trace_pgm_le (hη : ∀ i, (η i).PosSemidef) (i : ι) :
    (trace (pinvSqrt (∑ j, η j) * η i * pinvSqrt (∑ j, η j) * η i)).re ≤
      (trace (pgmEffect η i * η i)).re := by
  have hY : (∑ j, η j).PosSemidef := posSemidef_sum _ fun j _ => hη j
  have h0 := re_trace_mul_nonneg_of_posSemidef (one_sub_supp_psd hY) (hη i)
  rw [pgmEffect, Matrix.add_mul, trace_add, Complex.add_re, Matrix.smul_mul, trace_smul,
    smul_eq_mul, Complex.mul_re]
  have him : ((Fintype.card ι : ℂ)⁻¹).im = 0 := by simp
  have hre : 0 ≤ ((Fintype.card ι : ℂ)⁻¹).re := by simp
  rw [him, zero_mul, sub_zero]
  nlinarith [mul_nonneg hre h0]

/-- **Success of the pretty good measurement** (Beigi–König, Lemmas A.2 and A.3, for signals
proportional to projections). If `ηᵢ = c Πᵢ` with orthogonal projections `Πᵢ` of trace at most
`r` and `Y = ∑ᵢ ηᵢ`, then `(Tr Y)³ ≤ |I| · r · Tr Y² · ∑ᵢ Tr(Y^{-1/2} ηᵢ Y^{-1/2} ηᵢ)`. -/
theorem trace_cube_le_pgm (P : ι → Matrix n n ℂ) {c r : ℝ} (hc : 0 ≤ c)
    (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (htr : ∀ i, (trace (P i)).re ≤ r) (hη : ∀ i, η i = (c : ℂ) • P i) :
    (trace (∑ i, η i)).re ^ 3 ≤ Fintype.card ι * r * (trace ((∑ i, η i) * ∑ i, η i)).re *
      ∑ i, (trace (pinvSqrt (∑ j, η j) * η i * pinvSqrt (∑ j, η j) * η i)).re := by
  set Y := ∑ i, η i with hYdef
  have hPpsd : ∀ i, (P i).PosSemidef := fun i => by
    have h := posSemidef_self_mul_conjTranspose (P i)
    rwa [(hP i).eq, hPP i] at h
  have hηpsd : ∀ i, (η i).PosSemidef := fun i => by
    rw [hη i]; exact (hPpsd i).smul (by exact_mod_cast hc)
  have hY : Y.PosSemidef := posSemidef_sum _ fun j _ => hηpsd j
  set Z := pinvQuarter Y with hZdef
  have hZ : Z.IsHermitian := pinvQuarter_isHermitian
  -- `Kᵢ = Z ηᵢ Z`
  set K : ι → Matrix n n ℂ := fun i => Z * η i * Z with hK
  have hsucc : ∀ i, (trace (pinvSqrt Y * η i * pinvSqrt Y * η i)).re =
      (trace (K i * K i)).re := fun i => by
    rw [← pinvQuarter_mul_self (σ := Y)]
    have e : Z * Z * η i * (Z * Z) * η i = Z * (Z * η i * Z * Z * η i) := by
      simp only [Matrix.mul_assoc]
    rw [← hZdef, e, trace_mul_comm]
    simp only [hK, Matrix.mul_assoc]
  have hcs : ∀ i, (trace (K i)).re ^ 2 ≤ r * (trace (K i * K i)).re := fun i => by
    have h := re_trace_sq_le_of_projection (hP i) (hPP i) hZ
    have eK : K i = (c : ℂ) • (Z * P i * Z) := by
      simp only [hK, hη i, Matrix.mul_smul, Matrix.smul_mul]
    have hKK : K i * K i = ((c : ℂ) * c) • (Z * P i * Z * (Z * P i * Z)) := by
      rw [eK, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hnn : 0 ≤ (trace (Z * P i * Z * (Z * P i * Z))).re := by
      have hh : (Z * P i * Z).IsHermitian := by
        unfold IsHermitian
        rw [conjTranspose_mul, conjTranspose_mul, hZ.eq, (hP i).eq, Matrix.mul_assoc]
      have := re_trace_nonneg_of_posSemidef (posSemidef_self_mul_conjTranspose (Z * P i * Z))
      rwa [hh.eq] at this
    rw [hKK, eK, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    calc (c * (trace (Z * P i * Z)).re) ^ 2 = c ^ 2 * (trace (Z * P i * Z)).re ^ 2 := by ring
      _ ≤ c ^ 2 * ((trace (P i)).re * (trace (Z * P i * Z * (Z * P i * Z))).re) := by gcongr
      _ ≤ c ^ 2 * (r * (trace (Z * P i * Z * (Z * P i * Z))).re) := by
          gcongr
          exact htr i
      _ = r * (c * c * (trace (Z * P i * Z * (Z * P i * Z))).re) := by ring
  have hsum : ∑ i, (trace (K i)).re = (trace (msqrt Y)).re := by
    rw [← pinvQuarter_mul_mul_pinvQuarter hY, ← Complex.re_sum, ← trace_sum]
    congr 2
    simp only [hK, ← Finset.sum_mul, ← Finset.mul_sum, hZdef, hYdef]
  have hch := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (trace (K i)).re)
  rw [hsum, Finset.card_univ] at hch
  have h3 := re_trace_cube_le hY
  have hT2 : 0 ≤ (trace (Y * Y)).re := by
    have := re_trace_nonneg_of_posSemidef (posSemidef_self_mul_conjTranspose Y)
    rwa [hY.isHermitian.eq] at this
  have hS : ∑ i, (trace (K i)).re ^ 2 ≤ r * ∑ i, (trace (K i * K i)).re := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hcs i
  simp only [hsucc]
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (trace Y).re ^ 3 ≤ (trace (msqrt Y)).re ^ 2 * (trace (Y * Y)).re := h3
    _ ≤ (Fintype.card ι * ∑ i, (trace (K i)).re ^ 2) * (trace (Y * Y)).re := by gcongr
    _ ≤ (Fintype.card ι * (r * ∑ i, (trace (K i * K i)).re)) * (trace (Y * Y)).re := by gcongr
    _ = _ := by ring

end PGM

end NLQC.Math
