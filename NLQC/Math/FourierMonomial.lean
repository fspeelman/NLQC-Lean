module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Monomial unitaries and the cyclic Fourier matrix

A matrix is a **monomial unitary** (`IsMonomialUnitary`) if `P_{ij} = c_j [i = π j]` for a
permutation `π` and unimodular `c`. Monomial unitaries are unitary
(`IsMonomialUnitary.mem_unitaryGroup`) and conjugate diagonal matrices to diagonal matrices with
permuted entries (`IsMonomialUnitary.conj_diagonal`); in particular they preserve `±1`
diagonals (`IsMonomialUnitary.conj_sign_diagonal`).

On `ℤ/N` let `χ(x) = e^{2πi x/N}` (`ZMod.stdAddChar`), let `F_{ij} = χ(ij)/√N` be the cyclic
Fourier matrix (`zmodFourier`, unitary: `zmodFourier_mem_unitaryGroup`) and
`W(p, q) = X^p Z^q`, `W(p, q)_{ij} = [i = j + p] χ(qj)`, the Weyl (clock-and-shift) operators
(`weylOp`, monomial: `isMonomialUnitary_weylOp`). Fourier conjugation is the symplectic map
(`zmodFourier_mul_weylOp_mul_conjTranspose`)

`F W(p, q) F† = χ(-pq) W(-q, p)`,

so `F W(p, q) F†` is again a monomial unitary (`isMonomialUnitary_zmodFourier_conj_weylOp`).
The proof is the character sum `Σ_x χ(xb) = N [b = 0]` (Mathlib's `AddChar.sum_mulShift`).
-/

namespace NLQC.Math

open Matrix Complex

section Monomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A **monomial unitary**: `P_{ij} = c_j` if `i = π j` and `0` otherwise, for a permutation
`π` and unimodular coefficients `c`. -/
def IsMonomialUnitary (P : Matrix n n ℂ) : Prop :=
  ∃ (π : Equiv.Perm n) (c : n → ℂ), (∀ j, ‖c j‖ = 1) ∧ ∀ i j, P i j = if i = π j then c j else 0

namespace IsMonomialUnitary

variable {P : Matrix n n ℂ}

theorem star_mul_self_of_norm {c : ℂ} (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hc]
  norm_num

/-- **Monomial conjugation of a diagonal**: `P D P† = diag(d ∘ π⁻¹)`. -/
theorem conj_diagonal (hP : IsMonomialUnitary P) (d : n → ℂ) :
    ∃ π : Equiv.Perm n, P * diagonal d * Pᴴ = diagonal fun i => d (π.symm i) := by
  obtain ⟨π, c, hc, hPe⟩ := hP
  refine ⟨π, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, hPe, diagonal_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · rw [Equiv.apply_symm_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      linear_combination d (π.symm i) * star_mul_self_of_norm (hc (π.symm i))
    · have : ¬ j = i := fun h => hij h.symm
      simp [this, hij]
  · intro l _ hl
    have : ¬ i = π l := fun h => hl (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · simp

/-- Monomial unitaries are unitary. -/
theorem mem_unitaryGroup (hP : IsMonomialUnitary P) : P ∈ unitaryGroup n ℂ := by
  obtain ⟨π, h⟩ := hP.conj_diagonal 1
  have h1 : (diagonal fun i => (1 : n → ℂ) (π.symm i)) = 1 := diagonal_one
  have h2 : diagonal (1 : n → ℂ) = 1 := diagonal_one
  rw [h1, h2, Matrix.mul_one] at h
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, h]

/-- **Monomial unitaries preserve `±1` diagonals.** -/
theorem conj_sign_diagonal (hP : IsMonomialUnitary P) {d : n → ℂ}
    (hd : ∀ i, d i = 1 ∨ d i = -1) :
    ∃ d' : n → ℂ, (∀ i, d' i = 1 ∨ d' i = -1) ∧ P * diagonal d * Pᴴ = diagonal d' := by
  obtain ⟨π, h⟩ := hP.conj_diagonal d
  exact ⟨fun i => d (π.symm i), fun i => hd _, h⟩

omit [Fintype n] in
/-- A unimodular multiple of a monomial unitary is a monomial unitary. -/
theorem smul (hP : IsMonomialUnitary P) {a : ℂ} (ha : ‖a‖ = 1) : IsMonomialUnitary (a • P) := by
  obtain ⟨π, c, hc, hPe⟩ := hP
  refine ⟨π, fun j => a * c j, fun j => by rw [norm_mul, ha, hc, one_mul], fun i j => ?_⟩
  rw [Matrix.smul_apply, hPe, smul_eq_mul]
  split_ifs <;> simp

end IsMonomialUnitary

end Monomial

section Fourier

variable (N : ℕ) [NeZero N]

namespace FourierMonomial

theorem norm_stdAddChar (x : ZMod N) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem star_stdAddChar (x : ZMod N) :
    star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  change star (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

/-- `Σ_x χ(x b) = N [b = 0]`. -/
theorem sum_stdAddChar_mul (b : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

omit [NeZero N] in
theorem sqrt_mul_sqrt : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

end FourierMonomial

open FourierMonomial

/-- The cyclic Fourier matrix `F_{ij} = e^{2πi ij/N}/√N` on `ℤ/N`. -/
noncomputable def zmodFourier : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (i * j)

/-- The Weyl (clock-and-shift) operator `W(p, q) = X^p Z^q`:
`W(p, q)_{ij} = [i = j + p] e^{2πi qj/N}`. -/
noncomputable def weylOp (p q : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i = j + p then (ZMod.stdAddChar (q * j) : ℂ) else 0

theorem zmodFourier_apply (i j : ZMod N) :
    zmodFourier N i j = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (i * j) := rfl

omit [NeZero N] in
theorem star_sqrt_inv : star (((Real.sqrt N : ℝ) : ℂ))⁻¹ = (((Real.sqrt N : ℝ) : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- `F†_{ji} F_{ik} = χ(i(k - j))/N`. -/
theorem conjTranspose_zmodFourier_mul_apply (i j k : ZMod N) :
    (zmodFourier N)ᴴ j i * zmodFourier N i k = (N : ℂ)⁻¹ * ZMod.stdAddChar (i * (k - j)) := by
  rw [conjTranspose_apply, zmodFourier_apply, zmodFourier_apply, star_mul', star_sqrt_inv,
    star_stdAddChar, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, ← sqrt_mul_sqrt N, mul_inv]
  ring

/-- The cyclic Fourier matrix is unitary. -/
theorem zmodFourier_mem_unitaryGroup : zmodFourier N ∈ unitaryGroup (ZMod N) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext j k
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_zmodFourier_mul_apply]
  rw [← Finset.mul_sum, sum_stdAddChar_mul]
  simp only [sub_eq_zero]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hjk : j = k
  · subst hjk
    simp [hN]
  · simp [hjk, Ne.symm hjk]

/-- Weyl operators are monomial unitaries (`π j = j + p`, `c_j = χ(qj)`). -/
theorem isMonomialUnitary_weylOp (p q : ZMod N) : IsMonomialUnitary (weylOp N p q) :=
  ⟨Equiv.addRight p, fun j => ZMod.stdAddChar (q * j), fun _ => norm_stdAddChar N _,
    fun _ _ => rfl⟩

/-- **Fourier conjugation of the Weyl operators**: `F W(p, q) F† = χ(-pq) W(-q, p)`. -/
theorem zmodFourier_mul_weylOp_mul_conjTranspose (p q : ZMod N) :
    zmodFourier N * weylOp N p q * (zmodFourier N)ᴴ =
      (ZMod.stdAddChar (-(p * q)) : ℂ) • weylOp N (-q) p := by
  have hFW : ∀ i l, (zmodFourier N * weylOp N p q) i l =
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (i * (l + p)) * ZMod.stdAddChar (q * l) := by
    intro i l
    rw [Matrix.mul_apply, Finset.sum_eq_single (l + p)]
    · simp [weylOp, zmodFourier_apply, mul_assoc]
    · intro k _ hk
      simp [weylOp, hk]
    · simp
  have hterm : ∀ i j l, (zmodFourier N * weylOp N p q) i l * (zmodFourier N)ᴴ l j =
      ((N : ℂ)⁻¹ * ZMod.stdAddChar (i * p)) * ZMod.stdAddChar (l * (i + q - j)) := by
    intro i j l
    rw [hFW, conjTranspose_apply, zmodFourier_apply, star_mul', star_sqrt_inv, star_stdAddChar,
      ← sqrt_mul_sqrt N, mul_inv]
    have e : (ZMod.stdAddChar (i * (l + p)) : ℂ) * ZMod.stdAddChar (q * l) *
        ZMod.stdAddChar (-(j * l)) =
          ZMod.stdAddChar (i * p) * ZMod.stdAddChar (l * (i + q - j)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination ((((Real.sqrt N : ℝ) : ℂ))⁻¹ * (((Real.sqrt N : ℝ) : ℂ))⁻¹) * e
  ext i j
  rw [Matrix.mul_apply]
  simp only [hterm]
  rw [← Finset.mul_sum, sum_stdAddChar_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [weylOp, of_apply]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with h1 h2 h2
  · have hp : (ZMod.stdAddChar (i * p) : ℂ) =
        ZMod.stdAddChar (-(p * q)) * ZMod.stdAddChar (p * j) := by
      rw [← AddChar.map_add_eq_mul, h2]
      congr 1
      ring
    rw [hp]
    field_simp
  · exact absurd (by linear_combination h1) h2
  · exact absurd (by rw [h2]; ring) h1
  · simp

/-- `F W(p, q) F†` is a monomial unitary. -/
theorem isMonomialUnitary_zmodFourier_conj_weylOp (p q : ZMod N) :
    IsMonomialUnitary (zmodFourier N * weylOp N p q * (zmodFourier N)ᴴ) := by
  rw [zmodFourier_mul_weylOp_mul_conjTranspose]
  exact (isMonomialUnitary_weylOp N (-q) p).smul (norm_stdAddChar N _)

/-- Every entry of the column `0` of the Fourier matrix is `1/√N`. -/
theorem zmodFourier_apply_zero (i : ZMod N) : zmodFourier N i 0 = ((Real.sqrt N : ℝ) : ℂ)⁻¹ := by
  rw [zmodFourier_apply, mul_zero, AddChar.map_zero_eq_one, mul_one]

/-- `|F_{i0}|² = 1/N`. -/
theorem normSq_zmodFourier_apply_zero (i : ZMod N) :
    Complex.normSq (zmodFourier N i 0) = (N : ℝ)⁻¹ := by
  rw [zmodFourier_apply_zero, map_inv₀, Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg N)]

end Fourier

end NLQC.Math
