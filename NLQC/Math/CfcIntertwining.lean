module

public import NLQC.Math.SupportReflection
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# Functional calculus through intertwiners

If Hermitian matrices `A` (on `n`) and `B` (on `k`) are intertwined by `W : n × k`,
`A W = W B`, then so are all their real functions: `f(A) W = W f(B)`
(`cfc_mul_of_mul_eq_mul`). The proof interpolates `f` on the finite set
`spec A ∪ spec B` by a polynomial (`exists_polynomial_eval_eq_on`); no unitary diagonalization
or block decomposition is used.

For a positive semidefinite `T`, the support reflection is the phase
`x ↦ +1 (x > 0), -1 (x ≤ 0)` of `T` (`suppReflection_eq_cfc_phase`).
-/

namespace NLQC.Math

open Matrix Polynomial
open scoped ComplexOrder MatrixOrder

/-- **Polynomial interpolation on a finite set of reals.** -/
theorem exists_polynomial_eval_eq_on {s : Set ℝ} (hs : s.Finite) (g : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ x ∈ s, p.eval x = g x := by
  classical
  refine ⟨Lagrange.interpolate hs.toFinset id g, fun x hx => ?_⟩
  exact Lagrange.eval_interpolate_at_node g (Set.injOn_id _) (hs.mem_toFinset.2 hx)

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem pow_mul_of_mul_eq_mul {A : Matrix n n ℂ} {B : Matrix k k ℂ} {W : Matrix n k ℂ}
    (h : A * W = W * B) (j : ℕ) : A ^ j * W = W * B ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

theorem aeval_mul_of_mul_eq_mul {A : Matrix n n ℂ} {B : Matrix k k ℂ} {W : Matrix n k ℂ}
    (h : A * W = W * B) (p : ℝ[X]) : aeval A p * W = W * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial j a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, pow_mul_of_mul_eq_mul h]

/-- **Functional calculus through an intertwiner**: `A W = W B` with `A`, `B` Hermitian gives
`f(A) W = W f(B)` for every `f : ℝ → ℝ`. -/
theorem cfc_mul_of_mul_eq_mul {A : Matrix n n ℂ} {B : Matrix k k ℂ} {W : Matrix n k ℂ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (h : A * W = W * B) (f : ℝ → ℝ) :
    cfc f A * W = W * cfc f B := by
  obtain ⟨p, hp⟩ :=
    exists_polynomial_eval_eq_on (A.finite_real_spectrum.union B.finite_real_spectrum) f
  have hA' : cfc f A = aeval A p := by
    rw [← cfc_polynomial p A]
    exact cfc_congr fun x hx => (hp x (Or.inl hx)).symm
  have hB' : cfc f B = aeval B p := by
    rw [← cfc_polynomial p B]
    exact cfc_congr fun x hx => (hp x (Or.inr hx)).symm
  rw [hA', hB', aeval_mul_of_mul_eq_mul h]

/-- The phase `+1` on positive and `-1` on nonpositive reals. -/
noncomputable def posPhase (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- **The support reflection is the phase of a positive matrix**:
`R_T = 2Π_T - 1 = phase(T)` for `T ≥ 0`. -/
theorem suppReflection_eq_cfc_posPhase {T : Matrix n n ℂ} (hT : T.PosSemidef) :
    suppReflection T = cfc posPhase T := by
  have hspec : ∀ x ∈ spectrum ℝ T, 0 ≤ x := by
    intro x hx
    rw [hT.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hT.eigenvalues_nonneg i
  have h1 : cfc posPhase T =
      cfc (fun x : ℝ => (2 : ℝ) * (if x = 0 then 0 else 1) - 1) T := by
    refine cfc_congr fun x hx => ?_
    have := hspec x hx
    unfold posPhase
    rcases this.lt_or_eq with h | h
    · simp [h, h.ne']; norm_num
    · subst h; simp
  rw [h1, cfc_sub (hf := continuousOn_spectrum _ _) (hg := continuousOn_spectrum _ _),
    cfc_const_mul (r := (2 : ℝ)) (hf := continuousOn_spectrum _ _), cfc_const_one ℝ T,
    suppReflection, supp]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply]
  norm_num

/-- The support projector does not change under positive rescaling. -/
theorem supp_real_smul {T : Matrix n n ℂ} (hT : IsSelfAdjoint T) {r : ℝ} (hr : 0 < r) :
    supp (r • T) = supp T := by
  rw [supp, supp, ← cfc_comp_smul r _ T
    ((T.finite_real_spectrum.image _).continuousOn _) hT]
  refine cfc_congr fun x _ => ?_
  simp [smul_eq_mul, hr.ne']

theorem suppReflection_real_smul {T : Matrix n n ℂ} (hT : IsSelfAdjoint T) {r : ℝ} (hr : 0 < r) :
    suppReflection (r • T) = suppReflection T := by
  rw [suppReflection, suppReflection, supp_real_smul hT hr]

end NLQC.Math
