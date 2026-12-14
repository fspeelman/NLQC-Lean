module

public import NLQC.Math.SignRank
public import NLQC.Math.SupportRank
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Forster's sign-rank lower bound

J. Forster, *A linear lower bound on the unbounded error probabilistic communication
complexity*, J. Comput. Syst. Sci. 65 (2002): if a sign matrix `S ∈ {±1}^{X × Y}` satisfies
`aᵀ S b ≤ σ ‖a‖ ‖b‖` for all real vectors (`σ` bounds its spectral norm), then
`signrank(S) ≥ √(|X| |Y|) / σ`.

The proof follows Forster: perturb a sign representation into general position, find weights
putting the row vectors in radial isotropic position (by minimizing
`log det(Σ_x e^{t_x} u_x u_xᵀ) - (r/N) Σ_x t_x`), and compare
`Σ_{x,y} |⟨û_x, v̂_y⟩| ≥ |X| |Y| / r` with `Σ_{x,y} S_{xy} ⟨û_x, v̂_y⟩ ≤ σ √(|X| |Y|)`.
-/

namespace NLQC.Math

open Matrix

section Congruence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Congruence to the identity**: a real positive definite matrix satisfies `B K Bᵀ = 1`
for some `B`. -/
theorem exists_mul_mul_transpose_eq_one {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    ∃ B : Matrix ι ι ℝ, B * K * Bᵀ = 1 := by
  have hH := hK.isHermitian
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hD := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hD
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  change star U * K * U = _ at hD
  rw [hst] at hD
  let d : ι → ℝ := fun i => (√(hH.eigenvalues i))⁻¹
  refine ⟨Matrix.diagonal d * Uᵀ, ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc diagonal d * Uᵀ * K * (U * diagonal d) = diagonal d * (Uᵀ * K * U) * diagonal d := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        have hpos := hK.eigenvalues_pos i
        simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, d]
        rw [mul_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- **Rank-one determinant update**: if `B A Bᵀ = 1` then
`det(A + c vvᵀ) = det A (1 + c ‖Bv‖²)`. -/
theorem det_add_smul_vecMulVec {A B : Matrix ι ι ℝ} (hBA : B * A * Bᵀ = 1) (c : ℝ)
    (v : ι → ℝ) :
    (A + c • vecMulVec v v).det = A.det * (1 + c * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v))) := by
  have hdet : B.det * A.det * B.det = 1 := by
    have := congrArg Matrix.det hBA
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hB : B.det ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul] at hdet
    exact zero_ne_one hdet
  have hupd : B * (A + c • vecMulVec v v) * Bᵀ =
      1 + replicateCol Unit (c • (B *ᵥ v)) * replicateRow Unit (B *ᵥ v) := by
    rw [Matrix.mul_add, Matrix.add_mul, hBA]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.transpose_apply,
      replicateCol_apply, replicateRow_apply, Fintype.sum_unique, Matrix.mulVec, dotProduct,
      smul_eq_mul, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 := congrArg Matrix.det hupd
  rw [det_one_add_replicateCol_mul_replicateRow, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose] at h2
  have h3 : (A + c • vecMulVec v v).det * (B.det * B.det) =
      A.det * (1 + c * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v))) * (B.det * B.det) := by
    rw [dotProduct_smul, smul_eq_mul] at h2
    calc _ = B.det * (A + c • vecMulVec v v).det * B.det := by ring
      _ = 1 + c * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := h2
      _ = _ := by linear_combination (-(1 + c * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)))) * hdet
  exact mul_right_cancel₀ (mul_ne_zero hB hB) h3

omit [DecidableEq ι] in
theorem dotProduct_self_nonneg (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

omit [Fintype ι] [DecidableEq ι] in
theorem posSemidef_smul_vecMulVec {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) :
    (c • vecMulVec v v).PosSemidef := by
  have := Matrix.posSemidef_vecMulVec_self_star v
  simpa using this.smul hc

/-- **Monotonicity under a rank-one update**: `det A ≤ det(A + c vvᵀ)` for positive definite
`A` and `c ≥ 0`. -/
theorem det_le_det_add_smul_vecMulVec {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (v : ι → ℝ) : A.det ≤ (A + c • vecMulVec v v).det := by
  obtain ⟨B, hB⟩ := exists_mul_mul_transpose_eq_one hA
  rw [det_add_smul_vecMulVec hB]
  have := hA.det_pos
  nlinarith [mul_nonneg hc (dotProduct_self_nonneg (B *ᵥ v))]

end Congruence

section Frame

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- The frame operator `Σ_x e^{t_x} u_x u_xᵀ`. -/
noncomputable def frameMatrix (u : X → Fin r → ℝ) (t : X → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ x, Real.exp (t x) • vecMulVec (u x) (u x)

/-- The partial frame operator `Σ_{x ∈ S} e^{t_x} u_x u_xᵀ`. -/
noncomputable def partialFrame (u : X → Fin r → ℝ) (t : X → ℝ) (S : Finset X) :
    Matrix (Fin r) (Fin r) ℝ :=
  ∑ x ∈ S, Real.exp (t x) • vecMulVec (u x) (u x)

/-- **General position**: every `r` of the vectors `u_x ∈ ℝ^r` are linearly independent. -/
def GeneralPosition (u : X → Fin r → ℝ) : Prop :=
  ∀ s : Fin r → X, Function.Injective s → (Matrix.of fun i j => u (s i) j).det ≠ 0

omit [Fintype X] in
theorem partialFrame_image (u : X → Fin r → ℝ) (t : X → ℝ) {s : Fin r → X}
    (hs : Function.Injective s) :
    partialFrame u t (Finset.univ.image s) =
      (Matrix.of fun i j => u (s i) j)ᵀ * diagonal (fun i => Real.exp (t (s i))) *
        Matrix.of fun i j => u (s i) j := by
  rw [partialFrame, Finset.sum_image fun a _ b _ h => hs h]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype X] in
theorem det_partialFrame_image (u : X → Fin r → ℝ) (t : X → ℝ) {s : Fin r → X}
    (hs : Function.Injective s) :
    (partialFrame u t (Finset.univ.image s)).det =
      (Matrix.of fun i j => u (s i) j).det ^ 2 * Real.exp (∑ i, t (s i)) := by
  rw [partialFrame_image u t hs, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Real.exp_sum]
  ring

omit [Fintype X] in
theorem posDef_partialFrame_image (u : X → Fin r → ℝ) (t : X → ℝ) {s : Fin r → X}
    (hs : Function.Injective s) (hW : (Matrix.of fun i j => u (s i) j).det ≠ 0) :
    (partialFrame u t (Finset.univ.image s)).PosDef := by
  rw [partialFrame_image u t hs, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.conjTranspose_mul_mul_same ?_ ?_
  · exact Matrix.posDef_diagonal_iff.mpr fun i => Real.exp_pos _
  · exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Ne.isUnit hW))

omit [Fintype X] in
/-- Adding points to a positive definite partial frame keeps it positive definite and does
not decrease its determinant. -/
theorem partialFrame_mono (u : X → Fin r → ℝ) (t : X → ℝ) {S : Finset X}
    (hS : (partialFrame u t S).PosDef) (D : Finset X) :
    (partialFrame u t (S ∪ D)).PosDef ∧
      (partialFrame u t S).det ≤ (partialFrame u t (S ∪ D)).det := by
  induction D using Finset.induction_on with
  | empty => simpa using hS
  | insert a D ha ih =>
    by_cases haS : a ∈ S ∪ D
    · rw [Finset.union_insert, Finset.insert_eq_of_mem haS]
      exact ih
    · have heq : partialFrame u t (S ∪ insert a D) =
          partialFrame u t (S ∪ D) + Real.exp (t a) • vecMulVec (u a) (u a) := by
        rw [partialFrame, partialFrame, Finset.union_insert, Finset.sum_insert haS, add_comm]
      rw [heq]
      exact ⟨ih.1.add_posSemidef (posSemidef_smul_vecMulVec (Real.exp_pos _).le _),
        ih.2.trans (det_le_det_add_smul_vecMulVec ih.1 (Real.exp_pos _).le _)⟩

omit [DecidableEq X] in
theorem frameMatrix_eq_partialFrame (u : X → Fin r → ℝ) (t : X → ℝ) :
    frameMatrix u t = partialFrame u t Finset.univ := rfl

/-- In general position with `r ≤ |X|`, the frame operator is positive definite and its
determinant is at least that of any `r`-point sub-frame. -/
theorem frameMatrix_posDef_and_le (u : X → Fin r → ℝ) (t : X → ℝ) {s : Fin r → X}
    (hs : Function.Injective s) (hW : (Matrix.of fun i j => u (s i) j).det ≠ 0) :
    (frameMatrix u t).PosDef ∧
      (Matrix.of fun i j => u (s i) j).det ^ 2 * Real.exp (∑ i, t (s i)) ≤
        (frameMatrix u t).det := by
  have h := partialFrame_mono u t (posDef_partialFrame_image u t hs hW) Finset.univ
  rw [Finset.union_eq_right.mpr (Finset.subset_univ _), ← frameMatrix_eq_partialFrame,
    det_partialFrame_image u t hs] at h
  exact h

end Frame

section Coercive

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The top `r` coordinates of a zero-sum vector** carry a fixed fraction of its maximum:
some `r`-set `S` has `(N - r) max t ≤ (N - 1) Σ_{x ∈ S} t_x`, `N = |X|`, `1 ≤ r < N`. -/
theorem exists_finset_card_sum_ge (t : X → ℝ) {r : ℕ} (hr1 : 1 ≤ r)
    (hrN : r < Fintype.card X) (hsum : ∑ x, t x = 0) {x0 : X} (hx0 : ∀ x, t x ≤ t x0) :
    ∃ S : Finset X, S.card = r ∧
      ((Fintype.card X : ℝ) - r) * t x0 ≤ ((Fintype.card X : ℝ) - 1) * ∑ x ∈ S, t x := by
  have hF : (Finset.univ.powersetCard r : Finset (Finset X)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; omega)
  obtain ⟨S, hSF, hSmax⟩ := Finset.exists_max_image _ (fun S : Finset X => ∑ x ∈ S, t x) hF
  have hScard : S.card = r := (Finset.mem_powersetCard.mp hSF).2
  refine ⟨S, hScard, ?_⟩
  -- exchange property of a maximizing set
  have hexch : ∀ x ∈ S, ∀ y ∉ S, t y ≤ t x := by
    intro x hx y hy
    have hmem : insert y (S.erase x) ∈ (Finset.univ.powersetCard r : Finset (Finset X)) := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx]
      omega
    have h := hSmax _ hmem
    rw [Finset.sum_insert (fun h => hy (Finset.mem_of_mem_erase h)),
      ← Finset.add_sum_erase S t hx] at h
    linarith
  set N : ℝ := (Fintype.card X : ℝ)
  set T := ∑ x ∈ S, t x
  have hNr : (r : ℝ) < N := Nat.cast_lt.mpr hrN
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hcompl : ∑ x ∈ Sᶜ, t x = -T := by
    have := Finset.sum_add_sum_compl S t
    rw [hsum] at this
    linarith
  have hcard_compl : ((Sᶜ).card : ℝ) = N - r := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S), hScard]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hM0 : 0 ≤ t x0 := by
    by_contra h
    have h' : t x0 < 0 := not_le.mp h
    have : ∑ x, t x < 0 := Finset.sum_neg (fun x _ => lt_of_le_of_lt (hx0 x) h')
      ⟨x0, Finset.mem_univ x0⟩
    linarith
  by_cases hx0S : x0 ∈ S
  · obtain ⟨xm, hxmS, hxm⟩ := Finset.exists_min_image S t hSne
    have h1 : T ≥ t x0 + (r - 1) * t xm := by
      have hle := Finset.card_nsmul_le_sum (S.erase x0) t (t xm)
        (fun x hx => hxm x (Finset.mem_of_mem_erase hx))
      rw [Finset.card_erase_of_mem hx0S, hScard, nsmul_eq_mul, Nat.cast_sub hr1,
        Nat.cast_one] at hle
      have := Finset.add_sum_erase S t hx0S
      linarith
    have h2 : -T ≤ (N - r) * t xm := by
      have hle := Finset.sum_le_card_nsmul (Sᶜ) t (t xm)
        (fun y hy => hexch xm hxmS y (Finset.mem_compl.mp hy))
      rw [nsmul_eq_mul, hcard_compl, hcompl] at hle
      exact hle
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ r - 1)]
  · have hge : ∀ x ∈ S, t x0 ≤ t x := fun x hx => hexch x hx x0 hx0S
    have h1 : (r : ℝ) * t x0 ≤ T := by
      have := Finset.card_nsmul_le_sum S t (t x0) hge
      rwa [hScard, nsmul_eq_mul] at this
    have hN0 : (0 : ℝ) ≤ N - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hN0,
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1) (by linarith : (0 : ℝ) ≤ N)) hM0]

end Coercive

section Potential

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- Forster's potential `log det(Σ_x e^{t_x} u_x u_xᵀ) - (r/N) Σ_x t_x`, `N = |X|`. -/
noncomputable def forsterPotential (u : X → Fin r → ℝ) (t : X → ℝ) : ℝ :=
  Real.log (frameMatrix u t).det - (r / Fintype.card X) * ∑ x, t x

/-- The matrix of the vectors `u_{s 0}, …, u_{s (r-1)}` (rows). -/
def pointMatrix (u : X → Fin r → ℝ) (s : Fin r → X) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => u (s i) j

omit [DecidableEq X] in
theorem exists_injective_of_le (h : r ≤ Fintype.card X) : ∃ s : Fin r → X, Function.Injective s :=
  ⟨(Fintype.equivFin X).symm ∘ Fin.castLE h,
    (Fintype.equivFin X).symm.injective.comp (Fin.castLE_injective h)⟩

theorem frameMatrix_posDef {u : X → Fin r → ℝ} (hgp : GeneralPosition u)
    (hrN : r ≤ Fintype.card X) (t : X → ℝ) : (frameMatrix u t).PosDef := by
  obtain ⟨s, hs⟩ := exists_injective_of_le hrN
  exact (frameMatrix_posDef_and_le u t hs (hgp s hs)).1

theorem forsterPotential_ge {u : X → Fin r → ℝ} {s : Fin r → X} (hs : Function.Injective s)
    (hW : (pointMatrix u s).det ≠ 0) (t : X → ℝ) :
    Real.log ((pointMatrix u s).det ^ 2) + ∑ i, t (s i) - (r / Fintype.card X) * ∑ x, t x ≤
      forsterPotential u t := by
  have h := (frameMatrix_posDef_and_le u t hs hW).2
  have hpos : 0 < (pointMatrix u s).det ^ 2 * Real.exp (∑ i, t (s i)) :=
    mul_pos (pow_pos (abs_pos.mpr hW) 2 |>.trans_eq (by rw [sq_abs])) (Real.exp_pos _)
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul (pow_ne_zero 2 hW) (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold forsterPotential
  exact sub_le_sub_right hlog _

omit [DecidableEq X] in
theorem frameMatrix_add_const (u : X → Fin r → ℝ) (t : X → ℝ) (c : ℝ) :
    frameMatrix u (fun x => t x + c) = Real.exp c • frameMatrix u t := by
  simp only [frameMatrix, Finset.smul_sum, smul_smul, Real.exp_add, mul_comm]

theorem forsterPotential_add_const {u : X → Fin r → ℝ} (hgp : GeneralPosition u)
    (hrN : r ≤ Fintype.card X) (hX : 0 < Fintype.card X) (t : X → ℝ) (c : ℝ) :
    forsterPotential u (fun x => t x + c) = forsterPotential u t := by
  have hdet := (frameMatrix_posDef hgp hrN t).det_pos
  unfold forsterPotential
  rw [frameMatrix_add_const, Matrix.det_smul, Fintype.card_fin, Real.log_mul
    (pow_ne_zero _ (Real.exp_pos _).ne') hdet.ne', Real.log_pow, Real.log_exp,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  field_simp
  ring

theorem continuous_forsterPotential {u : X → Fin r → ℝ} (hgp : GeneralPosition u)
    (hrN : r ≤ Fintype.card X) : Continuous (forsterPotential u) := by
  have hF : Continuous fun t : X → ℝ => frameMatrix u t := by
    unfold frameMatrix
    exact continuous_finsetSum _ fun x _ =>
      ((Real.continuous_exp.comp (continuous_apply x)).smul continuous_const)
  exact ((hF.matrix_det).log fun t => (frameMatrix_posDef hgp hrN t).det_pos.ne').sub
    (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_apply x))

omit [Fintype X] [DecidableEq X] in
/-- An `r`-element finset, enumerated. -/
theorem exists_injective_sum_eq (t : X → ℝ) {S : Finset X} (hS : S.card = r) :
    ∃ s : Fin r → X, Function.Injective s ∧ ∑ i, t (s i) = ∑ x ∈ S, t x := by
  let e : Fin r ≃ S := (finCongr hS.symm).trans S.equivFin.symm
  refine ⟨fun i => (e i : X), fun i j h => e.injective (Subtype.ext h), ?_⟩
  rw [← Finset.sum_coe_sort S t]
  exact Equiv.sum_comp e (fun y : S => t y)

/-- **Forster's potential attains its minimum** (vectors in general position, `1 ≤ r ≤ |X|`). -/
theorem exists_forall_forsterPotential_le {u : X → Fin r → ℝ} (hgp : GeneralPosition u)
    (hr : 1 ≤ r) (hrN : r ≤ Fintype.card X) :
    ∃ t₀ : X → ℝ, ∀ t, forsterPotential u t₀ ≤ forsterPotential u t := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le hr hrN
  set N : ℝ := (Fintype.card X : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.mpr hX
  have : Nonempty X := Fintype.card_pos_iff.mp hX
  rcases hrN.lt_or_eq with hlt | heq
  swap
  · -- `r = |X|`: the potential is constant
    obtain ⟨s, hs⟩ := exists_injective_of_le hrN
    have hsurj : Finset.univ.image s = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin, heq]
    have hconst : ∀ t, forsterPotential u t = Real.log ((pointMatrix u s).det ^ 2) := by
      intro t
      have hdet := det_partialFrame_image u t hs
      rw [hsurj, ← frameMatrix_eq_partialFrame] at hdet
      have hsum : ∑ i, t (s i) = ∑ x, t x := by
        rw [← Finset.sum_image fun a _ b _ h => hs h, hsurj]
      have hrN' : (r : ℝ) = N := by rw [hNdef, heq]
      unfold forsterPotential
      rw [hdet, Real.log_mul (pow_ne_zero 2 (hgp s hs)) (Real.exp_pos _).ne', Real.log_exp,
        hsum, ← hNdef, hrN', div_self hN.ne', one_mul, add_sub_cancel_right]
      rfl
    exact ⟨0, fun t => by rw [hconst, hconst]⟩
  -- `r < |X|`: coercivity on the zero-sum hyperplane and compactness
  set L := forsterPotential u
  set c₀ : ℝ := -∑ s : Fin r → X, |Real.log ((pointMatrix u s).det ^ 2)|
  have hc₀ : ∀ s : Fin r → X, c₀ ≤ Real.log ((pointMatrix u s).det ^ 2) := by
    intro s
    have := Finset.single_le_sum (f := fun s : Fin r → X =>
      |Real.log ((pointMatrix u s).det ^ 2)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    have h2 := neg_abs_le (Real.log ((pointMatrix u s).det ^ 2))
    simp only [c₀]
    linarith
  have hNr : (r : ℝ) < N := Nat.cast_lt.mpr hlt
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  -- the coercive lower bound on the hyperplane
  have hlow : ∀ t : X → ℝ, ∑ x, t x = 0 → ∀ x0, (∀ x, t x ≤ t x0) →
      (N - r) * t x0 ≤ (N - 1) * (L t - c₀) := by
    intro t ht x0 hx0
    obtain ⟨S, hS, hSt⟩ := exists_finset_card_sum_ge t hr hlt ht hx0
    obtain ⟨s, hs, hsum⟩ := exists_injective_sum_eq t hS
    have h := forsterPotential_ge hs (hgp s hs) t
    rw [ht, mul_zero, sub_zero, hsum] at h
    have := hc₀ s
    have hN1 : 0 ≤ N - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (show ∑ x ∈ S, t x ≤ L t - c₀ by linarith) hN1]
  set R : ℝ := (N - 1) * (L 0 - c₀) / (N - r)
  have hR0 : 0 ≤ R := by
    have h := hlow 0 (by simp) (Classical.arbitrary X) (fun _ => le_rfl)
    simp only [Pi.zero_apply, mul_zero] at h
    exact div_nonneg h (by linarith)
  -- sublevel points of the hyperplane lie in a box
  have hbox : ∀ t : X → ℝ, ∑ x, t x = 0 → L t ≤ L 0 → ∀ x, -((N - 1) * R) ≤ t x ∧ t x ≤ R := by
    intro t ht hL
    obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image Finset.univ t ⟨Classical.arbitrary X,
      Finset.mem_univ _⟩
    have hx0' : ∀ x, t x ≤ t x0 := fun x => hx0 x (Finset.mem_univ x)
    have h1 := hlow t ht x0 hx0'
    have hM : t x0 ≤ R := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    intro x
    refine ⟨?_, (hx0' x).trans hM⟩
    have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ x)
    have hrest : ∑ y ∈ Finset.univ.erase x, t y ≤ (N - 1) * R := by
      have := Finset.sum_le_card_nsmul (Finset.univ.erase x) t R
        (fun y _ => (hx0' y).trans hM)
      rwa [nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Nat.cast_sub hX, Nat.cast_one] at this
    linarith
  -- minimize on the compact part of the hyperplane
  set C : Set (X → ℝ) := {t | ∑ x, t x = 0} ∩ Set.pi Set.univ fun _ => Set.Icc (-((N - 1) * R)) R
  have hC : IsCompact C := by
    refine IsCompact.inter_left (isCompact_univ_pi fun _ => isCompact_Icc) ?_
    exact isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const
  have h0C : (0 : X → ℝ) ∈ C := by
    refine ⟨by simp, fun x _ => ⟨?_, hR0⟩⟩
    have : 0 ≤ (N - 1) * R := mul_nonneg (by linarith) hR0
    simp only [Pi.zero_apply]
    linarith
  obtain ⟨t₀, ht₀C, ht₀⟩ := hC.exists_isMinOn ⟨0, h0C⟩
    (continuous_forsterPotential hgp hrN).continuousOn
  refine ⟨t₀, fun t => ?_⟩
  set c := (∑ x, t x) / N
  set t' : X → ℝ := fun x => t x + -c
  have hLt : L t' = L t := forsterPotential_add_const hgp hrN hX t (-c)
  have ht' : ∑ x, t' x = 0 := by
    simp only [t', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
    field_simp
    ring
  rw [← hLt]
  by_cases hle : L t' ≤ L 0
  · have hb := hbox t' ht' hle
    exact ht₀ ⟨ht', fun x _ => hb x⟩
  · exact (ht₀ h0C).trans (le_of_lt (not_le.mp hle))

end Potential

section Isotropic

variable {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

theorem frameMatrix_add_single (u : X → Fin r → ℝ) (t : X → ℝ) (x : X) (s : ℝ) :
    frameMatrix u (t + Pi.single x s) =
      frameMatrix u t + ((Real.exp s - 1) * Real.exp (t x)) • vecMulVec (u x) (u x) := by
  classical
  have h : ∀ y, Real.exp ((t + Pi.single x s : X → ℝ) y) • vecMulVec (u y) (u y) =
      Real.exp (t y) • vecMulVec (u y) (u y) +
        (if y = x then ((Real.exp s - 1) * Real.exp (t x)) • vecMulVec (u x) (u x) else 0) := by
    intro y
    by_cases hy : y = x
    · subst hy
      simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte, Real.exp_add, ← add_smul]
      congr 1
      ring
    · simp [hy]
  simp only [frameMatrix, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- The first-order condition of a one-variable minimum: if
`log(1 + (eˢ - 1) a) - c s ≥ 0` for all `s`, then `a = c`. -/
theorem eq_of_log_one_add_ge {a c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ Real.log (1 + (Real.exp s - 1) * a) - c * s) : a = c := by
  set g : ℝ → ℝ := fun s => Real.log (1 + (Real.exp s - 1) * a) - c * s
  have hg0 : g 0 = 0 := by simp [g]
  have hmin : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    rw [hg0]
    exact h s
  have hder : HasDerivAt g (a - c) 0 := by
    have h1 : HasDerivAt (fun s => 1 + (Real.exp s - 1) * a) (Real.exp 0 * a) 0 :=
      (((Real.hasDerivAt_exp 0).sub_const 1).mul_const a).const_add 1
    have h2 := h1.log (by simp)
    have h3 := h2.sub ((hasDerivAt_id (0 : ℝ)).const_mul c)
    simp only [Real.exp_zero, one_mul, sub_self, zero_mul, add_zero, div_one, mul_one] at h3
    exact h3
  have := hmin.hasDerivAt_eq_zero hder
  linarith

/-- **Forster's radial isotropic position** (Forster 2002, Thm. 4.1): vectors `u_x ∈ ℝ^r` in
general position, `1 ≤ r ≤ |X|`, admit weights `w > 0` and an invertible `B` with
`Σ_x w_x (Bu_x)(Bu_x)ᵀ = 1` and `w_x ‖Bu_x‖² = r/|X|` for every `x`. -/
theorem exists_radial_isotropic {u : X → Fin r → ℝ} (hgp : GeneralPosition u) (hr : 1 ≤ r)
    (hrN : r ≤ Fintype.card X) :
    ∃ (w : X → ℝ) (B : Matrix (Fin r) (Fin r) ℝ), (∀ x, 0 < w x) ∧ B.det ≠ 0 ∧
      ∑ x, w x • vecMulVec (B *ᵥ u x) (B *ᵥ u x) = 1 ∧
      ∀ x, w x * ((B *ᵥ u x) ⬝ᵥ (B *ᵥ u x)) = r / Fintype.card X := by
  have hX : 0 < Fintype.card X := lt_of_lt_of_le hr hrN
  obtain ⟨t₀, ht₀⟩ := exists_forall_forsterPotential_le hgp hr hrN
  set K := frameMatrix u t₀
  have hK := frameMatrix_posDef hgp hrN t₀
  obtain ⟨B, hB⟩ := exists_mul_mul_transpose_eq_one hK
  have hdetB : B.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨fun x => Real.exp (t₀ x), B, fun x => Real.exp_pos _, hdetB, ?_, fun x => ?_⟩
  · have : ∀ x, Real.exp (t₀ x) • vecMulVec (B *ᵥ u x) (B *ᵥ u x) =
        B * (Real.exp (t₀ x) • vecMulVec (u x) (u x)) * Bᵀ := by
      intro x
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.vecMul_transpose]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum]
    exact hB
  · set a := Real.exp (t₀ x) * ((B *ᵥ u x) ⬝ᵥ (B *ᵥ u x))
    apply eq_of_log_one_add_ge
    intro s
    have hmin := ht₀ (t₀ + Pi.single x s)
    have hdet : (frameMatrix u (t₀ + Pi.single x s)).det = K.det * (1 + (Real.exp s - 1) * a) := by
      rw [frameMatrix_add_single, det_add_smul_vecMulVec hB]
      congr 2
      simp only [a]
      ring
    have hKpos := hK.det_pos
    have hpos : 0 < 1 + (Real.exp s - 1) * a := by
      have h' := (frameMatrix_posDef hgp hrN (t₀ + Pi.single x s)).det_pos
      rw [hdet] at h'
      exact pos_of_mul_pos_right h' hKpos.le
    have hsum : ∑ y, (t₀ + Pi.single x s : X → ℝ) y = ∑ y, t₀ y + s := by
      simp [Finset.sum_add_distrib]
    unfold forsterPotential at hmin
    rw [hdet, Real.log_mul hKpos.ne' hpos.ne', hsum] at hmin
    linarith

end Isotropic

section Perturb

variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}

/-- Vandermonde points `w_x = (1, a_x, a_x², …)`, `a_x` the index of `x`. -/
noncomputable def vandermondePoints (X : Type*) [Fintype X] (r : ℕ) : X → Fin r → ℝ :=
  fun x i => ((Fintype.equivFin X x : ℕ) : ℝ) ^ (i : ℕ)

theorem det_pointMatrix_vandermondePoints {s : Fin r → X} (hs : Function.Injective s) :
    (pointMatrix (vandermondePoints X r) s).det ≠ 0 := by
  have h : pointMatrix (vandermondePoints X r) s =
      Matrix.vandermonde fun i => ((Fintype.equivFin X (s i) : ℕ) : ℝ) := by
    ext i j
    simp [pointMatrix, vandermondePoints, Matrix.vandermonde_apply]
  rw [h, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hij' : ((Fintype.equivFin X (s i) : ℕ) : ℝ) = ((Fintype.equivFin X (s j) : ℕ) : ℝ) := hij
  exact hs ((Fintype.equivFin X).injective (Fin.ext (Nat.cast_injective hij')))

/-- The polynomial `det(U_s + τ W_s)` in `τ`. -/
noncomputable def perturbPoly (U W : X → Fin r → ℝ) (s : Fin r → X) : Polynomial ℝ :=
  Matrix.det ((Polynomial.X : Polynomial ℝ) • (pointMatrix W s).map Polynomial.C +
    (pointMatrix U s).map Polynomial.C)

omit [Fintype X] in
theorem eval_perturbPoly (U W : X → Fin r → ℝ) (s : Fin r → X) (τ : ℝ) :
    (perturbPoly U W s).eval τ = (pointMatrix (fun x => U x + τ • W x) s).det := by
  rw [perturbPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, pointMatrix, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply]
  ring

theorem perturbPoly_ne_zero (U : X → Fin r → ℝ) {s : Fin r → X} (hs : Function.Injective s) :
    perturbPoly U (vandermondePoints X r) s ≠ 0 := by
  intro h
  have := Polynomial.coeff_det_X_add_C_card (pointMatrix (vandermondePoints X r) s)
    (pointMatrix U s)
  rw [← perturbPoly, h, Polynomial.coeff_zero] at this
  exact det_pointMatrix_vandermondePoints hs this.symm

/-- **Perturbation into general position**: if `⟨U_x, V_y⟩ ≠ 0` for all `x, y`, a small
perturbation `U'` of the `U_x` is in general position and has `⟨U'_x, V_y⟩` of the same sign. -/
theorem exists_generalPosition_sign (U : X → Fin r → ℝ) (V : Y → Fin r → ℝ)
    (hUV : ∀ x y, U x ⬝ᵥ V y ≠ 0) :
    ∃ U' : X → Fin r → ℝ, GeneralPosition U' ∧ ∀ x y, 0 < (U' x ⬝ᵥ V y) * (U x ⬝ᵥ V y) := by
  classical
  set W := vandermondePoints X r
  obtain ⟨τ₀, hτ₀, hτ₀lt⟩ := exists_pos_lt_of_finite (fun _ : X × Y => True)
    (fun p => |U p.1 ⬝ᵥ V p.2| / (|W p.1 ⬝ᵥ V p.2| + 1))
    (fun p _ => div_pos (abs_pos.mpr (hUV p.1 p.2)) (by positivity))
  set bad : Finset ℝ := Finset.univ.biUnion fun s : Fin r → X => (perturbPoly U W s).roots.toFinset
  obtain ⟨τ, hτ, hτbad⟩ := (Set.Ioo_infinite hτ₀).exists_notMem_finset bad
  refine ⟨fun x => U x + τ • W x, fun s hs => ?_, fun x y => ?_⟩
  · intro h0
    apply hτbad
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (perturbPoly_ne_zero U hs),
      Polynomial.IsRoot, eval_perturbPoly]
    exact h0
  · have hlt := hτ₀lt (x, y) trivial
    have hA := abs_pos.mpr (hUV x y)
    have hτB : τ * |W x ⬝ᵥ V y| < |U x ⬝ᵥ V y| := by
      rw [lt_div_iff₀ (by positivity)] at hlt
      nlinarith [hτ.1, hτ.2, abs_nonneg (W x ⬝ᵥ V y)]
    have hdot : (U x + τ • W x) ⬝ᵥ V y = U x ⬝ᵥ V y + τ * (W x ⬝ᵥ V y) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hdot]
    have h1 : |τ * (W x ⬝ᵥ V y)| < |U x ⬝ᵥ V y| := by
      rw [abs_mul, abs_of_pos hτ.1]
      exact hτB
    rcases lt_or_gt_of_ne (hUV x y) with hneg | hpos
    · have : U x ⬝ᵥ V y + τ * (W x ⬝ᵥ V y) < 0 := by
        rw [abs_of_neg hneg] at h1
        linarith [le_abs_self (τ * (W x ⬝ᵥ V y))]
      nlinarith
    · have : 0 < U x ⬝ᵥ V y + τ * (W x ⬝ᵥ V y) := by
        rw [abs_of_pos hpos] at h1
        linarith [neg_abs_le (τ * (W x ⬝ᵥ V y))]
      nlinarith

end Perturb

section Inequality

variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}

omit [Fintype X] in
theorem dotProduct_frame_mulVec (w : X → ℝ) (p : X → Fin r → ℝ) (q : Fin r → ℝ) [Fintype X] :
    q ⬝ᵥ ((∑ x, w x • vecMulVec (p x) (p x)) *ᵥ q) = ∑ x, w x * (p x ⬝ᵥ q) ^ 2 := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, op_smul_eq_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dotProduct_comm (p x) q]
  ring

theorem abs_dotProduct_le_sqrt (a b : Fin r → ℝ) :
    |a ⬝ᵥ b| ≤ √(a ⬝ᵥ a) * √(b ⬝ᵥ b) := by
  have hsq : ∀ v : Fin r → ℝ, v ⬝ᵥ v = ∑ i, v i ^ 2 := fun v => by
    simp [dotProduct, sq]
  rw [abs_le]
  constructor
  · have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -a i) b
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at this
    rw [hsq a, hsq b]
    simp only [dotProduct] at this ⊢
    linarith
  · have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
    rw [hsq a, hsq b]
    exact this

/-- **Forster's counting inequality**: radially isotropic `p_x` (weights `w`, frame `1`,
`w_x ‖p_x‖² = r/N`) and vectors `q_y` whose inner products have the signs of `S_f` force
`√(NM) ≤ σ r`. -/
theorem forster_core [Nonempty X] [Nonempty Y] (hr : 0 < r) (f : X → Y → Bool) {σ : ℝ}
    (hσ : ∀ (a : X → ℝ) (b : Y → ℝ), ∑ x, ∑ y, signMatrix f x y * a x * b y ≤
      σ * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2))
    (p : X → Fin r → ℝ) (q : Y → Fin r → ℝ) (w : X → ℝ) (hw : ∀ x, 0 < w x)
    (hframe : ∑ x, w x • vecMulVec (p x) (p x) = 1)
    (hnorm : ∀ x, w x * (p x ⬝ᵥ p x) = r / Fintype.card X)
    (hsign : ∀ x y, 0 < signMatrix f x y * (p x ⬝ᵥ q y)) :
    √((Fintype.card X : ℝ) * Fintype.card Y) ≤ σ * r := by
  set N : ℝ := (Fintype.card X : ℝ)
  set M : ℝ := (Fintype.card Y : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hS : ∀ x y, signMatrix f x y = 1 ∨ signMatrix f x y = -1 := fun x y => by
    unfold signMatrix; simp only [Matrix.of_apply]; split_ifs <;> simp
  -- norms
  have hpp : ∀ x, 0 < p x ⬝ᵥ p x := fun x => by
    have h := hnorm x
    have : 0 < (r : ℝ) / N := div_pos hrR hN
    nlinarith [hw x]
  have hqq : ∀ y, 0 < q y ⬝ᵥ q y := fun y => by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hne : q y ≠ 0 := fun h0 => by
      have := hsign x y
      rw [h0, dotProduct_zero, mul_zero] at this
      exact lt_irrefl 0 this
    exact lt_of_le_of_ne (dotProduct_self_nonneg _) (fun h => hne
      (dotProduct_self_eq_zero.mp h.symm))
  set np : X → ℝ := fun x => √(p x ⬝ᵥ p x)
  set nq : Y → ℝ := fun y => √(q y ⬝ᵥ q y)
  have hnp : ∀ x, 0 < np x := fun x => Real.sqrt_pos.mpr (hpp x)
  have hnq : ∀ y, 0 < nq y := fun y => Real.sqrt_pos.mpr (hqq y)
  set a : Fin r → X → ℝ := fun i x => p x i / np x
  set b : Fin r → Y → ℝ := fun i y => q y i / nq y
  set c : X → Y → ℝ := fun x y => (p x ⬝ᵥ q y) / (np x * nq y)
  have hc : ∀ x y, c x y = ∑ i, a i x * b i y := fun x y => by
    simp only [c, a, b, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  -- `S_xy c_xy ≥ c_xy²`
  have hcabs : ∀ x y, |c x y| ≤ 1 := fun x y => by
    simp only [c, abs_div, abs_mul, abs_of_pos (hnp x), abs_of_pos (hnq y)]
    rw [div_le_one (mul_pos (hnp x) (hnq y))]
    exact abs_dotProduct_le_sqrt _ _
  have hSc : ∀ x y, c x y ^ 2 ≤ signMatrix f x y * c x y := fun x y => by
    have hpos : 0 < signMatrix f x y * c x y := by
      simp only [c, mul_div_assoc']
      exact div_pos (hsign x y) (mul_pos (hnp x) (hnq y))
    have habs : signMatrix f x y * c x y = |c x y| := by
      rcases hS x y with h | h
      · rw [h, one_mul] at hpos ⊢
        exact (abs_of_pos hpos).symm
      · rw [h, neg_one_mul] at hpos ⊢
        exact (abs_of_neg (neg_pos.mp hpos)).symm
    rw [habs, ← sq_abs]
    nlinarith [hcabs x y, abs_nonneg (c x y)]
  -- `Σ_x c_xy² = N/r`
  have hcol : ∀ y, ∑ x, c x y ^ 2 = N / r := fun y => by
    have hframe' := dotProduct_frame_mulVec w p (q y)
    rw [hframe, Matrix.one_mulVec] at hframe'
    have : ∀ x, c x y ^ 2 = N / r / (q y ⬝ᵥ q y) * (w x * (p x ⬝ᵥ q y) ^ 2) := fun x => by
      simp only [c, div_pow, mul_pow, np, nq, Real.sq_sqrt (hpp x).le,
        Real.sq_sqrt (hqq y).le]
      have hpx : p x ⬝ᵥ p x = r / N / w x := by
        rw [← hnorm x]
        field_simp [(hw x).ne']
      rw [hpx]
      have hq := (hqq y).ne'
      field_simp [(hw x).ne', hrR.ne', hN.ne']
    rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, ← hframe']
    field_simp [(hqq y).ne']
  have hlow : M * (N / r) ≤ ∑ x, ∑ y, signMatrix f x y * c x y := by
    calc M * (N / r) = ∑ y, ∑ x, c x y ^ 2 := by
          rw [Finset.sum_congr rfl fun y _ => hcol y, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ ≤ ∑ y, ∑ x, signMatrix f x y * c x y :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hSc x y
      _ = _ := Finset.sum_comm
  -- the spectral bound, coordinate by coordinate
  have hrow : ∀ x, ∑ i, a i x ^ 2 = 1 := fun x => by
    simp only [a, div_pow]
    rw [← Finset.sum_div, div_eq_one_iff_eq (pow_ne_zero 2 (hnp x).ne'), Real.sq_sqrt (hpp x).le]
    simp [dotProduct, sq]
  have hrowq : ∀ y, ∑ i, b i y ^ 2 = 1 := fun y => by
    simp only [b, div_pow]
    rw [← Finset.sum_div, div_eq_one_iff_eq (pow_ne_zero 2 (hnq y).ne'), Real.sq_sqrt (hqq y).le]
    simp [dotProduct, sq]
  have hup : ∑ x, ∑ y, signMatrix f x y * c x y ≤
      σ * ∑ i, √(∑ x, a i x ^ 2) * √(∑ y, b i y ^ 2) := by
    calc ∑ x, ∑ y, signMatrix f x y * c x y =
        ∑ i, ∑ x, ∑ y, signMatrix f x y * a i x * b i y := by
          simp only [hc, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ i, σ * √(∑ x, a i x ^ 2) * √(∑ y, b i y ^ 2) :=
          Finset.sum_le_sum fun i _ => hσ (a i) (b i)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hCS : ∑ i, √(∑ x, a i x ^ 2) * √(∑ y, b i y ^ 2) ≤ √N * √M := by
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun i => ∑ x, a i x ^ 2)
      (g := fun i => ∑ y, b i y ^ 2) (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.sum_comm (f := fun i x => a i x ^ 2), Finset.sum_comm (f := fun i y => b i y ^ 2),
      Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_congr rfl fun y _ => hrowq y] at h
    simpa [N, M] using h
  have hT0 : 0 ≤ ∑ i, √(∑ x, a i x ^ 2) * √(∑ y, b i y ^ 2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hMN : 0 < M * (N / r) := mul_pos hM (div_pos hN hrR)
  have hσpos : 0 < σ := by
    by_contra hσ0
    have : σ * ∑ i, √(∑ x, a i x ^ 2) * √(∑ y, b i y ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hσ0) hT0
    linarith
  have hmain : M * (N / r) ≤ σ * (√N * √M) :=
    hlow.trans (hup.trans (mul_le_mul_of_nonneg_left hCS hσpos.le))
  rw [Real.sqrt_mul hN.le]
  have hsN := Real.sq_sqrt hN.le
  have hsM := Real.sq_sqrt hM.le
  have hpos : 0 < √N * √M := mul_pos (Real.sqrt_pos.mpr hN) (Real.sqrt_pos.mpr hM)
  have e1 : (r : ℝ) * (M * (N / r)) = (√N * √M) * (√N * √M) := by
    rw [show (√N * √M) * (√N * √M) = √N ^ 2 * √M ^ 2 by ring, hsN, hsM]
    field_simp
  have h1 : (√N * √M) * (√N * √M) ≤ (σ * r) * (√N * √M) := by
    have := mul_le_mul_of_nonneg_left hmain hrR.le
    rw [e1] at this
    linarith
  exact le_of_mul_le_mul_right h1 hpos

end Inequality

section Main

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem dotProduct_mulVec_inv_transpose {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : B.det ≠ 0)
    (a b : Fin r → ℝ) : (B *ᵥ a) ⬝ᵥ ((B⁻¹)ᵀ *ᵥ b) = a ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    Matrix.nonsing_inv_mul B (Ne.isUnit hB), one_mulVec]

/-- **Forster's theorem** (J. Forster, JCSS 65 (2002), Thm. 2.2): if `aᵀ S_f b ≤ σ ‖a‖ ‖b‖` for
all real vectors `a, b`, then `√(|X| |Y|) ≤ σ · signrank(S_f)`. -/
theorem sqrt_card_mul_le_signRank [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {σ : ℝ}
    (hσ : ∀ (a : X → ℝ) (b : Y → ℝ), ∑ x, ∑ y, signMatrix f x y * a x * b y ≤
      σ * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2)) :
    √((Fintype.card X : ℝ) * Fintype.card Y) ≤ σ * signRank f := by
  classical
  obtain ⟨A, hA, hrank⟩ := exists_signRank f
  set r := signRank f
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_of_rank_le (A := A) (N := r) hrank.le
  set u : X → Fin r → ℝ := fun x i => U x i
  set v : Y → Fin r → ℝ := fun y i => V i y
  have hAuv : ∀ x y, A x y = u x ⬝ᵥ v y := fun x y => by
    rw [hUV, Matrix.mul_apply]
    rfl
  have hne : ∀ x y, u x ⬝ᵥ v y ≠ 0 := fun x y => by
    rw [← hAuv]
    cases hf : f x y
    · exact ((hA x y).2 hf).ne
    · exact ((hA x y).1 hf).ne'
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨y⟩ := ‹Nonempty Y›
      exfalso
      apply hne x y
      simp only [dotProduct]
      exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    · exact hpos
  have hrN : r ≤ Fintype.card X := hrank ▸ rank_le_card_height A
  obtain ⟨u', hgp, hsgn⟩ := exists_generalPosition_sign u v hne
  obtain ⟨w, B, hw, hB, hframe, hnorm⟩ := exists_radial_isotropic hgp hr hrN
  refine forster_core hr f hσ (fun x => B *ᵥ u' x) (fun y => (B⁻¹)ᵀ *ᵥ v y) w hw hframe hnorm
    fun x y => ?_
  rw [dotProduct_mulVec_inv_transpose hB]
  have h1 := hsgn x y
  rw [← hAuv] at h1
  unfold signMatrix
  simp only [Matrix.of_apply]
  cases hf : f x y
  · have hA0 := (hA x y).2 hf
    have : u' x ⬝ᵥ v y < 0 := by nlinarith
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · have hA0 := (hA x y).1 hf
    have : 0 < u' x ⬝ᵥ v y := by nlinarith
    simp only [↓reduceIte, one_mul]
    exact this

end Main

section InnerProduct

/-- The inner-product function `IP_n(x, y) = Σ_i x_i y_i mod 2` (`true` for `1`). -/
def innerProduct (n : ℕ) (x y : Fin n → ZMod 2) : Bool := decide (x ⬝ᵥ y = 1)

/-- The character `χ(z) = (-1)^z` of `ZMod 2`. -/
def zmodTwoChar (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem zmod_two_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    ∑ t, g t = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

theorem zmodTwoChar_add (a b : ZMod 2) :
    zmodTwoChar (a + b) = zmodTwoChar a * zmodTwoChar b := by
  rcases zmod_two_cases' a with rfl | rfl <;> rcases zmod_two_cases' b with rfl | rfl <;>
    simp [zmodTwoChar, show (1 : ZMod 2) + 1 = 0 by decide]

theorem zmodTwoChar_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    zmodTwoChar (∑ i ∈ s, g i) = ∏ i ∈ s, zmodTwoChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodTwoChar]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodTwoChar_add, ih]

/-- **Character orthogonality**: `Σ_x (-1)^{x · z} = 2ⁿ [z = 0]`. -/
theorem sum_zmodTwoChar_dotProduct (n : ℕ) (z : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, zmodTwoChar (x ⬝ᵥ z) = if z = 0 then 2 ^ n else 0 := by
  simp only [dotProduct, zmodTwoChar_sum]
  rw [← Fintype.prod_sum (fun i (t : ZMod 2) => zmodTwoChar (t * z i))]
  have h : ∀ c : ZMod 2, ∑ t : ZMod 2, zmodTwoChar (t * c) = if c = 0 then 2 else 0 := by
    intro c
    rw [sum_zmod_two]
    rcases zmod_two_cases' c with rfl | rfl <;> norm_num [zmodTwoChar]
  simp only [h, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp [funext_iff]

theorem signMatrix_innerProduct (n : ℕ) (x y : Fin n → ZMod 2) :
    signMatrix (innerProduct n) x y = -zmodTwoChar (x ⬝ᵥ y) := by
  unfold signMatrix innerProduct zmodTwoChar
  rcases zmod_two_cases' (x ⬝ᵥ y) with h | h <;> simp [h]

/-- **The Hadamard bound**: `aᵀ S_{IP_n} b ≤ 2^{n/2} ‖a‖ ‖b‖`. -/
theorem innerProduct_bilinear_le (n : ℕ) (a b : (Fin n → ZMod 2) → ℝ) :
    ∑ x, ∑ y, signMatrix (innerProduct n) x y * a x * b y ≤
      √(2 ^ n) * √(∑ x, a x ^ 2) * √(∑ y, b y ^ 2) := by
  set Hb : (Fin n → ZMod 2) → ℝ := fun x => ∑ y, zmodTwoChar (x ⬝ᵥ y) * b y
  have hL : ∑ x, ∑ y, signMatrix (innerProduct n) x y * a x * b y = ∑ x, (-a x) * Hb x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Hb, signMatrix_innerProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hHb : ∑ x, Hb x ^ 2 = 2 ^ n * ∑ y, b y ^ 2 := by
    have hchar : ∀ x y y' : Fin n → ZMod 2,
        zmodTwoChar (x ⬝ᵥ y) * zmodTwoChar (x ⬝ᵥ y') = zmodTwoChar (x ⬝ᵥ (y + y')) := by
      intro x y y'
      rw [dotProduct_add, zmodTwoChar_add]
    have hzero : ∀ y y' : Fin n → ZMod 2, (y + y' = 0 ↔ y' = y) := by
      intro y y'
      rw [add_eq_zero_iff_eq_neg']
      constructor
      · intro h; rw [h]; funext i; exact ZMod.neg_eq_self_mod_two (y i)
      · intro h; rw [h]; funext i; exact (ZMod.neg_eq_self_mod_two (y i)).symm
    calc ∑ x, Hb x ^ 2 = ∑ y, ∑ y', b y * b y' * ∑ x, zmodTwoChar (x ⬝ᵥ (y + y')) := by
          simp only [Hb, sq]
          simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => ?_
          rw [← hchar]
          ring
      _ = 2 ^ n * ∑ y, b y ^ 2 := by
          simp only [sum_zmodTwoChar_dotProduct, hzero, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
  rw [hL]
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => -a x) Hb).trans ?_
  simp only [neg_sq, hHb]
  rw [Real.sqrt_mul (by positivity)]
  ring_nf
  rfl

/-- **Forster's bound for the inner product** (`eq:forster-ip`):
`signrank(S_{IP_n}) ≥ 2^{n/2}`. -/
theorem sqrt_two_pow_le_signRank_innerProduct (n : ℕ) :
    √(2 ^ n : ℝ) ≤ signRank (innerProduct n) := by
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = 2 ^ n := by
    simp [ZMod.card]
  have h := sqrt_card_mul_le_signRank (innerProduct n) (innerProduct_bilinear_le n)
  rw [hcard, Real.sqrt_mul_self (by positivity)] at h
  have hs : 0 < √(2 ^ n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 ^ n by positivity)
  nlinarith

end InnerProduct

end NLQC.Math
