module

public import NLQC.Core.Unitaries.MagicBasis
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

@[expose] public section

/-!
# Symmetric unitaries are diagonalized by real orthogonal matrices

For a unitary `W` with `Wᵀ = W`, the real and imaginary parts are commuting real
symmetric matrices, so a common orthonormal eigenbasis gives
`W = O D Oᵀ` with `O` real orthogonal and `D` diagonal unitary.
-/

namespace NLQC.Core

open Matrix Module.End

/-- Commuting real symmetric matrices have a common orthonormal eigenbasis. -/
theorem exists_orthogonal_simultaneous_diag {m : ℕ} {X Y : Matrix (Fin m) (Fin m) ℝ}
    (hX : Xᵀ = X) (hY : Yᵀ = Y) (hXY : X * Y = Y * X) :
    ∃ (O : Matrix (Fin m) (Fin m) ℝ) (μ ν : Fin m → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      X * O = O * diagonal μ ∧ Y * O = O * diagonal ν := by
  have hA : (toEuclideanLin X).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hX])
  have hB : (toEuclideanLin Y).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hY])
  have hAB : Commute (toEuclideanLin X) (toEuclideanLin Y) := by
    change toEuclideanLin X * toEuclideanLin Y = toEuclideanLin Y * toEuclideanLin X
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← toLpLin_mul_same, ← toLpLin_mul_same,
      hXY]
  classical
  set V : ℝ × ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    fun i => eigenspace (toEuclideanLin X) i.2 ⊓ eigenspace (toEuclideanLin Y) i.1
  have hV0 : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hA hB hAB
  let _ : Fintype {i // V i ≠ ⊥} := hV0.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hV : DirectSum.IsInternal (fun i : {i // V i ≠ ⊥} => V i) :=
    DirectSum.isInternal_ne_bot_iff.mpr hV0
  have hV' := (LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB).comp
    (Subtype.val_injective (p := fun i => V i ≠ ⊥))
  have hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
  set b := hV.subordinateOrthonormalBasis hn hV'
  set idx := fun a => (hV.subordinateOrthonormalBasisIndex hn a hV').val
  have hmem : ∀ a, b a ∈ eigenspace (toEuclideanLin X) (idx a).2 ⊓
      eigenspace (toEuclideanLin Y) (idx a).1 := fun a =>
    hV.subordinateOrthonormalBasis_subordinate hn a hV'
  set O := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix b with hOdef
  have hO := OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary
    (EuclideanSpace.basisFun (Fin m) ℝ) b
  have hOt : star O = Oᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hOent : ∀ i a, O i a = (b a).ofLp i := fun i a => by
    rw [hOdef, Module.Basis.toMatrix_apply]; simp
  refine ⟨O, fun a => (idx a).2, fun a => (idx a).1, ?_, ?_, ?_, ?_⟩
  · rw [← hOt]; exact mem_unitaryGroup_iff'.mp hO
  · rw [← hOt]; exact mem_unitaryGroup_iff.mp hO
  · ext i a
    have h := (mem_eigenspace_iff.mp (hmem a).1)
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp i) h
    simp only [toLpLin_apply] at h'
    simp only [Matrix.mul_apply, hOent, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm]
    simpa [Matrix.mulVec, dotProduct] using h'
  · ext i a
    have h := (mem_eigenspace_iff.mp (hmem a).2)
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp i) h
    simp only [toLpLin_apply] at h'
    simp only [Matrix.mul_apply, hOent, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm]
    simpa [Matrix.mulVec, dotProduct] using h'

/-- **Symmetric unitaries.** If `Wᵀ = W` is unitary, then `W = O D Oᵀ` with `O`
real orthogonal and `D` diagonal unitary. -/
theorem exists_orthogonal_diag_of_symm_unitary {m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ}
    (hs : Wᵀ = W) (hu : W ∈ unitaryGroup (Fin m) ℂ) :
    ∃ (O : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℂ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      (∀ a, star (d a) * d a = 1) ∧ W = O.map (↑) * diagonal d * Oᵀ.map (↑) := by
  set X : Matrix (Fin m) (Fin m) ℝ := W.map Complex.re
  set Y : Matrix (Fin m) (Fin m) ℝ := W.map Complex.im
  have hsym : ∀ i j, W j i = W i j := fun i j => by
    rw [← transpose_apply W i j, hs]
  have hX : Xᵀ = X := by ext i j; simp [X, hsym]
  have hY : Yᵀ = Y := by ext i j; simp [Y, hsym]
  have hXY : X * Y = Y * X := by
    have h1 := mem_unitaryGroup_iff.mp hu
    ext i j
    have h := congrArg Complex.im (congrFun (congrFun h1 i) j)
    simp only [Matrix.mul_apply, star_apply, Complex.im_sum, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, X, Y, Matrix.map_apply]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have h0 : (if i = j then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
    rw [h0] at h
    rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsym j k]
    ring
  obtain ⟨O, μ, ν, hO1, hO2, hXO, hYO⟩ := exists_orthogonal_simultaneous_diag hX hY hXY
  have hXd : X = O * diagonal μ * Oᵀ := by
    rw [← hXO, Matrix.mul_assoc, hO2, Matrix.mul_one]
  have hYd : Y = O * diagonal ν * Oᵀ := by
    rw [← hYO, Matrix.mul_assoc, hO2, Matrix.mul_one]
  set d : Fin m → ℂ := fun a => (μ a : ℂ) + (ν a : ℂ) * Complex.I
  have hW : W = O.map (↑) * diagonal d * Oᵀ.map (↑) := by
    ext i j
    have hx := congrFun (congrFun hXd i) j
    have hy := congrFun (congrFun hYd i) j
    simp only [X, Y, Matrix.map_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, transpose_apply] at hx hy
    simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.map_apply, transpose_apply, d]
    rw [← Complex.re_add_im (W i j), hx, hy]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  refine ⟨O, d, hO1, hO2, fun a => ?_, hW⟩
  have hOc : (Oᵀ.map ((↑) : ℝ → ℂ)) * O.map (↑) = 1 := by
    have e : (Oᵀ * O).map ((↑) : ℝ → ℂ) = Oᵀ.map (↑) * O.map (↑) := by
      ext i j; simp [Matrix.mul_apply]
    rw [← e, hO1]; ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hD : diagonal d = Oᵀ.map (↑) * W * O.map (↑) := by
    rw [hW]
    calc diagonal d = (Oᵀ.map ((↑) : ℝ → ℂ) * O.map (↑)) * diagonal d *
          (Oᵀ.map (↑) * O.map (↑)) := by rw [hOc, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hOu : O.map ((↑) : ℝ → ℂ) ∈ unitaryGroup (Fin m) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    rw [show (O.map ((↑) : ℝ → ℂ))ᴴ = Oᵀ.map (↑) by ext i j; simp [conjTranspose_apply]]
    exact hOc
  have hDu : diagonal d ∈ unitaryGroup (Fin m) ℂ := by
    rw [hD]
    refine mul_mem (mul_mem ?_ hu) hOu
    rw [show Oᵀ.map ((↑) : ℝ → ℂ) = star (O.map (↑)) by
      rw [star_eq_conjTranspose]; ext i j; simp [conjTranspose_apply]]
    exact Unitary.star_mem hOu
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hDu) a) a
  simpa [star_eq_conjTranspose, diagonal_conjTranspose, Matrix.one_apply] using h

end NLQC.Core
