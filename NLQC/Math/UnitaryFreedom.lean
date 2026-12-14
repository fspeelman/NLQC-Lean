module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Unitary freedom of finite-dimensional purifications

Two families of vectors with the same Gram matrix differ by a unitary: if
`X Y : Matrix S T ℂ` satisfy `Xᴴ X = Yᴴ Y`, then `U X = Y` for some unitary `U` on `S`
(`exists_unitary_mul_eq_of_gram_eq`). The map `X w ↦ Y w` is a well-defined linear isometry
on the column space of `X`, and `LinearIsometry.extend` extends it to `ℂ^S`.

For bipartite vectors this is the finite-dimensional uniqueness of purifications (the
Schmidt-decomposition consequence of Uhlmann's theorem): if `x, y : S × T → ℂ` have the same
reduced state on `T`, tested against all operators `N` on `T`, then `(U ⊗ 1) x = y` for a
unitary `U` on `S` (`exists_unitary_kron_one_mulVec_eq`); symmetrically for the second factor
(`exists_unitary_one_kron_mulVec_eq`).
-/

namespace NLQC.Math

open Matrix WithLp
open scoped Kronecker

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- A square matrix preserving all sesquilinear pairings is unitary. -/
theorem mem_unitaryGroup_of_dotProduct {U : Matrix S S ℂ}
    (h : ∀ a b : S → ℂ, star (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = star a ⬝ᵥ b) :
    U ∈ unitaryGroup S ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  calc (star U * U) i j = star (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single j 1) := by
        simp [Matrix.mul_apply, dotProduct, mulVec, Pi.single_apply]
    _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single j 1 := h _ _
    _ = (1 : Matrix S S ℂ) i j := by
        by_cases hij : i = j
        · simp [dotProduct, Pi.single_apply, Matrix.one_apply, hij]
        · simp [dotProduct, Pi.single_apply, hij, Ne.symm hij]

/-- **Unitary freedom**: two families of vectors (the columns of `X` and `Y`) with the same Gram
matrix differ by a unitary on the ambient space. -/
theorem exists_unitary_mul_eq_of_gram_eq (X Y : Matrix S T ℂ) (h : Xᴴ * X = Yᴴ * Y) :
    ∃ U ∈ unitaryGroup S ℂ, U * X = Y := by
  let f := toEuclideanLin X
  let g := toEuclideanLin Y
  have hdot : ∀ w : T → ℂ, star (X *ᵥ w) ⬝ᵥ (X *ᵥ w) = star (Y *ᵥ w) ⬝ᵥ (Y *ᵥ w) := fun w => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, h]
  have hnorm : ∀ w, ‖f w‖ = ‖g w‖ := fun w => by
    have e : ∀ (Z : Matrix S T ℂ), ‖toEuclideanLin Z w‖ ^ 2 =
        (star (Z *ᵥ ofLp w) ⬝ᵥ (Z *ᵥ ofLp w)).re := fun Z => by
      rw [← RCLike.re_to_complex, ← @inner_self_eq_norm_sq ℂ,
        EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
      rfl
    have h2 : ‖f w‖ ^ 2 = ‖g w‖ ^ 2 := by rw [e, e, hdot]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  have hker : LinearMap.ker f ≤ LinearMap.ker g := fun w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [← norm_eq_zero, ← hnorm, hw, norm_zero]
  let L₀ : LinearMap.range f →ₗ[ℂ] EuclideanSpace ℂ S :=
    ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ w, L₀ ⟨f w, LinearMap.mem_range_self f w⟩ = g w := fun w => by
    simp only [L₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L : LinearMap.range f →ₗᵢ[ℂ] EuclideanSpace ℂ S :=
    { toLinearMap := L₀
      norm_map' := by
        rintro ⟨_, w, rfl⟩
        change ‖L₀ ⟨f w, LinearMap.mem_range_self f w⟩‖ = ‖f w‖
        rw [hL₀, hnorm] }
  let V := L.extend
  have hV : ∀ w, V (f w) = g w := fun w =>
    (L.extend_apply ⟨f w, LinearMap.mem_range_self f w⟩).trans (hL₀ w)
  let U : Matrix S S ℂ := (toEuclideanLin).symm V.toLinearMap
  have hU : ∀ a : S → ℂ, toLp 2 (U *ᵥ a) = V (toLp 2 a) := fun a => by
    rw [← toLpLin_apply]
    change toEuclideanLin U (toLp 2 a) = _
    simp [U]
  refine ⟨U, mem_unitaryGroup_of_dotProduct fun a b => ?_, ?_⟩
  · have hi := V.inner_map_map (toLp 2 a) (toLp 2 b)
    rw [← hU, ← hU, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct] at hi
    rw [dotProduct_comm, hi, dotProduct_comm]
  · refine toLin'.injective (LinearMap.ext fun w => ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    have h1 := hV (toLp 2 w)
    rw [← hU] at h1
    exact congrArg ofLp h1

/-- **Uniqueness of purifications**, first factor: if `x, y : S × T → ℂ` have the same reduced
state on `T` (`⟨x, (1 ⊗ N) x⟩ = ⟨y, (1 ⊗ N) y⟩` for every `N`), then `(U ⊗ 1) x = y` for some
unitary `U` on `S`. -/
theorem exists_unitary_kron_one_mulVec_eq (x y : S × T → ℂ)
    (h : ∀ N : Matrix T T ℂ, star x ⬝ᵥ (((1 : Matrix S S ℂ) ⊗ₖ N) *ᵥ x) =
      star y ⬝ᵥ (((1 : Matrix S S ℂ) ⊗ₖ N) *ᵥ y)) :
    ∃ U ∈ unitaryGroup S ℂ, (U ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ x = y := by
  let X : Matrix S T ℂ := Matrix.of fun s t => x (s, t)
  let Y : Matrix S T ℂ := Matrix.of fun s t => y (s, t)
  have hgram : Xᴴ * X = Yᴴ * Y := by
    ext t t'
    have ht := h (Matrix.single t t' 1)
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.single_apply, Pi.star_apply] at ht
    simp only [Matrix.mul_apply, conjTranspose_apply, X, Y, Matrix.of_apply]
    simpa [ite_and, Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq'] using ht
  obtain ⟨U, hU, hUX⟩ := exists_unitary_mul_eq_of_gram_eq X Y hgram
  refine ⟨U, hU, funext fun ⟨s, t⟩ => ?_⟩
  have e := congrFun (congrFun hUX s) t
  simp only [Matrix.mul_apply, X, Y, Matrix.of_apply] at e
  rw [← e]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]

/-- **Uniqueness of purifications**, second factor: equal reduced states on `S` give
`(1 ⊗ U) x = y` for some unitary `U` on `T`. -/
theorem exists_unitary_one_kron_mulVec_eq (x y : S × T → ℂ)
    (h : ∀ N : Matrix S S ℂ, star x ⬝ᵥ ((N ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ x) =
      star y ⬝ᵥ ((N ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ y)) :
    ∃ U ∈ unitaryGroup T ℂ, ((1 : Matrix S S ℂ) ⊗ₖ U) *ᵥ x = y := by
  let e := Equiv.prodComm S T
  have hswap : ∀ (N : Matrix S S ℂ) (v : S × T → ℂ),
      (((1 : Matrix T T ℂ) ⊗ₖ N) *ᵥ (v ∘ e.symm)) = ((N ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ v) ∘ e.symm :=
    fun N v => funext fun ⟨t, s⟩ => by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Function.comp_apply,
        e, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdot : ∀ a b : S × T → ℂ, star (a ∘ e.symm) ⬝ᵥ (b ∘ e.symm) = star a ⬝ᵥ b := fun a b =>
    Fintype.sum_equiv e.symm _ _ fun _ => rfl
  obtain ⟨U, hU, hUx⟩ := exists_unitary_kron_one_mulVec_eq (x ∘ e.symm) (y ∘ e.symm)
    fun N => by
      rw [hswap, hswap]
      have h1 := h N
      rw [← hdot x, ← hdot y] at h1
      simpa [Function.comp_def] using h1
  refine ⟨U, hU, funext fun ⟨s, t⟩ => ?_⟩
  have h1 := congrFun hUx (t, s)
  simp only [Function.comp_apply, e, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk] at h1
  rw [← h1]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Function.comp_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end NLQC.Math
