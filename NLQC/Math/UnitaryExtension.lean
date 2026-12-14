module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Extending an isometry to a unitary along a coordinate embedding
-/

namespace NLQC.Math

open Matrix WithLp

/-- **Unitary extension of an isometry.** If `Aᴴ A = 1` and `j : n ↪ m`, some `U` with
`Uᴴ U = 1` agrees with `A` on the columns `j i`. -/
theorem exists_unitary_extension {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (hA : Aᴴ * A = 1) (j : n ↪ m) :
    ∃ U : Matrix m m ℂ, Uᴴ * U = 1 ∧ ∀ a i, U a (j i) = A a i := by
  classical
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ m) = Fintype.card m := by simp
  let v : m → EuclideanSpace ℂ m := fun k =>
    if h : ∃ i, j i = k then toLp 2 (fun a => A a h.choose) else 0
  have hv : ∀ i, v (j i) = toLp 2 (fun a => A a i) := fun i => by
    have h : ∃ i', j i' = j i := ⟨i, rfl⟩
    have hc : h.choose = i := j.injective h.choose_spec
    simp only [v, h, ↓reduceDIte, hc]
  let s : Set m := Set.range j
  have hon : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, i', rfl⟩
    have hA' := congrFun (congrFun hA i) i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hA'
    simp only [Set.domRestrict_apply, hv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply]
    rw [if_congr (Subtype.ext_iff.trans j.injective.eq_iff) rfl rfl, ← hA']
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hfin
  refine ⟨Matrix.of fun a k => (b k : EuclideanSpace ℂ m) a, ?_, fun a i => ?_⟩
  · ext k k'
    have h := b.inner_eq_ite k k'
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · simp only [Matrix.of_apply, hb (j i) ⟨i, rfl⟩, hv]

end NLQC.Math
