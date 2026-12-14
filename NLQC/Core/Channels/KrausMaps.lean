module

public import NLQC.Core.Localization.MeasureAlgebra

@[expose] public section

/-!
# Kraus decompositions

`krausSum A = Σ_k A_k (·) A_k†` for a finite family of matrices. Composites of channels built from
conjugations, partial traces, Stinespring channels, measure-and-copy channels, tensor products and
reindexing are again of this form, with explicit Kraus operators (`krausSum_comp`,
`kronMap_krausSum`, `channelOf_eq_krausSum`, ...). This turns the exactness of a teleportation
protocol into a statement about each Kraus operator: if every `A_k` is a multiple `c_k U` of
one matrix and `Σ_k |c_k|² = 1`, then `krausSum A = Ad_U` (`krausSum_eq_adConj`).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

theorem star_ite' {c : Prop} [Decidable c] (a b : ℂ) :
    star (if c then a else b) = if c then star a else star b :=
  apply_ite _ _ _ _

variable {K K' ι ι' κ κ' ν α β : Type} [Fintype K] [Fintype K'] [Fintype ι] [Fintype κ]

/-- **The map with Kraus operators `A_k`**: `X ↦ Σ_k A_k X A_k†`. -/
noncomputable def krausSum (A : K → Matrix κ ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ :=
  ∑ k, adConj (A k)

omit [Fintype κ] in
theorem krausSum_apply (A : K → Matrix κ ι ℂ) (X : Matrix ι ι ℂ) :
    krausSum A X = ∑ k, A k * X * (A k)ᴴ := by
  simp [krausSum, LinearMap.sum_apply]

theorem krausSum_comp (B : K' → Matrix ν κ ℂ) (A : K → Matrix κ ι ℂ) :
    (krausSum B).comp (krausSum A) = krausSum (fun p : K' × K => B p.1 * A p.2) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, krausSum_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype κ] in
theorem adConj_eq_krausSum (U : Matrix κ ι ℂ) : adConj U = krausSum (fun _ : Unit => U) := by
  apply LinearMap.ext
  intro X
  simp [krausSum_apply]

omit [Fintype κ] in
theorem krausSum_reindex (A : K → Matrix κ ι ℂ) (e : K' ≃ K) :
    krausSum A = krausSum (fun k' => A (e k')) := by
  apply LinearMap.ext
  intro X
  simp only [krausSum_apply]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

omit [Fintype κ] in
theorem reindexMap_comp_krausSum (A : K → Matrix κ ι ℂ) (e : κ ≃ κ') :
    (reindexMap e).comp (krausSum A) = krausSum (fun k => (A k).submatrix e.symm id) := by
  apply LinearMap.ext
  intro X
  ext o o'
  simp [krausSum_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype κ] in
theorem krausSum_comp_reindexMap [Fintype ι'] (A : K → Matrix κ ι ℂ) (e : ι' ≃ ι) :
    (krausSum A).comp (reindexMap e) = krausSum (fun k => (A k).submatrix id e) := by
  apply LinearMap.ext
  intro X
  ext o o'
  simp only [LinearMap.comp_apply, krausSum_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, reindexMap_apply, Matrix.submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Fintype.sum_equiv e.symm _ _ fun i => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Fintype.sum_equiv e.symm _ _ fun j => by simp

omit [Fintype κ] in
/-- **Stinespring channels**: the Kraus operators are the environment slices. -/
theorem channelOf_eq_krausSum {E : Type} [Fintype E] (F : Matrix (κ × E) ι ℂ) :
    channelOf F = krausSum (fun e => Matrix.of fun o q => F (o, e) q) := by
  apply LinearMap.ext
  intro X
  ext o o'
  simp [krausSum_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    channelOf_apply, ptraceB_apply]

omit [Fintype κ] in
theorem kronMap_krausSum [DecidableEq ι] [Fintype α] [DecidableEq α] (A : K → Matrix κ ι ℂ)
    (B : K' → Matrix ν α ℂ) :
    kronMap (krausSum A) (krausSum B) = krausSum (fun p : K × K' => A p.1 ⊗ₖ B p.2) := by
  apply linearMap_ext_kronecker
  intro X Y
  rw [kronMap_kronecker, krausSum_apply, krausSum_apply, krausSum_apply, Fintype.sum_prod_type]
  ext ⟨o, n⟩ ⟨o', n'⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, kroneckerMap_apply]

/-- **Measure-and-copy channels**: one Kraus operator `|i, i⟩⟨v_i|` per outcome. -/
theorem measureCopy_eq_krausSum {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]
    (v : I → Q → ℂ) :
    measureCopy v = krausSum (fun i => Matrix.of fun (o : I × I) (q : Q) =>
      if o = (i, i) then star (v i q) else 0) := by
  apply LinearMap.ext
  intro X
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [measureCopy_apply, krausSum_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, qform, dotProduct, Matrix.mulVec, Pi.star_apply]
  by_cases h : a = b ∧ a' = b' ∧ a = a'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte, Prod.mk.injEq]
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp only [↓reduceIte, star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [h, ↓reduceIte, Prod.mk.injEq]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases h1 : a = i ∧ b = i
    · by_cases h2 : a' = i ∧ b' = i
      · exact absurd ⟨h1.1.trans h1.2.symm, h2.1.trans h2.2.symm, h1.1.trans h2.1.symm⟩ h
      · simp [h2]
    · simp [h1]

/-- **Measurement maps**: one Kraus operator `|g l⟩⟨u l|` per outcome. -/
theorem measureMap_eq_krausSum {L O Q : Type} [Fintype L] [Fintype Q] [DecidableEq O]
    (u : L → Q → ℂ) (g : L → O) :
    measureMap u g = krausSum (fun l => Matrix.of fun (o : O) (q : Q) =>
      if o = g l then star (u l q) else 0) := by
  rw [measureMap_eq_channelOf, channelOf_eq_krausSum]
  rfl

omit [Fintype κ] in
/-- **All Kraus operators proportional to `U`**: then the map is `Ad_U`. -/
theorem krausSum_eq_adConj (A : K → Matrix κ ι ℂ) (U : Matrix κ ι ℂ) (c : K → ℂ)
    (hA : ∀ k, A k = c k • U) (hc : ∑ k, star (c k) * c k = 1) : krausSum A = adConj U := by
  apply LinearMap.ext
  intro X
  simp only [krausSum_apply, hA, adConj_apply, Matrix.smul_mul, Matrix.mul_smul,
    conjTranspose_smul, smul_smul]
  rw [← Finset.sum_smul, hc, one_smul]

end NLQC.Core
