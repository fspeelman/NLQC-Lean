module

public import NLQC.Core.Channels.PiChannels

@[expose] public section

/-!
# Algebra of measure-and-output channels

Rules for computing with `measureMap u g` (measure in `{u_l}`, output `g l`):

* relabelling inputs (`measureMap_comp_reindexMap`), outputs (`reindexMap_comp_measureMap`)
  and outcomes (`measureMap_reindex_outcomes`);
* `measureCopy_comp_ptraceB_unit`: dropping a trivial register before measuring;
* `piKron_measureMap`: tensor products of families of measurements;
* `measureMap_eq_measureCopy`: **coarse-graining** — if each outcome vector is a multiple of a
  basis vector `v (h l)` and the weights over each fibre of `h` add to one, measuring and
  copying `h l` is the measure-and-copy channel of `v`;
* `funStine h`: computing a classical function of a classical register, kept as environment;
  `kronMap_funStine_comp_measureMap`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

variable {L L' O O' Q Q' I : Type} [Fintype L] [Fintype L'] [Fintype Q] [Fintype Q']
  [DecidableEq O] [DecidableEq O']

theorem measureMap_apply' (u : L → Q → ℂ) (g : L → O) (X : Matrix Q Q ℂ) :
    measureMap u g X = ∑ l, qform (u l) X • Matrix.single (g l) (g l) 1 := rfl

theorem measureMap_comp_reindexMap [DecidableEq Q] [DecidableEq Q'] (u : L → Q → ℂ) (g : L → O)
    (e : Q' ≃ Q) :
    (measureMap u g).comp (reindexMap e) = measureMap (fun l q => u l (e q)) g := by
  rw [reindexMap_eq_adConj, measureMap_comp_adConj]
  congr 1
  funext l q
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id_eq]
  have h : ∀ i, star (if e.symm i = q then (1 : ℂ) else 0) * u l i =
      if i = e q then u l i else 0 := fun i => by
    by_cases hi : i = e q <;> simp [hi, Equiv.symm_apply_eq]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Fintype L'] in
theorem reindexMap_comp_measureMap (u : L → Q → ℂ) (g : L → O) (e : O ≃ O') :
    (reindexMap e).comp (measureMap u g) = measureMap u (fun l => e (g l)) := by
  ext X o o'
  simp only [LinearMap.comp_apply, reindexMap_apply, Matrix.submatrix_apply, measureMap_apply,
    EmbeddingLike.apply_eq_iff_eq]
  simp only [Equiv.eq_symm_apply]

theorem measureMap_reindex_outcomes (u : L → Q → ℂ) (g : L → O) (e : L' ≃ L) :
    measureMap u g = measureMap (fun l' => u (e l')) (fun l' => g (e l')) := by
  apply LinearMap.ext
  intro X
  rw [measureMap_apply', measureMap_apply']
  exact (Fintype.sum_equiv e _ _ fun l' => rfl).symm

theorem measureCopy_comp_ptraceB_unit [Fintype I] [DecidableEq I] [DecidableEq Q]
    (v : I → Q → ℂ) :
    (measureCopy v).comp (ptraceB Q Unit) =
      measureMap (fun i (p : Q × Unit) => v i p.1) (fun i => (i, i)) := by
  rw [ptraceB_unit_eq_adConj, measureCopy_eq_measureMap, measureMap_comp_adConj]
  simp only [dropUnit_conjTranspose_mulVec]

/-- **Coarse-graining.** If `w l = c_l • v (h l)` and `Σ_{l : h l = i} |c_l|² = 1` for every `i`,
then measuring `{w_l}` and copying `h l` is the measure-and-copy channel of `v`. -/
theorem measureMap_eq_measureCopy [Fintype I] [DecidableEq I] (w : L → Q → ℂ)
    (v : I → Q → ℂ) (h : L → I) (c : L → ℂ) (hw : ∀ l, w l = c l • v (h l))
    (hc : ∀ i, ∑ l, (if h l = i then star (c l) * c l else 0) = 1) :
    measureMap w (fun l => (h l, h l)) = measureCopy v := by
  rw [measureCopy_eq_measureMap]
  apply measureMap_congr
  intro o X
  simp only [hw, qform_smul_vec]
  rw [← Finset.sum_fiberwise Finset.univ h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ∀ l ∈ Finset.univ.filter (fun l => h l = i),
      (if (h l, h l) = o then star (c l) * c l * qform (v (h l)) X else 0) =
        (if (i, i) = o then qform (v i) X else 0) * (star (c l) * c l) :=
    fun l hl => by
      rw [(Finset.mem_filter.mp hl).2]
      split_ifs <;> ring
  rw [Finset.sum_congr rfl hi, ← Finset.mul_sum, Finset.sum_filter, hc, mul_one]

/-! ### Classical post-processing -/

/-- Computing `h` on a classical register, keeping the input as environment. -/
def funStine [DecidableEq L] (h : L → O) : Matrix (O × L) L ℂ :=
  fun r l => if r.1 = h l ∧ r.2 = l then 1 else 0

omit [DecidableEq O'] in
theorem isIsometry_funStine [DecidableEq L] [Fintype O] (h : L → O) : IsIsometry (funStine h) := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, funStine, Fintype.sum_prod_type,
    Matrix.one_apply]
  by_cases hl : l = l'
  · subst hl
    simp [ite_and]
  · simp [ite_and, hl, Ne.symm hl]

omit [DecidableEq O'] in
theorem channelOf_funStine_single [DecidableEq L] [Fintype O] (h : L → O) (l : L) :
    channelOf (funStine h) (Matrix.single l l 1) = Matrix.single (h l) (h l) 1 := by
  ext o o'
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, funStine,
    Matrix.conjTranspose_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq, eq_comm]

theorem kronMap_funStine_comp_measureMap {M M' : Type} [Fintype M] [Fintype M'] [DecidableEq M]
    [DecidableEq M'] [Fintype O] [Fintype O'] (u : L → Q → ℂ) (g : L → M × M') (hA : M → O)
    (hB : M' → O') :
    (kronMap (channelOf (funStine hA)) (channelOf (funStine hB))).comp (measureMap u g) =
      measureMap u (fun l => (hA (g l).1, hB (g l).2)) := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.comp_apply, measureMap_apply', measureMap_apply', map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hs : ∀ (m : M) (m' : M'), Matrix.single (m, m') (m, m') (1 : ℂ) =
      Matrix.single m m 1 ⊗ₖ Matrix.single m' m' 1 := fun m m' => by
    rw [single_kronecker_single, mul_one]
  rw [map_smul, ← Prod.mk.eta (p := g l), hs, kronMap_kronecker, channelOf_funStine_single,
    channelOf_funStine_single, single_kronecker_single, mul_one]

/-! ### Families of measurements -/

omit [Fintype L] [Fintype Q'] in
theorem qform_eq_sum_prod (v : Q → ℂ) (X : Matrix Q Q ℂ) :
    qform v X = ∑ pp : Q × Q, star (v pp.1) * X pp.1 pp.2 * v pp.2 := by
  simp only [qform, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Finset.mul_sum, mul_assoc]

omit [Fintype L] [Fintype Q'] in
theorem qform_piKronMat {J : Type} [Fintype J] [DecidableEq J] (v : J → Q → ℂ)
    (X : J → Matrix Q Q ℂ) :
    qform (fun q => ∏ j, v j (q j)) (piKronMat X) = ∏ j, qform (v j) (X j) := by
  simp only [qform_eq_sum_prod, Fintype.prod_sum, piKronMat_apply, star_prod]
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J (fun _ => Q) (fun _ => Q)).symm
  intro pp
  simp [Finset.prod_mul_distrib]

theorem piKron_measureMap {J : Type} [Fintype J] [DecidableEq J] [DecidableEq Q] [DecidableEq L]
    (u : J → L → Q → ℂ) (g : J → L → O) :
    piKron (fun j => measureMap (u j) (g j)) =
      measureMap (fun (l : J → L) (q : J → Q) => ∏ j, u j (l j) (q j))
        (fun l j => g j (l j)) := by
  apply linearMap_ext_piKronMat
  intro X
  rw [piKron_piKronMat]
  ext o o'
  simp only [piKronMat_apply, measureMap_apply]
  by_cases ho : o = o'
  · subst ho
    simp only [↓reduceIte]
    rw [Fintype.prod_sum (fun j l => if g j l = o j then qform (u j l) (X j) else 0)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.prod_ite_zero, qform_piKronMat]
    simp only [Finset.mem_univ, true_implies, funext_iff]
  · simp only [ho, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ho
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

end NLQC.Core
