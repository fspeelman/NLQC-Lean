module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Interlacing Polynomials and Real-Rooted Diagonal-Perturbation Minor Sums
-/

namespace NLQC.Math

open Matrix Polynomial
open scoped BigOperators

/-! ## Section 1: Algebraic Gauss–Lucas for Strict Lower-Half-Plane Roots -/

section GaussLucas

private theorem multiset_sum_neg_of_forall_neg {m : Multiset ℝ} (hne : m ≠ 0)
    (hneg : ∀ x ∈ m, x < 0) : m.sum < 0 := by
  obtain ⟨a, ha_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha_mem
  rw [Multiset.sum_cons]
  have ha : a < 0 := hneg a (Multiset.mem_cons_self a s)
  have hs : s.sum ≤ 0 := by
    have hle : ∀ x ∈ s, x ≤ 0 := fun x hx => (hneg x (Multiset.mem_cons_of_mem hx)).le
    clear ha hneg hne ha_mem
    induction s using Multiset.induction with
    | empty => simp
    | cons b t ih =>
      rw [Multiset.sum_cons]
      have hb : b ≤ 0 := hle b (Multiset.mem_cons_self b t)
      have ht : t.sum ≤ 0 := ih fun x hx => hle x (Multiset.mem_cons_of_mem hx)
      linarith
  linarith

/-- **Algebraic Gauss–Lucas in the strict lower half-plane:** if `1 ≤ g.natDegree` and every
complex root of `g : ℂ[X]` has strictly negative imaginary part, then `g.derivative` has degree
`g.natDegree - 1` and every complex root of `g.derivative` also has strictly negative imaginary
part. -/
theorem gaussLucas_im_neg {g : Polynomial ℂ} (hg : 1 ≤ g.natDegree)
    (hroots : ∀ r : ℂ, g.IsRoot r → r.im < 0) :
    g.derivative.natDegree = g.natDegree - 1 ∧
      ∀ β : ℂ, g.derivative.IsRoot β → β.im < 0 := by
  refine ⟨Polynomial.natDegree_derivative g, fun β hβ => ?_⟩
  by_contra hβ_not
  push Not at hβ_not
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hg
    omega
  have hg_lc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
  have hg_eval_ne : g.eval β ≠ 0 := by
    intro h0
    have := hroots β h0
    linarith
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hroots_card : g.roots.card = g.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hroots_ne : g.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hroots_card
    omega
  have heval_prod : g.eval β = g.leadingCoeff * (g.roots.map (β - ·)).prod :=
    hsplits.eval_eq_prod_roots β
  have hprod_ne : (g.roots.map (β - ·)).prod ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heval_prod
    exact hg_eval_ne heval_prod
  have hderiv_eval : g.derivative.eval β =
      g.leadingCoeff * (g.roots.map fun a => ((g.roots.erase a).map (β - ·)).prod).sum :=
    hsplits.eval_derivative β
  have hsum_zero : (g.roots.map fun a => ((g.roots.erase a).map (β - ·)).prod).sum = 0 := by
    have h0 : g.leadingCoeff * (g.roots.map fun a => ((g.roots.erase a).map (β - ·)).prod).sum = 0 := by
      rw [← hderiv_eval]
      exact hβ
    exact (mul_eq_zero.mp h0).resolve_left hg_lc
  have hquot_zero : (g.roots.map fun a => (β - a)⁻¹).sum = 0 := by
    have hmap : (g.roots.map fun a => (β - a)⁻¹) =
        (g.roots.map fun a => ((g.roots.erase a).map (β - ·)).prod / (g.roots.map (β - ·)).prod) := by
      refine Multiset.map_congr rfl fun a ha => ?_
      have hcons : g.roots = a ::ₘ g.roots.erase a := (Multiset.cons_erase ha).symm
      have hprod_eq : (g.roots.map (β - ·)).prod =
          (β - a) * ((g.roots.erase a).map (β - ·)).prod := by
        conv_lhs => rw [hcons, Multiset.map_cons, Multiset.prod_cons]
      have herase_ne : ((g.roots.erase a).map (β - ·)).prod ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod_eq
        exact hprod_ne hprod_eq
      rw [hprod_eq, mul_comm (β - a), ← div_div, div_self herase_ne, one_div]
    rw [hmap]
    have hdiv : (g.roots.map fun a =>
          ((g.roots.erase a).map (β - ·)).prod / (g.roots.map (β - ·)).prod).sum =
        (g.roots.map fun a => ((g.roots.erase a).map (β - ·)).prod).sum /
          (g.roots.map (β - ·)).prod := by
      simp only [div_eq_mul_inv, ← Multiset.sum_map_mul_right]
    rw [hdiv, hsum_zero, zero_div]
  have him_zero : (g.roots.map fun a => ((β - a)⁻¹).im).sum = 0 := by
    have h := congrArg Complex.im hquot_zero
    rw [Complex.zero_im] at h
    have him_sum : ∀ m : Multiset ℂ, m.sum.im = (m.map Complex.im).sum := by
      intro m
      induction m using Multiset.induction with
      | empty => simp
      | cons z s ih => simp [ih]
    rw [him_sum, Multiset.map_map] at h
    simpa [Function.comp_def] using h
  have him_neg : (g.roots.map fun a => ((β - a)⁻¹).im).sum < 0 := by
    refine multiset_sum_neg_of_forall_neg (by simpa using hroots_ne) ?_
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
    have ha_root : g.IsRoot a := (Polynomial.mem_roots hg_ne).mp ha
    have ha_im : a.im < 0 := hroots a ha_root
    have hsub_ne : β - a ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.zero_im] at h1
      linarith
    rw [Complex.inv_im]
    have hnsq_pos : 0 < Complex.normSq (β - a) := Complex.normSq_pos.mpr hsub_ne
    have hnum_neg : -(β - a).im < 0 := by
      simp only [Complex.sub_im]
      linarith
    exact div_neg_of_neg_of_pos hnum_neg hnsq_pos
  linarith

/-- If every complex root of `g : ℂ[X]` has strictly negative imaginary part, then every iterated
derivative `g^(k)` with `k ≤ g.natDegree` is nonzero at `0`. -/
theorem iterDeriv_eval_zero_ne_zero_of_im_neg {g : Polynomial ℂ} {k : ℕ}
    (hk : k ≤ g.natDegree) (hroots : ∀ r : ℂ, g.IsRoot r → r.im < 0) :
    (Polynomial.derivative^[k] g).eval 0 ≠ 0 := by
  induction k generalizing g with
  | zero =>
    intro h0
    have := hroots 0 h0
    simp at this
  | succ k ih =>
    have hg1 : 1 ≤ g.natDegree := by omega
    obtain ⟨hdeg, hroots'⟩ := gaussLucas_im_neg hg1 hroots
    rw [Function.iterate_succ_apply]
    exact ih (by omega) hroots'

/-- Consequently, every coefficient `g.coeff k` (`k ≤ g.natDegree`) of a complex polynomial whose
roots all lie in the open lower half-plane is nonzero. -/
theorem coeff_ne_zero_of_im_neg {g : Polynomial ℂ} {k : ℕ}
    (hk : k ≤ g.natDegree) (hroots : ∀ r : ℂ, g.IsRoot r → r.im < 0) :
    g.coeff k ≠ 0 := by
  intro hc
  have hev := iterDeriv_eval_zero_ne_zero_of_im_neg hk hroots
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, hc,
    smul_zero] at hev
  exact hev rfl

end GaussLucas

/-! ## Section 2: Real Characteristic Polynomial of Hermitian Matrices -/

section HermitianRealCharpoly

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The real characteristic polynomial of a complex Hermitian matrix `H`: the monic real
polynomial `∏ i, (X - C (hH.eigenvalues i))`. -/
noncomputable def hermitianRealCharpoly {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : Polynomial ℝ :=
  ∏ i : ι, (Polynomial.X - Polynomial.C (hH.eigenvalues i))

theorem hermitianRealCharpoly_monic {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermitianRealCharpoly hH).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem hermitianRealCharpoly_leadingCoeff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermitianRealCharpoly hH).leadingCoeff = 1 :=
  (hermitianRealCharpoly_monic hH).leadingCoeff

theorem hermitianRealCharpoly_natDegree {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermitianRealCharpoly hH).natDegree = Fintype.card ι := by
  unfold hermitianRealCharpoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

theorem hermitianRealCharpoly_splits {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermitianRealCharpoly hH).Splits :=
  Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _

theorem hermitianRealCharpoly_map_eq_charpoly {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (hermitianRealCharpoly hH).map (algebraMap ℝ ℂ) = H.charpoly := by
  rw [hermitianRealCharpoly, Polynomial.map_prod, hH.charpoly_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem hermitianRealCharpoly_isRoot_iff {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x : ℝ) :
    (hermitianRealCharpoly hH).IsRoot x ↔ ∃ i : ι, hH.eigenvalues i = x := by
  simp only [Polynomial.IsRoot, hermitianRealCharpoly, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    sub_eq_zero]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

theorem hermitianRealCharpoly_congr {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (h : H₁ = H₂) :
    hermitianRealCharpoly hH₁ = hermitianRealCharpoly hH₂ := by
  subst h
  rfl

theorem hermitianRealCharpoly_submatrix_equiv {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (e : κ ≃ ι) :
    hermitianRealCharpoly (hH.submatrix e) = hermitianRealCharpoly hH := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [hermitianRealCharpoly_map_eq_charpoly, hermitianRealCharpoly_map_eq_charpoly]
  exact Matrix.charpoly_reindex e.symm H

theorem eval_charpoly_eq_det_smul_one_sub (M : Matrix ι ι ℂ) (x₀ : ℂ) :
    M.charpoly.eval x₀ = (x₀ • (1 : Matrix ι ι ℂ) - M).det := by
  have h1 : M.charpoly.eval x₀ = Polynomial.evalRingHom x₀ M.charpoly := rfl
  rw [h1, Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub]
  split_ifs <;> simp

theorem eval_charpoly_ne_zero_of_im_ne_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {x₀ : ℂ} (hx : x₀.im ≠ 0) :
    H.charpoly.eval x₀ ≠ 0 := by
  rw [hH.charpoly_eq, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  intro h0
  have him := congrArg Complex.im h0
  simp at him
  exact hx him

end HermitianRealCharpoly

/-! ## Section 3: Real-Rootedness of Weighted Diagonal-Perturbation Minor Sums -/

section WeightedMinorCharpoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted sum of principal-submatrix real characteristic polynomials of a Hermitian matrix `H`
over `k`-element subsets of the positive support `{i | 0 < w i}` of `w`. -/
noncomputable def weightedMinorCharpoly {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (w : ι → ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ W ∈ (Finset.univ.filter (fun i : ι => 0 < w i)).powersetCard k,
    Polynomial.C (∏ j ∈ W, w j) *
      hermitianRealCharpoly (hH.submatrix (Subtype.val : ((Finset.univ \ W : Finset ι) → ι)))

set_option backward.isDefEq.respectTransparency.types false in
private theorem det_add_X_smul_diagonal_eq (A : Matrix ι ι ℂ) (w : ι → ℝ) :
    (A.map Polynomial.C +
      (Polynomial.X : Polynomial ℂ) • (Matrix.diagonal (fun j => (w j : ℂ))).map Polynomial.C).det =
      ∑ W : Finset ι,
        Polynomial.C ((∏ j ∈ W, (w j : ℂ)) *
          (A.submatrix (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))
            (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))).det) *
          Polynomial.X ^ W.card := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => (w j : ℂ))
  let F := (Matrix.detRowAlternating : (ι → Polynomial ℂ) [⋀^ι]→ₗ[Polynomial ℂ] Polynomial ℂ)
  rw [add_comm]
  change F (fun i => ((Polynomial.X : Polynomial ℂ) • D.map Polynomial.C) i +
    (A.map Polynomial.C) i) = _
  conv_lhs =>
    rw [show (fun i => ((Polynomial.X : Polynomial ℂ) • D.map Polynomial.C) i +
        (A.map Polynomial.C) i) =
      (fun i => ((Polynomial.X : Polynomial ℂ) • D.map Polynomial.C) i) +
        (fun i => (A.map Polynomial.C) i) from rfl]
  rw [F.map_add_univ]
  refine Finset.sum_congr rfl fun W _ => ?_
  let M_W : Matrix ι ι ℂ := Matrix.of ((Finset.univ \ W).piecewise A.row (1 : Matrix ι ι ℂ).row)
  have hrow : W.piecewise (fun i => ((Polynomial.X : Polynomial ℂ) • D.map Polynomial.C) i)
      (fun i => (A.map Polynomial.C) i) =
      fun i => (if i ∈ W then Polynomial.X * Polynomial.C (w i : ℂ) else 1) •
        (M_W.map Polynomial.C) i := by
    funext i j
    simp only [M_W, Finset.piecewise, Pi.smul_apply, smul_eq_mul, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Matrix.map_apply, Matrix.of_apply, D]
    by_cases hi : i ∈ W
    · simp only [hi, ite_true, not_true_eq_false, ite_false, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      change Polynomial.X * Polynomial.C (if i = j then (w i : ℂ) else 0) =
        Polynomial.X * Polynomial.C (w i : ℂ) * Polynomial.C ((1 : Matrix ι ι ℂ) i j)
      rw [Matrix.one_apply]
      split_ifs <;> simp
    · simp only [hi, ite_false, not_false_eq_true, ite_true, one_mul]
      rfl
  rw [hrow, F.map_smul_univ]
  have hprod : (∏ i : ι, if i ∈ W then Polynomial.X * Polynomial.C (w i : ℂ) else 1) =
      Polynomial.X ^ W.card * Polynomial.C (∏ j ∈ W, (w j : ℂ)) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const,
      map_prod]
  have hdet : F (M_W.map Polynomial.C) =
      Polynomial.C ((A.submatrix (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))
        (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))).det) := by
    change (Polynomial.C.mapMatrix M_W).det = _
    rw [← RingHom.map_det]
    exact congrArg Polynomial.C (Matrix.det_piecewise_one_eq_submatrix_det A (Finset.univ \ W))
  rw [smul_eq_mul, hprod, hdet, map_mul]
  ring

omit [DecidableEq ι] in
private theorem star_dotProduct_mulVec_im_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (v : ι → ℂ) : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    calc star (star v ⬝ᵥ (H *ᵥ v))
        = star (H *ᵥ v) ⬝ᵥ v := by rw [star_dotProduct, star_star]
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by rw [star_mulVec]
      _ = star v ⬝ᵥ (Hᴴ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ (H *ᵥ v) := by rw [hH.eq]
  exact Complex.conj_eq_iff_im.mp hconj

/-- **Real-rootedness of weighted diagonal-perturbation minor sums:** for any Hermitian matrix
`H : Matrix ι ι ℂ`, nonnegative weights `w : ι → ℝ`, and `k ≤ #{i | 0 < w i}`, the polynomial
`weightedMinorCharpoly hH w k` splits completely over `ℝ`. -/
theorem splits_sum_weighted_submatrix_charpoly {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {k : ℕ}
    (hk : k ≤ (Finset.univ.filter (fun i : ι => 0 < w i)).card) :
    (weightedMinorCharpoly hH w k).Splits := by
  set Spos : Finset ι := Finset.univ.filter (fun i : ι => 0 < w i) with hSpos_def
  set p : Polynomial ℝ := weightedMinorCharpoly hH w k with hp_def
  have hno_upper : ∀ x₀ : ℂ, 0 < x₀.im → (p.map (algebraMap ℝ ℂ)).eval x₀ ≠ 0 := by
    intro x₀ hx₀
    let A : Matrix ι ι ℂ := x₀ • (1 : Matrix ι ι ℂ) - H
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => (w j : ℂ))
    let g : Polynomial ℂ :=
      (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • D.map Polynomial.C).det
    have hA_sub : ∀ U : Finset ι,
        (A.submatrix (Subtype.val : U → ι) (Subtype.val : U → ι)).det =
        (H.submatrix (Subtype.val : U → ι) (Subtype.val : U → ι)).charpoly.eval x₀ := by
      intro U
      rw [eval_charpoly_eq_det_smul_one_sub]
      congr 1
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [A, Matrix.one_apply]
    have hg_eq : g = ∑ W ∈ Spos.powerset,
        Polynomial.C ((∏ j ∈ W, (w j : ℂ)) *
          (H.submatrix (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))
            (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))).charpoly.eval x₀) *
          Polynomial.X ^ W.card := by
      rw [show g = _ from det_add_X_smul_diagonal_eq A w]
      simp_rw [hA_sub]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun W _ hW_not => ?_
      have hex : ∃ j ∈ W, j ∉ Spos := by
        by_contra h
        push Not at h
        exact hW_not (Finset.mem_powerset.mpr h)
      obtain ⟨j, hjW, hj_not⟩ := hex
      have hwj : w j = 0 := by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
        exact le_antisymm hj_not (hw j)
      have hprod0 : (∏ i ∈ W, (w i : ℂ)) = 0 :=
        Finset.prod_eq_zero hjW (by simp [hwj])
      simp [hprod0]
    have hg_coeff : ∀ m : ℕ, g.coeff m =
        ∑ W ∈ Spos.powersetCard m,
          (∏ j ∈ W, (w j : ℂ)) *
            (H.submatrix (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))
              (Subtype.val : ((Finset.univ \ W : Finset ι) → ι))).charpoly.eval x₀ := by
      intro m
      rw [hg_eq, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
      rw [← Finset.sum_filter]
      have hfilt : Spos.powerset.filter (fun W => W.card = m) = Spos.powersetCard m := by
        ext W
        simp [Finset.mem_powersetCard]
      rw [hfilt]
    have hg_deg : g.natDegree = Spos.card := by
      apply le_antisymm
      · rw [hg_eq]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun W hW => ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        exact Finset.card_le_card (Finset.mem_powerset.mp hW)
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hg_coeff, Finset.powersetCard_self, Finset.sum_singleton]
        refine mul_ne_zero ?_ ?_
        · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
          have hj_pos : 0 < w j := (Finset.mem_filter.mp hj).2
          exact Complex.ofReal_ne_zero.mpr hj_pos.ne'
        · exact eval_charpoly_ne_zero_of_im_ne_zero (hH.submatrix _) hx₀.ne'
    have hg_roots : ∀ u₀ : ℂ, g.IsRoot u₀ → u₀.im < 0 := by
      intro u₀ hu₀
      have hdet0 : (A + u₀ • D).det = 0 := by
        have hev : Polynomial.evalRingHom u₀ g = 0 := hu₀
        rw [RingHom.map_det] at hev
        convert hev using 2
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, map_add, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C]
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hquad0 : star v ⬝ᵥ ((A + u₀ • D) *ᵥ v) = 0 := by
        rw [hv_ker, dotProduct_zero]
      have hsplit : star v ⬝ᵥ ((A + u₀ • D) *ᵥ v) =
          x₀ * (star v ⬝ᵥ v) - star v ⬝ᵥ (H *ᵥ v) + u₀ * (star v ⬝ᵥ (D *ᵥ v)) := by
        simp only [A, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hvv : star v ⬝ᵥ v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
      have hvDv : star v ⬝ᵥ (D *ᵥ v) = ((∑ i : ι, w i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, D, Matrix.mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def]
        have hmul : (starRingEnd ℂ) (v i) * ((w i : ℂ) * v i) =
            (w i : ℂ) * ((starRingEnd ℂ) (v i) * v i) := by ring
        rw [hmul, Complex.conj_mul']
      have him := congrArg Complex.im hquad0
      rw [hsplit, Complex.add_im, Complex.sub_im, hvv, hvDv, Complex.mul_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        star_dotProduct_mulVec_im_eq_zero hH v] at him
      simp only [mul_zero, sub_zero, Complex.zero_im] at him
      set α : ℝ := ∑ i : ι, ‖v i‖ ^ 2
      set β : ℝ := ∑ i : ι, w i * ‖v i‖ ^ 2
      have hα_pos : 0 < α := by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
        refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)
      have hβ_nonneg : 0 ≤ β :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
      have hxα_pos : 0 < x₀.im * α := mul_pos hx₀ hα_pos
      have huβ_neg : u₀.im * β < 0 := by linarith
      have hβ_pos : 0 < β := by
        rcases hβ_nonneg.eq_or_lt with h0 | hpos
        · rw [← h0, mul_zero] at huβ_neg
          linarith
        · exact hpos
      nlinarith
    have hcoeff_ne : g.coeff k ≠ 0 :=
      coeff_ne_zero_of_im_neg (by rw [hg_deg]; exact hk) hg_roots
    have heval_eq : (p.map (algebraMap ℝ ℂ)).eval x₀ = g.coeff k := by
      rw [hp_def, weightedMinorCharpoly, Polynomial.map_sum, Polynomial.eval_finsetSum, hg_coeff]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, hermitianRealCharpoly_map_eq_charpoly,
        Polynomial.eval_mul, Polynomial.eval_C, map_prod]
      rfl
    rw [heval_eq]
    exact hcoeff_ne
  have hroots_real : ∀ z ∈ (p.map (algebraMap ℝ ℂ)).roots, z ∈ (algebraMap ℝ ℂ).range := by
    intro z hz
    have hz_root : (p.map (algebraMap ℝ ℂ)).eval z = 0 :=
      Polynomial.isRoot_of_mem_roots hz
    have hzim : z.im = 0 := by
      rcases lt_trichotomy z.im 0 with hlt | heq | hgt
      · exfalso
        have hconj_im : 0 < (star z).im := by
          simp only [Complex.star_def, Complex.conj_im]
          linarith
        have hconj_eval : (p.map (algebraMap ℝ ℂ)).eval (star z) =
            star ((p.map (algebraMap ℝ ℂ)).eval z) := by
          rw [Polynomial.eval_map, Polynomial.eval_map]
          change p.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) =
            (starRingEnd ℂ) (p.eval₂ (algebraMap ℝ ℂ) z)
          rw [Polynomial.hom_eval₂]
          congr 1
          ext r
          simp
        rw [hz_root, star_zero] at hconj_eval
        exact hno_upper (star z) hconj_im hconj_eval
      · exact heq
      · exact False.elim (hno_upper z hgt hz_root)
    refine ⟨z.re, ?_⟩
    apply Complex.ext
    · simp
    · simp [hzim]
  exact (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))).of_splits_map_of_injective
    Complex.ofReal_injective hroots_real

end WeightedMinorCharpoly

/-! ## Section 4: Degree/Leading-Coeff Sum Helpers and Largest-Root Branching -/

section LargestRootBranching

/-- A nonempty sum of real polynomials of common degree `s` with strictly positive leading
coefficients has degree `s` and leading coefficient equal to the sum of the leading coefficients. -/
theorem natDegree_and_leadingCoeff_sum_of_pos {α : Type*} {I : Finset α} (hI : I.Nonempty)
    {p : α → Polynomial ℝ} {s : ℕ}
    (hdeg : ∀ i ∈ I, (p i).natDegree = s)
    (hlc : ∀ i ∈ I, 0 < (p i).leadingCoeff) :
    (∑ i ∈ I, p i).natDegree = s ∧
      (∑ i ∈ I, p i).leadingCoeff = ∑ i ∈ I, (p i).leadingCoeff := by
  have hcoeff_s : (∑ i ∈ I, p i).coeff s = ∑ i ∈ I, (p i).leadingCoeff := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hdeg i hi, Polynomial.coeff_natDegree]
  have hsum_pos : 0 < ∑ i ∈ I, (p i).leadingCoeff :=
    Finset.sum_pos hlc hI
  have hdeg_le : (∑ i ∈ I, p i).natDegree ≤ s :=
    Polynomial.natDegree_sum_le_of_forall_le I p fun i hi => (hdeg i hi).le
  have hdeg_eq : (∑ i ∈ I, p i).natDegree = s := by
    refine le_antisymm hdeg_le ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff_s]
    exact hsum_pos.ne'
  refine ⟨hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_s]

/-- A real polynomial that splits with positive leading coefficient and all roots at most `c` is
strictly positive on `(c, ∞)`. -/
theorem eval_pos_of_splits_of_roots_le {p : Polynomial ℝ} (hp : p.Splits)
    (hlc : 0 < p.leadingCoeff) {c : ℝ} (hroots : ∀ r : ℝ, p.IsRoot r → r ≤ c)
    {x : ℝ} (hx : c < x) :
    0 < p.eval x := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.leadingCoeff_zero] at hlc
    linarith
  rw [hp.eval_eq_prod_roots]
  refine mul_pos hlc ?_
  refine Multiset.prod_pos fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  have hr_root : p.IsRoot r := (Polynomial.mem_roots hp_ne).mp hr
  linarith [hroots r hr_root]

private theorem multiset_prod_ge_pow_of_ge {m : Multiset ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hge : ∀ x ∈ m, c ≤ x) : c ^ m.card ≤ m.prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    have ha : c ≤ a := hge a (Multiset.mem_cons_self a s)
    have hs : c ^ s.card ≤ s.prod := ih fun x hx => hge x (Multiset.mem_cons_of_mem hx)
    exact mul_le_mul ha hs (pow_nonneg hc _) (hc.trans ha)

private theorem largestRoot_branching_aux {f g : Polynomial ℝ} {s : ℕ} {μ a b : ℝ}
    (hs : 1 ≤ s)
    (hf_deg : f.natDegree = s) (hg_deg : g.natDegree = s)
    (hf_lc : 0 < f.leadingCoeff) (hg_lc : 0 < g.leadingCoeff)
    (hsplit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Polynomial.C (1 - t) * f + Polynomial.C t * g).Splits)
    (hsum : ∀ x : ℝ, (f + g).IsRoot x → x ≤ μ)
    (ha : f.IsRoot a) (hb : g.IsRoot b) (hμa : μ < a) (hab : a ≤ b) : False := by
  let h : ℝ → Polynomial ℝ := fun t => Polynomial.C (1 - t) * f + Polynomial.C t * g
  set c_min : ℝ := min f.leadingCoeff g.leadingCoeff
  have hc_min_pos : 0 < c_min := lt_min hf_lc hg_lc
  have hh_deg_lc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (h t).natDegree = s ∧ c_min ≤ (h t).leadingCoeff := by
    intro t ht
    have hcs : (h t).coeff s = (1 - t) * f.leadingCoeff + t * g.leadingCoeff := by
      simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rw [← hf_deg, Polynomial.coeff_natDegree, hf_deg, ← hg_deg, Polynomial.coeff_natDegree]
    have hcs_ge : c_min ≤ (h t).coeff s := by
      rw [hcs]
      have h1 : (1 - t) * c_min ≤ (1 - t) * f.leadingCoeff :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [ht.2])
      have h2 : t * c_min ≤ t * g.leadingCoeff :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1
      linarith
    have hdeg_le : (h t).natDegree ≤ s := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hf_deg.le
      · exact (Polynomial.natDegree_C_mul_le _ _).trans hg_deg.le
    have hdeg_eq : (h t).natDegree = s := by
      refine le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero ?_)
      linarith
    refine ⟨hdeg_eq, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg_eq]
    exact hcs_ge
  have hh_half : h (1 / 2) = Polynomial.C (1 / 2 : ℝ) * (f + g) := by
    simp only [h, mul_add]
    norm_num
  have hfg_splits : (f + g).Splits := by
    have hs_half := hsplit (1 / 2) (by norm_num)
    rw [show f + g = Polynomial.C (2 : ℝ) * h (1 / 2) by
      rw [hh_half, ← mul_assoc, ← map_mul]; norm_num]
    exact (Polynomial.Splits.C _).mul hs_half
  have hfg_lc : 0 < (f + g).leadingCoeff := by
    have hdeg_le : (f + g).natDegree ≤ s :=
      (Polynomial.natDegree_add_le f g).trans (max_le hf_deg.le hg_deg.le)
    have hcs : (f + g).coeff s = f.leadingCoeff + g.leadingCoeff := by
      rw [Polynomial.coeff_add, ← hf_deg, Polynomial.coeff_natDegree, hf_deg, ← hg_deg,
        Polynomial.coeff_natDegree]
    have hdeg_eq : (f + g).natDegree = s :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by linarith))
    rw [Polynomial.leadingCoeff, hdeg_eq, hcs]
    linarith
  have hfg_pos_a : 0 < (f + g).eval a :=
    eval_pos_of_splits_of_roots_le hfg_splits hfg_lc hsum hμa
  have hg_pos_a : 0 < g.eval a := by
    rw [Polynomial.eval_add, ha, zero_add] at hfg_pos_a
    exact hfg_pos_a
  have hh_pos_a : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, 0 < (h t).eval a := by
    intro t ht
    simp only [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      show f.eval a = 0 from ha, mul_zero, zero_add]
    exact mul_pos (by linarith [ht.1]) hg_pos_a
  -- Uniform Cauchy upper bound R > |a| + 1 such that (h t).eval x > 0 for all x > R and t ∈ [0, 1].
  set M : ℝ := ∑ k ∈ Finset.range s, (|f.coeff k| + |g.coeff k|)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ => by positivity
  set R : ℝ := max (|a| + 1) (1 + M / c_min)
  have hR_gt_a : a < R := by
    have : a ≤ |a| := le_abs_self a
    have : |a| + 1 ≤ R := le_max_left _ _
    linarith
  have hR_ge_one : 1 ≤ R := by
    have : 1 + M / c_min ≤ R := le_max_right _ _
    have : 0 ≤ M / c_min := div_nonneg hM_nonneg hc_min_pos.le
    linarith
  have hh_pos_gt_R : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, R < x → 0 < (h t).eval x := by
    intro t ht x hx
    obtain ⟨hdeg, hlc⟩ := hh_deg_lc t ht
    have hx1 : 1 < x := lt_of_le_of_lt hR_ge_one hx
    have hx_pos : 0 < x := by linarith
    have heval_sum : (h t).eval x =
        (h t).leadingCoeff * x ^ s + ∑ k ∈ Finset.range s, (h t).coeff k * x ^ k := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm,
        Polynomial.leadingCoeff, hdeg]
    have htail : |∑ k ∈ Finset.range s, (h t).coeff k * x ^ k| ≤ M * x ^ (s - 1) := by
      calc |∑ k ∈ Finset.range s, (h t).coeff k * x ^ k|
          ≤ ∑ k ∈ Finset.range s, |(h t).coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range s, |(h t).coeff k| * x ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos hx_pos k)]
        _ ≤ ∑ k ∈ Finset.range s, (|f.coeff k| + |g.coeff k|) * x ^ (s - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ s - 1 := by
              have := Finset.mem_range.mp hk
              omega
            have hcoeff_le : |(h t).coeff k| ≤ |f.coeff k| + |g.coeff k| := by
              simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul]
              calc |(1 - t) * f.coeff k + t * g.coeff k|
                  ≤ |(1 - t) * f.coeff k| + |t * g.coeff k| := abs_add_le _ _
                _ = (1 - t) * |f.coeff k| + t * |g.coeff k| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]),
                      abs_of_nonneg ht.1]
                _ ≤ 1 * |f.coeff k| + 1 * |g.coeff k| := by
                    have h1 := mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1 - t ≤ 1)
                      (abs_nonneg (f.coeff k))
                    have h2 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (g.coeff k))
                    linarith
                _ = |f.coeff k| + |g.coeff k| := by ring
            have hpow_le : x ^ k ≤ x ^ (s - 1) :=
              pow_le_pow_right₀ hx1.le hk_le
            exact mul_le_mul hcoeff_le hpow_le (pow_nonneg hx_pos.le k) (by positivity)
        _ = M * x ^ (s - 1) := by rw [← Finset.sum_mul]
    have hpow_split : x ^ s = x * x ^ (s - 1) := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hlead_gt : M * x ^ (s - 1) < (h t).leadingCoeff * x ^ s := by
      rw [hpow_split, ← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (pow_pos hx_pos _)
      have hM_div : 1 + M / c_min < x := lt_of_le_of_lt (le_max_right _ _) hx
      have hMx : M < c_min * x := by
        have h1 : M / c_min < x := by linarith
        linarith [(div_lt_iff₀ hc_min_pos).mp h1]
      have hlcx : c_min * x ≤ (h t).leadingCoeff * x :=
        mul_le_mul_of_nonneg_right hlc hx_pos.le
      linarith
    have hneg_ge : -(M * x ^ (s - 1)) ≤ ∑ k ∈ Finset.range s, (h t).coeff k * x ^ k :=
      (abs_le.mp htail).1
    linarith
  -- Define S = {t ∈ [1/2, 1] | ∀ x ≥ a, 0 < (h t).eval x}
  set I : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  set S : Set ℝ := {t ∈ I | ∀ x : ℝ, a ≤ x → 0 < (h t).eval x}
  have hhalf_mem : (1 / 2 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, by norm_num⟩, fun x hx => ?_⟩
    rw [hh_half, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_pos (by norm_num) (eval_pos_of_splits_of_roots_le hfg_splits hfg_lc hsum (lt_of_lt_of_le hμa hx))
  have hone_not_mem : (1 : ℝ) ∉ S := by
    intro h1
    have hpos := h1.2 b hab
    have hev : (h 1).eval b = 0 := by
      simp [h, show g.eval b = 0 from hb]
    linarith
  -- Step A: S is relatively open in I: every t₀ ∈ S has a ball whose intersection with I lies in S.
  have hS_open : ∀ t₀ ∈ S, ∃ δ > 0, ∀ t ∈ I, |t - t₀| < δ → t ∈ S := by
    intro t₀ ht₀
    have hK_nonempty : (Set.Icc a R).Nonempty := ⟨a, le_rfl, hR_gt_a.le⟩
    have hcont : ContinuousOn (fun x => (h t₀).eval x) (Set.Icc a R) :=
      (h t₀).continuous.continuousOn
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hK_nonempty hcont
    set m : ℝ := (h t₀).eval x_min
    have hm_pos : 0 < m := ht₀.2 x_min hx_min_mem.1
    have hcont_diff : ContinuousOn (fun x => |g.eval x - f.eval x|) (Set.Icc a R) :=
      ((g.continuous.sub f.continuous).abs).continuousOn
    obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hK_nonempty hcont_diff
    set B : ℝ := |g.eval x_max - f.eval x_max|
    have hB_nonneg : 0 ≤ B := abs_nonneg _
    refine ⟨m / (B + 1), div_pos hm_pos (by linarith), fun t ht hdist => ⟨ht, fun x hx => ?_⟩⟩
    by_cases hxR : x ≤ R
    · have hxK : x ∈ Set.Icc a R := ⟨hx, hxR⟩
      have hm_le : m ≤ (h t₀).eval x := hx_min hxK
      have hB_ge : |g.eval x - f.eval x| ≤ B := hx_max hxK
      have hdiff : (h t).eval x = (h t₀).eval x + (t - t₀) * (g.eval x - f.eval x) := by
        simp only [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
      have herr : |(t - t₀) * (g.eval x - f.eval x)| < m := by
        rw [abs_mul]
        calc |t - t₀| * |g.eval x - f.eval x|
            ≤ |t - t₀| * B := mul_le_mul_of_nonneg_left hB_ge (abs_nonneg _)
          _ ≤ |t - t₀| * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ < (m / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hdist (by linarith)
          _ = m := div_mul_cancel₀ m (by linarith)
      have hlow : -m < (t - t₀) * (g.eval x - f.eval x) := (abs_lt.mp herr).1
      linarith
    · exact hh_pos_gt_R t ⟨by linarith [ht.1], ht.2⟩ x (not_le.mp hxR)
  -- Step B: For every t ∈ S and x > a, c_min * (x - a) ^ s ≤ (h t).eval x, so I ∩ closure S ⊆ S.
  have hS_lower : ∀ t ∈ S, ∀ x : ℝ, a < x → c_min * (x - a) ^ s ≤ (h t).eval x := by
    intro t ht x hx
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1.1], ht.1.2⟩
    have hsp : (h t).Splits := hsplit t ht01
    obtain ⟨hdeg, hlc⟩ := hh_deg_lc t ht01
    have hne : h t ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      linarith
    rw [hsp.eval_eq_prod_roots]
    have hcard : ((h t).roots.map (x - ·)).card = s := by
      rw [Multiset.card_map, hsp.natDegree_eq_card_roots.symm, hdeg]
    have hprod_ge : (x - a) ^ s ≤ ((h t).roots.map (x - ·)).prod := by
      rw [← hcard]
      refine multiset_prod_ge_pow_of_ge (by linarith) fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      have hr_lt : r < a := by
        by_contra hr_ge
        push Not at hr_ge
        have hpos := ht.2 r hr_ge
        have hzero : (h t).eval r = 0 := (Polynomial.mem_roots hne).mp hr
        linarith
      linarith
    exact mul_le_mul hlc hprod_ge (pow_nonneg (by linarith) s) (hc_min_pos.le.trans hlc)
  have hS_closed : I ∩ closure S ⊆ S := by
    intro t ⟨htI, ht_cl⟩
    refine ⟨htI, fun x hx => ?_⟩
    rcases hx.eq_or_lt with rfl | hlt
    · exact hh_pos_a t htI
    · have hcont_t : Continuous (fun τ : ℝ => (h τ).eval x) := by
        have : (fun τ : ℝ => (h τ).eval x) = fun τ => (1 - τ) * f.eval x + τ * g.eval x := by
          funext τ
          simp [h]
        rw [this]
        fun_prop
      have hclosed_set : IsClosed {τ : ℝ | c_min * (x - a) ^ s ≤ (h τ).eval x} :=
        isClosed_le continuous_const hcont_t
      have hsub : S ⊆ {τ : ℝ | c_min * (x - a) ^ s ≤ (h τ).eval x} :=
        fun τ hτ => hS_lower τ hτ x hlt
      have hge : c_min * (x - a) ^ s ≤ (h t).eval x :=
        closure_minimal hsub hclosed_set ht_cl
      have hpos : 0 < c_min * (x - a) ^ s := mul_pos hc_min_pos (pow_pos (by linarith) s)
      linarith
  -- Step C: Contradict connectedness of I = [1/2, 1].
  choose δ hδ_pos hδ_mem using hS_open
  let U : Set ℝ := ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ S), Metric.ball t₀ (δ t₀ ht₀)
  let V : Set ℝ := (closure S)ᶜ
  have hU_open : IsOpen U := isOpen_iUnion fun t₀ => isOpen_iUnion fun ht₀ => Metric.isOpen_ball
  have hV_open : IsOpen V := isClosed_closure.isOpen_compl
  have hIU_sub : I ∩ U ⊆ S := by
    intro t ⟨htI, htU⟩
    simp only [U, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at htU
    obtain ⟨t₀, ht₀, hdist⟩ := htU
    exact hδ_mem t₀ ht₀ t htI hdist
  have hI_cover : I ⊆ U ∪ V := by
    intro t htI
    by_cases htS : t ∈ S
    · left
      simp only [U, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq]
      exact ⟨t, htS, by simpa using hδ_pos t htS⟩
    · right
      intro ht_cl
      exact htS (hS_closed ⟨htI, ht_cl⟩)
  have hIU_ne : (I ∩ U).Nonempty := by
    refine ⟨1 / 2, hhalf_mem.1, ?_⟩
    simp only [U, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq]
    exact ⟨1 / 2, hhalf_mem, by simpa using hδ_pos (1 / 2) hhalf_mem⟩
  have hIV_ne : (I ∩ V).Nonempty := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    intro h1_cl
    exact hone_not_mem (hS_closed ⟨⟨by norm_num, le_rfl⟩, h1_cl⟩)
  obtain ⟨t, htI, htU, htV⟩ := isPreconnected_Icc U V hU_open hV_open hI_cover hIU_ne hIV_ne
  exact htV (subset_closure (hIU_sub ⟨htI, htU⟩))

/-- **Largest-root branching lemma:** if `f, g : ℝ[X]` have equal degree `s ≥ 1` and strictly
positive leading coefficients, every convex combination `(1 - t) f + t g` (`t ∈ [0, 1]`) splits
over `ℝ`, and every real root of `f + g` is at most `μ`, then either every real root of `f` is at
most `μ` or every real root of `g` is at most `μ`. -/
theorem largestRoot_branching {f g : Polynomial ℝ} {s : ℕ} {μ : ℝ}
    (hs : 1 ≤ s)
    (hf_deg : f.natDegree = s) (hg_deg : g.natDegree = s)
    (hf_lc : 0 < f.leadingCoeff) (hg_lc : 0 < g.leadingCoeff)
    (hsplit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Polynomial.C (1 - t) * f + Polynomial.C t * g).Splits)
    (hsum : ∀ x : ℝ, (f + g).IsRoot x → x ≤ μ) :
    (∀ x : ℝ, f.IsRoot x → x ≤ μ) ∨ (∀ x : ℝ, g.IsRoot x → x ≤ μ) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha_root, ha_gt⟩, ⟨b, hb_root, hb_gt⟩⟩ := h
  rcases le_total a b with hab | hba
  · exact largestRoot_branching_aux hs hf_deg hg_deg hf_lc hg_lc hsplit hsum ha_root hb_root
      ha_gt hab
  · have hsplit' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Polynomial.C (1 - t) * g + Polynomial.C t * f).Splits := by
      intro t ht
      have h1 := hsplit (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have heq : Polynomial.C (1 - t) * g + Polynomial.C t * f =
          Polynomial.C (1 - (1 - t)) * f + Polynomial.C (1 - t) * g := by
        simp only [sub_sub_cancel]
        ring
      rw [heq]
      exact h1
    have hsum' : ∀ x : ℝ, (g + f).IsRoot x → x ≤ μ := by
      intro x hx
      rw [add_comm] at hx
      exact hsum x hx
    exact largestRoot_branching_aux hs hg_deg hf_deg hg_lc hf_lc hsplit' hsum' hb_root ha_root
      hb_gt hba

end LargestRootBranching

end NLQC.Math
