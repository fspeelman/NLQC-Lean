module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone
public import NLQC.Math.InterlacingPolynomials

@[expose] public section

/-!
# Unconditional Ravichandran Principal-Submatrix Theorem
-/

namespace NLQC.Math

open Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator Topology

/-! ## Section 1: Orthogonal Projection Charpoly and Submatrix Sum Identity -/

section OrthoProjAndSubmatrixSum

/-- Every eigenvalue of an idempotent Hermitian matrix (`Pᴴ = P`, `P * P = P`) is `0` or `1`. -/
theorem eigenvalues_orthoProj_zero_or_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hPid : P * P = P) (i : ι) :
    hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
  let v : ι → ℂ := (hP.eigenvectorBasis i : EuclideanSpace ℂ ι)
  have hv_ne : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hP.eigenvectorBasis.orthonormal.ne_zero i)
  have hv_eig : P *ᵥ v = (hP.eigenvalues i : ℂ) • v := hP.mulVec_eigenvectorBasis i
  have hsq : ((hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ)) • v = (hP.eigenvalues i : ℂ) • v := by
    calc ((hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ)) • v
        = (hP.eigenvalues i : ℂ) • ((hP.eigenvalues i : ℂ) • v) := by rw [smul_smul]
      _ = (hP.eigenvalues i : ℂ) • (P *ᵥ v) := by rw [hv_eig]
      _ = P *ᵥ ((hP.eigenvalues i : ℂ) • v) := by rw [Matrix.mulVec_smul]
      _ = P *ᵥ (P *ᵥ v) := by rw [hv_eig]
      _ = (P * P) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = P *ᵥ v := by rw [hPid]
      _ = (hP.eigenvalues i : ℂ) • v := hv_eig
  have hsub : ((hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ) - (hP.eigenvalues i : ℂ)) • v = 0 := by
    rw [sub_smul, hsq, sub_self]
  have hc : (hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ) - (hP.eigenvalues i : ℂ) = 0 :=
    (smul_eq_zero.mp hsub).resolve_right hv_ne
  have hreal : hP.eigenvalues i * hP.eigenvalues i - hP.eigenvalues i = 0 := by
    apply Complex.ofReal_injective
    simpa using hc
  have hfac : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- The real characteristic polynomial of a rank-`s` orthogonal projection `P` on `ℂ^d` is
`(X - 1)^s * X^(d - s)`. -/
theorem charpoly_orthoProj {d s : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.IsHermitian) (hPid : P * P = P) (hPrank : P.rank = s) :
    hermitianRealCharpoly hP = (Polynomial.X - 1) ^ s * Polynomial.X ^ (d - s) := by
  let T : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => hP.eigenvalues i ≠ 0)
  have hTcard : T.card = s := by
    have hr := hP.rank_eq_card_non_zero_eigs
    rw [hPrank, Fintype.card_subtype] at hr
    exact hr.symm
  have hTccard : Tᶜ.card = d - s := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  unfold hermitianRealCharpoly
  rw [← Finset.prod_mul_prod_compl T]
  have h1 : ∏ i ∈ T, (Polynomial.X - Polynomial.C (hP.eigenvalues i)) = (Polynomial.X - 1) ^ s := by
    calc ∏ i ∈ T, (Polynomial.X - Polynomial.C (hP.eigenvalues i))
        = ∏ _i ∈ T, (Polynomial.X - 1) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : hP.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
          have h1 : hP.eigenvalues i = 1 :=
            (eigenvalues_orthoProj_zero_or_one hP hPid i).resolve_left hne
          rw [h1, map_one]
      _ = (Polynomial.X - 1) ^ T.card := Finset.prod_const _
      _ = (Polynomial.X - 1) ^ s := by rw [hTcard]
  have h0 : ∏ i ∈ Tᶜ, (Polynomial.X - Polynomial.C (hP.eigenvalues i)) = Polynomial.X ^ (d - s) := by
    calc ∏ i ∈ Tᶜ, (Polynomial.X - Polynomial.C (hP.eigenvalues i))
        = ∏ _i ∈ Tᶜ, Polynomial.X := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hnot : ¬ hP.eigenvalues i ≠ 0 := by
            simpa [T, Finset.mem_compl, Finset.mem_filter] using hi
          rw [not_not.mp hnot, map_zero, sub_zero]
      _ = Polynomial.X ^ Tᶜ.card := Finset.prod_const _
      _ = Polynomial.X ^ (d - s) := by rw [hTccard]
  rw [h1, h0]

private theorem sum_powersetCard_sub_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} (hr : r ≤ m) (f : Finset ι → ℂ) :
    ∑ S ∈ (Finset.univ : Finset ι).powersetCard m, ∑ T ∈ S.powersetCard r, f T =
      (((Fintype.card ι - r).choose (m - r) : ℕ) : ℂ) *
        ∑ T ∈ (Finset.univ : Finset ι).powersetCard r, f T := by
  have hinner : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
      ∑ T ∈ S.powersetCard r, f T =
        ∑ T ∈ (Finset.univ : Finset ι).powersetCard r, if T ⊆ S then f T else 0 := by
    intro S _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (((Finset.univ : Finset ι).powersetCard m).filter (fun S => T ⊆ S)).card =
      ((Finset.univ \ T).powersetCard (m - r)).card := by
    symm
    refine Finset.card_bij (fun U _ => T ∪ U) ?_ ?_ ?_
    · intro U hU
      obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint T U :=
        Finset.disjoint_left.mpr fun x hxT hxU => (Finset.mem_sdiff.mp (hUsub hxU)).2 hxT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hTcard, hUcard]
      omega
    · intro U₁ hU₁ U₂ hU₂ heq
      have hdisj₁ : Disjoint T U₁ :=
        Finset.disjoint_left.mpr fun x hxT hxU =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU₁).1 hxU)).2 hxT
      have hdisj₂ : Disjoint T U₂ :=
        Finset.disjoint_left.mpr fun x hxT hxU =>
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU₂).1 hxU)).2 hxT
      have hs := congrArg (· \ T) heq
      simpa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] using hs
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      refine ⟨S \ T, ?_, Finset.union_sdiff_of_subset hS.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      · rw [Finset.card_sdiff_of_subset hS.2, hS.1, hTcard]
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_univ, hTcard]

private theorem sum_submatrix_minors_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (S : Finset ι) (r : ℕ) :
    ∑ T' ∈ (Finset.univ : Finset S).powersetCard r,
        ((M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).submatrix
          (Subtype.val : T' → S) (Subtype.val : T' → S)).det =
      ∑ T ∈ S.powersetCard r,
        (M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)).det := by
  refine Finset.sum_bij (fun T' _ => T'.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro T' hT'
    rw [Finset.mem_powersetCard] at hT' ⊢
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
      exact u.2
    · rw [Finset.card_map, hT'.2]
  · intro T₁ _ T₂ _ heq
    ext u
    have h := congrArg (u.1 ∈ ·) heq
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
      exists_eq_right] at h
    simpa [u.2] using h
  · intro T hT
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    let T' : Finset S := Finset.univ.filter (fun u : S => u.1 ∈ T)
    have hmap : T'.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
      ext x
      simp only [T', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hTS hx, hx⟩⟩
    refine ⟨T', ?_, hmap⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard
    rw [hcard, hTcard]
  · intro T' _
    let T : Finset ι := T'.map ⟨Subtype.val, Subtype.val_injective⟩
    let e : T' ≃ T :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          have hyS : y.1 ∈ S := by
            obtain ⟨u, _, hu⟩ := Finset.mem_map.mp y.2
            exact hu ▸ u.2
          ⟨⟨y.1, hyS⟩, by
            obtain ⟨u, huT', hu⟩ := Finset.mem_map.mp y.2
            have hsub : (⟨y.1, hyS⟩ : S) = u := Subtype.ext hu.symm
            rw [hsub]
            exact huT'⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl }
    have hmat : (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).submatrix
        (Subtype.val : T' → S) (Subtype.val : T' → S) =
        (M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)).submatrix e e := by
      ext x y
      rfl
    rw [hmat, Matrix.det_submatrix_equiv_self]

/-- **Iterated-derivative identity for sums of principal-submatrix characteristic polynomials:**
for any Hermitian matrix `M` on a finite index type `ι` and `m ≤ Fintype.card ι`,
`((n - m)!) • ∑_{|S| = m} hermitianRealCharpoly (M_{S, S}) = D^{n - m} (hermitianRealCharpoly M)`. -/
theorem sum_submatrix_charpoly_eq_iterDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    (((Fintype.card ι - m).factorial : ℝ) •
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard m,
        hermitianRealCharpoly (hM.submatrix (Subtype.val : S → ι))) =
      Polynomial.derivative^[Fintype.card ι - m] (hermitianRealCharpoly hM) := by
  set n : ℕ := Fintype.card ι
  set k : ℕ := n - m
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [Polynomial.map_smul, Polynomial.map_sum, ← Polynomial.iterate_derivative_map,
    hermitianRealCharpoly_map_eq_charpoly]
  simp_rw [hermitianRealCharpoly_map_eq_charpoly]
  ext j
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_iterate_derivative]
  by_cases hj : j ≤ m
  · set r : ℕ := m - j
    have hr_le_m : r ≤ m := Nat.sub_le m j
    have hr_le_n : r ≤ n := hr_le_m.trans hm
    have hj_eq : j = m - r := by omega
    have hjk_eq : j + k = n - r := by omega
    have hterm : ∀ S ∈ (Finset.univ : Finset ι).powersetCard m,
        (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).charpoly.coeff j =
          (-1 : ℂ) ^ r * ∑ T ∈ S.powersetCard r,
            (M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι)).det := by
      intro S hS
      have hScard : Fintype.card S = m := by
        rw [Fintype.card_coe]
        exact (Finset.mem_powersetCard.mp hS).2
      have hcoeff := Matrix.charpoly_coeff_eq_sum_minors
        (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)) r (by omega)
      rw [hScard, ← hj_eq] at hcoeff
      rw [hcoeff, sum_submatrix_minors_eq]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powersetCard_sub_sum hr_le_m]
    rw [hjk_eq, Matrix.charpoly_coeff_eq_sum_minors M r hr_le_n, nsmul_eq_mul]
    have hchoose : (n - r).choose (m - r) = (j + k).choose k := by
      have h1 : n - r = j + k := by omega
      have h2 : m - r = j := by omega
      rw [h1, h2, Nat.choose_symm_add]
    have hdesc : (n - r).descFactorial k = k.factorial * (j + k).choose k := by
      rw [← hjk_eq, Nat.descFactorial_eq_factorial_mul_choose]
    rw [hchoose, hdesc]
    push_cast
    ring
  · have hjm : m < j := not_le.mp hj
    have hlhs : ∑ S ∈ (Finset.univ : Finset ι).powersetCard m,
        (M.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).charpoly.coeff j = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]
      exact hjm
    have hrhs : M.charpoly.coeff (j + k) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Matrix.charpoly_natDegree_eq_dim]
      omega
    rw [hlhs, hrhs, mul_zero, smul_zero]

end OrthoProjAndSubmatrixSum

/-! ## Section 2: Coordinate-by-Coordinate Interlacing Conditioning -/

section InterlacingConditioning

/-- Conditioned sum of real characteristic polynomials of `s × s` principal submatrices of `H`
over all `s`-subsets `S` containing `A` and disjoint from `B`. -/
noncomputable def condSubmatrixCharpoly {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (s : ℕ) (A B : Finset (Fin d)) : Polynomial ℝ :=
  ∑ S ∈ ((Finset.univ : Finset (Fin d)).powersetCard s).filter (fun S => A ⊆ S ∧ Disjoint S B),
    hermitianRealCharpoly (hH.submatrix (Subtype.val : S → Fin d))

private theorem weightedMinorCharpoly_eq_sum_cond {d s : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    (_hAs : A.card ≤ s) (hsB : s + B.card ≤ d)
    (w : (Finset.univ \ B : Finset (Fin d)) → ℝ)
    (hw_pos : ∀ u : (Finset.univ \ B : Finset (Fin d)), 0 < w u ↔ u.1 ∉ A) :
    weightedMinorCharpoly
        (hH.submatrix (Subtype.val : (Finset.univ \ B : Finset (Fin d)) → Fin d))
        w ((Finset.univ \ B : Finset (Fin d)).card - s) =
      ∑ S ∈ ((Finset.univ : Finset (Fin d)).powersetCard s).filter
          (fun S => A ⊆ S ∧ Disjoint S B),
        Polynomial.C
          (∏ u ∈ (Finset.univ : Finset (Finset.univ \ B : Finset (Fin d))).filter
              (fun u => u.1 ∉ S), w u) *
          hermitianRealCharpoly (hH.submatrix (Subtype.val : S → Fin d)) := by
  let U : Finset (Fin d) := Finset.univ \ B
  have hUcard : (Finset.univ \ B : Finset (Fin d)).card = d - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  have hsU : s ≤ (Finset.univ \ B : Finset (Fin d)).card := by omega
  unfold weightedMinorCharpoly
  refine Finset.sum_bij
    (fun W' _ => (Finset.univ \ W').map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
  · intro W' hW'
    obtain ⟨hW'sub, hW'card⟩ := Finset.mem_powersetCard.mp hW'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ W'),
        Finset.card_univ, Fintype.card_coe, hW'card]
      omega
    · intro a haA
      have haB : a ∉ B := Finset.disjoint_left.mp hdisj haA
      have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haB⟩
      refine Finset.mem_map.mpr ⟨⟨a, haU⟩, ?_, rfl⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun haW' => ?_⟩
      have hpos : 0 < w ⟨a, haU⟩ := (Finset.mem_filter.mp (hW'sub haW')).2
      exact (hw_pos ⟨a, haU⟩).mp hpos haA
    · refine Finset.disjoint_left.mpr fun x hxS hxB => ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxS
      exact (Finset.mem_sdiff.mp u.2).2 hxB
  · intro W₁ _ W₂ _ heq
    ext u
    have huB : u.1 ∉ B := (Finset.mem_sdiff.mp u.2).2
    have h := congrArg (u.1 ∈ ·) heq
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right] at h
    have h' : (u ∉ W₁) ↔ (u ∉ W₂) := by simpa [huB] using h
    tauto
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    obtain ⟨hScard, hAS, hSB⟩ := hS
    have hSU : S ⊆ U := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSB hx⟩
    let W' : Finset U := Finset.univ.filter (fun u : U => u.1 ∉ S)
    have hcomp : Finset.univ \ W' = Finset.univ.filter (fun u : U => u.1 ∈ S) := by
      ext u
      simp [W']
    have hmap : (Finset.univ \ W').map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      rw [hcomp]
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hSU hx, hx⟩⟩
    refine ⟨W', ?_, hmap⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun u huW' => ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have huS : u.1 ∉ S := (Finset.mem_filter.mp huW').2
      exact (hw_pos u).mpr fun huA => huS (hAS huA)
    · have hcard_comp : (Finset.univ \ W').card = s := by
        have h := congrArg Finset.card hmap
        rw [Finset.card_map, hScard] at h
        exact h
      have hcard_add : (Finset.univ \ W').card + W'.card = (Finset.univ \ B : Finset (Fin d)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W'), Finset.card_univ, Fintype.card_coe]
        have hW'le : W'.card ≤ U.card := by
          simpa [Fintype.card_coe] using Finset.card_le_univ W'
        have hUeq : U.card = (Finset.univ \ B : Finset (Fin d)).card := rfl
        omega
      omega
  · intro W' _
    let S : Finset (Fin d) := (Finset.univ \ W').map ⟨Subtype.val, Subtype.val_injective⟩
    have hW'_eq : W' = (Finset.univ : Finset U).filter (fun u : U => u.1 ∉ S) := by
      ext u
      have huB : u.1 ∉ B := (Finset.mem_sdiff.mp u.2).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sdiff,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      simp [huB]
    let e : (Finset.univ \ W' : Finset U) ≃ S :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          have hyU : y.1 ∈ U := by
            obtain ⟨u, _, hu⟩ := Finset.mem_map.mp y.2
            exact hu ▸ u.2
          ⟨⟨y.1, hyU⟩, by
            obtain ⟨u, hu, hval⟩ := Finset.mem_map.mp y.2
            have hsub : (⟨y.1, hyU⟩ : U) = u := Subtype.ext hval.symm
            rw [hsub]
            exact hu⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl }
    have hsub_eq :
        ((H.submatrix (Subtype.val : U → Fin d) (Subtype.val : U → Fin d)).submatrix
          (Subtype.val : (Finset.univ \ W' : Finset U) → U)
          (Subtype.val : (Finset.univ \ W' : Finset U) → U)) =
        (H.submatrix (Subtype.val : S → Fin d) (Subtype.val : S → Fin d)).submatrix e e := by
      ext x y
      rfl
    have hpoly : hermitianRealCharpoly
        ((hH.submatrix (Subtype.val : U → Fin d)).submatrix
          (Subtype.val : (Finset.univ \ W' : Finset U) → U)) =
        hermitianRealCharpoly (hH.submatrix (Subtype.val : S → Fin d)) := by
      rw [hermitianRealCharpoly_congr _ ((hH.submatrix (Subtype.val : S → Fin d)).submatrix e)
        hsub_eq, hermitianRealCharpoly_submatrix_equiv]
    rw [hpoly, ← hW'_eq]

private theorem card_spos_ge_sub {d s : ℕ} {A B : Finset (Fin d)}
    (hdisj : Disjoint A B) (hAs : A.card ≤ s) (_hsB : s + B.card ≤ d)
    (w : (Finset.univ \ B : Finset (Fin d)) → ℝ)
    (hw_pos : ∀ u : (Finset.univ \ B : Finset (Fin d)), 0 < w u ↔ u.1 ∉ A) :
    (Finset.univ \ B : Finset (Fin d)).card - s ≤
      ((Finset.univ : Finset (Finset.univ \ B : Finset (Fin d))).filter (fun u => 0 < w u)).card := by
  have hAU : A ⊆ (Finset.univ \ B : Finset (Fin d)) := fun a ha =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, Finset.disjoint_left.mp hdisj ha⟩
  have hSpos_eq :
      ((Finset.univ : Finset (Finset.univ \ B : Finset (Fin d))).filter (fun u => 0 < w u)).card =
        ((Finset.univ \ B : Finset (Fin d)) \ A).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_sdiff.mpr ⟨u.2, (hw_pos u).mp (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h
      exact Subtype.ext h
    · intro x hx
      obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
      exact ⟨⟨x, hxU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw_pos ⟨x, hxU⟩).mpr hxA⟩, rfl⟩
  rw [hSpos_eq, Finset.card_sdiff_of_subset hAU]
  omega

private theorem condSubmatrixCharpoly_splits {d s : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    (hAs : A.card ≤ s) (hsB : s + B.card ≤ d) :
    (condSubmatrixCharpoly hH s A B).Splits := by
  let U : Finset (Fin d) := Finset.univ \ B
  let w : U → ℝ := fun u => if u.1 ∈ A then 0 else 1
  have hw_nonneg : ∀ u : U, 0 ≤ w u := fun u => by
    dsimp [w]
    split_ifs <;> norm_num
  have hw_pos : ∀ u : U, 0 < w u ↔ u.1 ∉ A := fun u => by
    dsimp [w]
    split_ifs with h <;> simp [h]
  have heq := weightedMinorCharpoly_eq_sum_cond hH hdisj hAs hsB w hw_pos
  have hcond : condSubmatrixCharpoly hH s A B =
      weightedMinorCharpoly (hH.submatrix (Subtype.val : U → Fin d)) w (U.card - s) := by
    rw [heq]
    unfold condSubmatrixCharpoly
    refine Finset.sum_congr rfl fun S hS => ?_
    have hAS : A ⊆ S := (Finset.mem_filter.mp hS).2.1
    have hprod : (∏ u ∈ (Finset.univ : Finset U).filter (fun u => u.1 ∉ S), w u) = 1 := by
      refine Finset.prod_eq_one fun u hu => ?_
      have huS : u.1 ∉ S := (Finset.mem_filter.mp hu).2
      have huA : u.1 ∉ A := fun h => huS (hAS h)
      simp [w, huA]
    rw [hprod, map_one, one_mul]
  rw [hcond]
  exact splits_sum_weighted_submatrix_charpoly (hH.submatrix _) hw_nonneg
    (card_spos_ge_sub hdisj hAs hsB w hw_pos)

private theorem condSubmatrixCharpoly_nonempty_filter {d s : ℕ} {A B : Finset (Fin d)}
    (hdisj : Disjoint A B) (hAs : A.card ≤ s) (hsB : s + B.card ≤ d) :
    (((Finset.univ : Finset (Fin d)).powersetCard s).filter
      (fun S => A ⊆ S ∧ Disjoint S B)).Nonempty := by
  let U : Finset (Fin d) := Finset.univ \ B
  have hAU : A ⊆ U := fun a ha =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, Finset.disjoint_left.mp hdisj ha⟩
  have hUcard : U.card = d - B.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  have hCcard : s - A.card ≤ (U \ A).card := by
    rw [Finset.card_sdiff_of_subset hAU, hUcard]
    omega
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hCcard
  have hAV : Disjoint A V :=
    Finset.disjoint_left.mpr fun x hxA hxV => (Finset.mem_sdiff.mp (hVsub hxV)).2 hxA
  refine ⟨A ∪ V, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨?_, Finset.subset_union_left, ?_⟩
  · rw [Finset.card_union_of_disjoint hAV, hVcard]
    omega
  · refine Finset.disjoint_union_left.mpr ⟨hdisj, ?_⟩
    exact Finset.disjoint_left.mpr fun x hxV hxB =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hVsub hxV)).1).2 hxB

private theorem condSubmatrixCharpoly_deg_and_lc {d s : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    (hAs : A.card ≤ s) (hsB : s + B.card ≤ d) :
    (condSubmatrixCharpoly hH s A B).natDegree = s ∧
      0 < (condSubmatrixCharpoly hH s A B).leadingCoeff := by
  have hne := condSubmatrixCharpoly_nonempty_filter hdisj hAs hsB
  obtain ⟨hdeg, hlc⟩ := natDegree_and_leadingCoeff_sum_of_pos hne
    (p := fun S => hermitianRealCharpoly (hH.submatrix (Subtype.val : S → Fin d)))
    (s := s)
    (fun S hS => by
      rw [hermitianRealCharpoly_natDegree, Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
    (fun S _ => by
      rw [hermitianRealCharpoly_leadingCoeff]
      norm_num)
  unfold condSubmatrixCharpoly
  refine ⟨hdeg, ?_⟩
  rw [hlc]
  exact Finset.sum_pos (fun S _ => by rw [hermitianRealCharpoly_leadingCoeff]; norm_num) hne

private theorem condSubmatrixCharpoly_split_insert {d s : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {A B : Finset (Fin d)} (i : Fin d) :
    condSubmatrixCharpoly hH s A B =
      condSubmatrixCharpoly hH s (insert i A) B + condSubmatrixCharpoly hH s A (insert i B) := by
  unfold condSubmatrixCharpoly
  rw [← Finset.sum_filter_add_sum_filter_not
    (((Finset.univ : Finset (Fin d)).powersetCard s).filter (fun S => A ⊆ S ∧ Disjoint S B))
    (fun S => i ∈ S)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.disjoint_insert_right]
    tauto

private theorem condSubmatrixCharpoly_convex_splits {d s : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {A B : Finset (Fin d)} (hdisj : Disjoint A B)
    (hAs : A.card < s) (hsB : s + B.card < d)
    {i : Fin d} (hiA : i ∉ A) (hiB : i ∉ B) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Polynomial.C (1 - t) * condSubmatrixCharpoly hH s (insert i A) B +
      Polynomial.C t * condSubmatrixCharpoly hH s A (insert i B)).Splits := by
  have hdisjA : Disjoint (insert i A) B := Finset.disjoint_insert_left.mpr ⟨hiB, hdisj⟩
  have hdisjB : Disjoint A (insert i B) := Finset.disjoint_insert_right.mpr ⟨hiA, hdisj⟩
  have hAs' : (insert i A).card ≤ s := by rw [Finset.card_insert_of_notMem hiA]; omega
  have hsB' : s + (insert i B).card ≤ d := by rw [Finset.card_insert_of_notMem hiB]; omega
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp only [sub_zero, map_one, one_mul, map_zero, zero_mul, add_zero]
    exact condSubmatrixCharpoly_splits hH hdisjA hAs' hsB.le
  rcases ht.2.eq_or_lt with rfl | ht1
  · simp only [sub_self, map_zero, zero_mul, map_one, one_mul, zero_add]
    exact condSubmatrixCharpoly_splits hH hdisjB hAs.le hsB'
  -- Interior case 0 < t < 1: realize as C (1 - t) * weightedMinorCharpoly on U = univ \ B
  let U : Finset (Fin d) := Finset.univ \ B
  have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiB⟩
  have h1mt : 0 < 1 - t := by linarith
  let w : U → ℝ := fun u => if u.1 ∈ A then 0 else if u.1 = i then t / (1 - t) else 1
  have hw_nonneg : ∀ u : U, 0 ≤ w u := fun u => by
    dsimp [w]
    split_ifs
    · exact le_rfl
    · exact (div_pos ht0 h1mt).le
    · norm_num
  have hw_pos : ∀ u : U, 0 < w u ↔ u.1 ∉ A := fun u => by
    dsimp [w]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h1, div_pos ht0 h1mt]
    · simp [h1]
  have hwm := weightedMinorCharpoly_eq_sum_cond hH hdisj hAs.le hsB.le w hw_pos
  have hwm_split :
      weightedMinorCharpoly (hH.submatrix (Subtype.val : U → Fin d)) w (U.card - s) =
        condSubmatrixCharpoly hH s (insert i A) B +
          Polynomial.C (t / (1 - t)) * condSubmatrixCharpoly hH s A (insert i B) := by
    rw [hwm, ← Finset.sum_filter_add_sum_filter_not _ (fun S => i ∈ S)]
    congr 1
    · unfold condSubmatrixCharpoly
      refine Finset.sum_congr ?_ fun S hS => ?_
      · ext S
        simp only [Finset.mem_filter, Finset.insert_subset_iff]
        tauto
      · obtain ⟨hiS, hAS⟩ := Finset.insert_subset_iff.mp (Finset.mem_filter.mp hS).2.1
        have hprod : (∏ u ∈ (Finset.univ : Finset U).filter (fun u => u.1 ∉ S), w u) = 1 := by
          refine Finset.prod_eq_one fun u hu => ?_
          have huS : u.1 ∉ S := (Finset.mem_filter.mp hu).2
          have huA : u.1 ∉ A := fun h => huS (hAS h)
          have hui : u.1 ≠ i := fun h => huS (h ▸ hiS)
          simp [w, huA, hui]
        rw [hprod, map_one, one_mul]
    · unfold condSubmatrixCharpoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr ?_ fun S hS => ?_
      · ext S
        simp only [Finset.mem_filter, Finset.disjoint_insert_right]
        tauto
      · have hS' := Finset.mem_filter.mp hS
        have hAS : A ⊆ S := hS'.2.1
        have hiS : i ∉ S := (Finset.disjoint_insert_right.mp hS'.2.2).1
        let ui : U := ⟨i, hiU⟩
        have hui_mem : ui ∈ (Finset.univ : Finset U).filter (fun u => u.1 ∉ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
        have hprod : (∏ u ∈ (Finset.univ : Finset U).filter (fun u => u.1 ∉ S), w u) =
            t / (1 - t) := by
          rw [← Finset.mul_prod_erase _ _ hui_mem]
          have hwi : w ui = t / (1 - t) := by simp [w, ui, hiA]
          have herase : (∏ u ∈ ((Finset.univ : Finset U).filter (fun u => u.1 ∉ S)).erase ui, w u) =
              1 := by
            refine Finset.prod_eq_one fun u hu => ?_
            have hne : u ≠ ui := (Finset.mem_erase.mp hu).1
            have huS : u.1 ∉ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
            have huA : u.1 ∉ A := fun h => huS (hAS h)
            have hui : u.1 ≠ i := fun h => hne (Subtype.ext h)
            simp [w, huA, hui]
          rw [hwi, herase, mul_one]
        rw [hprod]
  have hscale :
      Polynomial.C (1 - t) * condSubmatrixCharpoly hH s (insert i A) B +
        Polynomial.C t * condSubmatrixCharpoly hH s A (insert i B) =
      Polynomial.C (1 - t) *
        weightedMinorCharpoly (hH.submatrix (Subtype.val : U → Fin d)) w (U.card - s) := by
    rw [hwm_split, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ t h1mt.ne']
  rw [hscale]
  exact (Polynomial.Splits.C _).mul (splits_sum_weighted_submatrix_charpoly (hH.submatrix _)
    hw_nonneg (card_spos_ge_sub hdisj hAs.le hsB.le w hw_pos))

private theorem exists_submatrix_roots_le_of_cond_roots_le {d s : ℕ} (hs : 1 ≤ s)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {μ : ℝ} :
    ∀ (k : ℕ) (A B : Finset (Fin d)),
      Disjoint A B → A.card ≤ s → s + B.card ≤ d → d - A.card - B.card = k →
      (∀ x : ℝ, (condSubmatrixCharpoly hH s A B).IsRoot x → x ≤ μ) →
      ∃ R : Finset (Fin d), R.card = s ∧
        ∀ x : ℝ, (hermitianRealCharpoly (hH.submatrix (Subtype.val : R → Fin d))).IsRoot x →
          x ≤ μ := by
  intro k
  induction k with
  | zero =>
    intro A B hdisj hAs hsB hk hroots
    have hAeq : A.card = s := by omega
    refine ⟨A, hAeq, ?_⟩
    have hfilt : ((Finset.univ : Finset (Fin d)).powersetCard s).filter
        (fun S => A ⊆ S ∧ Disjoint S B) = {A} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hScard, hAS, _⟩
        exact (Finset.eq_of_subset_of_card_le hAS (by omega)).symm
      · rintro rfl
        exact ⟨hAeq, Finset.Subset.refl _, hdisj⟩
    have hcond : condSubmatrixCharpoly hH s A B =
        hermitianRealCharpoly (hH.submatrix (Subtype.val : A → Fin d)) := by
      unfold condSubmatrixCharpoly
      rw [hfilt, Finset.sum_singleton]
    rw [← hcond]
    exact hroots
  | succ k ih =>
    intro A B hdisj hAs hsB hk hroots
    by_cases hAeq : A.card = s
    · refine ⟨A, hAeq, ?_⟩
      have hfilt : ((Finset.univ : Finset (Fin d)).powersetCard s).filter
          (fun S => A ⊆ S ∧ Disjoint S B) = {A} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hScard, hAS, _⟩
          exact (Finset.eq_of_subset_of_card_le hAS (by omega)).symm
        · rintro rfl
          exact ⟨hAeq, Finset.Subset.refl _, hdisj⟩
      have hcond : condSubmatrixCharpoly hH s A B =
          hermitianRealCharpoly (hH.submatrix (Subtype.val : A → Fin d)) := by
        unfold condSubmatrixCharpoly
        rw [hfilt, Finset.sum_singleton]
      rw [← hcond]
      exact hroots
    by_cases hBeq : s + B.card = d
    · let R : Finset (Fin d) := Finset.univ \ B
      have hRcard : R.card = s := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
        omega
      refine ⟨R, hRcard, ?_⟩
      have hfilt : ((Finset.univ : Finset (Fin d)).powersetCard s).filter
          (fun S => A ⊆ S ∧ Disjoint S B) = {R} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hScard, _, hSB⟩
          have hSR : S ⊆ R := fun x hx =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hSB hx⟩
          exact Finset.eq_of_subset_of_card_le hSR (by omega)
        · rintro rfl
          refine ⟨hRcard, fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
            Finset.disjoint_left.mp hdisj ha⟩,
            Finset.disjoint_left.mpr fun x hxR hxB => (Finset.mem_sdiff.mp hxR).2 hxB⟩
      have hcond : condSubmatrixCharpoly hH s A B =
          hermitianRealCharpoly (hH.submatrix (Subtype.val : R → Fin d)) := by
        unfold condSubmatrixCharpoly
        rw [hfilt, Finset.sum_singleton]
      rw [← hcond]
      exact hroots
    -- Strict interior case: A.card < s and s + B.card < d. Pick i ∈ (univ \ B) \ A.
    have hAlt : A.card < s := lt_of_le_of_ne hAs hAeq
    have hBlt : s + B.card < d := lt_of_le_of_ne hsB hBeq
    let C : Finset (Fin d) := (Finset.univ \ B) \ A
    have hCcard : 0 < C.card := by
      have hAU : A ⊆ Finset.univ \ B := fun a ha =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, Finset.disjoint_left.mp hdisj ha⟩
      rw [Finset.card_sdiff_of_subset hAU, Finset.card_sdiff_of_subset (Finset.subset_univ B),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hiC⟩ := Finset.card_pos.mp hCcard
    have hiA : i ∉ A := (Finset.mem_sdiff.mp hiC).2
    have hiB : i ∉ B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiC).1).2
    have hdisjA : Disjoint (insert i A) B := Finset.disjoint_insert_left.mpr ⟨hiB, hdisj⟩
    have hdisjB : Disjoint A (insert i B) := Finset.disjoint_insert_right.mpr ⟨hiA, hdisj⟩
    have hAs' : (insert i A).card ≤ s := by rw [Finset.card_insert_of_notMem hiA]; omega
    have hsB' : s + (insert i B).card ≤ d := by rw [Finset.card_insert_of_notMem hiB]; omega
    obtain ⟨hf_deg, hf_lc⟩ := condSubmatrixCharpoly_deg_and_lc hH hdisjA hAs' hBlt.le
    obtain ⟨hg_deg, hg_lc⟩ := condSubmatrixCharpoly_deg_and_lc hH hdisjB hAlt.le hsB'
    have hsum_roots : ∀ x : ℝ,
        (condSubmatrixCharpoly hH s (insert i A) B +
          condSubmatrixCharpoly hH s A (insert i B)).IsRoot x → x ≤ μ := by
      rw [← condSubmatrixCharpoly_split_insert hH i]
      exact hroots
    have hbranch := largestRoot_branching hs hf_deg hg_deg hf_lc hg_lc
      (fun t ht => condSubmatrixCharpoly_convex_splits hH hdisj hAlt hBlt hiA hiB ht)
      hsum_roots
    rcases hbranch with hleft | hright
    · exact ih (insert i A) B hdisjA hAs' hBlt.le
        (by rw [Finset.card_insert_of_notMem hiA]; omega) hleft
    · exact ih A (insert i B) hdisjB hAlt.le hsB'
        (by rw [Finset.card_insert_of_notMem hiB]; omega) hright

/-- **Interlacing conditioning selection:** if `1 ≤ s ≤ d` and every real root of
`D^{d - s} (hermitianRealCharpoly hH)` is at most `μ`, then there exists an `s`-subset
`R : Finset (Fin d)` whose principal submatrix `H_{R, R}` has all eigenvalues at most `μ`. -/
theorem exists_submatrix_roots_le_of_iterDeriv_roots_le {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) {μ : ℝ}
    (hroots : ∀ x : ℝ, (Polynomial.derivative^[d - s] (hermitianRealCharpoly hH)).IsRoot x →
      x ≤ μ) :
    ∃ R : Finset (Fin d), R.card = s ∧
      ∀ x : ℝ, (hermitianRealCharpoly (hH.submatrix (Subtype.val : R → Fin d))).IsRoot x →
        x ≤ μ := by
  have hcond_empty : condSubmatrixCharpoly hH s ∅ ∅ =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard s,
        hermitianRealCharpoly (hH.submatrix (Subtype.val : S → Fin d)) := by
    unfold condSubmatrixCharpoly
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp
  have hiter := sum_submatrix_charpoly_eq_iterDeriv hH (m := s) (by simpa using hsd)
  simp only [Fintype.card_fin] at hiter
  have hroots_empty : ∀ x : ℝ, (condSubmatrixCharpoly hH s ∅ ∅).IsRoot x → x ≤ μ := by
    intro x hx
    apply hroots x
    rw [Polynomial.IsRoot, ← hiter, ← hcond_empty, Polynomial.eval_smul, smul_eq_mul, hx, mul_zero]
  exact exists_submatrix_roots_le_of_cond_roots_le hs hH d ∅ ∅ (Finset.disjoint_empty_left ∅)
    (by simp) (by simp [hsd]) (by simp) hroots_empty

end InterlacingConditioning

/-! ## Section 3: Exact ODE and 1-Term Rational Riccati Barrier -/

section RiccatiBarrier

private theorem iterDeriv_mul_deg_le_one {k : ℕ} (hk : 1 ≤ k) (q p : Polynomial ℝ)
    (hp : p.natDegree ≤ 1) :
    Polynomial.derivative^[k] (q * p) =
      Polynomial.derivative^[k] q * p +
        Polynomial.C (k : ℝ) * (Polynomial.derivative^[k - 1] q * Polynomial.derivative p) := by
  rw [Polynomial.iterate_derivative_mul]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.choose_zero_right, Nat.sub_zero,
      Function.iterate_zero, id_eq, Nat.choose_one_right, Function.iterate_one, nsmul_eq_mul,
      Nat.cast_one, ← Polynomial.C_eq_natCast, map_one, one_mul]
  · intro j _ hjnot
    have hj2 : 2 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      omega
    have hp0 : Polynomial.derivative^[j] p = 0 :=
      Polynomial.iterate_derivative_eq_zero (by omega)
    rw [hp0, mul_zero, smul_zero]

private theorem iterDeriv_mul_deg_le_two {k : ℕ} (hk : 2 ≤ k) (q p : Polynomial ℝ)
    (hp : p.natDegree ≤ 2) :
    Polynomial.derivative^[k] (q * p) =
      Polynomial.derivative^[k] q * p +
        Polynomial.C (k : ℝ) * (Polynomial.derivative^[k - 1] q * Polynomial.derivative p) +
        Polynomial.C ((k.choose 2 : ℕ) : ℝ) *
          (Polynomial.derivative^[k - 2] q * Polynomial.derivative^[2] p) := by
  rw [Polynomial.iterate_derivative_mul]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [Nat.choose_zero_right, Nat.sub_zero, Function.iterate_zero, id_eq, one_smul,
      Nat.choose_one_right, Function.iterate_one, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
    ring
  · intro j _ hjnot
    have hj3 : 3 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      omega
    have hp0 : Polynomial.derivative^[j] p = 0 :=
      Polynomial.iterate_derivative_eq_zero (by omega)
    rw [hp0, mul_zero, smul_zero]

/-- **Exact polynomial ODE for `y = D^{d - s}((X - 1)^s X^{d - s})`:**
letting `a = d - s` and `b = d - 2 * s`, `y` satisfies
`X (1 - X) y'' + (1 - (b + 2) X) y' + s (a + 1) y = 0`. -/
theorem jacobi_iterDeriv_ode {d s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < d) :
    let a : ℕ := d - s
    let b : ℕ := d - 2 * s
    let y : Polynomial ℝ := Polynomial.derivative^[a] ((Polynomial.X - 1) ^ s * Polynomial.X ^ a)
    Polynomial.X * (1 - Polynomial.X) * y.derivative.derivative +
      (1 - Polynomial.C ((b : ℝ) + 2) * Polynomial.X) * y.derivative +
      Polynomial.C ((s : ℝ) * ((a : ℝ) + 1)) * y = 0 := by
  intro a b y
  have ha2 : 2 ≤ a := by omega
  let f : Polynomial ℝ := (Polynomial.X - 1) ^ s * Polynomial.X ^ a
  -- First-order ODE for f: f' * (X * (1 - X)) = f * (C a - C d * X).
  have hf_ode : f.derivative * (Polynomial.X * (1 - Polynomial.X)) =
      f * (Polynomial.C (a : ℝ) - Polynomial.C (d : ℝ) * Polynomial.X) := by
    have hdf : f.derivative =
        Polynomial.C (s : ℝ) * (Polynomial.X - 1) ^ (s - 1) * Polynomial.X ^ a +
          (Polynomial.X - 1) ^ s * (Polynomial.C (a : ℝ) * Polynomial.X ^ (a - 1)) := by
      simp only [f, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one, sub_zero,
        mul_one]
    have hs_pow : (Polynomial.X - 1 : Polynomial ℝ) ^ (s - 1) * (Polynomial.X - 1) =
        (Polynomial.X - 1) ^ s := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    have ha_pow : (Polynomial.X : Polynomial ℝ) ^ (a - 1) * Polynomial.X = Polynomial.X ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have hda : (d : ℝ) = (a : ℝ) + (s : ℝ) := by
      have : d = a + s := by omega
      exact_mod_cast this
    rw [hdf, add_mul]
    have h1 : Polynomial.C (s : ℝ) * (Polynomial.X - 1) ^ (s - 1) * Polynomial.X ^ a *
        (Polynomial.X * (1 - Polynomial.X)) =
        -Polynomial.C (s : ℝ) * Polynomial.X * f := by
      calc Polynomial.C (s : ℝ) * (Polynomial.X - 1) ^ (s - 1) * Polynomial.X ^ a *
            (Polynomial.X * (1 - Polynomial.X))
          = -Polynomial.C (s : ℝ) * Polynomial.X *
              (((Polynomial.X - 1) ^ (s - 1) * (Polynomial.X - 1)) * Polynomial.X ^ a) := by ring
        _ = -Polynomial.C (s : ℝ) * Polynomial.X * f := by rw [hs_pow]
    have h2 : (Polynomial.X - 1) ^ s * (Polynomial.C (a : ℝ) * Polynomial.X ^ (a - 1)) *
        (Polynomial.X * (1 - Polynomial.X)) =
        Polynomial.C (a : ℝ) * (1 - Polynomial.X) * f := by
      calc (Polynomial.X - 1) ^ s * (Polynomial.C (a : ℝ) * Polynomial.X ^ (a - 1)) *
            (Polynomial.X * (1 - Polynomial.X))
          = Polynomial.C (a : ℝ) * (1 - Polynomial.X) *
              ((Polynomial.X - 1) ^ s * (Polynomial.X ^ (a - 1) * Polynomial.X)) := by ring
        _ = Polynomial.C (a : ℝ) * (1 - Polynomial.X) * f := by rw [ha_pow]
    rw [h1, h2, hda, map_add]
    ring
  -- Differentiate both sides (a + 1) times using degree-≤2 and degree-≤1 Leibniz rules.
  have hdiff := congrArg (Polynomial.derivative^[a + 1]) hf_ode
  let p₂ : Polynomial ℝ := Polynomial.X * (1 - Polynomial.X)
  let p₁ : Polynomial ℝ := Polynomial.C (a : ℝ) - Polynomial.C (d : ℝ) * Polynomial.X
  have hp₂_deg : p₂.natDegree ≤ 2 := by
    have : p₂ = Polynomial.X - Polynomial.X ^ 2 := by dsimp [p₂]; ring
    rw [this]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X]; decide
    · rw [Polynomial.natDegree_X_pow]
  have hp₁_deg : p₁.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; decide
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
  have hp₂_d1 : Polynomial.derivative p₂ = 1 - Polynomial.C (2 : ℝ) * Polynomial.X := by
    have : p₂ = Polynomial.X - Polynomial.X ^ 2 := by dsimp [p₂]; ring
    rw [this]
    simp [Polynomial.derivative_pow]
  have hp₂_d2 : Polynomial.derivative^[2] p₂ = -Polynomial.C (2 : ℝ) := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hp₂_d1]
    simp
  have hp₁_d1 : Polynomial.derivative p₁ = -Polynomial.C (d : ℝ) := by
    simp [p₁]
  rw [iterDeriv_mul_deg_le_two (by omega : 2 ≤ a + 1) f.derivative p₂ hp₂_deg,
    iterDeriv_mul_deg_le_one (by omega : 1 ≤ a + 1) f p₁ hp₁_deg] at hdiff
  have hd_shift0 : Polynomial.derivative^[a + 1] f.derivative = y.derivative.derivative := by
    change Polynomial.derivative^[a + 1] (Polynomial.derivative f) =
      Polynomial.derivative (Polynomial.derivative (Polynomial.derivative^[a] f))
    rw [← Function.iterate_succ_apply Polynomial.derivative (a + 1) f,
      Function.iterate_succ_apply' Polynomial.derivative (a + 1) f,
      Function.iterate_succ_apply' Polynomial.derivative a f]
  have hd_shift1 : Polynomial.derivative^[a + 1 - 1] f.derivative = y.derivative := by
    simp only [Nat.add_sub_cancel]
    change Polynomial.derivative^[a] (Polynomial.derivative f) =
      Polynomial.derivative (Polynomial.derivative^[a] f)
    rw [← Function.iterate_succ_apply Polynomial.derivative a f,
      Function.iterate_succ_apply' Polynomial.derivative a f]
  have hd_shift2 : Polynomial.derivative^[a + 1 - 2] f.derivative = y := by
    have hsub : a + 1 - 2 = a - 1 := by omega
    rw [hsub]
    change Polynomial.derivative^[a - 1] (Polynomial.derivative f) = Polynomial.derivative^[a] f
    rw [← Function.iterate_succ_apply Polynomial.derivative (a - 1) f, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hf_shift1 : Polynomial.derivative^[a + 1] f = y.derivative := by
    rw [Function.iterate_succ_apply' Polynomial.derivative a f]
  have hf_shift0 : Polynomial.derivative^[a + 1 - 1] f = y := by
    simp only [Nat.add_sub_cancel]
    rfl
  rw [hd_shift0, hd_shift1, hd_shift2, hf_shift1, hf_shift0, hp₂_d1, hp₂_d2, hp₁_d1] at hdiff
  have hchoose2 : (((a + 1).choose 2 : ℕ) : ℝ) * 2 = ((a : ℝ) + 1) * (a : ℝ) := by
    have hnat : 2 * (a + 1).choose 2 = (a + 1) * a := by
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (a + 1) 2
      have hval : (a + 1).descFactorial 2 = (a + 1) * a := by
        simp [Nat.descFactorial_succ, mul_comm]
      rw [hval, Nat.factorial_two] at hdesc
      exact hdesc.symm
    have hreal : (2 : ℝ) * (((a + 1).choose 2 : ℕ) : ℝ) = ((a : ℝ) + 1) * (a : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hCchoose : Polynomial.C (((a + 1).choose 2 : ℕ) : ℝ) * (-Polynomial.C (2 : ℝ)) =
      -Polynomial.C (((a : ℝ) + 1) * (a : ℝ)) := by
    rw [mul_neg, ← map_mul, hchoose2]
  have hbd : (d : ℝ) = (b : ℝ) + 2 * (s : ℝ) := by
    have : d = b + 2 * s := by omega
    exact_mod_cast this
  have hba : (a : ℝ) = (b : ℝ) + (s : ℝ) := by
    have : a = b + s := by omega
    exact_mod_cast this
  have hterm_choose :
      Polynomial.C (((a + 1).choose 2 : ℕ) : ℝ) * (y * -Polynomial.C (2 : ℝ)) =
      y * -Polynomial.C (((a : ℝ) + 1) * (a : ℝ)) := by
    rw [← mul_assoc, mul_comm (Polynomial.C (((a + 1).choose 2 : ℕ) : ℝ)) y, mul_assoc, hCchoose]
  have hdiff' :
      y.derivative.derivative * p₂ +
        Polynomial.C ((a : ℝ) + 1) * (y.derivative * (1 - Polynomial.C (2 : ℝ) * Polynomial.X)) +
        y * (-Polynomial.C (((a : ℝ) + 1) * (a : ℝ))) =
      y.derivative * (Polynomial.C (a : ℝ) - Polynomial.C (d : ℝ) * Polynomial.X) +
        Polynomial.C ((a : ℝ) + 1) * (y * (-Polynomial.C (d : ℝ))) := by
    rw [← hterm_choose, ← Nat.cast_one, ← Nat.cast_add]
    exact hdiff
  -- Rearrange hdiff' using d = b + 2s and a = b + s.
  have hsub :
      Polynomial.X * (1 - Polynomial.X) * y.derivative.derivative +
        (1 - Polynomial.C ((b : ℝ) + 2) * Polynomial.X) * y.derivative +
        Polynomial.C ((s : ℝ) * ((a : ℝ) + 1)) * y =
      (y.derivative.derivative * p₂ +
        Polynomial.C ((a : ℝ) + 1) * (y.derivative * (1 - Polynomial.C (2 : ℝ) * Polynomial.X)) +
        y * (-Polynomial.C (((a : ℝ) + 1) * (a : ℝ)))) -
      (y.derivative * (Polynomial.C (a : ℝ) - Polynomial.C (d : ℝ) * Polynomial.X) +
        Polynomial.C ((a : ℝ) + 1) * (y * (-Polynomial.C (d : ℝ)))) := by
    dsimp only [p₂]
    rw [hbd, hba]
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring
  rw [hsub, hdiff', sub_self]

/-- For `1 ≤ s`, `2 * s < d`, `y = D^{d - s}((X - 1)^s X^{d - s})` is strictly positive on
`[1, ∞)`. -/
theorem jacobi_iterDeriv_pos_of_one_le {d s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < d)
    {x : ℝ} (hx : 1 ≤ x) :
    0 < (Polynomial.derivative^[d - s] ((Polynomial.X - 1) ^ s * Polynomial.X ^ (d - s))).eval x := by
  set a : ℕ := d - s
  have hsa : s < a := by omega
  have hXsub1 : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 := by simp
  rw [hXsub1, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  have hnonneg : ∀ k ∈ Finset.range (a + 1),
      0 ≤ (a.choose k • (Polynomial.derivative^[a - k] ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ s) *
        Polynomial.derivative^[k] (Polynomial.X ^ a))).eval x := by
    intro k _
    rw [Polynomial.iterate_derivative_X_sub_pow, Polynomial.iterate_derivative_X_pow_eq_smul]
    simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_natCast, nsmul_eq_mul]
    have hx0 : 0 ≤ x := by linarith
    have hx1 : 0 ≤ x - 1 := by linarith
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx1 _))
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)))
  have hk_mem : a - s ∈ Finset.range (a + 1) := by
    rw [Finset.mem_range]
    omega
  refine Finset.sum_pos' hnonneg ⟨a - s, hk_mem, ?_⟩
  have hsub : a - (a - s) = s := by omega
  rw [hsub, Polynomial.iterate_derivative_X_sub_pow_self,
    Polynomial.iterate_derivative_X_pow_eq_smul, hsub]
  simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, nsmul_eq_mul]
  have hch_pos : 0 < (a.choose (a - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a - s ≤ a)
  have hfac_pos : 0 < (s.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos s
  have hdesc_pos : 0 < (a.descFactorial (a - s) : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos (a - s)) (Nat.choose_pos (by omega : a - s ≤ a))
  have hx_pos : 0 < x ^ s := pow_pos (by linarith) s
  positivity

/-- **Exact 1-term rational Riccati barrier root bound:** for `1 ≤ s` and `2 * s < d`, every real
root `r` of `y = D^{d - s}((X - 1)^s X^{d - s})` satisfies `r < 4 s (d - s) / d^2`. -/
theorem riccati_barrier_root_bound {d s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < d)
    {r₀ : ℝ}
    (hr₀ : (Polynomial.derivative^[d - s]
      ((Polynomial.X - 1) ^ s * Polynomial.X ^ (d - s))).IsRoot r₀) :
    r₀ < 4 * (s : ℝ) * ((d - s : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  set a : ℕ := d - s
  set b : ℕ := d - 2 * s
  set y : Polynomial ℝ := Polynomial.derivative^[a] ((Polynomial.X - 1) ^ s * Polynomial.X ^ a)
  set x₀ : ℝ := 4 * (s : ℝ) * (a : ℝ) / (d : ℝ) ^ 2
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hda : (d : ℝ) = (a : ℝ) + (s : ℝ) := by exact_mod_cast (by omega : d = a + s)
  have hab : (a : ℝ) = (b : ℝ) + (s : ℝ) := by exact_mod_cast (by omega : a = b + s)
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt_one : x₀ < 1 := by
    rw [div_lt_one (sq_pos_of_pos hd_pos)]
    have hsq : (d : ℝ) ^ 2 - 4 * (s : ℝ) * (a : ℝ) = (b : ℝ) ^ 2 := by
      rw [hda, hab]
      ring
    nlinarith [sq_pos_of_pos hb_pos]
  by_contra hnot
  push Not at hnot
  have hy_pos_one : ∀ x : ℝ, 1 ≤ x → 0 < y.eval x := fun x hx =>
    jacobi_iterDeriv_pos_of_one_le hs h2s hx
  have hy_ne : y ≠ 0 := by
    intro h0
    have := hy_pos_one 1 le_rfl
    rw [h0, Polynomial.eval_zero] at this
    linarith
  have hr₀_mem : r₀ ∈ y.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hy_ne).mpr hr₀)
  have hroots_ne : y.roots.toFinset.Nonempty := ⟨r₀, hr₀_mem⟩
  set r : ℝ := y.roots.toFinset.max' hroots_ne
  have hr_mem : r ∈ y.roots := Multiset.mem_toFinset.mp (Finset.max'_mem _ hroots_ne)
  have hr_root : y.IsRoot r := (Polynomial.mem_roots hy_ne).mp hr_mem
  have hr_ge_x₀ : x₀ ≤ r := hnot.trans (Finset.le_max' _ r₀ hr₀_mem)
  have hr_pos : 0 < r := lt_of_lt_of_le hx₀_pos hr_ge_x₀
  have hr_lt_one : r < 1 := by
    by_contra hge
    push Not at hge
    have := hy_pos_one r hge
    rw [hr_root] at this
    linarith
  have hy_pos_gt_r : ∀ x : ℝ, r < x → 0 < y.eval x := by
    intro x hx
    have hne : y.eval x ≠ 0 := by
      intro h0
      have hmem : x ∈ y.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hy_ne).mpr h0)
      linarith [Finset.le_max' _ x hmem]
    by_cases hx1 : 1 ≤ x
    · exact hy_pos_one x hx1
    · push Not at hx1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exfalso
        have h0_mem : (0 : ℝ) ∈ Set.Icc (y.eval x) (y.eval 1) := ⟨hlt.le, (hy_pos_one 1 le_rfl).le⟩
        obtain ⟨c, hcIcc, hc0⟩ := intermediate_value_Icc hx1.le y.continuous.continuousOn h0_mem
        have hc_mem : c ∈ y.roots.toFinset :=
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hy_ne).mpr hc0)
        linarith [Finset.le_max' _ c hc_mem, hcIcc.1]
      · exact hgt
  -- Define logarithmic derivative u(x) = y'(x) / y(x) and exact barrier bFun(x) = A / x.
  set A : ℝ := 2 * (s : ℝ) * (a : ℝ) * ((b : ℝ) + 1) / (b : ℝ) ^ 2
  have hA_pos : 0 < A := by positivity
  let bFun : ℝ → ℝ := fun x => A / x
  let u : ℝ → ℝ := fun x => y.derivative.eval x / y.eval x
  have hode_eval : ∀ x : ℝ,
      x * (1 - x) * y.derivative.derivative.eval x +
        (1 - ((b : ℝ) + 2) * x) * y.derivative.eval x +
        (s : ℝ) * ((a : ℝ) + 1) * y.eval x = 0 := by
    intro x
    have h := congrArg (Polynomial.eval x) (jacobi_iterDeriv_ode hs h2s)
    simpa [a, b, y] using h
  -- Step 1: At x = 1, u(1) < bFun(1) = A.
  have hu1_lt_b1 : u 1 < bFun 1 := by
    have h1 := hode_eval 1
    have hy1_pos : 0 < y.eval 1 := hy_pos_one 1 le_rfl
    have hu1 : u 1 = (s : ℝ) * ((a : ℝ) + 1) / ((b : ℝ) + 1) := by
      dsimp [u]
      rw [div_eq_div_iff hy1_pos.ne' (by linarith : (b : ℝ) + 1 ≠ 0)]
      linarith
    rw [hu1]
    dsimp [bFun]
    rw [div_one, div_lt_div_iff₀ (by linarith : (0 : ℝ) < (b : ℝ) + 1) (sq_pos_of_pos hb_pos)]
    have hdiff :
        2 * (s : ℝ) * (a : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 1) -
          (s : ℝ) * ((a : ℝ) + 1) * (b : ℝ) ^ 2 =
        (s : ℝ) * (((a : ℝ) - 1) * (b : ℝ) ^ 2 + 4 * (a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) := by
      ring
    have ha1 : (0 : ℝ) ≤ (a : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      linarith
    have hpos :
        0 < (s : ℝ) * (((a : ℝ) - 1) * (b : ℝ) ^ 2 + 4 * (a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) := by
      positivity
    linarith
  -- Step 2: Near r⁺, u(x) blows up like m / (x - r), so ∃ x₁ ∈ (r, 1) with bFun(x₁) < u(x₁).
  have hex_x₁ : ∃ x₁ ∈ Set.Ioo r 1, bFun x₁ < u x₁ := by
    set m : ℕ := y.rootMultiplicity r
    have hm_pos : 1 ≤ m := Polynomial.rootMultiplicity_pos hy_ne |>.mpr hr_root
    obtain ⟨q, hy_eq, hq_ndvd⟩ := y.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hy_ne r
    have hqr_ne : q.eval r ≠ 0 := by
      intro h0
      exact hq_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hcont_q : ContinuousAt (fun x => q.derivative.eval x / q.eval x) r :=
      q.derivative.continuous.continuousAt.div q.continuous.continuousAt hqr_ne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_q 1 zero_lt_one
    set C₀ : ℝ := |q.derivative.eval r / q.eval r| + 1 + A / r
    have hC₀_pos : 0 < C₀ := by positivity
    set ε : ℝ := min (min (δ / 2) ((1 - r) / 2)) (1 / (C₀ + 1))
    have hε_pos : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    set x₁ : ℝ := r + ε
    have hx₁_gt_r : r < x₁ := by linarith
    have hx₁_lt_one : x₁ < 1 := by
      have : ε ≤ (1 - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hx₁_dist : |x₁ - r| < δ := by
      have : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      rw [show x₁ - r = ε by ring, abs_of_pos hε_pos]
      linarith
    have hq_bound : |q.derivative.eval x₁ / q.eval x₁ - q.derivative.eval r / q.eval r| < 1 := by
      simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hx₁_dist)
    have hq_low : -(|q.derivative.eval r / q.eval r| + 1) < q.derivative.eval x₁ / q.eval x₁ := by
      have h1 := (abs_lt.mp hq_bound).1
      have h2 := neg_abs_le (q.derivative.eval r / q.eval r)
      linarith
    have hq₁_ne : q.eval x₁ ≠ 0 := by
      intro h0
      have hy0 : y.eval x₁ = 0 := by
        rw [hy_eq, Polynomial.eval_mul, h0, mul_zero]
      linarith [hy_pos_gt_r x₁ hx₁_gt_r]
    have hu_split : u x₁ = (m : ℝ) / ε + q.derivative.eval x₁ / q.eval x₁ := by
      have hdy : y.derivative =
          Polynomial.C (m : ℝ) * (Polynomial.X - Polynomial.C r) ^ (m - 1) * q +
            (Polynomial.X - Polynomial.C r) ^ m * q.derivative := by
        conv_lhs => rw [hy_eq]
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow]
      have hx₁r : x₁ - r = ε := by ring
      have hpow_split : ε ^ m = ε * ε ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      dsimp [u]
      rw [hdy, hy_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, hx₁r]
      rw [hpow_split]
      have hpow1_ne : ε ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hε_pos.ne'
      field_simp [hε_pos.ne', hpow1_ne, hq₁_ne]
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hinv_ge : C₀ + 1 ≤ (m : ℝ) / ε := by
      have hε_le : ε ≤ 1 / (C₀ + 1) := min_le_right _ _
      have h1 : C₀ + 1 ≤ 1 / ε := by
        rw [le_div_iff₀ hε_pos]
        have h2 := (le_div_iff₀ (by linarith : (0 : ℝ) < C₀ + 1)).mp hε_le
        linarith
      exact h1.trans (div_le_div_of_nonneg_right hm_ge hε_pos.le)
    have hb_lt : bFun x₁ < A / r := by
      dsimp [bFun]
      exact div_lt_div_of_pos_left hA_pos hr_pos hx₁_gt_r
    refine ⟨x₁, ⟨hx₁_gt_r, hx₁_lt_one⟩, ?_⟩
    rw [hu_split]
    linarith
  obtain ⟨x₁, ⟨hx₁_gt_r, hx₁_lt_one⟩, hx₁_gt⟩ := hex_x₁
  -- Step 3: Last crossing x_* = sSup {x ∈ [x₁, 1] | bFun x ≤ u x}.
  let E : Set ℝ := {x ∈ Set.Icc x₁ 1 | bFun x ≤ u x}
  have hE_ne : E.Nonempty := ⟨x₁, ⟨le_rfl, hx₁_lt_one.le⟩, hx₁_gt.le⟩
  have hE_bdd : BddAbove E := ⟨1, fun _ hx => hx.1.2⟩
  set xs : ℝ := sSup E
  have hxs_cl : xs ∈ closure E := csSup_mem_closure hE_ne hE_bdd
  have hxs_Icc : xs ∈ Set.Icc x₁ 1 :=
    closure_minimal (s := E) (fun _ hx => hx.1) isClosed_Icc hxs_cl
  have hxs_gt_r : r < xs := lt_of_lt_of_le hx₁_gt_r hxs_Icc.1
  have hxs_gt_x₀ : x₀ < xs := lt_of_le_of_lt hr_ge_x₀ hxs_gt_r
  have hxs_pos : 0 < xs := lt_trans hx₀_pos hxs_gt_x₀
  have hy_xs_pos : 0 < y.eval xs := hy_pos_gt_r xs hxs_gt_r
  have hcont_g : ContinuousAt (fun x => u x - bFun x) xs :=
    (y.derivative.continuous.continuousAt.div y.continuous.continuousAt hy_xs_pos.ne').sub
      (continuousAt_const.div continuousAt_id hxs_pos.ne')
  have hxs_ge : bFun xs ≤ u xs := by
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_g (bFun xs - u xs) (by linarith)
    obtain ⟨z, hzE, hzdist⟩ := Metric.mem_closure_iff.mp hxs_cl δ hδ_pos
    have hz_eval := hδ (by simpa [Real.dist_eq, abs_sub_comm] using hzdist)
    rw [Real.dist_eq] at hz_eval
    have h1 := (abs_lt.mp hz_eval).2
    have h2 : bFun z ≤ u z := hzE.2
    linarith
  have hxs_lt_one : xs < 1 := by
    rcases hxs_Icc.2.eq_or_lt with h1 | hlt
    · rw [h1] at hxs_ge
      linarith
    · exact hlt
  have hgt_xs : ∀ x ∈ Set.Ioc xs 1, u x < bFun x := by
    intro x ⟨hx_gt, hx_le⟩
    by_contra hge
    push Not at hge
    have hxE : x ∈ E := ⟨⟨hxs_Icc.1.trans hx_gt.le, hx_le⟩, hge⟩
    linarith [le_csSup hE_bdd hxE]
  have hxs_eq : u xs = bFun xs := by
    apply le_antisymm _ hxs_ge
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_g (u xs - bFun xs) (by linarith)
    set z : ℝ := xs + min (δ / 2) ((1 - xs) / 2)
    have hz_gt : xs < z := by
      have : 0 < min (δ / 2) ((1 - xs) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hz_le : z ≤ 1 := by
      have : min (δ / 2) ((1 - xs) / 2) ≤ (1 - xs) / 2 := min_le_right _ _
      linarith
    have hz_dist : dist z xs < δ := by
      have h1 : 0 < min (δ / 2) ((1 - xs) / 2) := lt_min (by linarith) (by linarith)
      have h2 : min (δ / 2) ((1 - xs) / 2) ≤ δ / 2 := min_le_left _ _
      rw [Real.dist_eq, show z - xs = min (δ / 2) ((1 - xs) / 2) by ring, abs_of_pos h1]
      linarith
    have hz_eval := hδ hz_dist
    rw [Real.dist_eq] at hz_eval
    have hlow := (abs_lt.mp hz_eval).1
    have hlt_z := hgt_xs z ⟨hz_gt, hz_le⟩
    linarith
  -- Step 4: Derivative of g(x) = u(x) - bFun(x) at xs is strictly positive, contradicting hgt_xs.
  have hdu : HasDerivAt u
      ((y.derivative.derivative.eval xs * y.eval xs - y.derivative.eval xs * y.derivative.eval xs) /
        (y.eval xs) ^ 2) xs :=
    (y.derivative.hasDerivAt xs).div (y.hasDerivAt xs) hy_xs_pos.ne'
  have hdb : HasDerivAt bFun (A * -(xs ^ 2)⁻¹) xs := by
    have : bFun = fun x => A * x⁻¹ := by
      funext x
      simp [bFun, div_eq_mul_inv]
    rw [this]
    exact (hasDerivAt_inv hxs_pos.ne').const_mul A
  set D : ℝ :=
    (y.derivative.derivative.eval xs * y.eval xs - y.derivative.eval xs * y.derivative.eval xs) /
      (y.eval xs) ^ 2 - A * -(xs ^ 2)⁻¹
  have hdg : HasDerivAt (fun x => u x - bFun x) D xs := hdu.sub hdb
  have hD_pos : 0 < D := by
    have hode_xs := hode_eval xs
    have hu_val : y.derivative.eval xs = A / xs * y.eval xs := by
      have h : y.derivative.eval xs / y.eval xs = A / xs := hxs_eq
      exact (div_eq_iff hy_xs_pos.ne').mp h
    have hxs1_pos : 0 < xs * (1 - xs) := mul_pos hxs_pos (by linarith)
    have hprod_eq : xs * (1 - xs) * D =
        ((b : ℝ) + 1) * A - (s : ℝ) * ((a : ℝ) + 1) - A ^ 2 * (1 / xs - 1) := by
      have hy'' : xs * (1 - xs) * y.derivative.derivative.eval xs =
          -((1 - ((b : ℝ) + 2) * xs) * (A / xs * y.eval xs) +
            (s : ℝ) * ((a : ℝ) + 1) * y.eval xs) := by
        rw [← hu_val]
        linarith
      have hD_simp : D = y.derivative.derivative.eval xs / y.eval xs - (A / xs) ^ 2 + A / xs ^ 2 := by
        dsimp only [D]
        rw [hu_val]
        field_simp [hy_xs_pos.ne', hxs_pos.ne']
        ring
      rw [hD_simp]
      have hterm1 : xs * (1 - xs) * (y.derivative.derivative.eval xs / y.eval xs) =
          -((1 - ((b : ℝ) + 2) * xs) * (A / xs) + (s : ℝ) * ((a : ℝ) + 1)) := by
        rw [← mul_div_assoc, hy'']
        field_simp [hy_xs_pos.ne']
      calc xs * (1 - xs) * (y.derivative.derivative.eval xs / y.eval xs - (A / xs) ^ 2 + A / xs ^ 2)
          = xs * (1 - xs) * (y.derivative.derivative.eval xs / y.eval xs) -
              xs * (1 - xs) * (A / xs) ^ 2 + xs * (1 - xs) * (A / xs ^ 2) := by ring
        _ = -((1 - ((b : ℝ) + 2) * xs) * (A / xs) + (s : ℝ) * ((a : ℝ) + 1)) -
              xs * (1 - xs) * (A / xs) ^ 2 + xs * (1 - xs) * (A / xs ^ 2) := by rw [hterm1]
        _ = ((b : ℝ) + 1) * A - (s : ℝ) * ((a : ℝ) + 1) - A ^ 2 * (1 / xs - 1) := by
            field_simp [hxs_pos.ne']
            ring
    have hinv_lt : 1 / xs - 1 < 1 / x₀ - 1 := by
      have := one_div_lt_one_div_of_lt hx₀_pos hxs_gt_x₀
      linarith
    have hbound_gt : ((b : ℝ) + 1) * A - (s : ℝ) * ((a : ℝ) + 1) - A ^ 2 * (1 / x₀ - 1) <
        xs * (1 - xs) * D := by
      rw [hprod_eq]
      have hmul : A ^ 2 * (1 / xs - 1) < A ^ 2 * (1 / x₀ - 1) :=
        mul_lt_mul_of_pos_left hinv_lt (sq_pos_of_pos hA_pos)
      linarith
    have hx₀_inv : 1 / x₀ - 1 = (b : ℝ) ^ 2 / (4 * (s : ℝ) * (a : ℝ)) := by
      dsimp only [x₀]
      have h4sa : 4 * (s : ℝ) * (a : ℝ) ≠ 0 := by positivity
      have hd2 : (d : ℝ) ^ 2 - 4 * (s : ℝ) * (a : ℝ) = (b : ℝ) ^ 2 := by
        rw [hda, hab]
        ring
      field_simp [h4sa, hd_pos.ne']
      linarith
    have hlower_eq :
        ((b : ℝ) + 1) * A - (s : ℝ) * ((a : ℝ) + 1) - A ^ 2 * (1 / x₀ - 1) =
          (s : ℝ) / (b : ℝ) ^ 2 * ((b : ℝ) * ((a : ℝ) - (b : ℝ)) + (a : ℝ) * ((b : ℝ) + 1)) := by
      rw [hx₀_inv]
      dsimp only [A]
      field_simp [hb_pos.ne', hs_pos.ne', ha_pos.ne']
      ring
    have hlower_pos :
        0 < ((b : ℝ) + 1) * A - (s : ℝ) * ((a : ℝ) + 1) - A ^ 2 * (1 / x₀ - 1) := by
      rw [hlower_eq]
      have hab_pos : 0 < (a : ℝ) - (b : ℝ) := by linarith
      positivity
    exact pos_of_mul_pos_right (hlower_pos.trans hbound_gt) hxs1_pos.le
  -- Step 5: Right-hand slope of g at xs tends to D > 0, giving z ∈ (xs, 1] with g(z) > 0.
  have hslope := hdg.tendsto_slope_zero_right
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • ((u (xs + t) - bFun (xs + t)) - (u xs - bFun xs)) :=
    hslope.eventually (Ioi_mem_nhds hD_pos)
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 - xs :=
    eventually_nhdsWithin_of_forall (fun _ _ => trivial) |>.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - xs))) |>.mono fun _ h => h.2
  have hev_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_lt, hslope_pos⟩ := (hev_gt.and (hev_lt.and hev_pos)).exists
  rw [smul_eq_mul, hxs_eq, sub_self, sub_zero] at hslope_pos
  have hgz_pos : 0 < u (xs + t) - bFun (xs + t) :=
    pos_of_mul_pos_right hslope_pos (inv_nonneg.mpr ht_pos.le)
  have hgz_neg := hgt_xs (xs + t) ⟨by linarith, by linarith⟩
  linarith

end RiccatiBarrier

/-! ## Section 4: Unconditional Ravichandran Theorem and `lem:losqc-ravi` -/

section MainTheorems

private theorem submatrix_orthoProj_eigenvalues_nonneg {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.IsHermitian) (hPid : P * P = P)
    (R : Finset (Fin d)) (i : R) :
    0 ≤ (hP.submatrix (Subtype.val : R → Fin d)).eigenvalues i := by
  let Q := P.submatrix (Subtype.val : R → Fin d) (Subtype.val : R → Fin d)
  let hQ : Q.IsHermitian := hP.submatrix (Subtype.val : R → Fin d)
  change 0 ≤ hQ.eigenvalues i
  rw [hQ.eigenvalues_eq]
  let v : R → ℂ := (hQ.eigenvectorBasis i : EuclideanSpace ℂ R)
  let w : Fin d → ℂ := fun j => if hj : j ∈ R then v ⟨j, hj⟩ else 0
  have hquad : star v ⬝ᵥ (Q *ᵥ v) = star w ⬝ᵥ (P *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Q, Matrix.submatrix_apply, Pi.star_apply]
    calc ∑ a : R, ∑ b : R, star (v a) * (P a.1 b.1 * v b)
        = ∑ a ∈ R, ∑ b ∈ R, star (w a) * (P a b * w b) := by
          rw [← Finset.sum_coe_sort R]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_coe_sort R]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [w, a.2, b.2]
      _ = ∑ a : Fin d, ∑ b : Fin d, star (w a) * (P a b * w b) := by
          have houter : ∀ a ∈ (Finset.univ : Finset (Fin d)), a ∉ R →
              ∑ b : Fin d, star (w a) * (P a b * w b) = 0 := by
            intro a _ ha
            simp [w, ha]
          rw [← Finset.sum_subset (Finset.subset_univ R) houter]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hinner : ∀ b ∈ (Finset.univ : Finset (Fin d)), b ∉ R →
              star (w a) * (P a b * w b) = 0 := by
            intro b _ hb
            simp [w, hb]
          exact Finset.sum_subset (Finset.subset_univ R) hinner
  have hPP : P = Pᴴ * P := by rw [hP.eq, hPid]
  have hpsd : star w ⬝ᵥ (P *ᵥ w) = ((∑ j : Fin d, ‖(P *ᵥ w) j‖ ^ 2 : ℝ) : ℂ) := by
    calc star w ⬝ᵥ (P *ᵥ w)
        = star w ⬝ᵥ ((Pᴴ * P) *ᵥ w) := by conv_lhs => rw [hPP]
      _ = star w ⬝ᵥ (Pᴴ *ᵥ (P *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
      _ = (star w ᵥ* Pᴴ) ⬝ᵥ (P *ᵥ w) := dotProduct_mulVec _ _ _
      _ = star (P *ᵥ w) ⬝ᵥ (P *ᵥ w) := by rw [star_mulVec]
      _ = ((∑ j : Fin d, ‖(P *ᵥ w) j‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [hquad, hpsd, RCLike.re_to_complex, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The `ℓ²` operator norm of a Hermitian matrix is bounded by `c ≥ 0` whenever every eigenvalue
lies in `[0, c]`. -/
theorem l2_opNorm_le_of_eigenvalues_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i : ι, 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ c) :
    ‖A‖ ≤ c := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  rw [hspec, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).2 fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig i).1]
  exact (heig i).2

/-- **Unconditional Ravichandran Principal-Submatrix Theorem (`arXiv:1609.04187`, Theorem 1.7):**
for every `d, s : ℕ` with `1 ≤ s` and `2 * s < d`, and every rank-`s` orthogonal projection `P` on
`ℂ^d`, there exists an `s`-subset `R ⊆ Fin d` with `‖P_{R, R}‖ ≤ 4 c (1 - c)` where `c = s / d`. -/
theorem exists_principalSubmatrix_opNorm_le_four_c {d s : ℕ} (hs : 1 ≤ s) (h2s : 2 * s < d)
    {P : Matrix (Fin d) (Fin d) ℂ} (hPh : Pᴴ = P) (hPid : P * P = P) (hPrank : P.rank = s) :
    ∃ R : Finset (Fin d), R.card = s ∧
      ‖P.submatrix (Subtype.val : R → Fin d) (Subtype.val : R → Fin d)‖ ≤
        4 * ((s : ℝ) / (d : ℝ)) * (1 - (s : ℝ) / (d : ℝ)) := by
  have hP : P.IsHermitian := hPh
  have hsd : s ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set μ : ℝ := 4 * ((s : ℝ) / (d : ℝ)) * (1 - (s : ℝ) / (d : ℝ))
  have hμ_eq : μ = 4 * (s : ℝ) * ((d - s : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
    have hds : ((d - s : ℕ) : ℝ) = (d : ℝ) - (s : ℝ) := Nat.cast_sub hsd
    dsimp only [μ]
    rw [hds]
    field_simp [hd_pos.ne']
  have hμ_nonneg : 0 ≤ μ := by
    rw [hμ_eq]
    positivity
  have hiter_roots : ∀ x : ℝ,
      (Polynomial.derivative^[d - s] (hermitianRealCharpoly hP)).IsRoot x → x ≤ μ := by
    intro x hx
    rw [charpoly_orthoProj hP hPid hPrank] at hx
    rw [hμ_eq]
    exact (riccati_barrier_root_bound hs h2s hx).le
  obtain ⟨R, hRcard, hRroots⟩ :=
    exists_submatrix_roots_le_of_iterDeriv_roots_le hs hsd hP hiter_roots
  refine ⟨R, hRcard, ?_⟩
  refine l2_opNorm_le_of_eigenvalues_mem_Icc (hP.submatrix (Subtype.val : R → Fin d)) hμ_nonneg ?_
  intro i
  refine ⟨submatrix_orthoProj_eigenvalues_nonneg hP hPid R i, ?_⟩
  apply hRroots
  exact (hermitianRealCharpoly_isRoot_iff (hP.submatrix (Subtype.val : R → Fin d)) _).mpr ⟨i, rfl⟩

end MainTheorems

end NLQC.Math
