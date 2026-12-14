module

public import NLQC.Math.CliffordHierarchy
public import NLQC.Core.Localization.BlindTeleportation

@[expose] public section

/-!
# The Clifford hierarchy inside the finite Vaidman hierarchy
-/

namespace NLQC.Core

open Matrix NLQC.Math NLQC
open scoped Kronecker

/-! ### Monomial and unitary matrices under relabelling -/

section Relabel

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

omit [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
theorem IsRowMonomial.submatrix_equiv {A : Matrix Z Z ℂ} (h : IsRowMonomial A) (e : Y ≃ Z) :
    IsRowMonomial (A.submatrix e e) := by
  intro y
  obtain ⟨z', hz'⟩ := h (e y)
  refine ⟨e.symm z', fun w hw => ?_⟩
  rw [submatrix_apply]
  exact hz' (e w) (fun h' => hw (by rw [← h', Equiv.symm_apply_apply]))

omit [Fintype Y] [DecidableEq Y] [Fintype Z] in
theorem isRowMonomial_of_isMonomialUnitary {A : Matrix Z Z ℂ} (h : IsMonomialUnitary A) :
    IsRowMonomial A := by
  obtain ⟨π, c, _, hA⟩ := h
  intro z
  refine ⟨π.symm z, fun w hw => ?_⟩
  rw [hA, ite_eq_right]
  intro h'
  exact hw (by rw [h', Equiv.symm_apply_apply])

theorem submatrix_mem_unitaryGroup {A : Matrix Z Z ℂ} (hA : A ∈ unitaryGroup Z ℂ) (e : Y ≃ Z) :
    A.submatrix e e ∈ unitaryGroup Y ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, (mem_unitaryGroup_iff).mp hA, submatrix_one_equiv]

omit [DecidableEq Y] [DecidableEq Z] in
theorem submatrix_conj (A P : Matrix Z Z ℂ) (e : Y ≃ Z) :
    (star A * P * A).submatrix e e =
      star (A.submatrix e e) * P.submatrix e e * A.submatrix e e := by
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e]

end Relabel

/-! ### The Weyl error basis and the bipartition of the sites -/

section Split

variable (N : ℕ) [NeZero N] (κ : Type) [Fintype κ] [DecidableEq κ]

/-- The Weyl operators `W(a, b)` of `κ → ℤ/N` as a unitary error basis. -/
noncomputable def piWeylBasis :
    UnitaryErrorBasis (κ → ZMod N) ((κ → ZMod N) × (κ → ZMod N)) where
  W s := piWeyl N κ s.1 s.2
  mem s := piWeyl_mem_unitaryGroup s.1 s.2
  trace_orth s t := by
    have h := trace_conjTranspose_piWeyl_mul (N := N) (ι := κ) s t
    rw [← h, trace, Finset.sum_comm]
    simp only [diag, Matrix.mul_apply, conjTranspose_apply]
  complete i j k l := by
    have hij : i = j + (i - j) := by abel
    have hterm : ∀ b : κ → ZMod N, piWeyl N κ (i - j) b i j * star (piWeyl N κ (i - j) b k l) =
        if k = l + (i - j) then (ZMod.stdAddChar (b ⬝ᵥ (j - l)) : ℂ) else 0 := by
      intro b
      rw [piWeyl_apply, piWeyl_apply, ite_eq_left hij]
      split_ifs
      · rw [FourierMonomial.star_stdAddChar, ← AddChar.map_add_eq_mul, dotProduct_sub,
          sub_eq_add_neg]
      · rw [star_zero, mul_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (i - j)]
    · change ∑ b, piWeyl N κ (i - j) b i j * star (piWeyl N κ (i - j) b k l) = _
      simp only [hterm]
      by_cases hk : k = l + (i - j)
      · simp only [hk, ↓reduceIte, sum_stdAddChar_dotProduct]
        by_cases hjl : j = l
        · subst hjl
          simp
        · have : j - l ≠ 0 := sub_ne_zero.mpr hjl
          simp [hjl, this]
      · have : ¬ (i = k ∧ j = l) := by
          rintro ⟨rfl, rfl⟩
          exact hk hij
        simp [hk, this]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ¬ i = j + a := fun h => ha (by rw [h]; abel)
      change piWeyl N κ a b i j * star (piWeyl N κ a b k l) = 0
      rw [piWeyl_apply, ite_eq_right this, zero_mul]
    · simp

variable {N κ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(ι → ℤ/N) ≃ (κ → ℤ/N) × (κ → ℤ/N)` from a bipartition `σ : ι ≃ κ ⊕ κ` of the sites. -/
def splitEquiv (σ : ι ≃ κ ⊕ κ) : (ι → ZMod N) ≃ (κ → ZMod N) × (κ → ZMod N) :=
  (Equiv.arrowCongr σ (Equiv.refl (ZMod N))).trans (Equiv.sumArrowEquivProdArrow κ κ (ZMod N))

omit [NeZero N] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem splitEquiv_apply (σ : ι ≃ κ ⊕ κ) (x : ι → ZMod N) :
    splitEquiv σ x = (fun k => x (σ.symm (Sum.inl k)), fun k => x (σ.symm (Sum.inr k))) := rfl

/-- The labels of Alice's and Bob's halves joined into a label of the sites. -/
def joinVec (σ : ι ≃ κ ⊕ κ) (u v : κ → ZMod N) : ι → ZMod N := fun i => Sum.elim u v (σ i)

omit [NeZero N] [DecidableEq κ] [DecidableEq ι] in
theorem joinVec_dotProduct (σ : ι ≃ κ ⊕ κ) (u v : κ → ZMod N) (x : ι → ZMod N) :
    joinVec σ u v ⬝ᵥ x = u ⬝ᵥ (splitEquiv σ x).1 + v ⬝ᵥ (splitEquiv σ x).2 := by
  simp only [dotProduct, joinVec, splitEquiv_apply]
  rw [← Equiv.sum_comp σ.symm, Fintype.sum_sum_type]
  simp

omit [DecidableEq κ] [DecidableEq ι] in
/-- **Kronecker products of Weyl operators are Weyl operators of the sites.** -/
theorem kronecker_piWeyl_submatrix (σ : ι ≃ κ ⊕ κ) (a b a' b' : κ → ZMod N) :
    (piWeyl N κ a b ⊗ₖ piWeyl N κ a' b').submatrix (splitEquiv σ) (splitEquiv σ) =
      piWeyl N ι (joinVec σ a a') (joinVec σ b b') := by
  ext x y
  rw [submatrix_apply, kronecker_apply, piWeyl_apply, piWeyl_apply, piWeyl_apply,
    joinVec_dotProduct, AddChar.map_add_eq_mul]
  have hiff : x = y + joinVec σ a a' ↔ (splitEquiv σ x).1 = (splitEquiv σ y).1 + a ∧
      (splitEquiv σ x).2 = (splitEquiv σ y).2 + a' := by
    constructor
    · rintro rfl
      constructor <;> funext k <;> simp [splitEquiv_apply, joinVec]
    · rintro ⟨h1, h2⟩
      funext i
      have h1' := congrFun h1
      have h2' := congrFun h2
      simp only [splitEquiv_apply, Pi.add_apply] at h1' h2'
      simp only [Pi.add_apply, joinVec]
      rcases hσ : σ i with k | k
      · have := h1' k
        rwa [← hσ, Equiv.symm_apply_apply] at this
      · have := h2' k
        rwa [← hσ, Equiv.symm_apply_apply] at this
  by_cases h : x = y + joinVec σ a a'
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h).1, ite_eq_left (hiff.mp h).2]
  · rw [ite_eq_right h]
    by_cases h1 : (splitEquiv σ x).1 = (splitEquiv σ y).1 + a
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => h (hiff.mpr ⟨h1, h2⟩)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

omit [DecidableEq κ] [DecidableEq ι] in
theorem one_kronecker_piWeyl_submatrix (σ : ι ≃ κ ⊕ κ) (a' b' : κ → ZMod N) :
    ((1 : Matrix (κ → ZMod N) (κ → ZMod N) ℂ) ⊗ₖ piWeyl N κ a' b').submatrix (splitEquiv σ)
      (splitEquiv σ) = piWeyl N ι (joinVec σ 0 a') (joinVec σ 0 b') := by
  rw [← piWeyl_zero_zero N κ, kronecker_piWeyl_submatrix]

omit [NeZero N] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- Every label of the sites is a joined label. -/
theorem joinVec_split (σ : ι ≃ κ ⊕ κ) (x : ι → ZMod N) :
    joinVec σ (splitEquiv σ x).1 (splitEquiv σ x).2 = x := by
  funext i
  simp only [joinVec, splitEquiv_apply]
  rcases hσ : σ i with k | k
  · rw [Sum.elim_inl, ← hσ, Equiv.symm_apply_apply]
  · rw [Sum.elim_inr, ← hσ, Equiv.symm_apply_apply]

omit [NeZero N] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- The labels vanishing on Alice's sites are those joined with `0` on Alice's half. -/
theorem exists_joinVec_zero (σ : ι ≃ κ ⊕ κ) {a : ι → ZMod N}
    (ha : ∀ i, (σ i).isLeft → a i = 0) : a = joinVec σ 0 (splitEquiv σ a).2 := by
  funext i
  simp only [joinVec, splitEquiv_apply]
  rcases hσ : σ i with k | k
  · have := ha i (by rw [hσ]; rfl)
    simp [this]
  · rw [Sum.elim_inr, ← hσ, Equiv.symm_apply_apply]

end Split

/-! ### The readout-orientation hierarchy of Proposition 1 -/

section Readout

variable (N : ℕ) [NeZero N] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `V̄_{k+1}` in the readout orientation (`eq:VaidmanHierarchy2`, numbered from `0`). -/
def weylVbar : ℕ → Set (Matrix (ι → ZMod N) (ι → ZMod N) ℂ)
  | 0 => {M | M ∈ unitaryGroup (ι → ZMod N) ℂ ∧ IsRowMonomial M}
  | k + 1 => {M | M ∈ unitaryGroup (ι → ZMod N) ℂ ∧
      ∀ a b, M * piWeyl N ι a b * star M ∈ weylVbar k}

/-- `V_{k+1}` in the readout orientation with data sites `A` (`eq:VaidmanHierarchy`): the
first step uses only Weyl operators that are the identity on `A`. -/
def weylVaidman (A : ι → Prop) : ℕ → Set (Matrix (ι → ZMod N) (ι → ZMod N) ℂ)
  | 0 => weylVbar N ι 0
  | k + 1 => {M | M ∈ unitaryGroup (ι → ZMod N) ℂ ∧
      ∀ a b, (∀ i, A i → a i = 0 ∧ b i = 0) → M * piWeyl N ι a b * star M ∈ weylVbar N ι k}

variable {N ι}

theorem weylVbar_smul {k : ℕ} {M : Matrix (ι → ZMod N) (ι → ZMod N) ℂ}
    (hM : M ∈ weylVbar N ι k) {c : ℂ} (hc : ‖c‖ = 1) : c • M ∈ weylVbar N ι k := by
  cases k with
  | zero => exact ⟨smul_mem_unitaryGroup' hM.1 hc, hM.2.smul c⟩
  | succ k =>
    refine ⟨smul_mem_unitaryGroup' hM.1 hc, fun a b => ?_⟩
    have e : c • M * piWeyl N ι a b * star (c • M) =
        (star c * c) • (M * piWeyl N ι a b * star M) := by
      rw [star_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c]
    rw [e, IsMonomialUnitary.star_mul_self_of_norm hc, one_smul]
    exact hM.2 a b

/-- **`𝒞_{k+1} ⊆ V̄_{k+1}`.** -/
theorem cliffordLevel_subset_weylVbar (k : ℕ) : cliffordLevel N ι k ⊆ weylVbar N ι k := by
  induction k with
  | zero =>
    intro M hM
    exact ⟨weylPhases_mem_unitaryGroup hM,
      isRowMonomial_of_isMonomialUnitary (weylPhases_isMonomialUnitary hM)⟩
  | succ k ih => exact fun M hM => ⟨hM.1, fun a b => ih (hM.2 a b)⟩

/-- **`𝒞_{k+1} ⊆ V_{k+1}`** for every choice of data sites ([PBPG], quoting arXiv:2408.00831). -/
theorem cliffordLevel_subset_weylVaidman (A : ι → Prop) (k : ℕ) :
    cliffordLevel N ι k ⊆ weylVaidman N ι A k := by
  cases k with
  | zero => exact cliffordLevel_subset_weylVbar 0
  | succ k => exact fun M hM => ⟨hM.1, fun a b _ => cliffordLevel_subset_weylVbar k (hM.2 a b)⟩

end Readout

/-! ### The bridge to `NLQC.Core.vaidman` -/

section Bridge

variable {N : ℕ} [NeZero N] {κ : Type} [Fintype κ] [DecidableEq κ] {ι : Type} [Fintype ι]
  [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_piWeyl_eq (a b : ι → ZMod N) :
    star (piWeyl N ι a b) = (ZMod.stdAddChar (a ⬝ᵥ b) : ℂ) • piWeyl N ι (-a) (-b) := by
  rw [star_eq_conjTranspose, conjTranspose_piWeyl]

theorem mem_unitaryGroup_iff_star_submatrix (σ : ι ≃ κ ⊕ κ)
    (M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ) :
    M ∈ unitaryGroup _ ℂ ↔
      star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ unitaryGroup (ι → ZMod N) ℂ := by
  constructor
  · exact fun h => Unitary.star_mem (submatrix_mem_unitaryGroup h _)
  · intro h
    have := submatrix_mem_unitaryGroup (Unitary.star_mem h) (splitEquiv (N := N) σ).symm
    simpa only [star_star, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using this

/-- The transported conjugate of a Kronecker product of Weyl operators. -/
theorem star_submatrix_conj_kronecker (σ : ι ≃ κ ⊕ κ)
    (M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ)
    (a b a' b' : κ → ZMod N) :
    star ((star M * (piWeyl N κ a b ⊗ₖ piWeyl N κ a' b') * M).submatrix (splitEquiv σ)
      (splitEquiv σ)) =
      (ZMod.stdAddChar (joinVec σ a a' ⬝ᵥ joinVec σ b b') : ℂ) •
        (star (M.submatrix (splitEquiv σ) (splitEquiv σ)) *
          piWeyl N ι (-joinVec σ a a') (-joinVec σ b b') *
            star (star (M.submatrix (splitEquiv σ) (splitEquiv σ)))) := by
  rw [submatrix_conj, kronecker_piWeyl_submatrix, star_mul, star_mul, star_star, star_piWeyl_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **Bridge for `V̄`**: `N ∈ vbar k ↔ (N.submatrix e e)† ∈ weylVbar k`. -/
theorem mem_vbar_iff (σ : ι ≃ κ ⊕ κ) (k : ℕ)
    (M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ) :
    M ∈ vbar (piWeylBasis N κ) k ↔
      star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ weylVbar N ι k := by
  induction k generalizing M with
  | zero =>
    constructor
    · rintro ⟨hM, hmono⟩
      have hM' := submatrix_mem_unitaryGroup hM (splitEquiv (N := N) σ)
      exact ⟨Unitary.star_mem hM', (hmono.submatrix_equiv _).star_of_unitary hM'⟩
    · rintro ⟨hM, hmono⟩
      have hM' : M.submatrix (splitEquiv σ) (splitEquiv σ) ∈ unitaryGroup _ ℂ := by
        simpa using Unitary.star_mem hM
      have h1 := (hmono.star_of_unitary hM).submatrix_equiv (splitEquiv (N := N) σ).symm
      rw [star_star, submatrix_submatrix] at h1
      have h2 := submatrix_mem_unitaryGroup hM' (splitEquiv (N := N) σ).symm
      simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h1 h2
      exact ⟨h2, h1⟩
  | succ k ih =>
    constructor
    · rintro ⟨hM, h⟩
      refine ⟨(mem_unitaryGroup_iff_star_submatrix σ M).mp hM, fun a b => ?_⟩
      set u := splitEquiv (N := N) σ (-a)
      set v := splitEquiv (N := N) σ (-b)
      have h0 : star M * (piWeyl N κ u.1 v.1 ⊗ₖ piWeyl N κ u.2 v.2) * M ∈
          vbar (piWeylBasis N κ) k := h (u.1, v.1) (u.2, v.2)
      have h1 := (ih _).mp h0
      rw [star_submatrix_conj_kronecker, joinVec_split, joinVec_split, neg_neg, neg_neg] at h1
      have := weylVbar_smul h1 (c := star (ZMod.stdAddChar ((-a) ⬝ᵥ (-b)) : ℂ))
        (by rw [norm_star, FourierMonomial.norm_stdAddChar])
      rwa [smul_smul, IsMonomialUnitary.star_mul_self_of_norm
        (FourierMonomial.norm_stdAddChar N _), one_smul] at this
    · rintro ⟨hM, h⟩
      refine ⟨(mem_unitaryGroup_iff_star_submatrix σ M).mpr hM, fun s t => (ih _).mpr ?_⟩
      change star ((star M * (piWeyl N κ s.1 s.2 ⊗ₖ piWeyl N κ t.1 t.2) * M).submatrix
        (splitEquiv σ) (splitEquiv σ)) ∈ _
      rw [star_submatrix_conj_kronecker]
      exact weylVbar_smul (h _ _) (FourierMonomial.norm_stdAddChar N _)

omit [NeZero N] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem joinVec_zero_left_of_isLeft (σ : ι ≃ κ ⊕ κ) (t : κ → ZMod N) {i : ι}
    (hi : (σ i).isLeft) : joinVec σ 0 t i = 0 := by
  simp only [joinVec]
  rcases hσ : σ i with k | k
  · simp
  · rw [hσ] at hi
    exact absurd hi (by simp)

/-- **Bridge for `V`**: `M ∈ vaidman k ↔ (M.submatrix e e)† ∈ weylVaidman (Alice's sites) k`. -/
theorem mem_vaidman_iff (σ : ι ≃ κ ⊕ κ) (k : ℕ)
    (M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ) :
    M ∈ vaidman (piWeylBasis N κ) k ↔
      star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈
        weylVaidman N ι (fun i => (σ i).isLeft) k := by
  cases k with
  | zero => exact mem_vbar_iff σ 0 M
  | succ k =>
    have hone : (1 : Matrix (κ → ZMod N) (κ → ZMod N) ℂ) = piWeyl N κ 0 0 :=
      (piWeyl_zero_zero N κ).symm
    constructor
    · rintro ⟨hM, h⟩
      refine ⟨(mem_unitaryGroup_iff_star_submatrix σ M).mp hM, fun a b hab => ?_⟩
      have ha := exists_joinVec_zero σ (a := -a) fun i hi => by
        rw [Pi.neg_apply, (hab i hi).1, neg_zero]
      have hb := exists_joinVec_zero σ (a := -b) fun i hi => by
        rw [Pi.neg_apply, (hab i hi).2, neg_zero]
      set u := splitEquiv (N := N) σ (-a)
      set v := splitEquiv (N := N) σ (-b)
      have h0 : star M * (piWeyl N κ 0 0 ⊗ₖ piWeyl N κ u.2 v.2) * M ∈
          vbar (piWeylBasis N κ) k := by
        rw [← hone]
        exact h (u.2, v.2)
      have h1 := (mem_vbar_iff σ k _).mp h0
      rw [star_submatrix_conj_kronecker, ← ha, ← hb, neg_neg, neg_neg] at h1
      have := weylVbar_smul h1 (c := star (ZMod.stdAddChar ((-a) ⬝ᵥ (-b)) : ℂ))
        (by rw [norm_star, FourierMonomial.norm_stdAddChar])
      rwa [smul_smul, IsMonomialUnitary.star_mul_self_of_norm
        (FourierMonomial.norm_stdAddChar N _), one_smul] at this
    · rintro ⟨hM, h⟩
      refine ⟨(mem_unitaryGroup_iff_star_submatrix σ M).mpr hM, fun t => ?_⟩
      refine (mem_vbar_iff σ k _).mpr ?_
      change star ((star M * ((1 : Matrix (κ → ZMod N) (κ → ZMod N) ℂ) ⊗ₖ
        piWeyl N κ t.1 t.2) * M).submatrix (splitEquiv σ) (splitEquiv σ)) ∈ _
      rw [hone, star_submatrix_conj_kronecker]
      refine weylVbar_smul (h _ _ fun i hi => ⟨?_, ?_⟩) (FourierMonomial.norm_stdAddChar N _)
      · rw [Pi.neg_apply, joinVec_zero_left_of_isLeft σ _ hi, neg_zero]
      · rw [Pi.neg_apply, joinVec_zero_left_of_isLeft σ _ hi, neg_zero]

/-- **Clifford readout ⇒ Vaidman level.** If the readout `(M.submatrix e e)†` is in `𝒞_{k+1}`
then `M ∈ vaidman (piWeylBasis N κ) k`. -/
theorem mem_vaidman_of_star_mem_cliffordLevel (σ : ι ≃ κ ⊕ κ) {k : ℕ}
    {M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ}
    (h : star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ cliffordLevel N ι k) :
    M ∈ vaidman (piWeylBasis N κ) k :=
  (mem_vaidman_iff σ k M).mpr (cliffordLevel_subset_weylVaidman _ k h)

/-! ### Operational corollaries -/

/-- **One ebit per Alice qudit from `𝒞₂`**: the actual one-round blind-teleportation protocol
localizes the basis `M` with the maximally entangled state of rank `|Q| = N^{|κ|}`. -/
theorem localizes_of_star_mem_cliffordLevel_one (σ : ι ≃ κ ⊕ κ)
    {M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ}
    (h : star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ cliffordLevel N ι 1) :
    ∃ (hM : M ∈ vaidman (piWeylBasis N κ) 1)
      (f : (κ → ZMod N) × (κ → ZMod N) → (κ → ZMod N) × (κ → ZMod N) →
        (κ → ZMod N) × (κ → ZMod N)),
      LocalizesPOVM (rankOneScheme (fun z p => M p z) (sum_pureState_columns hM.1)
        (bellVector (piWeylBasis N κ)) (sum_pureState_bellVector _) f)
        (maxEntangled (κ → ZMod N)) (pvmProj M) := by
  have hM := mem_vaidman_of_star_mem_cliffordLevel σ h
  exact ⟨hM, vaidmanOne_localizes _ hM⟩

theorem isLocalizableWithMaxEnt_of_star_mem_cliffordLevel_one (σ : ι ≃ κ ⊕ κ)
    {M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ}
    (h : star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ cliffordLevel N ι 1) :
    IsLocalizableWithMaxEnt (pvmProj M) (N ^ Fintype.card κ) := by
  have := vaidmanOne_isLocalizableWithMaxEnt _ (mem_vaidman_of_star_mem_cliffordLevel σ h)
  rwa [Fintype.card_fun, ZMod.card] at this

/-- **Three ebits per Alice qudit from `𝒞₃`**: the actual three-ebit protocol localizes `M` with
the maximally entangled state of rank `|Q|³`. -/
theorem localizes_of_star_mem_cliffordLevel_two (σ : ι ≃ κ ⊕ κ)
    {M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ}
    (h : star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ cliffordLevel N ι 2) :
    ∃ (hM : M ∈ vaidman (piWeylBasis N κ) 2)
      (f : ((κ → ZMod N) × (κ → ZMod N)) × ((κ → ZMod N) × (κ → ZMod N)) →
        ((κ → ZMod N) × (κ → ZMod N)) × ((κ → ZMod N) × (κ → ZMod N)) →
          (κ → ZMod N) × (κ → ZMod N)),
      LocalizesPOVM (rankOneScheme (aliceVecTwo (piWeylBasis N κ) M)
        (sum_pureState_aliceVecTwo _ hM.1) (bobVecTwo (piWeylBasis N κ) M)
        (sum_pureState_bobVecTwo _ hM.1) f)
        (maxEntangled ((κ → ZMod N) × ((κ → ZMod N) × (κ → ZMod N)))) (pvmProj M) := by
  have hM := mem_vaidman_of_star_mem_cliffordLevel σ h
  exact ⟨hM, vaidmanTwo_localizes _ hM⟩

theorem isLocalizableWithMaxEnt_of_star_mem_cliffordLevel_two (σ : ι ≃ κ ⊕ κ)
    {M : Matrix ((κ → ZMod N) × (κ → ZMod N)) ((κ → ZMod N) × (κ → ZMod N)) ℂ}
    (h : star (M.submatrix (splitEquiv σ) (splitEquiv σ)) ∈ cliffordLevel N ι 2) :
    IsLocalizableWithMaxEnt (pvmProj M) ((N ^ Fintype.card κ) ^ 3) := by
  have := vaidmanTwo_isLocalizableWithMaxEnt _ (mem_vaidman_of_star_mem_cliffordLevel σ h)
  rwa [Fintype.card_fun, ZMod.card] at this

end Bridge

end NLQC.Core
