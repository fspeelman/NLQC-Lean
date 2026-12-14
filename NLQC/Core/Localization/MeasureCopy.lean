module

public import NLQC.Core.Channels.ChannelAlgebra

@[expose] public section

/-!
# Measure-and-copy channels

For vectors `v : I → Q → ℂ` (an orthonormal basis `{|v_i⟩}` in the intended use),
`measureCopy v ρ = Σ_i ⟨v_i|ρ|v_i⟩ |i⟩⟨i| ⊗ |i⟩⟨i|`: measure in the basis and give the
outcome to both laboratories. This is the target of the `f`-measure and `f`-Bell tasks of
Bluhm–Höfer–May–Speelman–Verduyn Lunel (arXiv:2606.26354v2, measure-and-copy channel).

* `isChannel_measureCopy`: it is a channel when the vectors form an orthonormal basis.
* `measureCopy_comp_adConj`: a unitary before the measurement changes the basis.
* `reindex_comp_measureCopy`: relabelling the outcomes.
* `measureCopy_kron`: parallel measurements are the measurement in the product basis.
* `measureCopy_congr_phase`: the channel depends only on the basis vectors up to phases.
* `measureMap u g`: measure in `{u_l}` and output `g l` (one register). `measureMap_congr`
  (coarse-graining), `measureCopy_eq_measureMap`, `measureMap_comp_adConj`,
  `kronMap_measureMap` (parallel measurements), `isChannel_measureMap`.
* `complete_prod`: products of orthonormal bases; `dropUnit`: forgetting a trivial register,
  `ptraceB_unit_eq_adConj`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

variable {I J Q Q' : Type}

/-- The quadratic form `⟨v|X|v⟩`. -/
def qform [Fintype Q] (v : Q → ℂ) (X : Matrix Q Q ℂ) : ℂ := star v ⬝ᵥ (X *ᵥ v)

theorem qform_add [Fintype Q] (v : Q → ℂ) (X Y : Matrix Q Q ℂ) :
    qform v (X + Y) = qform v X + qform v Y := by
  simp [qform, Matrix.add_mulVec, dotProduct_add]

theorem qform_smul [Fintype Q] (v : Q → ℂ) (c : ℂ) (X : Matrix Q Q ℂ) :
    qform v (c • X) = c * qform v X := by
  simp [qform, Matrix.smul_mulVec, dotProduct_smul]

/-- `⟨v|U X U†|v⟩ = ⟨U† v|X|U† v⟩`. -/
theorem qform_conj [Fintype Q] [Fintype Q'] (v : Q → ℂ) (U : Matrix Q Q' ℂ)
    (X : Matrix Q' Q' ℂ) : qform v (U * X * Uᴴ) = qform (Uᴴ *ᵥ v) X := by
  simp only [qform, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
    conjTranspose_conjTranspose]

/-- `⟨v ⊗ w|X ⊗ Y|v ⊗ w⟩ = ⟨v|X|v⟩ ⟨w|Y|w⟩`. -/
theorem qform_kron [Fintype Q] [Fintype Q'] (v : Q → ℂ) (w : Q' → ℂ) (X : Matrix Q Q ℂ)
    (Y : Matrix Q' Q' ℂ) :
    qform (fun q => v q.1 * w q.2) (X ⊗ₖ Y) = qform v X * qform w Y := by
  simp only [qform, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kroneckerMap_apply,
    Pi.star_apply, star_mul']
  rw [Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
  have h : (∑ x, X q₁ x * v x) * (∑ x, Y q₂ x * w x) =
      ∑ x, ∑ x_1, X q₁ x * Y q₂ x_1 * (v x * w x_1) := by
    rw [Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [← h]
  ring

/-- **The measure-and-copy channel** `ρ ↦ Σ_i ⟨v_i|ρ|v_i⟩ |i,i⟩⟨i,i|`. -/
def measureCopy [Fintype Q] [DecidableEq I] (v : I → Q → ℂ) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix (I × I) (I × I) ℂ where
  toFun X := Matrix.of fun p p' =>
    if p.1 = p.2 ∧ p'.1 = p'.2 ∧ p.1 = p'.1 then qform (v p.1) X else 0
  map_add' X Y := by
    ext p p'
    simp only [Matrix.of_apply, Matrix.add_apply, qform_add]
    split_ifs <;> simp
  map_smul' c X := by
    ext p p'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, qform_smul]
    split_ifs <;> simp

theorem measureCopy_apply [Fintype Q] [DecidableEq I] (v : I → Q → ℂ) (X : Matrix Q Q ℂ)
    (p p' : I × I) :
    measureCopy v X p p' =
      if p.1 = p.2 ∧ p'.1 = p'.2 ∧ p.1 = p'.1 then qform (v p.1) X else 0 := rfl

/-- The Stinespring matrix of `measureCopy v`: copy the outcome to both outputs and the
environment. -/
def measureCopyStine [DecidableEq I] (v : I → Q → ℂ) : Matrix ((I × I) × I) Q ℂ :=
  fun r q => if r.1.1 = r.2 ∧ r.1.2 = r.2 then star (v r.2 q) else 0

theorem measureCopy_eq_channelOf [Fintype I] [Fintype Q] [DecidableEq I] (v : I → Q → ℂ) :
    measureCopy v = channelOf (measureCopyStine v) := by
  ext X ⟨a, b⟩ ⟨a', b'⟩
  simp only [measureCopy_apply, channelOf_apply, ptraceB_apply, Matrix.mul_apply,
    measureCopyStine, Matrix.conjTranspose_apply, qform, dotProduct, Matrix.mulVec,
    Pi.star_apply]
  by_cases h : a = b ∧ a' = b' ∧ a = a'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, star_star]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      ring
    · intro e _ he
      simp [Ne.symm he]
    · simp
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : a = e ∧ b = e
    · by_cases h2 : a' = e ∧ b' = e
      · exact absurd ⟨h1.1.trans h1.2.symm, h2.1.trans h2.2.symm, h1.1.trans h2.1.symm⟩ h
      · simp [h2]
    · simp [h1]

/-- The Stinespring matrix of an orthonormal basis is an isometry. -/
theorem isIsometry_measureCopyStine [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q]
    {v : I → Q → ℂ} (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0) :
    IsIsometry (measureCopyStine v) := by
  ext q q'
  have h : ∀ (a b e : I), star (measureCopyStine v ((a, b), e) q) *
      measureCopyStine v ((a, b), e) q' =
      if a = e then if b = e then v e q * star (v e q') else 0 else 0 := by
    intro a b e
    simp only [measureCopyStine]
    split_ifs <;> simp_all
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, h]
  rw [← hv q q']
  simp [Finset.sum_ite_eq']

/-- **The measure-and-copy channel of an orthonormal basis is a channel.** -/
theorem isChannel_measureCopy [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q]
    {v : I → Q → ℂ} (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0) :
    IsChannel (measureCopy v) := by
  rw [measureCopy_eq_channelOf]
  exact isChannel_channelOf (isIsometry_measureCopyStine hv)

/-- **Basis change**: `measureCopy v ∘ Ad_U = measureCopy (U† v)`. -/
theorem measureCopy_comp_adConj [Fintype Q] [Fintype Q'] [DecidableEq I] (v : I → Q → ℂ)
    (U : Matrix Q Q' ℂ) :
    (measureCopy v).comp (adConj U) = measureCopy (fun i => Uᴴ *ᵥ v i) := by
  ext X p p'
  simp only [LinearMap.comp_apply, measureCopy_apply, adConj_apply, qform_conj]

/-- **Relabelling the outcomes** by `σ : I ≃ J`. -/
theorem reindex_comp_measureCopy [Fintype Q] [DecidableEq I] [DecidableEq J] (v : I → Q → ℂ)
    (σ : I ≃ J) :
    (reindexMap (Equiv.prodCongr σ σ)).comp (measureCopy v) =
      measureCopy (fun j => v (σ.symm j)) := by
  ext X p p'
  simp only [LinearMap.comp_apply, reindexMap_apply, Matrix.submatrix_apply, measureCopy_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    EmbeddingLike.apply_eq_iff_eq]

/-- **Parallel measurements**: two measure-and-copy channels side by side are the
measure-and-copy channel of the product basis. -/
theorem measureCopy_kron [Fintype Q] [Fintype Q'] [DecidableEq Q] [DecidableEq Q']
    [DecidableEq I] [DecidableEq J] (v : I → Q → ℂ) (w : J → Q' → ℂ) :
    (reindexMap (medialEquiv I I J J)).comp (kronMap (measureCopy v) (measureCopy w)) =
      measureCopy (fun ij q => v ij.1 q.1 * w ij.2 q.2) := by
  apply linearMap_ext_kronecker
  intro X Y
  ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩ ⟨⟨c, d⟩, ⟨c', d'⟩⟩
  simp only [LinearMap.comp_apply, kronMap_kronecker, reindexMap_apply, Matrix.submatrix_apply,
    kroneckerMap_apply, measureCopy_apply, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, Prod.mk.injEq, qform_kron]
  rw [ite_zero_mul_ite_zero]
  exact if_congr (by tauto) rfl rfl

/-- **Phases do not matter**: if `v_i = c_i w_i` with `|c_i| = 1`, the channels agree. -/
theorem measureCopy_congr_phase [Fintype Q] [DecidableEq I] {v w : I → Q → ℂ} (c : I → ℂ)
    (hc : ∀ i, ‖c i‖ = 1) (h : ∀ i q, v i q = c i * w i q) :
    measureCopy v = measureCopy w := by
  ext X p p'
  simp only [measureCopy_apply]
  split_ifs
  · have hv : v p.1 = c p.1 • w p.1 := funext fun q => h p.1 q
    have hcc : star (c p.1) * c p.1 = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
      norm_num
    simp only [qform, hv, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, ← mul_assoc]
    rw [mul_comm (c p.1), hcc, one_mul]
  · rfl

/-- **Forgetting part of the outcome**: if the outcomes are pairs `(i, k)` and both parties
discard `k`, the result is the measure-and-copy channel of `v` whenever
`Σ_k ⟨u_{(i,k)}|X|u_{(i,k)}⟩ = ⟨v_i|X|v_i⟩`. -/
theorem ptraceB_comp_measureCopy {K : Type} [Fintype K] [DecidableEq K] [Fintype Q]
    [DecidableEq I] (u : I × K → Q → ℂ) (v : I → Q → ℂ)
    (h : ∀ i X, ∑ k, qform (u (i, k)) X = qform (v i) X) :
    (ptraceB (I × I) (K × K)).comp ((reindexMap (medialEquiv I K I K)).comp (measureCopy u)) =
      measureCopy v := by
  ext X ⟨i, i'⟩ ⟨j, j'⟩
  simp only [LinearMap.comp_apply, ptraceB_apply, reindexMap_apply, Matrix.submatrix_apply,
    measureCopy_apply, Fintype.sum_prod_type, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, Prod.mk.injEq]
  by_cases hij : i = i' ∧ j = j' ∧ i = j
  · obtain ⟨rfl, rfl, rfl⟩ := hij
    simp only [true_and, and_self, ↓reduceIte]
    rw [← h i X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k] <;> simp +contextual [eq_comm]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => ?_
    rw [ite_eq_right_iff]
    intro h'
    exact absurd ⟨h'.1.1, h'.2.1.1, h'.2.2.1⟩ hij

/-! ### Measuring and outputting a function of the outcome -/

/-- **Measure in `{u_l}` and output `g(l)`**: `ρ ↦ Σ_l ⟨u_l|ρ|u_l⟩ |g l⟩⟨g l|`. -/
def measureMap {L O : Type} [Fintype L] [Fintype Q] [DecidableEq O] (u : L → Q → ℂ) (g : L → O) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix O O ℂ where
  toFun X := ∑ l, qform (u l) X • Matrix.single (g l) (g l) 1
  map_add' X Y := by
    simp only [qform_add, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [qform_smul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem measureMap_apply {L O : Type} [Fintype L] [Fintype Q] [DecidableEq O] (u : L → Q → ℂ)
    (g : L → O) (X : Matrix Q Q ℂ) (o o' : O) :
    measureMap u g X o o' = if o = o' then ∑ l, if g l = o then qform (u l) X else 0 else 0 := by
  simp only [measureMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp_all
  · refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h1
    · exact absurd (h1.1.symm.trans h1.2) h
    · simp

/-- **Coarse-graining**: two measure-and-output channels agree when the summed quadratic forms
over each output agree. -/
theorem measureMap_congr {L L' O : Type} [Fintype L] [Fintype L'] [Fintype Q] [DecidableEq O]
    {u : L → Q → ℂ} {g : L → O} {u' : L' → Q → ℂ} {g' : L' → O}
    (h : ∀ o X, (∑ l, if g l = o then qform (u l) X else 0) =
      ∑ l, if g' l = o then qform (u' l) X else 0) :
    measureMap u g = measureMap u' g' := by
  ext X o o'
  rw [measureMap_apply, measureMap_apply, h]

/-- The measure-and-copy channel is measuring and outputting `(i, i)`. -/
theorem measureCopy_eq_measureMap [Fintype I] [Fintype Q] [DecidableEq I] (v : I → Q → ℂ) :
    measureCopy v = measureMap v (fun i => (i, i)) := by
  ext X ⟨a, b⟩ ⟨a', b'⟩
  rw [measureCopy_apply, measureMap_apply]
  by_cases h : a = b ∧ a' = b' ∧ a = a'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte, Prod.mk.injEq]
    rw [Finset.sum_eq_single a] <;> simp +contextual
  · simp only [h, ↓reduceIte, Prod.mk.injEq]
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1
      refine (Finset.sum_eq_zero fun l _ => ?_).symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      exact absurd ⟨rfl, rfl, rfl⟩ h
    · rfl

theorem measureMap_comp_adConj {L O : Type} [Fintype L] [Fintype Q] [Fintype Q'] [DecidableEq O]
    (u : L → Q → ℂ) (g : L → O) (U : Matrix Q Q' ℂ) :
    (measureMap u g).comp (adConj U) = measureMap (fun l => Uᴴ *ᵥ u l) g := by
  ext X o o'
  simp only [LinearMap.comp_apply, measureMap_apply, adConj_apply, qform_conj]

/-- **Parallel measurements** with independent outputs. -/
theorem kronMap_measureMap {L L' O O' : Type} [Fintype L] [Fintype L'] [Fintype Q] [Fintype Q']
    [DecidableEq Q] [DecidableEq Q'] [DecidableEq O] [DecidableEq O'] (u : L → Q → ℂ)
    (g : L → O) (u' : L' → Q' → ℂ) (g' : L' → O') :
    kronMap (measureMap u g) (measureMap u' g') =
      measureMap (fun (l : L × L') q => u l.1 q.1 * u' l.2 q.2)
        (fun (l : L × L') => (g l.1, g' l.2)) := by
  apply linearMap_ext_kronecker
  intro X Y
  ext ⟨o, p⟩ ⟨o', p'⟩
  rw [kronMap_kronecker, kroneckerMap_apply, measureMap_apply, measureMap_apply,
    measureMap_apply]
  simp only [qform_kron, Prod.mk.injEq, Fintype.sum_prod_type]
  by_cases h1 : o = o' <;> by_cases h2 : p = p' <;> simp only [h1, h2, ↓reduceIte, and_self,
    and_false, false_and, zero_mul, mul_zero]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  split_ifs <;> simp_all

/-- The Stinespring matrix of `measureMap u g`: output `g l`, environment `l`. -/
def measureMapStine {L O : Type} [DecidableEq O] (u : L → Q → ℂ) (g : L → O) :
    Matrix (O × L) Q ℂ :=
  fun r q => if r.1 = g r.2 then star (u r.2 q) else 0

theorem measureMap_eq_channelOf {L O : Type} [Fintype L] [Fintype Q] [DecidableEq O]
    (u : L → Q → ℂ) (g : L → O) : measureMap u g = channelOf (measureMapStine u g) := by
  ext X o o'
  rw [measureMap_apply]
  rw [show ∀ (p : Prop) [Decidable p] (f : L → ℂ), (if p then ∑ l, f l else 0) =
      ∑ l, if p then f l else 0 from fun p _ f => by split_ifs <;> simp]
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, measureMapStine,
    Matrix.conjTranspose_apply, qform, dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases ho : o = g l
  · by_cases ho' : o' = g l
    · subst ho ho'
      simp only [↓reduceIte, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      ring
    · have : o ≠ o' := fun h => ho' (h ▸ ho)
      simp [this, ho']
  · have : g l ≠ o := fun h => ho h.symm
    simp [ho, this]

theorem isIsometry_measureMapStine {L O : Type} [Fintype L] [Fintype O] [Fintype Q]
    [DecidableEq L] [DecidableEq O] [DecidableEq Q] {u : L → Q → ℂ} (g : L → O)
    (hu : ∀ q q', ∑ l, u l q * star (u l q') = if q = q' then 1 else 0) :
    IsIsometry (measureMapStine u g) := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, measureMapStine,
    Fintype.sum_prod_type, Matrix.one_apply]
  rw [← hu q q', Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (g l)] <;> simp +contextual

theorem isChannel_measureMap {L O : Type} [Fintype L] [Fintype O] [Fintype Q] [DecidableEq L]
    [DecidableEq O] [DecidableEq Q] {u : L → Q → ℂ} (g : L → O)
    (hu : ∀ q q', ∑ l, u l q * star (u l q') = if q = q' then 1 else 0) :
    IsChannel (measureMap u g) := by
  rw [measureMap_eq_channelOf]
  exact isChannel_channelOf (isIsometry_measureMapStine g hu)

/-! ### Helpers for vectors and trivial registers -/

/-- **Product bases**: the product of two orthonormal bases is orthonormal. -/
theorem complete_prod {I J Q R : Type} [Fintype I] [Fintype J] [DecidableEq Q] [DecidableEq R]
    {u : I → Q → ℂ} {v : J → R → ℂ}
    (hu : ∀ q q', ∑ i, u i q * star (u i q') = if q = q' then 1 else 0)
    (hv : ∀ r r', ∑ j, v j r * star (v j r') = if r = r' then 1 else 0) (p p' : Q × R) :
    ∑ l : I × J, u l.1 p.1 * v l.2 p.2 * star (u l.1 p'.1 * v l.2 p'.2) =
      if p = p' then 1 else 0 := by
  have h : ∀ l : I × J, u l.1 p.1 * v l.2 p.2 * star (u l.1 p'.1 * v l.2 p'.2) =
      (u l.1 p.1 * star (u l.1 p'.1)) * (v l.2 p.2 * star (v l.2 p'.2)) := fun l => by
    rw [star_mul']
    ring
  simp only [h, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hu, hv]
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

theorem qform_smul_vec {Q : Type} [Fintype Q] (c : ℂ) (v : Q → ℂ) (Z : Matrix Q Q ℂ) :
    qform (c • v) Z = star c * c * qform v Z := by
  simp only [qform, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Forgetting a trivial register: the identification `Q × Unit ≃ Q` as a matrix. -/
def dropUnit (Q : Type) [DecidableEq Q] : Matrix Q (Q × Unit) ℂ :=
  (1 : Matrix Q Q ℂ).submatrix id (Equiv.prodUnique Q Unit)

theorem isIsometry_dropUnit (Q : Type) [Fintype Q] [DecidableEq Q] : IsIsometry (dropUnit Q) :=
  isIsometry_one.submatrix_equiv (Equiv.refl _) _

theorem ptraceB_unit_eq_adConj (Q : Type) [Fintype Q] [DecidableEq Q] :
    ptraceB Q Unit = adConj (dropUnit Q) := by
  ext Z i j
  simp [dropUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

theorem reindex_adConj_reindex {ι κ ι' κ' : Type} [Fintype ι] [Fintype ι'] (M : Matrix κ ι ℂ)
    (e : κ ≃ κ') (c : ι' ≃ ι) :
    (reindexMap e).comp ((adConj M).comp (reindexMap c)) = adConj (M.submatrix e.symm c) := by
  rw [adConj_submatrix, Equiv.symm_symm]

theorem dropUnit_conjTranspose_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (v : Q → ℂ) :
    (dropUnit Q)ᴴ *ᵥ v = fun p => v p.1 := by
  ext ⟨q, u⟩
  simp [dropUnit, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply]

end NLQC.Core
