module

public import NLQC.Core.Localization.MeasurementLocalization

@[expose] public section

/-!
# Rank-one localizations and the amplitude criterion
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Rank-one effects -/

section RankOne

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]

/-- The POVM of rank-one effects `|v_x⟩⟨v_x|`. -/
def rankOnePOVM (v : σ → ι → ℂ) (hv : ∑ x, pureState (v x) = 1) : FinitePOVM ι σ where
  effect x := pureState (v x)
  positive x := Matrix.posSemidef_vecMulVec_self_star (v x)
  normalized := hv

@[simp] theorem rankOnePOVM_effect (v : σ → ι → ℂ) (hv : ∑ x, pureState (v x) = 1) (x : σ) :
    (rankOnePOVM v hv).effect x = pureState (v x) := rfl

omit [Fintype ι] [Fintype σ] [DecidableEq ι] in
theorem pureState_smul (c : ℂ) (v : ι → ℂ) :
    pureState (c • v) = (star c * c) • pureState v := by
  ext i j
  simp only [pureState, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, star_mul', Pi.star_apply,
    Matrix.smul_apply]
  ring

omit [Fintype σ] [DecidableEq ι] in
/-- `A† |v⟩⟨v| A = |A† v⟩⟨A† v|`. -/
theorem conjTranspose_mul_pureState_mul {κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ)
    (v : ι → ℂ) : Aᴴ * pureState v * A = pureState (Aᴴ *ᵥ v) := by
  rw [pureState, mul_vecMulVec, vecMulVec_mul, pureState, star_mulVec, conjTranspose_conjTranspose]

omit [Fintype σ] [DecidableEq ι] in
theorem pureState_mulVec_of_orthonormal [DecidableEq σ] {m : σ → ι → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) (c c' : σ) :
    pureState (m c) *ᵥ m c' = if c = c' then m c else 0 := by
  rw [pureState, vecMulVec_mulVec]
  have h : star (m c) ⬝ᵥ m c' = if c = c' then 1 else 0 := by
    rw [← hm c c']
    rfl
  rw [h]
  split_ifs <;> ext <;> simp

/-- **Refinement into rank-one pieces.** The rows of the measurement operator `N_x`
(`N_x† N_x = E_x`) give rank-one vectors `v_{(x, r)} = (N_x)_{r ·}^*` with
`Σ_r |v_{(x,r)}⟩⟨v_{(x,r)}| = E_x`. -/
noncomputable def povmRowVector (P : FinitePOVM ι σ) (t : σ × ι) : ι → ℂ :=
  fun i => star (P.measurementOperator t.1 t.2 i)

theorem sum_pureState_povmRowVector (P : FinitePOVM ι σ) (x : σ) :
    ∑ r, pureState (povmRowVector P (x, r)) = P.effect x := by
  rw [← P.measurementOperator_gram x]
  ext i j
  simp [povmRowVector, pureState, vecMulVec_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.conjTranspose_apply]

theorem sum_pureState_povmRowVector_all (P : FinitePOVM ι σ) :
    ∑ t, pureState (povmRowVector P t) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_pureState_povmRowVector]
  exact P.normalized

end RankOne

/-! ### The amplitude of a pair of rank-one effects -/

section Amplitude

variable {ιA ιB ρA ρB : Type*} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [DecidableEq ιA] [DecidableEq ιB]

/-- The amplitude `w = J_γ† (α ⊗ β)`: `w(i, j) = Σ_{r,s} α(i, r) β(j, s) γ̄(r, s)`. -/
def localAmplitude (γ : ρA × ρB → ℂ) (α : ιA × ρA → ℂ) (β : ιB × ρB → ℂ) : ιA × ιB → ℂ :=
  fun p => ∑ r, ∑ s, α (p.1, r) * β (p.2, s) * star (γ (r, s))

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
/-- In matrix form the amplitude is `α · γ̄ · βᵀ` (the paper's `A R* B`). -/
theorem localAmplitude_matrix (γ : ρA × ρB → ℂ) (α : ιA × ρA → ℂ) (β : ιB × ρB → ℂ) :
    (Matrix.of fun i j => localAmplitude γ α β (i, j)) =
      (Matrix.of fun i r => α (i, r)) * (Matrix.of fun r s => star (γ (r, s))) *
        (Matrix.of fun j s => β (j, s))ᵀ := by
  ext i j
  simp only [of_apply, localAmplitude, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **eq:simplify.** The effect of a pair of rank-one local effects is rank one. -/
theorem conjTranspose_insertResource_mul_kronecker_pureState [DecidableEq ρA] [DecidableEq ρB]
    (γ : ρA × ρB → ℂ) (α : ιA × ρA → ℂ) (β : ιB × ρB → ℂ) :
    (insertResource ιA ιB γ)ᴴ * (pureState α ⊗ₖ pureState β) * insertResource ιA ιB γ =
      pureState (localAmplitude γ α β) := by
  have hk : pureState α ⊗ₖ pureState β = pureState fun p => α p.1 * β p.2 := by
    ext p q
    simp only [kroneckerMap_apply, pureState, vecMulVec_apply, Pi.star_apply, star_mul']
    ring
  rw [hk, conjTranspose_mul_pureState_mul]
  congr 1
  ext q
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, conjTranspose_apply, insertResource_apply, star_mul',
    localAmplitude]
  rw [Finset.sum_eq_single_of_mem q.1 (Finset.mem_univ _) (fun a _ ha => by simp [ha])]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem q.2 (Finset.mem_univ _) (fun b _ hb => by simp [hb])]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [ite_true, star_one, one_mul]
  ring

end Amplitude

/-! ### Stochastic referees -/

section Stochastic

variable {ιA ιB ρA ρB σA σB δ : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- The effect of an outcome pair: `J_γ† (E^A_x ⊗ E^B_y) J_γ`. -/
noncomputable def pairEffect (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (γ : ρA × ρB → ℂ) (x : σA) (y : σB) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  (insertResource ιA ιB γ)ᴴ * (L.povmA.effect x ⊗ₖ L.povmB.effect y) * insertResource ιA ιB γ

/-- The effects of the paper's Definition 1 with a **stochastic referee** `p(k | x, y)`
(the referee function `L.report` is not used):
`E_k = Σ_{x,y} p(k|x,y) J_γ† (E^A_x ⊗ E^B_y) J_γ`. -/
noncomputable def stochasticEffect (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (p : σA → σB → δ → ℝ) (γ : ρA × ρB → ℂ) (k : δ) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  ∑ x, ∑ y, (p x y k : ℂ) • pairEffect L γ x y

/-- **Localization with a stochastic referee** (Definition 1 of Akibue–Miyazaki and of
Pauwels et al.): `p(·|x,y)` is a probability vector and the effects are `E`. -/
def LocalizesPOVMStochastic [Fintype δ] (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    (p : σA → σB → δ → ℝ) (γ : ρA × ρB → ℂ) (E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ) : Prop :=
  (∀ x y k, 0 ≤ p x y k) ∧ (∀ x y, ∑ k, p x y k = 1) ∧ stochasticEffect L p γ = E

theorem localizationEffect_eq_sum_pairEffect [DecidableEq δ]
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) (γ : ρA × ρB → ℂ) (k : δ) :
    localizationEffect L γ k = ∑ x, ∑ y, if L.report x y = k then pairEffect L γ x y else 0 :=
  rfl

/-- A deterministic referee is the stochastic referee `p(k|x,y) = [report(x,y) = k]`. -/
theorem LocalizesPOVM.stochastic [Fintype δ] [DecidableEq δ]
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ} {γ : ρA × ρB → ℂ}
    {E : δ → Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : LocalizesPOVM L γ E) :
    LocalizesPOVMStochastic L (fun x y k => if L.report x y = k then 1 else 0) γ E := by
  refine ⟨fun x y k => by dsimp only; split_ifs <;> norm_num, fun x y => by simp, ?_⟩
  rw [← (localizesPOVM_iff L γ E).mp h]
  funext k
  simp only [stochasticEffect, localizationEffect_eq_sum_pairEffect]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- The pair effects sum to `J_γ† J_γ`, the identity for a unit resource. -/
theorem sum_pairEffect (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ) {γ : ρA × ρB → ℂ}
    (hγ : IsUnitVector γ) : ∑ x, ∑ y, pairEffect L γ x y = 1 := by
  have hy : ∀ x, ∑ y, pairEffect L γ x y = (insertResource ιA ιB γ)ᴴ *
      (L.povmA.effect x ⊗ₖ (1 : Matrix (ιB × ρB) (ιB × ρB) ℂ)) * insertResource ιA ιB γ := by
    intro x
    simp only [pairEffect]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← kronecker_sum, L.povmB.normalized]
  simp only [hy]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← sum_kronecker, L.povmA.normalized,
    one_kronecker_one, Matrix.mul_one]
  exact isIsometry_insertResource γ hγ

theorem sum_stochasticEffect [Fintype δ] (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB δ)
    {p : σA → σB → δ → ℝ} (hp : ∀ x y, ∑ k, p x y k = 1) {γ : ρA × ρB → ℂ}
    (hγ : IsUnitVector γ) : ∑ k, stochasticEffect L p γ k = 1 := by
  simp only [stochasticEffect]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_pairEffect L hγ)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, hp, Complex.ofReal_one, one_smul]

end Stochastic

/-! ### The amplitude criterion -/

section Criterion

variable {ιA ιB ρA ρB X Y Z δ' : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype X] [Fintype Y]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- The scheme of rank-one POVMs `|α_x⟩⟨α_x|`, `|β_y⟩⟨β_y|` with referee `f`. -/
def rankOneScheme (α : X → ιA × ρA → ℂ) (hα : ∑ x, pureState (α x) = 1)
    (β : Y → ιB × ρB → ℂ) (hβ : ∑ y, pureState (β y) = 1) (f : X → Y → Z) :
    FiniteLocalizationScheme ιA ιB ρA ρB X Y Z where
  povmA := rankOnePOVM α hα
  povmB := rankOnePOVM β hβ
  report := f

theorem pairEffect_rankOneScheme (α : X → ιA × ρA → ℂ) (hα : ∑ x, pureState (α x) = 1)
    (β : Y → ιB × ρB → ℂ) (hβ : ∑ y, pureState (β y) = 1) (f : X → Y → Z) (γ : ρA × ρB → ℂ)
    (x : X) (y : Y) :
    pairEffect (rankOneScheme α hα β hβ f) γ x y = pureState (localAmplitude γ (α x) (β y)) :=
  conjTranspose_insertResource_mul_kronecker_pureState γ (α x) (β y)

theorem sum_localizationEffect [Fintype δ'] [DecidableEq δ']
    (L : FiniteLocalizationScheme ιA ιB ρA ρB X Y δ') {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) :
    ∑ k, localizationEffect L γ k = 1 := by
  simp only [localizationEffect_eq_sum_pairEffect]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (sum_pairEffect L hγ)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **The weights of a criterion.** If `w(α_x, β_y) = c_{xy} m_{f(x,y)}`, then
`Σ_{f(x,y) = k} |c_{xy}|² = 1` for every label `k`, and the localized effects are
`|m_k⟩⟨m_k|`. -/
theorem rankOneScheme_weights [Fintype Z] [DecidableEq Z] (α : X → ιA × ρA → ℂ)
    (hα : ∑ x, pureState (α x) = 1) (β : Y → ιB × ρB → ℂ) (hβ : ∑ y, pureState (β y) = 1)
    (f : X → Y → Z) {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {m : Z → ιA × ιB → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) (c : X → Y → ℂ)
    (hc : ∀ x y, localAmplitude γ (α x) (β y) = c x y • m (f x y)) :
    (∀ k, ∑ x, ∑ y, (if f x y = k then star (c x y) * c x y else 0) = 1) ∧
      ∀ k, localizationEffect (rankOneScheme α hα β hβ f) γ k = pureState (m k) := by
  set r : Z → ℂ := fun k => ∑ x, ∑ y, if f x y = k then star (c x y) * c x y else 0
  have heff : ∀ k, localizationEffect (rankOneScheme α hα β hβ f) γ k =
      r k • pureState (m k) := by
    intro k
    simp only [localizationEffect_eq_sum_pairEffect, pairEffect_rankOneScheme, hc,
      pureState_smul, r, Finset.sum_smul, ite_smul, zero_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    change (if f x y = k then _ else _) = _
    split_ifs with h
    · rw [h]
    · rfl
  have hsum : ∑ k, r k • pureState (m k) = 1 := by
    rw [← sum_localizationEffect (rankOneScheme α hα β hβ f) hγ]
    exact Finset.sum_congr rfl fun k _ => (heff k).symm
  have hr : ∀ k, r k = 1 := by
    intro k
    have h := congrArg (fun A => A *ᵥ m k) hsum
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, pureState_mulVec_of_orthonormal hm,
      Matrix.one_mulVec, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    have hk := congrArg (fun v => ∑ p, star (m k p) * v p) h
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (r k), ← Finset.mul_sum,
      hm k k, ite_true, mul_one] at hk
    exact hk
  exact ⟨hr, fun k => by rw [heff, hr, one_smul]⟩

/-- **Lemma 4, constructive direction.** Rank-one local POVMs whose amplitudes satisfy
`w(α_x, β_y) ∈ ℂ m_{f(x,y)}` localize the rank-one PVM `{|m_k⟩⟨m_k|}` of an orthonormal
family `m`, with any unit resource. -/
theorem rankOneScheme_localizes [Fintype Z] [DecidableEq Z] (α : X → ιA × ρA → ℂ)
    (hα : ∑ x, pureState (α x) = 1) (β : Y → ιB × ρB → ℂ) (hβ : ∑ y, pureState (β y) = 1)
    (f : X → Y → Z) {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {m : Z → ιA × ιB → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (hcrit : ∀ x y, ∃ c : ℂ, localAmplitude γ (α x) (β y) = c • m (f x y)) :
    LocalizesPOVM (rankOneScheme α hα β hβ f) γ fun k => pureState (m k) := by
  choose c hc using hcrit
  rw [localizesPOVM_iff]
  funext k
  exact (rankOneScheme_weights α hα β hβ f hγ hm c hc).2 k

end Criterion

/-! ### The converse: refinement into rank-one pieces -/

section Converse

variable {ι T : Type*} [Fintype ι] [Fintype T]

omit [Fintype T] in
theorem pureState_mulVec (v u : ι → ℂ) : pureState v *ᵥ u = (star v ⬝ᵥ u) • v := by
  ext i
  simp only [pureState, Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype T] in
theorem star_dotProduct_pureState_mulVec (v u : ι → ℂ) :
    star u ⬝ᵥ (pureState v *ᵥ u) = (Complex.normSq (star v ⬝ᵥ u) : ℂ) := by
  rw [pureState_mulVec, dotProduct_smul, Complex.normSq_eq_conj_mul_self, smul_eq_mul]
  have h : star u ⬝ᵥ v = (starRingEnd ℂ) (star v ⬝ᵥ u) := by
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h, mul_comm]

/-- **A rank-one projector is not a nontrivial mixture.** If
`Σ_t a_t |w_t⟩⟨w_t| = |m⟩⟨m|` with `a_t ≥ 0` and `m` a unit vector, every `w_t` with
`a_t > 0` is a multiple of `m`. -/
theorem eq_smul_of_sum_smul_pureState {a : T → ℝ} (ha : ∀ t, 0 ≤ a t) {w : T → ι → ℂ}
    {m : ι → ℂ} (hm : star m ⬝ᵥ m = 1)
    (h : ∑ t, (a t : ℂ) • pureState (w t) = pureState m) {t : T} (ht : 0 < a t) :
    w t = (star m ⬝ᵥ w t) • m := by
  set c := star m ⬝ᵥ w t
  set u := w t - c • m
  have hmu : star m ⬝ᵥ u = 0 := by
    simp only [u, dotProduct_sub, dotProduct_smul, hm, smul_eq_mul, mul_one, c, sub_self]
  -- The quadratic form of `u`.
  have hq := congrArg (fun A => star u ⬝ᵥ (A *ᵥ u)) h
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    star_dotProduct_pureState_mulVec, hmu, map_zero, Complex.ofReal_zero, smul_eq_mul] at hq
  have hq' : ∑ t', a t' * Complex.normSq (star (w t') ⬝ᵥ u) = 0 := by
    exact_mod_cast hq
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun t' _ =>
    mul_nonneg (ha t') (Complex.normSq_nonneg _)).mp hq' t (Finset.mem_univ _)
  have hwu : star (w t) ⬝ᵥ u = 0 := by
    rcases mul_eq_zero.mp hzero with h0 | h0
    · exact absurd h0 ht.ne'
    · exact Complex.normSq_eq_zero.mp h0
  have huu : star u ⬝ᵥ u = 0 := by
    have : star u = star (w t) - star c • star m := by
      simp only [u, star_sub, star_smul]
    rw [this, sub_dotProduct, smul_dotProduct, hwu, hmu, smul_zero, sub_zero]
  have hu : u = 0 := by
    have h0 : ∑ i, Complex.normSq (u i) = 0 := by
      have : (∑ i, (Complex.normSq (u i) : ℂ)) = star u ⬝ᵥ u := by
        simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self]
        rfl
      exact_mod_cast this.trans huu
    funext i
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ _))
  exact sub_eq_zero.mp hu

end Converse

section ConverseScheme

variable {ιA ιB ρA ρB σA σB Z : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- The pair effect of a scheme is the sum of the rank-one effects of its row refinements. -/
theorem pairEffect_eq_sum_pureState (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    (γ : ρA × ρB → ℂ) (x : σA) (y : σB) :
    pairEffect L γ x y = ∑ r, ∑ s, pureState (localAmplitude γ (povmRowVector L.povmA (x, r))
      (povmRowVector L.povmB (y, s))) := by
  simp only [← conjTranspose_insertResource_mul_kronecker_pureState]
  rw [pairEffect, ← sum_pureState_povmRowVector L.povmA x,
    ← sum_pureState_povmRowVector L.povmB y, sum_kronecker]
  simp only [kronecker_sum, Matrix.mul_sum, Matrix.sum_mul]

/-- **Lemma 4, converse.** A localization of the rank-one PVM `{|m_k⟩⟨m_k|}` (orthonormal
`m`) with arbitrary local POVMs, a unit resource and a stochastic referee refines to
rank-one POVMs (the rows of the measurement operators, `povmRowVector`) and a function `f`
with every amplitude in `ℂ m_{f(x,y)}`. -/
theorem exists_criterion_of_stochastic [Fintype Z]
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    {p : σA → σB → Z → ℝ} {γ : ρA × ρB → ℂ} {m : Z → ιA × ιB → ℂ}
    (hm : ∀ k, star (m k) ⬝ᵥ m k = 1)
    (h : LocalizesPOVMStochastic L p γ fun k => pureState (m k)) :
    ∃ f : σA × (ιA × ρA) → σB × (ιB × ρB) → Z, ∀ x y, ∃ c : ℂ,
      localAmplitude γ (povmRowVector L.povmA x) (povmRowVector L.povmB y) = c • m (f x y) := by
  obtain ⟨hp0, hp1, hE⟩ := h
  have hpos : ∀ x y, ∃ k, 0 < p x y k := by
    intro x y
    by_contra hcon
    push Not at hcon
    have : ∑ k, p x y k ≤ 0 := Finset.sum_nonpos fun k _ => hcon k
    linarith [hp1 x y]
  choose g hg using hpos
  refine ⟨fun x y => g x.1 y.1, fun x y => ⟨star (m (g x.1 y.1)) ⬝ᵥ
    localAmplitude γ (povmRowVector L.povmA x) (povmRowVector L.povmB y), ?_⟩⟩
  set k := g x.1 y.1
  -- `|m_k⟩⟨m_k|` as a nonnegative combination of all refined rank-one effects.
  have hsum : ∑ t : (σA × (ιA × ρA)) × (σB × (ιB × ρB)), (p t.1.1 t.2.1 k : ℂ) •
      pureState (localAmplitude γ (povmRowVector L.povmA t.1) (povmRowVector L.povmB t.2)) =
        pureState (m k) := by
    rw [← congrFun hE k, Fintype.sum_prod_type (α₁ := σA × (ιA × ρA)) (α₂ := σB × (ιB × ρB)),
      Fintype.sum_prod_type (α₁ := σA) (α₂ := ιA × ρA)]
    simp only [Fintype.sum_prod_type (α₁ := σB) (α₂ := ιB × ρB), stochasticEffect,
      pairEffect_eq_sum_pureState, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x' _ => Finset.sum_comm
  exact eq_smul_of_sum_smul_pureState (T := (σA × (ιA × ρA)) × (σB × (ιB × ρB)))
    (a := fun t => p t.1.1 t.2.1 k) (fun t => hp0 _ _ _) (hm k) hsum (t := (x, y)) (hg _ _)

end ConverseScheme

/-! ### Equivalence of the three notions -/

section Equivalence

variable {ιA ιB ρA ρB Z : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype Z]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq Z]

/-- **The amplitude criterion** for the rank-one PVM `{|m_k⟩⟨m_k|}` and the resource `γ`:
rank-one local POVMs `|α_x⟩⟨α_x|`, `|β_y⟩⟨β_y|` and a function `f` with
`w(α_x, β_y) ∈ ℂ m_{f(x,y)}`. -/
def AmplitudeCriterion (γ : ρA × ρB → ℂ) (m : Z → ιA × ιB → ℂ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (α : X → ιA × ρA → ℂ) (β : Y → ιB × ρB → ℂ)
    (f : X → Y → Z), ∑ x, pureState (α x) = 1 ∧ ∑ y, pureState (β y) = 1 ∧
      ∀ x y, ∃ c : ℂ, localAmplitude γ (α x) (β y) = c • m (f x y)

/-- `{E_k}` is localizable by `γ` with a stochastic referee (Definition 1). -/
def IsLocalizableStochastic (γ : ρA × ρB → ℂ) (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) : Prop :=
  ∃ (σA σB : Type) (_ : Fintype σA) (_ : Fintype σB)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z) (p : σA → σB → Z → ℝ),
      LocalizesPOVMStochastic L p γ E

/-- `{E_k}` is localizable by `γ` with a deterministic referee. -/
def IsLocalizable (γ : ρA × ρB → ℂ) (E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ) : Prop :=
  ∃ (σA σB : Type) (_ : Fintype σA) (_ : Fintype σB)
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z), LocalizesPOVM L γ E

theorem IsLocalizable.stochastic {γ : ρA × ρB → ℂ} {E : Z → Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (h : IsLocalizable γ E) : IsLocalizableStochastic γ E := by
  obtain ⟨σA, σB, _, _, L, hL⟩ := h
  exact ⟨σA, σB, _, _, L, _, hL.stochastic⟩

/-- **Lemma 4** (`lem:rank-1_localizability`), in the three equivalent forms: for a unit
resource `γ` and an orthonormal family `m`, the rank-one PVM `{|m_k⟩⟨m_k|}` is localizable
with a stochastic referee iff with a deterministic referee iff the amplitude criterion
holds. -/
theorem localizable_tfae {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {m : Z → ιA × ιB → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) :
    List.TFAE [IsLocalizableStochastic γ (fun k => pureState (m k)),
      IsLocalizable γ (fun k => pureState (m k)), AmplitudeCriterion γ m] := by
  have hm' : ∀ k, star (m k) ⬝ᵥ m k = 1 := fun k => by
    simpa [dotProduct] using hm k k
  tfae_have 2 → 1 := IsLocalizable.stochastic
  tfae_have 1 → 3 := by
    rintro ⟨σA, σB, _, _, L, p, h⟩
    obtain ⟨f, hf⟩ := exists_criterion_of_stochastic L hm' h
    exact ⟨_, _, inferInstance, inferInstance, povmRowVector L.povmA, povmRowVector L.povmB, f,
      sum_pureState_povmRowVector_all L.povmA, sum_pureState_povmRowVector_all L.povmB, hf⟩
  tfae_have 3 → 2 := by
    rintro ⟨X, Y, _, _, α, β, f, hα, hβ, hf⟩
    exact ⟨X, Y, _, _, rankOneScheme α hα β hβ f, rankOneScheme_localizes α hα β hβ f hγ hm hf⟩
  tfae_finish

end Equivalence

end NLQC.Core
