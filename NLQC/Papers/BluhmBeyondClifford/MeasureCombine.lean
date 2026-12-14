module

public import NLQC.Papers.BluhmBeyondClifford.BeyondClifford
public import NLQC.Core.Localization.MeasureDistance

@[expose] public section

/-!
# Combining single-qubit `f`-measure oracles
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y : Type}

/-- An orthonormal basis of a qubit, as complete and orthonormal vectors `v i`. -/
def IsONB (v : Fin 2 → Fin 2 → ℂ) : Prop :=
  (∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0) ∧
    ∀ i j, ∑ q, star (v i q) * v j q = if i = j then 1 else 0

/-- **The single-qubit `f`-measure task** for the bases `v false` (`f = 0`) and `v true`. -/
noncomputable def measTask (v : Bool → Fin 2 → Fin 2 → ℂ) (b : Bool) :
    Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (measureCopy (v b)).comp (ptraceB (Fin 2) Unit)

theorem isChannel_measTask {v : Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ b, IsONB (v b)) (b : Bool) :
    IsChannel (measTask v b) := by
  rw [measTask, ptraceB_eq_channelOf]
  exact (isChannel_measureCopy (hv b).1).comp (isChannel_channelOf isIsometry_one)

theorem measTask_eq (v : Bool → Fin 2 → Fin 2 → ℂ) (b : Bool) :
    measTask v b = measureCopy (fun i (p : Fin 2 × Unit) => v b i p.1) := by
  rw [measTask, measureCopy_comp_ptraceB_unit, measureCopy_eq_measureMap]

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **The construction**: Alice applies `W`, the qubits `J` go to the oracles `P j`, and both
parties output `out (f x y)` of the outcomes. -/
noncomputable def combine (P : J → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (W : Matrix (J → Fin 2) (Fin 2) ℂ) (hW : IsIsometry W) (out : Bool → (J → Fin 2) → Fin 2)
    (f : X → Y → Bool) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  ((ControlledNLQC.parFamily P).pre (fun _ => W) (fun _ => unitPrep) (fun _ => hW)
      (fun _ => isIsometry_unitPrep)).post
    (fun x y => funStine (out (f x y))) (fun x y => funStine (out (f x y)))
    (fun _ _ => isIsometry_funStine _) (fun _ _ => isIsometry_funStine _)

/-- The local operations around the family of oracles. -/
noncomputable def combineCtx (W : Matrix (J → Fin 2) (Fin 2) ℂ)
    (out : Bool → (J → Fin 2) → Fin 2) (b : Bool)
    (Φ : Matrix ((J → Fin 2) × (J → Unit)) ((J → Fin 2) × (J → Unit)) ℂ →ₗ[ℂ]
      Matrix ((J → Fin 2) × (J → Fin 2)) ((J → Fin 2) × (J → Fin 2)) ℂ) :
    Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (kronMap (channelOf (funStine (out b))) (channelOf (funStine (out b)))).comp
    (Φ.comp (adConj (W ⊗ₖ unitPrep)))

theorem channel_combine (P : J → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (W : Matrix (J → Fin 2) (Fin 2) ℂ) (hW : IsIsometry W) (out : Bool → (J → Fin 2) → Fin 2)
    (f : X → Y → Bool) (x : X) (y : Y) :
    (combine P W hW out f).channel x y =
      combineCtx W out (f x y) ((ControlledNLQC.parFamily P).channel x y) := by
  rw [combine, ControlledNLQC.channel_post, ControlledNLQC.channel_pre]
  rfl

/-- The ideal family of oracles, as `ImplementsControlled.parFamily` states it. -/
noncomputable def famIdeal (v : J → Bool → Fin 2 → Fin 2 → ℂ) (b : Bool) :
    Matrix ((J → Fin 2) × (J → Unit)) ((J → Fin 2) × (J → Unit)) ℂ →ₗ[ℂ]
      Matrix ((J → Fin 2) × (J → Fin 2)) ((J → Fin 2) × (J → Fin 2)) ℂ :=
  (reindexMap (ControlledNLQC.splitEquiv J (Fin 2) (Fin 2))).comp
    ((piKron fun j => measTask (v j) b).comp
      (reindexMap (ControlledNLQC.splitEquiv J (Fin 2) Unit).symm))

theorem famIdeal_eq (v : J → Bool → Fin 2 → Fin 2 → ℂ) (b : Bool) :
    famIdeal v b = measureMap (fun (l : J → Fin 2) (q : (J → Fin 2) × (J → Unit)) =>
      ∏ j, v j b (l j) (q.1 j)) (fun l => (l, l)) := by
  simp only [famIdeal, measTask, measureCopy_comp_ptraceB_unit]
  rw [piKron_measureMap, ← LinearMap.comp_assoc, reindexMap_comp_measureMap,
    measureMap_comp_reindexMap]
  rfl

/-- The measurement vectors of the construction with ideal oracles: `W† (⊗_j v_j(l_j))`. -/
noncomputable def combineVec (v : J → Bool → Fin 2 → Fin 2 → ℂ)
    (W : Matrix (J → Fin 2) (Fin 2) ℂ) (b : Bool) (l : J → Fin 2) : Fin 2 → ℂ :=
  Wᴴ *ᵥ fun x => ∏ j, v j b (l j) (x j)

/-- **With ideal oracles** the construction is the measurement `{combineVec}` with outcomes
`out b`. -/
theorem combine_ideal (v : J → Bool → Fin 2 → Fin 2 → ℂ) (W : Matrix (J → Fin 2) (Fin 2) ℂ)
    (out : Bool → (J → Fin 2) → Fin 2) (b : Bool) :
    combineCtx W out b (famIdeal v b) =
      measureMap (fun l (p : Fin 2 × Unit) => combineVec v W b l p.1)
        (fun l => (out b l, out b l)) := by
  rw [combineCtx, famIdeal_eq, measureMap_comp_adConj, kronMap_funStine_comp_measureMap]
  congr 1
  funext l p
  obtain ⟨q, u⟩ := p
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, unitPrep, Matrix.of_apply, mul_one,
    Finset.univ_unique, Finset.sum_singleton]

/-- The product vectors of orthonormal bases form a Parseval frame, hence so do their images
under `W†`. -/
theorem combineVec_frame {v : J → Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ j b, IsONB (v j b))
    {W : Matrix (J → Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) (b : Bool) :
    ∀ q q', ∑ l, combineVec v W b l q * star (combineVec v W b l q') =
      if q = q' then 1 else 0 := by
  have hprod : ∀ x x' : J → Fin 2, ∑ l : J → Fin 2,
      (∏ j, v j b (l j) (x j)) * star (∏ j, v j b (l j) (x' j)) =
        if x = x' then 1 else 0 := fun x x' => by
    simp only [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun j i => v j b i (x j) * star (v j b i (x' j)))]
    simp only [(hv _ b).1]
    by_cases hx : x = x'
    · simp [hx]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      simp only [hx, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  intro q q'
  have hW' := congrFun (congrFun hW q) q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hW'
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
    star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x x', ∑ l : J → Fin 2, star (W x q) * (∏ j, v j b (l j) (x j)) *
      (W x' q' * star (∏ j, v j b (l j) (x' j))) =
      star (W x q) * W x' q' * (if x = x' then 1 else 0) := fun x x' => by
    rw [← hprod x x', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hW'

/-- **Errors of the oracles add up**: against the construction with ideal oracles. -/
theorem combine_error_ideal {P : J → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {W : Matrix (J → Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) (out : Bool → (J → Fin 2) → Fin 2)
    {f : X → Y → Bool} {v : J → Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ j b, IsONB (v j b))
    {δ : J → ℝ} (hP : ∀ j, ImplementsControlled (P j) f (measTask (v j)) (δ j)) (x : X)
    (y : Y) :
    diamondError ((combine P W hW out f).channel x y)
      (combineCtx W out (f x y) (famIdeal v (f x y))) ≤ ∑ j, δ j := by
  rw [channel_combine]
  have h := ImplementsControlled.parFamily (fun j b => isChannel_measTask (hv j) b) hP x y
  exact (diamondError_channel_comp_le ((isChannel_channelOf (isIsometry_funStine _)).kronMap
    (isChannel_channelOf (isIsometry_funStine _))) _ _).trans
    ((diamondError_comp_channel_le (isChannel_adConj (hW.kronecker isIsometry_unitPrep)) _ _).trans
      h)

/-- **Exact reductions**: if every vector `W† (⊗_j v_j(l_j))` is `c l` times the target basis
vector `t (out l)`, with fiber weights `Σ_{out l = i} |c l|² = 1`, the construction implements
the target task with error `Σ_j δ_j`. -/
theorem combine_implements {P : J → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {W : Matrix (J → Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) {out : Bool → (J → Fin 2) → Fin 2}
    {f : X → Y → Bool} {v : J → Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ j b, IsONB (v j b))
    {δ : J → ℝ} (hP : ∀ j, ImplementsControlled (P j) f (measTask (v j)) (δ j))
    {t : Bool → Fin 2 → Fin 2 → ℂ} (c : Bool → (J → Fin 2) → ℂ)
    (hcoef : ∀ b l, combineVec v W b l = c b l • t b (out b l))
    (hc : ∀ b i, ∑ l, (if out b l = i then star (c b l) * c b l else 0) = 1) :
    ImplementsControlled (combine P W hW out f) f (measTask t) (∑ j, δ j) := by
  intro x y
  have hex : ∀ b, combineCtx W out b (famIdeal v b) = measTask t b := fun b => by
    rw [combine_ideal, measTask_eq]
    refine measureMap_eq_measureCopy _ _ (out b) (c b) (fun l => ?_) (hc b)
    funext p
    simp [hcoef]
  rw [← hex]
  exact combine_error_ideal hW out hv hP x y

/-- **Approximate reductions**: the construction implements the target with error `Σ_j δ_j + ε`,
where `ε` bounds the coarse-graining distance `√(2 Σ_i (1 - p_i))` for both values of `f`. -/
theorem combine_implements_approx {P : J → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {W : Matrix (J → Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) {out : Bool → (J → Fin 2) → Fin 2}
    {f : X → Y → Bool} {v : J → Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ j b, IsONB (v j b))
    {δ : J → ℝ} (hP : ∀ j, ImplementsControlled (P j) f (measTask (v j)) (δ j))
    {t : Bool → Fin 2 → Fin 2 → ℂ} (ht : ∀ b, IsONB (t b)) (hs : ∀ b i, ∃ l, out b l = i)
    {ε : ℝ} (hε : ∀ b, √(2 * ∑ i, (1 - ∑ l, if out b l = i then
      ‖∑ q, star (t b i q) * combineVec v W b l q‖ ^ 2 else 0)) ≤ ε) :
    ImplementsControlled (combine P W hW out f) f (measTask t) (∑ j, δ j + ε) := by
  intro x y
  refine (diamondError_triangle _ (combineCtx W out (f x y) (famIdeal v (f x y))) _).trans
    (add_le_add (combine_error_ideal hW out hv hP x y) ?_)
  rw [combine_ideal, measTask_eq]
  have hu := combineVec_frame hv hW (f x y)
  obtain ⟨ht1, ht2⟩ := ht (f x y)
  refine (diamondError_measureMap_measureCopy_le ?_ ?_ ?_ (out (f x y)) (hs (f x y))).trans ?_
  · intro p p'
    simpa [Prod.ext_iff] using hu p.1 p'.1
  · intro p p'
    simpa [Prod.ext_iff] using ht1 p.1 p'.1
  · intro i j
    simpa [Fintype.sum_prod_type] using ht2 i j
  · simpa [Fintype.sum_prod_type] using hε (f x y)

/-- Under the orthogonality condition, every fiber weight is one. -/
theorem weight_eq_one_of_orth {W : Matrix (J → Fin 2) (Fin 2) ℂ} (hW : IsIsometry W)
    {out : Bool → (J → Fin 2) → Fin 2} {v : J → Bool → Fin 2 → Fin 2 → ℂ}
    (hv : ∀ j b, IsONB (v j b)) {t : Bool → Fin 2 → Fin 2 → ℂ} (ht : ∀ b, IsONB (t b))
    (b : Bool) (horth : ∀ l i, out b l ≠ i → ∑ q, star (t b i q) * combineVec v W b l q = 0)
    (i : Fin 2) :
    (∑ l, if out b l = i then ‖∑ q, star (t b i q) * combineVec v W b l q‖ ^ 2 else 0) = 1 := by
  have hov := frame_sum_overlap (combineVec_frame hv hW b) (t b i)
  have hn : ∑ q, ‖t b i q‖ ^ 2 = 1 := by
    have := (ht b).2 i i
    simp only [↓reduceIte] at this
    apply Complex.ofReal_injective
    push_cast
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rw [hn] at hov
  rw [← hov]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · rfl
  · rw [horth l i hl, norm_zero]
    norm_num

/-- **Exact reductions by orthogonality**: if every vector `W† (⊗_j v_j(l_j))` is orthogonal to
the target basis vectors other than `t (out l)`, the construction implements the target task
with error `Σ_j δ_j`. (The frame property then forces all fiber weights to be one.) -/
theorem combine_implements_of_orth {P : J → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {W : Matrix (J → Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) {out : Bool → (J → Fin 2) → Fin 2}
    {f : X → Y → Bool} {v : J → Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ j b, IsONB (v j b))
    {δ : J → ℝ} (hP : ∀ j, ImplementsControlled (P j) f (measTask (v j)) (δ j))
    {t : Bool → Fin 2 → Fin 2 → ℂ} (ht : ∀ b, IsONB (t b)) (hs : ∀ b i, ∃ l, out b l = i)
    (horth : ∀ b l i, out b l ≠ i → ∑ q, star (t b i q) * combineVec v W b l q = 0) :
    ImplementsControlled (combine P W hW out f) f (measTask t) (∑ j, δ j) := by
  have h := combine_implements_approx hW hv hP ht hs (ε := 0) fun b => by
    have hp : ∀ i, (∑ l, if out b l = i then
        ‖∑ q, star (t b i q) * combineVec v W b l q‖ ^ 2 else 0) = 1 := fun i => by
      have hov := frame_sum_overlap (combineVec_frame hv hW b) (t b i)
      have hn : ∑ q, ‖t b i q‖ ^ 2 = 1 := by
        have := (ht b).2 i i
        simp only [↓reduceIte] at this
        apply Complex.ofReal_injective
        push_cast
        rw [← this]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
          Complex.star_def]
      rw [hn] at hov
      rw [← hov]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rfl
      · rw [horth b l i hl, norm_zero]
        norm_num
    simp only [hp, sub_self, Finset.sum_const_zero, mul_zero, Real.sqrt_zero, le_refl]
  simpa using h

end NLQC.Papers.BluhmBeyondClifford
