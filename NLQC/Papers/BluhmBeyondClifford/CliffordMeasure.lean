module

public import NLQC.Papers.BluhmBeyondClifford.BellFamily

@[expose] public section

/-!
# `f`-Bell implies `f`-measure in Clifford bases (Theorem 3)
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y : Type} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The columns `C |j⟩` of a matrix, as a family of vectors. -/
def cols (C : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) (j q : ι → Fin 2) : ℂ := C q j

theorem cols_complete {C : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC : C * Cᴴ = 1)
    (q q' : ι → Fin 2) : ∑ j, cols C j q * star (cols C j q') = if q = q' then 1 else 0 := by
  have := congrFun (congrFun hC q) q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
  exact this

/-- **The `f`-measure`(C₀, C₁)` targets.** -/
noncomputable def measureCliff (C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) (b : Bool) :
    Matrix ((ι → Fin 2) × Unit) ((ι → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2)) ℂ :=
  (measureCopy (cols (if b then C₁ else C₀))).comp (ptraceB (ι → Fin 2) Unit)

/-- The computational basis of a register. -/
def compR (j q : ι → Fin 2) : ℂ := if q = j then 1 else 0

theorem compR_complete (q q' : ι → Fin 2) :
    ∑ j, compR j q * star (compR j q') = if q = q' then 1 else 0 := by
  have h : ∀ j, compR j q * star (compR j q') = if j = q then (if q = q' then 1 else 0) else 0 :=
    fun j => by
      by_cases h1 : q = j <;> by_cases h2 : q' = j <;> subst_vars <;> simp_all [compR, eq_comm]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Alice's encoder**: `|q⟩ ↦ (C₀† |q⟩)_Q ⊗ (1 ⊗ W) |Φ⟩_{BC}`, registers `((Q, B), C)`. -/
noncomputable def cliffEncoder (C₀ W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    Matrix (((ι → Fin 2) × (ι → Fin 2)) × (ι → Fin 2)) (ι → Fin 2) ℂ :=
  fun r q => C₀ᴴ r.1.1 q * (bellScale ι * W r.2 r.1.2)

/-- The label of the outcome `((a, b), c)`: `a` if `f = 0`, `c + σ(a, b)` if `f = 1`. -/
noncomputable def cliffLabel {W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : IsClifford W)
    (b : Bool) (l : ((ι → Fin 2) × (ι → Fin 2)) × (ι → Fin 2)) : ι → Fin 2 :=
  if b then l.2 + hW.xpart l.1.1 l.1.2 else l.1.1

/-- The weight of the outcome `((a, b), c)`. -/
noncomputable def cliffCoef {W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : IsClifford W)
    (b : Bool) (l : ((ι → Fin 2) × (ι → Fin 2)) × (ι → Fin 2)) : ℂ :=
  if b then
      bellScale ι * bellScale ι * hW.phase l.1.1 l.1.2 * zsign (dot (hW.zpart l.1.1 l.1.2) l.2)
    else bellScale ι * star (W l.2 l.1.2)

theorem outcome_comp {C₀ W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : IsClifford W)
    (l : ((ι → Fin 2) × (ι → Fin 2)) × (ι → Fin 2)) (q : ι → Fin 2) :
    ∑ qb, star (cliffEncoder C₀ W (qb, l.2) q) * compN l.1 qb =
      cliffCoef hW false l * cols C₀ (cliffLabel hW false l) q := by
  rw [Finset.sum_eq_single l.1 (fun qb _ h => by simp [compN, h]) (by simp)]
  simp only [compN, ↓reduceIte, mul_one, cliffEncoder, cliffCoef, cliffLabel, cols,
    Bool.false_eq_true, star_mul', Matrix.conjTranspose_apply, star_star, star_bellScale]
  ring

theorem mul_pauli_apply (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) (x z q c : ι → Fin 2) :
    (M * pauli x z) q c = M q (c + x) * zsign (dot z c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c + x)]
  · simp [pauli_apply]
  · intro d _ hd
    simp [pauli_apply, hd]
  · simp

theorem outcome_bell {C₀ C₁ W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : IsClifford W)
    (hC : C₀ = C₁ * W) (l : ((ι → Fin 2) × (ι → Fin 2)) × (ι → Fin 2)) (q : ι → Fin 2) :
    ∑ qb, star (cliffEncoder C₀ W (qb, l.2) q) * bellBasisN l.1 qb =
      cliffCoef hW true l * cols C₁ (cliffLabel hW true l) q := by
  have key : ∑ qb, star (cliffEncoder C₀ W (qb, l.2) q) * bellBasisN l.1 qb =
      bellScale ι * bellScale ι * (C₀ * pauli l.1.1 l.1.2 * Wᴴ) q l.2 := by
    simp only [cliffEncoder, bellBasisN, bellN, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_mul', star_bellScale, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [star_star]
    ring
  have hconj := hW.conj_eq l.1.1 l.1.2
  rw [key, hC]
  simp only [Matrix.mul_assoc] at hconj ⊢
  rw [hconj, Matrix.mul_smul, Matrix.smul_apply, mul_pauli_apply, smul_eq_mul]
  simp only [cliffCoef, cliffLabel, cols, ↓reduceIte]
  ring

theorem sum_normSq_entries {W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : Wᴴ * W = 1) :
    ∑ b, ∑ c, star (W c b) * W c b = (Fintype.card (ι → Fin 2) : ℂ) := by
  have h : ∀ b, ∑ c, star (W c b) * W c b = 1 := fun b => by
    have := congrFun (congrFun hW b) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  rw [Finset.sum_congr rfl fun b _ => h b]
  simp

theorem weights_comp {W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : IsClifford W)
    (j : ι → Fin 2) :
    ∑ l, (if cliffLabel hW false l = j then star (cliffCoef hW false l) * cliffCoef hW false l
      else 0) = 1 := by
  have hs := bellScale_mul_self (ι := ι)
  have hN : (Fintype.card (ι → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cliffLabel, cliffCoef, Bool.false_eq_true, ↓reduceIte, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp)]
  simp only [↓reduceIte, star_mul', star_bellScale, star_star]
  have e : ∀ b c, bellScale ι * W c b * (bellScale ι * star (W c b)) =
      (Fintype.card (ι → Fin 2) : ℂ)⁻¹ * (star (W c b) * W c b) := fun b c => by
    rw [← hs]
    ring
  simp only [e, ← Finset.mul_sum, sum_normSq_entries hW.1]
  exact inv_mul_cancel₀ hN

theorem weights_bell {W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hW : IsClifford W)
    (j : ι → Fin 2) :
    ∑ l, (if cliffLabel hW true l = j then star (cliffCoef hW true l) * cliffCoef hW true l
      else 0) = 1 := by
  have hs := bellScale_mul_self (ι := ι)
  have hN : (Fintype.card (ι → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ l : ((ι → Fin 2) × (ι → Fin 2)) × (ι → Fin 2),
      star (cliffCoef hW true l) * cliffCoef hW true l =
        (Fintype.card (ι → Fin 2) : ℂ)⁻¹ * (Fintype.card (ι → Fin 2) : ℂ)⁻¹ := fun l => by
    have hp := hW.phase_unimodular l.1.1 l.1.2
    have hz := zsign_mul_self (dot (hW.zpart l.1.1 l.1.2) l.2)
    simp only [cliffCoef, ↓reduceIte, star_mul', star_bellScale, star_zsign]
    rw [← hs]
    linear_combination (bellScale ι * bellScale ι * (bellScale ι * bellScale ι)) *
      (zsign (dot (hW.zpart l.1.1 l.1.2) l.2) * zsign (dot (hW.zpart l.1.1 l.1.2) l.2) * hp + hz)
  simp only [e, cliffLabel, ↓reduceIte, Fintype.sum_prod_type]
  have h1 : ∀ ab : (ι → Fin 2) × (ι → Fin 2),
      ∑ c : ι → Fin 2, (if c + hW.xpart ab.1 ab.2 = j then
        (Fintype.card (ι → Fin 2) : ℂ)⁻¹ * (Fintype.card (ι → Fin 2) : ℂ)⁻¹ else 0) =
      (Fintype.card (ι → Fin 2) : ℂ)⁻¹ * (Fintype.card (ι → Fin 2) : ℂ)⁻¹ := fun ab => by
    rw [Finset.sum_eq_single (j + hW.xpart ab.1 ab.2)]
    · simp [add_add_cancel']
    · intro c _ hc
      have : ¬ c + hW.xpart ab.1 ab.2 = j := fun h => hc (by rw [← h, add_add_cancel'])
      simp [this]
    · simp
  rw [← Fintype.sum_prod_type' (f := fun a b => ∑ c : ι → Fin 2, _)]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  push_cast
  field_simp

theorem isIsometry_cliffEncoder {C₀ W : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC₀ : C₀ * C₀ᴴ = 1)
    (hW : Wᴴ * W = 1) : IsIsometry (cliffEncoder C₀ W) := by
  have hs := bellScale_mul_self (ι := ι)
  have hN : (Fintype.card (ι → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cliffEncoder, Fintype.sum_prod_type]
  have e : ∀ a b c, star (star (C₀ q a) * (bellScale ι * W c b)) *
      (star (C₀ q' a) * (bellScale ι * W c b)) =
      (C₀ q a * star (C₀ q' a)) * ((Fintype.card (ι → Fin 2) : ℂ)⁻¹ * (star (W c b) * W c b)) :=
    fun a b c => by
      rw [← hs, star_mul', star_mul', star_star, star_bellScale]
      ring
  simp only [e, ← Finset.mul_sum, sum_normSq_entries hW, inv_mul_cancel₀ hN, mul_one]
  have := congrFun (congrFun hC₀ q) q'
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this

/-- Bob's trivial inputs to the two sub-protocols. -/
def bobUnit : Matrix (Unit × Unit) Unit ℂ := Matrix.of fun _ _ => 1

theorem isIsometry_bobUnit : IsIsometry bobUnit := isIsometry_ones

/-- **The construction of Theorem 3**: the `n`-pair `f`-Bell oracle `P` on `QB`, Alice's
computational-basis measurement of `C`, and the classical relabelling `cliffLabel`. -/
noncomputable def cliffMeasure {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁)
    (P : ControlledNLQC X Y ((ι → Fin 2) × (ι → Fin 2)) Unit ((ι → Fin 2) × (ι → Fin 2))
      ((ι → Fin 2) × (ι → Fin 2)))
    (f : X → Y → Bool) : ControlledNLQC X Y (ι → Fin 2) Unit (ι → Fin 2) (ι → Fin 2) :=
  ((P.par (measureLocal compR compR_complete)).pre (fun _ => cliffEncoder C₀ (C₁ᴴ * C₀))
      (fun _ => bobUnit) (fun _ => isIsometry_cliffEncoder hC₀.2.1 (hC₁.conjTranspose.mul hC₀).1)
      (fun _ => isIsometry_bobUnit)).post
    (fun x y => funStine (cliffLabel (hC₁.conjTranspose.mul hC₀) (f x y)))
    (fun x y => funStine (cliffLabel (hC₁.conjTranspose.mul hC₀) (f x y)))
    (fun _ _ => isIsometry_funStine _) (fun _ _ => isIsometry_funStine _)

/-- The local operations around the oracle. -/
noncomputable def cliffCtx {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁) (b : Bool)
    (Φ : Matrix (((ι → Fin 2) × (ι → Fin 2)) × Unit) (((ι → Fin 2) × (ι → Fin 2)) × Unit) ℂ →ₗ[ℂ]
      Matrix (((ι → Fin 2) × (ι → Fin 2)) × ((ι → Fin 2) × (ι → Fin 2)))
        (((ι → Fin 2) × (ι → Fin 2)) × ((ι → Fin 2) × (ι → Fin 2))) ℂ) :
    Matrix ((ι → Fin 2) × Unit) ((ι → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2)) ℂ :=
  (kronMap (channelOf (funStine (cliffLabel (hC₁.conjTranspose.mul hC₀) b)))
      (channelOf (funStine (cliffLabel (hC₁.conjTranspose.mul hC₀) b)))).comp
    (((reindexMap (medialEquiv ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2))
        (ι → Fin 2) (ι → Fin 2))).comp
      ((kronMap Φ ((measureCopy compR).comp (ptraceB (ι → Fin 2) Unit))).comp
        (reindexMap (medialEquiv ((ι → Fin 2) × (ι → Fin 2)) (ι → Fin 2) Unit Unit)))).comp
      (adConj (cliffEncoder C₀ (C₁ᴴ * C₀) ⊗ₖ bobUnit)))

theorem channel_cliffMeasure {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁)
    (P : ControlledNLQC X Y ((ι → Fin 2) × (ι → Fin 2)) Unit ((ι → Fin 2) × (ι → Fin 2))
      ((ι → Fin 2) × (ι → Fin 2)))
    (f : X → Y → Bool) (x : X) (y : Y) :
    (cliffMeasure hC₀ hC₁ P f).channel x y = cliffCtx hC₀ hC₁ (f x y) (P.channel x y) := by
  rw [cliffMeasure, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    ControlledNLQC.channel_par, channel_measureLocal]
  rfl

/-- **Exactness**: with an exact `n`-pair `f`-Bell oracle the construction is
`f`-measure`(C₀, C₁)`. -/
theorem cliffMeasure_exact {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁) (b : Bool) :
    cliffCtx hC₀ hC₁ b (measureBellN ι b) = measureCliff C₀ C₁ b := by
  have hW := hC₁.conjTranspose.mul hC₀
  have hC : C₀ = C₁ * (C₁ᴴ * C₀) := by rw [← Matrix.mul_assoc, hC₁.2.1, Matrix.one_mul]
  rw [cliffCtx, measureBellN, measureCopy_comp_ptraceB_unit, measureCopy_comp_ptraceB_unit,
    kronMap_measureMap, ← LinearMap.comp_assoc (reindexMap _), reindexMap_comp_measureMap,
    measureMap_comp_reindexMap, measureMap_comp_adConj, kronMap_funStine_comp_measureMap,
    measureCliff, measureCopy_comp_ptraceB_unit, ← measureCopy_eq_measureMap]
  refine measureMap_eq_measureCopy _ _ (cliffLabel (hC₁.conjTranspose.mul hC₀) b)
    (cliffCoef (hC₁.conjTranspose.mul hC₀) b) ?_ ?_
  · intro l
    funext ⟨q, u⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, kroneckerMap_apply, bobUnit,
      Matrix.of_apply, mul_one, Equiv.prodProdProdComm_apply, compR,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.univ_unit, Finset.sum_singleton]
    rw [← Fintype.sum_prod_type'
      (f := fun x y => star (cliffEncoder C₀ (C₁ᴴ * C₀) ((x, y), l.2) q) *
      (if b = true then bellBasisN else compN) l.1 (x, y))]
    cases b
    · exact outcome_comp _ l q
    · exact outcome_bell _ hC l q
  · cases b
    · exact weights_comp _
    · exact weights_bell _

theorem isChannel_measureCliff {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ} (hC₀ : C₀ * C₀ᴴ = 1)
    (hC₁ : C₁ * C₁ᴴ = 1) (b : Bool) : IsChannel (measureCliff C₀ C₁ b) := by
  rw [measureCliff, ptraceB_eq_channelOf]
  refine (isChannel_measureCopy ?_).comp (isChannel_channelOf isIsometry_one)
  cases b
  · exact cols_complete hC₀
  · exact cols_complete hC₁

/-- **`n`-pair `f`-Bell ⇒ `f`-measure`(C₀, C₁)`**, error preserved, one oracle use. -/
theorem fBellN_to_cliffordMeasure {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    {P : ControlledNLQC X Y ((ι → Fin 2) × (ι → Fin 2)) Unit ((ι → Fin 2) × (ι → Fin 2))
      ((ι → Fin 2) × (ι → Fin 2))} {f : X → Y → Bool} {δ : ℝ}
    (hP : ImplementsControlled P f (measureBellN ι) δ) :
    ImplementsControlled (cliffMeasure hC₀ hC₁ P f) f (measureCliff C₀ C₁) δ := by
  intro x y
  rw [channel_cliffMeasure, ← cliffMeasure_exact hC₀ hC₁ (f x y), cliffCtx, cliffCtx]
  have hM : IsChannel ((measureCopy compR).comp (ptraceB (ι → Fin 2) Unit)) := by
    rw [ptraceB_eq_channelOf]
    exact (isChannel_measureCopy compR_complete).comp (isChannel_channelOf isIsometry_one)
  refine (diamondError_channel_comp_le ((isChannel_channelOf (isIsometry_funStine _)).kronMap
    (isChannel_channelOf (isIsometry_funStine _))) _ _).trans
    ((diamondError_comp_channel_le (isChannel_adConj ((isIsometry_cliffEncoder hC₀.2.1
      (hC₁.conjTranspose.mul hC₀).1).kronecker isIsometry_bobUnit)) _ _).trans
    ((diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_kronMap_le hM (isChannel_measureBellN _)).trans ?_))))
  rw [diamondError_self, add_zero]
  exact hP x y

/-- **Theorem 3 (`f`-Bell ⇒ `f`-measure(Clifford))**: for Clifford `C₀, C₁` on `n` qubits,
`n` copies of an `f`-Bell protocol with error `δ` give `f`-measure`(C₀, C₁)` with error `n δ`. -/
theorem fBell_to_cliffordMeasure {C₀ C₁ : Matrix (ι → Fin 2) (ι → Fin 2) ℂ}
    (hC₀ : IsClifford C₀) (hC₁ : IsClifford C₁)
    {P : ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f (measureBell Unit) δ) :
    ImplementsControlled (cliffMeasure hC₀ hC₁ (bellFamily (ι := ι) P) f) f (measureCliff C₀ C₁)
      (Fintype.card ι * δ) :=
  fBellN_to_cliffordMeasure hC₀ hC₁ (fBell_to_fBellN hP)

end NLQC.Papers.BluhmBeyondClifford
