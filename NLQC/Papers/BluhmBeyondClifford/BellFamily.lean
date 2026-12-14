module

public import NLQC.Papers.BluhmBeyondClifford.FMeasureBell
public import NLQC.Core.Protocols.ParFamily
public import NLQC.Core.Unitaries.PauliStrings
public import NLQC.Core.Localization.MeasureAlgebra

@[expose] public section

/-!
# `f`-Bell on `n` qubit pairs from `n` copies of `f`-Bell
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y : Type} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The computational basis of two registers. -/
def compN (ab p : (ι → Fin 2) × (ι → Fin 2)) : ℂ := if p = ab then 1 else 0

/-- The `n`-pair Bell basis, labelled by `(a, b)`. -/
noncomputable def bellBasisN (ab p : (ι → Fin 2) × (ι → Fin 2)) : ℂ := bellN ab.1 ab.2 p

/-- **The `f`-Bell targets on `n` qubit pairs.** -/
noncomputable def measureBellN (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) :
    Matrix (((ι → Fin 2) × (ι → Fin 2)) × Unit) (((ι → Fin 2) × (ι → Fin 2)) × Unit) ℂ →ₗ[ℂ]
      Matrix (((ι → Fin 2) × (ι → Fin 2)) × ((ι → Fin 2) × (ι → Fin 2)))
        (((ι → Fin 2) × (ι → Fin 2)) × ((ι → Fin 2) × (ι → Fin 2))) ℂ :=
  (measureCopy (if b then bellBasisN else compN)).comp (ptraceB ((ι → Fin 2) × (ι → Fin 2)) Unit)

theorem compN_complete (p p' : (ι → Fin 2) × (ι → Fin 2)) :
    ∑ ab, compN ab p * star (compN ab p') = if p = p' then 1 else 0 := by
  have h : ∀ ab, compN ab p * star (compN ab p') =
      if ab = p then (if p = p' then 1 else 0) else 0 := fun ab => by
    by_cases h1 : p = ab <;> by_cases h2 : p' = ab <;> subst_vars <;> simp_all [compN, eq_comm]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem isChannel_measureBellN (b : Bool) : IsChannel (measureBellN ι b) := by
  rw [measureBellN, ptraceB_eq_channelOf]
  refine (isChannel_measureCopy ?_).comp (isChannel_channelOf isIsometry_one)
  cases b
  · exact compN_complete
  · exact bellN_complete

/-! ### Products of single-pair bases -/

theorem bellScale_eq_pow : bellScale ι = ((Real.sqrt 2)⁻¹ : ℂ) ^ Fintype.card ι := by
  have h : Real.sqrt (Fintype.card (ι → Fin 2)) = Real.sqrt 2 ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℝ) ^ Fintype.card ι = (Real.sqrt 2 ^ Fintype.card ι) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
    exact Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [bellScale, h]
  push_cast
  rw [inv_pow]

theorem prod_bellVec (a b c d : ι → Fin 2) :
    ∏ j, bellVec (a j, b j) (c j, d j) = bellN a b (c, d) := by
  have hj : ∀ j, bellVec (a j, b j) (c j, d j) =
      if c j = d j + a j then ((Real.sqrt 2)⁻¹ : ℂ) * zsign (b j * d j) else 0 := fun j => by
    simp only [bellVec]
    have e : c j + a j = d j ↔ c j = d j + a j := by
      constructor <;> intro h
      · rw [← h, add_assoc, fin2_add_self, add_zero]
      · rw [h, add_assoc, fin2_add_self, add_zero]
    simp only [e]
    congr 1
    congr 1
    generalize b j = s
    generalize d j = t
    fin_cases s <;> fin_cases t <;> simp [zsign]
  simp only [hj, Finset.prod_ite_zero, bellN, pauli_apply, Finset.mem_univ, true_implies]
  have e : (∀ j, c j = d j + a j) ↔ c = d + a := by
    rw [funext_iff]
    rfl
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← zsign_dot_eq_prod, Finset.card_univ,
    ← bellScale_eq_pow]
  simp only [e]
  split_ifs <;> ring

omit [DecidableEq ι] in
theorem prod_compVec₂ (a b c d : ι → Fin 2) :
    ∏ j, compVec₂ (a j, b j) (c j, d j) = compN (a, b) (c, d) := by
  have hj : ∀ j, compVec₂ (a j, b j) (c j, d j) = if c j = a j ∧ d j = b j then 1 else 0 :=
    fun j => by
      simp only [compVec₂, compVec]
      split_ifs <;> simp_all
  simp only [hj, Finset.prod_ite_zero, Finset.prod_const_one, compN, Prod.mk.injEq, funext_iff,
    Finset.mem_univ, true_implies]
  simp only [forall_and]

theorem isChannel_measureBell (b : Bool) : IsChannel (measureBell Unit b) := by
  rw [measureBell, ptraceB_eq_channelOf]
  refine (isChannel_measureCopy ?_).comp (isChannel_channelOf isIsometry_one)
  cases b
  · exact compVec₂_complete
  · exact bellVec_complete

/-! ### The construction -/

/-- `(ι → Fin 2 × Fin 2) ≃ (ι → Fin 2) × (ι → Fin 2)`. -/
abbrev pairSplit (ι : Type) : (ι → Fin 2 × Fin 2) ≃ (ι → Fin 2) × (ι → Fin 2) :=
  ControlledNLQC.splitEquiv ι (Fin 2) (Fin 2)

/-- Alice's input regrouped into qubit pairs. -/
def pairPerm : Matrix (ι → Fin 2 × Fin 2) ((ι → Fin 2) × (ι → Fin 2)) ℂ :=
  (1 : Matrix ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2)) ℂ).submatrix
    (pairSplit ι) id

theorem isIsometry_pairPerm : IsIsometry (pairPerm (ι := ι)) :=
  isIsometry_one.submatrix_equiv _ (Equiv.refl _)

/-- Bob's trivial inputs. -/
def unitPrep : Matrix (ι → Unit) Unit ℂ := Matrix.of fun _ _ => 1

theorem isIsometry_unitPrep : IsIsometry (unitPrep (ι := ι)) := isIsometry_ones

/-- **One `f`-Bell protocol per qubit pair.** -/
noncomputable def bellFamily
    (P : ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2)) :
    ControlledNLQC X Y ((ι → Fin 2) × (ι → Fin 2)) Unit ((ι → Fin 2) × (ι → Fin 2))
      ((ι → Fin 2) × (ι → Fin 2)) :=
  ((ControlledNLQC.parFamily fun _ : ι => P).pre (fun _ => pairPerm) (fun _ => unitPrep)
      (fun _ => isIsometry_pairPerm) (fun _ => isIsometry_unitPrep)).post
    (fun _ _ => relabelStine (pairSplit ι)) (fun _ _ => relabelStine (pairSplit ι))
    (fun _ _ => isIsometry_relabelStine _) (fun _ _ => isIsometry_relabelStine _)

/-- The local operations around the family. -/
noncomputable def bellFamilyCtx
    (Φ : Matrix ((ι → Fin 2 × Fin 2) × (ι → Unit)) ((ι → Fin 2 × Fin 2) × (ι → Unit)) ℂ →ₗ[ℂ]
      Matrix ((ι → Fin 2 × Fin 2) × (ι → Fin 2 × Fin 2))
        ((ι → Fin 2 × Fin 2) × (ι → Fin 2 × Fin 2)) ℂ) :
    Matrix (((ι → Fin 2) × (ι → Fin 2)) × Unit) (((ι → Fin 2) × (ι → Fin 2)) × Unit) ℂ →ₗ[ℂ]
      Matrix (((ι → Fin 2) × (ι → Fin 2)) × ((ι → Fin 2) × (ι → Fin 2)))
        (((ι → Fin 2) × (ι → Fin 2)) × ((ι → Fin 2) × (ι → Fin 2))) ℂ :=
  (kronMap (reindexMap (pairSplit ι)) (reindexMap (pairSplit ι))).comp
    (Φ.comp (adConj (pairPerm ⊗ₖ unitPrep)))

theorem channel_bellFamily
    (P : ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (x : X)
    (y : Y) :
    (bellFamily (ι := ι) P).channel x y =
      bellFamilyCtx ((ControlledNLQC.parFamily fun _ : ι => P).channel x y) := by
  rw [bellFamily, ControlledNLQC.channel_post, ControlledNLQC.channel_pre, channelOf_relabelStine]
  rfl

/-- **Exactness**: one ideal `f`-Bell measurement per pair is the `n`-pair `f`-Bell task. -/
theorem bellFamily_exact (b : Bool) :
    bellFamilyCtx ((reindexMap (ControlledNLQC.splitEquiv ι (Fin 2 × Fin 2) (Fin 2 × Fin 2))).comp
      ((piKron fun _ : ι => measureBell Unit b).comp
        (reindexMap (ControlledNLQC.splitEquiv ι (Fin 2 × Fin 2) Unit).symm))) =
      measureBellN ι b := by
  rw [bellFamilyCtx, measureBell, measureCopy_comp_ptraceB_unit, piKron_measureMap]
  simp only [← LinearMap.comp_assoc]
  rw [kronMap_reindexMap, reindexMap_comp_reindexMap, reindexMap_comp_measureMap,
    measureMap_comp_reindexMap, measureMap_comp_adConj, measureBellN,
    measureCopy_comp_ptraceB_unit, measureMap_reindex_outcomes _ _ (pairSplit ι)]
  congr 1
  · funext l ⟨⟨c, d⟩, u⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, kroneckerMap_apply,
      pairPerm, unitPrep, Matrix.submatrix_apply, Matrix.one_apply, Matrix.of_apply, id_eq]
    rw [Finset.sum_eq_single ((pairSplit ι).symm (c, d), fun _ => ())]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, star_one, one_mul]
      cases b
      · simpa [bellBasisN, compN] using prod_compVec₂ (fun j => (l j).1) (fun j => (l j).2) c d
      · simpa [bellBasisN] using prod_bellVec (fun j => (l j).1) (fun j => (l j).2) c d
    · rintro ⟨t, w⟩ _ h
      have ht : ¬ (pairSplit ι) t = (c, d) := by
        intro ht
        apply h
        rw [← ht, Equiv.symm_apply_apply]
      dsimp only
      simp only [ht, ↓reduceIte, zero_mul, star_zero]
    · simp

/-- **`f`-Bell ⇒ `f`-Bell on `n` qubit pairs**: one copy of an `f`-Bell protocol with error `δ`
per pair gives the `n`-pair task with error `n δ`. -/
theorem fBell_to_fBellN
    {P : ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f (measureBell Unit) δ) :
    ImplementsControlled (bellFamily (ι := ι) P) f (measureBellN ι) (Fintype.card ι * δ) := by
  intro x y
  have h := ImplementsControlled.parFamily (fun (_ : ι) b => isChannel_measureBell b)
    (fun _ => hP) x y
  rw [channel_bellFamily, ← bellFamily_exact (f x y), bellFamilyCtx, bellFamilyCtx]
  refine (diamondError_channel_comp_le ((isChannel_reindexMap _).kronMap
    (isChannel_reindexMap _)) _ _).trans ((diamondError_comp_channel_le
      (isChannel_adConj (isIsometry_pairPerm.kronecker isIsometry_unitPrep)) _ _).trans
      (h.trans (le_of_eq ?_)))
  simp

end NLQC.Papers.BluhmBeyondClifford
