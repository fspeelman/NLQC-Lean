module

public import NLQC.Core.RepTheory.OneBoxBranching

@[expose] public section

/-!
# Class functions on isotypic components and the transposition class sum

* `groupConv_isotypicCoeff_of_class`: a class function `f` multiplies each central idempotent by
  a scalar, `f ⋆ e_λ = c_f(λ) e_λ` with `c_f(λ) = ⟨f, χ^λ⟩ / f^λ` (`classScalar`);
* `groupAct_class_mul_groupAct_isotypicCoeff`: the same in every representation, in particular
  `π(f) P_λ = c_f(λ) P_λ` for the isotypic projectors (`classSum_mul_isotypicProj`);
* `swapPairCount σ = #{(x, y) | x ≠ y, σ = (x y)}` is a class function
  (`swapPairCount_conj`) whose action is `∑_{x ≠ y} π((x y))` (`groupAct_swapPairCount`);
* `sum_swap_succ`: on `Fin (m+1)` the transpositions split into those moving `0` (the
  Jucys–Murphy element `∑_j (0, j+1)`) and those of `S_m ⊂ S_{m+1}` (`liftPerm`).

These give the eigenvalues of the Gram operator of port-based teleportation
(`NLQC.Core.PBT.PortGram`) without computing any content: only their existence is used.
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math TauCeti Module Equiv

variable {n : ℕ}

/-- The scalar by which a class function acts on the `λ`-isotypic component:
`c_f(λ) = ⟨f, χ^λ⟩ / f^λ`. -/
noncomputable def classScalar (f : Perm (Fin n) → ℚ) (lam : n.Partition) : ℚ :=
  (∑ τ, f τ * spechtChar lam τ) / finrank ℚ (spechtModule (R := ℚ) lam)

/-- **A class function multiplies each central idempotent by a scalar**:
`f ⋆ e_λ = c_f(λ) e_λ`. -/
theorem groupConv_isotypicCoeff_of_class {f : Perm (Fin n) → ℚ}
    (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ) (lam : n.Partition) :
    groupConv f (isotypicCoeff lam) = classScalar f lam • isotypicCoeff lam := by
  have h := eq_sum_smul_isotypicCoeff hf
  funext τ
  have hexp : groupConv f (isotypicCoeff lam) τ = ∑ ν : n.Partition,
      ((∑ ρ, f ρ * spechtChar ν ρ) / finrank ℚ (spechtModule (R := ℚ) ν)) *
        groupConv (isotypicCoeff ν) (isotypicCoeff lam) τ := by
    conv_lhs => rw [h]
    simp only [groupConv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hexp]
  simp_rw [groupConv_isotypicCoeff]
  rw [Finset.sum_eq_single lam]
  · simp [classScalar]
  · intro ν _ hν
    simp [hν]
  · simp

/-- **A class function acts on each isotypic component by a scalar**, in every representation:
`π(f) π(e_λ) = c_f(λ) π(e_λ)`. -/
theorem groupAct_class_mul_groupAct_isotypicCoeff {A : Type*} [Semiring A] [Algebra ℂ A]
    (π : Perm (Fin n) →* A) {f : Perm (Fin n) → ℚ} (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ)
    (lam : n.Partition) :
    groupAct π (fun σ => (f σ : ℂ)) * groupAct π (fun σ => (isotypicCoeff lam σ : ℂ)) =
      (classScalar f lam : ℂ) • groupAct π (fun σ => (isotypicCoeff lam σ : ℂ)) := by
  rw [← groupAct_groupConv, ← groupAct_smul]
  congr 1
  funext τ
  have h := map_groupConv (Rat.castHom ℂ) f (isotypicCoeff lam) τ
  simp only [Rat.coe_castHom] at h
  rw [← h, groupConv_isotypicCoeff_of_class hf]
  simp

/-- On the isotypic projectors of `(ℂ^β)^{⊗n}`: `π(f) P_λ = c_f(λ) P_λ`. -/
theorem classSum_mul_isotypicProj {β : Type*} [Fintype β] [DecidableEq β]
    {f : Perm (Fin n) → ℚ} (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ) (lam : n.Partition) :
    groupAct (factorPermHom β n) (fun σ => (f σ : ℂ)) * isotypicProj β lam =
      (classScalar f lam : ℂ) • isotypicProj β lam :=
  groupAct_class_mul_groupAct_isotypicCoeff _ hf lam

/-! ### The transposition class sum -/

/-- The number of ordered pairs `(x, y)`, `x ≠ y`, with `σ = (x y)`: `2` on transpositions and
`0` elsewhere. -/
noncomputable def swapPairCount (σ : Perm (Fin n)) : ℚ :=
  ∑ x, ∑ y, if x ≠ y ∧ σ = swap x y then 1 else 0

theorem swapPairCount_conj (σ τ : Perm (Fin n)) :
    swapPairCount (τ * σ * τ⁻¹) = swapPairCount σ := by
  unfold swapPairCount
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : τ x ≠ τ y ↔ x ≠ y := τ.injective.ne_iff
  have h2 : τ * σ * τ⁻¹ = swap (τ x) (τ y) ↔ σ = swap x y := by
    rw [swap_apply_apply]
    constructor
    · intro h
      have := congrArg (fun ρ => τ⁻¹ * ρ * τ) h
      simpa [mul_assoc] using this
    · rintro rfl
      rfl
  simp only [h1, h2]

/-- `π(∑_{x ≠ y} (x y))` as the action of `swapPairCount`. -/
theorem groupAct_swapPairCount {A : Type*} [Semiring A] [Algebra ℂ A] (π : Perm (Fin n) →* A) :
    groupAct π (fun σ => (swapPairCount σ : ℂ)) =
      ∑ x, ∑ y, if x = y then 0 else π (swap x y) := by
  simp only [groupAct, swapPairCount, Rat.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, apply_ite (fun q : ℚ => (q : ℂ)), ite_smul]

theorem liftPerm_swap (x y : Fin n) : liftPerm n (swap x y) = swap x.succ y.succ := by
  ext k
  cases k using Fin.cases with
  | zero =>
    rw [liftPerm_apply_zero, swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm
      (Fin.succ_ne_zero y).symm]
  | succ i =>
    rw [liftPerm_apply_succ, (Fin.succ_injective n).swap_apply]

/-- **Transpositions of `Fin (m+1)`**: `∑_{x ≠ y} π((x y)) = 2 ∑_j π((0, j+1)) +
∑_{x ≠ y ∈ Fin m} π(lift (x y))`. -/
theorem sum_swap_succ {A : Type*} [AddCommMonoid A] {m : ℕ} (F : Perm (Fin (m + 1)) → A) :
    (∑ x, ∑ y, if x = y then 0 else F (swap x y)) =
      (∑ j : Fin m, F (swap 0 j.succ)) + (∑ j : Fin m, F (swap 0 j.succ)) +
        ∑ x : Fin m, ∑ y : Fin m, if x = y then 0 else F (liftPerm m (swap x y)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (f := fun y => if _ = y then 0 else F (swap _ y)),
    ↓reduceIte, zero_add, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero, Fin.succ_inj,
    liftPerm_swap, Finset.sum_add_distrib, swap_comm _ (0 : Fin (m + 1))]
  abel

end NLQC.RepTheory
