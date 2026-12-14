module

public import NLQC.Core.RepTheory.SchurWeylAdapter
public import NLQC.Math.HeadPartialTrace
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# One-box branching and the partial trace of isotypic projectors

`S_N ⊂ S_{N+1}` as the permutations fixing the first factor (`liftPerm`). For `μ ⊢ N + 1` and
`ν ⊢ N` write `ν ⊏ μ` when `μ / ν` is a rim hook with one box (`IsRimHook`, Tau Ceti's
predicate; for one box it says that `ν` is `μ` with one box removed). This file proves:

* **branching of Specht characters** (`spechtChar_liftPerm`):
  `χ^μ(τ) = ∑_{ν ⊏ μ} χ^ν(τ)` for `τ ∈ S_N`, Tau Ceti's Murnaghan–Nakayama rule at a fixed point,
  with multiplicities `∑_τ χ^ν(τ) χ^μ(τ) = N! [ν ⊏ μ]`
  (`sum_spechtChar_mul_spechtChar_liftPerm`);
* **restriction of isotypic projectors**: `P_μ (1 ⊗ P_ν) = (1 ⊗ P_ν) P_μ` is an orthogonal
  projector of trace `m_μ f^ν [ν ⊏ μ]` (`trace_isotypicProj_mul_idKronTail`), zero unless
  `ν ⊏ μ` (`isotypicProj_mul_idKronTail_eq_zero`), and `1 ⊗ P_ν = ∑_{μ ⊐ ν} P_μ (1 ⊗ P_ν)`
  (`sum_isotypicProj_mul_idKronTail`);
* **the partial trace** (`ptraceHead_isotypicProj`):
  `Tr₁ P_μ = ∑_{ν ⊏ μ} (m_μ / m_ν) P_ν`, with `m = weylDim |α|` (terms with `m_ν = 0` vanish);
* **dimension identities**: `f^μ = ∑_{ν ⊏ μ} f^ν` (`spechtDim_eq_sum`) and
  `d m_ν(d) = ∑_{μ ⊐ ν} m_μ(d)` (`card_mul_weylDim_eq_sum`).
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math TauCeti Module Equiv

/-! ### `S_N` inside `S_{N+1}` -/

variable (N : ℕ) in
/-- `S_N` as the permutations of `Fin (N + 1)` fixing `0`: `τ ↦ (0 ↦ 0, i + 1 ↦ τ i + 1)`. -/
noncomputable def liftPerm : Perm (Fin N) →* Perm (Fin (N + 1)) :=
  Perm.extendDomainHom (finSuccAboveEquiv (0 : Fin (N + 1)))

variable {N : ℕ}

theorem liftPerm_apply_zero (τ : Perm (Fin N)) : liftPerm N τ 0 = 0 := by
  rw [liftPerm, Perm.extendDomainHom_apply]
  exact Perm.extendDomain_apply_not_subtype _ _ (by simp)

theorem coe_finSuccAboveEquiv_zero (i : Fin N) :
    ((finSuccAboveEquiv (0 : Fin (N + 1)) i : Fin (N + 1))) = i.succ := by
  simp [finSuccAboveEquiv_apply]

theorem liftPerm_apply_succ (τ : Perm (Fin N)) (i : Fin N) :
    liftPerm N τ i.succ = (τ i).succ := by
  rw [liftPerm, Perm.extendDomainHom_apply, ← coe_finSuccAboveEquiv_zero,
    Perm.extendDomain_apply_image, coe_finSuccAboveEquiv_zero]

theorem liftPerm_injective : Function.Injective (liftPerm N) :=
  Perm.extendDomainHom_injective _

theorem liftPerm_eq_zero_iff (τ : Perm (Fin N)) (p : Fin (N + 1)) :
    liftPerm N τ p = 0 ↔ p = 0 := by
  rw [← liftPerm_apply_zero τ]
  exact (liftPerm N τ).injective.eq_iff

/-- The cycle type of `τ` lifted to `S_{N+1}` gains one fixed point. -/
theorem parts_partition_liftPerm (τ : Perm (Fin N)) :
    (liftPerm N τ).partition.parts = 1 ::ₘ τ.partition.parts := by
  have hs : τ.support.card ≤ N := (Finset.card_le_univ _).trans (by simp)
  rw [Perm.parts_partition, Perm.parts_partition, liftPerm, Perm.extendDomainHom_apply,
    Perm.cycleType_extendDomain, Perm.card_support_extend_domain, Fintype.card_fin,
    Fintype.card_fin, show N + 1 - τ.support.card = (N - τ.support.card) + 1 by omega,
    Multiset.replicate_succ, Multiset.add_cons]

/-- Every permutation of `Fin (N + 1)` is `swap 0 p * liftPerm τ` for unique `p` and `τ`. -/
theorem swap_mul_liftPerm_bijective :
    Function.Bijective fun x : Fin (N + 1) × Perm (Fin N) => swap 0 x.1 * liftPerm N x.2 := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨p, τ⟩ ⟨p', τ'⟩ h
    simp only at h
    have hp : p = p' := by
      have h0 := congrArg (fun σ : Perm (Fin (N + 1)) => σ 0) h
      simpa [liftPerm_apply_zero] using h0
    subst hp
    exact Prod.ext rfl (liftPerm_injective (mul_left_cancel h))
  · simp [Fintype.card_perm, Nat.factorial_succ]

theorem sum_perm_succ {M : Type*} [AddCommMonoid M] (F : Perm (Fin (N + 1)) → M) :
    ∑ σ, F σ = ∑ p : Fin (N + 1), ∑ τ : Perm (Fin N), F (swap 0 p * liftPerm N τ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ swap_mul_liftPerm_bijective _ _ fun _ => rfl).symm

/-! ### Branching of Specht characters -/

/-- A one-box rim hook has height zero. -/
theorem rimHookHeight_eq_zero {μ : (N + 1).Partition} {ν : N.Partition}
    (h : (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν)) :
    (YoungDiagram.ofPartition μ).rimHookHeight (YoungDiagram.ofPartition ν) = 0 := by
  have := h.card_add_rimHookHeight_lt
  rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at this
  omega

/-- **One-box rim hooks are one-box sub-diagrams**: if `E` has one cell fewer than `D`, then
`D / E` is a rim hook exactly when `E ≤ D` (that is, `E` is `D` with a corner removed). -/
theorem isRimHook_iff_le_of_card_succ {D E : YoungDiagram} (hcard : E.card + 1 = D.card) :
    D.IsRimHook E ↔ E ≤ D := by
  refine ⟨fun h => h.le, fun hle => ?_⟩
  have hsub : E.cells ⊆ D.cells := hle
  have hc1 : (D.cells \ E.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    change D.card - E.card = 1
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
  have hmem (x : ℕ × ℕ) : x ∈ D ∧ x ∉ E ↔ x = c := by
    rw [← Finset.mem_singleton, ← hc, Finset.mem_sdiff]
    rfl
  have hcD : c ∈ D := ((hmem c).mpr rfl).1
  have hcE : c ∉ E := ((hmem c).mpr rfl).2
  have hcorner : D.IsCorner c := by
    refine (YoungDiagram.isCorner_def D c).mpr ⟨hcD, fun hr => ?_, fun hb => ?_⟩
    · have hrE : (c.1, c.2 + 1) ∉ E := fun h => hcE (E.up_left_mem le_rfl (Nat.le_succ _) h)
      have := congrArg Prod.snd ((hmem _).mp ⟨hr, hrE⟩)
      simp at this
    · have hbE : (c.1 + 1, c.2) ∉ E := fun h => hcE (E.up_left_mem (Nat.le_succ _) le_rfl h)
      have := congrArg Prod.fst ((hmem _).mp ⟨hb, hbE⟩)
      simp at this
  have hE : E = D.erase c := by
    ext x
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, hcorner.mem_erase_iff]
    constructor
    · intro hx
      exact ⟨hle hx, fun h => hcE (h ▸ hx)⟩
    · rintro ⟨hxD, hxc⟩
      by_contra hxE
      exact hxc ((hmem x).mp ⟨hxD, hxE⟩)
  rw [hE]
  exact hcorner.isRimHook_erase

/-- For partitions of `N` and `N + 1`, `ν ⊏ μ` means `ν ≤ μ` as Young diagrams. -/
theorem isRimHook_ofPartition_iff_le (μ : (N + 1).Partition) (ν : N.Partition) :
    (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν) ↔
      YoungDiagram.ofPartition ν ≤ YoungDiagram.ofPartition μ :=
  isRimHook_iff_le_of_card_succ (by simp [YoungDiagram.card_ofPartition])

open scoped Classical in
/-- **Branching rule for Specht characters** (Murnaghan–Nakayama at a fixed point):
`χ^μ(τ) = ∑_{ν ⊏ μ} χ^ν(τ)` for `τ ∈ S_N ⊂ S_{N+1}`. -/
theorem spechtChar_liftPerm (μ : (N + 1).Partition) (τ : Perm (Fin N)) :
    spechtChar μ (liftPerm N τ) =
      ∑ ν : N.Partition with (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν),
        spechtChar ν τ := by
  rw [spechtChar_eq_sum_rimHook (r := 1) μ (liftPerm N τ) τ (parts_partition_liftPerm τ)]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [rimHookHeight_eq_zero (Finset.mem_filter.mp hν).2, pow_zero, one_mul]

open scoped Classical in
/-- **One-box branching multiplicities**: `∑_{τ ∈ S_N} χ^ν(τ) χ^μ(τ) = N! [ν ⊏ μ]`. -/
theorem sum_spechtChar_mul_spechtChar_liftPerm (ν : N.Partition) (μ : (N + 1).Partition) :
    ∑ τ : Perm (Fin N), (spechtChar ν τ : ℚ) * spechtChar μ (liftPerm N τ) =
      if (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν) then
        (N.factorial : ℚ) else 0 := by
  simp_rw [spechtChar_liftPerm, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (β : N.Partition) : ∑ τ : Perm (Fin N), (spechtChar ν τ : ℚ) * spechtChar β τ =
      if ν = β then (N.factorial : ℚ) else 0 := by
    have := congrArg (Int.cast : ℤ → ℚ) (sum_spechtChar_mul_spechtChar_perm ν β)
    push_cast at this
    exact this
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp

open scoped Classical in
/-- **The Specht dimension branches**: `f^μ = ∑_{ν ⊏ μ} f^ν`. -/
theorem spechtDim_eq_sum (μ : (N + 1).Partition) :
    spechtDim μ = ∑ ν : N.Partition with
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν), spechtDim ν := by
  have h := spechtChar_liftPerm μ 1
  rw [map_one, spechtChar_one] at h
  simp only [spechtChar_one] at h
  exact_mod_cast h

/-! ### Factor permutations and the partial trace over the first factor -/

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem fun_succ_eq_iff (p r : Fin (N + 1) → α) :
    p = r ↔ p 0 = r 0 ∧ Fin.tail p = Fin.tail r := by
  rw [funext_iff, Fin.forall_fin_succ, funext_iff]
  rfl

omit [Fintype α] in
/-- `π(τ)` for `τ ∈ S_N ⊂ S_{N+1}` is `1 ⊗ π(τ)`. -/
theorem factorPermMat_liftPerm (τ : Perm (Fin N)) :
    factorPermMat (α := α) (liftPerm N τ) = idKronTail (factorPermMat τ) := by
  ext p q
  rw [factorPermMat_apply, idKronTail_apply, factorPermMat_apply]
  have h0 : q ((liftPerm N τ).symm 0) = q 0 := by
    simp only [← Perm.inv_def, ← map_inv, liftPerm_apply_zero]
  have ht : Fin.tail (fun i => q ((liftPerm N τ).symm i)) = fun i => Fin.tail q (τ.symm i) := by
    funext i
    simp only [Fin.tail, ← Perm.inv_def, ← map_inv, liftPerm_apply_succ]
  have hiff : (p = fun i => q ((liftPerm N τ).symm i)) ↔
      (p 0 = q 0 ∧ Fin.tail p = fun i => Fin.tail q (τ.symm i)) := by
    rw [fun_succ_eq_iff, h0, ht]
  rw [if_congr hiff rfl rfl]
  by_cases h : p 0 = q 0 <;> simp [h]

theorem ptraceHead_one :
    ptraceHead (1 : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) ℂ) = (Fintype.card α : ℂ) • 1 := by
  ext p q
  simp only [ptraceHead_apply, Matrix.one_apply, Matrix.smul_apply, Fin.cons_inj, true_and, smul_eq_mul]
  by_cases h : p = q <;> simp [h, Finset.card_univ]

/-- The partial trace of a transposition of the first factor with another one is `1`. -/
theorem ptraceHead_factorPermMat_swap_succ (j : Fin N) :
    ptraceHead (factorPermMat (α := α) (swap 0 j.succ)) = 1 := by
  ext p q
  rw [ptraceHead_apply, Matrix.one_apply]
  have hne (k : Fin N) (hk : k ≠ j) : swap (0 : Fin (N + 1)) j.succ k.succ = k.succ :=
    swap_apply_of_ne_of_ne (Fin.succ_ne_zero k) fun h => hk (Fin.succ_injective _ h)
  have key (a : α) : ((Fin.cons a p : Fin (N + 1) → α) =
      fun i => (Fin.cons a q : Fin (N + 1) → α) ((swap 0 j.succ).symm i)) ↔
      (a = q j ∧ p = q) := by
    rw [fun_succ_eq_iff, symm_swap]
    simp only [Fin.cons_zero, swap_apply_left, Fin.cons_succ, Fin.tail_cons]
    constructor
    · rintro ⟨ha, hp⟩
      refine ⟨ha, funext fun k => ?_⟩
      have hk := congrFun hp k
      simp only [Fin.tail] at hk
      by_cases hkj : k = j
      · subst hkj
        rw [swap_apply_right, Fin.cons_zero] at hk
        rw [hk, ha]
      · rw [hne k hkj, Fin.cons_succ] at hk
        exact hk
    · rintro ⟨ha, rfl⟩
      refine ⟨ha, funext fun k => ?_⟩
      simp only [Fin.tail]
      by_cases hkj : k = j
      · subst hkj
        rw [swap_apply_right, Fin.cons_zero, ha]
      · rw [hne k hkj, Fin.cons_succ]
  simp only [factorPermMat_apply]
  simp_rw [key]
  by_cases h : p = q <;> simp [h]

/-- **The partial trace of a factor permutation**: writing `σ = (0 p) · τ` with `τ ∈ S_N`,
`Tr₁ π(σ) = d π(τ)` if `p = 0` and `Tr₁ π(σ) = π(τ)` otherwise. -/
theorem ptraceHead_factorPermMat_swap_mul_liftPerm (p : Fin (N + 1)) (τ : Perm (Fin N)) :
    ptraceHead (factorPermMat (α := α) (swap 0 p * liftPerm N τ)) =
      (if p = 0 then (Fintype.card α : ℂ) else 1) • factorPermMat τ := by
  rw [← factorPermMat_mul, factorPermMat_liftPerm, ptraceHead_mul_idKronTail]
  cases p using Fin.cases with
  | zero =>
    rw [swap_self, ← Perm.one_def, factorPermMat_one, ptraceHead_one, smul_one_mul]
    simp
  | succ j =>
    rw [ptraceHead_factorPermMat_swap_succ, one_mul]
    simp [Fin.succ_ne_zero]

/-! ### Restriction of isotypic projectors to `S_N × U(d)` -/

/-- An idempotent complex matrix with zero trace vanishes. -/
theorem matrix_eq_zero_of_mul_self_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q * Q = Q) (htr : Q.trace = 0) : Q = 0 := by
  have hid : IsIdempotentElem Q.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hQ]
  have h := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hid).mp
    (by rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, htr])
  exact Matrix.toLin'.injective (by rw [map_zero, Matrix.toLin'_apply']; exact h)

theorem idKronTail_isotypicProj (ν : N.Partition) :
    idKronTail (isotypicProj α ν) =
      ∑ τ, (isotypicCoeff ν τ : ℂ) • factorPermMat (α := α) (liftPerm N τ) := by
  rw [isotypicProj_def, idKronTail_sum]
  simp only [idKronTail_smul, factorPermMat_liftPerm]

/-- `P_μ` commutes with `1 ⊗ P_ν`. -/
theorem isotypicProj_mul_idKronTail_comm (μ : (N + 1).Partition) (ν : N.Partition) :
    isotypicProj α μ * idKronTail (isotypicProj α ν) =
      idKronTail (isotypicProj α ν) * isotypicProj α μ := by
  rw [idKronTail_isotypicProj, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, isotypicProj_mul_factorPermMat_comm]

/-- `P_μ (1 ⊗ P_ν)` is idempotent. -/
theorem isotypicProj_mul_idKronTail_mul_self (μ : (N + 1).Partition) (ν : N.Partition) :
    isotypicProj α μ * idKronTail (isotypicProj α ν) *
        (isotypicProj α μ * idKronTail (isotypicProj α ν)) =
      isotypicProj α μ * idKronTail (isotypicProj α ν) := by
  rw [mul_assoc, ← mul_assoc (idKronTail _), ← isotypicProj_mul_idKronTail_comm, mul_assoc,
    idKronTail_mul, isotypicProj_mul_self, ← mul_assoc, isotypicProj_mul_self]

/-- `P_μ (1 ⊗ P_ν)` is Hermitian. -/
theorem isHermitian_isotypicProj_mul_idKronTail (μ : (N + 1).Partition) (ν : N.Partition) :
    (isotypicProj α μ * idKronTail (isotypicProj α ν)).IsHermitian := by
  have hL : (idKronTail (isotypicProj α ν))ᴴ = idKronTail (isotypicProj α ν) := by
    ext p q
    simp only [conjTranspose_apply, idKronTail_apply]
    by_cases h : q 0 = p 0
    · simp only [h, ite_true]
      exact congrFun (congrFun (isHermitian_isotypicProj (α := α) ν) _) _
    · simp [h, Ne.symm h]
  rw [IsHermitian, conjTranspose_mul, hL, (isHermitian_isotypicProj μ).eq,
    ← isotypicProj_mul_idKronTail_comm]

open scoped Classical in
theorem sum_isotypicCoeff_mul_spechtChar_liftPerm (ν : N.Partition) (μ : (N + 1).Partition) :
    ∑ τ, isotypicCoeff ν τ * (spechtChar μ (liftPerm N τ) : ℚ) =
      if (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν) then
        (spechtDim ν : ℚ) else 0 := by
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hsum : ∑ τ, isotypicCoeff ν τ * (spechtChar μ (liftPerm N τ) : ℚ) =
      (spechtDim ν : ℚ) / N.factorial *
        ∑ τ : Perm (Fin N), (spechtChar ν τ : ℚ) * spechtChar μ (liftPerm N τ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [isotypicCoeff, spechtDim]
    ring
  rw [hsum, sum_spechtChar_mul_spechtChar_liftPerm]
  split_ifs
  · field_simp
  · simp

open scoped Classical in
/-- **Trace of the restricted projector**: `tr (P_μ (1 ⊗ P_ν)) = m_μ f^ν [ν ⊏ μ]`. -/
theorem trace_isotypicProj_mul_idKronTail (μ : (N + 1).Partition) (ν : N.Partition) :
    (isotypicProj α μ * idKronTail (isotypicProj α ν)).trace =
      if (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν) then
        ((weylDim (Fintype.card α) μ * spechtDim ν : ℕ) : ℂ) else 0 := by
  rw [idKronTail_isotypicProj, Finset.mul_sum, trace_sum]
  simp_rw [mul_smul_comm, trace_smul, trace_isotypicProj_mul_factorPermMat, smul_eq_mul]
  have h := congrArg (fun q : ℚ => (weylDim (Fintype.card α) μ : ℂ) * (q : ℂ))
    (sum_isotypicCoeff_mul_spechtChar_liftPerm ν μ)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.mul_sum] at h
  rw [Finset.sum_congr rfl fun τ _ => (by ring :
    (isotypicCoeff ν τ : ℂ) * ((weylDim (Fintype.card α) μ : ℂ) * spechtChar μ (liftPerm N τ)) =
      (weylDim (Fintype.card α) μ : ℂ) * ((isotypicCoeff ν τ : ℂ) * spechtChar μ (liftPerm N τ))),
    h]
  split_ifs <;> push_cast <;> ring

open scoped Classical in
/-- **Branching of isotypic projectors**: `P_μ (1 ⊗ P_ν) = 0` unless `ν ⊏ μ`. -/
theorem isotypicProj_mul_idKronTail_eq_zero {μ : (N + 1).Partition} {ν : N.Partition}
    (h : ¬(YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν)) :
    isotypicProj α μ * idKronTail (isotypicProj α ν) = 0 := by
  refine matrix_eq_zero_of_mul_self_of_trace (isotypicProj_mul_idKronTail_mul_self μ ν) ?_
  rw [trace_isotypicProj_mul_idKronTail]
  simp [h]

open scoped Classical in
/-- **One-box decomposition of `1 ⊗ P_ν`**: `1 ⊗ P_ν = ∑_{μ ⊐ ν} P_μ (1 ⊗ P_ν)`, a sum of
mutually orthogonal projectors (`isotypicProj_mul_of_ne`). -/
theorem sum_isotypicProj_mul_idKronTail (ν : N.Partition) :
    ∑ μ : (N + 1).Partition with
        (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν),
      isotypicProj α μ * idKronTail (isotypicProj α ν) = idKronTail (isotypicProj α ν) := by
  conv_rhs => rw [← one_mul (idKronTail (isotypicProj α ν)), ← sum_isotypicProj, Finset.sum_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs with h
  · rfl
  · exact (isotypicProj_mul_idKronTail_eq_zero h).symm

open scoped Classical in
/-- **Pieri rule for Weyl dimensions**: `d m_ν(d) = ∑_{μ ⊐ ν} m_μ(d)`. -/
theorem card_mul_weylDim_eq_sum (d : ℕ) (ν : N.Partition) :
    d * weylDim d ν = ∑ μ : (N + 1).Partition with
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν), weylDim d μ := by
  have h := congrArg Matrix.trace (sum_isotypicProj_mul_idKronTail (α := Fin d) ν)
  rw [trace_sum, trace_idKronTail, trace_isotypicProj, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun μ hμ => by
    rw [trace_isotypicProj_mul_idKronTail, Fintype.card_fin,
      ite_eq_left (Finset.mem_filter.mp hμ).2]] at h
  have hf : (spechtDim ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos ν).ne'
  have h' : ((∑ μ : (N + 1).Partition with
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν), weylDim d μ : ℕ) : ℂ) *
      spechtDim ν = ((d * weylDim d ν : ℕ) : ℂ) * spechtDim ν := by
    push_cast at h ⊢
    rw [Finset.sum_mul, h]
    ring
  exact_mod_cast (mul_right_cancel₀ hf h').symm

/-! ### The partial trace of an isotypic projector -/

/-- The coefficient function of `Tr₁ π(e_μ)` in `ℚ[S_N]`:
`b_μ(τ) = ∑_p w(p) e_μ((0 p) τ)` with `w(0) = d` and `w(p) = 1` otherwise. -/
noncomputable def branchCoeff (d : ℕ) (μ : (N + 1).Partition) (τ : Perm (Fin N)) : ℚ :=
  ∑ p : Fin (N + 1), (if p = 0 then (d : ℚ) else 1) * isotypicCoeff μ (swap 0 p * liftPerm N τ)

theorem ptraceHead_isotypicProj_eq_groupAct (μ : (N + 1).Partition) :
    ptraceHead (isotypicProj α μ) =
      groupAct (factorPermHom α N) fun τ => (branchCoeff (Fintype.card α) μ τ : ℂ) := by
  rw [isotypicProj_def, ptraceHead_sum, sum_perm_succ]
  simp_rw [ptraceHead_smul, ptraceHead_factorPermMat_swap_mul_liftPerm, smul_smul]
  rw [Finset.sum_comm]
  simp only [groupAct, branchCoeff, factorPermHom_apply, Rat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [mul_comm]

/-- `b_μ` is a class function on `S_N`. -/
theorem branchCoeff_conj (d : ℕ) (μ : (N + 1).Partition) (τ ρ : Perm (Fin N)) :
    branchCoeff d μ (ρ * τ * ρ⁻¹) = branchCoeff d μ τ := by
  unfold branchCoeff
  have hterm (p : Fin (N + 1)) :
      (if p = 0 then (d : ℚ) else 1) * isotypicCoeff μ (swap 0 p * liftPerm N (ρ * τ * ρ⁻¹)) =
        (fun p' => (if p' = 0 then (d : ℚ) else 1) * isotypicCoeff μ (swap 0 p' * liftPerm N τ))
          (liftPerm N ρ⁻¹ p) := by
    have hw : liftPerm N ρ⁻¹ p = 0 ↔ p = 0 := liftPerm_eq_zero_iff _ p
    have hs : swap 0 (liftPerm N ρ⁻¹ p) =
        liftPerm N ρ⁻¹ * swap 0 p * (liftPerm N ρ⁻¹)⁻¹ := by
      conv_lhs => rw [← liftPerm_apply_zero ρ⁻¹]
      exact swap_apply_apply _ 0 p
    have hc : isotypicCoeff μ (swap 0 p * liftPerm N (ρ * τ * ρ⁻¹)) =
        isotypicCoeff μ (swap 0 (liftPerm N ρ⁻¹ p) * liftPerm N τ) := by
      rw [← isotypicCoeff_conj μ _ (liftPerm N ρ⁻¹), hs]
      congr 1
      simp only [map_mul, map_inv]
      group
    simp only [hw, hc]
  rw [Finset.sum_congr rfl fun p _ => hterm p]
  exact Equiv.sum_comp (liftPerm N ρ⁻¹)
    (fun p' => (if p' = 0 then (d : ℚ) else 1) * isotypicCoeff μ (swap 0 p' * liftPerm N τ))

/-- The coefficient of `P_ν` in `Tr₁ P_μ`, `⟨b_μ, χ^ν⟩ / f^ν`. -/
noncomputable def branchPairing (d : ℕ) (μ : (N + 1).Partition) (ν : N.Partition) : ℚ :=
  (∑ τ, branchCoeff d μ τ * spechtChar ν τ) / spechtDim ν

/-- `Tr₁ P_μ` is a combination of the `P_ν`. -/
theorem ptraceHead_isotypicProj_eq_sum (μ : (N + 1).Partition) :
    ptraceHead (isotypicProj α μ) =
      ∑ ν : N.Partition, (branchPairing (Fintype.card α) μ ν : ℂ) • isotypicProj α ν := by
  have h := eq_sum_smul_isotypicCoeff (f := branchCoeff (Fintype.card α) μ)
    fun σ τ => branchCoeff_conj _ μ σ τ
  have hfun : (fun τ => (branchCoeff (Fintype.card α) μ τ : ℂ)) =
      ∑ ν : N.Partition, (branchPairing (Fintype.card α) μ ν : ℂ) •
        fun τ => (isotypicCoeff ν τ : ℂ) := by
    funext τ
    conv_lhs => rw [h]
    simp [Finset.sum_apply, branchPairing, spechtDim]
  rw [ptraceHead_isotypicProj_eq_groupAct, hfun, groupAct_sum]
  simp only [groupAct_smul]
  rfl

open scoped Classical in
theorem branchPairing_mul (μ : (N + 1).Partition) (ν : N.Partition) :
    (branchPairing (Fintype.card α) μ ν : ℂ) * (spechtDim ν * weylDim (Fintype.card α) ν : ℕ) =
      if (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν) then
        ((weylDim (Fintype.card α) μ * spechtDim ν : ℕ) : ℂ) else 0 := by
  have hA : (isotypicProj α ν * ptraceHead (isotypicProj α μ)).trace =
      (branchPairing (Fintype.card α) μ ν : ℂ) *
        (spechtDim ν * weylDim (Fintype.card α) ν : ℕ) := by
    rw [ptraceHead_isotypicProj_eq_sum, Finset.mul_sum, trace_sum]
    simp_rw [mul_smul_comm, trace_smul, isotypicProj_mul, smul_eq_mul]
    rw [Finset.sum_eq_single ν]
    · simp [trace_isotypicProj]
    · intro ν' _ h
      simp [Ne.symm h]
    · simp
  have hB : (isotypicProj α ν * ptraceHead (isotypicProj α μ)).trace =
      (isotypicProj α μ * idKronTail (isotypicProj α ν)).trace := by
    rw [← ptraceHead_idKronTail_mul, trace_ptraceHead, trace_mul_comm]
  rw [← hA, hB, trace_isotypicProj_mul_idKronTail]

open scoped Classical in
/-- **The partial trace of an isotypic projector over one tensor factor**: for `μ ⊢ N + 1`,
`Tr₁ P_μ = ∑_{ν ⊏ μ} (m_μ / m_ν) P_ν` on `(ℂ^α)^{⊗N}`, with `m = weylDim |α|` (Tau Ceti's Weyl
dimensions; a term with `m_ν = 0` has `P_ν = 0`). -/
theorem ptraceHead_isotypicProj (μ : (N + 1).Partition) :
    ptraceHead (isotypicProj α μ) =
      ∑ ν : N.Partition,
        (if (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition ν) then
          (weylDim (Fintype.card α) μ : ℂ) / weylDim (Fintype.card α) ν else 0) •
          isotypicProj α ν := by
  rw [ptraceHead_isotypicProj_eq_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hm : weylDim (Fintype.card α) ν = 0
  · have h0 : isotypicProj α ν = 0 :=
      (isotypicProj_eq_zero_iff ν).mpr ((weylDim_eq_zero_iff _ ν).mp hm)
    rw [h0, smul_zero, smul_zero]
  · congr 1
    have h := branchPairing_mul (α := α) μ ν
    have hf : (spechtDim ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (spechtDim_pos ν).ne'
    have hm' : (weylDim (Fintype.card α) ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    push_cast at h
    split_ifs at h ⊢
    · rw [eq_div_iff hm']
      exact mul_left_cancel₀ hf (by linear_combination h)
    · exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hf hm')

end NLQC.RepTheory
