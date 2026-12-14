module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
public import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
public import NLQC.Math.GroupAlgebraAction

@[expose] public section

/-!
# Central idempotents of `ℚ[S_N]` from the Specht characters
-/

namespace NLQC.RepTheory

open TauCeti Module

variable {N : ℕ}

/-! ### Characters at inverse permutations and row orthogonality at permutations -/

theorem spechtChar_inv (μ : N.Partition) (σ : Equiv.Perm (Fin N)) :
    spechtChar μ σ⁻¹ = spechtChar μ σ :=
  spechtChar_eq_of_isConj μ
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ))

/-- The cycle-type label of a permutation, in Tau Ceti's indexing of conjugacy classes. -/
noncomputable def permClassLabel (σ : Equiv.Perm (Fin N)) : N.Partition :=
  (partitionEquivConjClasses N).symm (ConjClasses.mk σ)

theorem spechtChar_eq_table (μ : N.Partition) (σ : Equiv.Perm (Fin N)) :
    spechtChar μ σ = symmetricCharacterTable N μ (permClassLabel σ) := by
  rw [spechtChar_eq_value, symmetricCharacterTable_apply, permClassLabel]

theorem card_permClassLabel_eq (ν : N.Partition) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => permClassLabel σ = ν).card =
      Nat.card (partitionEquivConjClasses N ν).carrier := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permClassLabel,
    Equiv.symm_apply_eq, ConjClasses.mem_carrier_iff_mk_eq]

/-- Sums of class functions regroup over cycle types, with the class sizes `N!/z_ν`. -/
theorem sum_comp_permClassLabel {M : Type*} [AddCommMonoid M] (g : N.Partition → M) :
    ∑ σ : Equiv.Perm (Fin N), g (permClassLabel σ) =
      ∑ ν : N.Partition, (N.factorial / zPart ν) • g ν := by
  rw [← Finset.sum_fiberwise Finset.univ permClassLabel]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    card_permClassLabel_eq, card_carrier_partitionEquivConjClasses]

/-- **Row orthogonality at permutations**: `∑_σ χ^λ(σ) χ^μ(σ) = N! δ_{λμ}`. -/
theorem sum_spechtChar_mul_spechtChar_perm (lam μ : N.Partition) :
    ∑ σ : Equiv.Perm (Fin N), spechtChar lam σ * spechtChar μ σ =
      if lam = μ then (N.factorial : ℤ) else 0 := by
  simp_rw [spechtChar_eq_table]
  rw [sum_comp_permClassLabel (fun ν => symmetricCharacterTable N lam ν *
    symmetricCharacterTable N μ ν), ← symmetricCharacterTable_row_orthogonality]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [nsmul_eq_mul, mul_assoc]

/-! ### The central idempotents and their action on Specht modules -/

/-- The coefficient function of the central idempotent of `λ`: `e_λ(σ) = f^λ χ^λ(σ) / N!`. -/
noncomputable def isotypicCoeff (lam : N.Partition) (σ : Equiv.Perm (Fin N)) : ℚ :=
  (finrank ℚ (spechtModule (R := ℚ) lam) : ℚ) * spechtChar lam σ / N.factorial

theorem isotypicCoeff_conj (lam : N.Partition) (σ τ : Equiv.Perm (Fin N)) :
    isotypicCoeff lam (τ * σ * τ⁻¹) = isotypicCoeff lam σ := by
  rw [isotypicCoeff, isotypicCoeff, spechtChar_conj]

theorem isotypicCoeff_inv (lam : N.Partition) (σ : Equiv.Perm (Fin N)) :
    isotypicCoeff lam σ⁻¹ = isotypicCoeff lam σ := by
  rw [isotypicCoeff, isotypicCoeff, spechtChar_inv]

/-- `∑_λ e_λ` is the unit `δ_1` of `ℚ[S_N]` (column orthogonality). -/
theorem sum_isotypicCoeff (σ : Equiv.Perm (Fin N)) :
    ∑ lam : N.Partition, isotypicCoeff lam σ = if σ = 1 then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℚ) / N.factorial)
    (sum_finrank_spechtModule_mul_spechtChar (n := N) σ)
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div] at h
  rw [show ∑ lam : N.Partition, isotypicCoeff lam σ = _ from h]
  split_ifs <;> simp [hfac]

/-- The action of a coefficient function `f` on the Specht module `S^μ`: `∑_σ f(σ) ρ_μ(σ)`. -/
noncomputable def spechtAct (μ : N.Partition) (f : Equiv.Perm (Fin N) → ℚ) :
    Module.End ℚ (spechtModule (R := ℚ) μ) :=
  NLQC.Math.groupAct (spechtModule (R := ℚ) μ).ρ f

@[simp]
theorem spechtAct_zero (μ : N.Partition) : spechtAct μ 0 = 0 :=
  NLQC.Math.groupAct_zero _

theorem spechtAct_groupConv (μ : N.Partition) (f g : Equiv.Perm (Fin N) → ℚ) :
    spechtAct μ (NLQC.Math.groupConv f g) = spechtAct μ f * spechtAct μ g :=
  NLQC.Math.groupAct_groupConv _ f g

theorem trace_spechtAct_mul (μ : N.Partition) (f : Equiv.Perm (Fin N) → ℚ)
    (τ : Equiv.Perm (Fin N)) :
    LinearMap.trace ℚ _ (spechtAct μ f * (spechtModule (R := ℚ) μ).ρ τ) =
      ∑ σ, f σ * spechtChar μ (σ * τ) := by
  simp only [spechtAct, NLQC.Math.groupAct, Finset.sum_mul, smul_mul_assoc, ← map_mul, map_sum,
    map_smul, spechtChar_cast, FDRep.character, smul_eq_mul]

/-- **Schur's lemma for class functions**: a class function acts on `S^μ` as a scalar. -/
theorem exists_spechtAct_eq_smul_one (μ : N.Partition) (f : Equiv.Perm (Fin N) → ℚ)
    (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ) : ∃ q : ℚ, spechtAct μ f = q • 1 := by
  let F : Representation.IntertwiningMap (spechtModule (R := ℚ) μ).ρ (spechtModule (R := ℚ) μ).ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap (spechtModule (R := ℚ) μ).ρ (spechtModule (R := ℚ) μ).ρ
      (spechtAct μ f) fun τ v => by
        have hcomm : spechtAct μ f * (spechtModule (R := ℚ) μ).ρ τ =
            (spechtModule (R := ℚ) μ).ρ τ * spechtAct μ f :=
          NLQC.Math.groupAct_mul_comm _ hf τ
        exact congrArg (fun A : Module.End ℚ _ => A v) hcomm
  obtain ⟨q, hq⟩ := (algebraMap_intertwiningMap_spechtModule_bijective μ).surjective F
  refine ⟨q, LinearMap.ext fun v => ?_⟩
  have h1 : F v = q • v := (congrArg (fun A : Representation.IntertwiningMap _ _ => A v) hq).symm
  rw [LinearMap.smul_apply, one_apply_eq_self, ← h1]
  rfl

/-- **The central idempotent `e_λ` acts on `S^μ` as `δ_{λμ}`.** -/
theorem spechtAct_isotypicCoeff (lam μ : N.Partition) :
    spechtAct μ (isotypicCoeff lam) = if lam = μ then 1 else 0 := by
  obtain ⟨q, hq⟩ := exists_spechtAct_eq_smul_one μ (isotypicCoeff lam) (isotypicCoeff_conj lam)
  have htr := trace_spechtAct_mul μ (isotypicCoeff lam) 1
  simp only [map_one, mul_one, hq, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  have hf : (finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hrow := congrArg (Int.cast : ℤ → ℚ) (sum_spechtChar_mul_spechtChar_perm lam μ)
  push_cast at hrow
  have hsum : ∑ σ, isotypicCoeff lam σ * spechtChar μ σ =
      (finrank ℚ (spechtModule (R := ℚ) lam) : ℚ) / N.factorial *
        ∑ σ : Equiv.Perm (Fin N), (spechtChar lam σ : ℚ) * spechtChar μ σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [isotypicCoeff]
    ring
  rw [hsum, hrow] at htr
  rw [hq]
  split_ifs at htr ⊢ with h
  · subst h
    have : q = 1 := by
      field_simp at htr
      linear_combination htr
    rw [this, one_smul]
  · have : q = 0 := by
      simp only [mul_zero] at htr
      exact (mul_eq_zero.mp htr).resolve_right hf
    rw [this, zero_smul]

/-- **Fourier inversion on `S_N`**: a coefficient function is recovered from its actions on the
Specht modules, `f(τ) = (1/N!) ∑_μ f^μ tr(ρ_μ(f) ρ_μ(τ⁻¹))`. -/
theorem eq_sum_trace_spechtAct (f : Equiv.Perm (Fin N) → ℚ) (τ : Equiv.Perm (Fin N)) :
    f τ = (N.factorial : ℚ)⁻¹ * ∑ μ : N.Partition, (finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) *
      LinearMap.trace ℚ _ (spechtAct μ f * (spechtModule (R := ℚ) μ).ρ τ⁻¹) := by
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hcol : ∀ σ : Equiv.Perm (Fin N), ∑ μ : N.Partition,
      (finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) * (f σ * spechtChar μ (σ * τ⁻¹)) =
        if σ = τ then (N.factorial : ℚ) * f σ else 0 := fun σ => by
    have h := congrArg (Int.cast : ℤ → ℚ) (sum_finrank_spechtModule_mul_spechtChar (σ * τ⁻¹))
    push_cast at h
    have h' : ∑ μ : N.Partition,
        (finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) * (f σ * spechtChar μ (σ * τ⁻¹)) =
        f σ * ∑ μ : N.Partition, (finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) * spechtChar μ (σ * τ⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [h', h]
    simp only [mul_inv_eq_one]
    split_ifs <;> ring
  rw [eq_inv_mul_iff_mul_eq₀ hfac, Finset.sum_congr rfl fun μ _ => by rw [trace_spechtAct_mul]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ => hcol σ]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two coefficient functions with the same action on every Specht module are equal. -/
theorem eq_of_spechtAct_eq {f g : Equiv.Perm (Fin N) → ℚ}
    (h : ∀ μ, spechtAct μ f = spechtAct μ g) : f = g := by
  funext τ
  rw [eq_sum_trace_spechtAct f, eq_sum_trace_spechtAct g]
  simp_rw [h]

/-- **Orthogonality of the central idempotents**: `e_λ ⋆ e_μ = δ_{λμ} e_λ`. -/
theorem groupConv_isotypicCoeff (lam μ : N.Partition) :
    NLQC.Math.groupConv (isotypicCoeff lam) (isotypicCoeff μ) =
      if lam = μ then isotypicCoeff lam else 0 := by
  refine eq_of_spechtAct_eq fun ν => ?_
  rw [spechtAct_groupConv, spechtAct_isotypicCoeff, spechtAct_isotypicCoeff]
  by_cases h : lam = μ
  · subst h
    simp only [ite_true, spechtAct_isotypicCoeff]
    split_ifs <;> simp
  · simp only [h, ite_false, spechtAct_zero]
    split_ifs with h1 h2 <;> subst_vars <;> simp_all

/-- **The central idempotents against the characters**:
`∑_ρ e_μ(ρ) χ^ν(ρ τ) = δ_{μν} χ^ν(τ)`. -/
theorem sum_isotypicCoeff_mul_spechtChar_mul (μ ν : N.Partition) (τ : Equiv.Perm (Fin N)) :
    ∑ ρ, isotypicCoeff μ ρ * (spechtChar ν (ρ * τ) : ℚ) =
      if μ = ν then (spechtChar ν τ : ℚ) else 0 := by
  rw [← trace_spechtAct_mul, spechtAct_isotypicCoeff]
  split_ifs
  · rw [one_mul, spechtChar_cast]
    rfl
  · rw [zero_mul, map_zero]

/-- **Class functions expand in the central idempotents**:
`f = ∑_ν (⟨f, χ^ν⟩ / f^ν) e_ν` with `⟨f, χ^ν⟩ = ∑_τ f(τ) χ^ν(τ)`. -/
theorem eq_sum_smul_isotypicCoeff {f : Equiv.Perm (Fin N) → ℚ}
    (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ) :
    f = ∑ ν : N.Partition, ((∑ τ, f τ * spechtChar ν τ) / finrank ℚ (spechtModule (R := ℚ) ν)) •
      isotypicCoeff ν := by
  refine eq_of_spechtAct_eq fun ν => ?_
  obtain ⟨q, hq⟩ := exists_spechtAct_eq_smul_one ν f hf
  have htr := trace_spechtAct_mul ν f 1
  simp only [map_one, mul_one, hq, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  have hfν : (finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos ν).ne'
  rw [hq, spechtAct, NLQC.Math.groupAct_sum]
  simp only [NLQC.Math.groupAct_smul]
  rw [Finset.sum_eq_single ν]
  · rw [← spechtAct, spechtAct_isotypicCoeff, ite_eq_left rfl, ← htr, mul_div_cancel_right₀ _ hfν]
  · intro ν' _ hν'
    rw [← spechtAct, spechtAct_isotypicCoeff]
    simp [hν']
  · simp

/-! ### Young symmetrizers -/

/-- The coefficient function of the Young symmetrizer `c_λ ∈ ℚ[S_N]` of a partition. -/
noncomputable def youngCoeff (lam : N.Partition) (σ : Equiv.Perm (Fin N)) : ℚ :=
  (lam.youngSymmetrizer ℚ).coeff σ

theorem spechtAct_youngCoeff (lam μ : N.Partition) :
    spechtAct μ (youngCoeff lam) =
      Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ (lam.youngSymmetrizer ℚ) := by
  rw [Representation.asAlgebraHom_eq_sum]
  rfl

/-- **`c_λ` annihilates `S^μ` for `μ ≠ λ`**: `N! dim (c_λ S^μ) = ∑_σ χ^λ(σ) χ^μ(σ) = 0`. -/
theorem spechtAct_youngCoeff_of_ne {lam μ : N.Partition} (h : lam ≠ μ) :
    spechtAct μ (youngCoeff lam) = 0 := by
  have hdim := Representation.factorial_mul_finrank_range_asAlgebraHom_youngSymmetrizer
    (k := ℚ) (spechtModule (R := ℚ) μ).ρ lam
  have hrow := congrArg (Int.cast : ℤ → ℚ) (sum_spechtChar_mul_spechtChar_perm lam μ)
  push_cast at hrow
  have hsum : ∑ σ, (spechtChar lam σ : ℚ) * Representation.character (spechtModule (R := ℚ) μ).ρ σ =
      ∑ σ : Equiv.Perm (Fin N), (spechtChar lam σ : ℚ) * spechtChar μ σ := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [spechtChar_cast μ]
    rfl
  rw [hsum, hrow] at hdim
  simp only [h, ite_false] at hdim
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hrank : finrank ℚ (LinearMap.range
      (Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ (lam.youngSymmetrizer ℚ))) = 0 := by
    exact_mod_cast (mul_eq_zero.mp hdim).resolve_left hfac
  rw [spechtAct_youngCoeff]
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hrank)

/-- **The central idempotents act on Young symmetrizers by `δ`**: `e_μ ⋆ c_λ = δ_{μλ} c_λ`. -/
theorem groupConv_isotypicCoeff_youngCoeff (μ lam : N.Partition) :
    NLQC.Math.groupConv (isotypicCoeff μ) (youngCoeff lam) =
      if μ = lam then youngCoeff lam else 0 := by
  refine eq_of_spechtAct_eq fun ν => ?_
  rw [spechtAct_groupConv, spechtAct_isotypicCoeff]
  by_cases h : μ = lam
  · subst h
    simp only [ite_true]
    split_ifs with hν
    · rw [one_mul]
    · rw [zero_mul, spechtAct_youngCoeff_of_ne hν]
  · simp only [h, ite_false, spechtAct_zero]
    split_ifs with hν
    · subst hν
      rw [one_mul, spechtAct_youngCoeff_of_ne (Ne.symm h)]
    · rw [zero_mul]

end NLQC.RepTheory
