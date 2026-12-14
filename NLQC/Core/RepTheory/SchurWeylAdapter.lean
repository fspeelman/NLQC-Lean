module

public import NLQC.Core.RepTheory.TensorPowerIsotypic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SchurWeyl
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

@[expose] public section

/-!
# Tau Ceti's tensor power in the matrix model
-/

namespace NLQC.RepTheory

open Matrix NLQC.Math TauCeti Module
open scoped TensorProduct DirectSum

/-! ### Dimensions -/

/-- The Specht dimension `f^λ = dim S^λ`. -/
noncomputable def spechtDim {N : ℕ} (lam : N.Partition) : ℕ :=
  finrank ℚ (spechtModule (R := ℚ) lam)

/-- The Weyl dimension `m_λ(d) = dim 𝕊^λ(ℂ^d)`, Tau Ceti's Weyl module of the shape of `λ`. -/
noncomputable def weylDim (d : ℕ) {N : ℕ} (lam : N.Partition) : ℕ :=
  finrank ℂ (weylModuleOfShape ℂ d (YoungDiagram.ofPartition lam)).toSubmodule

theorem spechtDim_pos {N : ℕ} (lam : N.Partition) : 0 < spechtDim lam :=
  finrank_spechtModule_pos lam

/-- The hook-length formula (Tau Ceti). -/
theorem spechtDim_eq_factorial_div_prod_hookLength {N : ℕ} (lam : N.Partition) :
    spechtDim lam = N.factorial / ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
      (YoungDiagram.ofPartition lam).hookLength c :=
  finrank_spechtModule_eq_factorial_div_prod_hookLength lam

/-- The hook-content formula (Tau Ceti): `m_λ(d) = ∏_{(i,j) ∈ λ} (d + j - i) / h(i,j)`. -/
theorem weylDim_eq_prod_div (d : ℕ) {N : ℕ} (lam : N.Partition) :
    (weylDim d lam : ℚ) = ∏ c ∈ (YoungDiagram.ofPartition lam).cells,
      (((d : ℚ) + c.2 - c.1) / (YoungDiagram.ofPartition lam).hookLength c) :=
  finrank_weylModuleOfShape_eq_prod_div ℂ d _

/-- The height cutoff (Tau Ceti): `m_λ(d) = 0` exactly when `λ` has more than `d` rows. -/
theorem weylDim_eq_zero_iff (d : ℕ) {N : ℕ} (lam : N.Partition) :
    weylDim d lam = 0 ↔ d < (YoungDiagram.ofPartition lam).colLen 0 := by
  rw [weylDim, Submodule.finrank_eq_zero, ← weylModuleOfShape_eq_bot_iff (k := ℂ)]
  exact ⟨fun h => Subrepresentation.toSubmodule_injective h, fun h => by rw [h]; rfl⟩

/-- **Weyl's character formula at the identity** (Tau Ceti):
`m_λ(n) = (1/N!) ∑_σ χ^λ(σ) tr(σ on (ℂⁿ)^{⊗N})`. -/
theorem weylDim_eq_sum_spechtChar (n : ℕ) {N : ℕ} (lam : N.Partition) :
    (weylDim n lam : ℂ) = (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
      (spechtChar lam σ : ℂ) * LinearMap.trace ℂ _ (permTensorAction ℂ n N σ) := by
  have h := char_weylRepOfShape_ofPartition_eq_sum_spechtChar (k := ℂ) (n := n) lam 1
  rw [Representation.char_one, map_one] at h
  simp only [mul_one] at h
  rw [weylDim, h]
  simp only [zsmul_eq_mul]

/-! ### Coordinates -/

variable (n N : ℕ)

/-- **The coordinate isomorphism** `(ℂⁿ)^{⊗N} ≃ ((Fin N → Fin n) → ℂ)` in Tau Ceti's monomial
basis. -/
noncomputable def tensorPowerCoord :
    (⨂[ℂ] _ : Fin N, Fin n → ℂ) ≃ₗ[ℂ] ((Fin N → Fin n) → ℂ) :=
  (tensorPowerBasis ℂ n N).equivFun

variable {n N}

theorem toMatrix_permTensorAction (σ : Equiv.Perm (Fin N)) :
    LinearMap.toMatrix (tensorPowerBasis ℂ n N) (tensorPowerBasis ℂ n N)
      (permTensorAction ℂ n N σ) = factorPermMat σ := by
  ext p q
  rw [LinearMap.toMatrix_apply, permTensorAction_tensorPowerBasis, Basis.repr_self,
    Finsupp.single_apply, factorPermMat_apply]
  exact if_congr eq_comm rfl rfl

theorem toMatrix_tensorPowerRep (g : GL (Fin n) ℂ) :
    LinearMap.toMatrix (tensorPowerBasis ℂ n N) (tensorPowerBasis ℂ n N)
      (tensorPowerRep ℂ n N g) = kroneckerPi fun _ : Fin N => (g : Matrix (Fin n) (Fin n) ℂ) := by
  ext p q
  rw [LinearMap.toMatrix_apply, tensorPowerBasis_apply, Representation.tensorPower_apply,
    PiTensorProduct.map_tprod, tensorPowerBasis_def, Basis.piTensorProduct_repr_tprod_apply,
    kroneckerPi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [stdRep_apply_apply, Pi.basisFun_repr, mulVec_single, MulOpposite.op_one, one_smul]
  rfl

theorem tensorPowerCoord_apply (x : ⨂[ℂ] _ : Fin N, Fin n → ℂ) :
    tensorPowerCoord n N x = (tensorPowerBasis ℂ n N).repr x := rfl

/-- The coordinate isomorphism intertwines the factor permutations. -/
theorem tensorPowerCoord_permTensorAction (σ : Equiv.Perm (Fin N))
    (x : ⨂[ℂ] _ : Fin N, Fin n → ℂ) :
    tensorPowerCoord n N (permTensorAction ℂ n N σ x) =
      factorPermMat σ *ᵥ tensorPowerCoord n N x := by
  rw [tensorPowerCoord_apply, tensorPowerCoord_apply, ← toMatrix_permTensorAction,
    LinearMap.toMatrix_mulVec_repr]

/-- The coordinate isomorphism intertwines `g^{⊗N}`. -/
theorem tensorPowerCoord_tensorPowerRep (g : GL (Fin n) ℂ) (x : ⨂[ℂ] _ : Fin N, Fin n → ℂ) :
    tensorPowerCoord n N (tensorPowerRep ℂ n N g x) =
      kroneckerPi (fun _ : Fin N => (g : Matrix (Fin n) (Fin n) ℂ)) *ᵥ tensorPowerCoord n N x := by
  rw [tensorPowerCoord_apply, tensorPowerCoord_apply, ← toMatrix_tensorPowerRep,
    LinearMap.toMatrix_mulVec_repr]

/-! ### Traces and the dimension of the isotypic components -/

theorem trace_factorPermMat_fin (σ : Equiv.Perm (Fin N)) :
    (factorPermMat (α := Fin n) σ).trace = LinearMap.trace ℂ _ (permTensorAction ℂ n N σ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (tensorPowerBasis ℂ n N), toMatrix_permTensorAction]

/-- The trace of a factor permutation depends only on `|α|`. -/
theorem trace_factorPermMat_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm (Fin N)) :
    (factorPermMat (α := α) σ).trace = (factorPermMat (α := β) σ).trace := by
  simp only [trace, diag, factorPermMat_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun p => ?_
  refine if_congr ?_ rfl rfl
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm]
  constructor
  · intro h
    funext i
    exact congrArg e (congrFun h i)
  · intro h
    funext i
    exact e.injective (congrFun h i)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The trace of the isotypic projector**: `tr P_λ = f^λ m_λ(|α|)`. -/
theorem trace_isotypicProj (lam : N.Partition) :
    (isotypicProj α lam).trace = ((spechtDim lam * weylDim (Fintype.card α) lam : ℕ) : ℂ) := by
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [isotypicProj_def, trace_sum]
  simp only [trace_smul, smul_eq_mul]
  simp_rw [trace_factorPermMat_congr (Fintype.equivFin α), trace_factorPermMat_fin]
  push_cast
  rw [weylDim_eq_sum_spechtChar, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [isotypicCoeff, spechtDim, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_intCast]
  field_simp

theorem isIdempotentElem_mulVecLin_isotypicProj (lam : N.Partition) :
    IsIdempotentElem (isotypicProj α lam).mulVecLin := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, isotypicProj_mul_self]

/-- **The rank of the isotypic projector** is `f^λ m_λ(|α|)`. -/
theorem finrank_range_isotypicProj (lam : N.Partition) :
    finrank ℂ (LinearMap.range (isotypicProj α lam).mulVecLin) =
      spechtDim lam * weylDim (Fintype.card α) lam := by
  have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr
    (isIdempotentElem_mulVecLin_isotypicProj (α := α) lam)).trace
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq, trace_isotypicProj] at h
  exact_mod_cast h.symm

/-- **The height cutoff**: `P_λ = 0` exactly when `λ` has more than `|α|` rows. -/
theorem isotypicProj_eq_zero_iff (lam : N.Partition) :
    isotypicProj α lam = 0 ↔ Fintype.card α < (YoungDiagram.ofPartition lam).colLen 0 := by
  rw [← weylDim_eq_zero_iff]
  constructor
  · intro h
    have hr := finrank_range_isotypicProj (α := α) lam
    rw [h, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot] at hr
    exact (Nat.mul_eq_zero.mp hr.symm).resolve_left (spechtDim_pos lam).ne'
  · intro h
    have hr := finrank_range_isotypicProj (α := α) lam
    rw [h, mul_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
    have h0 : Matrix.toLin' (isotypicProj α lam) = Matrix.toLin' 0 := by
      rw [map_zero, Matrix.toLin'_apply']
      exact hr
    exact Matrix.toLin'.injective h0

/-! ### The character of the tensor power -/

variable (α) in
/-- The number of basis vectors `e_p` of `(ℂ^α)^{⊗N}` fixed by the factor permutation `σ`. -/
noncomputable def fixCount (σ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun p : Fin N → α => p = fun i => p (σ.symm i)).card

theorem trace_factorPermMat (σ : Equiv.Perm (Fin N)) :
    (factorPermMat (α := α) σ).trace = fixCount α σ := by
  simp only [trace, diag, factorPermMat_apply, fixCount]
  rw [Finset.sum_boole]

theorem fixCount_conj (σ τ : Equiv.Perm (Fin N)) :
    fixCount α (τ * σ * τ⁻¹) = fixCount α σ := by
  have h : (factorPermMat (α := α) (τ * σ * τ⁻¹)).trace = (factorPermMat (α := α) σ).trace := by
    rw [← factorPermMat_mul, ← factorPermMat_mul, trace_mul_comm, ← mul_assoc,
      factorPermMat_mul, factorPermMat_mul, inv_mul_cancel, one_mul]
  rw [trace_factorPermMat, trace_factorPermMat] at h
  exact_mod_cast h

/-- Weyl's character formula at the identity, in terms of fixed basis vectors. -/
theorem weylDim_eq_sum_fixCount (lam : N.Partition) :
    (weylDim (Fintype.card α) lam : ℚ) = (N.factorial : ℚ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin N), (spechtChar lam σ : ℚ) * fixCount α σ := by
  have h := weylDim_eq_sum_spechtChar (Fintype.card α) lam
  simp_rw [← trace_factorPermMat_fin, ← trace_factorPermMat_congr (Fintype.equivFin α),
    trace_factorPermMat] at h
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact h

/-- **The character of `(ℂ^α)^{⊗N}` on `S_N`**: `tr π(σ) = ∑_ν m_ν(|α|) χ^ν(σ)`. -/
theorem fixCount_eq_sum (σ : Equiv.Perm (Fin N)) :
    (fixCount α σ : ℚ) = ∑ ν : N.Partition, (weylDim (Fintype.card α) ν : ℚ) * spechtChar ν σ := by
  have hfac : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have h := congrFun (eq_sum_smul_isotypicCoeff (f := fun σ => (fixCount α σ : ℚ))
    fun σ τ => by rw [fixCount_conj]) σ
  rw [h, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hfν : (finrank ℚ (spechtModule (R := ℚ) ν) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos ν).ne'
  rw [weylDim_eq_sum_fixCount, Pi.smul_apply, smul_eq_mul, isotypicCoeff]
  simp_rw [mul_comm (fixCount α _ : ℚ)]
  field_simp

/-- **Trace of `P_μ π(τ)`**: `tr (P_μ π(τ)) = m_μ(|α|) χ^μ(τ)`. -/
theorem trace_isotypicProj_mul_factorPermMat (μ : N.Partition) (τ : Equiv.Perm (Fin N)) :
    (isotypicProj α μ * factorPermMat τ).trace =
      (weylDim (Fintype.card α) μ : ℂ) * spechtChar μ τ := by
  have key : ∑ ρ, isotypicCoeff μ ρ * (fixCount α (ρ * τ) : ℚ) =
      (weylDim (Fintype.card α) μ : ℚ) * spechtChar μ τ := by
    simp_rw [fixCount_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (isotypicCoeff μ _), ← Finset.mul_sum,
      sum_isotypicCoeff_mul_spechtChar_mul, mul_ite, mul_zero]
    simp
  have h := congrArg (fun q : ℚ => (q : ℂ)) key
  push_cast at h
  rw [← h, isotypicProj_def, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [smul_mul_assoc, trace_smul, factorPermMat_mul, trace_factorPermMat, smul_eq_mul]

/-! ### The isotypic components of Tau Ceti's Schur–Weyl decomposition -/

variable (n) in
/-- The isotypic projector of `λ` on Tau Ceti's tensor power: `∑_σ e_λ(σ) permTensorAction σ`. -/
noncomputable def isotypicEnd (lam : N.Partition) : Module.End ℂ (⨂[ℂ] _ : Fin N, Fin n → ℂ) :=
  groupAct (permTensorAction ℂ n N) fun σ => (isotypicCoeff lam σ : ℂ)

theorem toMatrix_isotypicEnd (lam : N.Partition) :
    LinearMap.toMatrix (tensorPowerBasis ℂ n N) (tensorPowerBasis ℂ n N) (isotypicEnd n lam) =
      isotypicProj (Fin n) lam := by
  simp only [isotypicEnd, groupAct, map_sum, map_smul, toMatrix_permTensorAction]
  rfl

theorem tensorPowerCoord_isotypicEnd (lam : N.Partition) (x : ⨂[ℂ] _ : Fin N, Fin n → ℂ) :
    tensorPowerCoord n N (isotypicEnd n lam x) =
      isotypicProj (Fin n) lam *ᵥ tensorPowerCoord n N x := by
  rw [tensorPowerCoord_apply, tensorPowerCoord_apply, ← toMatrix_isotypicEnd,
    LinearMap.toMatrix_mulVec_repr]

/-- The complex Young symmetrizer has the rational coefficients of the rational one. -/
theorem youngSymmetrizer_complex_coeff (lam : N.Partition) (σ : Equiv.Perm (Fin N)) :
    (lam.youngSymmetrizer ℂ).coeff σ = (youngCoeff lam σ : ℂ) := by
  simp only [youngCoeff, Nat.Partition.youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr,
    YoungTableau.youngSymmetrizerOver_coeff, Algebra.algebraMap_self, eq_ratCast, Rat.cast_id]

theorem asAlgebraHom_youngSymmetrizer (lam : N.Partition) :
    (permTensorAction ℂ n N).asAlgebraHom (lam.youngSymmetrizer ℂ) =
      groupAct (permTensorAction ℂ n N) fun σ => (youngCoeff lam σ : ℂ) := by
  rw [Representation.asAlgebraHom_eq_sum]
  simp only [youngSymmetrizer_complex_coeff]
  rfl

theorem isotypicEnd_mul_asAlgebraHom_youngSymmetrizer (μ lam : N.Partition) :
    isotypicEnd n μ * (permTensorAction ℂ n N).asAlgebraHom (lam.youngSymmetrizer ℂ) =
      if μ = lam then (permTensorAction ℂ n N).asAlgebraHom (lam.youngSymmetrizer ℂ) else 0 := by
  rw [asAlgebraHom_youngSymmetrizer, isotypicEnd, ← groupAct_groupConv]
  have h : groupConv (fun σ => (isotypicCoeff μ σ : ℂ)) (fun σ => (youngCoeff lam σ : ℂ)) =
      fun σ => ((if μ = lam then youngCoeff lam else 0) σ : ℂ) := by
    funext τ
    rw [← groupConv_isotypicCoeff_youngCoeff]
    exact (map_groupConv (Rat.castHom ℂ) _ _ τ).symm
  rw [h]
  split_ifs
  · rfl
  · simp only [Pi.zero_apply, Rat.cast_zero]
    exact groupAct_zero _

theorem isotypicEnd_mul_asAlgebraHom_comm (μ : N.Partition)
    (b : MonoidAlgebra ℂ (Equiv.Perm (Fin N))) :
    isotypicEnd n μ * (permTensorAction ℂ n N).asAlgebraHom b =
      (permTensorAction ℂ n N).asAlgebraHom b * isotypicEnd n μ := by
  rw [Representation.asAlgebraHom_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  exact groupAct_mul_comm _ (fun σ τ => by simp [isotypicCoeff_conj]) σ

/-- The isotypic projector of `μ` acts on the image of the left ideal `ℂ[S_N] c_λ` as `δ_{μλ}`. -/
theorem isotypicEnd_mul_asAlgebraHom_of_mem (μ lam : N.Partition)
    {a : MonoidAlgebra ℂ (Equiv.Perm (Fin N))} (ha : a ∈ Ideal.span {lam.youngSymmetrizer ℂ}) :
    isotypicEnd n μ * (permTensorAction ℂ n N).asAlgebraHom a =
      if μ = lam then (permTensorAction ℂ n N).asAlgebraHom a else 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul, ← mul_assoc, isotypicEnd_mul_asAlgebraHom_comm, mul_assoc,
    isotypicEnd_mul_asAlgebraHom_youngSymmetrizer]
  split_ifs <;> simp

variable (n) in
/-- The summand `ℂ[S_N] c_λ ⊗ 𝕊^λ(ℂⁿ)` of Tau Ceti's Schur–Weyl decomposition. -/
abbrev SchurWeylBlock (lam : N.Partition) : Type :=
  (Ideal.span {lam.youngSymmetrizer ℂ} : Ideal (MonoidAlgebra ℂ (Equiv.Perm (Fin N)))) ⊗[ℂ]
    (weylModuleOfShape ℂ n (YoungDiagram.ofPartition lam)).toSubmodule

variable (n N) in
/-- Tau Ceti's Schur–Weyl decomposition `⨁_μ ℂ[S_N] c_μ ⊗ 𝕊^μ(ℂⁿ) ≅ (ℂⁿ)^{⊗N}`
(`TauCeti.schurWeylEquiv`) as a linear map into the tensor power. -/
noncomputable def schurWeylMap :
    (⨁ μ : N.Partition, SchurWeylBlock n μ) →ₗ[ℂ] (⨂[ℂ] _ : Fin N, Fin n → ℂ) :=
  (schurWeylEquiv ℂ n N).toLinearEquiv.toLinearMap

theorem schurWeylMap_surjective : Function.Surjective (schurWeylMap n N) :=
  (schurWeylEquiv ℂ n N).toLinearEquiv.surjective

variable (n) in
/-- The summand of `λ` in Tau Ceti's Schur–Weyl decomposition, as a map into the tensor
power. -/
noncomputable def schurWeylSummand (lam : N.Partition) :
    SchurWeylBlock n lam →ₗ[ℂ] (⨂[ℂ] _ : Fin N, Fin n → ℂ) :=
  schurWeylMap n N ∘ₗ DirectSum.lof ℂ N.Partition _ lam

theorem isotypicEnd_comp_schurWeylSummand (μ lam : N.Partition) :
    isotypicEnd n μ ∘ₗ schurWeylSummand n lam =
      if μ = lam then schurWeylSummand n lam else 0 := by
  refine TensorProduct.ext' fun a w => ?_
  have h := congrArg (fun f : Module.End ℂ (⨂[ℂ] _ : Fin N, Fin n → ℂ) =>
    f (PiTensorProduct.reindex ℂ (fun _ => Fin n → ℂ)
      (finCongr (YoungDiagram.card_ofPartition lam)) w))
    (isotypicEnd_mul_asAlgebraHom_of_mem (n := n) μ lam a.2)
  simp only [mul_apply_eq_comp] at h
  have hsw : schurWeylSummand n lam (a ⊗ₜ w) = (permTensorAction ℂ n N).asAlgebraHom a
      (PiTensorProduct.reindex ℂ (fun _ => Fin n → ℂ)
        (finCongr (YoungDiagram.card_ofPartition lam)) w) :=
    schurWeylEquiv_lof_tmul ℂ n N lam a w
  rw [LinearMap.comp_apply, hsw, h]
  split_ifs
  · exact hsw.symm
  · rfl

theorem isotypicEnd_comp_schurWeylMap (lam : N.Partition) :
    isotypicEnd n lam ∘ₗ schurWeylMap n N =
      schurWeylSummand n lam ∘ₗ DirectSum.component ℂ N.Partition _ lam := by
  refine DirectSum.linearMap_ext ℂ fun ν => ?_
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
  have h := isotypicEnd_comp_schurWeylSummand (n := n) lam ν
  rw [schurWeylSummand] at h
  rw [h]
  split_ifs with hν
  · subst hν
    ext x
    simp [schurWeylSummand]
  · ext x
    simp [DirectSum.component.of, Ne.symm hν]

/-- **The isotypic projector cuts out the `λ` summand of Tau Ceti's Schur–Weyl decomposition**:
`range P_λ = ℂ[S_N] c_λ ⊗ 𝕊^λ(ℂⁿ)` inside `(ℂⁿ)^{⊗N}`. -/
theorem range_isotypicEnd (lam : N.Partition) :
    LinearMap.range (isotypicEnd n lam) = LinearMap.range (schurWeylSummand n lam) := by
  have hsurj : Function.Surjective (DirectSum.component ℂ N.Partition
      (fun μ : N.Partition => SchurWeylBlock n μ) lam) :=
    fun x => ⟨DirectSum.lof ℂ N.Partition _ lam x, DirectSum.component.lof_self _ _ x⟩
  rw [← LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr schurWeylMap_surjective),
    isotypicEnd_comp_schurWeylMap, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj)]

/-- **Bridge to the register model**: the range of the orthogonal projector `P_λ` on
`(Fin N → Fin n) → ℂ` is the coordinate image of the `λ` summand of Tau Ceti's Schur–Weyl
decomposition. In particular the summands of `TauCeti.schurWeylEquiv` are mutually orthogonal
for the Hilbert inner product (`dotProduct_isotypicProj_of_ne`). -/
theorem range_isotypicProj_eq_map_schurWeylSummand (lam : N.Partition) :
    LinearMap.range (isotypicProj (Fin n) lam).mulVecLin =
      (LinearMap.range (schurWeylSummand n lam)).map (tensorPowerCoord n N).toLinearMap := by
  rw [← range_isotypicEnd, ← LinearMap.range_comp]
  have h : (isotypicProj (Fin n) lam).mulVecLin =
      ((tensorPowerCoord n N).toLinearMap ∘ₗ isotypicEnd n lam) ∘ₗ
        (tensorPowerCoord n N).symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, tensorPowerCoord_isotypicEnd, LinearEquiv.apply_symm_apply,
      Matrix.mulVecLin_apply]
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

end NLQC.RepTheory
