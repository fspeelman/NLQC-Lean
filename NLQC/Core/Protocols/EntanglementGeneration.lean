module

public import NLQC.Math.RankOverlap
public import NLQC.Core.Protocols.ProtocolSlices
public import NLQC.Core.Models.ClassicalCommunication.FiniteMixed
public import NLQC.Core.Models.Metrics
public import NLQC.Math.LinearAlgebra.TraceDistance

@[expose] public section

/-!
# Entanglement generation on a product input: rank floors for LOSCC
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker ComplexOrder

section FixedInput

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem kronecker_one_unit {n : Type*} (Y : Matrix n n ℂ) :
    Y ⊗ₖ (1 : Matrix Unit Unit ℂ) = Y.submatrix (Equiv.prodPUnit n) (Equiv.prodPUnit n) := by
  ext p q
  simp [kroneckerMap_apply]

/-- A fixed input is a diamond-norm test without ancilla:
`‖Φ X‖₁ ≤ ‖Φ‖_⋄ ‖X‖₁`. -/
theorem traceNorm_apply_le_diamondNorm_mul (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix ι ι ℂ) : traceNorm (Φ X) ≤ diamondNorm Φ * traceNorm X := by
  have h := traceNorm_amplify_le_diamondNorm_mul Φ (X ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rwa [amplify_kronecker, kronecker_one_unit, kronecker_one_unit, traceNorm_submatrix_equiv,
    traceNorm_submatrix_equiv] at h

omit [DecidableEq ι] in
/-- `star ψ ⬝ᵥ ψ = 1` for a unit vector. -/
theorem star_dotProduct_self_of_isUnitVector {ψ : ι → ℂ} (hψ : IsUnitVector ψ) :
    star ψ ⬝ᵥ ψ = 1 := by
  rw [dotProduct_comm]
  exact (isUnitVector_iff_sum ψ).mp hψ

/-- **Pure-state fidelity from normalized diamond error.** If `Φ` preserves the
trace of `|ψ⟩⟨ψ|` for a unit vector `ψ` and `U` is an isometry, the output has
overlap at least `1 − diamondError Φ (Ad U)` with the ideal output `φ = U ψ`:
`1 − ε ≤ Re Tr(|φ⟩⟨φ| Φ(|ψ⟩⟨ψ|))`. The trace-zero projection test gives the
factor one half of the trace norm, matching the normalization of `diamondError`. -/
theorem one_sub_diamondError_le_re_overlap {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {U : Matrix κ ι ℂ} (hU : IsIsometry U) {ψ : ι → ℂ} (hψ : IsUnitVector ψ)
    (hΦ : (Φ (vecMulVec ψ (star ψ))).trace = 1) :
    1 - diamondError Φ (adConj U) ≤
      (vecMulVec (U *ᵥ ψ) (star (U *ᵥ ψ)) * Φ (vecMulVec ψ (star ψ))).trace.re := by
  set ρ := vecMulVec ψ (star ψ)
  set φ := U *ᵥ ψ
  have hψ1 := star_dotProduct_self_of_isUnitVector hψ
  have hφ1 : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    rw [hU.conjTranspose_mul_self, one_mulVec, hψ1]
  have hP : (vecMulVec φ (star φ)).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_vecMulVec, star_star]
  have hPP : vecMulVec φ (star φ) * vecMulVec φ (star φ) = vecMulVec φ (star φ) := by
    rw [vecMulVec_mul_vecMulVec, hφ1, one_smul]
  have htrP : (vecMulVec φ (star φ)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hφ1]
  have hadj : adConj U ρ = vecMulVec φ (star φ) := by
    rw [adConj_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  have htrA : (adConj U ρ - Φ ρ).trace = 0 := by
    rw [trace_sub, hadj, htrP, hΦ, sub_self]
  have h1 := re_trace_projection_mul_le_half_traceNorm hP hPP htrA
  rw [Matrix.mul_sub, hadj, hPP, trace_sub, htrP, Complex.sub_re, Complex.one_re] at h1
  have h2 : traceNorm (adConj U ρ - Φ ρ) ≤ diamondNorm (adConj U - Φ) * traceNorm ρ :=
    traceNorm_apply_le_diamondNorm_mul (adConj U - Φ) ρ
  have hρ : traceNorm ρ = 1 := by
    rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star ψ), trace_vecMulVec,
      dotProduct_comm, hψ1, Complex.one_re]
  have hd : diamondError Φ (adConj U) = diamondNorm (adConj U - Φ) / 2 := by
    rw [diamondError_symm]; rfl
  rw [hρ, mul_one, hadj] at h2
  rw [hd]
  linarith

omit [DecidableEq ι] [DecidableEq κ] in
/-- The output overlap of a rank-one positive matrix:
`Tr(|φ⟩⟨φ| |w⟩⟨w|) = |⟨φ, w⟩|²`. -/
theorem trace_vecMulVec_mul_vecMulVec_self (φ w : κ → ℂ) :
    (vecMulVec φ (star φ) * vecMulVec w (star w)).trace = ((‖star φ ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_star,
    dotProduct_comm w, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [DecidableEq κ] in
/-- An isometric channel preserves the trace. -/
theorem trace_channelOf_of_isIsometry {ε : Type*} [Fintype ε] {F : Matrix (κ × ε) ι ℂ}
    (hF : IsIsometry F) (X : Matrix ι ι ℂ) : (channelOf F X).trace = X.trace := by
  rw [channelOf_apply, trace_ptraceB, trace_mul_cycle, hF.conjTranspose_mul_self, Matrix.one_mul]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The channel of `F` on a pure input `|ψ⟩⟨ψ|` is the sum over environment
labels `e` of the rank-one outputs `|w_e⟩⟨w_e|`, `w_e(k) = (F ψ)(k, e)`. -/
theorem channelOf_vecMulVec_self {ε : Type*} [Fintype ε] (F : Matrix (κ × ε) ι ℂ) (ψ : ι → ℂ) :
    channelOf F (vecMulVec ψ (star ψ)) =
      ∑ e, vecMulVec (fun k => (F *ᵥ ψ) (k, e)) (star fun k => (F *ᵥ ψ) (k, e)) := by
  rw [channelOf_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  ext k k'
  simp [ptraceB_apply, Matrix.sum_apply, vecMulVec_apply]

end FixedInput

section Product

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype ιA'] [Fintype ιB']
  [Fintype εA] [Fintype εB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB]
  (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA' ιB' εA εB)

/-- The output amplitude of branch `(x, y, e, f)` on the product input `u ⊗ v`,
as a matrix across the laboratory cut (with the decoder environments):
`D_A (α_u R β_vᵀ) D_Bᵀ`, where `α_u = ∑ₐ uₐ α_{x,e,a}` and
`β_v = ∑_b v_b β_{y,f,b}` are the Kraus operators applied to the input and
`R = resourceMatrix P.resource`. -/
def productBranch (u : ιA → ℂ) (v : ιB → ℂ) (x : σA) (y : σB) (e : ηA) (f : ηB) :
    Matrix (ιA' × εA) (ιB' × εB) ℂ :=
  P.decA x y * ((∑ a, u a • instrSliceA P x e a) * resourceMatrix P.resource *
    (∑ b, v b • instrSliceB P y f b)ᵀ) * (P.decB x y)ᵀ

/-- **Local maps do not increase Schmidt rank.** Every branch output on a
product input has rank at most the Schmidt rank of the resource. -/
theorem rank_productBranch_le (u : ιA → ℂ) (v : ιB → ℂ) (x : σA) (y : σB) (e : ηA) (f : ηB) :
    (productBranch P u v x y e f).rank ≤ schmidtRank P.resource :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

/-- A branch amplitude applied to the product input `u ⊗ v` is `productBranch`. -/
theorem branchAmplitude_mulVec_product (u : ιA → ℂ) (v : ιB → ℂ) (x : σA) (y : σB) (e : ηA)
    (f : ηB) (p : ιA' × εA) (q : ιB' × εB) :
    (P.branchAmplitude x y e f *ᵥ fun ab : ιA × ιB => u ab.1 * v ab.2) (p, q) =
      productBranch P u v x y e f p q := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, branchAmplitude_eq_instrSlices]
  simp only [productBranch, Matrix.sum_mul, Matrix.mul_sum, transpose_sum, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The output slice of branch `(x, y, e, f)` in decoder environment `(c, d)`,
a matrix across the laboratory cut. -/
def productSlice (u : ιA → ℂ) (v : ιB → ℂ) (x : σA) (y : σB) (e : ηA) (f : ηB)
    (cd : εA × εB) : Matrix ιA' ιB' ℂ :=
  (productBranch P u v x y e f).submatrix (fun i => (i, cd.1)) (fun j => (j, cd.2))

/-- Every output slice on a product input has rank at most the Schmidt rank of
the resource. -/
theorem rank_productSlice_le (u : ιA → ℂ) (v : ιB → ℂ) (x : σA) (y : σB) (e : ηA) (f : ηB)
    (cd : εA × εB) : (productSlice P u v x y e f cd).rank ≤ schmidtRank P.resource :=
  (rank_submatrix_le _ _ _).trans (rank_productBranch_le P u v x y e f)

variable [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq ιA']
  [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]

/-- The operational channel of a finite LOSCC protocol preserves the trace. -/
theorem trace_operationalChannel (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (P.operationalChannel X).trace = X.trace := by
  rw [← P.coherentProtocol_operationalChannel]
  exact trace_channelOf_of_isIsometry
    (P.coherentProtocol.isIsometry_globalIsometry.submatrix_equiv
      (outputRegroup _ _ _ _) (Equiv.refl _)) X

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq ιA']
  [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB] in
/-- **The output on a product input, branch by branch.** With `ψ = u ⊗ v`, the
output is the sum of the rank-one outputs `|W⟩⟨W|` of the slices `W`
(`productSlice`) over all outcome pairs, private Kraus labels and decoder
environments. -/
theorem operationalChannel_productInput (u : ιA → ℂ) (v : ιB → ℂ) :
    P.operationalChannel (vecMulVec (fun ab : ιA × ιB => u ab.1 * v ab.2)
      (star fun ab : ιA × ιB => u ab.1 * v ab.2)) =
      ∑ x, ∑ y, ∑ e, ∑ f, ∑ cd,
        vecMulVec (fun p : ιA' × ιB' => productSlice P u v x y e f cd p.1 p.2)
          (star fun p : ιA' × ιB' => productSlice P u v x y e f cd p.1 p.2) := by
  simp only [FiniteClassicalProtocol.operationalChannel, LinearMap.sum_apply,
    channelOf_vecMulVec_self]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun cd _ => ?_
  have hw : (fun k : ιA' × ιB' => ((P.branchAmplitude x y e f).submatrix
      (outputRegroup ιA' ιB' εA εB) id *ᵥ fun ab : ιA × ιB => u ab.1 * v ab.2) (k, cd)) =
      fun p : ιA' × ιB' => productSlice P u v x y e f cd p.1 p.2 := by
    funext k
    change _ = productBranch P u v x y e f (k.1, cd.1) (k.2, cd.2)
    rw [← branchAmplitude_mulVec_product]
    rfl
  rw [hw]

end Product

section Overlap

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
/-- The product of unit vectors is a unit vector. -/
theorem isUnitVector_prod {u : α → ℂ} {v : β → ℂ} (hu : IsUnitVector u) (hv : IsUnitVector v) :
    IsUnitVector fun ab : α × β => u ab.1 * v ab.2 := by
  unfold IsUnitVector at *
  rw [Fintype.sum_prod_type]
  simp_rw [Complex.normSq_mul, ← Finset.mul_sum, hv, mul_one, hu]

omit [DecidableEq β] in
/-- `Tr |w⟩⟨w| = Σᵢⱼ |Wᵢⱼ|²` for the vectorization `w` of `W`. -/
theorem re_trace_vecMulVec_self (W : Matrix α β ℂ) :
    (vecMulVec (fun p : α × β => W p.1 p.2) (star fun p : α × β => W p.1 p.2)).trace.re =
      ∑ i, ∑ j, ‖W i j‖ ^ 2 := by
  rw [trace_vecMulVec]
  have h := sum_mul_star_eq_normSq (fun p : α × β => W p.1 p.2)
  simp only [dotProduct, Pi.star_apply] at h ⊢
  rw [h, Complex.ofReal_re, Fintype.sum_prod_type]
  simp only [Complex.normSq_eq_norm_sq]

omit [DecidableEq β] in
/-- `⟨φ, w⟩ = Tr(Ψ† W)` for the vectorizations `φ`, `w` of `Ψ`, `W`. -/
theorem star_dotProduct_vec_eq_trace (Ψ W : Matrix α β ℂ) :
    (star fun p : α × β => Ψ p.1 p.2) ⬝ᵥ (fun p : α × β => W p.1 p.2) = (Ψᴴ * W).trace := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, trace, diag, Matrix.mul_apply,
    conjTranspose_apply]
  exact Finset.sum_comm

/-- **One unnormalized branch.** If `Ψ† Ψ = c 1` and `W` has rank at most `r`,
the overlap `Tr(|ψ⟩⟨ψ| |w⟩⟨w|) = |⟨Ψ, W⟩|²` is at most `c r Tr |w⟩⟨w|`
(`NLQC.Math.norm_trace_conjTranspose_mul_sq_le_of_flat`). -/
theorem re_trace_mul_vecMulVec_le_of_flat {Ψ : Matrix α β ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hΨ : Ψᴴ * Ψ = (c : ℂ) • 1) {W : Matrix α β ℂ} {r : ℕ} (hr : W.rank ≤ r) :
    (vecMulVec (fun p : α × β => Ψ p.1 p.2) (star fun p : α × β => Ψ p.1 p.2) *
        vecMulVec (fun p : α × β => W p.1 p.2) (star fun p : α × β => W p.1 p.2)).trace.re ≤
      c * r * (vecMulVec (fun p : α × β => W p.1 p.2)
        (star fun p : α × β => W p.1 p.2)).trace.re := by
  rw [trace_vecMulVec_mul_vecMulVec_self, Complex.ofReal_re, star_dotProduct_vec_eq_trace,
    re_trace_vecMulVec_self]
  exact NLQC.Math.norm_trace_conjTranspose_mul_sq_le_of_flat_of_rank_le hc hΨ hr

end Overlap

section Transfer

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype ιA'] [Fintype ιB']
  [Fintype εA] [Fintype εB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA]
  [DecidableEq ηB] [DecidableEq ιA'] [DecidableEq ιB'] [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA' ιB' εA εB)

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq ιA']
  [DecidableEq εA] [DecidableEq εB] in
/-- **LOSCC cannot create Schmidt rank, overlap form.** On a product input
`ψ = u ⊗ v`, the output of an LOSCC protocol has overlap at most
`c · schmidtRank` (times its trace) with every target `φ` whose coefficient
matrix `Ψ` satisfies `Ψ† Ψ = c 1`; outcomes, private Kraus labels and decoder
environments are arbitrary finite types. -/
theorem re_overlap_operationalChannel_productInput_le (u : ιA → ℂ) (v : ιB → ℂ)
    {Ψ : Matrix ιA' ιB' ℂ} {c : ℝ} (hc : 0 ≤ c) (hΨ : Ψᴴ * Ψ = (c : ℂ) • 1) :
    (vecMulVec (fun p : ιA' × ιB' => Ψ p.1 p.2) (star fun p : ιA' × ιB' => Ψ p.1 p.2) *
        P.operationalChannel (vecMulVec (fun ab : ιA × ιB => u ab.1 * v ab.2)
          (star fun ab : ιA × ιB => u ab.1 * v ab.2))).trace.re ≤
      c * schmidtRank P.resource *
        (P.operationalChannel (vecMulVec (fun ab : ιA × ιB => u ab.1 * v ab.2)
          (star fun ab : ιA × ιB => u ab.1 * v ab.2))).trace.re := by
  rw [operationalChannel_productInput]
  simp only [trace_sum, Complex.re_sum, Finset.mul_sum]
  gcongr with x _ y _ e _ f _ cd _
  exact re_trace_mul_vecMulVec_le_of_flat hc hΨ (rank_productSlice_le P u v x y e f cd)

/-- **Rank floor from entanglement generation (pure resource).** Let `U` be an
isometry that maps the product unit input `u ⊗ v` to a target with coefficient
matrix `Ψ`, `Ψ† Ψ = c 1`. Every LOSCC protocol with normalized diamond error at
most `ε` from `Ad U` has `1 − ε ≤ c · schmidtRank P.resource`. -/
theorem one_sub_le_mul_schmidtRank_of_productInput {U : Matrix (ιA' × ιB') (ιA × ιB) ℂ}
    (hU : IsIsometry U) {u : ιA → ℂ} {v : ιB → ℂ} (hu : IsUnitVector u) (hv : IsUnitVector v)
    {Ψ : Matrix ιA' ιB' ℂ} (hUΨ : ∀ i j, (U *ᵥ fun ab : ιA × ιB => u ab.1 * v ab.2) (i, j) = Ψ i j)
    {c : ℝ} (hc : 0 ≤ c) (hΨ : Ψᴴ * Ψ = (c : ℂ) • 1) {ε : ℝ}
    (hε : diamondError P.operationalChannel (adConj U) ≤ ε) :
    1 - ε ≤ c * schmidtRank P.resource := by
  have hψ := isUnitVector_prod hu hv
  have htr : (P.operationalChannel (vecMulVec (fun ab : ιA × ιB => u ab.1 * v ab.2)
      (star fun ab : ιA × ιB => u ab.1 * v ab.2))).trace = 1 := by
    rw [trace_operationalChannel, trace_vecMulVec, dotProduct_comm,
      star_dotProduct_self_of_isUnitVector hψ]
  have hφ : (U *ᵥ fun ab : ιA × ιB => u ab.1 * v ab.2) = fun p : ιA' × ιB' => Ψ p.1 p.2 :=
    funext fun p => hUΨ p.1 p.2
  have h1 := one_sub_diamondError_le_re_overlap hU hψ htr
  have h2 := re_overlap_operationalChannel_productInput_le P u v hc hΨ
  rw [hφ] at h1
  rw [htr, Complex.one_re, mul_one] at h2
  linarith

/-- **Rank floor from entanglement generation (mixed resource).** With the
common local maps of `P` and a finite pure decomposition `m` of the mixed
resource whose components have Schmidt rank at most `R`, normalized diamond
error at most `ε` gives `1 − ε ≤ c R`. Only the average output overlap is
controlled: each component obeys the pure overlap bound
(`re_overlap_operationalChannel_productInput_le`), and the bound is averaged.
Since the mixed channel depends only on the density
(`mixedOperationalChannel_congr`), `R` may be the Schmidt number of the
mixed resource. -/
theorem one_sub_le_mul_of_productInput_mixed {U : Matrix (ιA' × ιB') (ιA × ιB) ℂ}
    (hU : IsIsometry U) {u : ιA → ℂ} {v : ιB → ℂ} (hu : IsUnitVector u) (hv : IsUnitVector v)
    {Ψ : Matrix ιA' ιB' ℂ} (hUΨ : ∀ i j, (U *ᵥ fun ab : ιA × ιB => u ab.1 * v ab.2) (i, j) = Ψ i j)
    {c : ℝ} (hc : 0 ≤ c) (hΨ : Ψᴴ * Ψ = (c : ℂ) • 1) {n : ℕ} (m : MixedResource ρA ρB n)
    {R : ℕ} (hR : m.schmidtNumberLE R) {ε : ℝ}
    (hε : diamondError (P.mixedOperationalChannel m) (adConj U) ≤ ε) :
    1 - ε ≤ c * R := by
  have hψ := isUnitVector_prod hu hv
  set ρ := vecMulVec (fun ab : ιA × ιB => u ab.1 * v ab.2)
    (star fun ab : ιA × ιB => u ab.1 * v ab.2)
  set Pφ := vecMulVec (fun p : ιA' × ιB' => Ψ p.1 p.2) (star fun p : ιA' × ιB' => Ψ p.1 p.2)
  have hρ : ρ.trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, star_dotProduct_self_of_isUnitVector hψ]
  have hmix : P.mixedOperationalChannel m ρ =
      ∑ k, (m.weight k : ℂ) • (P.componentProtocol m k).operationalChannel ρ := by
    simp only [FiniteClassicalProtocol.mixedOperationalChannel, LinearMap.sum_apply,
      LinearMap.smul_apply]
  have hcomp (k : Fin n) : ((P.componentProtocol m k).operationalChannel ρ).trace = 1 := by
    rw [trace_operationalChannel, hρ]
  have htr : (P.mixedOperationalChannel m ρ).trace = 1 := by
    rw [hmix, trace_sum]
    simp only [trace_smul, hcomp, smul_eq_mul, mul_one]
    exact_mod_cast m.weight_sum
  have hφ : (U *ᵥ fun ab : ιA × ιB => u ab.1 * v ab.2) = fun p : ιA' × ιB' => Ψ p.1 p.2 :=
    funext fun p => hUΨ p.1 p.2
  have h1 := one_sub_diamondError_le_re_overlap hU hψ htr
  rw [hφ] at h1
  -- each component's overlap is at most `c R`
  have hk (k : Fin n) : (Pφ * (P.componentProtocol m k).operationalChannel ρ).trace.re ≤ c * R := by
    have h := re_overlap_operationalChannel_productInput_le (P.componentProtocol m k) u v hc hΨ
    rw [hcomp k, Complex.one_re, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
    exact_mod_cast hR k
  have h2 : (Pφ * P.mixedOperationalChannel m ρ).trace.re ≤ c * R := by
    rw [hmix, Matrix.mul_sum, trace_sum, Complex.re_sum]
    calc ∑ k, (Pφ * ((m.weight k : ℂ) • (P.componentProtocol m k).operationalChannel ρ)).trace.re
        = ∑ k, m.weight k * (Pφ * (P.componentProtocol m k).operationalChannel ρ).trace.re := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ ≤ ∑ k, m.weight k * (c * R) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (m.weight_nonneg k)
      _ = c * R := by rw [← Finset.sum_mul, m.weight_sum, one_mul]
  linarith

end Transfer

end NLQC.Core
