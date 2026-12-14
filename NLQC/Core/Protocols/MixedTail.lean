module

public import NLQC.Core.Protocols.SchmidtTail
public import NLQC.Core.Models.ClassicalCommunication.FiniteMixed

@[expose] public section

/-!
# Mixed resources: entanglement of formation

* `mixedDensity m = ∑ₖ wₖ |ηₖ⟩⟨ηₖ|` for a finite pure decomposition
  `m : MixedResource` (`NLQC`), `averageEntropy m = ∑ₖ wₖ S(ηₖ)`, and
  `entanglementOfFormation ρ`, the infimum of `averageEntropy` over all finite
  pure decompositions of `ρ` .
* `operationalChannel_withResource_eq`, `mixedOperationalChannel_eq`: for fixed
  local maps, the channel is `densityChannel P ρ`, a function of the resource
  density only; so two decompositions of the same density give the same
  channel (`mixedOperationalChannel_congr`).
* `averageEntropy_ge_of_tail`: with the mixed channel's Choi infidelity `δ`,
  every decomposition has average entropy `≥ K (1 − c(W) √δ) − 2` (`2^K ≤ s`):
  the score is linear, each component obeys `entropy_ge_of_tail`, and
  `∑ wₖ √δₖ ≤ √δ` (Cauchy–Schwarz).
* `entanglementOfFormation_ge_of_tail`: mixed-resource LOSCC lower bound in the
  simple entropy form of `NLQC.Math.TailEntropy`:
  `E_F(ρ) ≥ K (1 − c(W) √δ) − 2`.
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Kronecker

section Density

variable {ρA ρB : Type*} [Fintype ρA] [Fintype ρB] {n : ℕ}

/-- The density matrix `∑ₖ wₖ |ηₖ⟩⟨ηₖ|` of a finite pure decomposition. -/
noncomputable def mixedDensity (m : MixedResource ρA ρB n) : Matrix (ρA × ρB) (ρA × ρB) ℂ :=
  ∑ k, (m.weight k : ℂ) • vecMulVec (m.component k) (star (m.component k))

end Density

section Formation

variable {ρA ρB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA]

/-- The average entanglement entropy (bits) of a finite pure decomposition. -/
noncomputable def averageEntropy {n : ℕ} (m : MixedResource ρA ρB n) : ℝ :=
  ∑ k, m.weight k * resourceEntropy (m.component k)

/-- **Entanglement of formation** [note, `eq:ef`]: the infimum of the average
entropy over all finite pure decompositions of `ρ`. -/
noncomputable def entanglementOfFormation (ρ : Matrix (ρA × ρB) (ρA × ρB) ℂ) : ℝ :=
  sInf {E | ∃ (n : ℕ) (m : MixedResource ρA ρB n), mixedDensity m = ρ ∧ E = averageEntropy m}

theorem resourceEntropy_nonneg {η : ρA × ρB → ℂ} (hη : IsUnitVector η) :
    0 ≤ resourceEntropy η := by
  unfold resourceEntropy
  apply div_nonneg _ (Real.log_nonneg one_le_two)
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (schmidtWeights_nonneg _ i) ?_
  rw [← sum_schmidtWeights_resourceMatrix hη]
  exact Finset.single_le_sum (fun j _ => schmidtWeights_nonneg _ j) (Finset.mem_univ i)

theorem averageEntropy_nonneg {n : ℕ} (m : MixedResource ρA ρB n) : 0 ≤ averageEntropy m :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (m.weight_nonneg k) (resourceEntropy_nonneg (m.component_unit k))

/-- A lower bound for every decomposition is a lower bound for `E_F`. -/
theorem le_entanglementOfFormation {ρ : Matrix (ρA × ρB) (ρA × ρB) ℂ} {b : ℝ}
    (hne : ∃ (n : ℕ) (m : MixedResource ρA ρB n), mixedDensity m = ρ)
    (h : ∀ (n : ℕ) (m : MixedResource ρA ρB n), mixedDensity m = ρ → b ≤ averageEntropy m) :
    b ≤ entanglementOfFormation ρ := by
  obtain ⟨n, m, hm⟩ := hne
  refine le_csInf ⟨_, n, m, hm, rfl⟩ ?_
  rintro E ⟨n', m', hm', rfl⟩
  exact h n' m' hm'

/-- `E_F` is at most the average entropy of any decomposition. -/
theorem entanglementOfFormation_le {n : ℕ} (m : MixedResource ρA ρB n) :
    entanglementOfFormation (mixedDensity m) ≤ averageEntropy m :=
  csInf_le ⟨0, by rintro E ⟨n', m', -, rfl⟩; exact averageEntropy_nonneg m'⟩ ⟨n, m, rfl, rfl⟩

end Formation

section Channel

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
  [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]

/-- `J_η` as a linear map of the resource vector. -/
def insertResourceL (ιA ιB : Type*) [DecidableEq ιA] [DecidableEq ιB] :
    (ρA × ρB → ℂ) →ₗ[ℂ] Matrix ((ιA × ρA) × (ιB × ρB)) (ιA × ιB) ℂ where
  toFun := insertResource ιA ιB
  map_add' := insertResource_add
  map_smul' := insertResource_smul

omit [Fintype ιA'] [Fintype ιB'] [Fintype εA] [Fintype εB] in
/-- The global isometry is linear in the resource vector. -/
theorem globalIsometry_eq_sum_single (γ : ρA × ρB → ℂ)
    (VA : Matrix (κA × μA) (ιA × ρA) ℂ) (VB : Matrix (κB × μB) (ιB × ρB) ℂ)
    (DA : Matrix (ιA' × εA) (κA × μB) ℂ) (DB : Matrix (ιB' × εB) (κB × μA) ℂ) :
    globalIsometry γ VA VB DA DB =
      ∑ r, γ r • globalIsometry (Pi.single r 1) VA VB DA DB := by
  classical
  have hγ : γ = ∑ r, γ r • (Pi.single r 1 : ρA × ρB → ℂ) := by
    ext r'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hγ]
  change decoder DA DB * (exchangeMatrix κA μA κB μB * ((VA ⊗ₖ VB) *
    insertResourceL ιA ιB (∑ r, γ r • (Pi.single r 1 : ρA × ρB → ℂ)))) = _
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul]
  rfl

omit [Fintype ιA'] [Fintype ιB'] [DecidableEq ιA] [DecidableEq ιB] in
/-- `channelOf` of a linear combination is bilinear in the coefficients. -/
theorem channelOf_sum_smul {R : Type*} [Fintype R] (B : R → Matrix ((ιA' × ιB') × (εA × εB))
    (ιA × ιB) ℂ) (γ : R → ℂ) (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    channelOf (∑ r, γ r • B r) X =
      ∑ r, ∑ r', (γ r * star (γ r')) • ptraceB (ιA' × ιB') (εA × εB) (B r * X * (B r')ᴴ) := by
  rw [channelOf_apply]
  simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  rw [mul_comm]

variable (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA' ιB' εA εB)

/-- The branch amplitude with the resource replaced by the basis vector `r`. -/
noncomputable def basisBranch (x : σA) (y : σB) (e : ηA) (f : ηB) (r : ρA × ρB) :
    Matrix ((ιA' × ιB') × (εA × εB)) (ιA × ιB) ℂ :=
  (globalIsometry (Pi.single r 1) (P.instrumentA.operator x e) (P.instrumentB.operator y f)
    (P.decA x y) (P.decB x y)).submatrix (outputRegroup ιA' ιB' εA εB) id

/-- The channel of the local maps of `P` applied to a resource density `ρ`. -/
noncomputable def densityChannel (ρ : Matrix (ρA × ρB) (ρA × ρB) ℂ)
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix (ιA' × ιB') (ιA' × ιB') ℂ :=
  ∑ x, ∑ y, ∑ e, ∑ f, ∑ r, ∑ r', ρ r r' •
    ptraceB (ιA' × ιB') (εA × εB) (basisBranch P x y e f r * X * (basisBranch P x y e f r')ᴴ)

/-- With a pure resource `γ`, the channel is `densityChannel` of `|γ⟩⟨γ|`. -/
theorem operationalChannel_withResource_eq (γ : ρA × ρB → ℂ) (hγ : IsUnitVector γ)
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (P.withResource γ hγ).operationalChannel X =
      densityChannel P (vecMulVec γ (star γ)) X := by
  simp only [FiniteClassicalProtocol.operationalChannel, LinearMap.sum_apply, densityChannel]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  have hsub : (FiniteClassicalProtocol.branchAmplitude (P.withResource γ hγ) x y e f).submatrix
      (outputRegroup ιA' ιB' εA εB) id = ∑ r, γ r • basisBranch P x y e f r := by
    rw [FiniteClassicalProtocol.branchAmplitude, globalIsometry_eq_sum_single]
    ext p i
    simp [basisBranch, Matrix.sum_apply, FiniteClassicalProtocol.withResource]
  rw [hsub, channelOf_sum_smul]
  simp [vecMulVec_apply]

/-- The mixed channel is `densityChannel` of the mixture's density. -/
theorem mixedOperationalChannel_eq {n : ℕ} (m : MixedResource ρA ρB n)
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    P.mixedOperationalChannel m X = densityChannel P (mixedDensity m) X := by
  simp only [FiniteClassicalProtocol.mixedOperationalChannel, LinearMap.sum_apply,
    LinearMap.smul_apply, FiniteClassicalProtocol.componentProtocol,
    operationalChannel_withResource_eq]
  simp only [densityChannel, mixedDensity, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum,
    smul_smul, Finset.sum_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

/-- Two decompositions of the same density give the same channel. -/
theorem mixedOperationalChannel_congr {n n' : ℕ} {m : MixedResource ρA ρB n}
    {m' : MixedResource ρA ρB n'} (h : mixedDensity m = mixedDensity m') :
    P.mixedOperationalChannel m = P.mixedOperationalChannel m' := by
  ext X : 1
  rw [mixedOperationalChannel_eq, mixedOperationalChannel_eq, h]

end Channel

section Tail

variable {ι ρA ρB κA κB σA σB ηA ηB εA εB : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB]
  [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
  [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol (Fin 2) ι ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2) ι εA εB)
  (z : ι → ℂ)

/-- **Mixed resources.** Every decomposition of the resource has average
entropy at least `K (1 − c(W) √δ) − 2`, with `δ` the Choi infidelity of the
mixed channel and `2^K ≤ s`. -/
theorem averageEntropy_ge_of_tail [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1)
    (hinj : Function.Injective z) {K : ℕ} (hK : (2 : ℝ) ^ K ≤ Fintype.card ι) {n : ℕ}
    (m : MixedResource ρA ρB n) :
    K * (1 - tailConstant z *
        Real.sqrt (choiInfidelity (binaryControlledDiag z) (P.mixedOperationalChannel m))) - 2 ≤
      averageEntropy m := by
  set U := binaryControlledDiag z
  set δ : Fin n → ℝ := fun k => choiInfidelity U (P.componentProtocol m k).operationalChannel
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => by
    simp only [δ, choiInfidelity]
    linarith [scoreU_le_one_of_protocol (P.componentProtocol m k) z hz]
  have hmix : choiInfidelity U (P.mixedOperationalChannel m) = ∑ k, m.weight k * δ k := by
    simp only [choiInfidelity, FiniteClassicalProtocol.mixedOperationalChannel, δ, mul_sub,
      Finset.sum_sub_distrib, mul_one, m.weight_sum]
    rw [scoreU_sum_smul]
  have hcomp : ∀ k, K * (1 - tailConstant z * Real.sqrt (δ k)) - 2 ≤
      resourceEntropy (m.component k) := fun k =>
    entropy_ge_of_tail (P.componentProtocol m k) z hz hinj hK
  have hjensen : ∑ k, m.weight k * Real.sqrt (δ k) ≤
      Real.sqrt (choiInfidelity U (P.mixedOperationalChannel m)) := by
    rw [hmix]
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => Real.sqrt (m.weight k))
      (fun k => Real.sqrt (m.weight k) * Real.sqrt (δ k))
    have e1 : ∀ k, Real.sqrt (m.weight k) * (Real.sqrt (m.weight k) * Real.sqrt (δ k)) =
        m.weight k * Real.sqrt (δ k) := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (m.weight_nonneg k)]
    have e2 : ∀ k, Real.sqrt (m.weight k) ^ 2 = m.weight k := fun k =>
      Real.sq_sqrt (m.weight_nonneg k)
    have e3 : ∀ k, (Real.sqrt (m.weight k) * Real.sqrt (δ k)) ^ 2 = m.weight k * δ k := fun k => by
      rw [mul_pow, e2, Real.sq_sqrt (hδ0 k)]
    simp only [e1, e2, e3, m.weight_sum, Real.sqrt_one, one_mul] at h
    exact h
  have hc : 0 ≤ tailConstant z := le_trans (by norm_num) (two_le_tailConstant z)
  calc K * (1 - tailConstant z * Real.sqrt (choiInfidelity U (P.mixedOperationalChannel m))) - 2
      ≤ K * (1 - tailConstant z * ∑ k, m.weight k * Real.sqrt (δ k)) - 2 := by
        have := mul_le_mul_of_nonneg_left hjensen hc
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        nlinarith
    _ = ∑ k, m.weight k * (K * (1 - tailConstant z * Real.sqrt (δ k)) - 2) := by
        have h1 : ∑ k, m.weight k * (K * (1 - tailConstant z * Real.sqrt (δ k)) - 2) =
            K * (∑ k, m.weight k) - K * tailConstant z * (∑ k, m.weight k * Real.sqrt (δ k)) -
              2 * ∑ k, m.weight k := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [h1, m.weight_sum]
        ring
    _ ≤ averageEntropy m :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcomp k) (m.weight_nonneg k)

/-- **[note, `thm:general`] for LOSCC**, in the simple entropy form: if an
LOSCC protocol with resource density `ρ` implements `C(W)` with Choi infidelity
`δ`, then `E_F(ρ) ≥ K (1 − c(W) √δ) − 2` for every `K` with `2^K ≤ s`. -/
theorem entanglementOfFormation_ge_of_tail [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1)
    (hinj : Function.Injective z) {K : ℕ} (hK : (2 : ℝ) ^ K ≤ Fintype.card ι) {n : ℕ}
    (m : MixedResource ρA ρB n) :
    K * (1 - tailConstant z *
        Real.sqrt (choiInfidelity (binaryControlledDiag z) (P.mixedOperationalChannel m))) - 2 ≤
      entanglementOfFormation (mixedDensity m) := by
  refine le_entanglementOfFormation ⟨n, m, rfl⟩ fun n' m' hm' => ?_
  rw [mixedOperationalChannel_congr P hm'.symm]
  exact averageEntropy_ge_of_tail P z hz hinj hK m'

end Tail

end NLQC.Core
