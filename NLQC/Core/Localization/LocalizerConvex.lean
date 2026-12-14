module

public import NLQC.Core.Localization.NiceBellLocalization

@[expose] public section

/-!
# Mixed-resource localizers of rank-one PVMs decompose into pure ones
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Rigidity of a POVM with vanishing wrong-label probabilities -/

section Rigidity

variable {ι Z T : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z] [Fintype T]

omit [DecidableEq ι] in
/-- The Born probability of a pure input: `Tr(A |v⟩⟨v|) = ⟨v|A|v⟩`. -/
theorem trace_mul_pureState (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    trace (A * pureState v) = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq Z] [Fintype Z] in
/-- Expansion in a complete family: `u = Σ_k ⟨μ_k, u⟩ μ_k`. -/
theorem eq_sum_smul_of_sum_pureState [Fintype Z] {m : Z → ι → ℂ}
    (hcomp : ∑ k, pureState (m k) = 1) (u : ι → ℂ) : u = ∑ k, (star (m k) ⬝ᵥ u) • m k := by
  have h := congrArg (fun A => A *ᵥ u) hcomp
  simp only [Matrix.sum_mulVec, pureState_mulVec, Matrix.one_mulVec] at h
  exact h.symm

/-- **A POVM that never reports a wrong basis label is the basis measurement.** If `F` is a POVM
and `⟨μ_j|F_i|μ_j⟩ = 0` for all `i ≠ j`, for an orthonormal basis `μ`, then `F_i = |μ_i⟩⟨μ_i|`. -/
theorem eq_pureState_of_wrongLabel_zero {F : Z → Matrix ι ι ℂ} (hF : ∀ i, (F i).PosSemidef)
    (hsum : ∑ i, F i = 1) {m : Z → ι → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (hcomp : ∑ k, pureState (m k) = 1)
    (hzero : ∀ i j, i ≠ j → star (m j) ⬝ᵥ (F i *ᵥ m j) = 0) (i : Z) :
    F i = pureState (m i) := by
  have hm' : ∀ k, star (m k) ⬝ᵥ m k = 1 := fun k => by simpa [dotProduct] using hm k k
  have hker : ∀ i j, i ≠ j → F i *ᵥ m j = 0 := fun i j hij =>
    (hF i).dotProduct_mulVec_zero_iff.mp (hzero i j hij)
  have hsmul : ∀ i, F i = (star (m i) ⬝ᵥ (F i *ᵥ m i)) • pureState (m i) := by
    intro i
    refine eq_smul_pureState_of_posSemidef (hF i) (hm' i) fun u hu => ?_
    have hFu : F i *ᵥ u = 0 := by
      rw [eq_sum_smul_of_sum_pureState hcomp u, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mulVec_smul]
      by_cases hk : k = i
      · subst hk
        rw [hu, zero_smul]
      · rw [hker i k (Ne.symm hk), smul_zero]
    rw [hFu, dotProduct_zero]
  have hone : ∑ k, (star (m k) ⬝ᵥ (F k *ᵥ m k)) • pureState (m k) = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => (hsmul k).symm
  rw [hsmul i, coeff_eq_one_of_sum_smul_pureState hm hone i, one_smul]

/-- **Common-instrument decomposition.** Let `F_t` be POVMs, one for each component `t` of a
convex decomposition with weights `w_t ≥ 0`. If the mixture `Σ_t w_t F_t` reports every wrong
label `i ≠ j` on the basis input `μ_j` with probability zero, then every component of positive
weight is the basis measurement `{|μ_i⟩⟨μ_i|}`. -/
theorem eq_pureState_of_mixture_wrongLabel_zero {w : T → ℝ} (hw : ∀ t, 0 ≤ w t)
    {F : T → Z → Matrix ι ι ℂ} (hF : ∀ t i, (F t i).PosSemidef) (hsum : ∀ t, ∑ i, F t i = 1)
    {m : Z → ι → ℂ} (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (hcomp : ∑ k, pureState (m k) = 1)
    (hzero : ∀ i j, i ≠ j → ∑ t, (w t : ℂ) * (star (m j) ⬝ᵥ (F t i *ᵥ m j)) = 0)
    {t : T} (ht : 0 < w t) (i : Z) : F t i = pureState (m i) := by
  refine eq_pureState_of_wrongLabel_zero (hF t) (hsum t) hm hcomp (fun i j hij => ?_) i
  have hnn : ∀ s, 0 ≤ star (m j) ⬝ᵥ (F s i *ᵥ m j) := fun s =>
    (hF s i).dotProduct_mulVec_nonneg _
  have hre : ∑ s, w s * (star (m j) ⬝ᵥ (F s i *ᵥ m j)).re = 0 := by
    have := congrArg Complex.re (hzero i j hij)
    simpa [Complex.re_sum, Complex.mul_re] using this
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    mul_nonneg (hw s) (Complex.nonneg_iff.mp (hnn s)).1).mp hre t (Finset.mem_univ _)
  have hre_t : (star (m j) ⬝ᵥ (F t i *ᵥ m j)).re = 0 :=
    (mul_eq_zero.mp hterm).resolve_left ht.ne'
  exact Complex.ext hre_t (Complex.nonneg_iff.mp (hnn t)).2.symm

end Rigidity

/-! ### Fixed local instruments with a mixed resource -/

section Scheme

variable {ιA ιB ρA ρB σA σB Z : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [Fintype Z]
  [DecidableEq Z]

omit [Fintype Z] in
theorem posSemidef_localizationEffect (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    (γ : ρA × ρB → ℂ) (k : Z) : (localizationEffect L γ k).PosSemidef := by
  rw [localizationEffect_eq_sum_pairEffect]
  refine Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ => ?_
  split_ifs
  · exact posSemidef_pairEffect L γ x y
  · exact PosSemidef.zero

/-- **Mixed-resource localizers decompose (deterministic referee).** If the fixed scheme `L`,
used with every component of the convex decomposition `m`, reports no wrong label on any basis
input `μ_j` (wrong-label Born probabilities of the mixture are zero), then with every component
of positive weight it localizes the rank-one PVM `{|μ_i⟩⟨μ_i|}` exactly, on every input. -/
theorem localizesPOVM_component_of_mixed {n : ℕ} (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    (m : MixedResource ρA ρB n) {μ : Z → ιA × ιB → ℂ}
    (hμ : ∀ c c', ∑ p, star (μ c p) * μ c' p = if c = c' then 1 else 0)
    (hcomp : ∑ k, pureState (μ k) = 1)
    (h : ∀ i j, i ≠ j → L.mixedReportedProbability m (pureState (μ j)) i = 0) {k : Fin n}
    (hk : 0 < m.weight k) : LocalizesPOVM L (m.component k) fun i => pureState (μ i) := by
  rw [localizesPOVM_iff]
  funext i
  refine eq_pureState_of_mixture_wrongLabel_zero m.weight_nonneg
    (fun t i => posSemidef_localizationEffect L (m.component t) i)
    (fun t => sum_localizationEffect L (m.component_unit t)) hμ hcomp (fun i j hij => ?_) hk i
  have := h i j hij
  simpa only [FiniteLocalizationScheme.mixedReportedProbability, reportedProbability_eq_trace,
    trace_mul_pureState] using this

/-- **Mixed-resource localizers decompose (stochastic referee, [AM] `lem:pure`).** The same with
a stochastic referee `p(k|x,y)`; only the wrong-label probabilities on basis inputs are assumed
to vanish. -/
theorem localizesPOVMStochastic_component_of_mixed {n : ℕ}
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z) {p : σA → σB → Z → ℝ}
    (hp0 : ∀ x y k, 0 ≤ p x y k) (hp1 : ∀ x y, ∑ k, p x y k = 1) (m : MixedResource ρA ρB n)
    {μ : Z → ιA × ιB → ℂ} (hμ : ∀ c c', ∑ q, star (μ c q) * μ c' q = if c = c' then 1 else 0)
    (hcomp : ∑ k, pureState (μ k) = 1)
    (h : ∀ i j, i ≠ j → trace (mixedStochasticEffect L p m i * pureState (μ j)) = 0) {k : Fin n}
    (hk : 0 < m.weight k) :
    LocalizesPOVMStochastic L p (m.component k) fun i => pureState (μ i) := by
  refine ⟨hp0, hp1, funext fun i => ?_⟩
  refine eq_pureState_of_mixture_wrongLabel_zero m.weight_nonneg
    (fun t i => posSemidef_stochasticEffect L hp0 (m.component t) i)
    (fun t => sum_stochasticEffect L hp1 (m.component_unit t)) hμ hcomp (fun i j hij => ?_) hk i
  have := h i j hij
  simpa only [mixedStochasticEffect, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    smul_eq_mul, trace_mul_pureState] using this

omit [Fintype Z] in
/-- Reported probabilities on a pure input are nonnegative. -/
theorem reportedProbability_pureState_nonneg (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    (γ : ρA × ρB → ℂ) (v : ιA × ιB → ℂ) (i : Z) : 0 ≤ L.reportedProbability γ (pureState v) i := by
  rw [reportedProbability_eq_trace, trace_mul_pureState]
  exact (posSemidef_localizationEffect L γ i).dotProduct_mulVec_nonneg v

/-- With a unit resource the reported probabilities sum to `Tr X`. -/
theorem sum_reportedProbability (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z)
    {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ∑ i, L.reportedProbability γ X i = trace X := by
  simp only [reportedProbability_eq_trace, ← trace_sum, ← Finset.sum_mul,
    sum_localizationEffect L hγ, Matrix.one_mul]

end Scheme

/-! ### Success scores of column-stochastic tables -/

section RealScore

variable {ι : Type*} [Fintype ι]

/-- In a column-stochastic table (`a i j ≥ 0`, `Σ_i a i j = 1`), diagonal entries are at
most one. -/
theorem diag_le_one_of_colSum {a : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ a i j)
    (h1 : ∀ j, ∑ i, a i j = 1) (j : ι) : a j j ≤ 1 :=
  h1 j ▸ Finset.single_le_sum (fun i _ => h0 i j) (Finset.mem_univ j)

/-- The average diagonal of a column-stochastic table is at most one. -/
theorem inv_card_mul_sum_diag_le_one {a : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ a i j)
    (h1 : ∀ j, ∑ i, a i j = 1) : (Fintype.card ι : ℝ)⁻¹ * ∑ j, a j j ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
    rw [inv_mul_le_iff₀ hpos, mul_one]
    calc ∑ j, a j j ≤ ∑ _j : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => diag_le_one_of_colSum h0 h1 j
      _ = Fintype.card ι := by simp

/-- **Average diagonal one forces a diagonal table**: every off-diagonal entry vanishes. -/
theorem offDiag_eq_zero_of_inv_card_mul_sum_diag_eq_one [DecidableEq ι] {a : ι → ι → ℝ}
    (h0 : ∀ i j, 0 ≤ a i j) (h1 : ∀ j, ∑ i, a i j = 1)
    (hs : (Fintype.card ι : ℝ)⁻¹ * ∑ j, a j j = 1) {i j : ι} (hij : i ≠ j) : a i j = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    intro h
    rw [h, _root_.inv_zero, zero_mul] at hs
    exact zero_ne_one hs
  have hS : ∑ j, a j j = ∑ _j : ι, (1 : ℝ) := by
    have := congrArg (fun x => (Fintype.card ι : ℝ) * x) hs
    simp only [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, mul_one] at this
    rw [this]
    simp
  have hdiag : ∀ j, a j j = 1 := fun j =>
    (Finset.sum_eq_sum_iff_of_le fun j _ => diag_le_one_of_colSum h0 h1 j).mp hS j
      (Finset.mem_univ j)
  have := Finset.add_le_sum (fun l _ => h0 l j) (Finset.mem_univ i) (Finset.mem_univ j) hij
  rw [h1 j, hdiag j] at this
  linarith [h0 i j]

end RealScore

/-! ### `NLQC`'s exactness for a basis unitary -/

section PVM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The columns of an isometry are orthonormal. -/
theorem orthonormal_pvmColumn {M : Matrix ι ι ℂ} (hM : Mᴴ * M = 1) (c c' : ι) :
    ∑ p, star (pvmColumn M c p) * pvmColumn M c' p = if c = c' then 1 else 0 := by
  have := congrFun (congrFun hM c) c'
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- The projectors onto the columns of a square isometry resolve the identity. -/
theorem sum_pvmProj {M : Matrix ι ι ℂ} (hM : Mᴴ * M = 1) : ∑ k, pvmProj M k = 1 :=
  sum_pureState_eq_one_of_orthonormal (orthonormal_pvmColumn hM) rfl

end PVM

section Exact

variable {ιA ιB ρA ρB σA σB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- **Exact common-map mixtures are componentwise exact.** If `L` localizes the basis of the
unitary `M` exactly with the common-map mixture `m` (`IsMixedExact`), it localizes it exactly
with each component of positive weight, on every input. -/
theorem localizesPOVM_component_of_isMixedExact {n : ℕ}
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)} {m : MixedResource ρA ρB n}
    {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1) (h : L.IsMixedExact m M) {k : Fin n}
    (hk : 0 < m.weight k) : LocalizesPOVM L (m.component k) (pvmProj M) := by
  refine localizesPOVM_component_of_mixed L m (μ := pvmColumn M) (orthonormal_pvmColumn hM)
    (sum_pvmProj hM) (fun i j hij => ?_) hk
  rw [h _ (isState_pureState (isUnitVector_pvmColumn hM j)) i, trace_mul_pureState, pvmProj,
    pureState_mulVec]
  have h0 : star (pvmColumn M i) ⬝ᵥ pvmColumn M j = 0 := by
    simpa [dotProduct, hij] using orthonormal_pvmColumn hM i j
  rw [h0, zero_smul, dotProduct_zero]

omit [DecidableEq ρA] [DecidableEq ρB] in
/-- A finite convex decomposition has a component of positive weight. -/
theorem mixedResource_exists_weight_pos {n : ℕ} (m : MixedResource ρA ρB n) :
    ∃ k, 0 < m.weight k := by
  by_contra hneg
  push Not at hneg
  have h : ∑ k, m.weight k ≤ 0 := Finset.sum_nonpos fun k _ => hneg k
  rw [m.weight_sum] at h
  norm_num at h

/-- **A density matrix of Schmidt number at most `r` localizing exactly has a pure component of
Schmidt rank at most `r` localizing exactly with the same local POVMs and referee.** -/
theorem exists_localizesPOVM_of_isStateExact
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)} {S : Matrix (ρA × ρB) (ρA × ρB) ℂ}
    {r : ℕ} (hS : MixedResource.HasSchmidtNumberLE S r) {M : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hM : Mᴴ * M = 1) (h : L.IsStateExact S M) :
    ∃ γ : ρA × ρB → ℂ, IsUnitVector γ ∧ schmidtRank γ ≤ r ∧ LocalizesPOVM L γ (pvmProj M) := by
  obtain ⟨n, m, hmS, hr⟩ := hS
  have hmix : L.IsMixedExact m M := fun X hX i => by
    rw [← L.stateReportedProbability_densityMatrix, hmS]
    exact h X hX i
  obtain ⟨k, hk⟩ := mixedResource_exists_weight_pos m
  exact ⟨m.component k, m.component_unit k, hr k,
    localizesPOVM_component_of_isMixedExact hM hmix hk⟩

/-- With a unit resource, the basis success score of a scheme is at most one. -/
theorem successScore_le_one {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)}
    {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {M : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hM : Mᴴ * M = 1) : L.successScore γ M ≤ 1 := by
  refine inv_card_mul_sum_diag_le_one (a := fun i j => (L.reportedProbability γ (pvmProj M j) i).re)
    (fun i j => (Complex.nonneg_iff.mp (reportedProbability_pureState_nonneg L γ _ i)).1)
    (fun j => ?_)
  rw [← Complex.re_sum, sum_reportedProbability L hγ, pvmProj, (isState_pureState
    (isUnitVector_pvmColumn hM j)).2, Complex.one_re]

/-- **Basis success one forces exactness on every input.** If a scheme with a unit resource
reports the correct label on every basis input with probability one (success score `1`), it
localizes the basis measurement exactly, including all superposition inputs. -/
theorem localizesPOVM_of_successScore_eq_one
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)} {γ : ρA × ρB → ℂ}
    (hγ : IsUnitVector γ) {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1)
    (hs : L.successScore γ M = 1) : LocalizesPOVM L γ (pvmProj M) := by
  have hnn : ∀ i j, 0 ≤ L.reportedProbability γ (pvmProj M j) i := fun i j =>
    reportedProbability_pureState_nonneg L γ _ i
  have hzero : ∀ i j, i ≠ j → L.reportedProbability γ (pvmProj M j) i = 0 := by
    intro i j hij
    have hre := offDiag_eq_zero_of_inv_card_mul_sum_diag_eq_one
      (a := fun i j => (L.reportedProbability γ (pvmProj M j) i).re)
      (fun i j => (Complex.nonneg_iff.mp (hnn i j)).1)
      (fun j => by
        rw [← Complex.re_sum, sum_reportedProbability L hγ, pvmProj, (isState_pureState
          (isUnitVector_pvmColumn hM j)).2, Complex.one_re]) hs hij
    exact Complex.ext hre (Complex.nonneg_iff.mp (hnn i j)).2.symm
  rw [localizesPOVM_iff]
  funext i
  refine eq_pureState_of_wrongLabel_zero (posSemidef_localizationEffect L γ)
    (sum_localizationEffect L hγ) (orthonormal_pvmColumn hM) (sum_pvmProj hM)
    (fun i j hij => ?_) i
  have := hzero i j hij
  rwa [reportedProbability_eq_trace, pvmProj, trace_mul_pureState] at this

/-- The success score of a common-map mixture is at most one. -/
theorem mixedSuccessScore_le_one {n : ℕ} {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)}
    (m : MixedResource ρA ρB n) {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1) :
    L.mixedSuccessScore m M ≤ 1 := by
  calc L.mixedSuccessScore m M = ∑ k, m.weight k * L.successScore (m.component k) M := rfl
    _ ≤ ∑ k, m.weight k * 1 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (successScore_le_one (m.component_unit k) hM) (m.weight_nonneg k)
    _ = 1 := by simp [m.weight_sum]

/-- **Mixture success one forces componentwise exactness.** If the common-map mixture has basis
success score one, every component of positive weight localizes the basis measurement exactly
with the same local POVMs and referee, on every input. -/
theorem localizesPOVM_component_of_mixedSuccessScore {n : ℕ}
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)} {m : MixedResource ρA ρB n}
    {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1) (hs : L.mixedSuccessScore m M = 1)
    {k : Fin n} (hk : 0 < m.weight k) : LocalizesPOVM L (m.component k) (pvmProj M) := by
  refine localizesPOVM_of_successScore_eq_one (m.component_unit k) hM ?_
  have hle : ∀ t, L.successScore (m.component t) M ≤ 1 := fun t =>
    successScore_le_one (m.component_unit t) hM
  have hsum : ∑ t, m.weight t * (1 - L.successScore (m.component t) M) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, m.weight_sum]
    change 1 - L.mixedSuccessScore m M = 0
    rw [hs, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
    mul_nonneg (m.weight_nonneg t) (sub_nonneg.mpr (hle t))).mp hsum k (Finset.mem_univ k)
  have := (mul_eq_zero.mp hterm).resolve_left hk.ne'
  linarith

/-- **Schmidt number and success one.** A density matrix of Schmidt number at most `r` with basis
success score one has a pure component of Schmidt rank at most `r` that localizes the basis
measurement exactly with the same local POVMs and referee. -/
theorem exists_localizesPOVM_of_stateSuccessScore
    {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)} {S : Matrix (ρA × ρB) (ρA × ρB) ℂ}
    {r : ℕ} (hS : MixedResource.HasSchmidtNumberLE S r) {M : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hM : Mᴴ * M = 1) (hs : L.stateSuccessScore S M = 1) :
    ∃ γ : ρA × ρB → ℂ, IsUnitVector γ ∧ schmidtRank γ ≤ r ∧ LocalizesPOVM L γ (pvmProj M) := by
  obtain ⟨n, m, hmS, hr⟩ := hS
  rw [← hmS, L.stateSuccessScore_densityMatrix] at hs
  obtain ⟨k, hk⟩ := mixedResource_exists_weight_pos m
  exact ⟨m.component k, m.component_unit k, hr k,
    localizesPOVM_component_of_mixedSuccessScore hM hs hk⟩

/-- The success score of a density matrix with a finite decomposition is at most one. -/
theorem stateSuccessScore_le_one {L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB (ιA × ιB)}
    {S : Matrix (ρA × ρB) (ρA × ρB) ℂ} {r : ℕ} (hS : MixedResource.HasSchmidtNumberLE S r)
    {M : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hM : Mᴴ * M = 1) : L.stateSuccessScore S M ≤ 1 := by
  obtain ⟨n, m, hmS, -⟩ := hS
  rw [← hmS, L.stateSuccessScore_densityMatrix]
  exact mixedSuccessScore_le_one m hM

end Exact

/-! ### Pure resources as one-component mixtures -/

section Pure

variable {ρA ρB : Type*} [Fintype ρA] [Fintype ρB]

/-- A unit resource as a one-component convex decomposition. -/
def pureMixedResource (γ : ρA × ρB → ℂ) (hγ : IsUnitVector γ) : MixedResource ρA ρB 1 where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  component _ := γ
  component_unit _ := hγ

theorem pureMixedResource_schmidtNumberLE {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {r : ℕ}
    (hr : schmidtRank γ ≤ r) : (pureMixedResource γ hγ).schmidtNumberLE r := fun _ => hr

end Pure

end NLQC.Core
