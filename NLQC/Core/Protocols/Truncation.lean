module

public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.ChoiProjection
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Truncating an exact unitary resource

If a fixed protocol with pure resource `ψ` implements `Ad_V` exactly, the same
operations with a normalized replacement `ψ'` with `|⟨ψ|ψ'⟩|² = 1 - t` give
`(1-t) Ad_V + t R` for a channel `R`, hence normalized diamond error at most
`t` (full error `2t`). This is the exact-unitary argument, not generic
continuity, so the error is linear in the discarded mass.
-/

namespace NLQC.Core

open Matrix Complex NLQC ClassicalCommunication
open scoped Kronecker

section Replacement

open scoped ComplexOrder

variable {ι κ ε : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ε] [DecidableEq ε]


omit [DecidableEq ε] in
theorem ptraceB_insertVector_mul (γ : ε → ℂ) (Z : Matrix κ (κ × ε) ℂ) :
    ptraceB κ ε (insertVector κ γ * Z) = Z * insertVector κ γ := by
  ext k k'
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_comm]

omit [DecidableEq ε] in
theorem ptraceB_mul_insertVector_conjTranspose (γ : ε → ℂ) (Z : Matrix (κ × ε) κ ℂ) :
    ptraceB κ ε (Z * (insertVector κ γ)ᴴ) = (insertVector κ γ)ᴴ * Z := by
  ext k k'
  simp [Matrix.mul_apply, Fintype.sum_prod_type, apply_ite star, mul_ite, mul_comm]

/-- A Stinespring map with `F†F = t I` has diamond norm at most `t`. -/
theorem diamondNorm_channelOf_le_of_gram {F : Matrix (κ × ε) ι ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hF : Fᴴ * F = (t : ℂ) • (1 : Matrix ι ι ℂ)) : diamondNorm (channelOf F) ≤ t := by
  rcases ht.lt_or_eq with ht | ht
  · set G : Matrix (κ × ε) ι ℂ := (((√t)⁻¹ : ℝ) : ℂ) • F
    have hs : (√t) ^ 2 = t := Real.sq_sqrt ht.le
    have hs0 : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hG : IsIsometry G := by
      unfold IsIsometry
      simp only [G, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hF,
        Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : (√t)⁻¹ * ((√t)⁻¹ * t) = 1 := by
        rw [← mul_assoc, ← mul_inv, ← sq, hs, inv_mul_cancel₀ ht.ne']
      rw [this, Complex.ofReal_one, one_smul]
    have hFG : F = ((√t : ℝ) : ℂ) • G := by
      simp only [G, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0, Complex.ofReal_one,
        one_smul]
    have hch : channelOf F = (t : ℂ) • channelOf G := by
      ext X i j
      simp only [hFG, channelOf_apply, LinearMap.smul_apply, conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, map_smul, Complex.star_def, Complex.conj_ofReal, ← sq]
      rw [← Complex.ofReal_pow, hs]
    rw [hch]
    refine (diamondNorm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.le]
    have h1 : diamondNorm (channelOf G) ≤ 1 :=
      diamondNorm_le fun a X hX => (traceNorm_amplify_channelOf_le hG X).trans hX
    nlinarith [diamondNorm_nonneg (channelOf G)]
  · subst ht
    have hF0 : F = 0 := by
      rw [Complex.ofReal_zero, zero_smul] at hF
      exact Matrix.conjTranspose_mul_self_eq_zero.mp hF
    have : channelOf F = 0 := by ext X i j; simp [hF0]
    rw [this]
    apply diamondNorm_le
    intro a X _
    simp [traceNorm_zero]

omit [DecidableEq ε] in
theorem diamondNorm_adConj_le_one {V : Matrix κ ι ℂ} (hV : IsIsometry V) :
    diamondNorm (adConj V) ≤ 1 :=
  diamondNorm_le fun _ X hX => (traceNorm_amplify_adConj_isometry hV X).le.trans hX

/-- **Exact-unitary replacement** (`lem:truncate`, channel form). If
`channelOf F = Ad_V` for a unitary `V` and the isometry `F'` has overlap
`F† F' = c I`, then `channelOf F' = |c|² Ad_V + (1 - |c|²) R` and the
normalized diamond error is at most `1 - |c|²`. -/
theorem diamondError_channelOf_replacement [Nonempty ι] {F F' : Matrix (κ × ε) ι ℂ}
    {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (hF : channelOf F = adConj V)
    (hF' : IsIsometry F') {c : ℂ} (hc : Fᴴ * F' = c • (1 : Matrix ι ι ℂ)) :
    diamondError (channelOf F') (adConj V) ≤ 1 - Complex.normSq c := by
  obtain ⟨γ, hγ, rfl⟩ := exists_frozen_unitary hV hV' hF
  obtain ⟨J, hJdef⟩ : ∃ J, J = insertVector κ γ := ⟨_, rfl⟩
  rw [← hJdef] at hc
  have hJ : Jᴴ * J = 1 := by rw [hJdef]; exact isIsometry_insertVector γ hγ
  have hJF' : Jᴴ * F' = c • V := by
    have h := congrArg (fun M => V * M) hc
    simp only [conjTranspose_mul, Matrix.mul_assoc] at h
    rwa [← Matrix.mul_assoc V, hV', Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
  have hF'J : F'ᴴ * J = star c • Vᴴ := by
    rw [← conjTranspose_conjTranspose J, ← conjTranspose_mul, hJF', conjTranspose_smul]
  obtain ⟨B, hBdef⟩ : ∃ B, B = F' - c • (J * V) := ⟨_, rfl⟩
  have hF'B : F' = c • (J * V) + B := by rw [hBdef]; abel
  have hJB : Jᴴ * B = 0 := by
    rw [hBdef, Matrix.mul_sub, hJF', Matrix.mul_smul, ← Matrix.mul_assoc, hJ, Matrix.one_mul,
      sub_self]
  have hcc : (Complex.normSq c : ℂ) = star c * c := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hBB : Bᴴ * B = ((1 - Complex.normSq c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    have e1 : Bᴴ * F' = Bᴴ * B := by
      rw [hF'B, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← conjTranspose_conjTranspose J,
        ← conjTranspose_mul Jᴴ B, hJB, conjTranspose_zero, Matrix.zero_mul, smul_zero, zero_add]
    have e2 : F'ᴴ * F' = 1 := hF'
    have e3 : F'ᴴ * F' = (c • (J * V))ᴴ * F' + Bᴴ * F' := by
      rw [← Matrix.add_mul, ← conjTranspose_add, ← hF'B]
    have e4 : (c • (J * V))ᴴ * F' = (star c * c) • (1 : Matrix ι ι ℂ) := by
      rw [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_assoc, hJF',
        Matrix.mul_smul, hV, smul_smul]
    rw [← e1]
    have := e3.symm.trans e2
    rw [e4] at this
    rw [← hcc] at this
    calc Bᴴ * F' = 1 - (Complex.normSq c : ℂ) • (1 : Matrix ι ι ℂ) := by
          rw [eq_sub_iff_add_eq, add_comm]; exact this
      _ = _ := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hdecomp : channelOf F' = (Complex.normSq c : ℂ) • adConj V + channelOf B := by
    ext1 X
    have hsplit : F' * X * F'ᴴ = J * (c • V * X * F'ᴴ) + B * X * F'ᴴ := by
      calc F' * X * F'ᴴ = (c • (J * V) + B) * X * F'ᴴ := by rw [← hF'B]
        _ = _ := by simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have hsplit2 : B * X * F'ᴴ = (star c • (B * X * Vᴴ)) * Jᴴ + B * X * Bᴴ := by
      conv_lhs => rw [hF'B]
      rw [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, Matrix.mul_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (B * X)]
    have h1 : ptraceB κ ε (J * (c • V * X * F'ᴴ)) = (Complex.normSq c : ℂ) • (V * X * Vᴴ) := by
      rw [hJdef, ptraceB_insertVector_mul, ← hJdef, Matrix.mul_assoc, hF'J, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, smul_smul, hcc, mul_comm]
    have h2 : ptraceB κ ε ((star c • (B * X * Vᴴ)) * Jᴴ) = 0 := by
      rw [hJdef, ptraceB_mul_insertVector_conjTranspose, ← hJdef, Matrix.mul_smul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJB, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    rw [channelOf_apply, hsplit, hsplit2, map_add, map_add, h1, h2, zero_add]
    simp [channelOf_apply, adConj_apply]
  have ht : 0 ≤ 1 - Complex.normSq c := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := congrFun (congrFun hBB i) i
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h
    have h' : ∑ k, star (B k i) * B k i = ((∑ k, Complex.normSq (B k i) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ => by rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [h'] at h
    have h'' := Complex.ofReal_injective h
    rw [← h'']
    exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hdiff : channelOf F' - adConj V =
      channelOf B + (-(((1 - Complex.normSq c : ℝ)) : ℂ)) • adConj V := by
    rw [hdecomp]
    push_cast
    rw [neg_sub]
    module
  have hV1 : IsIsometry V := hV
  unfold diamondError
  rw [hdiff]
  have hB := diamondNorm_channelOf_le_of_gram ht hBB
  have hA := diamondNorm_smul_le (-(((1 - Complex.normSq c : ℝ)) : ℂ)) (adConj V)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at hA
  have hA1 := diamondNorm_adConj_le_one hV1
  have := diamondNorm_add_le (channelOf B) ((-(((1 - Complex.normSq c : ℝ)) : ℂ)) • adConj V)
  nlinarith

end Replacement

section Protocol

variable {ιA ιB ρA ρB κA κB μA μB εA εB : Type}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
variable [Fintype μA] [Fintype μB] [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
variable [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq εA] [DecidableEq εB]

omit [DecidableEq ρA] [DecidableEq ρB] in
/-- `J_ψ† J_ψ' = ⟨ψ, ψ'⟩ I`. -/
theorem insertResource_conjTranspose_mul_insertResource (ψ ψ' : ρA × ρB → ℂ) :
    (insertResource ιA ιB ψ)ᴴ * insertResource ιA ιB ψ' =
      (∑ q, star (ψ q) * ψ' q) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
  ext q q'
  rw [insertResource_conjTranspose_mul_apply]
  simp only [insertResource, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  by_cases h : q = q'
  · subst h; simp
  · have : ¬ (q.1 = q'.1 ∧ q.2 = q'.2) := fun h' => h (Prod.ext h'.1 h'.2)
    by_cases h1 : q.1 = q'.1
    · have h2 : q.2 ≠ q'.2 := fun h2 => this ⟨h1, h2⟩
      simp [h, h1, h2]
    · simp [h, h1]

/-- **Exact-unitary replacement for one-round protocols** (`lem:truncate`).
If the operations `V_A, V_B, D_A, D_B` with resource `ψ` implement `Ad_V`
exactly, then with any normalized replacement `ψ'` they implement `Ad_V`
up to normalized diamond error `1 - |⟨ψ|ψ'⟩|²`. -/
theorem diamondError_operationalChannel_replacement [Nonempty ιA] [Nonempty ιB]
    {ψ ψ' : ρA × ρB → ℂ} (hψ' : IsUnitVector ψ')
    {VA : Matrix (κA × μA) (ιA × ρA) ℂ} {VB : Matrix (κB × μB) (ιB × ρB) ℂ}
    {DA : Matrix (ιA × εA) (κA × μB) ℂ} {DB : Matrix (ιB × εB) (κB × μA) ℂ}
    (hVA : IsIsometry VA) (hVB : IsIsometry VB) (hDA : IsIsometry DA) (hDB : IsIsometry DB)
    {V : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hV : V ∈ unitaryGroup (ιA × ιB) ℂ)
    (hex : operationalChannel ψ VA VB DA DB = adConj V) :
    diamondError (operationalChannel ψ' VA VB DA DB) (adConj V) ≤
      1 - Complex.normSq (∑ q, star (ψ q) * ψ' q) := by
  set M := ((DA ⊗ₖ DB) * (exchangeMatrix κA μA κB μB * (VA ⊗ₖ VB))).submatrix
    (outputRegroup ιA ιB εA εB) id
  have hFM : ∀ η, globalIsometryRegrouped η VA VB DA DB = M * insertResource ιA ιB η := by
    intro η
    simp only [M, globalIsometryRegrouped, globalIsometry_eq, submatrix_id_mul, Matrix.mul_assoc]
  have hM : Mᴴ * M = 1 := isIsometry_submatrix_rows
    ((hDA.kronecker hDB).mul ((isIsometry_exchangeMatrix κA μA κB μB).mul (hVA.kronecker hVB)))
    (outputRegroup ιA ιB εA εB)
  have hVV : Vᴴ * V = 1 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hV; exact hV
  have hVV' : V * Vᴴ = 1 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hV; exact hV
  refine diamondError_channelOf_replacement (F := globalIsometryRegrouped ψ VA VB DA DB)
    hVV hVV' ?_ ?_ ?_
  · rw [← hex]; rfl
  · rw [hFM]
    exact (show IsIsometry M from hM).mul (isIsometry_insertResource ψ' hψ')
  · rw [hFM, hFM, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul,
      insertResource_conjTranspose_mul_insertResource]

end Protocol

section Finite

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB εA εB : Type}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
variable [Fintype μA] [Fintype μB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
variable [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
variable [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]

/-- The same protocol with its shared pure resource replaced. -/
def withResource
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB)
    (ψ' : ρA × ρB → ℂ) (hψ' : IsUnitVector ψ') :
    FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB :=
  { P with resource := ψ', resource_unit := hψ' }

/-- **Truncating an exact unitary resource** (`lem:truncate`). If a finite
classical protocol implements `Ad_V` exactly, the same operations with a
normalized replacement resource `ψ'` have normalized diamond error at most
`t = 1 - |⟨ψ|ψ'⟩|²` (full error `2t`). -/
theorem diamondError_withResource_le [Nonempty ιA] [Nonempty ιB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB)
    {ψ' : ρA × ρB → ℂ} (hψ' : IsUnitVector ψ') {V : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hV : V ∈ unitaryGroup (ιA × ιB) ℂ) (hex : P.operationalChannel = adConj V) :
    diamondError (withResource P ψ' hψ').operationalChannel (adConj V) ≤
      1 - Complex.normSq (∑ q, star (P.resource q) * ψ' q) := by
  classical
  rw [← FiniteClassicalProtocol.coherentProtocol_operationalChannel] at hex ⊢
  exact diamondError_operationalChannel_replacement hψ'
    P.instrumentA.coherentEncoder_isometry P.instrumentB.coherentEncoder_isometry
    P.coherentDecoderA_isometry P.coherentDecoderB_isometry hV hex

end Finite

section Tail

/-- **Information tail.** For a probability vector `w`, the mass outside the
`2^L` largest entries is at most `H(w)/L` (entropy in bits). -/
theorem one_sub_topWeightMass_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {L : ℕ} (hL : 0 < L) :
    1 - topWeightMass (2 ^ L) w ≤ (∑ i, Real.negMulLog (w i)) / (Real.log 2 * L) := by
  classical
  have hlog : 0 < Real.log 2 * L := mul_pos (Real.log_pos one_lt_two) (by exact_mod_cast hL)
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  set T := Finset.univ.filter (fun i => 1 / (2 : ℝ) ^ L < w i)
  have hcard : T.card ≤ 2 ^ L := by
    have h1 : (T.card : ℝ) * (1 / 2 ^ L) ≤ ∑ i ∈ T, w i := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum T w _ fun i hi => (Finset.mem_filter.mp hi).2.le
    have h2 : ∑ i ∈ T, w i ≤ 1 := hw1 ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => hw0 i)
    have h3 : (T.card : ℝ) ≤ 2 ^ L := by
      have := h1.trans h2
      rw [mul_one_div, div_le_one hp] at this
      exact this
    exact_mod_cast h3
  have htop := sum_le_topWeightMass w hcard
  have hsplit : ∑ i ∈ T, w i + ∑ i ∈ Finset.univ.filter (fun i => ¬ (1 / (2 : ℝ) ^ L < w i)), w i
      = 1 := by rw [Finset.sum_filter_add_sum_filter_not, hw1]
  have hle1 : ∀ i, w i ≤ 1 := fun i => hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j)
    (Finset.mem_univ i)
  have hpt : ∀ i, ¬ (1 / (2 : ℝ) ^ L < w i) → w i * (Real.log 2 * L) ≤ Real.negMulLog (w i) := by
    intro i hi
    push Not at hi
    rcases (hw0 i).lt_or_eq with hpos | hzero
    · rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 i)
      have : (2 : ℝ) ^ L ≤ (w i)⁻¹ := by
        rw [one_div] at hi
        exact (le_inv_comm₀ hpos hp).mp hi
      calc Real.log 2 * L = Real.log ((2 : ℝ) ^ L) := by rw [Real.log_pow]; ring
        _ ≤ Real.log (w i)⁻¹ := Real.log_le_log hp this
    · rw [← hzero]; simp
  have hrest : (∑ i ∈ Finset.univ.filter (fun i => ¬ (1 / (2 : ℝ) ^ L < w i)), w i) *
      (Real.log 2 * L) ≤ ∑ i, Real.negMulLog (w i) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun i hi => hpt i (Finset.mem_filter.mp hi).2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => Real.negMulLog_nonneg (hw0 i) (hle1 i))
  rw [le_div_iff₀ hlog]
  nlinarith

end Tail

/-- The entanglement entropy (in bits) of a pure bipartite resource. -/
noncomputable def resourceEntropy {ρA ρB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA]
    (η : ρA × ρB → ℂ) : ℝ :=
  (∑ i, Real.negMulLog (schmidtWeights (resourceMatrix η) i)) / Real.log 2

section Collective

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB εA εB : Type}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
variable [Fintype μA] [Fintype μB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
variable [Fintype εA] [Fintype εB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
variable [DecidableEq κB] [DecidableEq μA] [DecidableEq μB]

open scoped Matrix.Norms.Frobenius in
/-- **Schmidt truncation of an exact protocol.** Keeping a best rank-`K`
approximation of the resource changes the channel by normalized diamond
error at most the discarded Schmidt mass. -/
theorem exists_withResource_schmidtRank_le [Nonempty ιA] [Nonempty ιB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB)
    {V : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hV : V ∈ unitaryGroup (ιA × ιB) ℂ)
    (hex : P.operationalChannel = adConj V) {K : ℕ} (hK : 1 ≤ K) :
    ∃ (ψ' : ρA × ρB → ℂ) (hψ' : IsUnitVector ψ'), schmidtRank ψ' ≤ K ∧
      diamondError (withResource P ψ' hψ').operationalChannel (adConj V) ≤
        1 - schmidtMass K (resourceMatrix P.resource) := by
  have hM : ‖resourceMatrix P.resource‖ = 1 :=
    (isUnitVector_iff_norm_resourceMatrix _).mp P.resource_unit
  obtain ⟨W, hW, hrank, hinner⟩ := exists_schmidt_truncation_of_norm_eq_one _ K hK hM
  set ψ' : ρA × ρB → ℂ := fun q => W q.1 q.2
  have hRW : resourceMatrix ψ' = W := by ext; rfl
  have hψ' : IsUnitVector ψ' := (isUnitVector_iff_norm_resourceMatrix _).mpr (hRW ▸ hW)
  refine ⟨ψ', hψ', ?_, (diamondError_withResource_le P hψ' hV hex).trans ?_⟩
  · rw [schmidtRank, hRW]; exact hrank
  · have hov : ∑ q, star (P.resource q) * ψ' q = star (frobInner W (resourceMatrix P.resource)) := by
      simp only [frobInner, star_sum, star_mul', star_star, Fintype.sum_prod_type, ψ',
        resourceMatrix_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hov, hinner, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by unfold schmidtMass; exact topWeightMass_nonneg _ _)]

open scoped Matrix.Norms.Frobenius in
/-- **Collective truncation by entropy** (`prop:informationtail`,
`cor:compressed`). If a finite protocol implements `Ad_V` exactly with a
resource of entanglement entropy `S` bits, then for every `L ≥ 1` the same
operations with a resource of Schmidt rank at most `2^L` (at most `2L` qubits)
have normalized diamond error at most `S/L` (full error `2S/L`). -/
theorem exists_withResource_entropy [Nonempty ιA] [Nonempty ιB]
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB)
    {V : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hV : V ∈ unitaryGroup (ιA × ιB) ℂ)
    (hex : P.operationalChannel = adConj V) {L : ℕ} (hL : 0 < L) :
    ∃ (ψ' : ρA × ρB → ℂ) (hψ' : IsUnitVector ψ'), schmidtRank ψ' ≤ 2 ^ L ∧
      diamondError (withResource P ψ' hψ').operationalChannel (adConj V) ≤
        resourceEntropy P.resource / L := by
  obtain ⟨ψ', hψ', hrank, herr⟩ :=
    exists_withResource_schmidtRank_le P hV hex (Nat.one_le_two_pow (n := L))
  refine ⟨ψ', hψ', hrank, herr.trans ?_⟩
  have hM : ‖resourceMatrix P.resource‖ = 1 :=
    (isUnitVector_iff_norm_resourceMatrix _).mp P.resource_unit
  have hsum : ∑ i, schmidtWeights (resourceMatrix P.resource) i = 1 := by
    rw [sum_schmidtWeights, hM, one_pow]
  have := one_sub_topWeightMass_le _ (schmidtWeights_nonneg _) hsum hL
  rw [resourceEntropy, div_div]
  exact this

end Collective

section Additivity

open Polynomial

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem isHermitian_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

theorem IsHermitian.charpoly_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly = ∏ p : m × n, (X - C ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ)) := by
  set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  set W : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ)
  have hA' : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have hB' : B = W * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star W := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have hk : A ⊗ₖ B = (U ⊗ₖ W) * (diagonal (RCLike.ofReal ∘ hA.eigenvalues) ⊗ₖ
      diagonal (RCLike.ofReal ∘ hB.eigenvalues) * (star U ⊗ₖ star W)) := by
    have e : (U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) ⊗ₖ
        (W * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star W) = (U ⊗ₖ W) *
          (diagonal (RCLike.ofReal ∘ hA.eigenvalues) ⊗ₖ diagonal (RCLike.ofReal ∘ hB.eigenvalues) *
            (star U ⊗ₖ star W)) := by
      rw [mul_kronecker_mul, mul_kronecker_mul, Matrix.mul_assoc]
    rw [← e, ← hA', ← hB']
  rw [hk, charpoly_mul_comm, Matrix.mul_assoc, ← mul_kronecker_mul, hUU, hWW, one_kronecker_one,
    Matrix.mul_one, diagonal_kronecker_diagonal, charpoly_diagonal]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp

/-- Spectral sums of a tensor product of Hermitian matrices run over products
of eigenvalues. -/
theorem IsHermitian.sum_eigenvalues_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    ∑ k, g ((isHermitian_kronecker hA hB).eigenvalues k) =
      ∑ i, ∑ j, g (hA.eigenvalues i * hB.eigenvalues j) := by
  have hroots := (isHermitian_kronecker hA hB).roots_charpoly_eq_eigenvalues
  rw [IsHermitian.charpoly_kronecker hA hB, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _)] at hroots
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
  have h := congrArg (fun s : Multiset ℂ => (s.map (fun z => g z.re)).sum) hroots
  simp only [Multiset.map_map, Function.comp_def] at h
  rw [← Fintype.sum_prod_type', Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  convert h.symm using 3

theorem sum_eigenvalues_congr {A A' : Matrix m m ℂ} (h : A = A') (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) = ∑ i, g (hA'.eigenvalues i) := by
  subst h; rfl

end Additivity

theorem resourceMatrix_prodResource {ρA₁ ρB₁ ρA₂ ρB₂ : Type} (η₁ : ρA₁ × ρB₁ → ℂ)
    (η₂ : ρA₂ × ρB₂ → ℂ) :
    resourceMatrix (prodResource η₁ η₂) = resourceMatrix η₁ ⊗ₖ resourceMatrix η₂ := by
  ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
  simp [prodResource]

open scoped Matrix.Norms.Frobenius in
/-- **Additivity of resource entropy** for tensor products of normalized
resources. -/
theorem resourceEntropy_prodResource {ρA₁ ρB₁ ρA₂ ρB₂ : Type} [Fintype ρA₁] [Fintype ρB₁]
    [Fintype ρA₂] [Fintype ρB₂] [DecidableEq ρA₁] [DecidableEq ρA₂]
    {η₁ : ρA₁ × ρB₁ → ℂ} {η₂ : ρA₂ × ρB₂ → ℂ} (h₁ : IsUnitVector η₁) (h₂ : IsUnitVector η₂) :
    resourceEntropy (prodResource η₁ η₂) = resourceEntropy η₁ + resourceEntropy η₂ := by
  set M₁ := resourceMatrix η₁
  set M₂ := resourceMatrix η₂
  have hM : resourceMatrix (prodResource η₁ η₂) * (resourceMatrix (prodResource η₁ η₂))ᴴ =
      (M₁ * M₁ᴴ) ⊗ₖ (M₂ * M₂ᴴ) := by
    rw [resourceMatrix_prodResource, conjTranspose_kronecker, ← mul_kronecker_mul]
  have hs₁ : ∑ i, schmidtWeights M₁ i = 1 := by
    rw [sum_schmidtWeights, (isUnitVector_iff_norm_resourceMatrix _).mp h₁, one_pow]
  have hs₂ : ∑ i, schmidtWeights M₂ i = 1 := by
    rw [sum_schmidtWeights, (isUnitVector_iff_norm_resourceMatrix _).mp h₂, one_pow]
  unfold resourceEntropy schmidtWeights at *
  rw [sum_eigenvalues_congr hM _ (isHermitian_kronecker (isHermitian_mul_conjTranspose_self M₁)
    (isHermitian_mul_conjTranspose_self M₂)), IsHermitian.sum_eigenvalues_kronecker
    (isHermitian_mul_conjTranspose_self M₁) (isHermitian_mul_conjTranspose_self M₂)]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← add_div, hs₁, hs₂, one_mul, one_mul]

end NLQC.Core
