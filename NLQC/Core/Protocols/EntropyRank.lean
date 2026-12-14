module

public import NLQC.Math.Entropy
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.Composition
public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Core.Protocols.LOSCCDefs

@[expose] public section

/-!
# Entanglement entropy is at most the logarithm of the Schmidt rank

A pure bipartite resource `η` with Schmidt rank `R` has entanglement entropy
`S(η) ≤ log₂ R` (`resourceEntropy_le_logb_schmidtRank`): the squared Schmidt
coefficients form a probability vector with exactly `R` nonzero entries, and
the Shannon entropy of a probability vector supported on `R` points is at most
`log₂ R` (`sum_negMulLog_le_log`, from `log x ≤ x - 1`).

Consequently every Schmidt-rank bound `R` is also an entropy bound `log₂ R`
(`HasApproxLOSCC.toEntropy`, `HasApproxLOSCCEnv.toEntropy`,
`HasExactLOSCC.toEntropy`). This turns Schmidt-rank bounds into entanglement-entropy bounds across the
finite-group diagonal, torus, and exact LOSCC protocols.
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication

section Shannon

/-- A probability vector has at least one nonzero entry. -/
theorem one_le_card_filter_ne_zero {m : Type*} [Fintype m] (w : m → ℝ) (hsum : ∑ i, w i = 1) :
    1 ≤ (Finset.univ.filter fun i => w i ≠ 0).card := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  simp only [Finset.mem_univ, ne_eq, not_not, forall_const] at h0
  simp [h0] at hsum

/-- **Shannon entropy and support size.** A probability vector whose support
has at most `n` points has natural-log entropy at most `log n`. -/
theorem sum_negMulLog_le_log {m : Type*} [Fintype m] (w : m → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {n : ℝ}
    (hcard : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ n) :
    ∑ i, Real.negMulLog (w i) ≤ Real.log n := by
  set c : ℝ := ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ)
  have hc : 1 ≤ c := Nat.one_le_cast.mpr (one_le_card_filter_ne_zero w hsum)
  have hn : 0 < n := by linarith
  have hterm (i : m) : Real.negMulLog (w i) ≤
      w i * Real.log n + ((if w i ≠ 0 then 1 / n else 0) - w i) := by
    rcases (hw0 i).lt_or_eq with hpos | hzero
    · have hx : 0 < (n * w i)⁻¹ := by positivity
      have hlog := Real.log_le_sub_one_of_pos hx
      rw [Real.log_inv, Real.log_mul hn.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hw0 i)
      have hw : w i * (n * w i)⁻¹ = 1 / n := by field_simp
      rw [mul_sub, hw, mul_one] at hmul
      simp only [ne_eq, hpos.ne', not_false_eq_true, ↓reduceIte, Real.negMulLog]
      linarith
    · rw [← hzero]; simp
  have hsum' : ∑ i, (if w i ≠ 0 then 1 / n else 0) = c / n := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, Finset.sum_sub_distrib, hsum', hsum]
    at htot
  have : c / n ≤ 1 := (div_le_one hn).mpr hcard
  linarith

end Shannon

section SchmidtRank

open scoped Matrix.Norms.Frobenius ComplexOrder

/-- The number of nonzero squared Schmidt coefficients is the rank of the
coefficient matrix. -/
theorem card_schmidtWeights_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℂ) : (Finset.univ.filter fun i => schmidtWeights M i ≠ 0).card = M.rank := by
  rw [← rank_self_mul_conjTranspose,
    (isHermitian_mul_conjTranspose_self M).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rfl

variable {ρA ρB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA]

theorem sum_schmidtWeights_resourceMatrix {η : ρA × ρB → ℂ} (hη : IsUnitVector η) :
    ∑ i, schmidtWeights (resourceMatrix η) i = 1 := by
  rw [sum_schmidtWeights, (isUnitVector_iff_norm_resourceMatrix _).mp hη, one_pow]

/-- A normalized resource has Schmidt rank at least one. -/
theorem one_le_schmidtRank {η : ρA × ρB → ℂ} (hη : IsUnitVector η) : 1 ≤ schmidtRank η := by
  rw [schmidtRank, ← card_schmidtWeights_ne_zero]
  exact one_le_card_filter_ne_zero _ (sum_schmidtWeights_resourceMatrix hη)

/-- **Entropy and Schmidt rank.** A normalized pure resource whose Schmidt rank
is at most `R` has entanglement entropy at most `log₂ R` bits. -/
theorem resourceEntropy_le_logb {η : ρA × ρB → ℂ} (hη : IsUnitVector η) {R : ℝ}
    (hR : (schmidtRank η : ℝ) ≤ R) : resourceEntropy η ≤ Real.logb 2 R := by
  rw [resourceEntropy, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  refine sum_negMulLog_le_log _ (schmidtWeights_nonneg _)
    (sum_schmidtWeights_resourceMatrix hη) ?_
  rw [card_schmidtWeights_ne_zero]
  exact hR

/-- **Entropy from the largest Schmidt weight.** If every Schmidt weight of a
normalized pure resource is at most `1/n`, its entanglement entropy is at
least `log₂ n` bits. -/
theorem logb_le_resourceEntropy {η : ρA × ρB → ℂ} (hη : IsUnitVector η) {n : ℝ}
    (hw : ∀ i, schmidtWeights (resourceMatrix η) i ≤ 1 / n) :
    Real.logb 2 n ≤ resourceEntropy η :=
  NLQC.Math.logb_le_sum_negMulLog_div_log_two (schmidtWeights_nonneg _)
    (sum_schmidtWeights_resourceMatrix hη) hw

/-- **Entropy and Schmidt rank.** `S(η) ≤ log₂ SR(η)` for a normalized pure
resource `η`. -/
theorem resourceEntropy_le_logb_schmidtRank {η : ρA × ρB → ℂ} (hη : IsUnitVector η) :
    resourceEntropy η ≤ Real.logb 2 (schmidtRank η) :=
  resourceEntropy_le_logb hη le_rfl

/-- The entropy bound of a quantum footprint with classical messages only. -/
theorem resourceEntropy_le_logb_of_footprint {η : ρA × ρB → ℂ} (hη : IsUnitVector η) {R : ℕ}
    (hR : HasFootprint R η Unit Unit) : resourceEntropy η ≤ Real.logb 2 R := by
  rw [hasFootprint_iff] at hR
  simp only [Fintype.card_unit, mul_one] at hR
  exact resourceEntropy_le_logb hη (by exact_mod_cast hR)

end SchmidtRank

theorem logb_two_cast_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

section Conversions

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- **Rank to entropy.** Every LOSCC protocol with Schmidt rank at most `R` has
resource entropy at most `log₂ R`. -/
theorem HasApproxLOSCC.toEntropy {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC U R ε) : HasApproxLOSCCS U R ε (Real.logb 2 R) := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK,
    resourceEntropy_le_logb_of_footprint P.resource_unit hK⟩

/-- An exact LOSCC protocol with Schmidt rank at most `R` implements `U` with
zero error and resource entropy at most `log₂ R`. -/
theorem HasExactLOSCC.toEntropy {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ}
    (h : HasExactLOSCC U R) : HasApproxLOSCCS U R 0 (Real.logb 2 R) := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P,
    by rw [hP, (diamondError_eq_zero_iff _ _).mpr rfl], hK,
    resourceEntropy_le_logb_of_footprint P.resource_unit hK⟩

/-- `HasApproxLOSCCEnv` with a bound `E` on the entanglement entropy of the
resource. -/
def HasApproxLOSCCEnvS (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (R : ℕ) (ε E : ℝ) : Prop :=
  ∃ (ρA ρB κA κB σA σB εA εB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype κA)
    (_ : Fintype κB) (_ : Fintype σA) (_ : Fintype σB) (_ : Fintype εA) (_ : Fintype εB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB) (_ : DecidableEq κA) (_ : DecidableEq κB)
    (_ : DecidableEq εA) (_ : DecidableEq εB)
    (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB Unit Unit ιA ιB εA εB),
    diamondError P.operationalChannel (adConj U) ≤ ε ∧ P.HasQuantumFootprint R ∧
      resourceEntropy P.resource ≤ E

theorem HasApproxLOSCCEnvS.mono {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R R' : ℕ} {ε ε' E E' : ℝ}
    (h : HasApproxLOSCCEnvS U R ε E) (hR : R ≤ R') (hε : ε ≤ ε') (hE : E ≤ E') :
    HasApproxLOSCCEnvS U R' ε' E' := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK, hS⟩ := h
  exact ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP.trans hε, hK.mono hR, hS.trans hE⟩

theorem HasApproxLOSCCEnvS.toEnv {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCEnvS U R ε E) : HasApproxLOSCCEnv U R ε := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK, -⟩ := h
  exact ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩

/-- A protocol without local registers is a protocol with trivial ones. -/
theorem HasApproxLOSCCS.toEnvS {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCS U R ε E) : HasApproxLOSCCEnvS U R ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK, hS⟩ := h
  exact ⟨ρA, ρB, ιA, ιB, σA, σB, Unit, Unit, i1, i2, inferInstance, inferInstance, i3, i4,
    inferInstance, inferInstance, i5, i6, inferInstance, inferInstance, inferInstance,
    inferInstance, P, hP, hK, hS⟩

/-- **Rank to entropy** for protocols with discarded local registers. -/
theorem HasApproxLOSCCEnv.toEntropy {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCCEnv U R ε) : HasApproxLOSCCEnvS U R ε (Real.logb 2 R) := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩ := h
  exact ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK, resourceEntropy_le_logb_of_footprint P.resource_unit hK⟩

end Conversions

end NLQC.Core
