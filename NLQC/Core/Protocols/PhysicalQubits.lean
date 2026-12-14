module

public import NLQC.Core.Protocols.ResourceQubits
public import NLQC.Math.CeilLog

@[expose] public section

/-!
# Physical resource qubits in each laboratory
-/

namespace NLQC.Core

open Matrix Complex NLQC ClassicalCommunication

section Arithmetic

/-- **Joint versus per-factor rounding.** The joint physical cost
`2 ⌈m log₂ R⌉` of a rank-`R^m` resource is at most `m` times the rounded
single-factor cost `2 ⌈log₂ R⌉`. -/
theorem two_mul_clog_pow_le (R m : ℕ) : 2 * Nat.clog 2 (R ^ m) ≤ m * (2 * Nat.clog 2 R) := by
  have h := NLQC.Math.clog_pow_le_mul 2 R m
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 2 h

/-- **Dimension budget below the physical count:** `⌈2m log₂ R⌉ ≤ 2 ⌈m log₂ R⌉`. -/
theorem clog_pow_two_mul_le_two_mul_clog_pow (R m : ℕ) :
    Nat.clog 2 (R ^ (2 * m)) ≤ 2 * Nat.clog 2 (R ^ m) := by
  rw [mul_comm 2 m, pow_mul]
  exact NLQC.Math.clog_sq_le_two_mul 2 _

/-- **Physical overhead at most one:** `2 ⌈m log₂ R⌉ ≤ ⌈2m log₂ R⌉ + 1`. -/
theorem two_mul_clog_pow_le_clog_pow_two_mul_add_one (R m : ℕ) :
    2 * Nat.clog 2 (R ^ m) ≤ Nat.clog 2 (R ^ (2 * m)) + 1 := by
  rw [mul_comm 2 m, pow_mul]
  exact NLQC.Math.two_mul_clog_le_clog_sq_add_one one_lt_two _

/-- **Joint physical cost, real form.** For `R ≥ 1`,
`2 ⌈m log₂ R⌉ ≤ 2 m log₂ R + 2`. -/
theorem two_mul_clog_pow_le_logb {R : ℕ} (hR : 1 ≤ R) (m : ℕ) :
    ((2 * Nat.clog 2 (R ^ m) : ℕ) : ℝ) ≤ 2 * m * Real.logb 2 R + 2 := by
  have h := NLQC.Math.clog_lt_logb_add_one 2 (Nat.one_le_pow m R hR)
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat] at h
  push_cast
  linarith

/-- **Rank five separates the budgets.** A rank-five resource fits the joint
dimension budget `⌈log₂ 25⌉ = 5`, but needs `⌈log₂ 5⌉ = 3` physical qubits in
each laboratory, `6` in total. -/
theorem physical_rankFive :
    Nat.clog 2 (5 ^ 2) = 5 ∧ 2 * Nat.clog 2 5 = 6 ∧
      2 * Nat.clog 2 5 = Nat.clog 2 (5 ^ 2) + 1 := by
  refine ⟨?_, ?_, NLQC.Math.two_mul_clog_two_five⟩
  · rw [show (5 : ℕ) ^ 2 = 25 by norm_num, NLQC.Math.clog_two_twentyFive]
  · rw [NLQC.Math.clog_two_five]

end Arithmetic

section Physical

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- `U` has an LOSCC implementation (one simultaneous classical round, no
quantum messages) with normalized diamond error at most `ε`, resource entropy
at most `E` bits, and **physical resource qubits** `q_A` at Alice and `q_B` at
Bob: `|R_A| ≤ 2^{q_A}` and `|R_B| ≤ 2^{q_B}`. -/
def HasApproxLOSCCPhys (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (qA qB : ℕ) (ε E : ℝ) : Prop :=
  ∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA) (_ : Fintype σB)
    (_ : DecidableEq ρA) (_ : DecidableEq ρB)
    (P : FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit ιA ιB Unit Unit),
    diamondError P.operationalChannel (adConj U) ≤ ε ∧
      Fintype.card ρA ≤ 2 ^ qA ∧ Fintype.card ρB ≤ 2 ^ qB ∧ resourceEntropy P.resource ≤ E

/-- `U` has an LOSCC implementation with normalized diamond error at most `ε`,
resource entropy at most `E` bits and at most `q` **physical resource qubits**
in total: `q_A + q_B ≤ q` with `q_A` qubits at Alice and `q_B` at Bob
(`HasApproxLOSCCPhys`). This is the resource-qubit count; compare
the joint dimension budget `HasApproxLOSCCQ`. -/
def HasApproxLOSCCPhysQ (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (q : ℕ) (ε E : ℝ) : Prop :=
  ∃ qA qB : ℕ, qA + qB ≤ q ∧ HasApproxLOSCCPhys U qA qB ε E

variable {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}

theorem HasApproxLOSCCPhys.mono {qA qB qA' qB' : ℕ} {ε ε' E E' : ℝ}
    (h : HasApproxLOSCCPhys U qA qB ε E) (hqA : qA ≤ qA') (hqB : qB ≤ qB') (hε : ε ≤ ε')
    (hE : E ≤ E') : HasApproxLOSCCPhys U qA' qB' ε' E' := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hA, hB, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he.trans hε,
    hA.trans (Nat.pow_le_pow_right two_pos hqA), hB.trans (Nat.pow_le_pow_right two_pos hqB),
    hS.trans hE⟩

theorem HasApproxLOSCCPhysQ.mono {q q' : ℕ} {ε ε' E E' : ℝ}
    (h : HasApproxLOSCCPhysQ U q ε E) (hq : q ≤ q') (hε : ε ≤ ε') (hE : E ≤ E') :
    HasApproxLOSCCPhysQ U q' ε' E' := by
  obtain ⟨qA, qB, hle, h⟩ := h
  exact ⟨qA, qB, hle.trans hq, h.mono le_rfl le_rfl hε hE⟩

/-- `q_A` qubits at Alice and `q_B` at Bob are `q_A + q_B` physical qubits. -/
theorem HasApproxLOSCCPhys.toPhysQ {qA qB : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCPhys U qA qB ε E) : HasApproxLOSCCPhysQ U (qA + qB) ε E :=
  ⟨qA, qB, le_rfl, h⟩

/-- **Physical qubits meet the dimension budget:** `|R_A| |R_B| ≤ 2^{q_A + q_B}`,
same protocol. -/
theorem HasApproxLOSCCPhys.toQ {qA qB : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCPhys U qA qB ε E) : HasApproxLOSCCQ U (qA + qB) ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hA, hB, hS⟩ := h
  exact ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he,
    (Nat.mul_le_mul hA hB).trans_eq (pow_add 2 qA qB).symm, hS⟩

/-- **Physical qubits meet the dimension budget:** a physical count `q` is a
dimension budget `q`. -/
theorem HasApproxLOSCCPhysQ.toQ {q : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCPhysQ U q ε E) : HasApproxLOSCCQ U q ε E := by
  obtain ⟨qA, qB, hle, h⟩ := h
  exact h.toQ.mono hle le_rfl le_rfl

/-- **Converse:** a resource on `q_A` and `q_B` physical qubits has Schmidt rank
at most `2^{min(q_A, q_B)}`. -/
theorem HasApproxLOSCCPhys.toRank {qA qB : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCPhys U qA qB ε E) : HasApproxLOSCCS U (2 ^ min qA qB) ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hA, hB, hS⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, ?_, hS⟩
  have hmin := hasQuantumFootprint_min_card P
  change HasFootprint _ P.resource Unit Unit at hmin ⊢
  rw [hasFootprint_iff, Fintype.card_unit, mul_one, mul_one] at hmin ⊢
  refine hmin.trans ?_
  rcases le_total qA qB with hq | hq
  · rw [min_eq_left hq]; exact (min_le_left _ _).trans hA
  · rw [min_eq_right hq]; exact (min_le_right _ _).trans hB

/-- **Schmidt rank `R` costs `⌈log₂ R⌉` physical qubits in each laboratory**
(the `q = 2⌈log₂ R⌉`): the resource is compressed to its Schmidt
support of dimension `r ≤ R` in each laboratory, the local inclusions are
absorbed into the instruments, and the operational channel and the resource
entropy are unchanged (`exists_resource_support_protocol_entropy`). -/
theorem HasApproxLOSCCS.toPhys {R : ℕ} {ε E : ℝ} (h : HasApproxLOSCCS U R ε E) :
    HasApproxLOSCCPhys U (Nat.clog 2 R) (Nat.clog 2 R) ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, he, hfoot, hS⟩ := h
  obtain ⟨Q, hch, hent⟩ := exists_resource_support_protocol_entropy P
  have hr : schmidtRank P.resource ≤ R := by
    have := (hasFootprint_iff R P.resource).mp hfoot
    simpa only [Fintype.card_unit, mul_one] using this
  have hR : schmidtRank P.resource ≤ 2 ^ Nat.clog 2 R := hr.trans (Nat.le_pow_clog one_lt_two R)
  refine ⟨_, _, σA, σB, inferInstance, inferInstance, i3, i4, inferInstance, inferInstance, Q,
    hch ▸ he, ?_, ?_, hent ▸ hS⟩ <;> rw [Fintype.card_fin] <;> exact hR

/-- **Schmidt rank `R` costs `2⌈log₂ R⌉` physical qubits** in total. -/
theorem HasApproxLOSCCS.toPhysQ {R : ℕ} {ε E : ℝ} (h : HasApproxLOSCCS U R ε E) :
    HasApproxLOSCCPhysQ U (2 * Nat.clog 2 R) ε E := by
  rw [two_mul]
  exact h.toPhys.toPhysQ

/-- **Joint compression of a rank-`R^m` resource.** A resource of Schmidt rank
at most `R^m` (for example an `m`-fold product of rank-`R` resources) is
compressed as a whole within each laboratory: `⌈m log₂ R⌉` physical qubits at
Alice and at Bob, `2 ⌈m log₂ R⌉` in total
(`NLQC.Math.natCeil_mul_logb_eq_clog_pow`), never more than the per-factor
`m · 2⌈log₂ R⌉` (`two_mul_clog_pow_le`). -/
theorem HasApproxLOSCCS.toPhys_pow {R m : ℕ} {ε E : ℝ} (h : HasApproxLOSCCS U (R ^ m) ε E) :
    HasApproxLOSCCPhys U (Nat.clog 2 (R ^ m)) (Nat.clog 2 (R ^ m)) ε E :=
  h.toPhys

/-- A Schmidt rank `2^L` resource costs `L` physical qubits in each laboratory. -/
theorem HasApproxLOSCCS.toPhys_two_pow {L : ℕ} {ε E : ℝ} (h : HasApproxLOSCCS U (2 ^ L) ε E) :
    HasApproxLOSCCPhys U L L ε E := by
  simpa only [Nat.clog_pow _ _ one_lt_two] using h.toPhys

/-- `2 ⌈log₂ ⌊√(2^q)⌋⌉ ≤ q + 1`. -/
theorem two_mul_clog_sqrt_two_pow_le (q : ℕ) : 2 * Nat.clog 2 (Nat.sqrt (2 ^ q)) ≤ q + 1 := by
  have h1 := NLQC.Math.two_mul_clog_le_clog_sq_add_one one_lt_two (Nat.sqrt (2 ^ q))
  have h2 : Nat.clog 2 (Nat.sqrt (2 ^ q) ^ 2) ≤ q :=
    Nat.clog_le_of_le_pow (Nat.sqrt_le' _)
  omega

/-- **Dimension budget to physical qubits, overhead at most one.** A protocol
within the joint dimension budget `q` gives one, with the same error and
entropy, on at most `q + 1` physical qubits: `⌈log₂ ⌊√(2^q)⌋⌉` in each
laboratory. The overhead can be needed (`physical_rankFive`). -/
theorem HasApproxLOSCCQ.toPhysQ {q : ℕ} {ε E : ℝ} (h : HasApproxLOSCCQ U q ε E) :
    HasApproxLOSCCPhysQ U (q + 1) ε E :=
  h.toRank.toPhysQ.mono (two_mul_clog_sqrt_two_pow_le q) le_rfl le_rfl

end Physical

end NLQC.Core
