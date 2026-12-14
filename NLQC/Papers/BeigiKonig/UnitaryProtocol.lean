module

public import NLQC.Core.PBT.PortBasedProtocol
public import NLQC.Core.Unitaries.TwoQubitCore

@[expose] public section

/-!
# Beigi–König, Theorem III.1(ii) by the protocol `π_N(U)`
-/

namespace NLQC.Papers.BeigiKonig

open Matrix NLQC NLQC.Core NLQC.Core.PortBased

/-- [BK]'s entanglement cost `n (1 + 3 · 2^{8n+4}/ε²)` (ebits) for `n + n` qubits
at full diamond error `ε`. -/
noncomputable def bkCost (n : ℕ) (ε : ℝ) : ℝ := n * (1 + 3 * 2 ^ (8 * n + 4) / ε ^ 2)

/-- **[BK, Theorem III.1(ii)]**, as a statement: every unitary on `n + n` qubits
has an LOSCC protocol with full diamond error `≤ ε` (normalized `ε/2`) and a
resource of Schmidt rank `R` with `log₂ R ≤ bkCost n ε`. -/
def UnitaryBound : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε ≤ 2 →
    ∀ {U : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ},
      U ∈ unitaryGroup (Fin (2 ^ n) × Fin (2 ^ n)) ℂ →
      ∃ R : ℕ, HasApproxLOSCCEnv U R (ε / 2) ∧ Real.logb 2 R ≤ bkCost n ε

/-- The Schmidt rank of `π_N(U)` on `n + n` qubits: `2^{nN} · 2^n · 4^{nN}`. -/
theorem bkRank_eq (n N : ℕ) :
    Fintype.card (Fin (2 ^ n)) ^ N * Fintype.card (Fin (2 ^ n)) *
      (Fintype.card (Fin (2 ^ n)) * Fintype.card (Fin (2 ^ n))) ^ N = 2 ^ (n * (1 + 3 * N)) := by
  simp only [Fintype.card_fin, ← pow_add, ← pow_mul]
  congr 1
  ring

/-- **[BK]'s resource count**: `log₂` of the Schmidt rank of `π_N(U)` is `n (1 + 3N)` ebits. -/
theorem logb_bkRank (n N : ℕ) :
    Real.logb 2 ((Fintype.card (Fin (2 ^ n)) ^ N * Fintype.card (Fin (2 ^ n)) *
      (Fintype.card (Fin (2 ^ n)) * Fintype.card (Fin (2 ^ n))) ^ N : ℕ) : ℝ) =
        n * (1 + 3 * N) := by
  rw [bkRank_eq]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  push_cast
  ring

theorem card_mul_card_fin (n : ℕ) :
    ((Fintype.card (Fin (2 ^ n)) * Fintype.card (Fin (2 ^ n)) : ℕ) : ℝ) ^ 2 =
      (2 : ℝ) ^ (4 * n) := by
  simp only [Fintype.card_fin]
  push_cast
  rw [← pow_add, ← pow_mul]
  ring_nf

/-- **`π_N(U)` with `N = ⌈2^{8n+2}/ε²⌉` ports**: full diamond error `≤ ε` (normalized `ε/2`). -/
theorem hasApproxLOSCCEnv_bkProtocol_sqrt (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    {U : Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin (2 ^ n) × Fin (2 ^ n)) ℂ}
    (hU : U ∈ unitaryGroup (Fin (2 ^ n) × Fin (2 ^ n)) ℂ) :
    HasApproxLOSCCEnv U (2 ^ (n * (1 + 3 * ⌈(2 : ℝ) ^ (8 * n + 2) / ε ^ 2⌉₊))) (ε / 2) := by
  set N := ⌈(2 : ℝ) ^ (8 * n + 2) / ε ^ 2⌉₊ with hNdef
  have hx : 0 < (2 : ℝ) ^ (8 * n + 2) / ε ^ 2 := by positivity
  have hNx : (2 : ℝ) ^ (8 * n + 2) / ε ^ 2 ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le hx hNx)
  have h := hasApproxLOSCCEnv_portBased (α := Fin (2 ^ n)) (β := Fin (2 ^ n)) hU hN
  rw [bkRank_eq, card_mul_card_fin] at h
  refine h.mono le_rfl ?_
  have hsq : (2 : ℝ) ^ (4 * n + 1) / ε ≤ √N := by
    rw [show (2 : ℝ) ^ (4 * n + 1) / ε = √(((2 : ℝ) ^ (4 * n + 1) / ε) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    calc ((2 : ℝ) ^ (4 * n + 1) / ε) ^ 2 = (2 : ℝ) ^ (8 * n + 2) / ε ^ 2 := by
          rw [div_pow, ← pow_mul]; ring_nf
      _ ≤ (N : ℝ) := hNx
  have hpos : 0 < (2 : ℝ) ^ (4 * n + 1) / ε := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hsq)]
  calc (2 : ℝ) ^ (4 * n) = ε / 2 * ((2 : ℝ) ^ (4 * n + 1) / ε) := by
        field_simp; ring
    _ ≤ ε / 2 * √N := by gcongr

theorem logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **[BK, Theorem III.1(ii)] holds by [BK]'s own protocol `π_N(U)`**, with
`N = ⌈2^{8n+2}/ε²⌉ ≤ 2^{8n+4}/ε²` ports (the printed `N = 2^{8n+4}/ε²` is not an integer). -/
theorem unitaryBound_portBased : UnitaryBound := by
  intro n _ ε hε hε2 U hU
  set N := ⌈(2 : ℝ) ^ (8 * n + 2) / ε ^ 2⌉₊ with hNdef
  refine ⟨_, hasApproxLOSCCEnv_bkProtocol_sqrt n hε hU, ?_⟩
  rw [logb_two_pow_nat, bkCost]
  have hx1 : 1 ≤ (2 : ℝ) ^ (8 * n + 2) / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc ε ^ 2 ≤ 2 ^ 2 := by gcongr
      _ ≤ 2 ^ (8 * n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hN : (N : ℝ) ≤ (2 : ℝ) ^ (8 * n + 4) / ε ^ 2 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ (8 * n + 2) / ε ^ 2 by positivity)
    have h4 : (2 : ℝ) ^ (8 * n + 4) / ε ^ 2 = 4 * ((2 : ℝ) ^ (8 * n + 2) / ε ^ 2) := by
      rw [show 8 * n + 4 = (8 * n + 2) + 2 by ring, pow_add]; ring
    rw [h4]; linarith
  push_cast
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (3 : ℝ) * N ≤ 3 * 2 ^ (8 * n + 4) / ε ^ 2 := by rw [mul_div_assoc]; linarith
  nlinarith

end NLQC.Papers.BeigiKonig
