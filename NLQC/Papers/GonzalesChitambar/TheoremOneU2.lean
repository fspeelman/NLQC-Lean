module

public import NLQC.Papers.GonzalesChitambar.U2Weights
public import NLQC.Core.Protocols.FiniteGroupRandom
public import NLQC.Core.Unitaries.Cartan

@[expose] public section

/-!
# Gonzales–Chitambar, Theorem 1 by protocol U2
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-- **[GC, Theorem 1]**, as a statement: for every two-qubit unitary `U` and
`N ≥ 1` there is an LOSCC protocol with `8N + 1` Bell pairs (Schmidt rank
`2^(8N+1)`) and normalized diamond error at most `1 − (1 − 2^{-N})³`. -/
def TwoQubitBound : Prop :=
  ∀ U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ, ∀ N : ℕ, 1 ≤ N →
    HasApproxLOSCC U (2 ^ (8 * N + 1)) (1 - (1 - (2 : ℝ)⁻¹ ^ N) ^ 3)

set_option synthInstance.maxSize 8192 in
/-- **Protocol U2 with heralded failure**: for all angles, `N ≥ 1` rounds per rotation and
local unitaries before and after, normalized diamond error `≤ 1 - (1 - 2^{-N})³` with
`8N + 1` Bell pairs. -/
theorem gcProtocolU2_hasApproxLOSCC {N : ℕ} (hN : 1 ≤ N) (α β γ : ℝ)
    {VA VB WA WB : Matrix (Fin 2) (Fin 2) ℂ}
    (hVA : VA ∈ unitaryGroup (Fin 2) ℂ) (hVB : VB ∈ unitaryGroup (Fin 2) ℂ)
    (hWA : WA ∈ unitaryGroup (Fin 2) ℂ) (hWB : WB ∈ unitaryGroup (Fin 2) ℂ) :
    HasApproxLOSCC ((VA ⊗ₖ VB) * gcM α β γ * (WA ⊗ₖ WB)) (2 ^ (8 * N + 1))
      (1 - (1 - (2 : ℝ)⁻¹ ^ N) ^ 3) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := (gcProtocolU2 α β γ M).hasApproxLOSCC_local_of_success
    (gcM_mem_unitaryGroup α β γ) (fun x y => gcU2Ok M x y)
    (fun x y hxy => gcProtocolU2_branch_of_ok x y (Or.inr hxy.1) (Or.inr hxy.2.1)
      (Or.inr hxy.2.2)) (gcProtocolU2_succWeight α β γ M) hVA hVB hWA hWB
  have hcard : Fintype.card
      ((((Fin 2 × (labIterType Unit (Fin 2 × Fin 2) M × Fin 2 × Fin 2) × Unit) ×
            (labIterType Unit (Fin 2 × Fin 2) M × Fin 2 × Fin 2) × Unit) ×
          labIterType (Fin 2) ((Fin 2 × Fin 2) × Fin 2 × Fin 2) M × Fin 2 × Fin 2) ×
        Unit × Fin 2) = 2 ^ (8 * (M + 1) + 1) := by
    simp only [Fintype.card_prod, card_labIterType, Fintype.card_unit, Fintype.card_fin]
    have h4 : ((2 : ℕ) * 2) ^ M = 2 ^ (2 * M) := by rw [pow_mul]; norm_num
    have h16 : ((2 : ℕ) * 2 * (2 * 2)) ^ M = 2 ^ (4 * M) := by rw [pow_mul]; norm_num
    rw [h4, h16]
    ring
  rw [hcard] at h
  refine HasApproxLOSCC.mono h (le_of_eq ?_)
  rw [inv_pow, one_div, inv_pow]

/-- **[GC, Theorem 1] holds by GC's own protocol U2**: every two-qubit unitary, `N ≥ 1`,
Schmidt rank `2^{8N+1}` (`8N + 1` Bell pairs), normalized diamond error `1 - (1 - 2^{-N})³`
(full error `2(1 - p)`, GC's Eq. (10)). -/
theorem twoQubitBound_U2 : TwoQubitBound := by
  intro U hU N hN
  obtain ⟨A₁, B₁, A₂, B₂, φ, a, b, c, hA₁, hB₁, hA₂, hB₂, rfl⟩ := cartan_decomposition hU
  have hM : cartanCore a b c = gcM (2 * a) (2 * b) (2 * c) := by
    rw [gcM_eq_cartanCore]; congr 1 <;> ring
  rw [hM]
  exact (gcProtocolU2_hasApproxLOSCC hN _ _ _ hA₁ hB₁ hA₂ hB₂).smul
    (Complex.norm_exp_ofReal_mul_I φ)

end NLQC.Papers.GonzalesChitambar
