module

public import NLQC.Papers.EscolaFarrasSpeelmanConstrained.ThreeBases
public import NLQC.Core.Protocols.SixStateLevelOneGame
public import NLQC.Core.Protocols.SixStateLevelOneCheckLine
public import NLQC.Core.Protocols.SixStateLevelOnePrimal

@[expose] public section

/-!
# Escolà-Farràs–Speelman, `result:3_bases`: the first SDP level, certified
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanConstrained

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.LossBB84
  NLQC.Core.LossMultiBasis NLQC.Core.ConstrainedGame NLQC.Core.SixStateLevelOne
open scoped ComplexOrder

theorem lineCert_den : (lineCert.den : ℝ) = 24 := by
  simp [Cert.den, lineCert]

/-- **The first-level line**: every admissible point has `objective ≤ 19/24 - (2/3)(1 - η)`. -/
theorem level_one_le_line {M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ} {η : ℝ}
    (h : Admissible M η) : objective M ≤ 19 / 24 - 2 / 3 * (1 - η) := by
  have := lineCert.objective_le (by decide) (by decide) lineCert_check lineCert_psd h
  rw [lineCert_den] at this
  simp only [lineCert] at this
  norm_num at this ⊢
  linarith

/-- **`result:3_bases`, a certified supporting line**: at response rate at most `η`,
`mean Correct ≤ 19/24 - (2/3)(1 - η)`; tangent to the first-level value at `η = 3/4` (`5/8`). -/
theorem result_3_bases_line_level_one {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB]
    [DecidableEq HB] (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ 19 / 24 - 2 / 3 * (1 - η) := by
  have := lineCert.value_le_of_respAtMost (by decide) (by decide) lineCert_check lineCert_psd P Q
    hρ hρ1 hresp
  rw [lineCert_den] at this
  simp only [lineCert] at this
  norm_num at this ⊢
  linarith

/-- The claimed value at the vertex: `threeBasesCurve (2/3) = (1 + 1/√2)/3`. -/
theorem threeBasesCurve_two_thirds :
    threeBasesCurve (2 / 3) = (1 + (Real.sqrt 2)⁻¹) / 3 := by
  have h : ¬ ((2 : ℝ) / 3 < 2 / 3) := lt_irrefl _
  simp only [threeBasesCurve, h, ite_false]
  rw [inv_sqrt_two_eq_half, inv_sqrt_three_eq_third]
  ring

/-- **The first-level value at `η = 3/4` is exactly `5/8`**: `5/8` bounds every admissible point
(`level_one_le_line`) and is attained by `primalM`. -/
theorem level_one_value_three_quarters :
    IsGreatest {t | ∃ M, Admissible M (3 / 4) ∧ objective M = t} (5 / 8) := by
  refine ⟨⟨primalM, admissible_primalM, objective_primalM⟩, ?_⟩
  rintro t ⟨M, hM, rfl⟩
  have := level_one_le_line hM
  norm_num at this ⊢
  linarith

/-- The claimed curve at `η = 3/4` lies below `5/8`:
`threeBasesCurve (3/4) = 3/8 + √2/8 + √3/24 ≈ 0.62395`. -/
theorem threeBasesCurve_three_quarters_lt : threeBasesCurve (3 / 4) < 5 / 8 := by
  have h : ¬ ((3 : ℝ) / 4 < 2 / 3) := by norm_num
  simp only [threeBasesCurve, h, ite_false]
  rw [inv_sqrt_two_eq_half, inv_sqrt_three_eq_third]
  have h2 : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 : Real.sqrt 3 < 17321 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith

/-- **Discrepancy with the source** (`result:3_bases`, "level `k = 1` for `η ∈ [2/3, 1]`"): the
first-level SDP has a feasible point at `η = 3/4`, without mismatch, whose objective `5/8`
exceeds the claimed curve. -/
theorem level_one_exceeds_curve :
    ∃ M, Admissible M (3 / 4) ∧ mismatch M = 0 ∧ threeBasesCurve (3 / 4) < objective M :=
  ⟨primalM, admissible_primalM, mismatch_primalM,
    objective_primalM ▸ threeBasesCurve_three_quarters_lt⟩

end NLQC.Papers.EscolaFarrasSpeelmanConstrained
