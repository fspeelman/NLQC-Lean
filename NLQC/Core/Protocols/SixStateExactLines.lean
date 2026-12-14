module

public import NLQC.Core.Protocols.SixStateExactCheckAF
public import NLQC.Core.Protocols.SixStateExactCheckAP
public import NLQC.Core.Protocols.SixStateExactCheckBF0
public import NLQC.Core.Protocols.SixStateExactCheckBF1
public import NLQC.Core.Protocols.SixStateExactCheckBP

@[expose] public section

/-!
# The two supporting lines of the six-state curve, exactly
-/

namespace NLQC.Core.SixStateLevelTwo

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core.ConstrainedGame
  NLQC.Core.LossMultiBasis NLQC.Core.LossBB84
open scoped ComplexOrder

set_option maxRecDepth 100000

/-- **The fiber identity of the rational part of `exactA`.** -/
theorem exactA_c0_fibOk : exactA.c0.FibOk := by
  unfold Cert.FibOk
  intro HA HB _ _ _ _ P Q
  have e0 := sum_wt_of_nf_eq P Q exactA_c0_chunk0
  have e1 := sum_wt_of_nf_eq P Q exactA_c0_chunk1
  have e2 := sum_wt_of_nf_eq P Q exactA_c0_chunk2
  have e3 := sum_wt_of_nf_eq P Q exactA_c0_chunk3
  have e4 := sum_wt_of_nf_eq P Q exactA_c0_chunk4
  have e5 := sum_wt_of_nf_eq P Q exactA_c0_chunk5
  have em := sum_wt_eq_of_nf_eq P Q exactA_c0_merge
  simp only [List.map_append, List.sum_append] at em
  have s1 := exactA.c0.sum_ents_split (wt P Q) (lo := 0) (mid := 10) (hi := 61) (by norm_num)
    (by norm_num)
  have s2 := exactA.c0.sum_ents_split (wt P Q) (lo := 10) (mid := 20) (hi := 61) (by norm_num)
    (by norm_num)
  have s3 := exactA.c0.sum_ents_split (wt P Q) (lo := 20) (mid := 30) (hi := 61) (by norm_num)
    (by norm_num)
  have s4 := exactA.c0.sum_ents_split (wt P Q) (lo := 30) (mid := 40) (hi := 61) (by norm_num)
    (by norm_num)
  have s5 := exactA.c0.sum_ents_split (wt P Q) (lo := 40) (mid := 50) (hi := 61) (by norm_num)
    (by norm_num)
  rw [exactA_m, ← em, ← s1, ← s2, ← s3, ← s4, ← s5, e0, e1, e2, e3, e4, e5]
  simp only [add_assoc]

/-- **The fiber identity of the `√2` part of `exactA`.** -/
theorem exactA_c1_fibOk : exactA.c1.FibOk := by
  unfold Cert.FibOk
  intro HA HB _ _ _ _ P Q
  have e0 := sum_wt_of_nf_eq P Q exactA_c1_chunk0
  have e1 := sum_wt_of_nf_eq P Q exactA_c1_chunk1
  have e2 := sum_wt_of_nf_eq P Q exactA_c1_chunk2
  have e3 := sum_wt_of_nf_eq P Q exactA_c1_chunk3
  have e4 := sum_wt_of_nf_eq P Q exactA_c1_chunk4
  have e5 := sum_wt_of_nf_eq P Q exactA_c1_chunk5
  have em := sum_wt_eq_of_nf_eq P Q exactA_c1_merge
  simp only [List.map_append, List.sum_append] at em
  have hm : exactA.c1.m = 61 := exactA_m
  have s1 := exactA.c1.sum_ents_split (wt P Q) (lo := 0) (mid := 10) (hi := 61) (by norm_num)
    (by norm_num)
  have s2 := exactA.c1.sum_ents_split (wt P Q) (lo := 10) (mid := 20) (hi := 61) (by norm_num)
    (by norm_num)
  have s3 := exactA.c1.sum_ents_split (wt P Q) (lo := 20) (mid := 30) (hi := 61) (by norm_num)
    (by norm_num)
  have s4 := exactA.c1.sum_ents_split (wt P Q) (lo := 30) (mid := 40) (hi := 61) (by norm_num)
    (by norm_num)
  have s5 := exactA.c1.sum_ents_split (wt P Q) (lo := 40) (mid := 50) (hi := 61) (by norm_num)
    (by norm_num)
  rw [hm, ← em, ← s1, ← s2, ← s3, ← s4, ← s5, e0, e1, e2, e3, e4, e5]
  simp only [add_assoc]

theorem exactA_kappa : exactA.kappa = 1 + Real.sqrt 2 := by
  rw [ExactCert.kappa, show exactA.kap0 = 123145302310912 from rfl,
    show exactA.kap1 = 123145302310912 from rfl, show exactA.half = 61572651155456 from rfl]
  push_cast
  field_simp
  ring

theorem exactA_lambda : exactA.lambda = (Real.sqrt 2)⁻¹ := by
  rw [ExactCert.lambda, show exactA.lam0 = 0 from rfl, show exactA.lam1 = 61572651155456 from rfl,
    show exactA.half = 61572651155456 from rfl]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  push_cast
  field_simp
  linarith

section Bounds

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
  {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}

/-- **The first supporting line, exactly**: for every finite strategy with arbitrary POVMs,
`Σ_x Pr_x[Correct] + (1/√2) Σ_x Pr_x[⊥, ⊥] ≤ 1 + √2`. -/
theorem sixState_line_first_exact (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ + (Real.sqrt 2)⁻¹ * ∑ x, lossBoth (P x) (Q x) ρ ≤
      1 + Real.sqrt 2 := by
  have h := exactA.sum_corr_add_lam_both_le (by decide) exactA_words exactA_psdOk exactA_c0_fibOk
    exactA_c1_fibOk P Q hρ hρ1
  rwa [exactA_kappa, exactA_lambda] at h

/-- **The first supporting line as a value bound**: at response rate at most `η`,
`mean Correct ≤ (1 + √2)/3 - (1 - η)/√2`. -/
theorem sixState_value_le_line_first_exact (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤
      (1 + Real.sqrt 2) / 3 - (Real.sqrt 2)⁻¹ * (1 - η) := by
  have h := exactA.value_le_of_respAtMost (by decide) (by rw [exactA_lambda]; positivity)
    exactA_words exactA_psdOk exactA_c0_fibOk exactA_c1_fibOk P Q hρ hρ1 hresp
  rwa [exactA_kappa, exactA_lambda] at h

end Bounds

/-! ### The second supporting line (over `ℚ(√2, √3)`) -/

theorem exactB_c00_fibOk : exactB.c00.FibOk := by
  unfold Cert.FibOk
  intro HA HB _ _ _ _ P Q
  have e0 := sum_wt_of_nf_eq P Q exactB_c00_chunk0
  have e1 := sum_wt_of_nf_eq P Q exactB_c00_chunk1
  have e2 := sum_wt_of_nf_eq P Q exactB_c00_chunk2
  have e3 := sum_wt_of_nf_eq P Q exactB_c00_chunk3
  have e4 := sum_wt_of_nf_eq P Q exactB_c00_chunk4
  have e5 := sum_wt_of_nf_eq P Q exactB_c00_chunk5
  have em := sum_wt_eq_of_nf_eq P Q exactB_c00_merge
  simp only [List.map_append, List.sum_append] at em
  have hm : exactB.c00.m = 61 := exactB_m
  have s1 := exactB.c00.sum_ents_split (wt P Q) (lo := 0) (mid := 10) (hi := 61) (by norm_num)
    (by norm_num)
  have s2 := exactB.c00.sum_ents_split (wt P Q) (lo := 10) (mid := 20) (hi := 61) (by norm_num)
    (by norm_num)
  have s3 := exactB.c00.sum_ents_split (wt P Q) (lo := 20) (mid := 30) (hi := 61) (by norm_num)
    (by norm_num)
  have s4 := exactB.c00.sum_ents_split (wt P Q) (lo := 30) (mid := 40) (hi := 61) (by norm_num)
    (by norm_num)
  have s5 := exactB.c00.sum_ents_split (wt P Q) (lo := 40) (mid := 50) (hi := 61) (by norm_num)
    (by norm_num)
  rw [hm, ← em, ← s1, ← s2, ← s3, ← s4, ← s5, e0, e1, e2, e3, e4, e5]
  simp only [add_assoc]

theorem exactB_c10_fibOk : exactB.c10.FibOk := by
  unfold Cert.FibOk
  intro HA HB _ _ _ _ P Q
  have e0 := sum_wt_of_nf_eq P Q exactB_c10_chunk0
  have e1 := sum_wt_of_nf_eq P Q exactB_c10_chunk1
  have e2 := sum_wt_of_nf_eq P Q exactB_c10_chunk2
  have e3 := sum_wt_of_nf_eq P Q exactB_c10_chunk3
  have e4 := sum_wt_of_nf_eq P Q exactB_c10_chunk4
  have e5 := sum_wt_of_nf_eq P Q exactB_c10_chunk5
  have em := sum_wt_eq_of_nf_eq P Q exactB_c10_merge
  simp only [List.map_append, List.sum_append] at em
  have hm : exactB.c10.m = 61 := exactB_m
  have s1 := exactB.c10.sum_ents_split (wt P Q) (lo := 0) (mid := 10) (hi := 61) (by norm_num)
    (by norm_num)
  have s2 := exactB.c10.sum_ents_split (wt P Q) (lo := 10) (mid := 20) (hi := 61) (by norm_num)
    (by norm_num)
  have s3 := exactB.c10.sum_ents_split (wt P Q) (lo := 20) (mid := 30) (hi := 61) (by norm_num)
    (by norm_num)
  have s4 := exactB.c10.sum_ents_split (wt P Q) (lo := 30) (mid := 40) (hi := 61) (by norm_num)
    (by norm_num)
  have s5 := exactB.c10.sum_ents_split (wt P Q) (lo := 40) (mid := 50) (hi := 61) (by norm_num)
    (by norm_num)
  rw [hm, ← em, ← s1, ← s2, ← s3, ← s4, ← s5, e0, e1, e2, e3, e4, e5]
  simp only [add_assoc]

theorem exactB_c01_fibOk : exactB.c01.FibOk := by
  unfold Cert.FibOk
  intro HA HB _ _ _ _ P Q
  have e0 := sum_wt_of_nf_eq P Q exactB_c01_chunk0
  have e1 := sum_wt_of_nf_eq P Q exactB_c01_chunk1
  have e2 := sum_wt_of_nf_eq P Q exactB_c01_chunk2
  have e3 := sum_wt_of_nf_eq P Q exactB_c01_chunk3
  have e4 := sum_wt_of_nf_eq P Q exactB_c01_chunk4
  have e5 := sum_wt_of_nf_eq P Q exactB_c01_chunk5
  have em := sum_wt_eq_of_nf_eq P Q exactB_c01_merge
  simp only [List.map_append, List.sum_append] at em
  have hm : exactB.c01.m = 61 := exactB_m
  have s1 := exactB.c01.sum_ents_split (wt P Q) (lo := 0) (mid := 10) (hi := 61) (by norm_num)
    (by norm_num)
  have s2 := exactB.c01.sum_ents_split (wt P Q) (lo := 10) (mid := 20) (hi := 61) (by norm_num)
    (by norm_num)
  have s3 := exactB.c01.sum_ents_split (wt P Q) (lo := 20) (mid := 30) (hi := 61) (by norm_num)
    (by norm_num)
  have s4 := exactB.c01.sum_ents_split (wt P Q) (lo := 30) (mid := 40) (hi := 61) (by norm_num)
    (by norm_num)
  have s5 := exactB.c01.sum_ents_split (wt P Q) (lo := 40) (mid := 50) (hi := 61) (by norm_num)
    (by norm_num)
  rw [hm, ← em, ← s1, ← s2, ← s3, ← s4, ← s5, e0, e1, e2, e3, e4, e5]
  simp only [add_assoc]

theorem exactB_c11_fibOk : exactB.c11.FibOk := by
  unfold Cert.FibOk
  intro HA HB _ _ _ _ P Q
  have e0 := sum_wt_of_nf_eq P Q exactB_c11_chunk0
  have e1 := sum_wt_of_nf_eq P Q exactB_c11_chunk1
  have e2 := sum_wt_of_nf_eq P Q exactB_c11_chunk2
  have e3 := sum_wt_of_nf_eq P Q exactB_c11_chunk3
  have e4 := sum_wt_of_nf_eq P Q exactB_c11_chunk4
  have e5 := sum_wt_of_nf_eq P Q exactB_c11_chunk5
  have em := sum_wt_eq_of_nf_eq P Q exactB_c11_merge
  simp only [List.map_append, List.sum_append] at em
  have hm : exactB.c11.m = 61 := exactB_m
  have s1 := exactB.c11.sum_ents_split (wt P Q) (lo := 0) (mid := 10) (hi := 61) (by norm_num)
    (by norm_num)
  have s2 := exactB.c11.sum_ents_split (wt P Q) (lo := 10) (mid := 20) (hi := 61) (by norm_num)
    (by norm_num)
  have s3 := exactB.c11.sum_ents_split (wt P Q) (lo := 20) (mid := 30) (hi := 61) (by norm_num)
    (by norm_num)
  have s4 := exactB.c11.sum_ents_split (wt P Q) (lo := 30) (mid := 40) (hi := 61) (by norm_num)
    (by norm_num)
  have s5 := exactB.c11.sum_ents_split (wt P Q) (lo := 40) (mid := 50) (hi := 61) (by norm_num)
    (by norm_num)
  rw [hm, ← em, ← s1, ← s2, ← s3, ← s4, ← s5, e0, e1, e2, e3, e4, e5]
  simp only [add_assoc]

theorem exactB_fibOk : exactB.FibOk :=
  ⟨exactB_c00_fibOk, exactB_c10_fibOk, exactB_c01_fibOk, exactB_c11_fibOk⟩

theorem exactB_kap :
    exactB.kap = (((3 * exactB.half : ℕ) : ℤ), 0, ((exactB.half : ℕ) : ℤ), 0) := by
  decide +kernel

theorem exactB_lam :
    exactB.lam = (((exactB.half : ℕ) : ℤ), -((exactB.half : ℕ) : ℤ), ((exactB.half : ℕ) : ℤ), 0) := by
  decide +kernel

theorem exactB_half_pos : 0 < exactB.half := by decide +kernel

theorem exactB_kappa : exactB.kappa = (3 + Real.sqrt 3) / 2 := by
  have hh : (0 : ℝ) < exactB.half := by exact_mod_cast exactB_half_pos
  rw [ExactCertQ4.kappa, ExactCertQ4.kapR, q4Val, exactB_kap]
  push_cast
  field_simp
  ring

theorem exactB_lambda : exactB.lambda = (1 - Real.sqrt 2 + Real.sqrt 3) / 2 := by
  have hh : (0 : ℝ) < exactB.half := by exact_mod_cast exactB_half_pos
  rw [ExactCertQ4.lambda, ExactCertQ4.lamR, q4Val, exactB_lam]
  push_cast
  field_simp
  ring

theorem exactB_lambda_nonneg : 0 ≤ exactB.lambda := by
  rw [exactB_lambda]
  have h2 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
  linarith

section BoundsB

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
  {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}

/-- **The second supporting line, exactly**: for every finite strategy with arbitrary POVMs,
`Σ_x Pr_x[Correct] + ((1 - √2 + √3)/2) Σ_x Pr_x[⊥, ⊥] ≤ (3 + √3)/2`. -/
theorem sixState_line_second_exact (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ +
        (1 - Real.sqrt 2 + Real.sqrt 3) / 2 * ∑ x, lossBoth (P x) (Q x) ρ ≤
      (3 + Real.sqrt 3) / 2 := by
  have h := exactB.sum_corr_add_lam_both_le exactB_half_pos exactB_words exactB_psdOk exactB_fibOk
    P Q hρ hρ1
  rwa [exactB_kappa, exactB_lambda] at h

/-- **The second supporting line as a value bound**: at response rate at most `η`,
`mean Correct ≤ (3 + √3)/6 - ((1 - √2 + √3)/2)(1 - η)`. -/
theorem sixState_value_le_line_second_exact (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤
      (3 + Real.sqrt 3) / 2 / 3 - (1 - Real.sqrt 2 + Real.sqrt 3) / 2 * (1 - η) := by
  have h := exactB.value_le_of_respAtMost exactB_half_pos exactB_lambda_nonneg exactB_words
    exactB_psdOk exactB_fibOk P Q hρ hρ1 hresp
  rwa [exactB_kappa, exactB_lambda] at h

end BoundsB

end NLQC.Core.SixStateLevelTwo
