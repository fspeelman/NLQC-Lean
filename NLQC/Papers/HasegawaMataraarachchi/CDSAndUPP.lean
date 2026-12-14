module

public import NLQC.Papers.HasegawaMataraarachchi.SignRankRouting
public import NLQC.Core.CDQS.CDSRoute
public import NLQC.Math.UnboundedError

@[expose] public section

/-!
# Hasegawa–Mataraarachchi: `cor:cds` and the `UPP^cc` forms
-/

namespace NLQC.Papers.HasegawaMataraarachchi

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- **`lem:upp-signrank`** (Paturi–Simon, `c = 3`): `log₂ signrank(S_f) ≥ UPP(f) - 3`. -/
theorem lem_upp_signrank (f : X → Y → Bool) :
    (NLQC.Math.upp f : ℝ) - 3 ≤ Real.logb 2 (NLQC.Math.signRank f) := by
  have := NLQC.Math.upp_le_logb_signRank_add_three f
  linarith

/-- The converse half of Paturi–Simon: `log₂ signrank(S_f) ≤ UPP(f)`. -/
theorem lem_upp_signrank_converse (f : X → Y → Bool) :
    Real.logb 2 (NLQC.Math.signRank f) ≤ NLQC.Math.upp f :=
  NLQC.Math.logb_signRank_le_upp f

/-- `log₂ s - 1 ≤ log₂ max(1, s - 1)` for every natural `s` (`log₂ 0 = 0`). -/
theorem logb_sub_one_le_logb_max (s : ℕ) :
    Real.logb 2 s - 1 ≤ Real.logb 2 (max 1 ((s : ℝ) - 1)) := by
  have h0 : 0 ≤ Real.logb 2 (max 1 ((s : ℝ) - 1)) :=
    Real.logb_nonneg (by norm_num) (le_max_left _ _)
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s
    · simp only [Nat.cast_zero, Real.logb_zero] at h0 ⊢; linarith
    · simp only [Nat.cast_one, Real.logb_one] at h0 ⊢; linarith
  · have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    have hle : (s : ℝ) / 2 ≤ max 1 ((s : ℝ) - 1) := le_trans (by linarith) (le_max_right _ _)
    have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
      at hmono
    exact hmono

/-- `UPP(f) - 4 ≤ log₂ max(1, signrank(S_f) - 1)`. -/
theorem upp_sub_four_le (f : X → Y → Bool) :
    (NLQC.Math.upp f : ℝ) - 4 ≤ Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) := by
  have := lem_upp_signrank f
  have := logb_sub_one_le_logb_max (NLQC.Math.signRank f)
  linarith

/-! ### `cor:upp-ip`, first part -/

/-- **`cor:upp-ip`** for `FR₀`: `log₂ d_E ≥ ¼ UPP(f) - 1`. -/
theorem cor_upp_ip_upp_FRzero {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    (NLQC.Math.upp f : ℝ) / 4 - 1 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := FRzero_ge hP
  have := upp_sub_four_le f
  linarith

/-- **`cor:upp-ip`** for `FR₁`. -/
theorem cor_upp_ip_upp_FRone {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f (1 / 20) 0) :
    (NLQC.Math.upp f : ℝ) / 4 - 1 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := FRone_ge hP
  have := upp_sub_four_le f
  linarith

/-- **`cor:upp-ip`** for `pFR`. -/
theorem cor_upp_ip_upp_pFR {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f 0 0) :
    (NLQC.Math.upp f : ℝ) / 4 - 1 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := pFR_ge hP
  have := upp_sub_four_le f
  linarith

/-! ### `cor:fbb84`, `UPP^cc` form -/

/-- **`cor:fbb84`, `UPP` form, `FBB84₀`** (`ε < 1/2`): `log₂ d_E ≥ ¼ UPP(f) - 5/4`. -/
theorem cor_fbb84_upp_zero {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hP : IsBB84Correct P f 0 ε) (hε : ε < 1 / 2) :
    (NLQC.Math.upp f : ℝ) / 4 - 5 / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := cor_fbb84_zero hP hε
  have := upp_sub_four_le f
  linarith

/-- **`cor:fbb84`, `UPP` form, `FBB84₁`.** -/
theorem cor_fbb84_upp_one {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hP : IsBB84Correct P f ε 0) (hε : ε < 1 / 2) :
    (NLQC.Math.upp f : ℝ) / 4 - 5 / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := cor_fbb84_one hP hε
  have := upp_sub_four_le f
  linarith

/-- **`cor:fbb84`, `UPP` form, `pFBB84`.** -/
theorem cor_fbb84_upp_exact {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsBB84Correct P f 0 0) :
    (NLQC.Math.upp f : ℝ) / 4 - 5 / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := cor_fbb84_exact hP
  have := upp_sub_four_le f
  linarith

/-! ### `cor:cds` -/

/-- **`cor:cds` for `ppCDS`**: an `η`-correct (`η < 1/4`), perfectly private one-bit CDS
protocol has `log₂ |R| ≥ ⅛ log₂ max(1, signrank(S_f) - 1)`. -/
theorem cor_cds_pp {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ} (hc : C.Correct f η)
    (hp : C.Private f 0) (hη : η < 1 / 4) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 8 ≤ Real.logb 2 (Fintype.card C.R) :=
  CDS.logb_max_le_of_le_pow_eight C.card_R_pos (CDS.signRank_le_of_private_zero hc hp hη)

/-- **`cor:cds` for `pcCDS`**: a perfectly correct, `η`-private (`η < 1/32`) one-bit CDS
protocol has `log₂ |R| ≥ ⅛ log₂ max(1, signrank(S_f) - 1)`. -/
theorem cor_cds_pc {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ} (hc : C.Correct f 0)
    (hp : C.Private f η) (hη : η < 1 / 32) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 8 ≤ Real.logb 2 (Fintype.card C.R) :=
  CDS.logb_max_le_of_le_pow_eight C.card_R_pos (CDS.signRank_le_of_correct_zero hc hp hη)

/-- **`cor:cds` for `pCDS`** (perfectly correct and perfectly private). -/
theorem cor_cds_p {C : CDS X Y (Fin 2)} {f : X → Y → Bool} (hc : C.Correct f 0)
    (hp : C.Private f 0) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 8 ≤ Real.logb 2 (Fintype.card C.R) :=
  cor_cds_pp hc hp (by norm_num)

/-- **`cor:cds`, `UPP` form, `ppCDS`**: `log₂ |R| ≥ ⅛ UPP(f) - ½`. -/
theorem cor_cds_upp_pp {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ} (hc : C.Correct f η)
    (hp : C.Private f 0) (hη : η < 1 / 4) :
    (NLQC.Math.upp f : ℝ) / 8 - 1 / 2 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := cor_cds_pp hc hp hη
  have := upp_sub_four_le f
  linarith

/-- **`cor:cds`, `UPP` form, `pcCDS`.** -/
theorem cor_cds_upp_pc {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ} (hc : C.Correct f 0)
    (hp : C.Private f η) (hη : η < 1 / 32) :
    (NLQC.Math.upp f : ℝ) / 8 - 1 / 2 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := cor_cds_pc hc hp hη
  have := upp_sub_four_le f
  linarith

/-- **`cor:cds`, `UPP` form, `pCDS`.** -/
theorem cor_cds_upp_p {C : CDS X Y (Fin 2)} {f : X → Y → Bool} (hc : C.Correct f 0)
    (hp : C.Private f 0) :
    (NLQC.Math.upp f : ℝ) / 8 - 1 / 2 ≤ Real.logb 2 (Fintype.card C.R) :=
  cor_cds_upp_pp hc hp (by norm_num)

/-- **`cor:cds` for inner product** (`ppCDS`): `log₂ |R| ≥ n/16 - 1/8`. -/
theorem cor_cds_ip_pp {n : ℕ} {C : CDS (Fin n → ZMod 2) (Fin n → ZMod 2) (Fin 2)} {η : ℝ}
    (hc : C.Correct (NLQC.Math.innerProduct n) η) (hp : C.Private (NLQC.Math.innerProduct n) 0)
    (hη : η < 1 / 4) : (n : ℝ) / 16 - 1 / 8 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := cor_cds_pp hc hp hη
  have := logb_max_signRank_innerProduct_ge n
  linarith

/-- **`cor:cds` for inner product** (`pcCDS`): `log₂ |R| ≥ n/16 - 1/8`. -/
theorem cor_cds_ip_pc {n : ℕ} {C : CDS (Fin n → ZMod 2) (Fin n → ZMod 2) (Fin 2)} {η : ℝ}
    (hc : C.Correct (NLQC.Math.innerProduct n) 0) (hp : C.Private (NLQC.Math.innerProduct n) η)
    (hη : η < 1 / 32) : (n : ℝ) / 16 - 1 / 8 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := cor_cds_pc hc hp hη
  have := logb_max_signRank_innerProduct_ge n
  linarith

end NLQC.Papers.HasegawaMataraarachchi
