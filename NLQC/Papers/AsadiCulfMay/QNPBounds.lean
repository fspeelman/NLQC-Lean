module

public import NLQC.Papers.AsadiCulfMay.CDSBounds
public import NLQC.Math.QuantumNondet

@[expose] public section

/-!
# Asadi–Culf–May: the `QNP^cc` forms of the rank bounds
-/

namespace NLQC.Papers.AsadiCulfMay

open NLQC NLQC.Core NLQC.Core.ControlledNLQC

variable {X Y : Type} [Fintype Y]

/-- `QNP(f) - 3 ≤ log₂ nrank(f)` (for `nrank(f) = 0`, `QNP(f) ≤ 1`). -/
theorem qnp_sub_three_le (f : X → Y → Bool) :
    (NLQC.Math.qnp f : ℝ) - 3 ≤ Real.logb 2 (NLQC.Math.nondetRank f) := by
  rcases Nat.eq_zero_or_pos (NLQC.Math.nondetRank f) with h0 | hpos
  · have h := NLQC.Math.qnp_le_clog_nondetRank_succ_add_one f
    rw [h0] at h
    simp only [zero_add, Nat.clog_one_right] at h
    rw [h0, Nat.cast_zero, Real.logb_zero]
    have : (NLQC.Math.qnp f : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · have := NLQC.Math.qnp_le_logb_nondetRank_add_three f hpos
    linarith

/-- **`FR₀(f) ≥ (QNP(f) - 3)/4`.** -/
theorem FRzero_ge_qnp {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    ((NLQC.Math.qnp f : ℝ) - 3) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := nondetRank_bound hP
  have := qnp_sub_three_le f
  linarith

/-- **`FBB84₀(f) ≥ (QNP(f) - 4)/4`** (`ε < 1/2`). -/
theorem fBB84_ge_qnp {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {ε : ℝ} (hP : IsBB84Correct P f 0 ε) (hε : ε < 1 / 2) :
    ((NLQC.Math.qnp f : ℝ) - 4) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := fBB84_nondetRank_bound hP hε
  have := qnp_sub_three_le f
  linarith

/-- **Section 4, `ppCDS(f) ≥ Ω(QNP(f))`**: `log₂ |R| ≥ (QNP(f) - 3)/8`. -/
theorem ppCDS_ge_qnp [Fintype X] {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ}
    (hc : C.Correct f η) (hp : C.Private f 0) (hη : η < 1 / 4) :
    ((NLQC.Math.qnp f : ℝ) - 3) / 8 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := ppCDS_nondetRank hc hp hη
  have := qnp_sub_three_le f
  linarith

/-- **Section 4, `pcCDS(f) ≥ Ω(coQNP(f))`**: `log₂ |R| ≥ (QNP(¬f) - 3)/8`. -/
theorem pcCDS_ge_coqnp [Fintype X] {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {η : ℝ}
    (hc : C.Correct f 0) (hp : C.Private f η) (hη : η < 1 / 32) :
    ((NLQC.Math.qnp (fun x y => !f x y) : ℝ) - 3) / 8 ≤ Real.logb 2 (Fintype.card C.R) := by
  have := pcCDS_nondetRank hc hp hη
  have := qnp_sub_three_le (fun x y => !f x y)
  linarith

end NLQC.Papers.AsadiCulfMay
