module

public import NLQC.Papers.AsadiCulfMay.RankBound
public import NLQC.Core.CDQS.CDSRoute

@[expose] public section

/-!
# Asadi–Culf–May, Section 4: rank lower bounds for CDS
-/

namespace NLQC.Papers.AsadiCulfMay

open Matrix NLQC NLQC.Core

variable {X Y S Q : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Q] [DecidableEq Q]

/-- **CDS ⇒ CDQS** (Section 4, after Allerstorfer et al.). -/
theorem cds_to_cdqs [Nonempty Q] {C : CDS X Y S} {f : X → Y → Bool} {ε δ : ℝ}
    (hc : C.Correct f ε) (hp : C.Private f δ) (E : UnitaryErrorBasis Q S) :
    (C.toCDQS E).Correct f ε ∧ (C.toCDQS E).Secure f (δ / 2) ∧
      schmidtRank (C.toCDQS E).resource ≤ Fintype.card C.R :=
  ⟨hc.toCDQS E, hp.toCDQS E, CDS.schmidtRank_toCDQS_le C E⟩

/-- **CDS ⇒ CDQS ⇒ `f`-routing** (Section 4): routing error `d √δ` on the `0`-inputs and `ε`
on the `1`-inputs (half-norm diamond errors), Schmidt rank `≤ |R|`. -/
theorem cds_to_routing [Fintype X] [Fintype Y] [Nonempty Q] {C : CDS X Y S}
    {f : X → Y → Bool} {ε δ : ℝ} (E : UnitaryErrorBasis Q S) (hc : C.Correct f ε)
    (hp : C.Private f δ) :
    ∃ P : ControlledNLQC X Y Q Unit Q Q, schmidtRank P.resource ≤ Fintype.card C.R ∧
      ControlledNLQC.IsRouteErr P f (Fintype.card Q * √δ) ε :=
  CDS.exists_route E hc hp

/-- **Perfectly private CDS** (the boxed `ppCDS(f) ≥ Ω(QNP(f))`, in rank form):
`⅛ log₂ nrank(f) ≤ log₂ |R|` for an `η`-correct (`η < 1/4`) one-bit protocol. -/
theorem ppCDS_nondetRank [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)} {f : X → Y → Bool}
    {η : ℝ} (hc : C.Correct f η) (hp : C.Private f 0) (hη : η < 1 / 4) :
    Real.logb 2 (NLQC.Math.nondetRank f) / 8 ≤ Real.logb 2 (Fintype.card C.R) :=
  CDS.logb_le_of_le_pow_eight C.card_R_pos (CDS.nondetRank_le_of_private_zero hc hp hη)

/-- **Perfectly correct CDS** (the boxed `pcCDS(f) ≥ Ω(coQNP(f))`, in rank form):
`⅛ log₂ nrank(¬f) ≤ log₂ |R|` for an `η`-private (`η < 1/32`) one-bit protocol. -/
theorem pcCDS_nondetRank [Fintype X] [Fintype Y] {C : CDS X Y (Fin 2)} {f : X → Y → Bool}
    {η : ℝ} (hc : C.Correct f 0) (hp : C.Private f η) (hη : η < 1 / 32) :
    Real.logb 2 (NLQC.Math.nondetRank (fun x y => !f x y)) / 8 ≤
      Real.logb 2 (Fintype.card C.R) :=
  CDS.logb_le_of_le_pow_eight C.card_R_pos (CDS.nondetRank_not_le_of_correct_zero hc hp hη)

end NLQC.Papers.AsadiCulfMay
