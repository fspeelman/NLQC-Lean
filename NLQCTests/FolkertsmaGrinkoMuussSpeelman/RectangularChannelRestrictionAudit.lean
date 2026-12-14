module

public import NLQC.Core.Models.ClassicalCommunication.RectangularDiagonalRestriction

@[expose] public section

/-! # Corrected rectangular channels and original normalized error -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.correctedTwoLevelDecoderStinespring_isometry

/-- info: 'NLQC.ClassicalCommunication.correctedTwoLevelDecoderStinespring_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.correctedTwoLevelDecoderStinespring_isometry

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.correctedTwoLevelDecoderChannel_trace

/-- info: 'NLQC.ClassicalCommunication.correctedTwoLevelDecoderChannel_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.correctedTwoLevelDecoderChannel_trace

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.rectangularDiagonalDecoderChannel_eq_local_tensor

/-- info: 'NLQC.ClassicalCommunication.rectangularDiagonalDecoderChannel_eq_local_tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.rectangularDiagonalDecoderChannel_eq_local_tensor

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.rectangularDiagonalDecoderChannel_trace

/-- info: 'NLQC.ClassicalCommunication.rectangularDiagonalDecoderChannel_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.rectangularDiagonalDecoderChannel_trace

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.rectangularDiagonalRestrictedChannel_ideal

/-- info: 'NLQC.ClassicalCommunication.rectangularDiagonalRestrictedChannel_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.rectangularDiagonalRestrictedChannel_ideal

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.diamondError_rectangularDiagonalRestrictedChannel_le

/-- info: 'NLQC.ClassicalCommunication.diamondError_rectangularDiagonalRestrictedChannel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.diamondError_rectangularDiagonalRestrictedChannel_le

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.diamondError_rectangularDiagonalRestrictedChannel_target_le

/-- info: 'NLQC.ClassicalCommunication.diamondError_rectangularDiagonalRestrictedChannel_target_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.diamondError_rectangularDiagonalRestrictedChannel_target_le

open NLQC NLQC.ClassicalCommunication

-- Unequal local dimensions and arbitrary linear maps are retained.
example (θ : Fin 2 × Fin 3 → ℝ)
    (Φ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    diamondError (rectangularDiagonalRestrictedChannel (by decide : 2 ≤ 2)
      (by decide : 2 ≤ 3) θ Φ)
        (adConj (controlledPhase (rectangularAlternatingAngle
          (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) θ))) ≤
      diamondError Φ (adConj (rectangularDiagonalPhase θ)) :=
  diamondError_rectangularDiagonalRestrictedChannel_target_le _ _ θ Φ
