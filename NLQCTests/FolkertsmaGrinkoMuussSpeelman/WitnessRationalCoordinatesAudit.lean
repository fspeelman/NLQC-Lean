module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.WitnessRationalCoordinates

@[expose] public section

/-! Full types and axioms for the original seven-block raw coordinates. -/

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.coordinatesEquiv

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.coordinateMatrix_targetCoordinates
/-- info: 'NLQC.ExactWitnessCoordinates.coordinateMatrix_targetCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ExactWitnessCoordinates.coordinateMatrix_targetCoordinates

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.coordinateVector_witnessCoordinates
/-- info: 'NLQC.ExactWitnessCoordinates.coordinateVector_witnessCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ExactWitnessCoordinates.coordinateVector_witnessCoordinates

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.physicalCoordinatesEquiv_physicalBlocks
/-- info: 'NLQC.ExactWitnessCoordinates.physicalCoordinatesEquiv_physicalBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ExactWitnessCoordinates.physicalCoordinatesEquiv_physicalBlocks

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.physicalCoordinatesEquiv_symm_liftPhysicalCoordinates
/-- info: 'NLQC.ExactWitnessCoordinates.physicalCoordinatesEquiv_symm_liftPhysicalCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ExactWitnessCoordinates.physicalCoordinatesEquiv_symm_liftPhysicalCoordinates

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.coordinatesEquiv_symm_apply_apply
/-- info: 'NLQC.ExactWitnessCoordinates.coordinatesEquiv_symm_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ExactWitnessCoordinates.coordinatesEquiv_symm_apply_apply

set_option pp.universes true in
#check @NLQC.ExactWitnessCoordinates.coordinatesEquiv_apply_symm_apply
/-- info: 'NLQC.ExactWitnessCoordinates.coordinatesEquiv_apply_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ExactWitnessCoordinates.coordinatesEquiv_apply_symm_apply
