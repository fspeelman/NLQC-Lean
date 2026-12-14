module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.RectangularControlledPhase

@[expose] public section

/-! # rectangular two-level and local-phase matrix identities -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

#check @NLQC.coordinateInclusionMatrix_adjoint_mul
set_option pp.universes true in
#check @NLQC.coordinateInclusionMatrix_isometry
#check @NLQC.rectangularTwoLevelIsometry_isometry

/-- info: 'NLQC.coordinateInclusionMatrix_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.coordinateInclusionMatrix_isometry

/-- info: 'NLQC.rectangularTwoLevelIsometry_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rectangularTwoLevelIsometry_isometry

#check @NLQC.rectangularDiagonalPhase_unitary
#check @NLQC.rectangularDiagonalPhase_restriction

/-- info: 'NLQC.rectangularDiagonalPhase_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rectangularDiagonalPhase_restriction

#check @NLQC.rectangularDiagonalPhase_intertwines

/-- info: 'NLQC.rectangularDiagonalPhase_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rectangularDiagonalPhase_intertwines

#check @NLQC.qubitPhaseCorrectionA_unitary
#check @NLQC.qubitPhaseCorrectionB_unitary
#check @NLQC.normSq_qubitGlobalPhaseCorrection
#check @NLQC.qubitDiagonalPhase_local_reduction

/-- info: 'NLQC.qubitDiagonalPhase_local_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.qubitDiagonalPhase_local_reduction

set_option pp.universes true in
#check @NLQC.rectangularDiagonalPhase_local_reduction

/-- info: 'NLQC.rectangularDiagonalPhase_local_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rectangularDiagonalPhase_local_reduction
