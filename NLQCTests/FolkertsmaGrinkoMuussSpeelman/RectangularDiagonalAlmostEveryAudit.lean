module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.RectangularDiagonalAlmostEvery

@[expose] public section

/-!
# Rectangular diagonal measure, normalization and resource-rate audit
-/

set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.measurePreserving_rectangularAlternatingPhase
#print axioms NLQC.measurePreserving_rectangularAlternatingPhase

set_option pp.universes true in
#check @NLQC.measurePreserving_rectangularAlternatingAngleMod
#print axioms NLQC.measurePreserving_rectangularAlternatingAngleMod

set_option pp.universes true in
#check @NLQC.controlledPhase_rectangularAlternatingAngleMod
#print axioms NLQC.controlledPhase_rectangularAlternatingAngleMod

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixedOperationalChannel_ofPureProtocol
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixedOperationalChannel_ofPureProtocol

set_option pp.universes true in
#check @NLQC.exists_ae_finiteRectangularDiagonal_log_bound

/-- info: 'NLQC.exists_ae_finiteRectangularDiagonal_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_finiteRectangularDiagonal_log_bound

set_option pp.universes true in
#check @NLQC.exists_ae_finiteRectangularDiagonal_qubit_bound

/-- info: 'NLQC.exists_ae_finiteRectangularDiagonal_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_finiteRectangularDiagonal_qubit_bound

set_option pp.universes true in
#check @NLQC.exists_ae_finiteLOSCCRectangularDiagonal_qubit_bound

/-- info: 'NLQC.exists_ae_finiteLOSCCRectangularDiagonal_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_finiteLOSCCRectangularDiagonal_qubit_bound

set_option pp.universes true in
#check @NLQC.exists_ae_paidRectangularDiagonal_qubit_bound

/-- info: 'NLQC.exists_ae_paidRectangularDiagonal_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_paidRectangularDiagonal_qubit_bound

set_option pp.universes true in
#check @NLQC.exists_ae_chargedRectangularDiagonal_qubit_bound

/-- info: 'NLQC.exists_ae_chargedRectangularDiagonal_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_chargedRectangularDiagonal_qubit_bound
