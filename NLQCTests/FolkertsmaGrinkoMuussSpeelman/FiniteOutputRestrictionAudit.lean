module

public import NLQC.Core.Models.ClassicalCommunication.FiniteOutputRestriction
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Results.Unitary

@[expose] public section

/-! # output protocols preserve charge and whole pure/mixed channels -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.channelOf_composeOutputStinespring

/-- info: 'NLQC.ClassicalCommunication.channelOf_composeOutputStinespring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.channelOf_composeOutputStinespring

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_operationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_mixedOperationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_mixedOperationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_mixedOperationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_hasQuantumFootprint_iff

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_hasQuantumFootprint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.postcomposeLogicalOutputs_hasQuantumFootprint_iff

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_operationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedOperationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedOperationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedOperationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_diamondError_le

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_diamondError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_diamondError_le

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedDiamondError_le

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedDiamondError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedDiamondError_le

set_option pp.universes true in
#check @NLQC.Results.Unitary.finite_rectangular_diagonal_diamond_error_le

/-- info: 'NLQC.Results.Unitary.finite_rectangular_diagonal_diamond_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.finite_rectangular_diagonal_diamond_error_le

set_option pp.universes true in
#check @NLQC.Results.Unitary.finite_mixed_rectangular_diagonal_diamond_error_le

/-- info: 'NLQC.Results.Unitary.finite_mixed_rectangular_diagonal_diamond_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.finite_mixed_rectangular_diagonal_diamond_error_le
