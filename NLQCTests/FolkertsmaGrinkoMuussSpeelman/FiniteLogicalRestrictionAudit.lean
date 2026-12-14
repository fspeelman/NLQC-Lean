module

public import NLQC.Core.Models.ClassicalCommunication.FiniteLogicalRestriction

@[expose] public section

/-! # pure and common-map mixed logical-input protocol restrictions -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_resource
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_hasQuantumFootprint_iff

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_hasQuantumFootprint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_hasQuantumFootprint_iff

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_operationalChannel

#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_hasMixedQuantumFootprint_iff
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_componentProtocol
set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_mixedOperationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_mixedOperationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.precomposeLogicalInputs_mixedOperationalChannel
