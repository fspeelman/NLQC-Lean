module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteControlledPhaseQubits

@[expose] public section

/-! # initial-resource accounting for finite LOSCC -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.schmidtRank_sq_le_resource_card_product

/-- info: 'NLQC.schmidtRank_sq_le_resource_card_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.schmidtRank_sq_le_resource_card_product

set_option pp.universes true in
#check @NLQC.qubit_lower_of_tenth_power_and_squared_footprint

/-- info: 'NLQC.qubit_lower_of_tenth_power_and_squared_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.qubit_lower_of_tenth_power_and_squared_footprint

set_option pp.universes true in
#check @NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound_of_imageVolumeBound

/-- info: 'NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound

/-- info: 'NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound
