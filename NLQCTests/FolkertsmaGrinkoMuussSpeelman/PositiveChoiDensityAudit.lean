module

public import NLQC.Core.Models.ClassicalCommunication.ChoiDensityPositivity

@[expose] public section

/-! # Derived positive normalized instrument densities -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.ae_posSemidef_of_forall_setIntegral_posSemidef

/-- info: 'NLQC.ClassicalCommunication.ae_posSemidef_of_forall_setIntegral_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.ae_posSemidef_of_forall_setIntegral_posSemidef

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.ChoiVectorInstrument.density_ae_posSemidef

/-- info: 'NLQC.ClassicalCommunication.ChoiVectorInstrument.density_ae_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.ChoiVectorInstrument.density_ae_posSemidef

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.ChoiVectorInstrument.density_ae_trace

/-- info: 'NLQC.ClassicalCommunication.ChoiVectorInstrument.density_ae_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.ChoiVectorInstrument.density_ae_trace

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.ChoiVectorInstrument.integral_density_inputMarginal

/-- info: 'NLQC.ClassicalCommunication.ChoiVectorInstrument.integral_density_inputMarginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.ChoiVectorInstrument.integral_density_inputMarginal

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.ChoiVectorInstrument.exists_positive_normalized_density

/-- info: 'NLQC.ClassicalCommunication.ChoiVectorInstrument.exists_positive_normalized_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.ChoiVectorInstrument.exists_positive_normalized_density
