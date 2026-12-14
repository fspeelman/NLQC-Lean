module

public import NLQC.Core.Models.ClassicalCommunication.CPVectorInstrument

@[expose] public section

/-! # CP-valued instrument representation, with original quantum systems -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

#check @NLQC.ClassicalCommunication.channelFromUnnormalizedChoi_unnormalizedChoi
#check @NLQC.ClassicalCommunication.unnormalizedChoi_channelFromUnnormalizedChoi
set_option pp.universes true in
#check @NLQC.ClassicalCommunication.unnormalizedChoiContinuousRealLinearEquiv

/-- info: 'NLQC.ClassicalCommunication.channelFromUnnormalizedChoi_unnormalizedChoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.channelFromUnnormalizedChoi_unnormalizedChoi

/-- info: 'NLQC.ClassicalCommunication.unnormalizedChoi_channelFromUnnormalizedChoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.unnormalizedChoi_channelFromUnnormalizedChoi

/-- info: 'NLQC.ClassicalCommunication.unnormalizedChoiContinuousRealLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.unnormalizedChoiContinuousRealLinearEquiv

#check @NLQC.ClassicalCommunication.completelyPositive_iff_unnormalizedChoi_posSemidef

/-- info: 'NLQC.ClassicalCommunication.completelyPositive_iff_unnormalizedChoi_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.completelyPositive_iff_unnormalizedChoi_posSemidef

#check @NLQC.ClassicalCommunication.tracePreserving_iff_ptraceA_unnormalizedChoi

/-- info: 'NLQC.ClassicalCommunication.tracePreserving_iff_ptraceA_unnormalizedChoi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.tracePreserving_iff_ptraceA_unnormalizedChoi

#check @NLQC.ClassicalCommunication.CPVectorInstrument.toChoiInstrument_toCPInstrument
#check @NLQC.ClassicalCommunication.ChoiVectorInstrument.toCPInstrument_toChoiInstrument
set_option pp.universes true in
#check @NLQC.ClassicalCommunication.cpVectorInstrumentChoiEquiv

/-- info: 'NLQC.ClassicalCommunication.cpVectorInstrumentChoiEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.cpVectorInstrumentChoiEquiv

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.exists_positive_normalized_density

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.exists_positive_normalized_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.exists_positive_normalized_density
