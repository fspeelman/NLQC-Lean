module

public import NLQC.Core.Models.ClassicalCommunication.StandardBorelProtocol

@[expose] public section

/-! # Original CP-valued Borel protocols and derived score integrability -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.measurable_unnormalizedChoi_iff

/-- info: 'NLQC.ClassicalCommunication.measurable_unnormalizedChoi_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.measurable_unnormalizedChoi_iff

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.output_nonempty

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.output_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.output_nonempty

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.densityA_spec

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.densityA_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.densityA_spec

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.densityB_spec

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.densityB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.densityB_spec

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.measurable_jointDecoder

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.measurable_jointDecoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.measurable_jointDecoder

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.jointDecoder_completelyPositive

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.jointDecoder_completelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.jointDecoder_completelyPositive

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.jointDecoder_tracePreserving

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.jointDecoder_tracePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.jointDecoder_tracePreserving

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.integrable_jointScore

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.integrable_jointScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.integrable_jointScore
