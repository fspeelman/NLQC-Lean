module

public import NLQC.Core.Models.ClassicalCommunication.ChannelUniformBound

@[expose] public section

/-! # Dimension-only bounds on CP trace-preserving operation norms -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteKrausInstrument.operator_norm_le_one
#check @NLQC.ClassicalCommunication.completelyPositive_tracePreserving_matrixUnit_entry_bound
#check @NLQC.ClassicalCommunication.completelyPositive_tracePreserving_norm_le

/-- info: 'NLQC.ClassicalCommunication.completelyPositive_tracePreserving_matrixUnit_entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.completelyPositive_tracePreserving_matrixUnit_entry_bound

/-- info: 'NLQC.ClassicalCommunication.completelyPositive_tracePreserving_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.completelyPositive_tracePreserving_norm_le

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_completelyPositive_tracePreserving_norm_bound

/-- info: 'NLQC.ClassicalCommunication.exists_completelyPositive_tracePreserving_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_completelyPositive_tracePreserving_norm_bound
