module

public import NLQC.Core.Models.ClassicalCommunication.JointDensityChannels

@[expose] public section

/-! # measurable joint scores and derived integrability -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.tensorContinuousChannelsRealBilinear

/-- info: 'NLQC.ClassicalCommunication.tensorContinuousChannelsRealBilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.tensorContinuousChannelsRealBilinear

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.tensorContinuousChannels_completelyPositive

/-- info: 'NLQC.ClassicalCommunication.tensorContinuousChannels_completelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.tensorContinuousChannels_completelyPositive

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.measurable_jointDensityChannelScore

/-- info: 'NLQC.ClassicalCommunication.measurable_jointDensityChannelScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.measurable_jointDensityChannelScore

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.integrable_jointDensityChannelScore_of_completelyPositive_tracePreserving

/-- info: 'NLQC.ClassicalCommunication.integrable_jointDensityChannelScore_of_completelyPositive_tracePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.integrable_jointDensityChannelScore_of_completelyPositive_tracePreserving

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.jointDensityChannelScore_fubini

/-- info: 'NLQC.ClassicalCommunication.jointDensityChannelScore_fubini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.jointDensityChannelScore_fubini
