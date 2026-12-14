module

public import NLQC.Core.Models.ClassicalCommunication.ConditionalDensityChannels

@[expose] public section

/-! # Every-outcome conditional integration and linear scores -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.integrable_conditionalDensityChannelScoreLeft

/-- info: 'NLQC.ClassicalCommunication.integrable_conditionalDensityChannelScoreLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.integrable_conditionalDensityChannelScoreLeft

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.conditionalDensityChannelScoreLeft

/-- info: 'NLQC.ClassicalCommunication.conditionalDensityChannelScoreLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.conditionalDensityChannelScoreLeft

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.integral_conditionalDensityChannelScoreLeft

/-- info: 'NLQC.ClassicalCommunication.integral_conditionalDensityChannelScoreLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.integral_conditionalDensityChannelScoreLeft
