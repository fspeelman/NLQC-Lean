module

public import NLQC.Core.Models.ClassicalCommunication.BorelChannelNormalization

@[expose] public section

/-! # Derived complete positivity and trace preservation of Borel operational channels -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.isClosed_posSemidef_set

/-- info: 'NLQC.ClassicalCommunication.isClosed_posSemidef_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.isClosed_posSemidef_set

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.convex_posSemidef_set

/-- info: 'NLQC.ClassicalCommunication.convex_posSemidef_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.convex_posSemidef_set

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.posSemidef_integral

/-- info: 'NLQC.ClassicalCommunication.posSemidef_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.posSemidef_integral

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.completelyPositive_integral

/-- info: 'NLQC.ClassicalCommunication.completelyPositive_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.completelyPositive_integral

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.integrable_tensorContinuousChannels_prod

/-- info: 'NLQC.ClassicalCommunication.integrable_tensorContinuousChannels_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.integrable_tensorContinuousChannels_prod

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.integral_tensorContinuousChannels_prod

/-- info: 'NLQC.ClassicalCommunication.integral_tensorContinuousChannels_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.integral_tensorContinuousChannels_prod

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationDensity_ae_completelyPositive

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationDensity_ae_completelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationDensity_ae_completelyPositive

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_completelyPositive

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_completelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_completelyPositive

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_tracePreserving

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_tracePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.operationalChannel_tracePreserving
