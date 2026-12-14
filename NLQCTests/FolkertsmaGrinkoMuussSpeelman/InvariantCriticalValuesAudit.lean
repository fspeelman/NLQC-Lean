module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.InvariantCriticalValues

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.hasDerivAt_invariant_forwardOverlap_zero
set_option pp.universes true in
#check @NLQC.hasDerivAt_invariantScalarPhi_line
set_option pp.universes true in
#check @NLQC.fderiv_invariantScalarPhi_eq_zero
set_option pp.universes true in
#check @NLQC.volume_invariantScalarPhi_image_eq_zero
set_option pp.universes true in
#check @NLQC.invariant_mem_exactInvariantValues
set_option pp.universes true in
#check @NLQC.PureProtocol.invariant_mem_exactInvariantValues_of_score_eq_one

/-- info: 'NLQC.hasDerivAt_invariant_forwardOverlap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.hasDerivAt_invariant_forwardOverlap_zero

/-- info: 'NLQC.hasDerivAt_invariantScalarPhi_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.hasDerivAt_invariantScalarPhi_line

/-- info: 'NLQC.fderiv_invariantScalarPhi_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.fderiv_invariantScalarPhi_eq_zero

/-- info: 'NLQC.volume_invariantScalarPhi_image_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.volume_invariantScalarPhi_image_eq_zero

/-- info: 'NLQC.invariant_mem_exactInvariantValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.invariant_mem_exactInvariantValues

/-- info: 'NLQC.PureProtocol.invariant_mem_exactInvariantValues_of_score_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.invariant_mem_exactInvariantValues_of_score_eq_one
