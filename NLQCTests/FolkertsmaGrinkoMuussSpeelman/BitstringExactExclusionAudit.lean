module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.BitstringExactExclusion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Results.Unitary

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.card_qubitString
set_option pp.universes true in
#check @NLQC.bitstringControlledPhase_source_apply
set_option pp.universes true in
#check @NLQC.bitstringControlledPhase_restrictedChannel_eq
set_option pp.universes true in
#check @NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase
set_option pp.universes true in
#check @NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase
set_option pp.universes true in
#check @NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase_orbit
set_option pp.universes true in
#check @NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase_orbit
set_option pp.universes true in
#check @NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one
set_option pp.universes true in
#check @NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one
set_option pp.universes true in
#check @NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one_orbit
set_option pp.universes true in
#check @NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one_orbit

/-- info: 'NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase

/-- info: 'NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase

/-- info: 'NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase_orbit

/-- info: 'NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase_orbit

/-- info: 'NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one

/-- info: 'NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one

/-- info: 'NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one_orbit

/-- info: 'NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one_orbit

set_option pp.universes true in
#check @NLQC.bitstringControlledPhase_unitary
/-- info: 'NLQC.bitstringControlledPhase_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bitstringControlledPhase_unitary

set_option pp.universes true in
#check @NLQC.Results.Unitary.pure_first_qubit_phase_algebraic
set_option pp.universes true in
#check @NLQC.Results.Unitary.mixed_first_qubit_phase_algebraic
set_option pp.universes true in
#check @NLQC.Results.Unitary.pure_first_qubit_one_exact_exclusion
set_option pp.universes true in
#check @NLQC.Results.Unitary.mixed_first_qubit_one_exact_exclusion
set_option pp.universes true in
#check @NLQC.Results.Unitary.pure_first_qubit_one_local_orbit_exact_exclusion
set_option pp.universes true in
#check @NLQC.Results.Unitary.mixed_first_qubit_one_local_orbit_exact_exclusion
set_option pp.universes true in
#check @NLQC.Results.Unitary.first_qubit_controlled_phase_purity

/-- info: 'NLQC.Results.Unitary.pure_first_qubit_one_exact_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.pure_first_qubit_one_exact_exclusion

/-- info: 'NLQC.Results.Unitary.mixed_first_qubit_one_exact_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.mixed_first_qubit_one_exact_exclusion
