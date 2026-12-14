module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.ControlledPhaseExclusion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Results.Unitary

@[expose] public section

/-! Full types, arbitrary original register universes and standard axioms for unconditional controlled-phase exclusion. -/

set_option pp.universes true in
#check @NLQC.isAlgebraic_exp_angle_of_controlledPhase_purity_mem
set_option pp.universes true in
#check @NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_controlledPhase
set_option pp.universes true in
#check @NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_controlledPhase
set_option pp.universes true in
#check @NLQC.PureProtocol.not_performsUnitary_controlledPhase
set_option pp.universes true in
#check @NLQC.MixedResource.mixedChannel_ne_adConj_controlledPhase
set_option pp.universes true in
#check @NLQC.PureProtocol.not_performsUnitary_controlledPhase_orbit
set_option pp.universes true in
#check @NLQC.MixedResource.mixedChannel_ne_adConj_controlledPhase_orbit
set_option pp.universes true in
#check @NLQC.controlledPhase_no_finite_exact_implementation
set_option pp.universes true in
#check @NLQC.controlledPhase_one_no_finite_exact_implementation
set_option pp.universes true in
#check @NLQC.controlledPhase_one_orbit_no_finite_exact_implementation

/-- info: 'NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_controlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_controlledPhase
/-- info: 'NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_controlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_controlledPhase
/-- info: 'NLQC.controlledPhase_no_finite_exact_implementation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_no_finite_exact_implementation
/-- info: 'NLQC.controlledPhase_one_no_finite_exact_implementation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_one_no_finite_exact_implementation
/-- info: 'NLQC.controlledPhase_one_orbit_no_finite_exact_implementation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_one_orbit_no_finite_exact_implementation

set_option pp.universes true in
#check @NLQC.Results.Unitary.pure_controlled_phase_phase_algebraic
set_option pp.universes true in
#check @NLQC.Results.Unitary.mixed_controlled_phase_phase_algebraic
set_option pp.universes true in
#check @NLQC.Results.Unitary.controlled_phase_one_no_finite_exact_implementation
/-- info: 'NLQC.Results.Unitary.controlled_phase_one_no_finite_exact_implementation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.controlled_phase_one_no_finite_exact_implementation
