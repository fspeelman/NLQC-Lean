module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.ExactBadDecomposition

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.MatrixRepresentation.exists_invariant_separating

set_option pp.universes true in
#check @NLQC.MatrixRepresentation.exists_finite_separating_invariants

set_option pp.universes true in
#check @NLQC.exists_finite_unitaryDoubleOrbit_separating

set_option pp.universes true in
#check @NLQC.exists_finite_pvmBasisOrbit_separating

set_option pp.universes true in
#check @NLQC.finite_of_semialgebraic_scalar_null

set_option pp.universes true in
#check @NLQC.mem_targetExactWitnessSet_local

set_option pp.universes true in
#check @NLQC.unitaryDoubleOrbit_subset_exactTargets

set_option pp.universes true in
#check @NLQC.finite_exactTargets_values

set_option pp.universes true in
#check @NLQC.exists_finset_exactTargets_eq_iUnion_orbits

set_option pp.universes true in
#check @NLQC.mem_unitaryDoubleOrbit_of_mem_connectedComponentIn

set_option pp.universes true in
#check @NLQC.mem_unitaryDoubleOrbit_of_continuousOn_path

set_option pp.universes true in
#check @NLQC.unitaryHaar_unitaryDoubleOrbit_eq_zero

set_option pp.universes true in
#check @NLQC.unitaryHaar_pvmBasisOrbit_eq_zero

set_option pp.universes true in
#check @NLQC.exactUnitaryBad_eq_iUnion_exactTargets

set_option pp.universes true in
#check @NLQC.PureProtocol.mem_exactUnitaryBad

set_option pp.universes true in
#check @NLQC.exists_exactUnitaryBad_eq_iUnion_orbits

set_option pp.universes true in
#check @NLQC.unitaryHaar_exactUnitaryBad_eq_zero

/-- info: 'NLQC.MatrixRepresentation.exists_invariant_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MatrixRepresentation.exists_invariant_separating

/-- info: 'NLQC.MatrixRepresentation.exists_finite_separating_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MatrixRepresentation.exists_finite_separating_invariants

/-- info: 'NLQC.exists_finite_unitaryDoubleOrbit_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finite_unitaryDoubleOrbit_separating

/-- info: 'NLQC.exists_finite_pvmBasisOrbit_separating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finite_pvmBasisOrbit_separating

/-- info: 'NLQC.finite_of_semialgebraic_scalar_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.finite_of_semialgebraic_scalar_null

/-- info: 'NLQC.mem_targetExactWitnessSet_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_targetExactWitnessSet_local

/-- info: 'NLQC.unitaryDoubleOrbit_subset_exactTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryDoubleOrbit_subset_exactTargets

/-- info: 'NLQC.finite_exactTargets_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.finite_exactTargets_values

/-- info: 'NLQC.exists_finset_exactTargets_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finset_exactTargets_eq_iUnion_orbits

/-- info: 'NLQC.mem_unitaryDoubleOrbit_of_mem_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_unitaryDoubleOrbit_of_mem_connectedComponentIn

/-- info: 'NLQC.mem_unitaryDoubleOrbit_of_continuousOn_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_unitaryDoubleOrbit_of_continuousOn_path

/-- info: 'NLQC.unitaryHaar_unitaryDoubleOrbit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryHaar_unitaryDoubleOrbit_eq_zero

/-- info: 'NLQC.unitaryHaar_pvmBasisOrbit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryHaar_pvmBasisOrbit_eq_zero

/-- info: 'NLQC.exactUnitaryBad_eq_iUnion_exactTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exactUnitaryBad_eq_iUnion_exactTargets

/-- info: 'NLQC.PureProtocol.mem_exactUnitaryBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.mem_exactUnitaryBad

/-- info: 'NLQC.exists_exactUnitaryBad_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_exactUnitaryBad_eq_iUnion_orbits

/-- info: 'NLQC.unitaryHaar_exactUnitaryBad_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryHaar_exactUnitaryBad_eq_zero
