module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PVMBadDecomposition

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.IsPolyZeroSet.semialgebraic_image

set_option pp.universes true in
#check @NLQC.fderiv_eq_zero_of_pvmMotion

set_option pp.universes true in
#check @NLQC.volume_pvmInvariantScalarPhi_image_eq_zero

set_option pp.universes true in
#check @NLQC.isPolyZeroSet_isExactPVMWitness

set_option pp.universes true in
#check @NLQC.pvmBasisOrbit_subset_pvmExactTargets

set_option pp.universes true in
#check @NLQC.finite_pvmExactTargets_values

set_option pp.universes true in
#check @NLQC.exists_finset_pvmExactTargets_eq_iUnion_orbits

set_option pp.universes true in
#check @NLQC.mem_pvmBasisOrbit_of_mem_connectedComponentIn

set_option pp.universes true in
#check @NLQC.mem_pvmBasisOrbit_of_continuousOn_path

set_option pp.universes true in
#check @NLQC.pvmExactTargets_eq_protocols

set_option pp.universes true in
#check @NLQC.exactPVMBad_eq_iUnion_pvmExactTargets

set_option pp.universes true in
#check @NLQC.PureProtocol.mem_exactPVMBad

set_option pp.universes true in
#check @NLQC.exists_exactPVMBad_eq_iUnion_orbits

set_option pp.universes true in
#check @NLQC.unitaryHaar_exactPVMBad_eq_zero

/-- info: 'NLQC.IsPolyZeroSet.semialgebraic_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.IsPolyZeroSet.semialgebraic_image

/-- info: 'NLQC.fderiv_eq_zero_of_pvmMotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.fderiv_eq_zero_of_pvmMotion

/-- info: 'NLQC.volume_pvmInvariantScalarPhi_image_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.volume_pvmInvariantScalarPhi_image_eq_zero

/-- info: 'NLQC.isPolyZeroSet_isExactPVMWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.isPolyZeroSet_isExactPVMWitness

/-- info: 'NLQC.pvmBasisOrbit_subset_pvmExactTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvmBasisOrbit_subset_pvmExactTargets

/-- info: 'NLQC.finite_pvmExactTargets_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.finite_pvmExactTargets_values

/-- info: 'NLQC.exists_finset_pvmExactTargets_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finset_pvmExactTargets_eq_iUnion_orbits

/-- info: 'NLQC.mem_pvmBasisOrbit_of_mem_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_pvmBasisOrbit_of_mem_connectedComponentIn

/-- info: 'NLQC.mem_pvmBasisOrbit_of_continuousOn_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_pvmBasisOrbit_of_continuousOn_path

/-- info: 'NLQC.pvmExactTargets_eq_protocols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvmExactTargets_eq_protocols

/-- info: 'NLQC.exactPVMBad_eq_iUnion_pvmExactTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exactPVMBad_eq_iUnion_pvmExactTargets

/-- info: 'NLQC.PureProtocol.mem_exactPVMBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.mem_exactPVMBad

/-- info: 'NLQC.exists_exactPVMBad_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_exactPVMBad_eq_iUnion_orbits

/-- info: 'NLQC.unitaryHaar_exactPVMBad_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryHaar_exactPVMBad_eq_zero
