module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.RigidityStatements
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.UnequalDimensions
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.CompressionFiniteOrbits
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PaperFoundations
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PVMPathFactorization

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.linearMap_ext_of_pure

set_option pp.universes true in
#check @NLQC.rigidity_of_pure_states

set_option pp.universes true in
#check @NLQC.PureProtocol.performsUnitary_iff_frozen

set_option pp.universes true in
#check @NLQC.twoSidedExact_iff_flag

set_option pp.universes true in
#check @NLQC.duplicated_labels

set_option pp.universes true in
#check @NLQC.compression_state

set_option pp.universes true in
#check @NLQC.mem_exactUnitaryBad_iff_frozen

set_option pp.universes true in
#check @NLQC.volume_invariantScalarPhiGen_image_eq_zero

set_option pp.universes true in
#check @NLQC.isPolyZeroSet_isExactWitnessGen

set_option pp.universes true in
#check @NLQC.exists_finset_genExactTargets_eq_iUnion_orbits

set_option pp.universes true in
#check @NLQC.PureProtocol.mem_iUnion_genExactTargets

set_option pp.universes true in
#check @NLQC.unitaryHaar_iUnion_genExactTargets_eq_zero

set_option pp.universes true in
#check @NLQC.ae_unitary_no_exact_protocol_gen

/-- info: 'NLQC.linearMap_ext_of_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.linearMap_ext_of_pure

/-- info: 'NLQC.rigidity_of_pure_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rigidity_of_pure_states

/-- info: 'NLQC.PureProtocol.performsUnitary_iff_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.performsUnitary_iff_frozen

/-- info: 'NLQC.twoSidedExact_iff_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.twoSidedExact_iff_flag

/-- info: 'NLQC.duplicated_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.duplicated_labels

/-- info: 'NLQC.compression_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.compression_state

/-- info: 'NLQC.mem_exactUnitaryBad_iff_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_exactUnitaryBad_iff_frozen

/-- info: 'NLQC.volume_invariantScalarPhiGen_image_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.volume_invariantScalarPhiGen_image_eq_zero

/-- info: 'NLQC.isPolyZeroSet_isExactWitnessGen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.isPolyZeroSet_isExactWitnessGen

/-- info: 'NLQC.exists_finset_genExactTargets_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finset_genExactTargets_eq_iUnion_orbits

/-- info: 'NLQC.PureProtocol.mem_iUnion_genExactTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.mem_iUnion_genExactTargets

/-- info: 'NLQC.unitaryHaar_iUnion_genExactTargets_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryHaar_iUnion_genExactTargets_eq_zero

/-- info: 'NLQC.ae_unitary_no_exact_protocol_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ae_unitary_no_exact_protocol_gen

set_option pp.universes true in
#check @NLQC.PureProtocol.exists_compressed_forward_bounds

/-- info: 'NLQC.PureProtocol.exists_compressed_forward_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.exists_compressed_forward_bounds

set_option pp.universes true in
#check @NLQC.exactUnitaryFixedRank_eq_iUnion

/-- info: 'NLQC.exactUnitaryFixedRank_eq_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exactUnitaryFixedRank_eq_iUnion

set_option pp.universes true in
#check @NLQC.exists_finset_exactUnitaryFixedRank_eq_iUnion_orbits

/-- info: 'NLQC.exists_finset_exactUnitaryFixedRank_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finset_exactUnitaryFixedRank_eq_iUnion_orbits

set_option pp.universes true in
#check @NLQC.unitaryHaar_isHaar_characterization

/-- info: 'NLQC.unitaryHaar_isHaar_characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryHaar_isHaar_characterization

set_option pp.universes true in
#check @NLQC.exists_stinespring

/-- info: 'NLQC.exists_stinespring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_stinespring

set_option pp.universes true in
#check @NLQC.fact_TS_projection

/-- info: 'NLQC.fact_TS_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.fact_TS_projection

set_option pp.universes true in
#check @NLQC.SemialgebraicMapOn.coordinate

/-- info: 'NLQC.SemialgebraicMapOn.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.SemialgebraicMapOn.coordinate

set_option pp.universes true in
#check @NLQC.exists_pvm_factorization

/-- info: 'NLQC.exists_pvm_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_pvm_factorization

set_option pp.universes true in
#check @NLQC.pvm_path_factorization

/-- info: 'NLQC.pvm_path_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvm_path_factorization
