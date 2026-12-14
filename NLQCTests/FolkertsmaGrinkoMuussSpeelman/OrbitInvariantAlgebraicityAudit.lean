module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Results.Unitary
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.OrbitInvariantAlgebraicity

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.exactWitnessInvariantMap_image
set_option pp.universes true in
#check @NLQC.rationalSemialgebraic_shapeInvariantValues
set_option pp.universes true in
#check @NLQC.isAlgebraic_of_mem_shapeInvariantValues
set_option pp.universes true in
#check @NLQC.isAlgebraic_of_mem_exactInvariantValues
set_option pp.universes true in
#check @NLQC.PureProtocol.isAlgebraic_rationalInvariant_of_performsUnitary
set_option pp.universes true in
#check @NLQC.MixedResource.isAlgebraic_rationalInvariant_of_mixedChannel_eq

/-- info: 'NLQC.exactWitnessInvariantMap_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exactWitnessInvariantMap_image

/-- info: 'NLQC.rationalSemialgebraic_shapeInvariantValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rationalSemialgebraic_shapeInvariantValues

/-- info: 'NLQC.isAlgebraic_of_mem_shapeInvariantValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.isAlgebraic_of_mem_shapeInvariantValues

/-- info: 'NLQC.isAlgebraic_of_mem_exactInvariantValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.isAlgebraic_of_mem_exactInvariantValues

/-- info: 'NLQC.PureProtocol.isAlgebraic_rationalInvariant_of_performsUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.isAlgebraic_rationalInvariant_of_performsUnitary

/-- info: 'NLQC.MixedResource.isAlgebraic_rationalInvariant_of_mixedChannel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.isAlgebraic_rationalInvariant_of_mixedChannel_eq

set_option pp.universes true in
#check @NLQC.PureProtocol.isAlgebraic_orbitInvariant_of_performsUnitary

/-- info: 'NLQC.PureProtocol.isAlgebraic_orbitInvariant_of_performsUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PureProtocol.isAlgebraic_orbitInvariant_of_performsUnitary

set_option pp.universes true in
#check @NLQC.MixedResource.isAlgebraic_orbitInvariant_of_mixedChannel_eq

/-- info: 'NLQC.MixedResource.isAlgebraic_orbitInvariant_of_mixedChannel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.MixedResource.isAlgebraic_orbitInvariant_of_mixedChannel_eq

set_option pp.universes true in
#check @NLQC.Results.Unitary.pure_orbit_invariant_algebraic

/-- info: 'NLQC.Results.Unitary.pure_orbit_invariant_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.pure_orbit_invariant_algebraic

set_option pp.universes true in
#check @NLQC.Results.Unitary.mixed_orbit_invariant_algebraic

/-- info: 'NLQC.Results.Unitary.mixed_orbit_invariant_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.mixed_orbit_invariant_algebraic

set_option pp.universes true in
#check @NLQC.Results.Unitary.pure_rational_orbit_invariant_algebraic

/-- info: 'NLQC.Results.Unitary.pure_rational_orbit_invariant_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.pure_rational_orbit_invariant_algebraic

set_option pp.universes true in
#check @NLQC.Results.Unitary.mixed_rational_orbit_invariant_algebraic

/-- info: 'NLQC.Results.Unitary.mixed_rational_orbit_invariant_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Results.Unitary.mixed_rational_orbit_invariant_algebraic
