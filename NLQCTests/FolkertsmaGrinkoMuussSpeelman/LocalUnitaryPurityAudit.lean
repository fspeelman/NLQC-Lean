module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.LocalUnitaryPurity

@[expose] public section

/-! Full types and axioms for finite local-unitary purity invariance. -/

set_option pp.universes true in
#check @NLQC.trace_gram_sq_mul_unitaries
/-- info: 'NLQC.trace_gram_sq_mul_unitaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.trace_gram_sq_mul_unitaries

set_option pp.universes true in
#check @NLQC.realign_local_factors
/-- info: 'NLQC.realign_local_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.realign_local_factors

set_option pp.universes true in
#check @NLQC.purity_local_unitary_mul
/-- info: 'NLQC.purity_local_unitary_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_local_unitary_mul

set_option pp.universes true in
#check @NLQC.purity_eq_of_mem_unitaryDoubleOrbit
/-- info: 'NLQC.purity_eq_of_mem_unitaryDoubleOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_eq_of_mem_unitaryDoubleOrbit
