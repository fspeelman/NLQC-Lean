module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteControlledPhaseLength

@[expose] public section

/-! # Finite-shape phase length and simultaneous worst-case targets -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.exists_finiteControlledPhase_length_constant

/-- info: 'NLQC.exists_finiteControlledPhase_length_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finiteControlledPhase_length_constant

set_option pp.universes true in
#check @NLQC.exists_finiteControlledPhase_worst_case_constant

/-- info: 'NLQC.exists_finiteControlledPhase_worst_case_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_finiteControlledPhase_worst_case_constant

set_option pp.universes true in
#check @NLQC.finiteControlledPhaseAngles_union_subset_charged

/-- info: 'NLQC.finiteControlledPhaseAngles_union_subset_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.finiteControlledPhaseAngles_union_subset_charged
