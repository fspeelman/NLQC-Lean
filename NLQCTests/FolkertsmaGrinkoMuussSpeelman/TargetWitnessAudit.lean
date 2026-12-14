module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.TargetWitness

@[expose] public section

set_option pp.universes true in
#check @NLQC.mem_targetExactWitnessSet_iff
/-- info: 'NLQC.mem_targetExactWitnessSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mem_targetExactWitnessSet_iff

set_option pp.universes true in
#check @NLQC.purity_image_targetExactWitnessSet
/-- info: 'NLQC.purity_image_targetExactWitnessSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_image_targetExactWitnessSet
