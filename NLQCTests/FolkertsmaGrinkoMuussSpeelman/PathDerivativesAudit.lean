module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PathDerivatives
public import NLQC.Math.LinearAlgebra.LinearODE

@[expose] public section

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.linearODE_existsUnique

set_option pp.universes true in
#check @NLQC.linearODE_existsUnique_matrix

set_option pp.universes true in
#check @NLQC.exists_localSkew_target_velocity

set_option pp.universes true in
#check @NLQC.pvm_target_velocity

set_option pp.universes true in
#check @NLQC.exists_continuous_pvm_generators

/-- info: 'NLQC.linearODE_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.linearODE_existsUnique

/-- info: 'NLQC.linearODE_existsUnique_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.linearODE_existsUnique_matrix

/-- info: 'NLQC.exists_localSkew_target_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_localSkew_target_velocity

/-- info: 'NLQC.pvm_target_velocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pvm_target_velocity

/-- info: 'NLQC.exists_continuous_pvm_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_continuous_pvm_generators
