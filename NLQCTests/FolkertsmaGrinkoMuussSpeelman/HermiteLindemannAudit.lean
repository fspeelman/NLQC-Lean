module

public import NLQC.Vendor.HermiteLindemann.Basic

@[expose] public section

/-! Full statements and standard-axiom checks for the compatibility port. -/

set_option pp.universes true in
#check @NLQC.HermiteLindemann.linearIndependent_exp
/-- info: 'NLQC.HermiteLindemann.linearIndependent_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HermiteLindemann.linearIndependent_exp

set_option pp.universes true in
#check @NLQC.HermiteLindemann.algebraicIndependent_exp
/-- info: 'NLQC.HermiteLindemann.algebraicIndependent_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HermiteLindemann.algebraicIndependent_exp

set_option pp.universes true in
#check @NLQC.HermiteLindemann.transcendental_exp
/-- info: 'NLQC.HermiteLindemann.transcendental_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HermiteLindemann.transcendental_exp

set_option pp.universes true in
#check @NLQC.HermiteLindemann.transcendental_e
/-- info: 'NLQC.HermiteLindemann.transcendental_e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HermiteLindemann.transcendental_e

set_option pp.universes true in
#check @NLQC.HermiteLindemann.transcendental_pi
/-- info: 'NLQC.HermiteLindemann.transcendental_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HermiteLindemann.transcendental_pi

set_option pp.universes true in
#check @NLQC.HermiteLindemann.transcendental_log
/-- info: 'NLQC.HermiteLindemann.transcendental_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HermiteLindemann.transcendental_log
