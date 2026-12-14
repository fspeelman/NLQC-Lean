module

public import NLQC.Core.Models.ClassicalCommunication.BranchSelection

@[expose] public section

/-! # high-score probability branch selection -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_good_score_ge_integral

/-- info: 'NLQC.ClassicalCommunication.exists_good_score_ge_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_good_score_ge_integral

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_finite_protocol_branch_linearScore_ge

/-- info: 'NLQC.ClassicalCommunication.exists_finite_protocol_branch_linearScore_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_finite_protocol_branch_linearScore_ge

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_finite_protocol_branch_component_linearScore_ge

/-- info: 'NLQC.ClassicalCommunication.exists_finite_protocol_branch_component_linearScore_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_finite_protocol_branch_component_linearScore_ge
