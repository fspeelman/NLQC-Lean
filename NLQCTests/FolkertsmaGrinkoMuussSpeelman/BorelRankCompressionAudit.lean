module

public import NLQC.Core.Models.ClassicalCommunication.BorelRankCompression

@[expose] public section

/-! # Rank-sized compression and original-error adapters for pure Borel protocols -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.exists_bounded_outcomes_charged_linearScore

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.exists_bounded_outcomes_charged_linearScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.exists_bounded_outcomes_charged_linearScore

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.trace_choiMatrix_operationalChannel_eq_one

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.trace_choiMatrix_operationalChannel_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.trace_choiMatrix_operationalChannel_eq_one

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.one_sub_scoreU_le_diamondError

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.one_sub_scoreU_le_diamondError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.one_sub_scoreU_le_diamondError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint_diamondError

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint_diamondError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint_diamondError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.isPVMOutcomeChannel

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.isPVMOutcomeChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.isPVMOutcomeChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.one_sub_scorePVM_le_pvmTVError

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.one_sub_scorePVM_le_pvmTVError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.one_sub_scorePVM_le_pvmTVError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint_pvmTVError

/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint_pvmTVError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint_pvmTVError

/-! The protocol arguments retain arbitrary original finite resource,
quantum-message and local workspace types, and arbitrary standard-Borel
outcome spaces. The selected finite resource spaces use the original
Schmidt rank, both final alphabets are bounded by `(d * rank) ^ 2 + 1`,
and the charged budget is `d ^ 4 * K ^ 5`. Operational error enters
through the original-channel score inequality before compression. -/
