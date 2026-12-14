module

public import NLQC.Core.Models.StinespringDiamondContractivity

@[expose] public section

/-! # All-complex-matrix and all-ancilla diamond contractivity -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.frobInner_ptraceB

/-- info: 'NLQC.frobInner_ptraceB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.frobInner_ptraceB

set_option pp.universes true in
#check @NLQC.traceNorm_ptraceB_le

/-- info: 'NLQC.traceNorm_ptraceB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.traceNorm_ptraceB_le

set_option pp.universes true in
#check @NLQC.traceNorm_channelOf_le

/-- info: 'NLQC.traceNorm_channelOf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.traceNorm_channelOf_le

set_option pp.universes true in
#check @NLQC.amplify_channelOf

/-- info: 'NLQC.amplify_channelOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.amplify_channelOf

set_option pp.universes true in
#check @NLQC.traceNorm_amplify_adConj_isometry

/-- info: 'NLQC.traceNorm_amplify_adConj_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.traceNorm_amplify_adConj_isometry

set_option pp.universes true in
#check @NLQC.diamondNorm_stinespring_isometry_sandwich_le

/-- info: 'NLQC.diamondNorm_stinespring_isometry_sandwich_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.diamondNorm_stinespring_isometry_sandwich_le

set_option pp.universes true in
#check @NLQC.diamondError_stinespring_isometry_sandwich_le

/-- info: 'NLQC.diamondError_stinespring_isometry_sandwich_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.diamondError_stinespring_isometry_sandwich_le
