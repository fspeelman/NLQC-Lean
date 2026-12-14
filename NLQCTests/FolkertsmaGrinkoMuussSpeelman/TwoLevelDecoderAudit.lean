module

public import NLQC.Core.Models.ClassicalCommunication.TwoLevelDecoder

@[expose] public section

/-! # local CP/TP decoding and rectangular ideal channel restriction -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

#check @NLQC.ClassicalCommunication.twoLevelDecoderStinespring_isometry
#check @NLQC.ClassicalCommunication.twoLevelDecoderInstrument

/-- info: 'NLQC.ClassicalCommunication.twoLevelDecoderStinespring_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.twoLevelDecoderStinespring_isometry

#check @NLQC.ClassicalCommunication.twoLevelDecoderChannel_completelyPositive

/-- info: 'NLQC.ClassicalCommunication.twoLevelDecoderChannel_completelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.twoLevelDecoderChannel_completelyPositive

#check @NLQC.ClassicalCommunication.twoLevelDecoderChannel_trace

/-- info: 'NLQC.ClassicalCommunication.twoLevelDecoderChannel_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.twoLevelDecoderChannel_trace

#check @NLQC.ClassicalCommunication.twoLevelDecoderChannel_comp_embedding
set_option pp.universes true in
#check @NLQC.ClassicalCommunication.tensorChannels_channelOf_regrouped
#check @NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_completelyPositive

/-- info: 'NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_completelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_completelyPositive

#check @NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_trace
#check @NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_ideal_restriction

/-- info: 'NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_ideal_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.rectangularTwoLevelDecoderChannel_ideal_restriction

example : NLQC.IsIsometry (NLQC.ClassicalCommunication.twoLevelDecoderStinespring
    (d := 3) (by decide)) := NLQC.ClassicalCommunication.twoLevelDecoderStinespring_isometry _
