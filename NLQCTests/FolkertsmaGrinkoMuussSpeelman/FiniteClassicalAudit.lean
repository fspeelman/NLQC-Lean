module

public import NLQC.Core.Models.ClassicalCommunication.InstrumentCompression
public import NLQC.Core.Models.ClassicalCommunication.KrausRepresentation
public import NLQC.Core.Models.ClassicalCommunication.FiniteProtocol
public import NLQC.Core.Models.ClassicalCommunication.CoherentConversion
public import NLQC.Core.Models.ClassicalCommunication.TensorChannels
public import NLQC.Core.Models.ClassicalCommunication.ProtocolCompression

@[expose] public section

/-!
# Finite instrument and charged conversion boundaries

Full types retain input/output systems, all premises and constants.

-/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteKrausInstrument.normalized_marginal_score_mem_convexHull

/-- info: 'NLQC.ClassicalCommunication.FiniteKrausInstrument.normalized_marginal_score_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteKrausInstrument.normalized_marginal_score_mem_convexHull

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteKrausInstrument.exists_score_preserving_compression

/-- info: 'NLQC.ClassicalCommunication.FiniteKrausInstrument.exists_score_preserving_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteKrausInstrument.exists_score_preserving_compression

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.completelyPositive_iff_exists_kraus

/-- info: 'NLQC.ClassicalCommunication.completelyPositive_iff_exists_kraus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.completelyPositive_iff_exists_kraus

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.completelyPositive_iff_choiMatrix_posSemidef

/-- info: 'NLQC.ClassicalCommunication.completelyPositive_iff_choiMatrix_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.completelyPositive_iff_choiMatrix_posSemidef

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_instrument_iff_completelyPositive_trace_preserving

/-- info: 'NLQC.ClassicalCommunication.exists_instrument_iff_completelyPositive_trace_preserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_instrument_iff_completelyPositive_trace_preserving

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.operationalChannel_ofPureProtocol

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.operationalChannel_ofPureProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.operationalChannel_ofPureProtocol

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.quantumFootprint_ofPureProtocol

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.quantumFootprint_ofPureProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.quantumFootprint_ofPureProtocol

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_hasFootprint_iff

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_hasFootprint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_hasFootprint_iff

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_hasFootprint

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_hasFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_hasFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.coherentProtocol_operationalChannel

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.tensorChannels_adConj

/-- info: 'NLQC.ClassicalCommunication.tensorChannels_adConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.tensorChannels_adConj

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.tensorChannels_krausMap

/-- info: 'NLQC.ClassicalCommunication.tensorChannels_krausMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.tensorChannels_krausMap

#check @NLQC.ClassicalCommunication.exists_pruned_weights

/-- info: 'NLQC.ClassicalCommunication.exists_pruned_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_pruned_weights

#check @NLQC.ClassicalCommunication.FiniteKrausInstrument.exists_score_nondecreasing_compression

/-- info: 'NLQC.ClassicalCommunication.FiniteKrausInstrument.exists_score_nondecreasing_compression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteKrausInstrument.exists_score_nondecreasing_compression

#check @NLQC.ClassicalCommunication.FiniteClassicalProtocol.exists_finiteOutcome_compression_nondecreasing_linearScore

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.exists_finiteOutcome_compression_nondecreasing_linearScore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.exists_finiteOutcome_compression_nondecreasing_linearScore
