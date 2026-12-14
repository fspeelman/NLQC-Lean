module

public import NLQC.Core.Models.ClassicalCommunication.InstrumentPrecomposition

@[expose] public section

/-! # Isometric input precomposition of CP instruments -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.precompositionTraceRealLinear_nonneg

/-- info: 'NLQC.ClassicalCommunication.precompositionTraceRealLinear_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.precompositionTraceRealLinear_nonneg

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.operationPrecomposition_eq_zero_of_trace_eq_zero

/-- info: 'NLQC.ClassicalCommunication.operationPrecomposition_eq_zero_of_trace_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.operationPrecomposition_eq_zero_of_trace_eq_zero

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.withDensity_operationPrecomposition

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.withDensity_operationPrecomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.withDensity_operationPrecomposition

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.traceProbability_precomposeIsometry

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.traceProbability_precomposeIsometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.traceProbability_precomposeIsometry

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.ae_precompositionTraceWeight_smul_normalizedDensity

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.ae_precompositionTraceWeight_smul_normalizedDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.ae_precompositionTraceWeight_smul_normalizedDensity

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.CPVectorInstrument.normalizedPrecompositionDensity_spec

/-- info: 'NLQC.ClassicalCommunication.CPVectorInstrument.normalizedPrecompositionDensity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.CPVectorInstrument.normalizedPrecompositionDensity_spec
