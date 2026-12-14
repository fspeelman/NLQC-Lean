module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalStrongUniversal

@[expose] public section

/-! # Improved unitary universal finite-shape dimension factor -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_log_constant

/-- info: 'NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_log_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_log_constant
