module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalQubits

@[expose] public section

/-! # Quantum-footprint qubit forms, not initial-resource qubits -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.quantumFootprint_log_of_tenth_power_bound

/-- info: 'NLQC.ClassicalCommunication.quantumFootprint_log_of_tenth_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.quantumFootprint_log_of_tenth_power_bound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_finite_classical_unitary_universal_qubit_constant

/-- info: 'NLQC.ClassicalCommunication.exists_finite_classical_unitary_universal_qubit_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_finite_classical_unitary_universal_qubit_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_finite_classical_pvm_universal_qubit_constant

/-- info: 'NLQC.ClassicalCommunication.exists_finite_classical_pvm_universal_qubit_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_finite_classical_pvm_universal_qubit_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_qubit_constant

/-- info: 'NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_qubit_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_qubit_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_ae_finite_classical_qubit_constant

/-- info: 'NLQC.ClassicalCommunication.exists_ae_finite_classical_qubit_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_ae_finite_classical_qubit_constant
