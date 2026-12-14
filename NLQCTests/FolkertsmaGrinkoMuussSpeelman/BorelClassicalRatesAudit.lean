module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.BorelClassicalRates

@[expose] public section

/-! Full types and standard-axiom guards for actual original-channel Borel rates.
The intrinsic data and target definitions are printed alongside their witnesses.
-/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

#print NLQC.ClassicalCommunication.BorelSystems

#print NLQC.ClassicalCommunication.BorelRandomSystems

#print NLQC.ClassicalCommunication.borelAllScoreReachable

#print NLQC.ClassicalCommunication.borelAllPVMScoreReachable

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.BorelSystems.ofTypes

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.BorelRandomSystems.ofTypes

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelScoreReachable_of_quantumFootprint

/-- info: 'NLQC.ClassicalCommunication.mem_borelScoreReachable_of_quantumFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelScoreReachable_of_quantumFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelScoreReachable_of_quantumFootprint_diamondError

/-- info: 'NLQC.ClassicalCommunication.mem_borelScoreReachable_of_quantumFootprint_diamondError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelScoreReachable_of_quantumFootprint_diamondError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelScoreReachable_of_mixedQuantumFootprint

/-- info: 'NLQC.ClassicalCommunication.mem_borelScoreReachable_of_mixedQuantumFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelScoreReachable_of_mixedQuantumFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelScoreReachable_of_mixedQuantumFootprint_diamondError

/-- info: 'NLQC.ClassicalCommunication.mem_borelScoreReachable_of_mixedQuantumFootprint_diamondError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelScoreReachable_of_mixedQuantumFootprint_diamondError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_quantumFootprint

/-- info: 'NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_quantumFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_quantumFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_quantumFootprint_pvmTVError

/-- info: 'NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_quantumFootprint_pvmTVError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_quantumFootprint_pvmTVError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_mixedQuantumFootprint

/-- info: 'NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_mixedQuantumFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_mixedQuantumFootprint

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_mixedQuantumFootprint_pvmTVError

/-- info: 'NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_mixedQuantumFootprint_pvmTVError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelPVMScoreReachable_of_mixedQuantumFootprint_pvmTVError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_sharedRandom

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_sharedRandom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_sharedRandom

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_sharedRandom_diamondError

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_sharedRandom_diamondError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_sharedRandom_diamondError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_mixedSharedRandom

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_mixedSharedRandom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_mixedSharedRandom

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_mixedSharedRandom_diamondError

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_mixedSharedRandom_diamondError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomScoreReachable_of_mixedSharedRandom_diamondError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_sharedRandom

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_sharedRandom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_sharedRandom

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_sharedRandom_pvmTVError

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_sharedRandom_pvmTVError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_sharedRandom_pvmTVError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_mixedSharedRandom

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_mixedSharedRandom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_mixedSharedRandom

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_mixedSharedRandom_pvmTVError

/-- info: 'NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_mixedSharedRandom_pvmTVError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.mem_borelSharedRandomPVMScoreReachable_of_mixedSharedRandom_pvmTVError

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_unitary_haar_constant_of_imageVolumeBound

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_unitary_haar_constant_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_unitary_haar_constant_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_unitary_haar_constant

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_unitary_haar_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_unitary_haar_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_pvm_haar_constant_of_imageVolumeBound

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_pvm_haar_constant_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_pvm_haar_constant_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_pvm_haar_constant

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_pvm_haar_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_pvm_haar_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_unitary_universal_log_constant_of_imageVolumeBound

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_unitary_universal_log_constant_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_unitary_universal_log_constant_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_unitary_universal_log_constant

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_unitary_universal_log_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_unitary_universal_log_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_pvm_universal_log_constant_of_imageVolumeBound

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_pvm_universal_log_constant_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_pvm_universal_log_constant_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_pvm_universal_log_constant

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_pvm_universal_log_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_pvm_universal_log_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_strong_unitary_universal_log_constant_of_imageVolumeBound

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_strong_unitary_universal_log_constant_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_strong_unitary_universal_log_constant_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_borel_classical_strong_unitary_universal_log_constant

/-- info: 'NLQC.ClassicalCommunication.exists_borel_classical_strong_unitary_universal_log_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_borel_classical_strong_unitary_universal_log_constant

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_ae_borel_classical_log_constant_of_imageVolumeBound

/-- info: 'NLQC.ClassicalCommunication.exists_ae_borel_classical_log_constant_of_imageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_ae_borel_classical_log_constant_of_imageVolumeBound

set_option pp.universes true in
#check @NLQC.ClassicalCommunication.exists_ae_borel_classical_log_constant

/-- info: 'NLQC.ClassicalCommunication.exists_ae_borel_classical_log_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_ae_borel_classical_log_constant
