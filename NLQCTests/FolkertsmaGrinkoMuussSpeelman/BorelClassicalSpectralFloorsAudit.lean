module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.BorelClassicalSpectralFloors

@[expose] public section

/-! Full types and standard-axiom checks for quantum-footprint Borel floors.
Source proof label: `lem:free-classical-floors`.
The actual channel definitions and architecture fields are printed as well. -/

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

#print NLQC.ClassicalCommunication.BorelSystems
#print NLQC.ClassicalCommunication.BorelRandomSystems
#print NLQC.ClassicalCommunication.BorelSystems.Protocol
#print NLQC.ClassicalCommunication.BorelRandomSystems.Protocol
#print NLQC.ClassicalCommunication.borelScoreReachable
#print NLQC.ClassicalCommunication.borelPVMScoreReachable
#print NLQC.ClassicalCommunication.borelSharedRandomScoreReachable
#print NLQC.ClassicalCommunication.borelSharedRandomPVMScoreReachable
#print NLQC.ClassicalCommunication.borelAllScoreReachable
#print NLQC.ClassicalCommunication.borelAllPVMScoreReachable

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.scoreU_le_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.scoreU_le_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.scoreU_le_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.scorePVM_le_max_column_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.scorePVM_le_max_column_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.scorePVM_le_max_column_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_scoreU_le_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_scoreU_le_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_scoreU_le_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_scorePVM_le_max_column_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_scorePVM_le_max_column_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_scorePVM_le_max_column_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_exact_schmidt_rank_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_exact_schmidt_rank_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_exact_schmidt_rank_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_exact_schmidt_rank_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_exact_schmidt_rank_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_exact_schmidt_rank_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.pvm_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.pvm_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.pvm_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_pvm_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_pvm_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_pvm_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.swap_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.swap_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.swap_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_swap_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_swap_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_swap_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.generalizedBellPVM_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.generalizedBellPVM_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.generalizedBellPVM_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_generalizedBellPVM_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_generalizedBellPVM_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_generalizedBellPVM_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_spectral_floor_of_diamondError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_spectral_floor_of_diamondError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.unitary_spectral_floor_of_diamondError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_spectral_floor_of_diamondError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_spectral_floor_of_diamondError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_unitary_spectral_floor_of_diamondError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.pvm_spectral_floor_of_pvmTVError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.pvm_spectral_floor_of_pvmTVError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.pvm_spectral_floor_of_pvmTVError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_pvm_spectral_floor_of_pvmTVError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_pvm_spectral_floor_of_pvmTVError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixed_pvm_spectral_floor_of_pvmTVError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_scoreU_le_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_scoreU_le_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_scoreU_le_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_scorePVM_le_max_column_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_scorePVM_le_max_column_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_scorePVM_le_max_column_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_pvm_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_pvm_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_pvm_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_exact_schmidt_rank_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_exact_schmidt_rank_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_exact_schmidt_rank_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_swap_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_swap_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_swap_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_generalizedBellPVM_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_generalizedBellPVM_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_generalizedBellPVM_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_spectral_floor_of_diamondError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_spectral_floor_of_diamondError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_unitary_spectral_floor_of_diamondError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_pvm_spectral_floor_of_pvmTVError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_pvm_spectral_floor_of_pvmTVError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.sharedRandom_pvm_spectral_floor_of_pvmTVError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_scoreU_le_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_scoreU_le_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_scoreU_le_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_scorePVM_le_max_column_schmidtMass
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_scorePVM_le_max_column_schmidtMass' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_scorePVM_le_max_column_schmidtMass

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_pvm_full_spectral_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_pvm_full_spectral_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_pvm_full_spectral_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_exact_schmidt_rank_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_exact_schmidt_rank_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_exact_schmidt_rank_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_swap_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_swap_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_swap_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_generalizedBellPVM_quantumFootprint_floor
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_generalizedBellPVM_quantumFootprint_floor' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_generalizedBellPVM_quantumFootprint_floor

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_spectral_floor_of_diamondError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_spectral_floor_of_diamondError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_unitary_spectral_floor_of_diamondError

#print NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_pvm_spectral_floor_of_pvmTVError
/-- info: 'NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_pvm_spectral_floor_of_pvmTVError' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mixedSharedRandom_pvm_spectral_floor_of_pvmTVError

#print NLQC.ClassicalCommunication.ae_borel_classical_full_spectral_threshold
/-- info: 'NLQC.ClassicalCommunication.ae_borel_classical_full_spectral_threshold' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.ae_borel_classical_full_spectral_threshold
