module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.OrbitInvariantAlgebraicity
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.ControlledPhaseExclusion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.BitstringExactExclusion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.SpectatorExactExclusion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.SpectatorControlledPhasePurity
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.FiniteClassicalSpectralFloors
public import NLQC.Core.Models.ClassicalCommunication.BorelMixedCompression
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.UniversalMaxBounds
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.StrongUniversalExplicit
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.SwapNeighborhoodAlmostEvery
public import NLQC.Core.Models.ClassicalCommunication.BorelRankCompression
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.Quantitative
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.AlmostEveryExact
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.QualitativeDiamond
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.StrongUniversalResources
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.SwapFloor
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.AlmostEveryQualitativeGap
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.SpectralFootprintFloors
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ControlledPhaseLength
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.GenericSpectralThresholds
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ControlledPhaseAlmostEvery
public import NLQC.Core.Models.ClassicalCommunication.FiniteMixedCompression
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteControlledPhaseAlmostEvery
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalHaar
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalAlmostEvery
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ArbitraryFiniteClassicalAlmostEvery
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalStrongUniversal
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalQubits
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteControlledPhaseQubits
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteControlledPhaseLength
public import NLQC.Core.Models.ClassicalCommunication.FiniteOutputRestriction

@[expose] public section

/-!
# Main unitary results
-/

namespace NLQC.Results.Unitary

/-- Direct spectral bounds for the resource and quantum messages alone. -/
alias finite_classical_score_spectral_bound :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.scoreU_le_schmidtMass

alias finite_mixed_classical_score_spectral_bound :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_scoreU_le_schmidtMass

alias finite_classical_diamond_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.unitary_spectral_floor_of_diamondError

alias finite_mixed_classical_diamond_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_unitary_spectral_floor_of_diamondError

alias finite_classical_swap_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.swap_quantumFootprint_floor

alias finite_mixed_classical_swap_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_swap_quantumFootprint_floor

alias finite_classical_swap_diamond_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.swap_quantumFootprint_floor_of_diamondError

alias finite_mixed_classical_swap_diamond_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_swap_quantumFootprint_floor_of_diamondError

alias finite_classical_full_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.unitary_full_spectral_floor

alias finite_mixed_classical_full_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_unitary_full_spectral_floor

alias ae_finite_classical_full_spectral_threshold :=
  NLQC.ae_finite_classical_full_spectral_threshold

/-- The universal unitary dimension and precision lower bounds in one form. -/
alias exists_universal_max_resource_bound :=
  NLQC.exists_strongUniversalMaxResourceBound

alias exists_universal_max_diamond_resource_bound :=
  NLQC.exists_strongUniversalMaxDiamondResourceBound

/-- Explicit universal unitary bound for `d ≥ 2`:
`K ≥ d² max(1 − ε, √ln(1/ε)/51, √(ln(1/ε) − 420)/46)`. -/
alias universal_explicit_resource_bound := NLQC.strongUniversal_explicit

/-- Explicit universal unitary bound for `d ≥ 8`:
`K ≥ d² max(1 − ε, √ln(1/ε)/24, √(ln(1/ε) − 92)/22)`. -/
alias universal_explicit_resource_bound_of_eight := NLQC.strongUniversal_explicit_of_eight

alias universal_explicit_diamond_resource_bound := NLQC.strongUniversalDiamond_explicit

alias universal_explicit_diamond_resource_bound_of_eight :=
  NLQC.strongUniversalDiamond_explicit_of_eight

/-- The named forms with explicit constants: `c = 1/51`, qubit offset `6`, restricted
Haar constant `336`. -/
alias universal_resource_bound_explicit := NLQC.strongUniversalResourceBound_explicit

alias universal_diamond_resource_bound_explicit :=
  NLQC.strongUniversalDiamondResourceBound_explicit

alias universal_qubit_bound_explicit := NLQC.strongUniversalQubitBound_explicit

alias universal_diamond_qubit_bound_explicit :=
  NLQC.strongUniversalDiamondQubitBound_explicit

/-- Qubit offset `5` once `n ≥ 3`. -/
alias universal_qubit_bound_explicit_of_three := NLQC.strongUniversalQubitBound_explicit_of_three

alias restricted_haar_bound_explicit := NLQC.strongRestrictedHaarBound_explicit

alias restricted_diamond_haar_bound_explicit := NLQC.strongRestrictedDiamondHaarBound_explicit

/-- The split near-SWAP Haar bound `exp((595/3)K² + (687/20)N) ε^(3N/32)`, `d ≥ 2`. -/
alias restricted_haar_split_bound := NLQC.strongRestrictedHaarSplitBound_two

/-- The split near-SWAP Haar bound `exp((595/3)K² + (703/20)N) ε^(7N/16)`, `d ≥ 8`. -/
alias restricted_haar_split_bound_of_eight := NLQC.strongRestrictedHaarSplitBound_eight

/-- One fixed-target threshold throughout the near-SWAP region. -/
alias exists_ae_swap_neighborhood_resource_bound :=
  NLQC.exists_ae_swapNeighborhood_resource_constant

alias exists_ae_swap_neighborhood_physical_resource_bound :=
  NLQC.exists_ae_swapNeighborhood_physical_resource_constant

alias borel_mixed_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_mixedQuantumFootprint

alias borel_mixed_classical_diamond_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_mixedQuantumFootprint_diamondError

alias borel_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint

alias borel_classical_diamond_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_pureReachable_of_quantumFootprint_diamondError

/-- Actual finite-protocol restriction, with the resource and both quantum
messages unchanged and the original normalized diamond error contracted. -/
alias finite_rectangular_diagonal_diamond_error_le :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_diamondError_le

/-- The same actual restriction applies to common-map finite mixed resources. -/
alias finite_mixed_rectangular_diagonal_diamond_error_le :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.restrictRectangularDiagonal_mixedDiamondError_le

/-- Source `lem:algebraic-values`: polynomiality and invariance are needed
only on unitary matrices; every original finite architecture is allowed. -/
alias pure_orbit_invariant_algebraic :=
  NLQC.PureProtocol.isAlgebraic_orbitInvariant_of_performsUnitary

alias mixed_orbit_invariant_algebraic :=
  NLQC.MixedResource.isAlgebraic_orbitInvariant_of_mixedChannel_eq

/-- The direct rational-polynomial presentations of the same source result. -/
alias pure_rational_orbit_invariant_algebraic :=
  NLQC.PureProtocol.isAlgebraic_rationalInvariant_of_performsUnitary

alias mixed_rational_orbit_invariant_algebraic :=
  NLQC.MixedResource.isAlgebraic_rationalInvariant_of_mixedChannel_eq

/-- The source gate on every positive number of qubits per party, including
identity spectators and its full local-unitary orbit. -/
alias pure_first_qubit_phase_algebraic :=
  NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase

alias mixed_first_qubit_phase_algebraic :=
  NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase

alias pure_first_qubit_one_exact_exclusion :=
  NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one

alias mixed_first_qubit_one_exact_exclusion :=
  NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one

alias pure_first_qubit_one_local_orbit_exact_exclusion :=
  NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one_orbit

alias mixed_first_qubit_one_local_orbit_exact_exclusion :=
  NLQC.MixedResource.mixedChannel_ne_adConj_bitstringControlledPhase_one_orbit

alias first_qubit_controlled_phase_purity :=
  NLQC.purity_bitstringControlledPhase

/-- Exact finite pure implementation forces algebraicity of the complex
phase at any real angle. -/
alias pure_controlled_phase_phase_algebraic :=
  NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_controlledPhase

/-- The same necessary condition holds for common-map finite-mixed channels. -/
alias mixed_controlled_phase_phase_algebraic :=
  NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_controlledPhase

/-- Every nonzero algebraic-angle two-qubit controlled phase excludes all
finite pure and common-map mixed architectures. -/
alias controlled_phase_no_finite_exact_implementation :=
  NLQC.controlledPhase_no_finite_exact_implementation

/-- The named angle-one controlled phase has no finite exact implementation. -/
alias controlled_phase_one_no_finite_exact_implementation :=
  NLQC.controlledPhase_one_no_finite_exact_implementation

/-- The same exact exclusion holds throughout the full local-unitary orbit. -/
alias controlled_phase_local_orbit_no_finite_exact_implementation :=
  NLQC.controlledPhase_orbit_no_finite_exact_implementation

alias exists_no_finite_exact_implementation :=
  NLQC.exists_unitary_no_finite_exact_implementation

alias exists_qualitative_score_gap := NLQC.exists_unitary_qualitative_gap

alias exists_qualitative_diamond_gap := NLQC.exists_unitary_qualitative_diamond_gap

alias pure_swap_footprint_floor := NLQC.PureProtocol.swap_footprint_floor

alias mixed_swap_footprint_floor := NLQC.MixedResource.swap_footprint_floor

alias pure_spectral_floor := NLQC.PureProtocol.unitary_spectral_floor

alias mixed_spectral_floor := NLQC.MixedResource.unitary_spectral_floor

alias pure_exact_schmidt_rank_floor := NLQC.PureProtocol.unitary_exact_schmidt_rank_floor

alias mixed_exact_schmidt_rank_floor := NLQC.MixedResource.unitary_exact_schmidt_rank_floor

alias pure_full_spectral_floor := NLQC.PureProtocol.unitary_full_spectral_floor

alias mixed_full_spectral_floor := NLQC.MixedResource.unitary_full_spectral_floor

alias ae_full_schmidt_rank := NLQC.ae_unitary_operatorSchmidtRank_full

alias ae_positive_smallest_schmidt_weight := NLQC.ae_unitary_pos_schmidtWeight_lower_bound

alias ae_full_spectral_footprint_threshold := NLQC.ae_full_spectral_footprint_threshold

alias exists_score_maximum_protocol := NLQC.exists_unitaryScoreMaximum_protocol

alias score_deficit_eq_zero_iff := NLQC.unitaryScoreDeficit_eq_zero_iff

alias isCompact_pure_reachable := NLQC.isCompact_pureReachable

alias isCompact_mixed_reachable := NLQC.isCompact_mixedReachable

alias exists_general_target_gap := NLQC.exists_general_target_unitary_gap_of_no_finite_exact

alias ae_general_target_gap := NLQC.ae_general_target_unitary_gap

alias exists_charged_controlled_phase_length_bound :=
  NLQC.exists_chargedControlledPhase_length_constant

alias exists_ae_charged_controlled_phase_resource_bound :=
  NLQC.exists_ae_chargedControlledPhase_resource_constant

alias exists_ae_finite_classical_controlled_phase_log_bound :=
  NLQC.exists_ae_finiteControlledPhase_log_bound

alias finite_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_pureReachable_of_quantumFootprint

alias finite_classical_diamond_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_pureReachable_of_quantumFootprint_diamondError

alias finite_mixed_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_pureReachable_of_mixedQuantumFootprint

alias finite_mixed_classical_diamond_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_pureReachable_of_mixedQuantumFootprint_diamondError

alias exists_finite_classical_haar_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_unitary_haar_constant

alias exists_finite_classical_universal_log_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_unitary_universal_log_constant

alias exists_ae_finite_classical_log_bound :=
  NLQC.ClassicalCommunication.exists_ae_finite_classical_log_constant

alias exists_ae_arbitrary_finite_classical_log_bound :=
  NLQC.ClassicalCommunication.exists_ae_arbitrary_finite_classical_log_constant

alias exists_finite_classical_strong_universal_log_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_log_constant

alias exists_ae_finite_loscc_controlled_phase_qubit_bound :=
  NLQC.exists_ae_finiteLOSCCControlledPhase_qubit_bound

alias exists_finite_classical_controlled_phase_length_bound :=
  NLQC.exists_finiteControlledPhase_length_constant

alias exists_finite_classical_controlled_phase_worst_case_bound :=
  NLQC.exists_finiteControlledPhase_worst_case_constant

alias exists_finite_classical_universal_qubit_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_unitary_universal_qubit_constant

alias exists_finite_classical_strong_universal_qubit_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_strong_unitary_universal_qubit_constant

alias exists_ae_finite_classical_qubit_bound :=
  NLQC.ClassicalCommunication.exists_ae_finite_classical_qubit_constant

alias exists_full_group_score_haar_bound :=
  NLQC.exists_haar_fraction_constant

alias exists_full_group_resource_bound :=
  NLQC.exists_universal_resource_constant

alias exists_full_group_qubit_bound :=
  NLQC.exists_universal_qubit_constant

alias exists_full_group_diamond_haar_bound :=
  NLQC.exists_diamond_haar_constant

alias exists_full_group_diamond_resource_bound :=
  NLQC.exists_universal_diamond_resource_constant

alias exists_full_group_diamond_qubit_bound :=
  NLQC.exists_universal_diamond_qubit_constant

alias exists_restricted_haar_bound :=
  NLQC.exists_strongRestrictedHaarBound

alias exists_restricted_diamond_haar_bound :=
  NLQC.exists_strongRestrictedDiamondHaarBound

alias exists_universal_resource_bound :=
  NLQC.exists_strongUniversalResourceBound

alias exists_universal_diamond_resource_bound :=
  NLQC.exists_strongUniversalDiamondResourceBound

alias exists_universal_qubit_bound :=
  NLQC.exists_strongUniversalQubitBound

alias exists_universal_diamond_qubit_bound :=
  NLQC.exists_strongUniversalDiamondQubitBound

alias exists_ae_forbidden_error_threshold :=
  NLQC.exists_ae_unitary_forbidden_error_constant

alias exists_ae_resource_bound :=
  NLQC.exists_ae_unitary_resource_constant

alias exists_ae_diamond_resource_bound :=
  NLQC.exists_ae_diamond_resource_constant

alias exists_ae_physical_resource_bound :=
  NLQC.exists_ae_unitary_physical_resource_constant

alias exists_ae_qubit_bound :=
  NLQC.exists_ae_unitary_qubit_constant

alias exists_ae_diamond_qubit_bound :=
  NLQC.exists_ae_diamond_qubit_constant

alias ae_no_finite_exact_implementation :=
  NLQC.ae_unitary_no_finite_exact_implementation

end NLQC.Results.Unitary
