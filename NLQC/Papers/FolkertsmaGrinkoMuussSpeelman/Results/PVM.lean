module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.FiniteClassicalSpectralFloors
public import NLQC.Core.Models.ClassicalCommunication.BorelMixedCompression
public import NLQC.Core.Models.ClassicalCommunication.BorelRankCompression
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.Quantitative
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.AlmostEveryExact
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.PVMQualitativeGap
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.PVMRankFloor
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.AlmostEveryQualitativeGap
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.GeneralizedBellBasis
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.GenericSpectralThresholds
public import NLQC.Core.Models.ClassicalCommunication.FiniteMixedCompression
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalHaar
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalAlmostEvery
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ArbitraryFiniteClassicalAlmostEvery
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteClassicalQubits
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.NearBellUniversalExplicit

@[expose] public section

/-!
# Main projective-measurement results
-/

namespace NLQC.Results.PVM

/-- Direct spectral bounds for the resource and quantum messages alone. -/
alias finite_classical_score_spectral_bound :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.scorePVM_le_max_column_schmidtMass

alias finite_mixed_classical_score_spectral_bound :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_scorePVM_le_max_column_schmidtMass

alias finite_classical_tv_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.pvm_spectral_floor_of_pvmTVError

alias finite_mixed_classical_tv_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_pvm_spectral_floor_of_pvmTVError

alias finite_classical_bell_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.generalizedBellPVM_quantumFootprint_floor

alias finite_mixed_classical_bell_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_generalizedBellPVM_quantumFootprint_floor

alias finite_classical_bell_tv_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.generalizedBellPVM_quantumFootprint_floor_of_pvmTVError

alias finite_mixed_classical_bell_tv_quantum_footprint_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_generalizedBellPVM_quantumFootprint_floor_of_pvmTVError

alias finite_classical_full_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.pvm_full_spectral_floor

alias finite_mixed_classical_full_spectral_floor :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mixed_pvm_full_spectral_floor

alias ae_finite_classical_full_spectral_threshold :=
  NLQC.ae_finite_classical_full_spectral_threshold

alias borel_mixed_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_mixedQuantumFootprint

alias borel_mixed_classical_tv_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_mixedQuantumFootprint_pvmTVError

alias borel_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint

alias borel_classical_tv_reachable_transfer :=
  NLQC.ClassicalCommunication.StandardBorelClassicalProtocol.mem_purePVMReachable_of_quantumFootprint_pvmTVError

alias exists_ae_arbitrary_finite_classical_log_bound :=
  NLQC.ClassicalCommunication.exists_ae_arbitrary_finite_classical_log_constant

alias exists_no_finite_exact_implementation :=
  NLQC.exists_pvm_no_finite_exact_implementation

alias exists_qualitative_gap := NLQC.exists_pvm_qualitative_gap

alias pure_footprint_floor := NLQC.PureProtocol.pvm_footprint_floor

alias mixed_footprint_floor := NLQC.MixedResource.pvm_footprint_floor

alias pure_spectral_allocation := NLQC.PureProtocol.pvm_spectral_allocation

alias mixed_spectral_allocation := NLQC.MixedResource.pvm_spectral_allocation

alias pure_exact_schmidt_rank_floor := NLQC.PureProtocol.pvm_exact_schmidt_rank_floor

alias mixed_exact_schmidt_rank_floor := NLQC.MixedResource.pvm_exact_schmidt_rank_floor

alias pure_full_spectral_floor := NLQC.PureProtocol.pvm_full_spectral_floor

alias mixed_full_spectral_floor := NLQC.MixedResource.pvm_full_spectral_floor

alias ae_full_column_schmidt_rank := NLQC.ae_pvmColumnSchmidtRank_full

alias ae_positive_smallest_column_schmidt_weight :=
  NLQC.ae_pvm_pos_uniform_schmidtWeight_lower_bound

alias ae_full_spectral_footprint_threshold := NLQC.ae_full_spectral_footprint_threshold

alias finite_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_purePVMReachable_of_quantumFootprint

alias finite_classical_tv_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_purePVMReachable_of_quantumFootprint_pvmTVError

alias finite_mixed_classical_score_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_purePVMReachable_of_mixedQuantumFootprint

alias finite_mixed_classical_tv_reachable_transfer :=
  NLQC.ClassicalCommunication.FiniteClassicalProtocol.mem_purePVMReachable_of_mixedQuantumFootprint_pvmTVError

alias exists_finite_classical_haar_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_pvm_haar_constant

alias exists_finite_classical_universal_log_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_pvm_universal_log_constant

alias exists_ae_finite_classical_log_bound :=
  NLQC.ClassicalCommunication.exists_ae_finite_classical_log_constant

alias exists_finite_classical_universal_qubit_bound :=
  NLQC.ClassicalCommunication.exists_finite_classical_pvm_universal_qubit_constant

alias exists_ae_finite_classical_qubit_bound :=
  NLQC.ClassicalCommunication.exists_ae_finite_classical_qubit_constant

alias generalized_bell_basis := NLQC.generalizedBellUnitary

alias pure_bell_footprint_floor := NLQC.PureProtocol.generalizedBellPVM_footprint_floor

alias mixed_bell_footprint_floor := NLQC.MixedResource.generalizedBellPVM_footprint_floor

alias pure_universal_cubic_floor := NLQC.PurePVMUniversalScore.cubic_floor

alias mixed_universal_cubic_floor := NLQC.MixedPVMUniversalScore.cubic_floor

alias pure_universal_quarter_floor := NLQC.PurePVMUniversalScore.cubic_quarter_floor

alias mixed_universal_quarter_floor := NLQC.MixedPVMUniversalScore.cubic_quarter_floor

alias pure_universal_qubit_floor := NLQC.PurePVMUniversalScore.cubic_qubit_floor

alias mixed_universal_qubit_floor := NLQC.MixedPVMUniversalScore.cubic_qubit_floor

alias pure_universal_tv_cubic_floor := NLQC.PurePVMUniversalTV.cubic_floor

alias mixed_universal_tv_cubic_floor := NLQC.MixedPVMUniversalTV.cubic_floor

alias pure_universal_tv_qubit_floor := NLQC.PurePVMUniversalTV.cubic_qubit_floor

alias mixed_universal_tv_qubit_floor := NLQC.MixedPVMUniversalTV.cubic_qubit_floor

alias exists_score_maximum_protocol := NLQC.exists_pvmScoreMaximum_protocol

alias score_deficit_eq_zero_iff := NLQC.pvmScoreDeficit_eq_zero_iff

alias isCompact_pure_reachable := NLQC.isCompact_purePVMReachable

alias isCompact_mixed_reachable := NLQC.isCompact_mixedPVMReachable

alias exists_general_target_gap := NLQC.exists_general_target_pvm_gap_of_no_finite_exact

alias ae_general_target_gap := NLQC.ae_general_target_pvm_gap

alias exists_full_group_score_haar_bound :=
  NLQC.exists_pvm_haar_fraction_constant

alias exists_full_group_tv_haar_bound :=
  NLQC.exists_pvm_tv_haar_constant

alias exists_universal_resource_bound :=
  NLQC.exists_pvm_universal_resource_constant

alias exists_universal_qubit_bound :=
  NLQC.exists_pvm_universal_qubit_constant

/-- Explicit universal PVM bound (Theorem B(ii)) for `d ≥ 2`:
`K ≥ max(d³(1 − ε)², d² √ln(1/ε)/36)`, score and joint TV, pure and common-map mixed. -/
alias universal_explicit_resource_bound := NLQC.pvmUniversal_explicit

/-- Explicit universal PVM bound for `d ≥ 3`: `K ≥ max(d³(1 − ε)², d² √ln(1/ε)/27)`. -/
alias universal_explicit_resource_bound_of_three := NLQC.pvmUniversal_explicit_of_three

/-- Theorem B(ii) in its displayed form with `c = 1/36`. -/
alias universal_max_resource_bound_explicit := NLQC.pvmUniversal_max_explicit

/-- `log₂ K ≥ max(3n − 2, 2n + ½ log₂ ln(1/ε) − 6)` at `d = 2ⁿ`. -/
alias universal_qubit_bound_explicit := NLQC.pvmUniversal_qubit_explicit

/-- Offset `5` once `n ≥ 2`. -/
alias universal_qubit_bound_explicit_of_two := NLQC.pvmUniversal_qubit_explicit_of_two

/-- The near-Bell Haar estimate with explicit factors at tube radius at most `1/2`. -/
alias near_bell_haar_bound_explicit := NLQC.nearBell_haar_le_sharp

alias exists_ae_forbidden_error_threshold :=
  NLQC.exists_ae_pvm_forbidden_error_constant

alias exists_ae_resource_bound :=
  NLQC.exists_ae_pvm_resource_constant

alias exists_ae_tv_resource_bound :=
  NLQC.exists_ae_pvm_tv_resource_constant

alias exists_ae_physical_resource_bound :=
  NLQC.exists_ae_pvm_physical_resource_constant

alias exists_ae_qubit_bound :=
  NLQC.exists_ae_pvm_qubit_constant

alias exists_ae_tv_qubit_bound :=
  NLQC.exists_ae_pvm_tv_qubit_constant

alias ae_no_finite_exact_implementation :=
  NLQC.ae_pvm_no_finite_exact_implementation

end NLQC.Results.PVM
