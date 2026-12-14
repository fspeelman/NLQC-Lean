module

public import NLQC.Math.Semialgebraic.FinitePointCount
public import NLQC.Math.Geometry.C1PieceFamilyVolume
public import NLQC.Math.Geometry.PolynomialStrictDeriv
public import NLQC.Math.Geometry.DirectVolume.Assembly
public import NLQC.Math.ImageVolume.PolynomialImageVolume
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FixedBudgetStability
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FixedBudgetStabilityPVM
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ExplicitControlledPhaseTranscript
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ExplicitControlledPhaseSharedRandom
public import NLQC.Math.Geometry.PolynomialTube
public import NLQC.Math.Geometry.UnitaryFrobeniusVolume
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.PVMWitnessCutoff
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.OrbitInvariantAlgebraicity
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ExplicitControlledPhaseGelfond
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ExplicitControlledPhaseAngle

@[expose] public section

/-! # Axiom checks for point counts, volume bounds and polynomial derivatives -/

/-- info: 'NLQC.PurePowerZeros.commonZeros_finite_ncard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PurePowerZeros.commonZeros_finite_ncard_le

/-- info: 'NLQC.PurePowerZeros.card_isolatedZeros_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PurePowerZeros.card_isolatedZeros_le

/-- info: 'NLQC.HasSemialgebraicFormat.ncard_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.HasSemialgebraicFormat.ncard_le_of_finite

/-- info: 'NLQC.volume_iUnion_C1Pieces_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.volume_iUnion_C1Pieces_le

/-- info: 'NLQC.PolynomialCalculus.hasStrictFDerivAt_eval_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PolynomialCalculus.hasStrictFDerivAt_eval_pi

/-- info: 'NLQC.PolynomialCalculus.IsLocalExtrOn.exists_lagrange_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PolynomialCalculus.IsLocalExtrOn.exists_lagrange_of_linearIndependent

/-- info: 'NLQC.DirectVolume.polynomialImageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.DirectVolume.polynomialImageVolumeBound

/-- info: 'NLQC.DirectVolume.polynomialImageVolumeBoundWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.DirectVolume.polynomialImageVolumeBoundWith

/-- info: 'NLQC.polynomialImageVolumeBoundWith_imageVolumeConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.polynomialImageVolumeBoundWith_imageVolumeConstant

/-- info: 'NLQC.polynomialImageVolumeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.polynomialImageVolumeBound

/-- info: 'NLQC.DirectVolume.exists_polynomialImageVolume_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.DirectVolume.exists_polynomialImageVolume_constant

/-- info: 'NLQC.DirectVolume.exists_polynomial_tube_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.DirectVolume.exists_polynomial_tube_constant

/-- info: 'NLQC.volume_unitaryFrobeniusTube_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.volume_unitaryFrobeniusTube_ge

/-- info: 'NLQC.unitaryFrobeniusVolume_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.unitaryFrobeniusVolume_ge

/-- info: 'NLQC.PVMReverseBlocks.witnessFormat_nearBell_rank_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PVMReverseBlocks.witnessFormat_nearBell_rank_error

/-- info: 'NLQC.PVMReverseBlocks.IsValid.local_velocity_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PVMReverseBlocks.IsValid.local_velocity_decomposition

/-- info: 'NLQC.purity_isRationalOrbitInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_isRationalOrbitInvariant

/-- info: 'NLQC.Gelfond.norm_eval_exp_I_ge_of_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Gelfond.norm_eval_exp_I_ge_of_irreducible

/-- info: 'NLQC.Gelfond.norm_eval_exp_I_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Gelfond.norm_eval_exp_I_ge

/-- info: 'NLQC.Gelfond.eq_zero_of_norm_small_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Gelfond.eq_zero_of_norm_small_angle

/-- info: 'NLQC.Gelfond.norm_eval_exp_angle_ge_of_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Gelfond.norm_eval_exp_angle_ge_of_irreducible

/-- info: 'NLQC.Gelfond.norm_eval_exp_angle_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Gelfond.norm_eval_exp_angle_ge

/-- info: 'NLQC.polynomialTypeTranscendenceMeasureExpAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.polynomialTypeTranscendenceMeasureExpAngle

/-- info: 'NLQC.exists_explicit_controlledPhaseLeastDeficit_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhaseLeastDeficit_lower_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_protocol_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_protocol_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_iterated_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_iterated_log_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_quantum_iterated_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_quantum_iterated_log_bound

/-- info: 'NLQC.exists_controlledPhase_certificate_eliminant_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_controlledPhase_certificate_eliminant_sharp

/-- info: 'NLQC.exists_controlledPhase_one_eliminant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_controlledPhase_one_eliminant

/-- info: 'NLQC.controlledPhase_one_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_one_lower_bound

/-- info: 'NLQC.controlledPhase_one_protocol_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_one_protocol_bound

/-- info: 'NLQC.controlledPhase_one_iterated_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_one_iterated_log_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_one_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_lower_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_one_protocol_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_protocol_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_one_iterated_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_iterated_log_bound

/-- info: 'NLQC.exists_pow_le_of_saOn_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_pow_le_of_saOn_graph

/-- info: 'NLQC.lojasiewicz_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.lojasiewicz_inequality

/-- info: 'NLQC.exists_stability_of_familyMax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_stability_of_familyMax

/-- info: 'NLQC.FixedBudget.exists_fixedBudget_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.FixedBudget.exists_fixedBudget_stability

/-- info: 'NLQC.FixedBudget.exists_exactSet_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.FixedBudget.exists_exactSet_eq_iUnion_orbits

/-- info: 'NLQC.PhysicalPolynomial.pvmScoreNumeratorPolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.pvmScoreNumeratorPolynomial_evaluate

/-- info: 'NLQC.FixedBudget.exists_fixedBudget_stability_pvm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.FixedBudget.exists_fixedBudget_stability_pvm

/-- info: 'NLQC.FixedBudget.exists_pvmExactSet_eq_iUnion_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.FixedBudget.exists_pvmExactSet_eq_iUnion_orbits

/-- info: 'NLQC.exists_isometry_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_isometry_extension

/-- info: 'NLQC.ClassicalCommunication.FiniteClassicalProtocol.purify_operationalChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.FiniteClassicalProtocol.purify_operationalChannel

/-- info: 'NLQC.ClassicalCommunication.exists_transcript_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ClassicalCommunication.exists_transcript_representative

/-- info: 'NLQC.TranscriptPolynomial.card_tCoordIndex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.TranscriptPolynomial.card_tCoordIndex_le

/-- info: 'NLQC.Deformation.exists_eliminant_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.Deformation.exists_eliminant_of_family

/-- info: 'NLQC.exists_controlledPhase_certificate_eliminant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_controlledPhase_certificate_eliminant

/-- info: 'NLQC.exists_transcript_deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_transcript_deficit_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_one_quantum_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_quantum_tradeoff

/-- info: 'NLQC.exists_explicit_controlledPhase_one_borel_quantum_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_borel_quantum_tradeoff

/-- info: 'NLQC.exists_explicit_controlledPhase_one_sixth_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_sixth_power

/-- info: 'NLQC.exists_explicit_controlledPhase_one_sixth_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_sixth_log_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_one_loscc_qubit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_loscc_qubit_bound

/-- info: 'NLQC.exists_explicit_controlledPhase_one_sharedRandom_quantum_tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_explicit_controlledPhase_one_sharedRandom_quantum_tradeoff
