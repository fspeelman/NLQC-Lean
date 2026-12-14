module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.ControlledPhaseLength

@[expose] public section

/-!
# Controlled-phase scalar certificate audit
-/

set_option pp.deepTerms true
set_option pp.universes false
set_option format.width 120

namespace NLQCTests

open NLQC Matrix
open scoped Matrix.Norms.Frobenius

set_option pp.universes true in
#check @NLQC.realign_trace_eq_swap_trace

/-- info: 'NLQC.realign_trace_eq_swap_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.realign_trace_eq_swap_trace

set_option pp.universes true in
#check @NLQC.norm_fderiv_purity_apply_le

/-- info: 'NLQC.norm_fderiv_purity_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.norm_fderiv_purity_apply_le

set_option pp.universes true in
#check @NLQC.fderiv_purity_localSkew_eq_zero

/-- info: 'NLQC.fderiv_purity_localSkew_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.fderiv_purity_localSkew_eq_zero

set_option pp.universes true in
#check @NLQC.purity_controlledPhase

/-- info: 'NLQC.purity_controlledPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.purity_controlledPhase

set_option pp.universes true in
#check @NLQC.controlledPhase_eq_phaseFamily_upper

/-- info: 'NLQC.controlledPhase_eq_phaseFamily_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_eq_phaseFamily_upper

set_option pp.universes true in
#check @NLQC.controlledPhase_eq_phaseFamily_lower

/-- info: 'NLQC.controlledPhase_eq_phaseFamily_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.controlledPhase_eq_phaseFamily_lower

set_option pp.universes true in
#check @NLQC.exists_phasePurity_inverse_lipschitz_upper

/-- info: 'NLQC.exists_phasePurity_inverse_lipschitz_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_phasePurity_inverse_lipschitz_upper

set_option pp.universes true in
#check @NLQC.exists_phasePurity_inverse_lipschitz_lower

/-- info: 'NLQC.exists_phasePurity_inverse_lipschitz_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_phasePurity_inverse_lipschitz_lower

set_option pp.universes true in
#check @NLQC.ReverseBlocks.fderiv_coordinatePurity_eq_residual

/-- info: 'NLQC.ReverseBlocks.fderiv_coordinatePurity_eq_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ReverseBlocks.fderiv_coordinatePurity_eq_residual

set_option pp.universes true in
#check @NLQC.ReverseBlocks.thickenedScalarPurityPolynomial_degree

/-- info: 'NLQC.ReverseBlocks.thickenedScalarPurityPolynomial_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ReverseBlocks.thickenedScalarPurityPolynomial_degree

set_option pp.universes true in
#check @NLQC.ReverseBlocks.scalarPurityWitnessFormat_source_radius_lt_three

/-- info: 'NLQC.ReverseBlocks.scalarPurityWitnessFormat_source_radius_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.ReverseBlocks.scalarPurityWitnessFormat_source_radius_lt_three

set_option pp.universes true in
#check @NLQC.pureReachable_purity_mem_scalarWitness

/-- info: 'NLQC.pureReachable_purity_mem_scalarWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.pureReachable_purity_mem_scalarWitness

set_option pp.universes true in
#check @NLQC.mixedReachable_purity_mem_scalarWitness

/-- info: 'NLQC.mixedReachable_purity_mem_scalarWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.mixedReachable_purity_mem_scalarWitness

set_option pp.universes true in
#check @NLQC.exists_scalarPurityWitness_volume_constant

/-- info: 'NLQC.exists_scalarPurityWitness_volume_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_scalarPurityWitness_volume_constant

set_option pp.universes true in
#check @NLQC.exists_chargedControlledPhase_length_constant

/-- info: 'NLQC.exists_chargedControlledPhase_length_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.exists_chargedControlledPhase_length_constant

set_option pp.universes true in
#check @NLQC.chargedControlledPhaseAngles_eq_mixed
set_option pp.universes true in
#check @NLQC.volume_le_inverse_lipschitz_image

example (θ : ℝ) : purity (1 / 16) (controlledPhase θ) = (3 + Real.cos θ) / 4 :=
  purity_controlledPhase θ

example {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    controlledPhase θ =
      (phaseFamily 2 (Real.cos θ)).submatrix qubitCornerFlip qubitCornerFlip :=
  controlledPhase_eq_phaseFamily_upper h0 hπ

example {K : ℕ} (s : ReverseShape 2 K) (c : ℝ) (i : Fin 1) :
    ((ReverseBlocks.thickenedScalarPurityPolynomial s c).coordinates i).totalDegree ≤ 72 :=
  ReverseBlocks.thickenedScalarPurityPolynomial_degree s c i

example {K : ℕ} (s : ReverseShape 2 K) (δ : ℝ) :
    (ReverseBlocks.scalarPurityWitnessFormat s δ).numEquations +
      (ReverseBlocks.scalarPurityWitnessFormat s δ).numInequalities = 9 :=
  ReverseBlocks.scalarPurityWitnessFormat_constraint_count s δ

example {K : ℕ} (s : ReverseShape 2 K) (δ : ℝ)
    {z : RealEuclidean (witnessCoordinateBudget 2 K + 1)}
    (hz : z ∈ (ReverseBlocks.scalarPurityWitnessFormat s δ).source) : ‖z‖ < 3 :=
  ReverseBlocks.scalarPurityWitnessFormat_source_radius_lt_three s δ hz

end NLQCTests
