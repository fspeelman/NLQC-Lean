module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PVMPathFactorization
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.PaperFoundations
public import NLQC.Math.Semialgebraic.PiecewiseC1
public import NLQC.Math.Semialgebraic.Paths
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.FiniteUnion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.CompressionFiniteOrbits
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.UnequalDimensions
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.RigidityStatements
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.BitstringExactExclusion
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.OrbitInvariantAlgebraicity
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.AlmostEveryExact
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Bounds.FiniteLocalization
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.SpectatorControlledPhasePurity

@[expose] public section

/-!
# The exact paper, by source label
-/

namespace NLQC.Results.ExactPaper

/-! ### Preliminaries -/

/-- `lem:compression_state`. -/
alias lem_compression_state := NLQC.compression_state
/-- `def:orbit` is `NLQC.unitaryDoubleOrbit`; `lem:orbitHaarNull`, for all
local dimensions at least two. -/
alias lem_orbitHaarNull := NLQC.unitaryHaar_unitaryDoubleOrbit_eq_zero
/-- The source Haar measure. -/
alias def_haar_measure := NLQC.unitaryHaar_isHaar_characterization
/-- `fact:stinespring`. -/
alias fact_stinespring := NLQC.exists_stinespring
/-- `fact:TS`, projection and coordinate functions. -/
alias fact_TS := NLQC.fact_TS_projection
alias fact_TS_coordinates := NLQC.SemialgebraicMapOn.coordinate
/-- `fact:linear-ode`. -/
alias fact_linear_ode := NLQC.linearODE_existsUnique
alias fact_linear_ode_matrix := NLQC.linearODE_existsUnique_matrix
/-- `fact:components`. -/
alias fact_components := NLQC.fact_components
/-- `fact:paths`. -/
alias fact_paths := NLQC.fact_paths
/-- `fact:piecewise`, scalar and coordinatewise vector forms. -/
alias fact_piecewise := NLQC.fact_piecewise
alias fact_piecewise_vector := NLQC.fact_piecewise_vector

/-! ### The unitary task -/

/-- `thm:badHaarNull`, by orbit counting. -/
alias thm_badHaarNull := NLQC.unitaryHaar_exactUnitaryBad_eq_zero
/-- `thm:badHaarNull`, almost-every form with arbitrary finite registers and
common-map mixed resources. -/
alias thm_badHaarNull_ae := NLQC.ae_unitary_no_finite_exact_implementation
/-- `rem:qudits`. -/
alias rem_qudits := NLQC.ae_unitary_no_exact_protocol_gen
/-- `lem:rigidity`. -/
alias lem_rigidity := NLQC.rigidity_of_pure_states
/-- `cor:reformulation`. -/
alias cor_reformulation := NLQC.PureProtocol.performsUnitary_iff_frozen
/-- `lem:frozendilation`. -/
alias lem_frozendilation := NLQC.mem_exactUnitaryBad_iff_frozen
/-- `def:strategy` is `NLQC.targetExactWitnessSet`; `lem:algebraic`. -/
alias lem_algebraic := NLQC.exactUnitaryBad_eq_iUnion_exactTargets
alias lem_algebraic_arbitrary_registers := NLQC.PureProtocol.mem_exactUnitaryBad
/-- `rem:compression`. -/
alias rem_compression := NLQC.exists_finset_exactUnitaryFixedRank_eq_iUnion_orbits
/-- `app:compression`. -/
alias app_compression := NLQC.PureProtocol.exists_compressed_forward_bounds
/-- `prop:derivative`. -/
alias prop_derivative := NLQC.exists_localSkew_target_velocity
/-- `lem:smoothsameorbit` (for every continuous path). -/
alias lem_smoothsameorbit := NLQC.mem_unitaryDoubleOrbit_of_continuousOn_path
/-- `prop:component`. -/
alias prop_component := NLQC.mem_unitaryDoubleOrbit_of_mem_connectedComponentIn
/-- `cor:archOnlyFiniteOrbits`. -/
alias cor_archOnlyFiniteOrbits := NLQC.exists_finset_exactTargets_eq_iUnion_orbits
/-- `lem:finiteunion`: `Bad` is the union over architectures and the finitely
many connected components of each strategy set. -/
alias lem_finiteunion := NLQC.exactUnitaryBad_eq_iUnion_strategyComponents
alias lem_finiteunion_components := NLQC.exactUnitaryBad_eq_iUnion_components
/-- `lem:finiteunionoforbits`. -/
alias lem_finiteunionoforbits := NLQC.exists_exactUnitaryBad_eq_iUnion_orbits

/-! ### The explicit target -/

/-- `lem:algebraic-values`. -/
alias lem_algebraic_values := NLQC.PureProtocol.isAlgebraic_orbitInvariant_of_performsUnitary
alias lem_algebraic_values_mixed := NLQC.MixedResource.isAlgebraic_orbitInvariant_of_mixedChannel_eq
/-- `lem:purity`. -/
alias lem_purity := NLQC.purity_bitstringControlledPhase
/-- `lem:purity`, first assertion: the operator purity is a rational polynomial in the
real and imaginary parts of the entries and is constant on every local-unitary orbit,
the hypotheses of `lem:algebraic-values`. -/
alias lem_purity_invariant := NLQC.purity_isRationalOrbitInvariant
/-- `thm:explicit-gate`: exact implementation of `C_θ` forces `exp(iθ)` to be
algebraic; `C_1` and its full local orbit are not exactly implementable. -/
alias thm_explicit_gate := NLQC.PureProtocol.isAlgebraic_exp_angle_of_performsUnitary_bitstringControlledPhase
alias thm_explicit_gate_mixed :=
  NLQC.MixedResource.isAlgebraic_exp_angle_of_mixedChannel_eq_bitstringControlledPhase
alias thm_explicit_gate_one := NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one
alias thm_explicit_gate_one_orbit :=
  NLQC.PureProtocol.not_performsUnitary_bitstringControlledPhase_one_orbit

/-! ### Measurements -/

/-- `thm:measHaarNull` (i). -/
alias thm_measHaarNull_i := NLQC.exists_finset_pvmExactTargets_eq_iUnion_orbits
/-- `thm:measHaarNull` (ii). -/
alias thm_measHaarNull_ii := NLQC.unitaryHaar_exactPVMBad_eq_zero
alias thm_measHaarNull_ii_ae := NLQC.ae_pvm_no_finite_exact_implementation
/-- `lem:rigidity-pvm`. -/
alias lem_rigidity_pvm := NLQC.twoSidedExact_iff_flag
/-- `lem:labels`. -/
alias lem_labels := NLQC.duplicated_labels
/-- `lem:algebraic-pvm`: the strategy locus is a polynomial zero set, and the
fixed-architecture targets are the implementable basis matrices. -/
alias lem_algebraic_pvm_i := NLQC.isPolyZeroSet_isExactPVMWitness
alias lem_algebraic_pvm_ii := NLQC.pvmExactTargets_eq_protocols
alias lem_algebraic_pvm_union := NLQC.exactPVMBad_eq_iUnion_pvmExactTargets
/-- `prop:derivative-pvm`. -/
alias prop_derivative_pvm := NLQC.exists_continuous_pvm_generators
/-- `lem:smoothsameorbit-pvm`. -/
alias lem_smoothsameorbit_pvm := NLQC.pvm_path_factorization
/-- `prop:component-pvm`. -/
alias prop_component_pvm := NLQC.mem_pvmBasisOrbit_of_mem_connectedComponentIn
/-- `lem:orbitHaarNull-pvm`. -/
alias lem_orbitHaarNull_pvm := NLQC.unitaryHaar_pvmBasisOrbit_eq_zero
/-- `cor:localizable`. -/
alias cor_localizable := NLQC.ClassicalCommunication.finite_exact_localization_haar_null

end NLQC.Results.ExactPaper
