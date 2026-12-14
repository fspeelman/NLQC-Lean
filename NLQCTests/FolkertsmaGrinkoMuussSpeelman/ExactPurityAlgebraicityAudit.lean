module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.ExactPurityAlgebraicity

@[expose] public section

/-! Full statements and axioms for actual finite-architecture purity algebraicity. -/

set_option pp.universes true in
#check @NLQC.rationalSemialgebraic_exactWitnessCoordinateSet
set_option pp.universes true in
#check @NLQC.exactWitnessPurityMap_apply
set_option pp.universes true in
#check @NLQC.exactWitnessPurityMap_image
set_option pp.universes true in
#check @NLQC.rationalSemialgebraic_shapePurityValues
set_option pp.universes true in
#check @NLQC.isAlgebraic_of_mem_shapePurityValues
set_option pp.universes true in
#check @NLQC.isAlgebraic_of_mem_exactPurityValues
set_option pp.universes true in
#check @NLQC.isAlgebraic_int_of_mem_exactPurityValues

/-- info: 'NLQC.rationalSemialgebraic_shapePurityValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.rationalSemialgebraic_shapePurityValues
/-- info: 'NLQC.isAlgebraic_of_mem_exactPurityValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.isAlgebraic_of_mem_exactPurityValues
/-- info: 'NLQC.isAlgebraic_int_of_mem_exactPurityValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.isAlgebraic_int_of_mem_exactPurityValues

example (d : ℕ) {t : ℝ} (ht : t ∈ NLQC.exactPurityValues d) :
    IsAlgebraic ℚ t := NLQC.isAlgebraic_of_mem_exactPurityValues d ht

set_option pp.universes true in
#check @NLQC.RationalSemialgebraic.polynomial_zero_int
/-- info: 'NLQC.RationalSemialgebraic.polynomial_zero_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalSemialgebraic.polynomial_zero_int
