module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.RationalInvariantPolynomial

@[expose] public section

/-! Full types and axioms of rational target-entry polynomial evaluation. -/

set_option pp.deepTerms true
set_option pp.maxSteps 1000000

set_option pp.universes true in
#check @NLQC.rationalMatrixInvariant

set_option pp.universes true in
#check @NLQC.rationalMatrixCoordinates_targetCoordinates
#print axioms NLQC.rationalMatrixCoordinates_targetCoordinates

set_option pp.universes true in
#check @NLQC.targetInvariantPolynomial_evaluate
/-- info: 'NLQC.targetInvariantPolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.targetInvariantPolynomial_evaluate

set_option pp.universes true in
#check @NLQC.contDiff_rationalMatrixInvariant
/-- info: 'NLQC.contDiff_rationalMatrixInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.contDiff_rationalMatrixInvariant
