module

public import NLQC.Math.Arithmetic.ControlledPhaseScorePolynomial

@[expose] public section

/-! # Two phase coordinates and exact denominator sixteen -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.totalDegree_bind₁_le_of_linear_variables

/-- info: 'NLQC.PhysicalPolynomial.totalDegree_bind₁_le_of_linear_variables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.totalDegree_bind₁_le_of_linear_variables

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.card_phaseScoreCoordinateIndex

/-- info: 'NLQC.PhysicalPolynomial.card_phaseScoreCoordinateIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.card_phaseScoreCoordinateIndex

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_degree_le

/-- info: 'NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_degree_le

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_evaluate

/-- info: 'NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_evaluate

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_evaluate_angle

/-- info: 'NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_evaluate_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.controlledPhaseScoreNumeratorPolynomial_evaluate_angle
