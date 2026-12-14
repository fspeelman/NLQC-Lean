module

public import NLQC.Math.Arithmetic.PhysicalPolynomialConstraints

@[expose] public section

/-! # Integer normalization/isometry equations and their sum of squares -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.unitResourceConstraint_eval_eq_zero_iff
#check @NLQC.PhysicalPolynomial.unitResourceConstraint_degree_le

/-- info: 'NLQC.PhysicalPolynomial.unitResourceConstraint_eval_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.unitResourceConstraint_eval_eq_zero_iff

#check @NLQC.PhysicalPolynomial.isometryRealConstraint_eval
#check @NLQC.PhysicalPolynomial.isometryImagConstraint_eval
set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.isometryConstraints_eval_eq_zero_iff
#check @NLQC.PhysicalPolynomial.isometryRealConstraint_degree_le
#check @NLQC.PhysicalPolynomial.isometryImagConstraint_degree_le

/-- info: 'NLQC.PhysicalPolynomial.isometryConstraints_eval_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.isometryConstraints_eval_eq_zero_iff

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.constraintSumSquares_eval_eq_zero_iff

/-- info: 'NLQC.PhysicalPolynomial.constraintSumSquares_eval_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.constraintSumSquares_eval_eq_zero_iff

#check @NLQC.PhysicalPolynomial.constraintSumSquares_degree_le

/-- info: 'NLQC.PhysicalPolynomial.constraintSumSquares_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.constraintSumSquares_degree_le
