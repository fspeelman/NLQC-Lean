module

public import NLQC.Math.Arithmetic.PhysicalPolynomialEncoding

@[expose] public section

/-! # five-block integer physical-constraint encoding -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.physicalCoordinatesEquiv

/-- info: 'NLQC.PhysicalPolynomial.physicalCoordinatesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalCoordinatesEquiv

#check @NLQC.PhysicalPolynomial.card_physicalCoordinateIndex

/-- info: 'NLQC.PhysicalPolynomial.card_physicalCoordinateIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.card_physicalCoordinateIndex

#check @NLQC.PhysicalPolynomial.physicalConstraintPolynomial_degree_le
#check @NLQC.PhysicalPolynomial.physicalConstraintSumSquares_degree_le

/-- info: 'NLQC.PhysicalPolynomial.physicalConstraintSumSquares_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalConstraintSumSquares_degree_le

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.physicalConstraintSumSquares_eval_eq_zero_iff

/-- info: 'NLQC.PhysicalPolynomial.physicalConstraintSumSquares_eval_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalConstraintSumSquares_eval_eq_zero_iff

#check @NLQC.PhysicalPolynomial.physicalConstraintSumSquares_eval_coordinates_eq_zero_iff

/-- info: 'NLQC.PhysicalPolynomial.physicalConstraintSumSquares_eval_coordinates_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalConstraintSumSquares_eval_coordinates_eq_zero_iff

example : Fintype.card (NLQC.PhysicalPolynomial.PhysicalCoordinateIndex 0 (fun _ => 0)) = 0 := by
  rw [NLQC.PhysicalPolynomial.card_physicalCoordinateIndex]
  norm_num [NLQC.physicalRawRealCoordinateCount]

example : NLQC.PhysicalPolynomial.unitResourceConstraint
    (σ := Unit) (ε := Fin 0) (fun _ => ()) = -1 := by
  simp [NLQC.PhysicalPolynomial.unitResourceConstraint]
