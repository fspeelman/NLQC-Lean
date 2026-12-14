module

public import NLQC.Math.Arithmetic.PhysicalScorePolynomial

@[expose] public section

/-! # integer score encoding with separate target coordinates -/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.card_physicalScoreCoordinateIndex

/-- info: 'NLQC.PhysicalPolynomial.card_physicalScoreCoordinateIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.card_physicalScoreCoordinateIndex

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.physicalGlobalPolynomial_degree_le

/-- info: 'NLQC.PhysicalPolynomial.physicalGlobalPolynomial_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalGlobalPolynomial_degree_le

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.physicalGlobalPolynomial_evaluate

/-- info: 'NLQC.PhysicalPolynomial.physicalGlobalPolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalGlobalPolynomial_evaluate

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.physicalScoreNumeratorPolynomial_degree_le

/-- info: 'NLQC.PhysicalPolynomial.physicalScoreNumeratorPolynomial_degree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalScoreNumeratorPolynomial_degree_le

set_option pp.universes true in
#check @NLQC.PhysicalPolynomial.physicalScoreNumeratorPolynomial_evaluate

/-- info: 'NLQC.PhysicalPolynomial.physicalScoreNumeratorPolynomial_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.PhysicalPolynomial.physicalScoreNumeratorPolynomial_evaluate

open NLQC NLQC.PhysicalPolynomial

-- Target entries are not silently counted as physical coordinates.
example (s : Fin 8 → ℕ) :
    Fintype.card (PhysicalScoreCoordinateIndex 2 s) =
      physicalRawRealCoordinateCount 2 s + 32 := by
  simpa using card_physicalScoreCoordinateIndex 2 s
