module

public import NLQC.Math.Semialgebraic.RationalImages

@[expose] public section

/-! Full statements and axiom checks for coefficient-preserving projection. -/

set_option pp.universes true in
#check @NLQC.polynomialSubring.emod_mem
set_option pp.universes true in
#check @NLQC.rationalPolynomialSubring_finSuccEquiv
set_option pp.universes true in
#check @NLQC.RationalQE.SADef.to_real
set_option pp.universes true in
#check @NLQC.RationalQE.diagramPartition_all
set_option pp.universes true in
#check @NLQC.RationalQE.elim_signVector
set_option pp.universes true in
#check @NLQC.RationalQE.sadef_sign_char
set_option pp.universes true in
#check @NLQC.RationalQE.sadef_proj
set_option pp.universes true in
#check @NLQC.RationalSemialgebraic.semialgebraic
set_option pp.universes true in
#check @NLQC.RationalSemialgebraic.coordinate_preimage
set_option pp.universes true in
#check @NLQC.RationalSemialgebraic.projection
set_option pp.universes true in
#check @NLQC.RationalSemialgebraic.first_projection

/-- info: 'NLQC.RationalQE.sadef_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalQE.sadef_proj
/-- info: 'NLQC.RationalSemialgebraic.first_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalSemialgebraic.first_projection
