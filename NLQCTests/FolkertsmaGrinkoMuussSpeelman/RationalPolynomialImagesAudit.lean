module

public import NLQC.Math.Semialgebraic.RationalPolynomialImages

@[expose] public section

/-! Full types and axioms for rational polynomial graphs and images. -/

open NLQC

set_option pp.universes true in
#check @RationalSemialgebraic.coordinate_equiv_image
set_option pp.universes true in
#check @RationalSemialgebraic.last_projection
set_option pp.universes true in
#check @RationalSemialgebraic.polynomial_graph
set_option pp.universes true in
#check @RationalSemialgebraic.polynomial_image
set_option pp.universes true in
#check @RationalSemialgebraic.polynomial_graph_rat
set_option pp.universes true in
#check @RationalSemialgebraic.polynomial_image_rat

/-- info: 'NLQC.RationalSemialgebraic.last_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalSemialgebraic.last_projection
/-- info: 'NLQC.RationalSemialgebraic.polynomial_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalSemialgebraic.polynomial_graph
/-- info: 'NLQC.RationalSemialgebraic.polynomial_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalSemialgebraic.polynomial_image
/-- info: 'NLQC.RationalSemialgebraic.polynomial_image_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.RationalSemialgebraic.polynomial_image_rat
