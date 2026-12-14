module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Exact.RationalPolynomialSmoothness

@[expose] public section

/-! Arbitrary smoothness orders, minimal finite index assumptions and standard axioms. -/

open scoped ContDiff

set_option pp.universes true in
#check @NLQC.contDiff_mvPolynomial_eval_comp
set_option pp.universes true in
#check @NLQC.contDiff_mvPolynomial_eval_pi
set_option pp.universes true in
#check @NLQC.contDiff_mvPolynomial_eval_euclidean
set_option pp.universes true in
#check @NLQC.contDiff_mvPolynomial_eval_of_order
set_option pp.universes true in
#check @NLQC.contDiff_rationalMvPolynomial_eval_comp
set_option pp.universes true in
#check @NLQC.contDiff_rationalMvPolynomial_eval_euclidean
set_option pp.universes true in
#check @NLQC.contDiff_rationalMvPolynomial_eval_of_order
set_option pp.universes true in
#check @NLQC.contDiff_mvPolynomial_map_euclidean
set_option pp.universes true in
#check @NLQC.contDiff_polynomialMap_of_order
set_option pp.universes true in
#check @NLQC.contDiff_rationalMvPolynomial_map_euclidean

example {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ σ => MvPolynomial.eval (fun i => x i) p) :=
  NLQC.contDiff_mvPolynomial_eval_euclidean ∞ p

example {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℚ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ σ =>
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fun i => x i) p) :=
  NLQC.contDiff_rationalMvPolynomial_eval_euclidean ∞ p

example {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ σ => MvPolynomial.eval (fun i => x i) p) :=
  NLQC.contDiff_mvPolynomial_eval_euclidean ⊤ p

/-- info: 'NLQC.contDiff_mvPolynomial_eval_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.contDiff_mvPolynomial_eval_comp
/-- info: 'NLQC.contDiff_mvPolynomial_eval_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.contDiff_mvPolynomial_eval_of_order
/-- info: 'NLQC.contDiff_rationalMvPolynomial_eval_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.contDiff_rationalMvPolynomial_eval_of_order
/-- info: 'NLQC.contDiff_polynomialMap_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.contDiff_polynomialMap_of_order
/-- info: 'NLQC.contDiff_rationalMvPolynomial_map_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.contDiff_rationalMvPolynomial_map_euclidean
