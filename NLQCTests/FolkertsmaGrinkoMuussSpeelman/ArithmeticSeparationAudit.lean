module

public import NLQC.Math.Arithmetic.SeparationCertificate

@[expose] public section

/-!
# Unconditional integer factor and cosine certificates

Full types retain input/output systems, all premises and constants.

-/

set_option pp.universes false
set_option pp.deepTerms true
set_option format.width 120

set_option pp.universes true in
#check @NLQC.divideYPower_factorization

/-- info: 'NLQC.divideYPower_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.divideYPower_factorization

set_option pp.universes true in
#check @NLQC.yPrimitive_constant_ne_zero

/-- info: 'NLQC.yPrimitive_constant_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.yPrimitive_constant_ne_zero

set_option pp.universes true in
#check @NLQC.bivariate_primitive_root_certificate

/-- info: 'NLQC.bivariate_primitive_root_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bivariate_primitive_root_certificate

set_option pp.universes true in
#check @NLQC.bivariateOfMv_ne_zero

/-- info: 'NLQC.bivariateOfMv_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bivariateOfMv_ne_zero

set_option pp.universes true in
#check @NLQC.bivariateOfMv_degreeLE

/-- info: 'NLQC.bivariateOfMv_degreeLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bivariateOfMv_degreeLE

set_option pp.universes true in
#check @NLQC.bivariateOfMv_heightLE

/-- info: 'NLQC.bivariateOfMv_heightLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bivariateOfMv_heightLE

set_option pp.universes true in
#check @NLQC.bivariateEval_bivariateOfMv

/-- info: 'NLQC.bivariateEval_bivariateOfMv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bivariateEval_bivariateOfMv

set_option pp.universes true in
#check @NLQC.cosineTransform_natDegree

/-- info: 'NLQC.cosineTransform_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.cosineTransform_natDegree

set_option pp.universes true in
#check @NLQC.cosineTransform_height_le

/-- info: 'NLQC.cosineTransform_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.cosineTransform_height_le

set_option pp.universes true in
#check @NLQC.abs_cosine_eval_eq_inv_pow_norm_transform

/-- info: 'NLQC.abs_cosine_eval_eq_inv_pow_norm_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.abs_cosine_eval_eq_inv_pow_norm_transform

set_option pp.universes true in
#check @NLQC.one_le_abs_integerPolynomialEval_of_constant

/-- info: 'NLQC.one_le_abs_integerPolynomialEval_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.one_le_abs_integerPolynomialEval_of_constant

set_option pp.universes true in
#check @NLQC.one_le_abs_cosineTransform_top_coeff

/-- info: 'NLQC.one_le_abs_cosineTransform_top_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.one_le_abs_cosineTransform_top_coeff

set_option pp.universes true in
#check @NLQC.one_le_cosineTransform_height_bound

/-- info: 'NLQC.one_le_cosineTransform_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.one_le_cosineTransform_height_bound

set_option pp.universes true in
#check @NLQC.bivariate_cosine_gap_lower_bound_of_complex_separation

/-- info: 'NLQC.bivariate_cosine_gap_lower_bound_of_complex_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.bivariate_cosine_gap_lower_bound_of_complex_separation

set_option pp.universes true in
#check @NLQC.polynomial_separation_gap_bound_pos

/-- info: 'NLQC.polynomial_separation_gap_bound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.polynomial_separation_gap_bound_pos

set_option pp.universes true in
#check @NLQC.abs_cos_one_eval_eq_inv_pow_norm_transform

/-- info: 'NLQC.abs_cos_one_eval_eq_inv_pow_norm_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.abs_cos_one_eval_eq_inv_pow_norm_transform
