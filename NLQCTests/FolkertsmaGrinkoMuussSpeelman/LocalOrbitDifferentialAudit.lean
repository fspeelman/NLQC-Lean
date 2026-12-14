module

public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Invariants.LocalOrbitDifferential

@[expose] public section

/-! Full statements and standard-axiom checks for local-orbit scalar derivatives. -/

set_option pp.universes true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @NLQC.matrixExp_smul_mem_unitary
#check @NLQC.hasDerivAt_matrixExp_smul_zero
#check @NLQC.localUnitaryOrbitCurve
#check @NLQC.localUnitaryOrbitCurve_zero
#check @NLQC.localUnitaryOrbitCurve_mem
#check @NLQC.hasDerivAt_localUnitaryOrbitCurve_zero
#check @NLQC.fderiv_eq_zero_of_localSkew

set_option pp.universes false

/-- info: 'NLQC.matrixExp_smul_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.matrixExp_smul_mem_unitary

/-- info: 'NLQC.hasDerivAt_localUnitaryOrbitCurve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.hasDerivAt_localUnitaryOrbitCurve_zero

/-- info: 'NLQC.fderiv_eq_zero_of_localSkew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NLQC.fderiv_eq_zero_of_localSkew

open NLQC
open scoped Matrix.Norms.Frobenius

universe u v

example {ιA : Type u} {ιB : Type v}
    [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (f : Matrix (ιA × ιB) (ιA × ιB) ℂ → ℝ)
    {U a b : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hdiff : DifferentiableAt ℝ f U)
    (hinv : ∀ V ∈ unitaryDoubleOrbit ιA ιB U, f V = f U)
    (ha : a ∈ localSkew ιA ιB) (hb : b ∈ localSkew ιA ιB) :
    fderiv ℝ f U (b * U + U * a) = 0 :=
  fderiv_eq_zero_of_localSkew f hdiff hinv ha hb
