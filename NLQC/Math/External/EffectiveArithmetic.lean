/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.RingTheory.Algebraic.Defs

@[expose] public section

/-!
# Transcendence measures for the explicit controlled-phase bound
-/

namespace NLQC

/-- Every integer coefficient has bit size at most `τ`, i.e. absolute value
below `2^τ`. -/
def IntPolynomialBitsizeLE {σ : Type*} (p : MvPolynomial σ ℤ) (τ : ℕ) : Prop :=
  ∀ m, (p.coeff m).natAbs < 2 ^ τ

/-- Cijsouw 1974, Theorem 1. For every nonzero algebraic `α` there is
`C > 0` such that every nonconstant integer polynomial `P` of degree at most `N`
whose coefficients have absolute value at most `H` satisfies
`|P(e^α)| > exp(-C N² (N + log H))`. -/
def CijsouwTranscendenceMeasureExp : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℚ α →
    ∃ C : ℝ, 0 < C ∧ ∀ (N H : ℕ) (P : Polynomial ℤ), 0 < P.natDegree → P.natDegree ≤ N →
      (∀ i, |P.coeff i| ≤ (H : ℤ)) →
        Real.exp (-(C * (N : ℝ) ^ 2 * ((N : ℝ) + Real.log H))) <
          ‖P.eval₂ (Int.castRingHom ℂ) (Complex.exp α)‖

/-- For every nonzero real algebraic `θ`, `e^{iθ}` has a
transcendence measure of polynomial type: there are `C > 0` and an exponent `c`
such that every nonconstant integer polynomial `P` of degree at most `N` whose
coefficients have absolute value at most `H` satisfies
`|P(e^{iθ})| ≥ exp(-C (N + log H)^c)`. Cijsouw's theorem implies it with `c = 3`
(`CijsouwTranscendenceMeasureExp.polynomialType`). This is the only form used
by `thm:explicit`. -/
def PolynomialTypeTranscendenceMeasureExpAngle : Prop :=
  ∀ θ : ℝ, θ ≠ 0 → IsAlgebraic ℚ θ →
    ∃ (C : ℝ) (c : ℕ), 0 < C ∧ ∀ (N H : ℕ) (P : Polynomial ℤ), 0 < P.natDegree →
      P.natDegree ≤ N → (∀ i, |P.coeff i| ≤ (H : ℤ)) →
        Real.exp (-(C * ((N : ℝ) + Real.log H) ^ c)) ≤
          ‖P.eval₂ (Int.castRingHom ℂ) (Complex.exp ((θ : ℂ) * Complex.I))‖

end NLQC
