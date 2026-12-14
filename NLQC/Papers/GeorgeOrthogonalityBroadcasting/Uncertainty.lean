module

public import NLQC.Core.Protocols.FidelityBounds
public import NLQC.Core.Protocols.GeneralizedUncertainty

@[expose] public section

/-!
# The uncertainty relation of orthogonality broadcasting
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open NLQC.Core.Broadcast

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **`lem:main-text-UR`**: `D(α_θ^Y, α_ω^Y) ≤ |z₁| F(α₀^X, α₁^X) + |z₂| D(α₀^Y, α₁^Y)` with
`z₁ = (sin θ e^{-iφ} - sin ω e^{-iφ'})/2` and `z₂ = (cos θ - cos ω)/2`. -/
theorem main_text_UR (a₀ a₁ : X × Y → ℂ) (θ ω φ φ' : ℝ) :
    traceDist (margY (blochComb a₀ a₁ θ φ) (blochComb a₀ a₁ θ φ))
        (margY (blochComb a₀ a₁ ω φ') (blochComb a₀ a₁ ω φ')) ≤
      ‖((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
          (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2‖ *
          rootFidelity (margX a₀ a₀) (margX a₁ a₁) +
        |(Real.cos θ - Real.cos ω) / 2| * traceDist (margY a₀ a₀) (margY a₁ a₁) :=
  uncertainty_relation a₀ a₁ θ ω φ φ'

/-- **`cor:guessing-probability-UR`**. -/
theorem guessing_probability_UR (a₀ a₁ : X × Y → ℂ) (θ ω φ φ' : ℝ)
    (h₀ : star a₀ ⬝ᵥ a₀ = 1) (h₁ : star a₁ ⬝ᵥ a₁ = 1)
    (hθ : star (blochComb a₀ a₁ θ φ) ⬝ᵥ blochComb a₀ a₁ θ φ = 1)
    (hω : star (blochComb a₀ a₁ ω φ') ⬝ᵥ blochComb a₀ a₁ ω φ' = 1) :
    guessProb (margY (blochComb a₀ a₁ θ φ) (blochComb a₀ a₁ θ φ))
        (margY (blochComb a₀ a₁ ω φ') (blochComb a₀ a₁ ω φ')) ≤
      (‖((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
            (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2‖ *
          √(1 - (2 * guessProb (margX a₀ a₀) (margX a₁ a₁) - 1) ^ 2) +
        |(Real.cos θ - Real.cos ω) / 2| *
          (2 * guessProb (margY a₀ a₀) (margY a₁ a₁) - 1) + 1) / 2 :=
  guessProb_uncertainty a₀ a₁ θ ω φ φ' h₀ h₁ hθ hω

section Generalized

variable {I : Type} [Fintype I] [DecidableEq I]

/-- **`thm:generalized-uncertainty-relation`**, first inequality, sharpened: for every
permutation `σ`, `D(γ_α^Y, γ_β^Y) ≤ Σ_i D(p(i) γ_i^Y, q(σ i) γ_{σ i}^Y) +
½ Σ_i Σ_{j ≠ i} |z_ij| F(γ_i^X, γ_j^X)` with `z_ij = α_i ᾱ_j - β_i β̄_j`. -/
theorem generalized_UR (γ : I → X × Y → ℂ) (α β : I → ℂ) (σ : Equiv.Perm I) :
    traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
        (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) ≤
      ∑ i, traceDist ((‖α i‖ ^ 2 : ℂ) • margY (γ i) (γ i))
          ((‖β (σ i)‖ ^ 2 : ℂ) • margY (γ (σ i)) (γ (σ i))) +
        (1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖α i * star (α j) - β i * star (β j)‖ *
            rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) :=
  generalized_uncertainty_relation γ α β σ

/-- **`thm:generalized-uncertainty-relation`**, first inequality as printed. -/
theorem generalized_UR_source (γ : I → X × Y → ℂ) (α β : I → ℂ) (σ : Equiv.Perm I) :
    traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
        (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) ≤
      ∑ i, traceDist ((‖α i‖ ^ 2 : ℂ) • margY (γ i) (γ i))
          ((‖β (σ i)‖ ^ 2 : ℂ) • margY (γ (σ i)) (γ (σ i))) +
        ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖α i * star (α j) - β i * star (β j)‖ *
            rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) :=
  generalized_uncertainty_relation_source γ α β σ

/-- **`thm:generalized-uncertainty-relation`**, second inequality, for unit vectors `γ_i`:
`D(γ_α^Y, γ_β^Y) ≤ D(p, q) + ½ Σ_i Σ_{j ≠ i} |z_ij| F(γ_i^X, γ_j^X)`. -/
theorem generalized_UR_normalized (γ : I → X × Y → ℂ) (hγ : ∀ i, star (γ i) ⬝ᵥ γ i = 1)
    (α β : I → ℂ) :
    traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
        (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) ≤
      (1 / 2) * ∑ i, |‖α i‖ ^ 2 - ‖β i‖ ^ 2| +
        (1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          ‖α i * star (α j) - β i * star (β j)‖ *
            rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) :=
  generalized_uncertainty_relation_normalized γ hγ α β

end Generalized

/-- **The `D(p, q)` form needs normalized `γ_i`**: for `γ = √2 |0⟩|0⟩`, `α = 1`, `β = 0`,
`D(γ_α^Y, γ_β^Y) = 1 > 1/2 = D(p, q)`. -/
theorem not_generalized_UR_unnormalized :
    ∃ (γ : Unit → Unit × Unit → ℂ) (α β : Unit → ℂ),
      (1 / 2) * ∑ i, |‖α i‖ ^ 2 - ‖β i‖ ^ 2| <
        traceDist (margY (∑ i, α i • γ i) (∑ i, α i • γ i))
          (margY (∑ i, β i • γ i) (∑ i, β i • γ i)) :=
  not_generalized_uncertainty_relation_unnormalized

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
