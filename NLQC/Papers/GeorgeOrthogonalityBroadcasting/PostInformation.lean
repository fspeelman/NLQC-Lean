module

public import NLQC.Core.Games.OrthogonalityBroadcasting

@[expose] public section

/-!
# Orthogonality broadcasting and post-information discrimination
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open NLQC.Core.Broadcast

variable {ι Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype I]

omit [Fintype Θ] in
/-- **`Eq:classical-broadcast-condition`**: perfect classical orthogonality broadcasting of an
ensemble of density matrices is possible iff some POVM satisfies
`Tr[Π_x ρ_{i|θ}] Tr[Π_x ρ_{j|θ}] = 0` for all `x`, `θ` and `i ≠ j`. -/
theorem classical_broadcast_condition [Nonempty I] {ρ : Θ → I → Matrix ι ι ℂ}
    (hρ : ∀ θ i, IsDensity (ρ θ i)) : ClassicallyBroadcastable ρ ↔ HasSeparatingPOVM ρ :=
  classicallyBroadcastable_iff hρ

/-- **`Prop:classical-orthogonal-broadcasting`**: `P_{c-bc} = P_{p-i}` for every finite
ensemble and every joint prior on `Θ × I`. -/
theorem classical_orthogonal_broadcasting (p : Θ → I → ℝ) (ρ : Θ → I → Matrix ι ι ℂ) :
    cbcValue p ρ = piValue p ρ :=
  cbcValue_eq_piValue p ρ

/-- **`Prop:classical-broadcasting-equal-2`**: `P_{c-bc} = P_{bc}` for `|Θ| ≤ 2`, for every
joint prior and every finite input dimension. -/
theorem classical_broadcasting_equal_two (hΘ : Fintype.card Θ ≤ 2) (p : Θ → I → ℝ)
    (ρ : Θ → I → Matrix ι ι ℂ) : cbcValue p ρ = bcValue p ρ :=
  (bcValue_eq_cbcValue hΘ p ρ).symm

/-- With `|Θ| ≤ 2`, perfect orthogonality broadcasting needs no quantum communication. -/
theorem perfect_broadcasting_equal_two (hΘ : Fintype.card Θ ≤ 2) (ρ : Θ → I → Matrix ι ι ℂ) :
    Broadcastable ρ ↔ ClassicallyBroadcastable ρ :=
  broadcastable_iff_classically hΘ ρ

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
