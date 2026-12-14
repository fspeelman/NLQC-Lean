module

public import NLQC.Core.CDQS.RouteRank
public import NLQC.Core.Protocols.EntropyRank

@[expose] public section

/-!
# Asadi–Culf–May, Appendix: `Ω(1)` entanglement for `f`-routing
-/

namespace NLQC.Papers.AsadiCulfMay

open NLQC NLQC.Core

/-- The binary entropy in bits. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- The continuity loss `3 ε log₂ d + 2 g(ε)`, `g(t) = (1 + t) h(t/(1 + t))`. -/
noncomputable def afwError (d : ℕ) (ε : ℝ) : ℝ :=
  3 * ε * Real.logb 2 d + 2 * ((1 + ε) * binEntropyBits (ε / (1 + ε)))

theorem afwError_zero (d : ℕ) : afwError d 0 = 0 := by
  simp [afwError, binEntropyBits]

/-- **The Appendix bound** (robust form; `ε = 0` is the paper's perfect case): if
`f(x₀, y₀) = 0` and `f(x₀, y₁) = 1`, every `f`-routing protocol with diamond error `ε` has
resource entropy `S(R) ≥ log₂ d - (3 ε log₂ d + 2 g(ε))`. -/
def appendixOmegaOne : Prop :=
  ∀ (X Y Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (P : ControlledNLQC X Y Q Unit Q Q) (f : X → Y → Bool) (ε : ℝ) (x₀ : X) (y₀ y₁ : Y),
    0 ≤ ε → f x₀ y₀ = false → f x₀ y₁ = true → ControlledNLQC.IsRouteErr P f ε ε →
      Real.logb 2 (Fintype.card Q) - afwError (Fintype.card Q) ε ≤ resourceEntropy P.resource

/-- **`Ω(1)` cost bound** for qubit routing (from `appendixOmegaOne`):
`log₂ d_E ≥ 1 - (3ε + 2 g(ε))`. -/
theorem log2_schmidtRank_ge_of_appendix (h : appendixOmegaOne) {X Y : Type}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {ε : ℝ}
    {x₀ : X} {y₀ y₁ : Y} (hε : 0 ≤ ε) (h0 : f x₀ y₀ = false) (h1 : f x₀ y₁ = true)
    (hP : ControlledNLQC.IsRouteErr P f ε ε) :
    1 - afwError 2 ε ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := h X Y (Fin 2) P f ε x₀ y₀ y₁ hε h0 h1 hP
  rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at this
  exact this.trans (resourceEntropy_le_logb_schmidtRank P.resource_unit)

/-- **Exact routing needs at least one ebit**: `log₂ d_E ≥ 1`. -/
theorem log2_schmidtRank_ge_one_of_appendix (h : appendixOmegaOne) {X Y : Type}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {x₀ : X} {y₀ y₁ : Y} (h0 : f x₀ y₀ = false) (h1 : f x₀ y₁ = true)
    (hP : ControlledNLQC.IsRouteErr P f 0 0) :
    1 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := log2_schmidtRank_ge_of_appendix h le_rfl h0 h1 hP
  rwa [afwError_zero, sub_zero] at this

end NLQC.Papers.AsadiCulfMay
