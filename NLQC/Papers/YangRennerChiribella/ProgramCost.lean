module

public import NLQC.Core.Unitaries.ProgrammingLowerBound

@[expose] public section

/-!
# Yang–Renner–Chiribella: the program-cost lower bound
-/

namespace NLQC.Papers.YangRennerChiribella

open Matrix NLQC NLQC.Core NLQC.Core.ProgramLower

variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]

/-- **[YRC, Eq. (2)]** An `ε`-universal processor with pure programs. -/
def IsUniversalProcessor (C : Matrix (ι × P) (ι × P) ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (ψ : Matrix ι ι ℂ → P → ℂ) (ε : ℝ) : Prop :=
  IsChannel C ∧ ∀ U ∈ specialUnitaryGroup ι ℂ, star (ψ U) ⬝ᵥ ψ U = 1 ∧
    diamondError (C.comp (tensorRight (vecMulVec (ψ U) (star (ψ U))))) (adConj U) ≤ ε

/-- **[YRC, Theorem 1]** (approximate no-programming theorem), as printed, with `d_P` the trace
of any projection fixing all programs. -/
def TheoremOne : Prop :=
  ∀ (ι P : Type) [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
    (C : Matrix (ι × P) (ι × P) ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ψ : Matrix ι ι ℂ → P → ℂ) (ε : ℝ),
    2 ≤ Fintype.card ι → 0 < ε → IsUniversalProcessor C ψ ε →
    ∀ Pi : Matrix P P ℂ, Pi.IsHermitian → Pi * Pi = Pi →
      (∀ U ∈ specialUnitaryGroup ι ℂ, Pi *ᵥ ψ U = ψ U) → ∀ δ : ℝ, 0 < δ →
        (1 - δ - 4 * √(2 * ε)) * ((Fintype.card ι : ℝ) ^ 2 - 1) *
            Real.logb 2 (δ / (4 * √(2 * ε) * ((Fintype.card ι : ℝ) ^ 2 - 1))) - 1 ≤
          Real.logb 2 (trace Pi).re

/-- **Program dimension, Heisenberg scaling** (exponent `1/2`): every `ε`-universal processor
for `SU(d)`, `d ≥ 2`, has `d_P ≥ 1/(8√(dε)) - 1/2`. -/
theorem programDim_ge {C : Matrix (ι × P) (ι × P) ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    {ψ : Matrix ι ι ℂ → P → ℂ} {ε : ℝ} (hd : 2 ≤ Fintype.card ι) (hε0 : 0 < ε)
    (hC : IsUniversalProcessor C ψ ε) {Pi : Matrix P P ℂ} (hPi : Pi.IsHermitian)
    (hPP : Pi * Pi = Pi) (hfix : ∀ U ∈ specialUnitaryGroup ι ℂ, Pi *ᵥ ψ U = ψ U) :
    1 / (8 * √(Fintype.card ι * ε)) - 1 / 2 ≤ (trace Pi).re := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have : Nonempty ι := ⟨a⟩
  have hS := fun t => phaseSU_mem_specialUnitaryGroup hab t
  exact le_trace_of_phase_programs hab hC.1 (fun t => ψ (phaseSU a b t))
    (fun t => (hC.2 _ (hS t)).1) hPi hPP (fun t => hfix _ (hS t)) hε0 (fun t => (hC.2 _ (hS t)).2)

/-- Logarithmic form: `log₂ d_P ≥ ½ log₂(1/ε) - ½ log₂ d - 4` for `0 < ε ≤ 1/(64 d)`. -/
theorem logb_programDim_ge {C : Matrix (ι × P) (ι × P) ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    {ψ : Matrix ι ι ℂ → P → ℂ} {ε : ℝ} (hd : 2 ≤ Fintype.card ι) (hε0 : 0 < ε)
    (hεd : ε ≤ 1 / (64 * Fintype.card ι)) (hC : IsUniversalProcessor C ψ ε)
    {Pi : Matrix P P ℂ} (hPi : Pi.IsHermitian) (hPP : Pi * Pi = Pi)
    (hfix : ∀ U ∈ specialUnitaryGroup ι ℂ, Pi *ᵥ ψ U = ψ U) :
    Real.logb 2 (1 / ε) / 2 - Real.logb 2 (Fintype.card ι) / 2 - 4 ≤
      Real.logb 2 (trace Pi).re := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have : Nonempty ι := ⟨a⟩
  have hS := fun t => phaseSU_mem_specialUnitaryGroup hab t
  exact logb_trace_ge_of_phase_programs hab hC.1 (fun t => ψ (phaseSU a b t))
    (fun t => (hC.2 _ (hS t)).1) hPi hPP (fun t => hfix _ (hS t)) hε0 hεd
    (fun t => (hC.2 _ (hS t)).2)

end NLQC.Papers.YangRennerChiribella
