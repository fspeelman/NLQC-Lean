module

public import NLQC.Core.Games.ParallelCloningGame

@[expose] public section

/-!
# Escolà-Farràs–Colisson Palais–Speelman: parallel repetition of the cloning game
-/

namespace NLQC.Papers.EscolaFarrasQuantumCloning

open NLQC NLQC.Core NLQC.Core.CloningGame
open scoped ComplexOrder

/-- `1/2 + 1/(2√2) = β`. -/
theorem half_add_inv_two_sqrt_two : 1 / 2 + 1 / (2 * Real.sqrt 2) = BB84Game.beta := by
  rw [BB84Game.beta]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- **`thm:optimal2QCGparallel`**: `(3/4)^m ≤ ω*(QCG₂^{×m}) ≤ (1/2 + 1/(2√2))^m`. -/
theorem thm_optimal2QCGparallel (m : ℕ) :
    (∀ S : ParallelStrategy (Fin 2) m, S.value ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ m) ∧
    ∃ S : ParallelStrategy (Fin 2) m, S.value = (3 / 4 : ℝ) ^ m := by
  rw [half_add_inv_two_sqrt_two]
  exact parallelValue_bracket_qubit

/-- **`thm:optimal2QCGparallel` for a referee of dimension `d`**. -/
theorem thm_optimal2QCGparallel_dim {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (m : ℕ) :
    (∀ S : ParallelStrategy Q m, S.value ≤ ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ m) ∧
    ∃ S : ParallelStrategy Q m, S.value = ((1 + (Fintype.card Q : ℝ)⁻¹) / 2) ^ m :=
  parallelValue_bracket

/-- **Error tolerance** (accept if at most `r` of the `m` rounds fail): for every strategy,
`Pr ≤ |B_r| ((1 + 1/√d)/2)^{m - r}`; for qubits and `r ≤ γ m`, `Pr ≤ (e^{h(γ)} 2^γ β)^m`. -/
theorem cloning_parallel_errors {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m : ℕ}
    (S : ParallelStrategy Q m) (r : ℕ) :
    S.robustValue r ≤ ∑ a ∈ ParallelStrategy.failurePatterns m r,
        ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^
          (m - (Finset.univ.filter fun i => a i = true).card) ∧
      S.robustValue r ≤ (ParallelStrategy.failurePatterns m r).card *
        ((1 + (Real.sqrt (Fintype.card Q))⁻¹) / 2) ^ (m - r) :=
  ⟨S.robustValue_le r, S.robustValue_le_card r⟩

/-- The qubit form `μ_γ^m = (e^{h(γ)} 2^γ β)^m` of Escolà-Farràs–Speelman. -/
theorem cloning_parallel_errors_qubit {m : ℕ} (S : ParallelStrategy (Fin 2) m) {r : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) (hr : (r : ℝ) ≤ γ * m) :
    S.robustValue r ≤ (Real.exp (Real.binEntropy γ) * (2 : ℝ) ^ γ * BB84Game.beta) ^ m :=
  S.robustValue_le_qubit hγ0 hγ hr

end NLQC.Papers.EscolaFarrasQuantumCloning
