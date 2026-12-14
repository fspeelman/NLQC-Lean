module

public import NLQC.Core.Protocols.ResourceCopiesRank
public import NLQC.Papers.BluhmComplexity.Equivalence

@[expose] public section

/-!
# Routing and Hadamard measurement under a Schmidt-rank budget

A budget of q means that the initial pure state has Schmidt rank at most 2^q.
The protocols need not start with maximally entangled states.
-/

namespace NLQC.Papers.BluhmComplexity

open NLQC NLQC.Core

variable {X Y : Type}

/-- Qubit routing within a log Schmidt-rank budget. -/
def RouteBudget (f : X → Y → Bool) (q : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
    schmidtRank P.resource ≤ 2 ^ q ∧ IsRoute P f ε

/-- Computational or Hadamard measurement within a log Schmidt-rank budget. -/
def MeasureBudget (f : X → Y → Bool) (q : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
    schmidtRank P.resource ≤ 2 ^ q ∧ ImplementsControlled P f (measureIH Unit) ε

/-- Each task can simulate the other at twice the initial log Schmidt-rank
budget. Both error bounds vanish at zero. -/
theorem routing_measure_budgets [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (RouteBudget f q ε → MeasureBudget f (2 * q) (2 * ε)) ∧
    (MeasureBudget f q ε → RouteBudget f (2 * q)
      (let δ := max (2 * ε) (2 * √ε)
       max δ (2 * √(2 * δ)))) := by
  obtain ⟨rm, mr⟩ := routing_measure_equivalence f
  constructor
  · rintro ⟨P, hr, h⟩
    obtain ⟨M, hc, hm⟩ := rm.1 _ _ P.resource 1 ε hε ⟨P, ResourceCopies.self _, h⟩
    refine ⟨M, hc.schmidtRank_le.trans ?_, hm⟩
    rw [mul_one, Nat.mul_comm 2 q, pow_mul]
    exact Nat.pow_le_pow_left hr 2
  · rintro ⟨M, hr, h⟩
    obtain ⟨P, hc, hp⟩ := mr.1 _ _ M.resource 1 ε hε ⟨M, ResourceCopies.self _, h⟩
    refine ⟨P, hc.schmidtRank_le.trans ?_, hp⟩
    rw [mul_one, Nat.mul_comm 2 q, pow_mul]
    exact Nat.pow_le_pow_left hr 2

/-- In particular, exact feasibility with no shared entanglement is the same
for both tasks. -/
theorem exact_routing_iff_measure_rank_one [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    RouteBudget f 0 0 ↔ MeasureBudget f 0 0 := by
  obtain ⟨rm, mr⟩ := routing_measure_budgets f 0 (le_refl 0)
  exact ⟨by simpa using rm, by simpa using mr⟩

end NLQC.Papers.BluhmComplexity
