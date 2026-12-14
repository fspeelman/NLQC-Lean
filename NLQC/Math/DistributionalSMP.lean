module

public import NLQC.Math.SMPComplexity
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Distributional SMP protocols under the uniform distribution

A deterministic simultaneous-message protocol (`SMPProtocol`) **errs** on the input pairs where
the referee's output differs from `f` (`SMPProtocol.errorCount`). `HasUniformSMPProtocol f c μ`:
some protocol with messages of at most `c` bits each (the longest message counts, as in
Bluhm–Christandl–Speelman's `D^{∥,u}_μ`) errs on at most a `μ` fraction of the input pairs, i.e.
`D^{∥,u}_μ(f) ≤ c`. `UniformSMPLowerBound f k μ` (`D^{∥,u}_μ(f) ≥ k`): no protocol with messages of
fewer than `k` bits each does.
-/

namespace NLQC.Math

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The number of input pairs on which the protocol's output differs from `f`. -/
def SMPProtocol.errorCount (P : SMPProtocol X Y) (f : X → Y → Bool) : ℕ :=
  #{xy : X × Y | P.referee (P.msgA xy.1) (P.msgB xy.2) ≠ f xy.1 xy.2}

/-- **`D^{∥,u}_μ(f) ≤ c`**: some deterministic SMP protocol with messages of at most `c` bits each
errs on at most a `μ` fraction of the uniformly distributed input pairs. -/
def HasUniformSMPProtocol (f : X → Y → Bool) (c : ℕ) (μ : ℝ) : Prop :=
  ∃ P : SMPProtocol X Y, P.bitsA ≤ c ∧ P.bitsB ≤ c ∧
    (P.errorCount f : ℝ) ≤ μ * (Fintype.card X * Fintype.card Y)

/-- **`D^{∥,u}_μ(f) ≥ k`**: no protocol with messages of fewer than `k` bits each errs on at most a
`μ` fraction of the input pairs. -/
def UniformSMPLowerBound (f : X → Y → Bool) (k : ℕ) (μ : ℝ) : Prop :=
  ∀ c < k, ¬ HasUniformSMPProtocol f c μ

/-- An exact protocol has no errors. -/
theorem SMPProtocol.errorCount_eq_zero {P : SMPProtocol X Y} {f : X → Y → Bool}
    (hP : P.Computes f) : P.errorCount f = 0 := by
  simp [SMPProtocol.errorCount, hP _ _]

/-- A protocol computing `f` exactly witnesses `D^{∥,u}_μ(f) ≤ max(k_A, k_B)` for every `μ ≥ 0`. -/
theorem hasUniformSMPProtocol_of_computes {P : SMPProtocol X Y} {f : X → Y → Bool}
    (hP : P.Computes f) {μ : ℝ} (hμ : 0 ≤ μ) :
    HasUniformSMPProtocol f (max P.bitsA P.bitsB) μ :=
  ⟨P, le_max_left _ _, le_max_right _ _, by
    rw [SMPProtocol.errorCount_eq_zero hP, Nat.cast_zero]
    positivity⟩

end NLQC.Math
