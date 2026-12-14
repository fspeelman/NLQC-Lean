module

public import NLQC.Core.Protocols.EntropyRank
public import NLQC.Papers.GonzalesChitambar.HermitianControlled
public import NLQC.Papers.GonzalesChitambar.EntropyLowerBound

@[expose] public section

/-!
# Controlled-`Z`: an exact two-sided bound from [GC, Theorems 2 and 3]
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC ClassicalCommunication NLQC.Core

/-- Controlled-`Z` as GC's Hermitian controlled gate. -/
theorem hermitianControlled_eq_controlledZ :
    hermitianControlled (diagonal ![0, 1] : Matrix (Fin 2) (Fin 2) ℂ) (diagonal ![1, -1]) =
      controlledZ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [hermitianControlled, controlledZ]

/-- Controlled-`Z` as GC's controlled phase gate with `τ = (0, π)`. -/
theorem controlledPhaseDiag_eq_controlledZ :
    controlledPhaseDiag ![0, Real.pi] = controlledZ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [controlledPhaseDiag, controlledZ, Complex.exp_pi_mul_I]

/-- Controlled-`Z` via [GC, Theorem 2]: one Bell pair. -/
theorem hasExactLOSCC_controlledZ_of_hermitianControlled : HasExactLOSCC controlledZ 2 := by
  rw [← hermitianControlled_eq_controlledZ]
  refine hasExactLOSCC_hermitianControlled ?_ ?_ ?_
  · rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext i; fin_cases i <;> simp
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
  · refine ⟨?_, ?_⟩
    · rw [IsHermitian, diagonal_conjTranspose]; congr 1; funext i; fin_cases i <;> simp
    · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp

/-- **Exact entropy of controlled-`Z` is one bit.** There is an exact LOSCC
implementation whose resource has entropy exactly `1` [GC, Theorem 2], and
every exact LOSCC implementation in GC's protocol shape needs entropy at
least `1` [GC, Theorem 3]. -/
theorem controlledZ_entropy_optimal :
    (∃ (ρA ρB σA σB : Type) (_ : Fintype ρA) (_ : Fintype ρB) (_ : Fintype σA)
        (_ : Fintype σB) (_ : DecidableEq ρA) (_ : DecidableEq ρB)
        (P : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB (Fin 2) (Fin 2) Unit Unit σA σB
          Unit Unit (Fin 2) (Fin 2) Unit Unit),
        P.operationalChannel = adConj controlledZ ∧ resourceEntropy P.resource = 1) ∧
      ∀ (ρA ρB σA σB : Type) [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
        [DecidableEq ρA] [DecidableEq ρB]
        (P : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB (Fin 2) (Fin 2) Unit Unit σA σB
          Unit Unit (Fin 2) (Fin 2) Unit Unit),
        P.operationalChannel = adConj controlledZ → 1 ≤ resourceEntropy P.resource := by
  have hinj : Function.Injective fun j : Fin 2 =>
      Complex.exp ((![0, Real.pi] j : ℝ) * Complex.I) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Complex.exp_pi_mul_I]
    all_goals norm_num at h
  have hlow : ∀ (ρA ρB σA σB : Type) [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
      [DecidableEq ρA] [DecidableEq ρB]
      (P : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB (Fin 2) (Fin 2) Unit Unit σA σB
        Unit Unit (Fin 2) (Fin 2) Unit Unit),
      P.operationalChannel = adConj controlledZ → 1 ≤ resourceEntropy P.resource := by
    intro ρA ρB σA σB _ _ _ _ _ _ P hP
    have h := entropyLowerBound 2 ![0, Real.pi] hinj ρA ρB σA σB P
      (by rw [controlledPhaseDiag_eq_controlledZ]; exact hP)
    simpa using h
  refine ⟨?_, hlow⟩
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, herr, -, hS⟩ :=
    hasExactLOSCC_controlledZ_of_hermitianControlled.toEntropy
  have hP : P.operationalChannel = adConj controlledZ :=
    (diamondError_eq_zero_iff _ _).mp (le_antisymm herr (diamondError_nonneg _ _))
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, le_antisymm ?_ (hlow _ _ _ _ P hP)⟩
  simpa using hS

end NLQC.Papers.GonzalesChitambar
