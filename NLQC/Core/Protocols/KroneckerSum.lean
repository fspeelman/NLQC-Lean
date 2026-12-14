module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Finite sums and Kronecker products

The Kronecker product is additive in each factor.
-/

namespace NLQC.Core

open Matrix
open scoped Kronecker

variable {γ l m n p : Type*}

theorem sum_kronecker (s : Finset γ) (A : γ → Matrix l m ℂ) (B : Matrix n p ℂ) :
    (∑ c ∈ s, A c) ⊗ₖ B = ∑ c ∈ s, A c ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem kronecker_sum (s : Finset γ) (A : Matrix l m ℂ) (B : γ → Matrix n p ℂ) :
    A ⊗ₖ (∑ c ∈ s, B c) = ∑ c ∈ s, A ⊗ₖ B c := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

end NLQC.Core
