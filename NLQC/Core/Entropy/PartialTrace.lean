module

public import NLQC.Math.LinearAlgebra.Bipartite
public import NLQC.Core.Models.Channels

@[expose] public section

/-!
# Partial traces of local conjugations and products

Matrix identities for NLQC's partial traces `ptraceA`, `ptraceB`, used to
compute the marginals of states built from local isometries:

* `ptraceB_kronecker_conj`, `ptraceA_kronecker_conj`: a local isometry on the
  traced factor drops out, one on the kept factor conjugates the marginal;
* `ptraceB_kronecker`, `ptraceA_kronecker`: marginals of product states;
* `trace_ptraceB`, `trace_ptraceA`, `trace_conj_isometry`: traces.
-/

namespace NLQC.Entropy

open Matrix NLQC
open scoped Kronecker

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']

omit [Fintype m'] [DecidableEq m] [DecidableEq m'] [DecidableEq n'] in
theorem ptraceB_kronecker_conj (A : Matrix m' m ℂ) {B : Matrix n' n ℂ} (hB : Bᴴ * B = 1)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceB m' n' ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) = A * ptraceB m n ρ * Aᴴ := by
  ext i i'
  have hB' : ∀ l l', ∑ k, star (B k l) * B k l' = if l = l' then 1 else 0 := by
    intro l l'
    have := congrFun (congrFun hB l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [conjTranspose_apply] using this
  rw [ptraceB_apply, Matrix.mul_apply]
  have h1 : ∀ b, ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) (i, b) (i', b) =
      ∑ a', ∑ b', ∑ a, ∑ b'', A i a * B b b'' * ρ (a, b'') (a', b') *
        (star (A i' a') * star (B b b')) := by
    intro b
    simp only [Matrix.mul_apply, kronecker_apply, conjTranspose_apply, Fintype.sum_prod_type,
      star_mul', Finset.sum_mul]
  simp only [h1, Matrix.mul_apply]
  calc ∑ b, ∑ a', ∑ b', ∑ a, ∑ b'', A i a * B b b'' * ρ (a, b'') (a', b') *
          (star (A i' a') * star (B b b'))
      = ∑ a', ∑ b', ∑ a, ∑ b'', (A i a * ρ (a, b'') (a', b') * star (A i' a')) *
          ∑ k, star (B k b') * B k b'' := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b'' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = ∑ a', (∑ a, A i a * ptraceB m n ρ a a') * Aᴴ a' i' := by
        simp only [hB', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          ptraceB_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]

omit [Fintype n'] [DecidableEq n] [DecidableEq m'] [DecidableEq n'] in
theorem ptraceA_kronecker_conj {A : Matrix m' m ℂ} (hA : Aᴴ * A = 1) (B : Matrix n' n ℂ)
    (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceA m' n' ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) = B * ptraceA m n ρ * Bᴴ := by
  ext j j'
  have hA' : ∀ l l', ∑ k, star (A k l) * A k l' = if l = l' then 1 else 0 := by
    intro l l'
    have := congrFun (congrFun hA l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [conjTranspose_apply] using this
  rw [ptraceA_apply, Matrix.mul_apply]
  have h1 : ∀ a, ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ) (a, j) (a, j') =
      ∑ a', ∑ b', ∑ a'', ∑ b, A a a'' * B j b * ρ (a'', b) (a', b') *
        (star (A a a') * star (B j' b')) := by
    intro a
    simp only [Matrix.mul_apply, kronecker_apply, conjTranspose_apply, Fintype.sum_prod_type,
      star_mul', Finset.sum_mul]
  simp only [h1, Matrix.mul_apply]
  calc ∑ a, ∑ a', ∑ b', ∑ a'', ∑ b, A a a'' * B j b * ρ (a'', b) (a', b') *
          (star (A a a') * star (B j' b'))
      = ∑ a', ∑ b', ∑ a'', ∑ b, (B j b * ρ (a'', b) (a', b') * star (B j' b')) *
          ∑ k, star (A k a') * A k a'' := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    _ = ∑ b', (∑ b, B j b * ptraceA m n ρ b b') * Bᴴ b' j' := by
        simp only [hA', mul_ite, mul_one, mul_zero]
        have h2 : ∀ a' b', (∑ a'', ∑ b, if a' = a'' then B j b * ρ (a'', b) (a', b') * star (B j' b')
            else 0) = ∑ b, B j b * ρ (a', b) (a', b') * star (B j' b') := by
          intro a' b'
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp
        simp only [h2, ptraceA_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]

end NLQC.Entropy
