module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The partial trace over the first tensor factor

On registers indexed by `Fin (N + 1) → α`, split as `(head, tail) = (p 0, Fin.tail p)` by
`Fin.cons`, the partial trace over the first factor is
`(Tr₀ X)(p, q) = ∑_a X (a :: p) (a :: q)` (`ptraceHead`), and `1 ⊗ Y` is `idKronTail Y`.

* `ptraceHead_mul_idKronTail`, `ptraceHead_idKronTail_mul`: `Tr₀ (X (1 ⊗ Y)) = (Tr₀ X) Y` and
  `Tr₀ ((1 ⊗ Y) X) = Y (Tr₀ X)`;
* `trace_ptraceHead`: `tr (Tr₀ X) = tr X`;
* `idKronTail_mul`, `idKronTail_one`, `trace_idKronTail`: `1 ⊗ ·` is multiplicative, unital and
  multiplies traces by `|α|`.
-/

namespace NLQC.Math

open Matrix

variable {α R : Type*} [Fintype α] [DecidableEq α] {N : ℕ}

/-- The partial trace over the first tensor factor: `(Tr₀ X)(p, q) = ∑_a X (a :: p) (a :: q)`. -/
def ptraceHead [AddCommMonoid R] (X : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) :
    Matrix (Fin N → α) (Fin N → α) R :=
  Matrix.of fun p q => ∑ a, X (Fin.cons a p) (Fin.cons a q)

/-- `1 ⊗ Y` with the identity on the first tensor factor. -/
def idKronTail [Zero R] (Y : Matrix (Fin N → α) (Fin N → α) R) :
    Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R :=
  Matrix.of fun p q => if p 0 = q 0 then Y (Fin.tail p) (Fin.tail q) else 0

omit [DecidableEq α] in
theorem ptraceHead_apply [AddCommMonoid R] (X : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R)
    (p q : Fin N → α) : ptraceHead X p q = ∑ a, X (Fin.cons a p) (Fin.cons a q) := rfl

omit [Fintype α] in
theorem idKronTail_apply [Zero R] (Y : Matrix (Fin N → α) (Fin N → α) R)
    (p q : Fin (N + 1) → α) :
    idKronTail Y p q = if p 0 = q 0 then Y (Fin.tail p) (Fin.tail q) else 0 := rfl

omit [DecidableEq α] in
theorem ptraceHead_add [AddCommMonoid R] (X Y : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) :
    ptraceHead (X + Y) = ptraceHead X + ptraceHead Y := by
  ext p q
  simp [ptraceHead_apply, Finset.sum_add_distrib]

omit [DecidableEq α] in
theorem ptraceHead_smul [Semiring R] (c : R) (X : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) :
    ptraceHead (c • X) = c • ptraceHead X := by
  ext p q
  simp [ptraceHead_apply, Finset.mul_sum]

omit [DecidableEq α] in
theorem ptraceHead_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) :
    ptraceHead (∑ i ∈ s, X i) = ∑ i ∈ s, ptraceHead (X i) := by
  ext p q
  simp only [ptraceHead_apply, Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq α] in
/-- Sums over `Fin (N + 1) → α` split into head and tail. -/
theorem sum_fin_succ_fun {M : Type*} [AddCommMonoid M] (f : (Fin (N + 1) → α) → M) :
    ∑ r, f r = ∑ a, ∑ s : Fin N → α, f (Fin.cons a s) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun x => rfl).symm

theorem ptraceHead_mul_idKronTail [CommSemiring R]
    (X : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) (Y : Matrix (Fin N → α) (Fin N → α) R) :
    ptraceHead (X * idKronTail Y) = ptraceHead X * Y := by
  ext p q
  simp only [ptraceHead_apply, Matrix.mul_apply, idKronTail_apply]
  simp_rw [sum_fin_succ_fun (fun r => X _ r * if r 0 = _ then Y (Fin.tail r) _ else 0),
    Fin.cons_zero, Fin.tail_cons, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem ptraceHead_idKronTail_mul [CommSemiring R]
    (X : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) (Y : Matrix (Fin N → α) (Fin N → α) R) :
    ptraceHead (idKronTail Y * X) = Y * ptraceHead X := by
  ext p q
  simp only [ptraceHead_apply, Matrix.mul_apply, idKronTail_apply]
  simp_rw [sum_fin_succ_fun (fun r => (if _ = r 0 then Y _ (Fin.tail r) else 0) * X r _),
    Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

omit [DecidableEq α] in
theorem trace_ptraceHead [AddCommMonoid R] (X : Matrix (Fin (N + 1) → α) (Fin (N + 1) → α) R) :
    (ptraceHead X).trace = X.trace := by
  simp only [trace, diag, ptraceHead_apply]
  rw [sum_fin_succ_fun (fun r => X r r)]
  exact Finset.sum_comm

theorem idKronTail_mul [CommSemiring R] (Y Z : Matrix (Fin N → α) (Fin N → α) R) :
    idKronTail Y * idKronTail Z = idKronTail (Y * Z) := by
  ext p q
  simp only [Matrix.mul_apply, idKronTail_apply]
  rw [sum_fin_succ_fun]
  simp only [Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul, mul_ite, mul_zero]
  split_ifs with h
  · simp only [h]
    rw [Finset.sum_eq_single (q 0)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases ha : p 0 = a
    · subst ha
      simp [h]
    · simp [ha]

omit [Fintype α] in
theorem idKronTail_one [CommSemiring R] :
    idKronTail (1 : Matrix (Fin N → α) (Fin N → α) R) = 1 := by
  ext p q
  simp only [idKronTail_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h
    simp
  · have h' : ¬(p 0 = q 0 ∧ Fin.tail p = Fin.tail q) := fun ⟨h0, ht⟩ =>
      h (by rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail q, h0, ht])
    by_cases h0 : p 0 = q 0
    · simp [h, h0, show Fin.tail p ≠ Fin.tail q from fun ht => h' ⟨h0, ht⟩]
    · simp [h, h0]

omit [Fintype α] in
theorem idKronTail_add [AddCommMonoid R] (Y Z : Matrix (Fin N → α) (Fin N → α) R) :
    idKronTail (Y + Z) = idKronTail Y + idKronTail Z := by
  ext p q
  simp only [idKronTail_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype α] in
theorem idKronTail_smul [Semiring R] (c : R) (Y : Matrix (Fin N → α) (Fin N → α) R) :
    idKronTail (c • Y) = c • idKronTail Y := by
  ext p q
  simp only [idKronTail_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype α] in
theorem idKronTail_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (Y : ι → Matrix (Fin N → α) (Fin N → α) R) :
    idKronTail (∑ i ∈ s, Y i) = ∑ i ∈ s, idKronTail (Y i) := by
  ext p q
  simp only [idKronTail_apply, Matrix.sum_apply]
  split_ifs <;> simp

theorem trace_idKronTail [CommSemiring R] (Y : Matrix (Fin N → α) (Fin N → α) R) :
    (idKronTail Y).trace = (Fintype.card α : R) * Y.trace := by
  simp only [trace, diag, idKronTail_apply]
  rw [sum_fin_succ_fun]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end NLQC.Math
