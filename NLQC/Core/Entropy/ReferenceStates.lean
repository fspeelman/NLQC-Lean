module

public import NLQC.Core.Entropy.Information

@[expose] public section

/-!
# States with a reference system

`refConj T ρ = (1_Q ⊗ T) ρ (1_Q ⊗ T)†` applies an operator `T` to the system of a
state `ρ` on `Q × n` and leaves the reference `Q` alone. Facts used for the
intermediate states of a protocol:

* `refConj_refConj`: composition;
* `IsDensity.refConj`: isometries preserve densities;
* `traceLast_refConj_kronecker`: an isometry on the traced factor drops out;
* `refConj_submatrix_one`: a permutation matrix relabels the state.
-/

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math
open scoped Kronecker

variable {q m n p x y x' y' : Type*} [Fintype q] [DecidableEq q] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y']

/-- `(1_Q ⊗ T) ρ (1_Q ⊗ T)†`: the operator `T` applied to the system of `ρ`. -/
def refConj (T : Matrix m n ℂ) (ρ : Matrix (q × n) (q × n) ℂ) : Matrix (q × m) (q × m) ℂ :=
  ((1 : Matrix q q ℂ) ⊗ₖ T) * ρ * ((1 : Matrix q q ℂ) ⊗ₖ T)ᴴ

omit [DecidableEq m] [DecidableEq n] [Fintype p] [DecidableEq p] in
theorem refConj_refConj (S : Matrix p m ℂ) (T : Matrix m n ℂ) (ρ : Matrix (q × n) (q × n) ℂ) :
    refConj S (refConj T ρ) = refConj (S * T) ρ := by
  have h : ((1 : Matrix q q ℂ) ⊗ₖ S) * ((1 : Matrix q q ℂ) ⊗ₖ T) =
      (1 : Matrix q q ℂ) ⊗ₖ (S * T) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  simp only [refConj, conjTranspose_mul, ← Matrix.mul_assoc, ← h]

omit [DecidableEq m] in
theorem IsDensity.refConj {ρ : Matrix (q × n) (q × n) ℂ} (h : IsDensity ρ) {T : Matrix m n ℂ}
    (hT : Tᴴ * T = 1) : IsDensity (refConj T ρ) :=
  h.conj_isometry (isometry_kronecker (by simp) hT)

omit [Fintype q] [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] [Fintype x']
  [DecidableEq x'] [Fintype y'] [DecidableEq y'] in
/-- `1 ⊗ (A ⊗ B)`, regrouped, is `(1 ⊗ A) ⊗ B`. -/
theorem one_kronecker_kronecker_submatrix (A : Matrix x' x ℂ) (B : Matrix y' y ℂ) :
    ((1 : Matrix q q ℂ) ⊗ₖ (A ⊗ₖ B)).submatrix (Equiv.prodAssoc q x' y') (Equiv.prodAssoc q x y) =
      ((1 : Matrix q q ℂ) ⊗ₖ A) ⊗ₖ B := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mul_assoc]

omit [DecidableEq x] [DecidableEq y] [Fintype x'] [DecidableEq x'] [Fintype y'] [DecidableEq y'] in
/-- `refConj (A ⊗ B) ρ`, regrouped as `(Q × X') × Y'`, is `((1 ⊗ A) ⊗ B)`-conjugation of `ρ`
regrouped as `(Q × X) × Y`. -/
theorem refConj_kronecker_submatrix (A : Matrix x' x ℂ) (B : Matrix y' y ℂ)
    (ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    (refConj (A ⊗ₖ B) ρ).submatrix (Equiv.prodAssoc q x' y') (Equiv.prodAssoc q x' y') =
      (((1 : Matrix q q ℂ) ⊗ₖ A) ⊗ₖ B) *
        ρ.submatrix (Equiv.prodAssoc q x y) (Equiv.prodAssoc q x y) *
          (((1 : Matrix q q ℂ) ⊗ₖ A) ⊗ₖ B)ᴴ := by
  unfold refConj
  rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc q x y) _,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc q x y) _, one_kronecker_kronecker_submatrix,
    ← conjTranspose_submatrix, one_kronecker_kronecker_submatrix]

omit [DecidableEq x] [Fintype x'] [DecidableEq x'] [DecidableEq y'] in
/-- An isometry on the traced last factor drops out:
`tr_Y[(1 ⊗ A ⊗ B) ρ (1 ⊗ A ⊗ B)†] = (1 ⊗ A) tr_Y[ρ] (1 ⊗ A)†`. -/
theorem traceLast_refConj_kronecker (A : Matrix x' x ℂ) {B : Matrix y' y ℂ} (hB : Bᴴ * B = 1)
    (ρ : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    traceLast (refConj (A ⊗ₖ B) ρ) = refConj A (traceLast ρ) := by
  unfold traceLast
  rw [refConj_kronecker_submatrix]
  exact ptraceB_kronecker_conj _ hB _

omit [Fintype m] [DecidableEq m] in
/-- Conjugating by a permutation matrix relabels the state. -/
theorem refConj_submatrix_one (e : m ≃ n) (ρ : Matrix (q × n) (q × n) ℂ) :
    refConj ((1 : Matrix n n ℂ).submatrix e id) ρ =
      ρ.submatrix (Prod.map id e) (Prod.map id e) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [refConj, Matrix.mul_apply, kronecker_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply,
    id, Fintype.sum_prod_type, Prod.map]
  simp [mul_ite, apply_ite (starRingEnd ℂ)]

end NLQC.Entropy
