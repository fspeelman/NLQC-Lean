module

public import NLQC.Core.Localization.BlindTeleportation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# The twisted Bell measurement in dimension `d` (`app:twistedbell`): the printed representation
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix Complex
open scoped Kronecker
open Fin.NatCast

variable (N : ℕ) [NeZero N]

/-- `ω = e^{2πi/d}`. -/
noncomputable def quditOmega : ℂ := exp (2 * Real.pi * I / N)

/-- The shift `X|j⟩ = |j + 1⟩`. -/
def quditX : Matrix (Fin N) (Fin N) ℂ := of fun i j => if i = j + 1 then 1 else 0

/-- The clock `Z|j⟩ = ω^j |j⟩`. -/
noncomputable def quditZ : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun j => quditOmega N ^ (j : ℕ)

variable {N}

theorem quditOmega_pow_N : quditOmega N ^ N = 1 := by
  rw [quditOmega, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show (N : ℂ) * (2 * Real.pi * I / N) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem quditOmega_pow_mod (a : ℕ) : quditOmega N ^ (a % N) = quditOmega N ^ a := by
  conv_rhs => rw [← Nat.mod_add_div a N, pow_add, pow_mul, quditOmega_pow_N, one_pow, mul_one]

theorem quditOmega_pow_succ_val (j : Fin N) :
    quditOmega N ^ ((j + 1 : Fin N) : ℕ) = quditOmega N ^ (j : ℕ) * quditOmega N := by
  rw [Fin.val_add, quditOmega_pow_mod, pow_add, Fin.val_one', quditOmega_pow_mod, pow_one]

theorem quditZ_mul_quditX : quditZ N * quditX N = quditOmega N • (quditX N * quditZ N) := by
  ext i j
  simp only [quditZ, quditX, diagonal_mul, mul_diagonal, of_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · subst h; rw [quditOmega_pow_succ_val]; ring
  · rfl

theorem quditZ_pow_mul_quditX (k : ℕ) :
    quditZ N ^ k * quditX N = quditOmega N ^ k • (quditX N * quditZ N ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, quditZ_mul_quditX, Matrix.mul_smul, ← Matrix.mul_assoc, ih,
      Matrix.smul_mul, Matrix.mul_assoc, smul_smul, ← pow_succ, ← pow_succ']

theorem quditX_pow (k : ℕ) :
    quditX N ^ k = of fun i j => if i = j + (k : Fin N) then 1 else 0 := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', ih]
    ext i j
    simp only [quditX, Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Nat.cast_succ, add_assoc]

theorem quditX_pow_N : quditX N ^ N = 1 := by
  rw [quditX_pow]; ext i j; simp [Matrix.one_apply]

theorem quditZ_pow_N : quditZ N ^ N = 1 := by
  rw [quditZ, diagonal_pow, ← diagonal_one]
  congr 1; funext j
  simp only [Pi.pow_apply]
  rw [← pow_mul, mul_comm, pow_mul, quditOmega_pow_N, one_pow]

theorem quditX_mul_quditZ_pow (k : ℕ) :
    (quditX N * quditZ N) ^ k = quditOmega N ^ (∑ m ∈ Finset.range k, m) •
      (quditX N ^ k * quditZ N ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Finset.sum_range_succ, pow_add, ← smul_smul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (quditZ N ^ k), quditZ_pow_mul_quditX,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (quditX N ^ k),
      ← pow_succ, ← pow_succ]

/-- `(XZ)^d = (-1)^{d+1}`. -/
theorem pow_quditX_mul_quditZ : (quditX N * quditZ N) ^ N = ((-1 : ℂ) ^ (N + 1)) • 1 := by
  rw [quditX_mul_quditZ_pow, quditX_pow_N, quditZ_pow_N, Matrix.one_mul]
  congr 1
  have h2 : (∑ m ∈ Finset.range N, m) * 2 = N * (N - 1) := Finset.sum_range_id_mul_two N
  rw [quditOmega, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have e : ((∑ m ∈ Finset.range N, m : ℕ) : ℂ) * (2 * Real.pi * I / N) =
      ((N - 1 : ℕ) : ℂ) * (Real.pi * I) := by
    have h2' : ((∑ m ∈ Finset.range N, m : ℕ) : ℂ) * 2 = N * ((N - 1 : ℕ) : ℂ) := by
      exact_mod_cast h2
    calc ((∑ m ∈ Finset.range N, m : ℕ) : ℂ) * (2 * Real.pi * I / N) =
        (((∑ m ∈ Finset.range N, m : ℕ) : ℂ) * 2) * (Real.pi * I / N) := by ring
      _ = N * ((N - 1 : ℕ) : ℂ) * (Real.pi * I / N) := by rw [h2']
      _ = ((N - 1 : ℕ) : ℂ) * (Real.pi * I) := by field_simp
  rw [e, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [show N + 1 = (N - 1) + 2 by omega, pow_add]
  norm_num

/-- The phase `c = ω e^{iπ(1/d+1)}` of `P_{0,Z,X}`. -/
noncomputable def tbsmPhase (N : ℕ) : ℂ :=
  quditOmega N * exp (Real.pi * I * (1 / N + 1))

theorem tbsmPhase_pow : tbsmPhase N ^ N = (-1) ^ (N + 1) := by
  rw [tbsmPhase, mul_pow, quditOmega_pow_N, one_mul, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show (N : ℂ) * (Real.pi * I * (1 / N + 1)) = ((N + 1 : ℕ) : ℂ) * (Real.pi * I) by
    push_cast; field_simp; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

variable (N)

/-! The printed operators `P_{a₁,a₂,b}` of `app:twistedbell`. -/

/-- `P_{X,0,X} = X ⊗ ω 1`. -/
noncomputable def tbsmPX0X : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  quditX N ⊗ₖ (quditOmega N • 1)
/-- `P_{Z,0,X} = ω Z ⊗ X`. -/
noncomputable def tbsmPZ0X : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  quditOmega N • (quditZ N ⊗ₖ quditX N)
/-- `P_{0,X,X} = 1 ⊗ X`. -/
noncomputable def tbsmP0XX : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := 1 ⊗ₖ quditX N
/-- `P_{0,Z,X} = X ⊗ c X Z`. -/
noncomputable def tbsmP0ZX : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  quditX N ⊗ₖ (tbsmPhase N • (quditX N * quditZ N))
/-- `P_{X,0,Z} = X ⊗ 1`. -/
noncomputable def tbsmPX0Z : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := quditX N ⊗ₖ 1
/-- `P_{Z,0,Z} = ω Z ⊗ 1`. -/
noncomputable def tbsmPZ0Z : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  quditOmega N • (quditZ N ⊗ₖ 1)
/-- `P_{0,X,Z} = 1 ⊗ X`. -/
noncomputable def tbsmP0XZ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := 1 ⊗ₖ quditX N
/-- `P_{0,Z,Z} = 1 ⊗ Z`. -/
noncomputable def tbsmP0ZZ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := 1 ⊗ₖ quditZ N

variable {N}

open NLQC.Core

theorem isRowMonomial_quditX : IsRowMonomial (quditX N) := fun i =>
  ⟨i - 1, fun w hw => by
    simp only [quditX, of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h; exact hw (by rw [h]; simp)⟩

omit [NeZero N] in
theorem isRowMonomial_quditZ : IsRowMonomial (quditZ N) := fun i =>
  ⟨i, fun w hw => by simp [quditZ, Ne.symm hw]⟩

/-- **(i)** Every printed `P_{a₁,a₂,b}` is a permutation matrix with phases. -/
theorem tbsmRep_monomial :
    IsRowMonomial (tbsmPX0X N) ∧ IsRowMonomial (tbsmPZ0X N) ∧ IsRowMonomial (tbsmP0XX N) ∧
    IsRowMonomial (tbsmP0ZX N) ∧ IsRowMonomial (tbsmPX0Z N) ∧ IsRowMonomial (tbsmPZ0Z N) ∧
    IsRowMonomial (tbsmP0XZ N) ∧ IsRowMonomial (tbsmP0ZZ N) := by
  have h1 : IsRowMonomial (1 : Matrix (Fin N) (Fin N) ℂ) := isRowMonomial_one
  exact ⟨isRowMonomial_quditX.kronecker (h1.smul _),
    (isRowMonomial_quditZ.kronecker isRowMonomial_quditX).smul _,
    h1.kronecker isRowMonomial_quditX,
    isRowMonomial_quditX.kronecker ((isRowMonomial_quditX.mul isRowMonomial_quditZ).smul _),
    isRowMonomial_quditX.kronecker h1, (isRowMonomial_quditZ.kronecker h1).smul _,
    h1.kronecker isRowMonomial_quditX, h1.kronecker isRowMonomial_quditZ⟩

theorem kronecker_pow' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (k : ℕ) : (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

theorem quditX_mul_quditZ_mul_quditX :
    quditX N * quditZ N * quditX N = quditOmega N • (quditX N * quditX N * quditZ N) := by
  rw [Matrix.mul_assoc, quditZ_mul_quditX, Matrix.mul_smul, Matrix.mul_assoc]

/-- **(ii), braiding**: `P_{Z,0,b} P_{X,0,b} = ω P_{X,0,b} P_{Z,0,b}` and
`P_{0,Z,b} P_{0,X,b} = ω P_{0,X,b} P_{0,Z,b}` for `b = X, Z`. -/
theorem tbsmRep_braid :
    tbsmPZ0X N * tbsmPX0X N = quditOmega N • (tbsmPX0X N * tbsmPZ0X N) ∧
    tbsmP0ZX N * tbsmP0XX N = quditOmega N • (tbsmP0XX N * tbsmP0ZX N) ∧
    tbsmPZ0Z N * tbsmPX0Z N = quditOmega N • (tbsmPX0Z N * tbsmPZ0Z N) ∧
    tbsmP0ZZ N * tbsmP0XZ N = quditOmega N • (tbsmP0XZ N * tbsmP0ZZ N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [tbsmPZ0X, tbsmPX0X, Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, quditZ_mul_quditX, smul_kronecker, kronecker_smul,
      smul_smul]
  · simp only [tbsmP0ZX, tbsmP0XX, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, quditX_mul_quditZ_mul_quditX, kronecker_smul, smul_smul]
    rw [Matrix.mul_assoc (quditX N) (quditX N)]
    ring_nf
  · simp only [tbsmPZ0Z, tbsmPX0Z, Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul,
      Matrix.mul_one, quditZ_mul_quditX, smul_kronecker, smul_smul]
  · simp only [tbsmP0ZZ, tbsmP0XZ, ← mul_kronecker_mul, Matrix.one_mul, quditZ_mul_quditX,
      kronecker_smul]

/-- **(ii), normalization**: `P^d = 1` for all eight printed operators. -/
theorem tbsmRep_pow :
    tbsmPX0X N ^ N = 1 ∧ tbsmPZ0X N ^ N = 1 ∧ tbsmP0XX N ^ N = 1 ∧ tbsmP0ZX N ^ N = 1 ∧
    tbsmPX0Z N ^ N = 1 ∧ tbsmPZ0Z N ^ N = 1 ∧ tbsmP0XZ N ^ N = 1 ∧ tbsmP0ZZ N ^ N = 1 := by
  have hc : (tbsmPhase N • (quditX N * quditZ N)) ^ N = 1 := by
    rw [smul_pow, pow_quditX_mul_quditZ, tbsmPhase_pow, smul_smul, ← pow_add,
      show N + 1 + (N + 1) = 2 * (N + 1) by ring, pow_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tbsmPX0X, tbsmPZ0X, tbsmP0XX, tbsmP0ZX, tbsmPX0Z, tbsmPZ0Z, tbsmP0XZ, tbsmP0ZZ,
      smul_pow, kronecker_pow', quditX_pow_N, quditZ_pow_N, one_pow, quditOmega_pow_N, one_smul,
      one_kronecker_one, hc]

/-- **(iii)** `{P_{a₁,0,b}}_{a₁}` and `{P_{0,a₂,b}}_{a₂}` commute (`b = X, Z`). -/
theorem tbsmRep_commute :
    Commute (tbsmPX0X N) (tbsmP0XX N) ∧ Commute (tbsmPX0X N) (tbsmP0ZX N) ∧
    Commute (tbsmPZ0X N) (tbsmP0XX N) ∧ Commute (tbsmPZ0X N) (tbsmP0ZX N) ∧
    Commute (tbsmPX0Z N) (tbsmP0XZ N) ∧ Commute (tbsmPX0Z N) (tbsmP0ZZ N) ∧
    Commute (tbsmPZ0Z N) (tbsmP0XZ N) ∧ Commute (tbsmPZ0Z N) (tbsmP0ZZ N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Commute, SemiconjBy, tbsmPX0X, tbsmPZ0X, tbsmP0XX, tbsmP0ZX, tbsmPX0Z, tbsmPZ0Z,
      tbsmP0XZ, tbsmP0ZZ, Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, kronecker_smul, smul_smul]
  · rw [mul_comm]
  · rw [quditZ_mul_quditX, quditX_mul_quditZ_mul_quditX, smul_kronecker, kronecker_smul,
      smul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; ring

end NLQC.Papers.PauwelsLocalization
