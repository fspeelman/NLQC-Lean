module

public import NLQC.Math.EqualRankProjections
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Scalar sums of orthogonal projections: realification and cyclic equalization
-/

namespace NLQC.Math

open Matrix

section Structures

variable (K : ℕ) (m : Type) [Fintype m] [DecidableEq m]

/-- **A complex scalar projection sum**: orthogonal projections `g₁, …, g_K` on `ℂ^m` with
`∑ₖ gₖ = α I`. -/
structure ComplexProjectionSum (α : ℝ) where
  /-- The projections. -/
  g : Fin K → Matrix m m ℂ
  conjTranspose_eq : ∀ k, (g k)ᴴ = g k
  mul_self : ∀ k, g k * g k = g k
  sum_eq : ∑ k, g k = (α : ℂ) • (1 : Matrix m m ℂ)

/-- **A real scalar projection sum**: real symmetric idempotents `g₁, …, g_K` on `ℝ^m` with
`∑ₖ gₖ = α I`. -/
structure RealProjectionSum (α : ℝ) where
  /-- The projections. -/
  g : Fin K → Matrix m m ℝ
  transpose_eq : ∀ k, (g k)ᵀ = g k
  mul_self : ∀ k, g k * g k = g k
  sum_eq : ∑ k, g k = α • (1 : Matrix m m ℝ)

end Structures

/-- `α I` is a sum of `K` orthogonal projections on some nonzero finite-dimensional complex
Hilbert space `ℂⁿ`. -/
def IsScalarProjectionSum (K : ℕ) (α : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Nonempty (ComplexProjectionSum K (Fin n) α)

/-- **The rational interval part of the scalar projection-sum classification** (`thm:krs`, an
external input): every rational `α` with
`(K - √(K² - 4K))/2 ≤ α ≤ (K + √(K² - 4K))/2` is a sum of `K` orthogonal projections on a
nonzero finite-dimensional complex Hilbert space. Kruglyak–Rabanovich–Samoilenko 2002,
Theorem 6, as restated in Musat–Rørdam, arXiv:1806.10242, Theorem 2.2 (for `K ≥ 5`). -/
def ProjectionSumIntervalRat (K : ℕ) : Prop :=
  ∀ α : ℚ, ((K : ℝ) - √((K : ℝ) ^ 2 - 4 * K)) / 2 ≤ (α : ℝ) →
    (α : ℝ) ≤ ((K : ℝ) + √((K : ℝ) ^ 2 - 4 * K)) / 2 → IsScalarProjectionSum K α

/-- `thm:krs` for every `K ≥ 5`. -/
def ProjectionSumIntervalRatFromFive : Prop :=
  ∀ K : ℕ, 5 ≤ K → ProjectionSumIntervalRat K

/-! ### Realification -/

section RealForm

variable {m : Type}

/-- The real form `[[Re X, -Im X], [Im X, Re X]]` of a complex matrix. -/
def realForm (X : Matrix m m ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  fromBlocks (X.map Complex.re) (-X.map Complex.im) (X.map Complex.im) (X.map Complex.re)

theorem map_re_mul [Fintype m] (X Y : Matrix m m ℂ) :
    (X * Y).map Complex.re = X.map Complex.re * Y.map Complex.re -
      X.map Complex.im * Y.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]

theorem map_im_mul [Fintype m] (X Y : Matrix m m ℂ) :
    (X * Y).map Complex.im = X.map Complex.re * Y.map Complex.im +
      X.map Complex.im * Y.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]

/-- Realification is multiplicative. -/
theorem realForm_mul [Fintype m] (X Y : Matrix m m ℂ) :
    realForm (X * Y) = realForm X * realForm Y := by
  rw [realForm, realForm, realForm, fromBlocks_multiply, map_re_mul, map_im_mul, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [Matrix.mul_neg, Matrix.neg_mul]) <;> abel

/-- Realification is additive over finite sums. -/
theorem realForm_sum {ι : Type} (s : Finset ι) (f : ι → Matrix m m ℂ) :
    realForm (∑ k ∈ s, f k) = ∑ k ∈ s, realForm (f k) := by
  ext (i | i) (j | j) <;> simp [realForm, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]

/-- Realification of a real scalar matrix. -/
theorem realForm_ofReal_smul_one [DecidableEq m] (α : ℝ) :
    realForm ((α : ℂ) • (1 : Matrix m m ℂ)) = α • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realForm, h]

/-- Realification sends Hermitian matrices to symmetric ones. -/
theorem realForm_transpose {X : Matrix m m ℂ} (hX : Xᴴ = X) : (realForm X)ᵀ = realForm X := by
  have h : ∀ i j, X j i = star (X i j) := fun i j => by
    conv_lhs => rw [← hX]
    rfl
  ext (i | i) (j | j) <;> simp [realForm, h j i]

end RealForm

/-- **Realification** (`lem:equalize`, first step): a complex scalar projection sum on `ℂ^m` gives
a real one on `ℝ^(m ⊕ m)` with the same scalar. -/
def RealProjectionSum.ofComplexProjectionSum {K : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    {α : ℝ} (P : ComplexProjectionSum K m α) : RealProjectionSum K (m ⊕ m) α where
  g k := realForm (P.g k)
  transpose_eq k := realForm_transpose (P.conjTranspose_eq k)
  mul_self k := by rw [← realForm_mul, P.mul_self]
  sum_eq := by rw [← realForm_sum, P.sum_eq, realForm_ofReal_smul_one]

/-! ### Traces of idempotents -/

/-- The trace of a real idempotent matrix is a natural number (the dimension of its range). -/
theorem exists_trace_eq_natCast_of_mul_self {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : A * A = A) : ∃ r : ℕ, A.trace = r := by
  have hid : IsIdempotentElem (Matrix.toLin' A) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  exact ⟨_, by rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hid).trace]⟩

theorem trace_reindex_self {n n' : Type} [Fintype n] [Fintype n'] (e : n ≃ n')
    (A : Matrix n n ℝ) : (reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp e.symm (fun i => A i i)

/-! ### Cyclic equalization -/

namespace RealProjectionSum

variable {K : ℕ} {m : Type} [Fintype m] [DecidableEq m] {α : ℝ}
  (P : RealProjectionSum K m α)

/-- The cyclically shifted direct sum `qₖ = ⊕ⱼ p_{k+j}` on `ℝ^(m × ℤ/K)`. -/
def cyclicSum (k : Fin K) : Matrix (m × Fin K) (m × Fin K) ℝ :=
  blockDiagonal fun j => P.g (k + j)

theorem cyclicSum_transpose (k : Fin K) : (P.cyclicSum k)ᵀ = P.cyclicSum k := by
  rw [cyclicSum, blockDiagonal_transpose]
  exact congrArg blockDiagonal (funext fun j => P.transpose_eq (k + j))

theorem cyclicSum_mul_self (k : Fin K) : P.cyclicSum k * P.cyclicSum k = P.cyclicSum k := by
  rw [cyclicSum, ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext fun j => P.mul_self (k + j))

theorem trace_cyclicSum [NeZero K] (k : Fin K) : (P.cyclicSum k).trace = ∑ j, (P.g j).trace := by
  rw [cyclicSum, trace_blockDiagonal]
  exact Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl

theorem sum_trace_g : ∑ j, (P.g j).trace = α * Fintype.card m := by
  rw [← Matrix.trace_sum, P.sum_eq, trace_smul, trace_one, smul_eq_mul]

theorem sum_cyclicSum [NeZero K] :
    ∑ k, P.cyclicSum k = α • (1 : Matrix (m × Fin K) (m × Fin K) ℝ) := by
  have h : ∀ j : Fin K, ∑ k, P.g (k + j) = α • (1 : Matrix m m ℝ) := fun j => by
    rw [← P.sum_eq]
    exact Fintype.sum_equiv (Equiv.addRight j) _ _ fun _ => rfl
  rw [← blockDiagonal_one, ← blockDiagonal_smul]
  ext ⟨a, j⟩ ⟨b, j'⟩
  rw [Matrix.sum_apply]
  simp only [cyclicSum, blockDiagonal_apply]
  split_ifs with hj
  · subst hj
    rw [← Matrix.sum_apply, h j]
    simp
  · simp

include P in
/-- **Cyclic equalization** (`lem:equalize`): a real scalar projection sum on a nonempty
`ℝ^m` gives an equal-rank certificate `EqualRankProjections K L M` with `L K = α M`, `M > 0`
(`M = |m| K`, `L = α |m|`). The number `K` of projections is unchanged. -/
theorem exists_equalRank_cyclicSum [NeZero K] [Nonempty m] :
    ∃ L M : ℕ, 0 < M ∧ (L : ℝ) * K = α * M ∧ Nonempty (EqualRankProjections K L M) := by
  choose r hr using fun j => exists_trace_eq_natCast_of_mul_self (P.mul_self j)
  set e := Fintype.equivFin (m × Fin K)
  set M := Fintype.card (m × Fin K) with hMdef
  have hM : M = Fintype.card m * K := by rw [hMdef, Fintype.card_prod, Fintype.card_fin]
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hL : ((∑ j, r j : ℕ) : ℝ) = α * Fintype.card m := by
    rw [← P.sum_trace_g, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => (hr j).symm
  have hMpos : 0 < M := by
    rw [hM]
    exact Nat.mul_pos Fintype.card_pos (Nat.pos_of_ne_zero (NeZero.ne K))
  have hMr : (M : ℝ) = Fintype.card m * K := by rw [hM]; push_cast; ring
  refine ⟨∑ j, r j, M, hMpos, by rw [hL, hMr]; ring, ⟨?_⟩⟩
  have hKL : ((K : ℝ) * ((∑ j, r j : ℕ) : ℝ)) / (M : ℝ) = α := by
    rw [hL, hMr]
    field_simp
  exact
    { g := fun k => reindex e e (P.cyclicSum k)
      transpose_eq := fun k => by rw [transpose_reindex, P.cyclicSum_transpose]
      mul_self := fun k => by
        rw [reindex_apply, submatrix_mul_equiv, P.cyclicSum_mul_self]
      trace_eq := fun k => by
        rw [trace_reindex_self, trace_cyclicSum, sum_trace_g, ← hL]
      sum_eq := by
        rw [hKL, show ∑ k, reindex e e (P.cyclicSum k) = reindex e e (∑ k, P.cyclicSum k) by
          ext i j; simp [Matrix.sum_apply], P.sum_cyclicSum]
        ext i j
        by_cases hij : i = j <;> simp [hij] }

end RealProjectionSum

/-- **`lem:equalize`**: a finite-dimensional complex realization of `α I` as a sum of `K`
orthogonal projections gives a real equal-rank certificate `EqualRankProjections K L M` with
`L K = α M` and `M > 0`, still with `K` projections. -/
theorem IsScalarProjectionSum.exists_equalRankProjections {K : ℕ} [NeZero K] {α : ℝ}
    (h : IsScalarProjectionSum K α) :
    ∃ L M : ℕ, 0 < M ∧ (L : ℝ) * K = α * M ∧ Nonempty (EqualRankProjections K L M) := by
  obtain ⟨n, hn, ⟨P⟩⟩ := h
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  exact (RealProjectionSum.ofComplexProjectionSum P).exists_equalRank_cyclicSum

end NLQC.Math
