module

public import NLQC.Math.ProjectionSumRealization
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Complement and Naimark operations on scalar projection sums
-/

namespace NLQC.Math

open Matrix

/-! ### Isometries onto the range of a projection -/

/-- **A real orthogonal projection is `W Wᵀ` for an isometry `W`** (orthonormal columns
spanning its range), by the spectral theorem. -/
theorem exists_isometry_mul_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hT : Aᵀ = A) (hA : A * A = A) :
    ∃ (r : ℕ) (W : Matrix ι (Fin r) ℝ), Wᵀ * W = 1 ∧ W * Wᵀ = A := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hT]
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  set ev := hH.eigenvalues
  have hstar : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hstar]; exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUU' : U * Uᵀ = 1 := by
    rw [← hstar]; exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hdiag : Uᵀ * A * U = diagonal ev := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [← hstar]
    convert h using 2
    funext i
    simp [ev]
  have hspec : A = U * diagonal ev * Uᵀ := by
    rw [← hdiag, ← mul_assoc, ← mul_assoc, hUU', one_mul, mul_assoc, hUU', mul_one]
  have hD : diagonal ev * diagonal ev = diagonal ev := by
    rw [← hdiag]
    calc Uᵀ * A * U * (Uᵀ * A * U) = Uᵀ * A * (U * Uᵀ) * A * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * A * U := by rw [hUU', mul_one, Matrix.mul_assoc Uᵀ A A, hA]
  have hev : ∀ i, ev i = 0 ∨ ev i = 1 := fun i => by
    have h := congrFun (congrFun hD i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
    rcases mul_eq_zero.mp (show ev i * (ev i - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let S := {i // ev i = 1}
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, of fun x s => U x (e.symm s).1, ?_, ?_⟩
  · ext s t
    have h := congrFun (congrFun hUU (e.symm s).1) (e.symm t).1
    rw [Matrix.mul_apply] at h ⊢
    simp only [transpose_apply, of_apply] at h ⊢
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.val_inj, e.symm.injective.eq_iff]
  · ext x y
    rw [hspec, Matrix.mul_apply, Matrix.mul_apply]
    simp only [transpose_apply, of_apply, mul_diagonal]
    rw [e.symm.sum_comp (fun s : S => U x s.1 * U y s.1)]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => ev i = 1)) (by simp)
      (fun i => U x i * U y i), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hev i with h | h <;> simp [h]

/-- **Compression to the range of a projection**: projections `hₖ` under a real projection
`Π` (`Π hₖ = hₖ = hₖ Π`) with `∑ₖ hₖ = c Π` give a real scalar projection sum `c I` on
`ℝ^r`, `r = tr Π`, with the same traces. -/
theorem exists_realProjectionSum_of_compression {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Pr : Matrix ι ι ℝ} (hT : Prᵀ = Pr) (hP : Pr * Pr = Pr) {h : Fin K → Matrix ι ι ℝ}
    (hhT : ∀ k, (h k)ᵀ = h k) (hh : ∀ k, h k * h k = h k) (hPh : ∀ k, h k * Pr = h k) {c : ℝ}
    (hsum : ∑ k, h k = c • Pr) :
    ∃ (r : ℕ) (Q : RealProjectionSum K (Fin r) c),
      (r : ℝ) = Pr.trace ∧ ∀ k, (Q.g k).trace = (h k).trace := by
  obtain ⟨r, W, hWW, hWW'⟩ := exists_isometry_mul_transpose_eq hT hP
  refine ⟨r, ⟨fun k => Wᵀ * h k * W, fun k => ?_, fun k => ?_, ?_⟩, ?_, fun k => ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hhT, Matrix.mul_assoc]
  · calc Wᵀ * h k * W * (Wᵀ * h k * W) = Wᵀ * (h k * (W * Wᵀ) * h k) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᵀ * h k * W := by rw [hWW', hPh, hh, Matrix.mul_assoc]
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_smul, Matrix.smul_mul, ← hWW',
      ← Matrix.mul_assoc, hWW, Matrix.one_mul, hWW]
  · rw [← hWW', trace_mul_comm, hWW, trace_one, Fintype.card_fin]
  · show (Wᵀ * h k * W).trace = (h k).trace
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hWW', hPh]

/-! ### Complement -/

namespace RealProjectionSum

variable {K : ℕ} {m : Type} [Fintype m] [DecidableEq m] {α : ℝ}
  (P : RealProjectionSum K m α)

/-- **Complement** (`lem:naimark`, first claim): `1 - gₖ` sum to `(K - α) I`. -/
def complSum : RealProjectionSum K m (K - α) where
  g k := 1 - P.g k
  transpose_eq k := by rw [transpose_sub, transpose_one, P.transpose_eq]
  mul_self k := by rw [sub_mul, mul_sub, mul_sub, P.mul_self]; simp
  sum_eq := by
    rw [Finset.sum_sub_distrib, P.sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      sub_smul, ← Nat.cast_smul_eq_nsmul ℝ]

theorem complSum_g (k : Fin K) : P.complSum.g k = 1 - P.g k := rfl

theorem g_apply_comm (k : Fin K) (i j : m) : P.g k i j = P.g k j i := by
  have h := congrFun (congrFun (P.transpose_eq k) j) i
  rw [transpose_apply] at h
  exact h

/-! ### The Naimark construction -/

/-- The stacked map `S = ∑ₖ gₖ ⊗ |k⟩ : ℝ^m → ℝ^m ⊗ ℝ^K`. -/
def stack : Matrix (m × Fin K) m ℝ := of fun x j => P.g x.2 x.1 j

/-- The block sum `G = ⊕ₖ gₖ` on `ℝ^m ⊗ ℝ^K`. -/
def naimarkBlockSum : Matrix (m × Fin K) (m × Fin K) ℝ := blockDiagonal P.g

/-- `Sᵀ S = ∑ₖ gₖ = α I`: `α^{-1/2} S` is an isometry. -/
theorem stack_transpose_mul_stack : P.stackᵀ * P.stack = α • 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, ← P.sum_eq, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← P.mul_self k, Matrix.mul_apply]
  simp only [transpose_apply, stack, of_apply]
  exact Finset.sum_congr rfl fun n _ => by rw [P.g_apply_comm k n i]

theorem naimarkBlockSum_mul_stack : P.naimarkBlockSum * P.stack = P.stack := by
  ext ⟨i, k⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [naimarkBlockSum, blockDiagonal_apply, stack, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Matrix.mul_apply, P.mul_self]

theorem naimarkBlockSum_transpose : P.naimarkBlockSumᵀ = P.naimarkBlockSum := by
  rw [naimarkBlockSum, blockDiagonal_transpose]
  exact congrArg blockDiagonal (funext P.transpose_eq)

theorem naimarkBlockSum_mul_self : P.naimarkBlockSum * P.naimarkBlockSum = P.naimarkBlockSum := by
  rw [naimarkBlockSum, ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext P.mul_self)

theorem stack_transpose_mul_naimarkBlockSum : P.stackᵀ * P.naimarkBlockSum = P.stackᵀ := by
  rw [← P.naimarkBlockSum_transpose, ← transpose_mul, naimarkBlockSum_mul_stack]

theorem trace_naimarkBlockSum : P.naimarkBlockSum.trace = α * Fintype.card m := by
  rw [naimarkBlockSum, trace_blockDiagonal, P.sum_trace_g]

variable (m) in
/-- The coordinate block projection `Eₖ = I ⊗ |k⟩⟨k|`. -/
def blockCoord (k : Fin K) : Matrix (m × Fin K) (m × Fin K) ℝ :=
  blockDiagonal fun l => if l = k then 1 else 0

omit [Fintype m] in
theorem blockCoord_transpose (k : Fin K) : (blockCoord m k)ᵀ = blockCoord m k := by
  rw [blockCoord, blockDiagonal_transpose]
  congr 1
  funext l
  split_ifs <;> simp

theorem blockCoord_mul_self (k : Fin K) : blockCoord m k * blockCoord m k = blockCoord m k := by
  rw [blockCoord, ← blockDiagonal_mul]
  congr 1
  funext l
  split_ifs <;> simp

omit [Fintype m] in
theorem sum_blockCoord : ∑ k, blockCoord m k = (1 : Matrix (m × Fin K) (m × Fin K) ℝ) := by
  have h := map_sum (blockDiagonalAddMonoidHom m m (Fin K) ℝ)
    (fun k => fun l => if l = k then (1 : Matrix m m ℝ) else 0) Finset.univ
  simp only [blockDiagonalAddMonoidHom_apply] at h
  rw [show (∑ k, blockCoord m k) = ∑ k, blockDiagonal fun l =>
    if l = k then (1 : Matrix m m ℝ) else 0 from rfl, ← h, ← blockDiagonal_one]
  congr 1
  funext l
  rw [Finset.sum_apply, Finset.sum_ite_eq]
  simp

/-- `Eₖ G = ⊕_l [l = k] g_l`. -/
theorem blockCoord_mul_naimarkBlockSum (k : Fin K) :
    blockCoord m k * P.naimarkBlockSum = blockDiagonal fun l => if l = k then P.g l else 0 := by
  rw [blockCoord, naimarkBlockSum, ← blockDiagonal_mul]
  congr 1
  funext l
  split_ifs <;> simp

theorem naimarkBlockSum_mul_blockCoord (k : Fin K) :
    P.naimarkBlockSum * blockCoord m k = blockCoord m k * P.naimarkBlockSum := by
  rw [blockCoord_mul_naimarkBlockSum, blockCoord, naimarkBlockSum, ← blockDiagonal_mul]
  congr 1
  funext l
  split_ifs <;> simp

theorem blockCoord_mul_stack (k : Fin K) (i : m) (l : Fin K) (j : m) :
    (blockCoord m k * P.stack) (i, l) j = if l = k then P.g k i j else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [blockCoord, blockDiagonal_apply, stack, of_apply]
  by_cases hl : l = k
  · subst hl
    simp [Matrix.one_apply]
  · simp [hl]

/-- **The key identity** `Eₖ S Sᵀ Eₖ = Eₖ G`. -/
theorem blockCoord_mul_stack_mul_stack_transpose_mul_blockCoord (k : Fin K) :
    blockCoord m k * P.stack * P.stackᵀ * blockCoord m k = blockCoord m k * P.naimarkBlockSum := by
  have hT : P.stackᵀ * blockCoord m k = (blockCoord m k * P.stack)ᵀ := by
    rw [transpose_mul, blockCoord_transpose]
  rw [Matrix.mul_assoc, hT, blockCoord_mul_naimarkBlockSum]
  ext ⟨i, l⟩ ⟨j, l'⟩
  rw [Matrix.mul_apply, blockDiagonal_apply]
  simp only [transpose_apply, blockCoord_mul_stack]
  by_cases hl : l = k <;> by_cases hl' : l' = k
  · subst hl hl'
    simp only [↓reduceIte]
    have h := congrFun (congrFun (P.mul_self l') i) j
    rw [Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun n _ => by rw [P.g_apply_comm _ j n]
  · subst hl
    simp [hl', Ne.symm hl']
  · simp [hl, hl']
  · simp [hl, hl']

/-- The Naimark complement projection `Π = G - α⁻¹ S Sᵀ`. -/
noncomputable def naimarkProj : Matrix (m × Fin K) (m × Fin K) ℝ :=
  P.naimarkBlockSum - α⁻¹ • (P.stack * P.stackᵀ)

theorem naimarkProj_transpose : P.naimarkProjᵀ = P.naimarkProj := by
  rw [naimarkProj, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
    naimarkBlockSum_transpose]

theorem naimarkProj_mul_stack (hα : 1 < α) : P.naimarkProj * P.stack = 0 := by
  have h0 := (zero_lt_one.trans hα).ne'
  rw [naimarkProj, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, stack_transpose_mul_stack,
    naimarkBlockSum_mul_stack, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ h0,
    one_smul,
    sub_self]

theorem naimarkProj_mul_naimarkBlockSum : P.naimarkProj * P.naimarkBlockSum = P.naimarkProj := by
  rw [naimarkProj, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    stack_transpose_mul_naimarkBlockSum,
    naimarkBlockSum_mul_self]

theorem naimarkProj_mul_self (hα : 1 < α) : P.naimarkProj * P.naimarkProj = P.naimarkProj := by
  conv_lhs => rw [show P.naimarkProj * P.naimarkProj = P.naimarkProj * P.naimarkBlockSum -
      α⁻¹ • (P.naimarkProj * P.stack * P.stackᵀ) by
    rw [naimarkProj, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← naimarkProj]]
  rw [naimarkProj_mul_naimarkBlockSum, P.naimarkProj_mul_stack hα, Matrix.zero_mul, smul_zero,
    sub_zero]

theorem trace_naimarkProj (hα : 1 < α) :
    P.naimarkProj.trace = (α - 1) * Fintype.card m := by
  rw [naimarkProj, trace_sub, trace_smul, trace_naimarkBlockSum, trace_mul_comm,
    stack_transpose_mul_stack, trace_smul, trace_one, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ ((zero_lt_one.trans hα).ne')]
  ring

/-- `Eₖ Π Eₖ = (1 - α⁻¹) Eₖ G`. -/
theorem blockCoord_mul_naimarkProj_mul_blockCoord (k : Fin K) :
    blockCoord m k * P.naimarkProj * blockCoord m k =
      (1 - α⁻¹) • (blockCoord m k * P.naimarkBlockSum) := by
  have h1 : blockCoord m k * P.naimarkBlockSum * blockCoord m k =
      blockCoord m k * P.naimarkBlockSum := by
    rw [Matrix.mul_assoc, naimarkBlockSum_mul_blockCoord, ← Matrix.mul_assoc, blockCoord_mul_self]
  rw [naimarkProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h1,
    ← Matrix.mul_assoc, blockCoord_mul_stack_mul_stack_transpose_mul_blockCoord, sub_smul,
    one_smul]

/-- The Naimark dual projections `hₖ = α/(α - 1) · Π Eₖ Π` (under `Π`). -/
noncomputable def naimarkG (k : Fin K) : Matrix (m × Fin K) (m × Fin K) ℝ :=
  (α / (α - 1)) • (P.naimarkProj * blockCoord m k * P.naimarkProj)

theorem naimarkG_transpose (k : Fin K) : (P.naimarkG k)ᵀ = P.naimarkG k := by
  rw [naimarkG, transpose_smul, transpose_mul, transpose_mul, naimarkProj_transpose,
    blockCoord_transpose, Matrix.mul_assoc]

theorem naimarkG_mul_naimarkProj (hα : 1 < α) (k : Fin K) :
    P.naimarkG k * P.naimarkProj = P.naimarkG k := by
  rw [naimarkG, Matrix.smul_mul, Matrix.mul_assoc, P.naimarkProj_mul_self hα]

theorem naimarkG_mul_self (hα : 1 < α) (k : Fin K) :
    P.naimarkG k * P.naimarkG k = P.naimarkG k := by
  have hα1 : α - 1 ≠ 0 := by linarith
  have h0 := (zero_lt_one.trans hα).ne'
  have e : P.naimarkProj * blockCoord m k * P.naimarkProj *
      (P.naimarkProj * blockCoord m k * P.naimarkProj) =
      (1 - α⁻¹) • (P.naimarkProj * blockCoord m k * P.naimarkProj) := by
    calc _ = P.naimarkProj * (blockCoord m k * (P.naimarkProj * P.naimarkProj) *
          blockCoord m k) * P.naimarkProj := by simp only [Matrix.mul_assoc]
      _ = P.naimarkProj * ((1 - α⁻¹) • (P.naimarkBlockSum * blockCoord m k)) * P.naimarkProj := by
          rw [P.naimarkProj_mul_self hα, blockCoord_mul_naimarkProj_mul_blockCoord,
            naimarkBlockSum_mul_blockCoord]
      _ = (1 - α⁻¹) • (P.naimarkProj * blockCoord m k * P.naimarkProj) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, naimarkProj_mul_naimarkBlockSum]
  rw [naimarkG, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul]
  congr 1
  field_simp

theorem sum_naimarkG (hα : 1 < α) : ∑ k, P.naimarkG k = (α / (α - 1)) • P.naimarkProj := by
  simp only [naimarkG]
  rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_blockCoord,
    Matrix.mul_one, P.naimarkProj_mul_self hα]

theorem trace_naimarkG (hα : 1 < α) (k : Fin K) : (P.naimarkG k).trace = (P.g k).trace := by
  have hα1 : α - 1 ≠ 0 := by linarith
  have h0 := (zero_lt_one.trans hα).ne'
  have e : (P.naimarkProj * blockCoord m k * P.naimarkProj).trace =
      (blockCoord m k * P.naimarkProj * blockCoord m k).trace := by
    calc (P.naimarkProj * blockCoord m k * P.naimarkProj).trace
        = (P.naimarkProj * (P.naimarkProj * blockCoord m k)).trace := trace_mul_comm _ _
      _ = (P.naimarkProj * blockCoord m k).trace := by
          rw [← Matrix.mul_assoc, P.naimarkProj_mul_self hα]
      _ = (blockCoord m k * P.naimarkProj).trace := trace_mul_comm _ _
      _ = ((blockCoord m k * blockCoord m k) * P.naimarkProj).trace := by
          rw [blockCoord_mul_self]
      _ = (blockCoord m k * P.naimarkProj * blockCoord m k).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have hEG : (blockCoord m k * P.naimarkBlockSum).trace = (P.g k).trace := by
    rw [blockCoord_mul_naimarkBlockSum, trace_blockDiagonal, Finset.sum_eq_single k
      (fun l _ hl => by simp [hl]) (by simp)]
    simp
  rw [naimarkG, trace_smul, e, blockCoord_mul_naimarkProj_mul_blockCoord, trace_smul, hEG,
    smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [show α / (α - 1) * (1 - α⁻¹) = 1 by field_simp, one_mul]

/-- **Naimark dual** (`lem:naimark`, second claim): if `α > 1`, there are `K` real projections
of the same traces on `ℝ^r`, `r = (α - 1) |m|`, summing to `α/(α - 1) I`. -/
theorem exists_naimarkSum (hα : 1 < α) :
    ∃ (r : ℕ) (Q : RealProjectionSum K (Fin r) (α / (α - 1))),
      (r : ℝ) = (α - 1) * Fintype.card m ∧ ∀ k, (Q.g k).trace = (P.g k).trace := by
  obtain ⟨r, Q, hr, htr⟩ := exists_realProjectionSum_of_compression P.naimarkProj_transpose
    (P.naimarkProj_mul_self hα) P.naimarkG_transpose (P.naimarkG_mul_self hα)
    (P.naimarkG_mul_naimarkProj hα) (P.sum_naimarkG hα)
  exact ⟨r, Q, hr.trans (P.trace_naimarkProj hα), fun k => (htr k).trans (P.trace_naimarkG hα k)⟩

end RealProjectionSum

/-! ### Equal-rank certificates -/

namespace EqualRankProjections

variable {K L M : ℕ}

/-- An equal-rank certificate as a real scalar projection sum with scalar `KL/M`. -/
def toRealProjectionSum (C : EqualRankProjections K L M) :
    RealProjectionSum K (Fin M) ((K * L : ℝ) / M) where
  g := C.g
  transpose_eq := C.transpose_eq
  mul_self := C.mul_self
  sum_eq := C.sum_eq

/-- **Complement of a certificate**: `(K, L, M) → (K, M - L, M)`. -/
def complRank (C : EqualRankProjections K L M) (hLM : L ≤ M) :
    EqualRankProjections K (M - L) M where
  g k := 1 - C.g k
  transpose_eq k := by rw [transpose_sub, transpose_one, C.transpose_eq]
  mul_self k := by rw [sub_mul, mul_sub, mul_sub, C.mul_self]; simp
  trace_eq k := by
    rw [trace_sub, trace_one, C.trace_eq, Fintype.card_fin, Nat.cast_sub hLM]
  sum_eq := by
    rw [Finset.sum_sub_distrib, C.sum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul, Nat.cast_sub hLM]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact Subsingleton.elim _ _
    · congr 1
      have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp

theorem complRank_g (C : EqualRankProjections K L M) (hLM : L ≤ M) (k : Fin K) :
    (C.complRank hLM).g k = 1 - C.g k := rfl

/-- **Naimark dual of a certificate**: `(K, L, M) → (K, L, KL - M)` for `0 < M < KL`. -/
theorem exists_naimarkRank (C : EqualRankProjections K L M) (hM : 0 < M) (hML : M < K * L) :
    Nonempty (EqualRankProjections K L (K * L - M)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hML' : (M : ℝ) < K * L := by exact_mod_cast hML
  have hα : 1 < (K * L : ℝ) / M := by rw [one_lt_div hM']; exact hML'
  obtain ⟨r, Q, hr, htr⟩ := C.toRealProjectionSum.exists_naimarkSum hα
  have hrN : r = K * L - M := by
    have : (r : ℝ) = ((K * L - M : ℕ) : ℝ) := by
      rw [hr, Fintype.card_fin, Nat.cast_sub hML.le]
      push_cast
      field_simp
    exact_mod_cast this
  subst hrN
  refine ⟨⟨Q.g, Q.transpose_eq, Q.mul_self, fun k => ?_, ?_⟩⟩
  · rw [htr k]; exact C.trace_eq k
  · rw [Q.sum_eq]
    congr 1
    rw [Nat.cast_sub hML.le]
    push_cast
    have h1 : (K * L : ℝ) - M ≠ 0 := by linarith
    have h2 : (K * L : ℝ) / M - 1 ≠ 0 := by linarith
    field_simp

/-- The Naimark dual certificate (`lem:naimark`). -/
noncomputable def naimarkRank (C : EqualRankProjections K L M) (hM : 0 < M) (hML : M < K * L) :
    EqualRankProjections K L (K * L - M) :=
  (C.exists_naimarkRank hM hML).some

/-- `K` copies of the identity of `ℝ^M`: the certificate `(K, M, M)`. -/
noncomputable def identityCopies (K M : ℕ) : EqualRankProjections K M M where
  g _ := 1
  transpose_eq _ := transpose_one
  mul_self _ := Matrix.one_mul 1
  trace_eq _ := by rw [trace_one, Fintype.card_fin]
  sum_eq := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact Subsingleton.elim _ _
    · congr 1
      have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp

/-- **The example after `lem:naimark`**: four identities in dimension one,
`4 → 4/3 → 8/3 → 8/5` by Naimark, complement and Naimark, give four real rank-two projections
on `ℝ^5` summing to `(8/5) I`. -/
noncomputable def fourTwoFive : EqualRankProjections 4 2 5 :=
  (((identityCopies 4 1).naimarkRank one_pos (by norm_num)).complRank (by norm_num)).naimarkRank
    (by norm_num) (by norm_num)

end EqualRankProjections

/-! ### Complexification -/

/-- A real scalar projection sum, read as a complex one. -/
def ComplexProjectionSum.ofRealSum {K : ℕ} {m : Type} [Fintype m] [DecidableEq m] {α : ℝ}
    (P : RealProjectionSum K m α) : ComplexProjectionSum K m α where
  g k := (P.g k).map (↑)
  conjTranspose_eq k := by
    ext i j
    simp [conjTranspose_apply, P.g_apply_comm k j i]
  mul_self k := by
    ext i j
    have h := congrFun (congrFun (P.mul_self k) i) j
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    simp only [map_apply]
    rw [← h]
    push_cast
    rfl
  sum_eq := by
    ext i j
    have h := congrFun (congrFun P.sum_eq i) j
    rw [Matrix.sum_apply] at h ⊢
    simp only [map_apply]
    rw [← Complex.ofReal_sum, h]
    by_cases hij : i = j <;> simp [hij]

/-- **Complexification of a certificate**: `EqualRankProjections K L M` with `0 < M` realizes
`(KL/M) I` as a sum of `K` complex orthogonal projections. -/
theorem IsScalarProjectionSum.of_equalRankProjections {K L M : ℕ} (C : EqualRankProjections K L M)
    (hM : 0 < M) : IsScalarProjectionSum K ((K * L : ℝ) / M) :=
  ⟨M, hM, ⟨ComplexProjectionSum.ofRealSum C.toRealProjectionSum⟩⟩

end NLQC.Math
