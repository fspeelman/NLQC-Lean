module

public import NLQC.Core.Channels.ChoiDiamond
public import NLQC.Core.Protocols.EntanglementGeneration
public import NLQC.Core.Protocols.ParFamily
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# State tests of channels, tensor products and appended states

* `traceDist_apply_le_diamondError`: a fixed input of trace norm one is a diamond test.
* `one_sub_re_le_traceDist_single`: reading a basis state, `1 - ⟨s|ρ|s⟩ ≤ D(|s⟩⟨s|, ρ)` for a
  density matrix `ρ`.
* `traceNorm_kronecker_le_mul`: `‖X ⊗ Z‖₁ ≤ ‖X‖₁ ‖Z‖₁` for all matrices.
* `appendMap τ : X ↦ X ⊗ τ` and `diamondNorm_appendMap_le`: `‖X ↦ X ⊗ τ‖⋄ ≤ ‖τ‖₁`.
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Kronecker

section Dist

variable {n : Type} [Fintype n] [DecidableEq n]

theorem traceDist_comm (ρ σ : Matrix n n ℂ) : traceDist ρ σ = traceDist σ ρ := by
  unfold traceDist
  rw [← traceNorm_neg, neg_sub]

theorem traceDist_nonneg (ρ σ : Matrix n n ℂ) : 0 ≤ traceDist ρ σ :=
  div_nonneg (traceNorm_nonneg _) (by norm_num)

theorem traceDist_triangle (ρ σ τ : Matrix n n ℂ) :
    traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  unfold traceDist
  have h := traceNorm_add_le (ρ - σ) (σ - τ)
  rw [sub_add_sub_cancel] at h
  linarith

end Dist

theorem trace_reindexMap {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (X : Matrix ι ι ℂ) :
    trace (reindexMap e X) = trace X := by
  simp only [reindexMap_apply, trace, diag, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => X i i)

section Tests

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A fixed input of trace norm one is a diamond-norm test. -/
theorem traceDist_apply_le_diamondError (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : traceNorm ρ = 1) : traceDist (Φ ρ) (Ψ ρ) ≤ diamondError Φ Ψ := by
  have h := traceNorm_apply_le_diamondNorm_mul (Φ - Ψ) ρ
  rw [hρ, mul_one, LinearMap.sub_apply] at h
  unfold traceDist diamondError
  linarith

theorem traceNorm_single_self (s : ι) : traceNorm (Matrix.single s s (1 : ℂ)) = 1 := by
  have h : (Matrix.single s s (1 : ℂ)).PosSemidef := by
    have : Matrix.single s s (1 : ℂ) = vecMulVec (Pi.single s 1) (star (Pi.single s 1)) := by
      ext i j
      rcases eq_or_ne i s with rfl | h1 <;> rcases eq_or_ne j i with rfl | h2 <;>
        simp_all [vecMulVec_apply, Pi.single_apply, Ne.symm]
    rw [this]
    exact posSemidef_vecMulVec_self_star _
  rw [PosSemidef.traceNorm_eq_trace h, trace_single_eq_same, Complex.one_re]

omit [Fintype κ] [DecidableEq κ] in
/-- **Reading a basis state**: `1 - Re ⟨s|ρ|s⟩ ≤ D(|s⟩⟨s|, ρ)` for `Tr ρ = 1`. -/
theorem one_sub_re_le_traceDist_single {ρ : Matrix ι ι ℂ} (hρ1 : trace ρ = 1) (s : ι) :
    1 - (ρ s s).re ≤ traceDist (Matrix.single s s 1) ρ := by
  set P : Matrix ι ι ℂ := Matrix.single s s 1
  have hP : P.IsHermitian := by
    simp only [P, IsHermitian, conjTranspose_single, star_one]
  have hPP : P * P = P := by
    simp only [P, single_mul_single_same, mul_one]
  have htr : trace (P - ρ) = 0 := by rw [trace_sub, trace_single_eq_same, hρ1, sub_self]
  have h := re_trace_projection_mul_le_half_traceNorm hP hPP htr
  have e : (P * (P - ρ)).trace.re = 1 - (ρ s s).re := by
    rw [Matrix.mul_sub, hPP, trace_sub, trace_single_eq_same]
    simp only [P, trace, diag, Matrix.mul_apply, Matrix.single_apply]
    simp [ite_and, Finset.sum_ite_eq]
  rw [e] at h
  exact h

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A pure input gives a Gram matrix. -/
theorem channelOf_vecMulVec {ε : Type} [Fintype ε] (F : Matrix (κ × ε) ι ℂ) (w : ι → ℂ) :
    channelOf F (vecMulVec w (star w)) =
      (Matrix.of fun k e => ∑ i, F (k, e) i * w i) *
        (Matrix.of fun k e => ∑ i, F (k, e) i * w i)ᴴ := by
  ext k l
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, vecMulVec_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Channels map positive matrices to positive matrices. -/
theorem posSemidef_channelOf {ε : Type} [Fintype ε] (F : Matrix (κ × ε) ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (channelOf F ρ).PosSemidef := by
  obtain ⟨r, w, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  rw [map_sum]
  refine posSemidef_sum _ fun j _ => ?_
  rw [channelOf_vecMulVec]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq κ] in
theorem IsChannel.posSemidef {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  obtain ⟨n, F, -, rfl⟩ := hΦ
  exact posSemidef_channelOf F hρ

omit [Fintype ι] in
theorem posSemidef_single (s : ι) : (Matrix.single s s (1 : ℂ)).PosSemidef := by
  have : Matrix.single s s (1 : ℂ) = vecMulVec (Pi.single s 1) (star (Pi.single s 1)) := by
    ext i j
    rcases eq_or_ne i s with rfl | h1 <;> rcases eq_or_ne j i with rfl | h2 <;>
      simp_all [vecMulVec_apply, Pi.single_apply, Ne.symm]
  rw [this]
  exact posSemidef_vecMulVec_self_star _

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A density matrix has diagonal entries in `[0, 1]`. -/
theorem re_diag_le_one {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (s : ι) :
    0 ≤ (ρ s s).re ∧ (ρ s s).re ≤ 1 ∧ (ρ s s).im = 0 := by
  have hd : ∀ i, 0 ≤ (ρ i i).re ∧ (ρ i i).im = 0 := fun i =>
    ⟨(Complex.nonneg_iff.mp (hρ.diag_nonneg (i := i))).1,
      (Complex.nonneg_iff.mp (hρ.diag_nonneg (i := i))).2.symm⟩
  refine ⟨(hd s).1, ?_, (hd s).2⟩
  have h := congrArg Complex.re hρ1
  rw [trace, Complex.re_sum, Complex.one_re] at h
  rw [← h]
  exact Finset.single_le_sum (f := fun i => (ρ i i).re) (fun i _ => (hd i).1) (Finset.mem_univ s)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem norm_eq_abs_re_of_im_eq_zero {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  conv_lhs => rw [← Complex.re_add_im z, h]
  simp

omit [Fintype κ] [DecidableEq κ] in
/-- For a density matrix `ω`, `Σ_{s'} |ω_{s's'} - δ_{s's}| = 2 (1 - ω_{ss})`. -/
theorem sum_norm_diag_sub_single {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) (hω1 : trace ω = 1)
    (s : ι) : ∑ s', ‖ω s' s' - (if s' = s then 1 else 0)‖ = 2 * (1 - (ω s s).re) := by
  have hd := re_diag_le_one hω hω1
  have htr : ∑ s', (ω s' s').re = 1 := by
    have h := congrArg Complex.re hω1
    rwa [trace, Complex.re_sum, Complex.one_re] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at htr
  have h1 : ‖ω s s - (if s = s then 1 else 0)‖ = 1 - (ω s s).re := by
    simp only [↓reduceIte]
    rw [norm_eq_abs_re_of_im_eq_zero (by simp [(hd s).2.2]), Complex.sub_re, Complex.one_re,
      abs_of_nonpos (by linarith [(hd s).2.1])]
    ring
  have h2 : ∑ s' ∈ Finset.univ.erase s, ‖ω s' s' - (if s' = s then 1 else 0)‖ =
      ∑ s' ∈ Finset.univ.erase s, (ω s' s').re := by
    refine Finset.sum_congr rfl fun s' hs' => ?_
    simp only [Finset.ne_of_mem_erase hs', ↓reduceIte, sub_zero]
    rw [norm_eq_abs_re_of_im_eq_zero (hd s').2.2, abs_of_nonneg (hd s').1]
  rw [h1, h2]
  linarith

end Tests

section Kronecker

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
theorem kronecker_one_unit' (Y : Matrix m m ℂ) :
    Y ⊗ₖ (1 : Matrix Unit Unit ℂ) = Y.submatrix (Equiv.prodPUnit m) (Equiv.prodPUnit m) := by
  ext p q
  simp [kroneckerMap_apply]

/-- `‖X ⊗ r s†‖₁ ≤ ‖X‖₁ ‖r‖ ‖s‖`. -/
theorem traceNorm_kronecker_vecMulVec_le (X : Matrix m m ℂ) (r s : n → ℂ) :
    traceNorm (X ⊗ₖ vecMulVec r (star s)) ≤
      traceNorm X * (‖(Matrix.of fun i (_ : Unit) => r i)‖ *
        ‖(Matrix.of fun i (_ : Unit) => s i)‖) := by
  set R : Matrix n Unit ℂ := Matrix.of fun i _ => r i
  set S : Matrix n Unit ℂ := Matrix.of fun i _ => s i
  have e : X ⊗ₖ vecMulVec r (star s) =
      ((1 : Matrix m m ℂ) ⊗ₖ R) * (X ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ S)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    congr 1
    ext i j
    simp [R, S, Matrix.mul_apply, vecMulVec_apply]
  rw [e]
  refine (traceNorm_mul_mul_le _ _ _).trans ?_
  rw [opNorm_conjTranspose, kronecker_one_unit', traceNorm_submatrix_equiv]
  have h1 : opNorm ((1 : Matrix m m ℂ) ⊗ₖ R) ≤ ‖R‖ :=
    (opNorm_one_kronecker_le _).trans (opNorm_le_frobNorm _)
  have h2 : opNorm ((1 : Matrix m m ℂ) ⊗ₖ S) ≤ ‖S‖ :=
    (opNorm_one_kronecker_le _).trans (opNorm_le_frobNorm _)
  have := traceNorm_nonneg X
  have := opNorm_nonneg ((1 : Matrix m m ℂ) ⊗ₖ R)
  have := opNorm_nonneg ((1 : Matrix m m ℂ) ⊗ₖ S)
  calc opNorm ((1 : Matrix m m ℂ) ⊗ₖ R) * traceNorm X * opNorm ((1 : Matrix m m ℂ) ⊗ₖ S)
      ≤ ‖R‖ * traceNorm X * ‖S‖ := by gcongr
    _ = _ := by ring

/-- **`‖X ⊗ Z‖₁ ≤ ‖X‖₁ ‖Z‖₁`** for all square matrices. -/
theorem traceNorm_kronecker_le_mul (X : Matrix m m ℂ) (Z : Matrix n n ℂ) :
    traceNorm (X ⊗ₖ Z) ≤ traceNorm X * traceNorm Z := by
  obtain ⟨R, S, hRS, hle⟩ := exists_factor_frob_le Z
  have hsum : Z = ∑ c, vecMulVec (fun p => R p c) (star fun p => S p c) := by
    rw [hRS]
    ext p q
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  have hk : X ⊗ₖ Z = ∑ c, X ⊗ₖ vecMulVec (fun p => R p c) (star fun p => S p c) := by
    rw [hsum, kronecker_sum]
  rw [hk]
  refine (traceNorm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun c _ => traceNorm_kronecker_vecMulVec_le X _ _).trans ?_
  rw [← Finset.mul_sum]
  have hcol : ∀ (T : Matrix n n ℂ) (c : n),
      ‖(Matrix.of fun i (_ : Unit) => T i c)‖ = √(∑ p, ‖T p c‖ ^ 2) := fun T c => by
    rw [← Real.sqrt_sq (norm_nonneg _), frobNorm_sq]
    simp
  have hT : ∀ T : Matrix n n ℂ, ‖T‖ = √(∑ c, ∑ p, ‖T p c‖ ^ 2) := fun T => by
    rw [Finset.sum_comm, ← frobNorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hcs : ∑ c, ‖(Matrix.of fun i (_ : Unit) => R i c)‖ * ‖(Matrix.of fun i (_ : Unit) => S i c)‖
      ≤ ‖R‖ * ‖S‖ := by
    simp only [hcol, hT R, hT S]
    exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (hcs.trans hle) (traceNorm_nonneg X)

end Kronecker

section Append

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Appending a fixed operator**: `X ↦ X ⊗ τ`. -/
def appendMap (τ : Matrix κ κ ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X := X ⊗ₖ τ
  map_add' X Y := by ext p q; simp [kroneckerMap_apply, add_mul]
  map_smul' c X := by ext p q; simp [kroneckerMap_apply, mul_assoc]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem appendMap_apply (τ : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    appendMap τ X = X ⊗ₖ τ := rfl

/-- `‖X ↦ X ⊗ τ‖⋄ ≤ ‖τ‖₁`. -/
theorem diamondNorm_appendMap_le (τ : Matrix κ κ ℂ) :
    diamondNorm (appendMap τ : Matrix ι ι ℂ →ₗ[ℂ] Matrix (ι × κ) (ι × κ) ℂ) ≤ traceNorm τ := by
  apply diamondNorm_le
  intro a X hX
  let e : ((ι × κ) × Fin a) ≃ ((ι × Fin a) × κ) :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : amplify (appendMap τ) (Fin a) X = (X ⊗ₖ τ).submatrix e e := by
    ext ⟨⟨i, k⟩, b⟩ ⟨⟨j, l⟩, b'⟩
    rw [amplify_apply_block]
    show ((Matrix.of fun i j => X (i, b) (j, b')) ⊗ₖ τ) (i, k) (j, l) = _
    simp [e, kroneckerMap_apply, mul_comm]
  rw [h, traceNorm_submatrix_equiv]
  refine (traceNorm_kronecker_le_mul X τ).trans ?_
  have := traceNorm_nonneg τ
  nlinarith

/-- The diamond norm of a finite sum. -/
theorem diamondNorm_finsetSum_le {J : Type} (s : Finset J)
    (Φ : J → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm (∑ j ∈ s, Φ j) ≤ ∑ j ∈ s, diamondNorm (Φ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (diamondNorm_add_le _ _).trans (add_le_add le_rfl ih)

end Append

end NLQC.Core
