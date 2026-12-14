module

public import NLQC.Core.Channels.Uhlmann
public import NLQC.Core.Models.ChoiMetrics

@[expose] public section

/-!
# The diamond norm is at most the dimension times the Choi trace norm

`diamondNorm_le_card_mul_traceNorm_choiMatrix`: `‖Δ‖⋄ ≤ d ‖J(Δ)‖₁` for every linear map
`Δ : M_d → M_k`, with `J(Δ) = (Δ ⊗ id)(Φ)` the normalized Choi matrix
(`NLQC.choiMatrix`). Hence `diamondError_le_card_mul_traceDist_choiMatrix`:
`diamondError Φ Ψ ≤ d · D(J(Φ), J(Ψ))`.

Proof: a rank-one test `u v†` is `(1 ⊗ U) Ω Ω† (1 ⊗ V)†` with `‖U‖_op ≤ ‖u‖`
(`amplify_vecMulVec`), and every test `X` is `Σ_c r_c s_c†` with `Σ_c ‖r_c‖ ‖s_c‖ ≤ ‖X‖₁`
(`exists_rankOne_decomposition`, from the polar decomposition).
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius Kronecker

/-! ### Rank-one decompositions of bounded trace norm -/

section Decomposition

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Every square matrix is `R S†` with `‖R‖ ‖S‖ ≤ ‖X‖₁` (Frobenius norms). -/
theorem exists_factor_frob_le (X : Matrix n n ℂ) :
    ∃ R S : Matrix n n ℂ, X = R * Sᴴ ∧ ‖R‖ * ‖S‖ ≤ traceNorm X := by
  set P := X * Xᴴ
  have hP : P.PosSemidef := posSemidef_self_mul_conjTranspose X
  obtain ⟨hX, hVV⟩ := polar_facts X
  obtain ⟨V, hVdef⟩ : ∃ V, V = pinvSqrt (X * Xᴴ) * X := ⟨_, rfl⟩
  rw [← hVdef] at hX hVV
  have hV : opNorm V ≤ 1 := opNorm_le_one_of_psd (by rw [hVV]; exact one_sub_supp_psd hP)
  set R := msqrt (msqrt P)
  have hR : R.PosSemidef := msqrt_psd
  have hRR : R * R = msqrt P := msqrt_mul_self msqrt_psd
  have hRh : Rᴴ = R := hR.isHermitian.eq
  refine ⟨R, Vᴴ * R, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, hRh, ← Matrix.mul_assoc, hRR]
    exact hX
  · have hS : ‖Vᴴ * R‖ ≤ ‖R‖ := by
      refine (frobNorm_mul_le _ _).trans ?_
      rw [opNorm_conjTranspose]
      have := norm_nonneg R
      nlinarith
    have hR2 : ‖R‖ ^ 2 = (trace (msqrt P)).re := by
      have h := frobInner_self_eq_norm_sq R
      rw [frobInner_eq_trace, hRh, hRR] at h
      rw [h, Complex.ofReal_re]
    have htr : (trace (msqrt P)).re ≤ traceNorm X := by
      have e : msqrt P = X * Vᴴ := by
        conv_rhs => rw [hX]
        rw [Matrix.mul_assoc, hVV, msqrt_mul_supp hP]
      have h := norm_frobInner_le_opNorm_mul_traceNorm X V
      rw [frobInner_eq_trace, trace_mul_comm, ← e] at h
      have := traceNorm_nonneg X
      calc (trace (msqrt P)).re ≤ ‖trace (msqrt P)‖ := Complex.re_le_norm _
        _ ≤ opNorm V * traceNorm X := h
        _ ≤ traceNorm X := by nlinarith
    calc ‖R‖ * ‖Vᴴ * R‖ ≤ ‖R‖ * ‖R‖ := mul_le_mul_of_nonneg_left hS (norm_nonneg _)
      _ = ‖R‖ ^ 2 := by ring
      _ ≤ traceNorm X := by rw [hR2]; exact htr

end Decomposition

/-! ### The Choi bound -/

section Choi

variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]
  [DecidableEq α]

/-- The coefficient matrix `U(a, i) = u(i, a)` of a vector on `ι × α`. -/
def coefMat (u : ι × α → ℂ) : Matrix α ι ℂ := Matrix.of fun a i => u (i, a)

/-- **A rank-one test through the Choi matrix**: `(Δ ⊗ id)(u v†) = d (1 ⊗ U) J (1 ⊗ V)†`. -/
theorem amplify_vecMulVec [Nonempty ι] (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (u v : ι × α → ℂ) :
    amplify Δ α (vecMulVec u (star v)) = (Fintype.card ι : ℂ) •
      (((1 : Matrix κ κ ℂ) ⊗ₖ coefMat u) * choiMatrix Δ * ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat v)ᴴ) := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ‹_›
    exact_mod_cast this.ne'
  ext ⟨k, a⟩ ⟨l, b⟩
  simp only [amplify_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, coefMat, Matrix.of_apply,
    choiMatrix_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

omit [DecidableEq ι] [DecidableEq α] in
theorem frobNorm_coefMat (u : ι × α → ℂ) : ‖coefMat u‖ ^ 2 = ∑ p, ‖u p‖ ^ 2 := by
  rw [frobNorm_sq, Finset.sum_comm, Fintype.sum_prod_type]
  rfl

theorem traceNorm_amplify_vecMulVec_le [Nonempty ι] (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (u v : ι × α → ℂ) :
    traceNorm (amplify Δ α (vecMulVec u (star v))) ≤
      Fintype.card ι * (‖coefMat u‖ * ‖coefMat v‖) * traceNorm (choiMatrix Δ) := by
  rw [amplify_vecMulVec, traceNorm_smul, Complex.norm_natCast]
  have h := traceNorm_mul_mul_le ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat u) (choiMatrix Δ)
    ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat v)ᴴ
  rw [opNorm_conjTranspose] at h
  have hu : opNorm ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat u) ≤ ‖coefMat u‖ :=
    (opNorm_one_kronecker_le _).trans (opNorm_le_frobNorm _)
  have hv : opNorm ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat v) ≤ ‖coefMat v‖ :=
    (opNorm_one_kronecker_le _).trans (opNorm_le_frobNorm _)
  have h0 := traceNorm_nonneg (choiMatrix Δ)
  have h1 := opNorm_nonneg ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat u)
  have h2 := opNorm_nonneg ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat v)
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (Fintype.card ι : ℝ) * traceNorm (((1 : Matrix κ κ ℂ) ⊗ₖ coefMat u) * choiMatrix Δ *
        ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat v)ᴴ)
      ≤ Fintype.card ι * (opNorm ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat u) * traceNorm (choiMatrix Δ) *
        opNorm ((1 : Matrix κ κ ℂ) ⊗ₖ coefMat v)) := mul_le_mul_of_nonneg_left h hc
    _ ≤ Fintype.card ι * (‖coefMat u‖ * traceNorm (choiMatrix Δ) * ‖coefMat v‖) := by
        gcongr
    _ = _ := by ring

/-- **Diamond norm ≤ dimension × Choi trace norm.** -/
theorem diamondNorm_le_card_mul_traceNorm_choiMatrix [Nonempty ι]
    (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm Δ ≤ Fintype.card ι * traceNorm (choiMatrix Δ) := by
  apply diamondNorm_le
  intro a X hX
  obtain ⟨R, S, hRS, hle⟩ := exists_factor_frob_le X
  have hsum : X = ∑ c, vecMulVec (fun p => R p c) (star fun p => S p c) := by
    rw [hRS]
    ext p q
    simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]
  rw [hsum, map_sum]
  refine (traceNorm_sum_le _ _).trans ?_
  have hterm := fun c => traceNorm_amplify_vecMulVec_le Δ (α := Fin a) (fun p => R p c)
    (fun p => S p c)
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hcs : ∑ c, ‖coefMat (α := Fin a) (fun p => R p c)‖ *
      ‖coefMat (α := Fin a) (fun p => S p c)‖ ≤ ‖R‖ * ‖S‖ := by
    have hR : ∀ c, ‖coefMat (α := Fin a) (fun p => R p c)‖ = √(∑ p, ‖R p c‖ ^ 2) := fun c => by
      rw [← frobNorm_coefMat, Real.sqrt_sq (norm_nonneg _)]
    have hS : ∀ c, ‖coefMat (α := Fin a) (fun p => S p c)‖ = √(∑ p, ‖S p c‖ ^ 2) := fun c => by
      rw [← frobNorm_coefMat, Real.sqrt_sq (norm_nonneg _)]
    have hR' : ‖R‖ = √(∑ c, ∑ p, ‖R p c‖ ^ 2) := by
      rw [Finset.sum_comm, ← frobNorm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hS' : ‖S‖ = √(∑ c, ∑ p, ‖S p c‖ ^ 2) := by
      rw [Finset.sum_comm, ← frobNorm_sq, Real.sqrt_sq (norm_nonneg _)]
    simp only [hR, hS, hR', hS']
    exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h0 := traceNorm_nonneg (choiMatrix Δ)
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc (Fintype.card ι : ℝ) * (∑ c, ‖coefMat (α := Fin a) (fun p => R p c)‖ *
        ‖coefMat (α := Fin a) (fun p => S p c)‖) * traceNorm (choiMatrix Δ)
      ≤ Fintype.card ι * traceNorm X * traceNorm (choiMatrix Δ) := by
        gcongr; exact hcs.trans hle
    _ ≤ Fintype.card ι * 1 * traceNorm (choiMatrix Δ) := by gcongr
    _ = _ := by ring

/-- **Diamond error ≤ dimension × Choi trace distance.** -/
theorem diamondError_le_card_mul_choi [Nonempty ι] (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondError Φ Ψ ≤ Fintype.card ι * (traceNorm (choiMatrix Φ - choiMatrix Ψ) / 2) := by
  unfold diamondError
  have h := diamondNorm_le_card_mul_traceNorm_choiMatrix (Φ - Ψ)
  rw [choiMatrix_sub] at h
  linarith

end Choi

end NLQC.Core
