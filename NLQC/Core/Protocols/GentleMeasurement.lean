module

public import NLQC.Core.Games.DecoderScore
public import NLQC.Core.Channels.PureStateDistance

@[expose] public section

/-!
# The gentle measurement lemma

For a density matrix `ρ` and an effect `0 ≤ K ≤ 1` with `p = Tr(K² ρ) > 0`, the normalized
post-measurement state `K ρ K / p` satisfies `‖ρ - K ρ K / p‖₁ ≤ 2 √(1 - p)`
(`traceNorm_sub_gentle_le`; Winter's gentle measurement lemma with `K = √M`, as used in
Escolà-Farràs–Škorić–Speelman, arXiv:2606.25037v2, `lem:seq-gentle`).

**Proof.** Purify `ρ` by the vectorization `ψ = vec(√ρ)` on `H × H` (`ptraceB_vecMulVec_vecOf`) and
put `φ = vec(K √ρ)/√p`, a purification of `K ρ K / p`. Partial trace is trace-norm contractive
(`NLQC.traceNorm_ptraceB_le`) and for unit vectors
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ ≤ 2 √(1 - |⟨ψ, φ⟩|²)` (`traceNorm_sub_le_two_mul_sqrt`). Finally
`⟨ψ, φ⟩ = Tr(K ρ)/√p ≥ Tr(K² ρ)/√p = √p`, since `K - K² ≥ 0` for an effect.
-/

namespace NLQC.Core.Gentle

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The vectorization `vec(M)` on `H × H`. -/
def vecOf (M : Matrix H H ℂ) : H × H → ℂ := fun q => M q.1 q.2

omit [DecidableEq H] in
/-- `Tr_2 |vec M⟩⟨vec N| = M N†`. -/
theorem ptraceB_vecMulVec_vecOf (M N : Matrix H H ℂ) :
    ptraceB H H (vecMulVec (vecOf M) (star (vecOf N))) = M * Nᴴ := by
  ext i j
  simp [vecMulVec_apply, vecOf, Matrix.mul_apply, conjTranspose_apply]

omit [DecidableEq H] in
/-- `⟨vec M, vec N⟩ = Tr(M† N)`. -/
theorem star_vecOf_dotProduct (M N : Matrix H H ℂ) :
    star (vecOf M) ⬝ᵥ vecOf N = trace (Mᴴ * N) := by
  simp only [dotProduct, vecOf, Fintype.sum_prod_type, Pi.star_apply, trace, diag,
    Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

omit [DecidableEq H] in
/-- The trace of a positive semidefinite matrix is real. -/
theorem trace_eq_ofReal_re {A : Matrix H H ℂ} (hA : A.PosSemidef) :
    trace A = ((trace A).re : ℂ) := by
  have h := Complex.nonneg_iff.mp hA.trace_nonneg
  exact Complex.ext (by simp) (by simp [← h.2])

/-- **The gentle measurement lemma.** For a density matrix `ρ`, an effect `K` and
`p = Re Tr(K K ρ) > 0`: `‖ρ - p⁻¹ K ρ K‖₁ ≤ 2 √(1 - p)`. -/
theorem traceNorm_sub_gentle_le {ρ K : Matrix H H ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hK : IsEffect K) (hp : 0 < effectScore (K * K) ρ) :
    traceNorm (ρ - ((effectScore (K * K) ρ : ℝ)⁻¹ : ℂ) • (K * ρ * K)) ≤
      2 * Real.sqrt (1 - effectScore (K * K) ρ) := by
  set p := effectScore (K * K) ρ with hpdef
  set R := msqrt ρ
  have hRR : R * R = ρ := msqrt_mul_self hρ
  have hRh : Rᴴ = R := msqrt_psd.isHermitian.eq
  have hKh : Kᴴ = K := hK.1.isHermitian.eq
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  set c : ℂ := (((Real.sqrt p)⁻¹ : ℝ) : ℂ) with hc
  have hcc : star c * c = ((p⁻¹ : ℝ) : ℂ) := by
    rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hp.le]
  set ψ := vecOf R
  set φ := vecOf (c • (K * R))
  -- the two purifications
  have hψψ : ptraceB H H (vecMulVec ψ (star ψ)) = ρ := by
    rw [ptraceB_vecMulVec_vecOf, hRh, hRR]
  have hφφ : ptraceB H H (vecMulVec φ (star φ)) = ((p⁻¹ : ℝ) : ℂ) • (K * ρ * K) := by
    rw [ptraceB_vecMulVec_vecOf, conjTranspose_smul, conjTranspose_mul, hRh, hKh,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c, hcc, ← hRR]
    simp only [Matrix.mul_assoc]
  -- the real traces `Tr(K K ρ) = p` and `Tr(K ρ)`
  have hKK : (K * K).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self K
    rwa [hKh] at this
  have hKKpsd : (R * (K * K) * R).PosSemidef := by
    have := hKK.conjTranspose_mul_mul_same R
    rwa [hRh] at this
  have htrKK : trace (K * K * ρ) = (p : ℂ) := by
    have h1 : trace (K * K * ρ) = trace (R * (K * K) * R) := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [h1, trace_eq_ofReal_re hKKpsd, ← h1]
    rfl
  have hKpsd : (R * K * R).PosSemidef := by
    have := hK.1.conjTranspose_mul_mul_same R
    rwa [hRh] at this
  have htrK : trace (K * ρ) = ((trace (K * ρ)).re : ℂ) := by
    have h1 : trace (K * ρ) = trace (R * K * R) := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [h1]
    exact trace_eq_ofReal_re hKpsd
  have hKge : p ≤ (trace (K * ρ)).re := by
    have h := effectScore_nonneg hK.sub_mul_self hρ
    rw [effectScore, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
    rw [hpdef, effectScore]
    linarith
  -- unit vectors
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := by rw [star_vecOf_dotProduct, hRh, hRR, hρ1]
  have hφ1 : star φ ⬝ᵥ φ = 1 := by
    rw [star_vecOf_dotProduct, conjTranspose_smul, conjTranspose_mul, hRh, hKh,
      Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_smul, hcc]
    have : trace (R * K * (K * R)) = trace (K * K * ρ) := by
      rw [← hRR, show R * K * (K * R) = R * K * K * R by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show R * (R * K * K) = R * R * (K * K) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    rw [this, htrKK, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne']
    simp
  have hψφ : star ψ ⬝ᵥ φ = c * trace (K * ρ) := by
    rw [star_vecOf_dotProduct, hRh, Matrix.mul_smul, trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hRR]
  have hnorm : p ≤ ‖star ψ ⬝ᵥ φ‖ ^ 2 := by
    rw [hψφ, htrK, hc, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, inv_pow, Real.sq_sqrt hp.le]
    rw [le_inv_mul_iff₀ hp]
    nlinarith
  calc traceNorm (ρ - ((p : ℝ)⁻¹ : ℂ) • (K * ρ * K))
      = traceNorm (ptraceB H H (vecMulVec ψ (star ψ) - vecMulVec φ (star φ))) := by
        rw [map_sub, hψψ, hφφ]
        push_cast
        rfl
    _ ≤ traceNorm (vecMulVec ψ (star ψ) - vecMulVec φ (star φ)) := traceNorm_ptraceB_le _
    _ ≤ 2 * Real.sqrt (1 - ‖star ψ ⬝ᵥ φ‖ ^ 2) := traceNorm_sub_le_two_mul_sqrt hψ1 hφ1
    _ ≤ 2 * Real.sqrt (1 - p) := by gcongr

end NLQC.Core.Gentle
