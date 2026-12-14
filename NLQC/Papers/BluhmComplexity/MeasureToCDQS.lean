module

public import NLQC.Core.CDQS.CDQS
public import NLQC.Core.Protocols.PredictionSecurity
public import NLQC.Papers.BluhmComplexity.CDQSProperties

@[expose] public section

/-!
# `f`-measure implies CDQS'
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

variable {X Y : Type}

/-- The Hadamard matrix: column `r` is `H|r⟩`. -/
noncomputable def hadMat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun z r => hadVec r z

theorem isIsometry_hadMat : IsIsometry hadMat := by
  have h := sqrt_two_inv_mul_self
  unfold IsIsometry
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadMat, hadVec, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * h

theorem hadMat_conj_single (r : Fin 2) :
    hadMat * Matrix.single r r 1 * hadMatᴴ = vecMulVec (hadVec r) (star (hadVec r)) := by
  ext i j
  fin_cases r <;> simp [hadMat, Matrix.mul_apply, Matrix.single_apply, vecMulVec_apply]

/-- **The CDQS' protocol of `lem:fmeasureTOcdqs`**. -/
@[reducible] noncomputable def measureCDQS (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    CDQS X Y (Fin 2) :=
  P.toCDQS.pre hadMat isIsometry_hadMat

theorem measureCDQS_resource (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    (measureCDQS P).resource = P.resource := rfl

theorem measureCDQS_secretState (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X)
    (y : Y) (r : Fin 2) :
    (measureCDQS P).secretState x y r =
      P.toCDQS.channel x y (vecMulVec (hadVec r) (star (hadVec r))) := by
  rw [CDQS.secretState, CDQS.channel_pre, LinearMap.comp_apply, adConj_apply,
    hadMat_conj_single]

/-! ### Partial traces and the ideal measurements -/

theorem traceNorm_ptraceA_le {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε]
    [DecidableEq ε]
    (Z : Matrix (κ × ε) (κ × ε) ℂ) : traceNorm (ptraceA κ ε Z) ≤ traceNorm Z := by
  have h : ptraceA κ ε Z =
      ptraceB ε κ (Z.submatrix (Equiv.prodComm ε κ) (Equiv.prodComm ε κ)) := by
    ext b b'; simp
  rw [h]
  exact (traceNorm_ptraceB_le _).trans (le_of_eq (traceNorm_submatrix_equiv _ _ _))

theorem traceDist_ptraceA_le {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε]
    [DecidableEq ε]
    (A B : Matrix (κ × ε) (κ × ε) ℂ) :
    traceDist (ptraceA κ ε A) (ptraceA κ ε B) ≤ traceDist A B := by
  unfold traceDist
  rw [← map_sub]
  linarith [traceNorm_ptraceA_le (A - B)]

theorem traceDist_ptraceB_le {κ ε : Type} [Fintype κ] [DecidableEq κ] [Fintype ε]
    [DecidableEq ε] (A B : Matrix (κ × ε) (κ × ε) ℂ) :
    traceDist (ptraceB κ ε A) (ptraceB κ ε B) ≤ traceDist A B := by
  unfold traceDist
  rw [← map_sub]
  linarith [traceNorm_ptraceB_le (A - B)]

theorem ptraceB_kronecker_unit (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ptraceB (Fin 2) Unit (Z ⊗ₖ (1 : Matrix Unit Unit ℂ)) = Z := by
  rw [ptraceB_kronecker, trace_one, Fintype.card_unit, Nat.cast_one, one_smul]

theorem traceNorm_kronecker_unit {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    traceNorm (Z ⊗ₖ (1 : Matrix Unit Unit ℂ)) = traceNorm Z := by
  rw [kronecker_one_unit', traceNorm_submatrix_equiv]

theorem measureIH_false_single (z : Fin 2) :
    ptraceB (Fin 2) (Fin 2) (measureIH Unit false
      (Matrix.single z z (1 : ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) = Matrix.single z z 1 := by
  rw [measureIH, LinearMap.comp_apply, ptraceB_kronecker_unit]
  ext i j
  simp only [ptraceB_apply, measureCopy_apply, Bool.false_eq_true, ↓reduceIte]
  fin_cases i <;> fin_cases j <;> fin_cases z <;>
    simp [qform, compVec, Matrix.single_apply, Matrix.mulVec, dotProduct]

theorem measureIH_true_had (r : Fin 2) :
    ptraceA (Fin 2) (Fin 2) (measureIH Unit true
      (vecMulVec (hadVec r) (star (hadVec r)) ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
      Matrix.single r r 1 := by
  have h := sqrt_two_inv_mul_self
  rw [measureIH, LinearMap.comp_apply, ptraceB_kronecker_unit]
  ext i j
  simp only [ptraceA_apply, measureCopy_apply, ↓reduceIte]
  fin_cases i <;> fin_cases j <;> fin_cases r <;>
    simp [qform, hadVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vecMulVec_apply] <;>
    first
    | linear_combination (2 * ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) + 1) * h
    | linear_combination (-(2 * ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) + 1)) * h
    | linear_combination (4 * ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) + 2) * h

theorem trace_vecMulVec_hadVec (r : Fin 2) :
    trace (vecMulVec (hadVec r) (star (hadVec r))) = 1 := by
  have h := sqrt_two_inv_mul_self
  rw [trace_vecMulVec]
  fin_cases r
  · simp [hadVec, dotProduct, h]
  · simp [hadVec, dotProduct, Fin.sum_univ_two, h]
    norm_num

theorem traceNorm_vecMulVec_hadVec (r : Fin 2) :
    traceNorm (vecMulVec (hadVec r) (star (hadVec r))) = 1 := by
  rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star _), trace_vecMulVec_hadVec,
    Complex.one_re]

theorem trace_ptraceA' {κ ε : Type} [Fintype κ] [Fintype ε] (Z : Matrix (κ × ε) (κ × ε) ℂ) :
    trace (ptraceA κ ε Z) = trace Z := by
  simp only [trace, diag, ptraceA_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

variable (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))

/-- **Correctness**: Bob's decoder reads `r` from the Hadamard measurement. -/
theorem measureCDQS_correct {f : X → Y → Bool} {δ : ℝ}
    (h : ImplementsControlled P f (measureIH Unit) δ) : (measureCDQS P).CorrectC f δ := by
  intro x y hf
  refine ⟨(channelOf (P.decB x y)).comp (reindexMap (Equiv.prodComm P.MA P.KB)),
    (isChannel_channelOf (P.decB_isometry x y)).comp (isChannel_reindexMap _), fun r => ?_⟩
  set Yin := vecMulVec (hadVec r) (star (hadVec r)) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  have hY : traceNorm Yin = 1 := by rw [traceNorm_kronecker_unit, traceNorm_vecMulVec_hadVec]
  have hmarg : ((channelOf (P.decB x y)).comp (reindexMap (Equiv.prodComm P.MA P.KB)))
      ((measureCDQS P).secretState x y r) = ptraceA (Fin 2) (Fin 2) (P.channel x y Yin) := by
    have e := congrArg (fun Φ => Φ Yin) (P.toCDQS_ptraceA_comp_channel x y)
    simp only [LinearMap.comp_apply] at e
    rw [e, ptraceB_kronecker_unit, measureCDQS_secretState]
    rfl
  have hdist : traceDist (Matrix.single r r 1) (ptraceA (Fin 2) (Fin 2) (P.channel x y Yin)) ≤
      δ := by
    rw [← measureIH_true_had r]
    refine (traceDist_ptraceA_le _ _).trans ?_
    refine (traceDist_apply_le_diamondError _ _ hY).trans ?_
    rw [diamondError_symm]
    have := h x y
    rwa [hf] at this
  have htr : trace (ptraceA (Fin 2) (Fin 2) (P.channel x y Yin)) = 1 := by
    rw [trace_ptraceA', (P.isChannel_channel x y).trace_eq, trace_kronecker, trace_one,
      trace_vecMulVec_hadVec]
    simp
  have h1 := one_sub_re_le_traceDist_single htr r
  rw [hmarg]
  linarith

/-- **Security**: when `f(x, y) = 0` Alice's decoder predicts the computational basis, so the
messages for `r = 0, 1` (inputs `H|r⟩`) are `√δ`-close to their average. -/
theorem measureCDQS_secure {f : X → Y → Bool} {δ : ℝ}
    (h : ImplementsControlled P f (measureIH Unit) δ) : (measureCDQS P).SecureC f (√δ) := by
  intro x y hf
  set ρ : Fin 2 → Matrix (P.MA × P.KB) (P.MA × P.KB) ℂ :=
    fun r => (measureCDQS P).secretState x y r
  have hρ := fun r => secretState_density (measureCDQS P) x y r
  set e : Fin 2 ≃ Fin 2 × Unit := (Equiv.prodPUnit (Fin 2)).symm
  set G := (P.firstStine x y).submatrix id e
  have hG : IsIsometry G := (P.isIsometry_firstStine x y).submatrix_equiv (Equiv.refl _) e
  -- Alice predicts the computational basis
  have hδ : ∀ z, 1 - δ ≤ (channelOf (P.decA x y) (channelOf G (Matrix.single z z 1)) z z).re := by
    intro z
    set Yz := Matrix.single z z (1 : ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)
    have hY : traceNorm Yz = 1 := by rw [traceNorm_kronecker_unit, traceNorm_single_self]
    have hGY : channelOf G (Matrix.single z z 1) = channelOf (P.firstStine x y) Yz := by
      rw [channelOf_submatrix_right, LinearMap.comp_apply]
      congr 1
      ext p q
      simp [Yz, e, Matrix.single_apply, kroneckerMap_apply]
    have hmarg : channelOf (P.decA x y) (channelOf G (Matrix.single z z 1)) =
        ptraceB (Fin 2) (Fin 2) (P.channel x y Yz) := by
      rw [hGY, ← LinearMap.comp_apply (channelOf (P.decA x y)), ← P.ptraceB_comp_channel]
      rfl
    have hdist : traceDist (Matrix.single z z 1) (ptraceB (Fin 2) (Fin 2) (P.channel x y Yz)) ≤
        δ := by
      rw [← measureIH_false_single z]
      refine (traceDist_ptraceB_le _ _).trans ?_
      refine (traceDist_apply_le_diamondError _ _ hY).trans ?_
      rw [diamondError_symm]
      have := h x y
      rwa [hf] at this
    have htr : trace (ptraceB (Fin 2) (Fin 2) (P.channel x y Yz)) = 1 := by
      rw [trace_ptraceB, (P.isChannel_channel x y).trace_eq, trace_kronecker, trace_one,
        trace_single_eq_same]
      simp
    have h1 := one_sub_re_le_traceDist_single htr z
    rw [hmarg]
    linarith
  have hcore := traceNorm_bob_hadamard_sub_le hG (P.decA_isometry x y) hδ
  -- Bob's states are the CDQS' messages
  have hswap : ∀ r, channelOf (G.submatrix (Equiv.prodComm _ _) id)
      (vecMulVec (hadVec r) (star (hadVec r))) =
        reindexMap (Equiv.prodComm P.KB P.MA).symm (ρ r) := by
    intro r
    have hG' : G.submatrix (Equiv.prodComm _ _) id = (P.toCDQS.stine x y).submatrix
        (Equiv.prodCongr (Equiv.prodComm P.KB P.MA) (Equiv.refl _)) id := by
      simp only [G]
      rw [ControlledNLQC.toCDQS_firstStine]
      rfl
    rw [hG', channelOf_submatrix_prodCongr, LinearMap.comp_apply]
    simp only [ρ, measureCDQS_secretState]
    rfl
  have hdiff : traceNorm (ρ 0 - ρ 1) ≤ 4 * √δ := by
    rw [hswap, hswap, ← map_sub, reindexMap_apply, traceNorm_submatrix_equiv] at hcore
    exact hcore
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  refine ⟨(1 / 2 : ℂ) • (ρ 0 + ρ 1), ((hρ 0).1.add (hρ 1).1).smul hhalf, ?_, ?_⟩
  · rw [trace_smul, trace_add, (hρ 0).2, (hρ 1).2]; norm_num
  · intro r
    unfold traceDist
    have e0 : (1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 0 = (-(1 / 2) : ℂ) • (ρ 0 - ρ 1) := by
      rw [smul_add, smul_sub]; module
    have e1 : (1 / 2 : ℂ) • (ρ 0 + ρ 1) - ρ 1 = (1 / 2 : ℂ) • (ρ 0 - ρ 1) := by
      rw [smul_add, smul_sub]; module
    fin_cases r
    · simp only [Fin.zero_eta]
      rw [e0, traceNorm_smul]
      simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      linarith
    · simp only [Fin.mk_one]
      rw [e1, traceNorm_smul]
      simp only [norm_div, norm_one, Complex.norm_ofNat]
      linarith

/-- **`lem:fmeasureTOcdqs`** (`f`-measure ⇒ CDQS'): an `f`-measure`(I, H)` protocol with diamond
error `δ` gives a CDQS' protocol for `f` (one-bit secret) with the same resource, correctness
error `δ` (success probability `≥ 1 - δ`) and security `√δ` (trace distance). -/
theorem measurement_to_cdqsPrime {f : X → Y → Bool} {δ : ℝ}
    (h : ImplementsControlled P f (measureIH Unit) δ) :
    (measureCDQS P).CorrectC f δ ∧ (measureCDQS P).SecureC f (√δ) :=
  ⟨measureCDQS_correct P h, measureCDQS_secure P h⟩

end NLQC.Papers.BluhmComplexity
