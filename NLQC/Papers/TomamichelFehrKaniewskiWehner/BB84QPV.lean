module

public import NLQC.Papers.TomamichelFehrKaniewskiWehner.Parallel
public import NLQC.Core.Games.CloningPrepareMeasureValue

@[expose] public section

/-!
# Parallel BB84 position verification without pre-shared entanglement

A channel splits the incoming qubits before the basis string is known. Each
party then measures its own register using the announced bases. Both must
return the entire prepared string. The channel and the POVMs can act jointly
across rounds.
-/

namespace NLQC.Papers.TomamichelFehrKaniewskiWehner

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.BB84Game
  NLQC.Core.DecoderScore
open scoped Kronecker ComplexOrder

variable {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Success probability for independent, uniform basis and bit strings. -/
noncomputable def splitSuccess
    (W : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) : ℝ :=
  (∑ θ, (∑ x, (trace (((P θ).effect x ⊗ₖ (Q θ).effect x) *
    W (pureState (parallelBB84Vec θ x)))).re) / 2 ^ n) / 2 ^ n

/-- Measuring the reference of the normalized Choi state prepares the BB84
ensemble. The transpose in the Choi identity disappears because the vectors are real. -/
theorem splitSuccess_eq_choi
    (W : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) :
    splitSuccess W P Q =
      (∑ θ, effectScore (parallelBB84GuessOp θ (P θ) (Q θ)) (choiMatrix W)) / 2 ^ n := by
  unfold splitSuccess
  congr 1
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [parallelBB84GuessOp, guessOp, effectScore, Finset.sum_mul, trace_sum,
    Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (pureState (parallelBB84Vec θ x))ᵀ = pureState (parallelBB84Vec θ x) := by
    ext i j
    simp only [transpose_apply, pureState, vecMulVec_apply, parallelBB84Vec, prodVec,
      Pi.star_apply, star_prod, BoundedWorkspace.star_qubitBasis, mul_comm]
  rw [CloningGame.trace_kronecker_mul_choiMatrix, h, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
  push_cast
  rfl

/-- Every basis-independent splitting channel and pair of local decoders
succeeds with probability at most `cos²(π/8)^n`. -/
theorem splitSuccess_le
    {W : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ}
    (hW : IsChannel W)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) :
    splitSuccess W P Q ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  obtain ⟨_, F, hF, rfl⟩ := hW
  rw [splitSuccess_eq_choi, ← beta_eq_tfkw]
  exact parallelBB84Score_mean_le (posSemidef_choiMatrix_channelOf F)
    (trace_choiMatrix_channelOf_eq_one hF) P Q

/-- Copy the outcome of each Breidbart measurement to the two output registers. -/
noncomputable def splitBreidbart (n : ℕ) :
    Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) (Fin n → Fin 2) ℂ :=
  fun p q => if p.1 = p.2 then ∏ i, breidbartBasis (p.1 i) (q i) else 0

theorem isIsometry_splitBreidbart (n : ℕ) : IsIsometry (splitBreidbart n) := by
  have hb (a b : Fin 2) :
      ∑ x, (starRingEnd ℂ) (breidbartBasis x a) * breidbartBasis x b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun isIsometry_breidbartCopy (a, ())) (b, ())
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, breidbartCopy] using h
  unfold IsIsometry
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, splitBreidbart,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => (starRingEnd ℂ) (breidbartBasis x (a i)) * breidbartBasis x (b i))]
  simp only [hb, Matrix.one_apply]
  by_cases h : a = b
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Read out a computational basis string. -/
noncomputable def stringReadout (n : ℕ) :
    FinitePOVM (Fin n → Fin 2) (Fin n → Fin 2) :=
  rankOnePOVM (fun x => Pi.single x 1) (by
    ext i j
    simp [Matrix.sum_apply, pureState_apply, Pi.single_apply, Matrix.one_apply])

private theorem trace_readout (x : Fin n → Fin 2)
    (ρ : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2)) ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ) :
    trace (((stringReadout n).effect x ⊗ₖ (stringReadout n).effect x) * ρ) =
      ρ (x, x) (x, x) := by
  simp [trace, Matrix.mul_apply, stringReadout, rankOnePOVM, kroneckerMap_apply,
    Fintype.sum_prod_type, pureState_apply, Pi.single_apply]

private theorem re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem breidbart_probability (θ : Bool) (x : Fin 2) :
    ‖∑ q, breidbartBasis x q * qubitBasis θ x q‖ ^ 2 = beta := by
  have h := re_channelOf_breidbartGlobal θ x
  rw [channelOf_apply, BoundedWorkspace.bb84State, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec] at h
  simp only [ptraceB_apply, vecMulVec_apply, Pi.star_apply, re_mul_star_self,
    Fintype.sum_prod_type, Fintype.sum_unique] at h
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, breidbartGlobal, BoundedWorkspace.bb84Vec] using h

/-- The product Breidbart attack attains the upper bound, with no dependence
on the announced bases in either decoder. -/
theorem splitSuccess_attained (n : ℕ) :
    IsChannel (adConj (splitBreidbart n)) ∧
    splitSuccess (adConj (splitBreidbart n)) (fun _ => stringReadout n)
      (fun _ => stringReadout n) = (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  refine ⟨isChannel_adConj (isIsometry_splitBreidbart n), ?_⟩
  have h (θ : Fin n → Bool) (x : Fin n → Fin 2) :
      (adConj (splitBreidbart n) (pureState (parallelBB84Vec θ x)) (x, x) (x, x)).re =
        beta ^ n := by
    rw [adConj_apply, pureState, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
      vecMulVec_apply, Pi.star_apply, re_mul_star_self]
    simp only [mulVec, dotProduct, splitBreidbart, ↓reduceIte, parallelBB84Vec, prodVec,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i q => breidbartBasis (x i) q * qubitBasis (θ i) (x i) q),
      norm_prod, ← Finset.prod_pow]
    simp only [breidbart_probability]
    simp
  rw [← beta_eq_tfkw]
  simp only [splitSuccess, trace_readout, h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

end NLQC.Papers.TomamichelFehrKaniewskiWehner
