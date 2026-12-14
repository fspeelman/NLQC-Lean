module

public import NLQC.Core.Games.MoEGames
public import NLQC.Core.Games.QPVBounds
public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.QPVExamples

@[expose] public section

/-!
# Monogamy-of-entanglement games and `S_OBB`
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.Broadcast
  NLQC.Core.MoE
open scoped ComplexOrder Kronecker

/-- **`lem:MoE-op-norm`**: for `R_i ≥ 0` and permutations `π^k` with `k ↦ π^k(i)` injective,
`‖Σ_i R_i‖ ≤ Σ_k c_k` whenever `‖√R_i √R_{π^k(i)}‖ ≤ c_k` for all `i`. -/
theorem MoE_op_norm {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    (R : ι → Matrix d d ℂ) (hR : ∀ i, (R i).PosSemidef) (π : ι → Equiv.Perm ι)
    (hπ : ∀ i, Function.Injective fun k => π k i) (c : ι → ℝ)
    (hc : ∀ k i, opNorm (msqrt (R i) * msqrt (R (π k i))) ≤ c k) :
    opNorm (∑ i, R i) ≤ ∑ k, c k :=
  opNorm_sum_le_of_latin R hR π hπ c hc

/-! ### The game `G_O` -/

def moeU : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, 0], ![0, 1, 1], ![0, 1, -1]],
    ![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]]]

noncomputable def moeS : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, (√2)⁻¹, (√2)⁻¹], ![(√2)⁻¹, (√2)⁻¹, 1]]

/-- The bases of `eq:OBB84-MoE-game`: `{|0⟩, |1⟩, |2⟩}`, `{|0⟩, |1±2⟩}`, `{|0±1⟩, |2⟩}`. -/
noncomputable def moeVec (θ x : Fin 3) (i : Fin 3) : ℝ := moeS θ x * moeU θ x i

/-- The real overlaps `⟨u^θ_x | u^{θ'}_y⟩`. -/
noncomputable def moeOv (θ θ' x y : Fin 3) : ℝ := ∑ i, moeVec θ x i * moeVec θ' y i

theorem moeVec_complete (θ : Fin 3) (i j : Fin 3) :
    ∑ x, moeVec θ x i * moeVec θ x j = if i = j then 1 else 0 := by
  have ht := sqrt_two_inv_sq
  fin_cases θ <;> fin_cases i <;> fin_cases j <;>
    simp [moeVec, moeS, moeU, Fin.sum_univ_three] <;> ring_nf <;> rw [ht] <;> norm_num

theorem moeOv_self (θ x y : Fin 3) : moeOv θ θ x y = if x = y then 1 else 0 := by
  have ht := sqrt_two_inv_sq
  fin_cases θ <;> fin_cases x <;> fin_cases y <;>
    simp [moeOv, moeVec, moeS, moeU, Fin.sum_univ_three] <;> ring_nf <;> rw [ht] <;>
    norm_num

/-- **The MoE game `G_O`** of `ex:MoE-not-sufficient`. -/
noncomputable def gameO : MoEGame (Fin 3) (Fin 3) (Fin 3) :=
  ⟨fun θ => realPOVM (moeVec θ) (moeVec_complete θ)⟩

theorem pureState_rvec_mul_self {v : Fin 3 → ℝ} (hv : ∑ i, v i ^ 2 = 1) :
    pureState (rvec v) * pureState (rvec v) = pureState (rvec v) := by
  have h1 : star (rvec v) ⬝ᵥ rvec v = 1 := by rw [star_rvec_dot, hv, Complex.ofReal_one]
  rw [pureState, vecMulVec_mul_vecMulVec, h1, one_smul]

theorem msqrt_gameO (θ x : Fin 3) :
    msqrt ((gameO.povm θ).effect x) = (gameO.povm θ).effect x := by
  have hv : ∑ i, moeVec θ x i ^ 2 = 1 := by
    have := moeOv_self θ x x
    simpa [moeOv, sq] using this
  exact msqrt_eq_of_mul_self (posSemidef_vecMulVec_self_star _) (pureState_rvec_mul_self hv)

/-- **`c(G_O) = 1`** (`ex:MoE-not-sufficient`): `F^0_0 = F^1_0 = |0⟩⟨0|`. -/
theorem gameO_overlap : gameO.overlap = 1 := by
  have hbdd : ∀ {α : Type} [Finite α] (f : α → ℝ), BddAbove (Set.range f) :=
    fun f => (Set.finite_range f).bddAbove
  have hle : ∀ θ θ' x x', opNorm (msqrt ((gameO.povm θ).effect x) *
      msqrt ((gameO.povm θ').effect x')) ≤ 1 := by
    intro θ θ' x x'
    refine (opNorm_mul_le _ _).trans ?_
    have h1 := opNorm_msqrt_le_one ((gameO.povm θ).positive x) (one_sub_effect_psd _ x)
    have h2 := opNorm_msqrt_le_one ((gameO.povm θ').positive x') (one_sub_effect_psd _ x')
    nlinarith [opNorm_nonneg (msqrt ((gameO.povm θ).effect x)),
      opNorm_nonneg (msqrt ((gameO.povm θ').effect x'))]
  have : Nonempty {p : Fin 3 × Fin 3 // p.1 ≠ p.2} := ⟨⟨(0, 1), by decide⟩⟩
  refine le_antisymm (ciSup_le fun p => ciSup_le fun x => ciSup_le fun x' => hle _ _ _ _) ?_
  refine le_ciSup_of_le (hbdd _) ⟨(0, 1), by decide⟩ (le_ciSup_of_le (hbdd _) 0
    (le_ciSup_of_le (hbdd _) 0 ?_))
  rw [msqrt_gameO, msqrt_gameO]
  refine le_trans ?_ (norm_entry_le_opNorm _ 0 0)
  simp [gameO, realPOVM, moeVec, moeS, moeU, Matrix.mul_apply, pureState_apply, rvec,
    Fin.sum_univ_three]

/-! ### Bob and Charlie copying Alice's measurement -/

/-- `|u⟩|u⟩|u⟩` for `u = u^θ_x`. -/
noncomputable def cubeVec (θ x : Fin 3) : (Fin 3 × Fin 3) × Fin 3 → ℂ :=
  fun p => rvec (moeVec θ x) p.1.1 * rvec (moeVec θ x) p.1.2 * rvec (moeVec θ x) p.2

/-- The columns `|u^θ_x⟩^{⊗ 3}`. -/
noncomputable def cubeMat (θ : Fin 3) : Matrix ((Fin 3 × Fin 3) × Fin 3) (Fin 3) ℂ :=
  of fun p x => cubeVec θ x p

/-- Bob and Charlie measure as Alice; the state `|000⟩` (the bound below does not depend on
it). -/
noncomputable def copyStrategy : MoEStrategy (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 3) where
  state := pureState (cubeVec 0 0)
  state_psd := posSemidef_vecMulVec_self_star _
  state_trace := by
    rw [pureState, trace_vecMulVec, dotProduct_comm]
    simp [cubeVec, moeVec, moeS, moeU, rvec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three]
  bob := gameO.povm
  charlie := gameO.povm

theorem cube_sum (c : Fin 3 → ℝ) :
    ∑ i, ∑ j, ∑ k, c i * c j * c k = (∑ i, c i) ^ 3 := by
  simp only [Fin.sum_univ_three]; ring

theorem cubeMat_gram (θ θ' : Fin 3) :
    (cubeMat θ)ᴴ * cubeMat θ' = of fun x y => ((moeOv θ θ' x y ^ 3 : ℝ) : ℂ) := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, cubeMat, of_apply, cubeVec, rvec,
    Fintype.sum_prod_type, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [moeOv, ← cube_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem cubeMat_isometry (θ : Fin 3) : IsIsometry (cubeMat θ) := by
  unfold IsIsometry
  rw [cubeMat_gram]
  ext x y
  rw [of_apply, moeOv_self, Matrix.one_apply]
  split_ifs <;> norm_num

theorem copy_winOp (θ : Fin 3) :
    copyStrategy.winOp gameO θ = cubeMat θ * (cubeMat θ)ᴴ := by
  ext p q
  simp only [MoEStrategy.winOp, copyStrategy, gameO, realPOVM, Matrix.sum_apply,
    kroneckerMap_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply, cubeMat,
    of_apply, cubeVec, star_mul']
  exact Finset.sum_congr rfl fun x _ => by ring

theorem msqrt_copy_winOp (θ : Fin 3) :
    msqrt (copyStrategy.winOp gameO θ) = copyStrategy.winOp gameO θ := by
  rw [copy_winOp]
  refine msqrt_eq_of_mul_self (posSemidef_self_mul_conjTranspose _) ?_
  rw [show cubeMat θ * (cubeMat θ)ᴴ * (cubeMat θ * (cubeMat θ)ᴴ) =
      cubeMat θ * ((cubeMat θ)ᴴ * cubeMat θ) * (cubeMat θ)ᴴ by simp only [Matrix.mul_assoc],
    show (cubeMat θ)ᴴ * cubeMat θ = 1 from cubeMat_isometry θ, Matrix.mul_one]

theorem copy_norm (θ θ' : Fin 3) :
    opNorm (msqrt (copyStrategy.winOp gameO θ) * msqrt (copyStrategy.winOp gameO θ')) =
      opNorm ((cubeMat θ)ᴴ * cubeMat θ') := by
  rw [msqrt_copy_winOp, msqrt_copy_winOp, copy_winOp, copy_winOp,
    show cubeMat θ * (cubeMat θ)ᴴ * (cubeMat θ' * (cubeMat θ')ᴴ) =
      cubeMat θ * ((cubeMat θ)ᴴ * cubeMat θ') * (cubeMat θ')ᴴ by simp only [Matrix.mul_assoc]]
  exact opNorm_isometry_conj (cubeMat_isometry θ) (cubeMat_isometry θ') _

theorem copy_norm_le_one (θ θ' : Fin 3) :
    opNorm (msqrt (copyStrategy.winOp gameO θ) * msqrt (copyStrategy.winOp gameO θ')) ≤ 1 := by
  rw [copy_norm]
  refine (opNorm_mul_le _ _).trans ?_
  rw [opNorm_conjTranspose]
  have h1 := (cubeMat_isometry θ).opNorm_le_one
  have h2 := (cubeMat_isometry θ').opNorm_le_one
  nlinarith [opNorm_nonneg (cubeMat θ), opNorm_nonneg (cubeMat θ')]

/-- `‖Π⁰ Π^θ‖ = 1` for every `θ`: `M⁰` shares `|0⟩` with `M¹` and `|2⟩` with `M²`. -/
theorem copy_norm_zero (θ : Fin 3) :
    opNorm (msqrt (copyStrategy.winOp gameO 0) * msqrt (copyStrategy.winOp gameO θ)) = 1 := by
  refine le_antisymm (copy_norm_le_one 0 θ) ?_
  rw [copy_norm, cubeMat_gram]
  have ht := sqrt_two_inv_sq
  fin_cases θ
  · refine le_trans ?_ (norm_entry_le_opNorm _ 0 0)
    simp [moeOv, moeVec, moeS, moeU, Fin.sum_univ_three]
  · refine le_trans ?_ (norm_entry_le_opNorm _ 0 0)
    simp [moeOv, moeVec, moeS, moeU, Fin.sum_univ_three]
  · refine le_trans ?_ (norm_entry_le_opNorm _ 2 2)
    simp [moeOv, moeVec, moeS, moeU, Fin.sum_univ_three]

/-- **The bound of `ex:MoE-not-sufficient` is trivial**: with Bob and Charlie copying Alice's
measurements, `(1/3) Σ_k max_θ ‖√Π^θ √Π^{π^k θ}‖ = 1` for every family of permutations `π^k`
of `Θ = {0, 1, 2}`. -/
theorem copy_bound_eq_one (π : Fin 3 → Equiv.Perm (Fin 3)) :
    (∑ k, ⨆ θ, opNorm (msqrt (copyStrategy.winOp gameO θ) *
      msqrt (copyStrategy.winOp gameO (π k θ)))) / 3 = 1 := by
  have hk : ∀ k, ⨆ θ, opNorm (msqrt (copyStrategy.winOp gameO θ) *
      msqrt (copyStrategy.winOp gameO (π k θ))) = 1 := fun k =>
    le_antisymm (ciSup_le fun θ => copy_norm_le_one _ _)
      (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (copy_norm_zero (π k 0)).ge)
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **`‖Π¹ Π²‖ = 1` (claimed in `ex:MoE-not-sufficient`) is false**: `‖Π¹ Π²‖ ≤ 3/4`, from the
Frobenius norm of the `3 × 3` matrix of overlaps `⟨u¹_x|u²_y⟩³`. -/
theorem copy_norm_one_two :
    opNorm (msqrt (copyStrategy.winOp gameO 1) * msqrt (copyStrategy.winOp gameO 2)) ≤ 3 / 4 := by
  open scoped Matrix.Norms.Frobenius in
  rw [copy_norm, cubeMat_gram]
  refine (opNorm_le_frobNorm _).trans ?_
  have hsq : ‖(of fun x y => ((moeOv 1 2 x y ^ 3 : ℝ) : ℂ) : Matrix (Fin 3) (Fin 3) ℂ)‖ ^ 2 =
      (3 / 4) ^ 2 := by
    rw [frobNorm_sq]
    simp only [of_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    simp [moeOv, moeVec, moeS, moeU, Fin.sum_univ_three]
    ring_nf
    rw [show ((√2)⁻¹ : ℝ) ^ 6 = ((√2)⁻¹ ^ 2) ^ 3 by ring,
      show ((√2)⁻¹ : ℝ) ^ 12 = ((√2)⁻¹ ^ 2) ^ 6 by ring, sqrt_two_inv_sq]
    norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq.le

/-! ### The transpose trick -/

/-- **The transpose trick**: `Tr_{A'}[(F ⊗ 1) |Ω⟩⟨Ω|] = Fᵀ` with `|Ω⟩ = Σ_i |i⟩|i⟩`. -/
theorem transpose_trick {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    ptraceA ι ι ((F ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState maxEnt) = Fᵀ :=
  ptraceA_transpose_trick F

/-- **The referee measurement of the reduction**: `Ū|x⟩⟨x|Uᵀ = |ū⟩⟨ū|` with `u = U|x⟩` leaves
`U|x⟩⟨x|U†` on Bob's side. -/
theorem transpose_trick_correct {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (x : ι) :
    ptraceA ι ι ((pureState (star (U *ᵥ Pi.single x 1)) ⊗ₖ (1 : Matrix ι ι ℂ)) *
      pureState maxEnt) = pureState (U *ᵥ Pi.single x 1) :=
  ptraceA_transpose_trick_pureState _

/-- `(1/√2) [[1, 1], [i, -i]]`, a unitary that is not symmetric. -/
noncomputable def nonSymU : Matrix (Fin 2) (Fin 2) ℂ :=
  !![invSqrtTwo, invSqrtTwo; invSqrtTwo * Complex.I, -(invSqrtTwo * Complex.I)]

theorem nonSymU_isometry : IsIsometry nonSymU := by
  have h := invSqrtTwo_sq
  unfold IsIsometry
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nonSymU, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, conj_invSqrtTwo] <;>
    first
      | linear_combination (invSqrtTwo ^ 2) * Complex.I_sq
      | linear_combination (-(invSqrtTwo ^ 2)) * Complex.I_sq + 2 * h

/-- **The referee measurement `Uᵀ|x⟩⟨x|Ū` of the source leaves the wrong state**: for
`nonSymU` it leaves `|+⟩` instead of `U|0⟩ = |+i⟩`. -/
theorem not_transpose_trick_source :
    ptraceA (Fin 2) (Fin 2) ((pureState (nonSymUᵀ *ᵥ Pi.single 0 1) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) * pureState maxEnt) ≠
        pureState (nonSymU *ᵥ Pi.single 0 1) := by
  rw [transpose_trick]
  intro h
  have := congrFun (congrFun h 0) 1
  have h2 := invSqrtTwo_sq
  simp [nonSymU, pureState_apply, conj_invSqrtTwo] at this
  have h3 : invSqrtTwo * invSqrtTwo * (1 + Complex.I) = 0 := by linear_combination this
  rw [h2] at h3
  have h4 := congrArg Complex.re h3
  simp at h4

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
