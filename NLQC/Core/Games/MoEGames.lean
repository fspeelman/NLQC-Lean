module

public import NLQC.Core.Games.BroadcastUncertainty

@[expose] public section

/-!
# Monogamy-of-entanglement games and the Tomamichel operator-norm lemma
-/

namespace NLQC.Core.MoE

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Block permutation matrices -/

section Block

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

/-- The block matrix with block `M_i` at block position `(i, τ i)`. -/
def blockPerm (M : ι → Matrix d d ℂ) (τ : Equiv.Perm ι) : Matrix (ι × d) (ι × d) ℂ :=
  of fun p q => if q.1 = τ p.1 then M p.1 p.2 q.2 else 0

/-- A block permutation matrix has operator norm at most the largest block norm. -/
theorem opNorm_blockPerm_le (M : ι → Matrix d d ℂ) (τ : Equiv.Perm ι) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i, opNorm (M i) ≤ c) : opNorm (blockPerm M τ) ≤ c := by
  change ‖toCLM (blockPerm M τ)‖ ≤ c
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  let slice (j : ι) : EuclideanSpace ℂ d := WithLp.toLp 2 (fun u => x (j, u))
  have he (i : ι) (b : d) : toCLM (blockPerm M τ) x (i, b) = toCLM (M i) (slice (τ i)) b := by
    simp [toCLM_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockPerm, slice,
      ite_mul]
  have hi : ∑ j, ‖slice j‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
  have ho : ‖toCLM (blockPerm M τ) x‖ ^ 2 = ∑ i, ‖toCLM (M i) (slice (τ i))‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, he]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp
  calc
    _ = ∑ i, ‖toCLM (M i) (slice (τ i))‖ ^ 2 := ho
    _ ≤ ∑ i, (c * ‖slice (τ i)‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr
        ((norm_toCLM_le _ _).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)))
    _ = (c * ‖x‖) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [Equiv.sum_comp τ (fun j => ‖slice j‖ ^ 2), hi]

end Block

/-! ### `lem:MoE-op-norm` -/

theorem opNorm_sum_le {κ m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (s : Finset κ) (A : κ → Matrix m n ℂ) : opNorm (∑ k ∈ s, A k) ≤ ∑ k ∈ s, opNorm (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(opNorm_eq_zero_iff _).mpr rfl]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (opNorm_add_le _ _).trans (add_le_add le_rfl ih)

section Latin

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

/-- **Tomamichel's operator-norm lemma** (`lem:MoE-op-norm`): for `R_i ≥ 0` and permutations
`π^k` such that `k ↦ π^k(i)` is injective for each `i`, if `‖√R_i √R_{π^k(i)}‖ ≤ c_k` for all
`i`, then `‖Σ_i R_i‖ ≤ Σ_k c_k`. -/
theorem opNorm_sum_le_of_latin (R : ι → Matrix d d ℂ) (hR : ∀ i, (R i).PosSemidef)
    (π : ι → Equiv.Perm ι) (hπ : ∀ i, Function.Injective fun k => π k i) (c : ι → ℝ)
    (hc : ∀ k i, opNorm (msqrt (R i) * msqrt (R (π k i))) ≤ c k) :
    opNorm (∑ i, R i) ≤ ∑ k, c k := by
  set S := fun i => msqrt (R i)
  have hS : ∀ i, (S i)ᴴ = S i := fun i => (msqrt_isHermitian (R i)).eq
  -- `Σ R_i = A A†` with `A = (S_i)_i` a block row
  set A : Matrix d (ι × d) ℂ := of fun a p => S p.1 a p.2
  have hAA : A * Aᴴ = ∑ i, R i := by
    rw [← Finset.sum_congr rfl fun i _ => msqrt_mul_self (hR i)]
    ext a a'
    simp only [A, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    have := congrFun (congrFun (hS i) b) a'
    rw [conjTranspose_apply] at this
    rw [this]
  -- `A† A = Σ_k blockPerm (S_i S_{π^k i}) (π^k)`
  have hAA' : Aᴴ * A = ∑ k, blockPerm (fun i => S i * S (π k i)) (π k) := by
    ext p q
    simp only [A, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.sum_apply, blockPerm]
    let e : ι ≃ ι := Equiv.ofBijective (fun k => π k p.1) (Finite.injective_iff_bijective.mp
      (hπ p.1))
    have hk : ∀ k, (q.1 = π k p.1) ↔ k = e.symm q.1 := fun k => by
      constructor
      · intro h; rw [Equiv.eq_symm_apply]; exact h.symm
      · intro h; rw [h]; exact (e.apply_symm_apply q.1).symm
    simp only [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hq : π (e.symm q.1) p.1 = q.1 := e.apply_symm_apply q.1
    rw [hq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun (congrFun (hS p.1) p.2) a
    rw [conjTranspose_apply] at this
    rw [this]
  have h1 : opNorm (∑ i, R i) = opNorm (Aᴴ * A) := by
    rw [← hAA, opNorm_adjoint_mul_self, ← opNorm_conjTranspose A, ← opNorm_adjoint_mul_self,
      conjTranspose_conjTranspose]
  rw [h1, hAA']
  refine (opNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact opNorm_blockPerm_le _ _ ((opNorm_nonneg _).trans (hc k k)) fun i => hc k i

end Latin

/-! ### Norm tools -/

section Norms

variable {m n k n' : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k] [Fintype n'] [DecidableEq n']

omit [DecidableEq m] in
/-- Every entry is bounded by the operator norm. -/
theorem norm_entry_le_opNorm (G : Matrix m n ℂ) (i : m) (j : n) : ‖G i j‖ ≤ opNorm G := by
  have h := norm_toCLM_le G (EuclideanSpace.single j 1)
  have h1 : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le (toCLM G (EuclideanSpace.single j 1)) i
  simpa [toCLM_apply, mulVec, dotProduct, Pi.single_apply] using this

/-- An effect `0 ≤ F ≤ 1` has `‖√F‖ ≤ 1`. -/
theorem opNorm_msqrt_le_one {F : Matrix m m ℂ} (hF : F.PosSemidef) (hF' : (1 - F).PosSemidef) :
    opNorm (msqrt F) ≤ 1 := by
  refine opNorm_le_of_conjTranspose_mul_self_le _ zero_le_one ?_
  rw [(msqrt_isHermitian F).eq, msqrt_mul_self hF, one_pow, one_smul]
  exact hF'

/-- Conjugating by isometries preserves the operator norm: `‖W G W'†‖ = ‖G‖`. -/
theorem opNorm_isometry_conj {W : Matrix m n ℂ} {W' : Matrix k n' ℂ} (hW : IsIsometry W)
    (hW' : IsIsometry W') (G : Matrix n n' ℂ) : opNorm (W * G * W'ᴴ) = opNorm G := by
  have h1 := hW.opNorm_le_one
  have h2 : opNorm W'ᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact hW'.opNorm_le_one
  have h3 : opNorm Wᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact h1
  refine le_antisymm ?_ ?_
  · refine (opNorm_mul_le _ _).trans ?_
    have := opNorm_mul_le W G
    nlinarith [opNorm_nonneg (W * G), opNorm_nonneg G, opNorm_nonneg W, opNorm_nonneg W'ᴴ]
  · have hG : G = Wᴴ * (W * G * W'ᴴ) * W' := by
      rw [show Wᴴ * (W * G * W'ᴴ) * W' = (Wᴴ * W) * G * (W'ᴴ * W') by
        simp only [Matrix.mul_assoc], show Wᴴ * W = 1 from hW, show W'ᴴ * W' = 1 from hW',
        Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hG]
    refine (opNorm_mul_le _ _).trans ?_
    have := opNorm_mul_le Wᴴ (W * G * W'ᴴ)
    nlinarith [opNorm_nonneg (Wᴴ * (W * G * W'ᴴ)), opNorm_nonneg (W * G * W'ᴴ),
      opNorm_nonneg Wᴴ, opNorm_nonneg W', hW'.opNorm_le_one]

end Norms

/-! ### Monogamy-of-entanglement games -/

section Games

/-- **`def:MoE-game`**: POVMs `{F^θ_x}_x` on Alice's space `A`, one for each `θ`. -/
structure MoEGame (A Θ X : Type) [Fintype A] [DecidableEq A] [Fintype X] where
  povm : Θ → FinitePOVM A X

/-- **`def:MoE-strategy`**: a state on `A ⊗ B ⊗ C` and POVMs `{P^θ_x}`, `{Q^θ_x}` for Bob and
Charlie. -/
structure MoEStrategy (A B C Θ X : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype X] where
  state : Matrix ((A × B) × C) ((A × B) × C) ℂ
  state_psd : state.PosSemidef
  state_trace : trace state = 1
  bob : Θ → FinitePOVM B X
  charlie : Θ → FinitePOVM C X

variable {A B C Θ X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [DecidableEq C] [Fintype Θ] [Fintype X]

/-- `Π^θ = Σ_x F^θ_x ⊗ P^θ_x ⊗ Q^θ_x`. -/
noncomputable def MoEStrategy.winOp (G : MoEGame A Θ X) (S : MoEStrategy A B C Θ X) (θ : Θ) :
    Matrix ((A × B) × C) ((A × B) × C) ℂ :=
  ∑ x, (G.povm θ).effect x ⊗ₖ (S.bob θ).effect x ⊗ₖ (S.charlie θ).effect x

/-- **`def:MoE-winning-probability`**, with `θ` uniform: `p_win = (1/|Θ|) Σ_θ Tr(Π^θ ρ)`. The
source writes the sum without the factor `1/|Θ|` in the definition and uses it in
`ex:MoE-not-sufficient`. -/
noncomputable def MoEStrategy.pwin (G : MoEGame A Θ X) (S : MoEStrategy A B C Θ X) : ℝ :=
  (∑ θ, (trace (S.winOp G θ * S.state)).re) / Fintype.card Θ

/-- `Re Tr(M ρ) ≤ ‖M‖` for a density matrix `ρ`. -/
theorem re_trace_mul_le_opNorm {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (trace (M * ρ)).re ≤ opNorm M := by
  have h := norm_frobInner_le_opNorm_mul_traceNorm ρ Mᴴ
  rw [frobInner_eq_trace, conjTranspose_conjTranspose, opNorm_conjTranspose,
    PosSemidef.traceNorm_eq_trace hρ, hρ1, Complex.one_re, mul_one] at h
  exact (Complex.re_le_norm _).trans h

/-- **The operator-norm bound**: `p_win ≤ ‖Σ_θ Π^θ‖ / |Θ|`. -/
theorem MoEStrategy.pwin_le_opNorm (G : MoEGame A Θ X) (S : MoEStrategy A B C Θ X) :
    S.pwin G ≤ opNorm (∑ θ, S.winOp G θ) / Fintype.card Θ := by
  unfold MoEStrategy.pwin
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := re_trace_mul_le_opNorm (∑ θ, S.winOp G θ) S.state_psd S.state_trace
  rwa [Finset.sum_mul, trace_sum, Complex.re_sum] at this

omit [Fintype Θ] in
theorem MoEStrategy.winOp_psd (G : MoEGame A Θ X) (S : MoEStrategy A B C Θ X) (θ : Θ) :
    (S.winOp G θ).PosSemidef :=
  posSemidef_sum _ fun x _ =>
    (((G.povm θ).positive x).kronecker ((S.bob θ).positive x)).kronecker
      ((S.charlie θ).positive x)

/-- **Tomamichel's bound on MoE games**: for permutations `π^k` of `Θ` with `k ↦ π^k(θ)`
injective, `p_win ≤ (1/|Θ|) Σ_k c_k` whenever `‖√Π^θ √Π^{π^k θ}‖ ≤ c_k` for all `θ`. -/
theorem MoEStrategy.pwin_le_latin [DecidableEq Θ] (G : MoEGame A Θ X)
    (S : MoEStrategy A B C Θ X) (π : Θ → Equiv.Perm Θ) (hπ : ∀ θ, Function.Injective fun k => π k θ)
    (c : Θ → ℝ)
    (hc : ∀ k θ, opNorm (msqrt (S.winOp G θ) * msqrt (S.winOp G (π k θ))) ≤ c k) :
    S.pwin G ≤ (∑ k, c k) / Fintype.card Θ :=
  (S.pwin_le_opNorm G).trans (div_le_div_of_nonneg_right
    (opNorm_sum_le_of_latin _ (S.winOp_psd G) π hπ c hc) (Nat.cast_nonneg _))

/-- Tomamichel's overlap `c(G) = max_{θ ≠ θ'} max_{x, x'} ‖√F^θ_x √F^{θ'}_{x'}‖`. -/
noncomputable def MoEGame.overlap (G : MoEGame A Θ X) : ℝ :=
  ⨆ p : {p : Θ × Θ // p.1 ≠ p.2}, ⨆ x : X, ⨆ x' : X,
    opNorm (msqrt ((G.povm p.1.1).effect x) * msqrt ((G.povm p.1.2).effect x'))

end Games

/-! ### The transpose trick -/

section Transpose

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The unnormalized maximally entangled vector `|Ω⟩ = Σ_i |i⟩|i⟩`. -/
def maxEnt : ι × ι → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- **The transpose trick**: `Tr_{A'}[(F ⊗ 1) |Ω⟩⟨Ω|] = Fᵀ`. For the normalized maximally
entangled state the right side is `Fᵀ / d`. -/
theorem ptraceA_transpose_trick (F : Matrix ι ι ℂ) :
    ptraceA ι ι ((F ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState maxEnt) = Fᵀ := by
  ext b b'
  simp [ptraceA_apply, Matrix.mul_apply, pureState_apply, maxEnt, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq,
    Finset.sum_ite_eq']

/-- Measuring `|ū⟩⟨ū|` on one half of `|Ω⟩` leaves `|u⟩⟨u|` on the other half. -/
theorem ptraceA_transpose_trick_pureState (u : ι → ℂ) :
    ptraceA ι ι ((pureState (star u) ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState maxEnt) =
      pureState u := by
  rw [ptraceA_transpose_trick, pureState, pureState, transpose_vecMulVec, star_star]

end Transpose

end NLQC.Core.MoE
