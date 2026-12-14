module

public import NLQC.Core.Games.ConstrainedExtendedGame
public import NLQC.Core.Games.BB84MoEGame
public import NLQC.Core.Games.ParallelCloningGame
public import NLQC.Core.Protocols.PureFidelity

@[expose] public section

namespace NLQC.Core.MoE

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder

section Schur

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

/-- **The Schur test for sums of positive operators**: if `‖√R_i √R_j‖ ≤ N i j` and
`Σ_i (Σ_j N i j u_j)² ≤ c² Σ_i u_i²` for all `u ≥ 0`, then `‖Σ_i R_i‖ ≤ c`. -/
theorem opNorm_sum_le_of_schur (R : ι → Matrix d d ℂ) (hR : ∀ i, (R i).PosSemidef)
    (N : ι → ι → ℝ) (hN : ∀ i j, opNorm (msqrt (R i) * msqrt (R j)) ≤ N i j) {c : ℝ}
    (hc : 0 ≤ c)
    (hNc : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → ∑ i, (∑ j, N i j * u j) ^ 2 ≤ c ^ 2 * ∑ i, u i ^ 2) :
    opNorm (∑ i, R i) ≤ c := by
  set S := fun i => msqrt (R i)
  have hS : ∀ i, (S i)ᴴ = S i := fun i => (msqrt_isHermitian (R i)).eq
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
  have hAA' : ∀ p q, (Aᴴ * A) p q = (S p.1 * S q.1) p.2 q.2 := fun p q => by
    simp only [A, Matrix.mul_apply, conjTranspose_apply, of_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun (congrFun (hS p.1) p.2) a
    rw [conjTranspose_apply] at this
    rw [this]
  have h1 : opNorm (∑ i, R i) = opNorm (Aᴴ * A) := by
    rw [← hAA, opNorm_adjoint_mul_self, ← opNorm_conjTranspose A, ← opNorm_adjoint_mul_self,
      conjTranspose_conjTranspose]
  rw [h1]
  change ‖toCLM (Aᴴ * A)‖ ≤ c
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  let slice (j : ι) : EuclideanSpace ℂ d := WithLp.toLp 2 (fun u => x (j, u))
  have he (i : ι) (b : d) : toCLM (Aᴴ * A) x (i, b) =
      (∑ j, toCLM (S i * S j) (slice j)) b := by
    simp only [toCLM_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hAA', slice]
    simp [Matrix.mulVec, dotProduct]
  have hi : ∑ j, ‖slice j‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
  have ho : ‖toCLM (Aᴴ * A) x‖ ^ 2 = ∑ i, ‖∑ j, toCLM (S i * S j) (slice j)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, he]
  have hb : ∀ i, ‖∑ j, toCLM (S i * S j) (slice j)‖ ≤ ∑ j, N i j * ‖slice j‖ := fun i =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      (norm_toCLM_le _ _).trans (mul_le_mul_of_nonneg_right (hN i j) (norm_nonneg _)))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp
  calc
    _ = ∑ i, ‖∑ j, toCLM (S i * S j) (slice j)‖ ^ 2 := ho
    _ ≤ ∑ i, (∑ j, N i j * ‖slice j‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
    _ ≤ c ^ 2 * ∑ j, ‖slice j‖ ^ 2 := hNc _ fun j => norm_nonneg _
    _ = (c * ‖x‖) ^ 2 := by rw [hi, mul_pow]

end Schur

end NLQC.Core.MoE

namespace NLQC.Core.CloningGame

/-- `Σ_{k ∈ {0,1}^m} y^{|k|} = (1 + y)^m`. -/
theorem sum_pow_card_filter_eq {m : ℕ} (y : ℝ) :
    ∑ k : Fin m → Bool, y ^ (Finset.univ.filter fun i => k i = true).card = (1 + y) ^ m := by
  have h : ∀ k : Fin m → Bool, y ^ (Finset.univ.filter fun i => k i = true).card =
      ∏ i, (if k i = true then y else 1) := fun k => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp only [h]
  rw [← Fintype.prod_sum (fun _ (b : Bool) => if b = true then y else 1)]
  simp [add_comm]

end NLQC.Core.CloningGame

/-!
# The `m`-local guessing game
-/

namespace NLQC.Core.LocalGuess

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game
open scoped ComplexOrder Kronecker

/-! ### Operator norms and the Loewner order -/

section Norm

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A Hermitian matrix lies below its operator norm**: `‖M‖ ≤ c ⇒ M ≤ c · 1`. -/
theorem posSemidef_smul_one_sub_of_opNorm_le {M : Matrix n n ℂ} (hM : M.IsHermitian) {c : ℝ}
    (h : opNorm M ≤ c) : ((c : ℂ) • (1 : Matrix n n ℂ) - M).PosSemidef := by
  have hc : ((c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_smul]
  have hH := hc.sub hM
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun w => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hH.im_star_dotProduct_mulVec_self w).symm⟩
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 w
  have hx : ‖x‖ ^ 2 = (star w ⬝ᵥ w).re := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hin : inner ℂ x (toCLM M x) = star w ⬝ᵥ (M *ᵥ w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have h1 : (inner ℂ x (toCLM M x)).re ≤ ‖x‖ * ‖toCLM M x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
  have h2 : ‖toCLM M x‖ ≤ opNorm M * ‖x‖ := norm_toCLM_le M x
  have h3 : ‖x‖ * ‖toCLM M x‖ ≤ c * ‖x‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg (toCLM M x), opNorm_nonneg M]
  rw [hin] at h1
  rw [sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec, dotProduct_smul,
    Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hx] at h3
  linarith

omit [DecidableEq n] in
theorem posSemidef_of_projection {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = P) :
    P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [hP, hPP] at h

theorem isEffect_of_projection {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = P) :
    IsEffect P := by
  refine ⟨posSemidef_of_projection hP hPP, posSemidef_of_projection ?_ ?_⟩
  · rw [conjTranspose_sub, conjTranspose_one, hP]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    abel

theorem opNorm_projection_le_one {P : Matrix n n ℂ} (hP : Pᴴ = P) (hPP : P * P = P) :
    opNorm P ≤ 1 :=
  CloningGame.opNorm_le_of_gram_eq_smul_projection zero_le_one (isEffect_of_projection hP hPP)
    (by rw [hP, hPP]; simp)

/-- **Two projectors**: `‖P Q‖ ≤ c ⇒ P + Q ≤ (1 + c) · 1`. -/
theorem posSemidef_smul_one_sub_add_of_projections {P Q : Matrix n n ℂ} (hP : Pᴴ = P)
    (hPP : P * P = P) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) {c : ℝ} (hc : 0 ≤ c)
    (hPQ : opNorm (P * Q) ≤ c) :
    ((((1 + c : ℝ)) : ℂ) • (1 : Matrix n n ℂ) - (P + Q)).PosSemidef := by
  have hPs := posSemidef_of_projection hP hPP
  have hQs := posSemidef_of_projection hQ hQQ
  have hsqP := msqrt_eq_self_of_idempotent hPs hPP
  have hsqQ := msqrt_eq_self_of_idempotent hQs hQQ
  set R : Bool → Matrix n n ℂ := fun b => if b then P else Q
  have hR : ∀ b, (R b).PosSemidef := fun b => by cases b <;> simpa [R]
  have hQP : opNorm (Q * P) ≤ c := by
    rw [← opNorm_conjTranspose, conjTranspose_mul, hP, hQ]
    exact hPQ
  have hnorm := MoE.opNorm_sum_le_of_schur R hR (fun b b' => if b = b' then 1 else c)
    (fun b b' => by
      cases b <;> cases b' <;> simp only [R, hsqP, hsqQ, ite_true, ite_false, hQQ, hPP,
        Bool.false_eq_true, reduceCtorEq]
      · exact opNorm_projection_le_one hQ hQQ
      · exact hQP
      · exact hPQ
      · exact opNorm_projection_le_one hP hPP)
    (c := 1 + c) (by linarith) fun u _ => by
      simp only [Fintype.sum_bool, ite_true, Bool.true_eq_false, ite_false, Bool.false_eq_true,
        one_mul]
      nlinarith [sq_nonneg (u true - u false), mul_nonneg hc (sq_nonneg (u true - u false))]
  have hsum : ∑ b, R b = P + Q := by simp [R]
  rw [hsum] at hnorm
  exact posSemidef_smul_one_sub_of_opNorm_le (hPs.isHermitian.add hQs.isHermitian) hnorm

end Norm

/-! ### The referee's effects -/

section Referee

variable {m : ℕ}

/-- **The referee's effect** `V^z_v = ⊗_i |v_i^{z_i}⟩⟨v_i^{z_i}|` (basis `z_i` on qubit `i`). -/
noncomputable def refEff (z : Fin m → Bool) (v : Fin m → Fin 2) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  NLQC.Math.piKron fun i => bb84Effect (z i) (v i)

/-- **The mask** of the rounds tested on input `x`: `a_i` where `z_i = x`, `0` elsewhere. -/
def mask (z : Fin m → Bool) (x : Bool) (a : Fin m → Fin 2) : Fin m → Fin 2 :=
  fun i => if z i = x then a i else 0

/-- The referee's effect coarse-grained to the tested rounds. -/
noncomputable def maskEff (z : Fin m → Bool) (x : Bool) (u : Fin m → Fin 2) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  ∑ v ∈ Finset.univ.filter (fun v => mask z x v = u), refEff z v

/-- The site factor of `maskEff`. -/
noncomputable def maskSite (zi x : Bool) (ui : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if zi = x then bb84Effect zi ui else if ui = 0 then 1 else 0

theorem sum_bb84Effect_filter (zi x : Bool) (ui : Fin 2) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin 2 => (if zi = x then b else 0) = ui),
      bb84Effect zi b = maskSite zi x ui := by
  unfold maskSite
  split_ifs with h1 h2
  · simp only [Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton]
  · subst h2
    simp only [bb84Effect, Finset.filter_true_of_mem fun b _ => trivial]
    exact pureState_qubitBasis_sum zi
  · have : Finset.univ.filter (fun _ : Fin 2 => (0 : Fin 2) = ui) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h2 h.symm
    rw [this, Finset.sum_empty]

/-- **The coarse-grained effect is a product**: `maskEff z x u = ⊗_i maskSite`. -/
theorem maskEff_eq_piKron (z : Fin m → Bool) (x : Bool) (u : Fin m → Fin 2) :
    maskEff z x u = NLQC.Math.piKron fun i => maskSite (z i) x (u i) := by
  have hf : Finset.univ.filter (fun v => mask z x v = u) =
      Fintype.piFinset fun i =>
        Finset.univ.filter (fun b : Fin 2 => (if z i = x then b else 0) = u i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, mask,
      funext_iff]
  ext r r'
  rw [maskEff, hf, Matrix.sum_apply]
  simp only [refEff, NLQC.Math.piKron_apply]
  have hs : ∀ i, maskSite (z i) x (u i) (r i) (r' i) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin 2 => (if z i = x then b else 0) = u i),
        bb84Effect (z i) b (r i) (r' i) := fun i => by
    rw [← sum_bb84Effect_filter, Matrix.sum_apply]
  simp only [hs]
  exact (Finset.prod_univ_sum (κ := fun _ => Fin 2)
    (fun i => Finset.univ.filter (fun b : Fin 2 => (if z i = x then b else 0) = u i))
    (fun i b => bb84Effect (z i) b (r i) (r' i))).symm

theorem bb84Effect_isHermitian (θ : Bool) (x : Fin 2) : (bb84Effect θ x)ᴴ = bb84Effect θ x :=
  (isEffect_bb84Effect θ x).1.isHermitian.eq

theorem bb84Effect_mul_self (θ : Bool) (x : Fin 2) :
    bb84Effect θ x * bb84Effect θ x = bb84Effect θ x := by
  simp only [bb84Effect, pureState, vecMulVec_mul_vecMulVec,
    star_qubitBasis_dotProduct_self, one_smul]

/-- `H|w⟩⟨w|H · |u⟩⟨u| · H|w⟩⟨w|H = ½ H|w⟩⟨w|H`. -/
theorem bb84Effect_sandwich (u w : Fin 2) :
    bb84Effect true w * bb84Effect false u * bb84Effect true w =
      (1 / 2 : ℂ) • bb84Effect true w := by
  have h := norm_star_compVec_dotProduct_hadVec u w
  set a := qubitBasis true w
  set b := qubitBasis false u
  have hab : (star a ⬝ᵥ b) * (star b ⬝ᵥ a) = 1 / 2 := by
    rw [show star a ⬝ᵥ b = star (star b ⬝ᵥ a) by
      simp [dotProduct, Fin.sum_univ_two, mul_comm]]
    rw [Complex.star_def, Complex.conj_mul', h, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [bb84Effect, pureState, vecMulVec_mul_vecMulVec, smul_dotProduct, smul_eq_mul]
  rw [hab, vecMulVec_smul]

theorem maskSite_isHermitian (zi x : Bool) (ui : Fin 2) :
    (maskSite zi x ui)ᴴ = maskSite zi x ui := by
  unfold maskSite
  split_ifs
  · exact bb84Effect_isHermitian _ _
  · exact conjTranspose_one
  · exact conjTranspose_zero

theorem maskSite_mul_self (zi x : Bool) (ui : Fin 2) :
    maskSite zi x ui * maskSite zi x ui = maskSite zi x ui := by
  unfold maskSite
  split_ifs
  · exact bb84Effect_mul_self _ _
  · exact Matrix.one_mul 1
  · exact Matrix.zero_mul 0

theorem piKron_isHermitian {M : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ i, (M i)ᴴ = M i) :
    (NLQC.Math.piKron M)ᴴ = NLQC.Math.piKron M := by
  rw [NLQC.Math.conjTranspose_piKron]
  simp only [h]

theorem piKron_mul_self {M : Fin m → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ i, M i * M i = M i) :
    NLQC.Math.piKron M * NLQC.Math.piKron M = NLQC.Math.piKron M := by
  rw [NLQC.Math.piKron_mul]
  simp only [h]

theorem posSemidef_piKron_bb84 (z : Fin m → Bool) (v : Fin m → Fin 2) :
    (refEff z v).PosSemidef :=
  posSemidef_of_projection (piKron_isHermitian fun _ => bb84Effect_isHermitian _ _)
    (piKron_mul_self fun _ => bb84Effect_mul_self _ _)

/-- The complementary string `z̄`. -/
def compl (z : Fin m → Bool) : Fin m → Bool := fun i => !z i

/-- The number of rounds tested on input `false`. -/
def tested (z : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => z i = false).card

/-- **The overlap of paired tests**: for `(z, 0)` and `(z̄, 1)` (the same tested rounds, in the
two bases), `‖V V'‖ ≤ 2^{-t/2}`, `t` the number of tested rounds. -/
theorem opNorm_maskEff_mul_le (z : Fin m → Bool) (u w : Fin m → Fin 2) :
    opNorm (maskEff z false u * maskEff (compl z) true w) ≤ (Real.sqrt 2)⁻¹ ^ tested z := by
  set p : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun i => maskSite (z i) false (u i)
  set q : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun i => maskSite (compl z i) true (w i)
  set e : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun i => if z i = false then q i else q i * p i
  set c : Fin m → ℂ := fun i => if z i = false then 1 / 2 else 1
  have hsite : ∀ i, q i * p i * q i = c i • e i := fun i => by
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz
    · simp only [p, q, e, c, compl, maskSite, hz, Bool.not_true, ite_false,
        Bool.true_eq_false, Bool.false_eq_true, one_smul]
      split_ifs <;> simp
    · simp only [p, q, e, c, compl, maskSite, hz, Bool.not_false, ite_true]
      exact bb84Effect_sandwich _ _
  have he : ∀ i, (e i)ᴴ = e i ∧ e i * e i = e i := fun i => by
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz
    · simp only [e, p, q, compl, maskSite, hz, Bool.not_true, ite_false, Bool.true_eq_false,
        Bool.false_eq_true]
      split_ifs <;> simp
    · simp only [e, q, compl, maskSite, hz, Bool.not_false, ite_true]
      exact ⟨bb84Effect_isHermitian _ _, bb84Effect_mul_self _ _⟩
  have hP : maskEff z false u = NLQC.Math.piKron p := maskEff_eq_piKron _ _ _
  have hQ : maskEff (compl z) true w = NLQC.Math.piKron q := maskEff_eq_piKron _ _ _
  have hPP : NLQC.Math.piKron p * NLQC.Math.piKron p = NLQC.Math.piKron p :=
    piKron_mul_self fun i => maskSite_mul_self _ _ _
  have hQh : (NLQC.Math.piKron q)ᴴ = NLQC.Math.piKron q :=
    piKron_isHermitian fun i => maskSite_isHermitian _ _ _
  have hPh : (NLQC.Math.piKron p)ᴴ = NLQC.Math.piKron p :=
    piKron_isHermitian fun i => maskSite_isHermitian _ _ _
  have hprod : ∏ i, c i = (((Real.sqrt 2)⁻¹ ^ tested z) ^ 2 : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [c, Finset.prod_ite, Finset.prod_const, tested]
    push_cast
    ring
  have hgram : (NLQC.Math.piKron p * NLQC.Math.piKron q)ᴴ * (NLQC.Math.piKron p * NLQC.Math.piKron q) =
      ((((Real.sqrt 2)⁻¹ ^ tested z) ^ 2 : ℝ)) • NLQC.Math.piKron e := by
    rw [conjTranspose_mul, hPh, hQh]
    rw [show NLQC.Math.piKron q * NLQC.Math.piKron p * (NLQC.Math.piKron p * NLQC.Math.piKron q) =
        NLQC.Math.piKron q * (NLQC.Math.piKron p * NLQC.Math.piKron p) * NLQC.Math.piKron q by
        simp only [Matrix.mul_assoc], hPP, NLQC.Math.piKron_mul, NLQC.Math.piKron_mul]
    simp only [hsite]
    rw [NLQC.Math.piKron_smul, hprod]
    rfl
  rw [hP, hQ]
  refine CloningGame.opNorm_le_of_gram_eq_smul_projection (by positivity)
    (isEffect_of_projection (piKron_isHermitian fun i => (he i).1)
      (piKron_mul_self fun i => (he i).2)) hgram

end Referee

/-! ### The game -/

section Game

open ConstrainedGame

variable {m : ℕ}

variable (m) in
/-- **The `m`-local guessing game** (`section:local_guess_game`): the referee chooses
`z ∈ {0,1}^m`, both players receive the same `x ∈ {0,1}` (`q(z, x, y) = δ_{xy}/2^{m+1}`), the
referee measures qubit `i` in basis `z_i` with outcome `v_i`, and the players win iff they give
the same answer `a = b` with `a_i = v_i` for every `i` with `z_i = x`. -/
noncomputable def localGuessGame :
    ExtGame (Fin m → Bool) Bool Bool (Fin m → Fin 2) (Fin m → Fin 2) (Fin m → Fin 2)
      (Fin m → Fin 2) where
  q _ x y := if x = y then 1 / 2 ^ (m + 1) else 0
  ref z v := refEff z v
  pay z x _ v a b := if a = b ∧ ∀ i, z i = x → a i = v i then 1 else 0

theorem tested_iff_mask (z : Fin m → Bool) (x : Bool) (a v : Fin m → Fin 2) :
    (∀ i, z i = x → a i = v i) ↔ mask z x a = mask z x v := by
  simp only [mask, funext_iff]
  refine forall_congr' fun i => ?_
  by_cases h : z i = x <;> simp [h]

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- The winning probability on `(z, x)`: `Σ_{v, a} [a_i = v_i on z_i = x] Pr[v, a, a]`. -/
noncomputable def score (S : TensorStrategy HA HB Bool Bool (Fin m → Fin 2) (Fin m → Fin 2)
    (Fin m → Fin 2)) (z : Fin m → Bool) (x : Bool) : ℝ :=
  ∑ v, ∑ a, if mask z x a = mask z x v then prob (localGuessGame m) S z x x v a a else 0

theorem value_eq_sum_score (S : TensorStrategy HA HB Bool Bool (Fin m → Fin 2) (Fin m → Fin 2)
    (Fin m → Fin 2)) :
    value (localGuessGame m) S = (∑ z, ∑ x, score S z x) / 2 ^ (m + 1) := by
  simp only [value, linVal, Fintype.sum_prod_type, score, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [localGuessGame, Ne.symm hy]) (by simp)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [localGuessGame, Ne.symm hb]) (by simp)]
  simp only [localGuessGame, true_and, ite_true, tested_iff_mask]
  split_ifs <;> ring

/-- A measurement coarse-grained to the tested rounds. -/
def maskPOVM {H : Type} [Fintype H] [DecidableEq H] (P : FinitePOVM H (Fin m → Fin 2))
    (z : Fin m → Bool) (x : Bool) : FinitePOVM H (Fin m → Fin 2) where
  effect u := ∑ a ∈ Finset.univ.filter (fun a => mask z x a = u), P.effect a
  positive u := posSemidef_sum _ fun a _ => P.positive a
  normalized := by
    rw [Finset.sum_fiberwise]
    exact P.normalized

/-- **Coarse-graining to the tested rounds**: the winning probability on `(z, x)` is at most the
guessing probability of the coarse-grained measurements. -/
theorem score_le_guessOp (S : TensorStrategy HA HB Bool Bool (Fin m → Fin 2) (Fin m → Fin 2)
    (Fin m → Fin 2)) (hρ : S.ρ.PosSemidef) (z : Fin m → Bool) (x : Bool) :
    score S z x ≤ effectScore (guessOp (maskEff z x) (maskPOVM (S.P x) z x)
      (maskPOVM (S.Q x) z x)) S.ρ := by
  have hp : ∀ v a b, 0 ≤ prob (localGuessGame m) S z x x v a b := fun v a b =>
    effectScore_nonneg (((S.P x).positive a).kronecker ((S.Q x).positive b) |>.kronecker
      (posSemidef_piKron_bb84 z v)) hρ
  set fib : (Fin m → Fin 2) → Finset (Fin m → Fin 2) :=
    fun u => Finset.univ.filter fun a => mask z x a = u
  have hG : effectScore (guessOp (maskEff z x) (maskPOVM (S.P x) z x)
      (maskPOVM (S.Q x) z x)) S.ρ =
      ∑ u, ∑ v ∈ fib u, ∑ b ∈ fib u, ∑ a ∈ fib u, prob (localGuessGame m) S z x x v a b := by
    simp only [guessOp, maskPOVM, maskEff, sum_kronecker, kronecker_sum,
      LossBB84.effectScore_sum, prob, jointOp, localGuessGame, fib]
  have hS : score S z x = ∑ a, ∑ v ∈ fib (mask z x a), prob (localGuessGame m) S z x x v a a := by
    rw [score, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [eq_comm]
  rw [hG, hS]
  calc ∑ a, ∑ v ∈ fib (mask z x a), prob (localGuessGame m) S z x x v a a
      = ∑ u, ∑ a ∈ fib u, ∑ v ∈ fib u, prob (localGuessGame m) S z x x v a a := by
        rw [← Finset.sum_fiberwise Finset.univ (mask z x)]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2]
    _ ≤ ∑ u, ∑ a ∈ fib u, ∑ b ∈ fib u, ∑ v ∈ fib u, prob (localGuessGame m) S z x x v a b :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a ha =>
          Finset.single_le_sum (f := fun b => ∑ v ∈ fib u, prob (localGuessGame m) S z x x v a b)
            (fun b _ => Finset.sum_nonneg fun v _ => hp v a b) ha
    _ = ∑ u, ∑ v ∈ fib u, ∑ b ∈ fib u, ∑ a ∈ fib u, prob (localGuessGame m) S z x x v a b := by
        refine Finset.sum_congr rfl fun u _ => ?_
        calc ∑ a ∈ fib u, ∑ b ∈ fib u, ∑ v ∈ fib u, prob (localGuessGame m) S z x x v a b
            = ∑ a ∈ fib u, ∑ v ∈ fib u, ∑ b ∈ fib u, prob (localGuessGame m) S z x x v a b :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ v ∈ fib u, ∑ a ∈ fib u, ∑ b ∈ fib u, prob (localGuessGame m) S z x x v a b :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem maskEff_projection (z : Fin m → Bool) (x : Bool) (u : Fin m → Fin 2) :
    (maskEff z x u)ᴴ = maskEff z x u ∧ maskEff z x u * maskEff z x u = maskEff z x u := by
  rw [maskEff_eq_piKron]
  exact ⟨piKron_isHermitian fun _ => maskSite_isHermitian _ _ _,
    piKron_mul_self fun _ => maskSite_mul_self _ _ _⟩

/-- **The pair bound**: `(z, 0)` and `(z̄, 1)` test the same `t` rounds in the two bases, so
their winning probabilities add up to at most `1 + 2^{-t/2}`. -/
theorem score_add_score_compl_le (S : TensorStrategy HA HB Bool Bool (Fin m → Fin 2)
    (Fin m → Fin 2) (Fin m → Fin 2)) (hρ : S.ρ.PosSemidef) (hρ1 : trace S.ρ = 1)
    (z : Fin m → Bool) :
    score S z false + score S (compl z) true ≤ 1 + (Real.sqrt 2)⁻¹ ^ tested z := by
  have h1 := score_le_guessOp S hρ z false
  have h2 := score_le_guessOp S hρ (compl z) true
  have h := re_trace_guessOp_add_le (fun u => posSemidef_of_projection
      (maskEff_projection z false u).1 (maskEff_projection z false u).2)
    (fun w => posSemidef_of_projection (maskEff_projection (compl z) true w).1
      (maskEff_projection (compl z) true w).2)
    (c := 1 + (Real.sqrt 2)⁻¹ ^ tested z)
    (fun u w => posSemidef_smul_one_sub_add_of_projections (maskEff_projection z false u).1
      (maskEff_projection z false u).2 (maskEff_projection (compl z) true w).1
      (maskEff_projection (compl z) true w).2 (by positivity) (opNorm_maskEff_mul_le z u w))
    (maskPOVM (S.P false) z false) (maskPOVM (S.P true) (compl z) true)
    (maskPOVM (S.Q false) z false) (maskPOVM (S.Q true) (compl z) true) hρ hρ1
  linarith

theorem compl_involutive : Function.Involutive (compl (m := m)) := fun z => by
  funext i
  simp [compl]

/-- `Σ_z y^{t(z)} = (1 + y)^m`. -/
theorem sum_pow_tested (y : ℝ) : ∑ z : Fin m → Bool, y ^ tested z = (1 + y) ^ m := by
  rw [← CloningGame.sum_pow_card_filter_eq y]
  refine Fintype.sum_equiv ((compl_involutive (m := m)).toPerm _) _ _ fun z => ?_
  simp [tested, compl]

/-- **`prop:bound_local_guess`** (with a corrected proof): for every finite tensor strategy,
`ω(G^{m-local guessing}) ≤ 1/2 + β^m/2`, `β = (1 + 1/√2)/2`. -/
theorem value_le (S : TensorStrategy HA HB Bool Bool (Fin m → Fin 2) (Fin m → Fin 2)
    (Fin m → Fin 2)) (hρ : S.ρ.PosSemidef) (hρ1 : trace S.ρ = 1) :
    value (localGuessGame m) S ≤ 1 / 2 + beta ^ m / 2 := by
  rw [value_eq_sum_score]
  have hsplit : ∑ z, ∑ x, score S z x =
      ∑ z, (score S z false + score S (compl z) true) := by
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    rw [add_comm, Fintype.sum_equiv ((compl_involutive (m := m)).toPerm _)
      (fun z => score S (compl z) true) (fun z => score S z true) fun z => rfl]
  have hle : ∑ z, ∑ x, score S z x ≤ 2 ^ m + (1 + (Real.sqrt 2)⁻¹) ^ m := by
    rw [hsplit]
    refine (Finset.sum_le_sum fun z _ => score_add_score_compl_le S hρ hρ1 z).trans
      (le_of_eq ?_)
    rw [Finset.sum_add_distrib, sum_pow_tested]
    simp
  have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  rw [div_le_iff₀ h2]
  refine hle.trans (le_of_eq ?_)
  rw [beta, div_pow, pow_succ]
  field_simp

/-! ### Strategies answering `0 … 0` -/

/-- The measurement that always answers `0 … 0`. -/
def zeroPOVM : FinitePOVM Unit (Fin m → Fin 2) where
  effect a := if a = 0 then 1 else 0
  positive a := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  normalized := by simp

/-- **The product strategies** of the source: both players answer `0 … 0` and the referee's
qubits are in the product state `σ^{⊗m}` (`S_{n-0}` for `σ = |0⟩⟨0|`, `(S_Q^{BB84})^{×n}` for
`σ = |φ⟩⟨φ|`, `φ = cos(π/8)|0⟩ + sin(π/8)|1⟩`). -/
noncomputable def zeroStrategy (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    TensorStrategy Unit Unit Bool Bool (Fin m → Fin 2) (Fin m → Fin 2) (Fin m → Fin 2) where
  ρ := (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) ⊗ₖ NLQC.Math.piKron fun _ => σ
  P _ := zeroPOVM
  Q _ := zeroPOVM

/-- The score of a product strategy: `Π_i (t_x if z_i = x else Tr σ)`. -/
theorem score_zeroStrategy (σ : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin m → Bool) (x : Bool) :
    score (zeroStrategy σ) z x =
      (∏ i, if z i = x then trace (bb84Effect x 0 * σ) else trace σ).re := by
  have hp : ∀ v a, prob (localGuessGame m) (zeroStrategy σ) z x x v a a =
      if a = 0 then (trace (refEff z v * NLQC.Math.piKron fun _ => σ)).re else 0 := fun v a => by
    simp only [prob, jointOp, zeroStrategy, zeroPOVM, localGuessGame, effectScore]
    split_ifs
    · rw [← mul_kronecker_mul, trace_kronecker]
      simp
    · simp
  have h0 : mask z x 0 = 0 := by funext i; simp [mask]
  have h1 : score (zeroStrategy σ) z x = (trace (maskEff z x 0 *
      NLQC.Math.piKron fun _ => σ)).re := by
    simp only [score, hp, maskEff, Finset.sum_mul, trace_sum, Complex.re_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [ha]) (by simp)]
    rw [h0]
    by_cases h : mask z x v = 0
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1, maskEff_eq_piKron, NLQC.Math.piKron_mul, NLQC.Math.trace_piKron]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [maskSite, Pi.zero_apply, ite_true]
  split_ifs with h
  · rw [h]
  · rw [Matrix.one_mul]

/-- `Σ_z Π_i (t if z_i = x else 1) = (1 + t)^m`. -/
theorem sum_prod_ite_eq (x : Bool) (t : ℂ) :
    ∑ z : Fin m → Bool, ∏ i, (if z i = x then t else 1) = (1 + t) ^ m := by
  rw [← Fintype.prod_sum (fun _ (b : Bool) => if b = x then t else 1)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  cases x <;> simp [add_comm]

/-- **The value of a product strategy**: `ω = Re(((1 + t_0)/2)^m + ((1 + t_1)/2)^m)/2` with
`t_x = Tr(|0_x⟩⟨0_x| σ)` (basis-`x` zero state), for a state `σ` of trace one. -/
theorem value_zeroStrategy (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : trace σ = 1) :
    value (localGuessGame m) (zeroStrategy σ) =
      (((1 + trace (bb84Effect false 0 * σ)) / 2) ^ m +
        ((1 + trace (bb84Effect true 0 * σ)) / 2) ^ m).re / 2 := by
  rw [value_eq_sum_score]
  simp only [score_zeroStrategy, hσ]
  set t0 := trace (bb84Effect false 0 * σ)
  set t1 := trace (bb84Effect true 0 * σ)
  have hc : ∑ z : Fin m → Bool, ∑ x, (∏ i, if z i = x then trace (bb84Effect x 0 * σ) else 1) =
      (1 + t0) ^ m + (1 + t1) ^ m := by
    rw [Finset.sum_comm, Fintype.sum_bool, sum_prod_ite_eq, sum_prod_ite_eq]
    ring
  have hr := congrArg Complex.re hc
  simp only [Complex.re_sum] at hr
  rw [hr]
  have hh : ∀ t : ℂ, ((1 + t) / 2) ^ m = (1 + t) ^ m * (((1 / 2 : ℝ) ^ m : ℝ) : ℂ) :=
    fun t => by push_cast; rw [div_pow, div_eq_mul_one_div, _root_.one_div_pow]
  rw [hh, hh, ← add_mul, Complex.re_mul_ofReal, pow_succ]
  field_simp
  rw [mul_assoc, ← mul_pow]
  norm_num

theorem trace_pureState_mul_pureState (a b : Fin 2 → ℂ) :
    trace (pureState a * pureState b) = (star a ⬝ᵥ b) * (star b ⬝ᵥ a) := by
  simp only [pureState, trace, diag, Fin.sum_univ_two, Matrix.mul_apply, vecMulVec_apply,
    dotProduct, Pi.star_apply]
  ring

theorem trace_pureState (a : Fin 2 → ℂ) : trace (pureState a) = star a ⬝ᵥ a := by
  simp only [pureState, trace, diag, Fin.sum_univ_two, vecMulVec_apply, dotProduct,
    Pi.star_apply]
  ring

/-- **`S_{n-0}`** (state `|0…0⟩`, answers `0…0`): `ω = 1/2 + (3/4)^m/2`, as in the source. -/
theorem value_zeroStrategy_zero :
    value (localGuessGame m) (zeroStrategy (bb84Effect false 0)) = 1 / 2 + (3 / 4) ^ m / 2 := by
  have h2 := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  have hn := star_qubitBasis_dotProduct_self false 0
  rw [value_zeroStrategy _ (by rw [bb84Effect, trace_pureState, hn])]
  have ht0 : trace (bb84Effect false 0 * bb84Effect false 0) = 1 := by
    rw [bb84Effect, trace_pureState_mul_pureState, hn, one_mul]
  have ht1 : trace (bb84Effect true 0 * bb84Effect false 0) = 1 / 2 := by
    rw [bb84Effect, bb84Effect, trace_pureState_mul_pureState]
    simp [qubitBasis, compVec, hadVec, dotProduct, hs, h2]
  rw [ht0, ht1]
  rw [show (1 + (1 : ℂ)) / 2 = 1 by norm_num, show (1 + 1 / 2 : ℂ) / 2 = ((3 / 4 : ℝ) : ℂ) by
    push_cast; norm_num, one_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.ofReal_re]
  ring

/-- `√β √(1 - β) = 1/(2√2)`. -/
theorem sqrt_beta_mul_sqrt_one_sub_beta :
    Real.sqrt beta * Real.sqrt (1 - beta) = (Real.sqrt 2)⁻¹ / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : beta * (1 - beta) = 1 / 8 := by
    rw [beta_eq]
    nlinarith [h2]
  rw [← Real.sqrt_mul (by linarith [half_lt_beta]), hb]
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  field_simp
  nlinarith [h2]

/-- The state `φ = √β |0⟩ + √(1 - β) |1⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩`. -/
noncomputable def piEighthVec : Fin 2 → ℂ :=
  ![(Real.sqrt beta : ℂ), (Real.sqrt (1 - beta) : ℂ)]

/-- **The product of Breidbart strategies** `(S_Q^{BB84})^{×m}`: `ω = ((1 + β)/2)^m`
(`= ((3 + 1/√2)/4)^m`, the source's `eq:BC_breidbart_w`). -/
theorem value_zeroStrategy_breidbart :
    value (localGuessGame m) (zeroStrategy (pureState piEighthVec)) = ((1 + beta) / 2) ^ m := by
  have hb0 : 0 ≤ beta := by linarith [half_lt_beta]
  have hb1 : 0 ≤ 1 - beta := by linarith [beta_lt_one]
  have hc : ((Real.sqrt beta : ℂ)) * (Real.sqrt beta : ℂ) = (beta : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb0]
  have hs : ((Real.sqrt (1 - beta) : ℂ)) * (Real.sqrt (1 - beta) : ℂ) = ((1 - beta : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb1]
  have hcs : ((Real.sqrt beta : ℂ)) * (Real.sqrt (1 - beta) : ℂ) =
      (((Real.sqrt 2)⁻¹ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sqrt_beta_mul_sqrt_one_sub_beta]
  have h2 := sqrt_two_inv_mul_self
  have hstar : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  have hbeta : (beta : ℂ) = (1 + ((Real.sqrt 2)⁻¹ : ℂ)) / 2 := by
    rw [beta]
    push_cast
    ring
  have htr : trace (pureState piEighthVec) = 1 := by
    rw [trace_pureState]
    simp only [piEighthVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hstar, hc, hs]
    push_cast
    ring
  have ht0 : trace (bb84Effect false 0 * pureState piEighthVec) = (beta : ℂ) := by
    rw [bb84Effect, trace_pureState_mul_pureState]
    simp [qubitBasis, compVec, piEighthVec, dotProduct, hc]
  have ht1 : trace (bb84Effect true 0 * pureState piEighthVec) = (beta : ℂ) := by
    rw [bb84Effect, trace_pureState_mul_pureState]
    simp [qubitBasis, hadVec, piEighthVec, dotProduct, Fin.sum_univ_two, hstar]
    push_cast at hs hcs
    linear_combination ((Real.sqrt beta : ℂ) * (Real.sqrt beta : ℂ) +
      (Real.sqrt (1 - beta) : ℂ) * (Real.sqrt (1 - beta) : ℂ) +
      2 * (Real.sqrt beta : ℂ) * (Real.sqrt (1 - beta) : ℂ)) * h2 +
      (1 / 2 : ℂ) * (hc + hs + 2 * hcs) - hbeta
  rw [value_zeroStrategy _ htr, ht0, ht1]
  rw [show ((1 + (beta : ℂ)) / 2) ^ m = (((1 + beta) / 2) ^ m : ℝ) by push_cast; ring,
    ← two_mul, Complex.re_mul_ofReal]
  simp
/-- **One round, exact** (the source's proposition for `n = 1`): every finite tensor strategy has
`ω ≤ 1/2 + β/2 = (1 + cos²(π/8))/2`, attained by the Breidbart strategy. -/
theorem localGuess_one_exact :
    (∀ (HA HB : Type) [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (S : TensorStrategy HA HB Bool Bool (Fin 1 → Fin 2) (Fin 1 → Fin 2) (Fin 1 → Fin 2)),
      S.ρ.PosSemidef → trace S.ρ = 1 → value (localGuessGame 1) S ≤ 1 / 2 + beta / 2) ∧
      value (localGuessGame 1) (zeroStrategy (pureState piEighthVec)) = 1 / 2 + beta / 2 := by
  refine ⟨fun HA HB _ _ _ _ S hρ hρ1 => by simpa using value_le S hρ hρ1, ?_⟩
  rw [value_zeroStrategy_breidbart]
  ring

/-- **Two rounds** (the two-copy instance): `((1 + β)/2)² ≤ ω(G^{2-local guessing}) ≤ 1/2 + β²/2`,
the lower end attained by the product of Breidbart strategies, which beats `S_{2-0}`
(`25/32`); the two ends differ (`≈ 0.8589 < 0.8643`). -/
theorem localGuess_two_bracket :
    (∀ (HA HB : Type) [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (S : TensorStrategy HA HB Bool Bool (Fin 2 → Fin 2) (Fin 2 → Fin 2) (Fin 2 → Fin 2)),
      S.ρ.PosSemidef → trace S.ρ = 1 → value (localGuessGame 2) S ≤ 1 / 2 + beta ^ 2 / 2) ∧
      value (localGuessGame 2) (zeroStrategy (pureState piEighthVec)) = ((1 + beta) / 2) ^ 2 ∧
      value (localGuessGame 2) (zeroStrategy (bb84Effect false 0)) = 25 / 32 ∧
      (25 / 32 : ℝ) < ((1 + beta) / 2) ^ 2 ∧ ((1 + beta) / 2) ^ 2 < 1 / 2 + beta ^ 2 / 2 := by
  have hb1 := beta_lt_one
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hb : (17 / 20 : ℝ) < beta := by
    rw [beta_eq]
    linarith
  refine ⟨fun HA HB _ _ _ _ S hρ hρ1 => value_le S hρ hρ1, value_zeroStrategy_breidbart, ?_,
    by nlinarith, by nlinarith⟩
  rw [value_zeroStrategy_zero]
  norm_num

end Game

end NLQC.Core.LocalGuess
