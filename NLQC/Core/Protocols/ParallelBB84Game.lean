module

public import NLQC.Core.Games.BB84MoEGame
public import NLQC.Math.BinaryErrorPatterns

@[expose] public section

/-!
# Parallel repetition of the BB84 monogamy game
-/

namespace NLQC.Core.BB84Game

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

/-! ### Orthonormal rank-one families -/

section Orthonormal

variable {E R X : Type} [Fintype E] [Fintype R] [DecidableEq R] [Fintype X]
  [DecidableEq X]

omit [DecidableEq R] in
/-- `|u⟩⟨u| |v⟩⟨v| = ⟨u|v⟩ |u⟩⟨v|`. -/
theorem pureState_mul_pureState (u v : R → ℂ) :
    pureState u * pureState v = (star u ⬝ᵥ v) • vecMulVec u (star v) := by
  rw [pureState, pureState, vecMulVec_mul_vecMulVec, vecMulVec_smul]

omit [DecidableEq R] in
/-- **Block multiplication along an orthonormal family**:
`(Σ_x G_x ⊗ |u_x⟩⟨u_x|)(Σ_x H_x ⊗ |u_x⟩⟨u_x|) = Σ_x G_x H_x ⊗ |u_x⟩⟨u_x|`. -/
theorem sum_kron_pureState_mul {u : X → R → ℂ}
    (hu : ∀ x x', star (u x) ⬝ᵥ u x' = if x = x' then 1 else 0) (G H : X → Matrix E E ℂ) :
    (∑ x, G x ⊗ₖ pureState (u x)) * (∑ x, H x ⊗ₖ pureState (u x)) =
      ∑ x, (G x * H x) ⊗ₖ pureState (u x) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single x]
  · rw [← mul_kronecker_mul, pureState_mul_pureState, hu]
    simp only [ite_true, one_smul]
    rfl
  · intro x' _ hx'
    rw [← mul_kronecker_mul, pureState_mul_pureState, hu]
    simp only [Ne.symm hx', ite_false, zero_smul, kronecker_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

end Orthonormal

/-! ### Dropping one attacker -/

section Drop

variable {A B R X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

variable (B) in
/-- `B̄ = Σ_x (P_x ⊗ 1) ⊗ |u_x⟩⟨u_x|`: only the first attacker's guess is tested. -/
noncomputable def firstGuessOp (u : X → R → ℂ) (P : FinitePOVM A X) :
    Matrix ((A × B) × R) ((A × B) × R) ℂ :=
  ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ pureState (u x)

variable (A) in
/-- `C̄ = Σ_y (1 ⊗ Q_y) ⊗ |v_y⟩⟨v_y|`: only the second attacker's guess is tested. -/
noncomputable def secondGuessOp (v : X → R → ℂ) (Q : FinitePOVM B X) :
    Matrix ((A × B) × R) ((A × B) × R) ℂ :=
  ∑ y, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect y) ⊗ₖ pureState (v y)

variable (B) in
/-- `T = Σ_x (√P_x ⊗ 1) ⊗ |u_x⟩⟨u_x|`, a square root of `B̄` for orthonormal `u`. -/
noncomputable def firstGuessRoot (u : X → R → ℂ) (P : FinitePOVM A X) :
    Matrix ((A × B) × R) ((A × B) × R) ℂ :=
  ∑ x, (msqrt (P.effect x) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ pureState (u x)

omit [Fintype R] [DecidableEq R] in
/-- `Π ≤ B̄`. -/
theorem posSemidef_firstGuessOp_sub_guessOp (u : X → R → ℂ) (P : FinitePOVM A X)
    (Q : FinitePOVM B X) :
    (firstGuessOp B u P - guessOp (fun x => pureState (u x)) P Q).PosSemidef := by
  have h : firstGuessOp B u P - guessOp (fun x => pureState (u x)) P Q =
      ∑ x, (P.effect x ⊗ₖ (1 - Q.effect x)) ⊗ₖ pureState (u x) := by
    simp only [firstGuessOp, guessOp, kron3_sub_middle, Finset.sum_sub_distrib]
  rw [h]
  exact posSemidef_sum _ fun x _ => ((P.positive x).kronecker
    (posSemidef_one_sub_effect Q x)).kronecker (posSemidef_vecMulVec_self_star _)

omit [Fintype R] [DecidableEq R] in
/-- `Π' ≤ C̄`. -/
theorem posSemidef_secondGuessOp_sub_guessOp (v : X → R → ℂ) (P : FinitePOVM A X)
    (Q : FinitePOVM B X) :
    (secondGuessOp A v Q - guessOp (fun x => pureState (v x)) P Q).PosSemidef := by
  have h : secondGuessOp A v Q - guessOp (fun x => pureState (v x)) P Q =
      ∑ x, ((1 - P.effect x) ⊗ₖ Q.effect x) ⊗ₖ pureState (v x) := by
    simp only [secondGuessOp, guessOp, kron3_sub_left, Finset.sum_sub_distrib]
  rw [h]
  exact posSemidef_sum _ fun x _ => ((posSemidef_one_sub_effect P x).kronecker
    (Q.positive x)).kronecker (posSemidef_vecMulVec_self_star _)

omit [Fintype B] [Fintype R] [DecidableEq R] [DecidableEq X] in
theorem firstGuessRoot_posSemidef (u : X → R → ℂ) (P : FinitePOVM A X) :
    (firstGuessRoot B u P).PosSemidef :=
  posSemidef_sum _ fun _ _ => (msqrt_psd.kronecker PosSemidef.one).kronecker
    (posSemidef_vecMulVec_self_star _)

omit [Fintype B] [Fintype R] [DecidableEq R] [DecidableEq X] in
theorem firstGuessRoot_conjTranspose (u : X → R → ℂ) (P : FinitePOVM A X) :
    (firstGuessRoot B u P)ᴴ = firstGuessRoot B u P :=
  (firstGuessRoot_posSemidef u P).isHermitian.eq

omit [DecidableEq R] in
theorem firstGuessRoot_mul_self {u : X → R → ℂ}
    (hu : ∀ x x', star (u x) ⬝ᵥ u x' = if x = x' then 1 else 0) (P : FinitePOVM A X) :
    firstGuessRoot B u P * firstGuessRoot B u P = firstGuessOp B u P := by
  rw [firstGuessRoot, sum_kron_pureState_mul hu, firstGuessOp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, msqrt_mul_self (P.positive x), Matrix.mul_one]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
  [Fintype X] [DecidableEq X] in
theorem parallel_sub_kronecker {α β γ δ : Type} (A₁ A₂ : Matrix α β ℂ) (M : Matrix γ δ ℂ) :
    (A₁ - A₂) ⊗ₖ M = A₁ ⊗ₖ M - A₂ ⊗ₖ M := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
  [Fintype X] [DecidableEq X] in
theorem parallel_kronecker_sub {α β γ δ : Type} (M : Matrix α β ℂ) (A₁ A₂ : Matrix γ δ ℂ) :
    M ⊗ₖ (A₁ - A₂) = M ⊗ₖ A₁ - M ⊗ₖ A₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

/-- A unit vector's projector is an effect. -/
theorem isEffect_pureState_of_unit {v : R → ℂ} (hv : star v ⬝ᵥ v = 1) :
    IsEffect (pureState v) :=
  isEffect_of_projection (posSemidef_vecMulVec_self_star v).isHermitian (by
    rw [pureState_mul_pureState, hv, one_smul]; rfl)

omit [DecidableEq R] in
/-- `|v⟩⟨v| |u⟩⟨u| |v⟩⟨v| = |⟨u|v⟩|² |v⟩⟨v|`. -/
theorem pureState_mul_pureState_mul_pureState (v u : R → ℂ) :
    pureState v * pureState u * pureState v =
      ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) • pureState v := by
  rw [pureState_mul_pureState, Matrix.smul_mul]
  simp only [pureState, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
  congr 1
  rw [star_dotProduct, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

omit [DecidableEq R] [Fintype X] [DecidableEq X] in
/-- `1 ⊗ |v⟩⟨v|` is idempotent for a unit vector `v`. -/
theorem kron_pureState_mul_self {v : R → ℂ} (hv : star v ⬝ᵥ v = 1) :
    ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v) *
        ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v) =
      (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v := by
  rw [← mul_kronecker_mul, Matrix.mul_one, pureState_mul_pureState, hv, one_smul]
  rfl

omit [Fintype A] [Fintype B] [Fintype R] [DecidableEq R] in
theorem kron_pureState_conjTranspose (v : R → ℂ) :
    ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v)ᴴ =
      (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v := by
  have h : (pureState v)ᴴ = pureState v := (posSemidef_vecMulVec_self_star v).isHermitian.eq
  rw [conjTranspose_kronecker, conjTranspose_one, h]

omit [DecidableEq X] in
/-- `D = (1 ⊗ M) ⊗ 1` commutes with `T`. -/
theorem firstGuessRoot_mul_comm (u : X → R → ℂ) (P : FinitePOVM A X) (M : Matrix B B ℂ) :
    firstGuessRoot B u P * (((1 : Matrix A A ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix R R ℂ)) =
      (((1 : Matrix A A ℂ) ⊗ₖ M) ⊗ₖ (1 : Matrix R R ℂ)) * firstGuessRoot B u P := by
  rw [firstGuessRoot, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq R] [DecidableEq X] in
/-- `E B̄ E = Σ_x |⟨u_x|v⟩|² (P_x ⊗ 1) ⊗ |v⟩⟨v|` for `E = 1 ⊗ |v⟩⟨v|`. -/
theorem kron_pureState_mul_firstGuessOp_mul (u : X → R → ℂ) (P : FinitePOVM A X) (v : R → ℂ) :
    ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v) * firstGuessOp B u P *
        ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState v) =
      ∑ x, (((‖star (u x) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) • (P.effect x ⊗ₖ (1 : Matrix B B ℂ))) ⊗ₖ
        pureState v := by
  rw [firstGuessOp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    pureState_mul_pureState_mul_pureState, kronecker_smul, smul_kronecker]

/-- **The Loewner core of the overlap bound**: for orthonormal `u`, unit vectors `v_y` with
`|⟨u_x|v_y⟩| ≤ m`, and arbitrary POVMs, `T C̄ T ≤ m² · 1`. -/
theorem posSemidef_sq_smul_one_sub_firstGuessRoot_mul {u v : X → R → ℂ}
    (hu : ∀ x x', star (u x) ⬝ᵥ u x' = if x = x' then 1 else 0)
    (hv : ∀ y, star (v y) ⬝ᵥ v y = 1) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ x y, ‖star (u x) ⬝ᵥ v y‖ ≤ m) (P : FinitePOVM A X) (Q : FinitePOVM B X) :
    (m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      firstGuessRoot B u P * secondGuessOp A v Q * firstGuessRoot B u P).PosSemidef := by
  set T := firstGuessRoot B u P
  set E : X → Matrix ((A × B) × R) ((A × B) × R) ℂ :=
    fun y => (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState (v y)
  set D : X → Matrix ((A × B) × R) ((A × B) × R) ℂ :=
    fun y => ((1 : Matrix A A ℂ) ⊗ₖ msqrt (Q.effect y)) ⊗ₖ (1 : Matrix R R ℂ)
  have hTh : Tᴴ = T := firstGuessRoot_conjTranspose u P
  have hDh : ∀ y, (D y)ᴴ = D y := fun y => by
    simp only [D, conjTranspose_kronecker, conjTranspose_one, msqrt_psd.isHermitian.eq]
  have hEh : ∀ y, (E y)ᴴ = E y := fun y => kron_pureState_conjTranspose (v y)
  have hEE : ∀ y, E y * E y = E y := fun y => kron_pureState_mul_self (hv y)
  have hTD : ∀ y, T * D y = D y * T := fun y => firstGuessRoot_mul_comm u P _
  have hC : secondGuessOp A v Q = ∑ y, D y * E y * D y := by
    rw [secondGuessOp]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [D, E]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [← mul_kronecker_mul, Matrix.one_mul, msqrt_mul_self (Q.positive y)]
  have hDD : ∑ y, D y * D y = 1 := by
    simp only [D]
    simp only [← mul_kronecker_mul, Matrix.mul_one, msqrt_mul_self (Q.positive _)]
    rw [← sum_kronecker, ← kronecker_sum, Q.normalized, one_kronecker_one, one_kronecker_one]
  -- the bound for each `y`
  have hZ : ∀ y, (m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      T * E y * T).PosSemidef := by
    intro y
    have hgram : (T * E y)ᴴ * (T * E y) = E y * firstGuessOp B u P * E y := by
      rw [conjTranspose_mul, hTh, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc T T,
        firstGuessRoot_mul_self hu, ← Matrix.mul_assoc]
    have h1 : opNorm (T * E y) ≤ m := by
      refine NLQC.Core.opNorm_le_of_conjTranspose_mul_self_le _ hm0 ?_
      rw [hgram]
      simp only [E]
      rw [kron_pureState_mul_firstGuessOp_mul]
      have hsplit : m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
          ∑ x, (((‖star (u x) ⬝ᵥ v y‖ ^ 2 : ℝ) : ℂ) • (P.effect x ⊗ₖ (1 : Matrix B B ℂ))) ⊗ₖ
            pureState (v y) =
          m ^ 2 • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ (1 - pureState (v y))) +
            ∑ x, (((m ^ 2 - ‖star (u x) ⬝ᵥ v y‖ ^ 2 : ℝ) : ℂ) •
              (P.effect x ⊗ₖ (1 : Matrix B B ℂ))) ⊗ₖ pureState (v y) := by
        have h1 : ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ pureState (v y) =
            (1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState (v y) := by
          rw [← sum_kronecker, ← sum_kronecker, P.normalized, one_kronecker_one]
        have h2 : ∑ x, (((m ^ 2 - ‖star (u x) ⬝ᵥ v y‖ ^ 2 : ℝ) : ℂ) •
              (P.effect x ⊗ₖ (1 : Matrix B B ℂ))) ⊗ₖ pureState (v y) =
            (m ^ 2 : ℂ) • ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ pureState (v y) -
              ∑ x, (((‖star (u x) ⬝ᵥ v y‖ ^ 2 : ℝ) : ℂ) • (P.effect x ⊗ₖ (1 : Matrix B B ℂ))) ⊗ₖ
                pureState (v y) := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_sub, sub_smul, parallel_sub_kronecker, smul_kronecker,
            Complex.ofReal_pow]
        rw [h2, h1, parallel_kronecker_sub, ← one_kronecker_one (m := A × B) (n := R)]
        rw [show ((m : ℂ) ^ 2) • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState (v y)) =
          m ^ 2 • ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ pureState (v y)) by
            rw [← Complex.ofReal_pow, ← Complex.coe_smul]]
        rw [smul_sub]
        abel
      rw [hsplit]
      refine PosSemidef.add ?_ (posSemidef_sum _ fun x _ => ?_)
      · exact (PosSemidef.one.kronecker (isEffect_pureState_of_unit (hv y)).2).smul (sq_nonneg m)
      · refine ((P.positive x).kronecker PosSemidef.one).smul ?_ |>.kronecker
          (posSemidef_vecMulVec_self_star _)
        exact Complex.zero_le_real.mpr (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
          (hm x y) 2))
    have h2 : opNorm ((T * E y)ᴴ) ≤ m := by rwa [opNorm_conjTranspose]
    have h3 := NLQC.Core.sub_conjTranspose_mul_self_posSemidef _ h2
    rwa [conjTranspose_conjTranspose, conjTranspose_mul, hTh, hEh, Matrix.mul_assoc,
      ← Matrix.mul_assoc (E y), hEE, ← Matrix.mul_assoc] at h3
  have hsum : m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      T * secondGuessOp A v Q * T =
        ∑ y, D y * (m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) - T * E y * T) * D y := by
    have hterm : ∀ y, T * (D y * E y * D y) * T = D y * (T * E y * T) * D y := fun y => by
      calc T * (D y * E y * D y) * T = (T * D y) * E y * (D y * T) := by
            simp only [Matrix.mul_assoc]
        _ = (D y * T) * E y * (T * D y) := by rw [hTD]
        _ = D y * (T * E y * T) * D y := by simp only [Matrix.mul_assoc]
    rw [hC, Finset.mul_sum, Finset.sum_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hterm]
    rw [← Finset.smul_sum, hDD]
  rw [hsum]
  exact posSemidef_sum _ fun y _ => by
    have := (hZ y).conjTranspose_mul_mul_same (D y)
    rwa [hDh] at this

/-- **The overlap bound** (TFKW, proof of `th:perfect`/`th:gen`, for arbitrary POVMs): if `u` and
`v` are orthonormal families on the referee's system with `|⟨u_x|v_y⟩| ≤ m`, then for all POVMs
`‖√Π √Π'‖ ≤ m`, where `Π = Σ_x (P_x ⊗ Q_x) ⊗ |u_x⟩⟨u_x|` and
`Π' = Σ_y (P'_y ⊗ Q'_y) ⊗ |v_y⟩⟨v_y|`. -/
theorem opNorm_msqrt_guessOp_mul_msqrt_guessOp_le {u v : X → R → ℂ}
    (hu : ∀ x x', star (u x) ⬝ᵥ u x' = if x = x' then 1 else 0)
    (hv : ∀ y, star (v y) ⬝ᵥ v y = 1) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ x y, ‖star (u x) ⬝ᵥ v y‖ ≤ m) (P P' : FinitePOVM A X) (Q Q' : FinitePOVM B X) :
    opNorm (msqrt (guessOp (fun x => pureState (u x)) P Q) *
      msqrt (guessOp (fun y => pureState (v y)) P' Q')) ≤ m := by
  set W₁ := guessOp (fun x => pureState (u x)) P Q
  set W₂ := guessOp (fun y => pureState (v y)) P' Q'
  set T := firstGuessRoot B u P
  have hW₁ : W₁.PosSemidef := posSemidef_guessOp (fun _ => posSemidef_vecMulVec_self_star _) P Q
  have hW₂ : W₂.PosSemidef := posSemidef_guessOp (fun _ => posSemidef_vecMulVec_self_star _) P' Q'
  have hS₁ : (msqrt W₁)ᴴ = msqrt W₁ := msqrt_psd.isHermitian.eq
  have hS₂ : (msqrt W₂)ᴴ = msqrt W₂ := msqrt_psd.isHermitian.eq
  have hTh : Tᴴ = T := firstGuessRoot_conjTranspose u P
  -- `‖√W₁ √W₂‖ ≤ ‖T √W₂‖`
  have h1 : opNorm (msqrt W₁ * msqrt W₂) ≤ opNorm (T * msqrt W₂) := by
    refine opNorm_mul_le_of_gram_le ?_ _
    rw [hTh, hS₁, firstGuessRoot_mul_self hu, msqrt_mul_self hW₁]
    exact posSemidef_firstGuessOp_sub_guessOp u P Q
  -- `‖T √W₂‖ = ‖√W₂ T‖ ≤ m`
  have h2 : opNorm (T * msqrt W₂) = opNorm (msqrt W₂ * T) := by
    rw [← opNorm_conjTranspose (T * msqrt W₂), conjTranspose_mul, hTh, hS₂]
  have h3 : opNorm (msqrt W₂ * T) ≤ m := by
    refine NLQC.Core.opNorm_le_of_conjTranspose_mul_self_le _ hm0 ?_
    have hgram : (msqrt W₂ * T)ᴴ * (msqrt W₂ * T) = T * W₂ * T := by
      rw [conjTranspose_mul, hTh, hS₂, Matrix.mul_assoc, ← Matrix.mul_assoc (msqrt W₂),
        msqrt_mul_self hW₂, ← Matrix.mul_assoc]
    have hsplit : m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) - T * W₂ * T =
        (m ^ 2 • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) - T * secondGuessOp A v Q' * T) +
          Tᴴ * (secondGuessOp A v Q' - W₂) * T := by
      rw [hTh, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hgram, hsplit]
    exact (posSemidef_sq_smul_one_sub_firstGuessRoot_mul hu hv hm0 hm P Q').add
      ((posSemidef_secondGuessOp_sub_guessOp v P' Q').conjTranspose_mul_mul_same T)
  rw [← h2] at h3
  exact h1.trans h3

end Drop

/-! ### The parallel bound for any family of orthonormal bases -/

section Latin

variable {A B R X Θ : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Θ] [DecidableEq Θ]

/-- **TFKW's parallel-repetition bound for arbitrary POVMs and mixed states.** Let the referee
measure in the orthonormal basis `u θ` for a basis label `θ`, let `π_k` be permutations of the
labels with `k ↦ π_k θ` injective, and let `|⟨u_θ x|u_{π_k θ} y⟩| ≤ c_k`. Then for every density
matrix `ρ` on `(A × B) × R` and all POVMs `P θ`, `Q θ` of the two attackers,
`Σ_θ Tr(Π^θ ρ) ≤ Σ_k c_k`. -/
theorem sum_effectScore_guessOp_le_of_latin (u : Θ → X → R → ℂ)
    (hu : ∀ θ x x', star (u θ x) ⬝ᵥ u θ x' = if x = x' then 1 else 0)
    (π : Θ → Equiv.Perm Θ) (hπ : ∀ θ, Function.Injective fun k => π k θ) (c : Θ → ℝ)
    (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k θ x y, ‖star (u θ x) ⬝ᵥ u (π k θ) y‖ ≤ c k)
    (P : Θ → FinitePOVM A X) (Q : Θ → FinitePOVM B X)
    {ρ : Matrix ((A × B) × R) ((A × B) × R) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ θ, effectScore (guessOp (fun x => pureState (u θ x)) (P θ) (Q θ)) ρ ≤ ∑ k, c k := by
  have hv : ∀ θ y, star (u θ y) ⬝ᵥ u θ y = 1 := fun θ y => by rw [hu]; simp
  have h := MoE.re_trace_mul_le_opNorm
    (∑ θ, guessOp (fun x => pureState (u θ x)) (P θ) (Q θ)) hρ hρ1
  rw [Finset.sum_mul, trace_sum, Complex.re_sum] at h
  refine h.trans (MoE.opNorm_sum_le_of_latin _
    (fun θ => posSemidef_guessOp (fun _ => posSemidef_vecMulVec_self_star _) (P θ) (Q θ)) π hπ c
    fun k θ => ?_)
  exact opNorm_msqrt_guessOp_mul_msqrt_guessOp_le (hu θ) (hv (π k θ)) (hc0 k) (hc k θ) _ _ _ _

end Latin

/-! ### Product vectors -/

section Product

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The product vector `⊗_i |a_i⟩` on `ι → α`. -/
def prodVec (a : ι → α → ℂ) : (ι → α) → ℂ := fun r => ∏ i, a i (r i)

/-- `⟨⊗_i a_i | ⊗_i b_i⟩ = Π_i ⟨a_i|b_i⟩`. -/
theorem star_prodVec_dotProduct (a b : ι → α → ℂ) :
    star (prodVec a) ⬝ᵥ prodVec b = ∏ i, star (a i) ⬝ᵥ b i := by
  simp only [dotProduct, prodVec, Pi.star_apply, star_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.prod_mul_distrib]

end Product

/-! ### `n` parallel BB84 rounds -/

section Qubit

theorem star_qubitBasis_dotProduct (θ : Bool) (a b : Fin 2) :
    star (qubitBasis θ a) ⬝ᵥ qubitBasis θ b = if a = b then 1 else 0 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  cases θ <;> fin_cases a <;> fin_cases b <;>
    simp [qubitBasis, compVec, hadVec, dotProduct, Fin.sum_univ_two, hs] <;>
    linear_combination 2 * h

/-- `|⟨θ_a|θ'_b⟩| ≤ 1` in the same basis and `= 1/√2` in different bases. -/
theorem norm_star_qubitBasis_dotProduct_le (θ θ' : Bool) (a b : Fin 2) :
    ‖star (qubitBasis θ a) ⬝ᵥ qubitBasis θ' b‖ ≤ if θ = θ' then 1 else (Real.sqrt 2)⁻¹ := by
  by_cases h : θ = θ'
  · subst h
    rw [star_qubitBasis_dotProduct]
    split_ifs <;> simp_all
  · simp only [h, ↓reduceIte]
    cases θ <;> cases θ'
    · exact absurd rfl h
    · exact (norm_star_compVec_dotProduct_hadVec a b).le
    · rw [star_dotProduct, norm_star]
      exact (norm_star_compVec_dotProduct_hadVec b a).le
    · exact absurd rfl h

end Qubit

section Parallel

variable {n : ℕ}

/-- **The `n`-round BB84 vector** `|x^θ⟩ = ⊗_i H^{θ_i} |x_i⟩` on the referee's `n` qubits. -/
noncomputable def parallelBB84Vec (θ : Fin n → Bool) (x : Fin n → Fin 2) :
    (Fin n → Fin 2) → ℂ :=
  prodVec fun i => qubitBasis (θ i) (x i)

theorem star_parallelBB84Vec_dotProduct (θ θ' : Fin n → Bool) (x y : Fin n → Fin 2) :
    star (parallelBB84Vec θ x) ⬝ᵥ parallelBB84Vec θ' y =
      ∏ i, star (qubitBasis (θ i) (x i)) ⬝ᵥ qubitBasis (θ' i) (y i) :=
  star_prodVec_dotProduct _ _

/-- Each `{|x^θ⟩}_x` is an orthonormal basis. -/
theorem star_parallelBB84Vec_dotProduct_self (θ : Fin n → Bool) (x x' : Fin n → Fin 2) :
    star (parallelBB84Vec θ x) ⬝ᵥ parallelBB84Vec θ x' = if x = x' then 1 else 0 := by
  rw [star_parallelBB84Vec_dotProduct]
  simp only [star_qubitBasis_dotProduct]
  by_cases h : x = x'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

/-- **Bitwise XOR** of basis strings, a permutation of `Fin n → Bool`. -/
def xorPerm (k : Fin n → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun θ i := xor (θ i) (k i)
  invFun θ i := xor (θ i) (k i)
  left_inv θ := by ext i; simp
  right_inv θ := by ext i; simp

theorem xorPerm_apply (k θ : Fin n → Bool) (i : Fin n) : xorPerm k θ i = xor (θ i) (k i) := rfl

theorem xorPerm_injective (θ : Fin n → Bool) : Function.Injective fun k => xorPerm k θ := by
  intro k k' h
  ext i
  have := congrFun h i
  simp only [xorPerm_apply] at this
  cases hθ : θ i <;> cases hk : k i <;> cases hk' : k' i <;> simp_all

/-- `c_k = (1/√2)^{|k|}`. -/
noncomputable def xorOverlap (k : Fin n → Bool) : ℝ := ∏ i, if k i then (Real.sqrt 2)⁻¹ else 1

theorem xorOverlap_nonneg (k : Fin n → Bool) : 0 ≤ xorOverlap k :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> positivity

/-- **The BB84 overlap** `|⟨x^θ|y^{θ ⊕ k}⟩| ≤ (1/√2)^{|k|}`. -/
theorem norm_star_parallelBB84Vec_dotProduct_le (k θ : Fin n → Bool) (x y : Fin n → Fin 2) :
    ‖star (parallelBB84Vec θ x) ⬝ᵥ parallelBB84Vec (xorPerm k θ) y‖ ≤ xorOverlap k := by
  rw [star_parallelBB84Vec_dotProduct, norm_prod, xorOverlap]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  refine (norm_star_qubitBasis_dotProduct_le _ _ _ _).trans (le_of_eq ?_)
  rw [xorPerm_apply]
  cases θ i <;> cases k i <;> simp

/-- `Σ_k (1/√2)^{|k|} = (1 + 1/√2)^n`. -/
theorem sum_xorOverlap : ∑ k : Fin n → Bool, xorOverlap k = (1 + (Real.sqrt 2)⁻¹) ^ n := by
  simp only [xorOverlap]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then (Real.sqrt 2)⁻¹ else (1 : ℝ))]
  simp [add_comm]

/-- **The `n`-round BB84 winning operator** `Π^θ = Σ_x (P_x ⊗ Q_x) ⊗ |x^θ⟩⟨x^θ|`. -/
noncomputable def parallelBB84GuessOp {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) :
    Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ :=
  guessOp (fun x => pureState (parallelBB84Vec θ x)) P Q

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **TFKW `th:perfect` (upper bound), any state and POVMs**: for every density matrix on
`(A × B) × R`, `R` the referee's `n` qubits, and arbitrary POVMs with outcomes `{0,1}^n` chosen
separately for each basis string, `Σ_θ Tr(Π^θ ρ) ≤ (1 + 1/√2)^n`. -/
theorem parallelBB84Score_sum_le {ρ : Matrix ((A × B) × (Fin n → Fin 2))
    ((A × B) × (Fin n → Fin 2)) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) :
    ∑ θ, effectScore (parallelBB84GuessOp θ (P θ) (Q θ)) ρ ≤ (1 + (Real.sqrt 2)⁻¹) ^ n := by
  rw [← sum_xorOverlap]
  exact sum_effectScore_guessOp_le_of_latin parallelBB84Vec
    star_parallelBB84Vec_dotProduct_self xorPerm xorPerm_injective xorOverlap
    xorOverlap_nonneg (fun k θ x y => norm_star_parallelBB84Vec_dotProduct_le k θ x y) P Q hρ hρ1

theorem beta_pow_eq (n : ℕ) : beta ^ n = (1 + (Real.sqrt 2)⁻¹) ^ n / 2 ^ n := by
  rw [beta, div_pow]

/-- **The uniform-basis winning probability of `n` parallel BB84 rounds is at most `β^n`.** -/
theorem parallelBB84Score_mean_le {ρ : Matrix ((A × B) × (Fin n → Fin 2))
    ((A × B) × (Fin n → Fin 2)) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) :
    (∑ θ, effectScore (parallelBB84GuessOp θ (P θ) (Q θ)) ρ) / 2 ^ n ≤ beta ^ n := by
  rw [beta_pow_eq]
  exact div_le_div_of_nonneg_right (parallelBB84Score_sum_le hρ hρ1 P Q) (by positivity)

end Parallel

/-! ### Imperfect guessing (TFKW `th:gen` with `γ > 0`, `eq:error`) -/

section Robust

variable {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A POVM with outcomes relabelled by the error pattern `k`: `a ↦ P_{a + k}` (bitwise XOR). -/
def shiftPOVM {C : Type} [Fintype C] [DecidableEq C] (P : FinitePOVM C (Fin n → Fin 2))
    (k : Fin n → Fin 2) : FinitePOVM C (Fin n → Fin 2) where
  effect a := P.effect (a + k)
  positive a := P.positive _
  normalized := by
    rw [← P.normalized]
    exact Equiv.sum_comp (Equiv.addRight k) P.effect

/-- Sums over a Hamming ball are sums over error patterns: `a₁ = a + k`. -/
theorem sum_filter_hammingDist_le {M : Type} [AddCommMonoid M] (a : Fin n → Fin 2) (r : ℕ)
    (g : (Fin n → Fin 2) → M) :
    ∑ a₁ ∈ Finset.univ.filter (fun a₁ => hammingDist a a₁ ≤ r), g a₁ =
      ∑ k ∈ errorPatterns n r, g (a + k) := by
  refine Finset.sum_nbij' (fun a₁ => -a + a₁) (fun k => a + k) ?_ ?_ ?_ ?_ ?_
  · intro a₁ ha₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hammingDist_eq_hammingNorm] at ha₁
    exact mem_errorPatterns.mpr ha₁
  · intro k hk
    have hk' := mem_errorPatterns.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingDist_eq_hammingNorm,
      neg_add_cancel_left]
    exact hk'
  · intro a₁ _
    simp
  · intro k _
    simp
  · intro a₁ _
    simp

/-- **TFKW's imperfect-guessing winning operator** (`Q^n_{γ,γ'}`): the referee's outcome `a`
in basis `θ`, the first attacker's guess within Hamming distance `r` and the second's within `r'`:
`A^θ = Σ_a (Σ_{d(a,a₁) ≤ r} Σ_{d(a,a₂) ≤ r'} P_{a₁} ⊗ Q_{a₂}) ⊗ |a^θ⟩⟨a^θ|`. -/
noncomputable def robustBB84GuessOp (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) (r r' : ℕ) :
    Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ :=
  ∑ a, (∑ a₁ ∈ Finset.univ.filter (fun a₁ => hammingDist a a₁ ≤ r),
    ∑ a₂ ∈ Finset.univ.filter (fun a₂ => hammingDist a a₂ ≤ r'), P.effect a₁ ⊗ₖ Q.effect a₂) ⊗ₖ
      pureState (parallelBB84Vec θ a)

/-- **The common-answer operator of Escolà-Farràs–Speelman** (`eq:w_S`, TFKW's `Q^n_γ`): both
attackers answer the same string `a'` within Hamming distance `r` of the referee's outcome. -/
noncomputable def sameAnswerBB84GuessOp (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) (r : ℕ) :
    Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ :=
  ∑ a, (∑ a' ∈ Finset.univ.filter (fun a' => hammingDist a a' ≤ r),
    P.effect a' ⊗ₖ Q.effect a') ⊗ₖ pureState (parallelBB84Vec θ a)

/-- The imperfect-guessing operator is a sum of perfect-guessing operators of shifted POVMs. -/
theorem robustBB84GuessOp_eq_sum (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) (r r' : ℕ) :
    robustBB84GuessOp θ P Q r r' = ∑ k ∈ errorPatterns n r, ∑ k' ∈ errorPatterns n r',
      parallelBB84GuessOp θ (shiftPOVM P k) (shiftPOVM Q k') := by
  simp only [robustBB84GuessOp, parallelBB84GuessOp, guessOp, shiftPOVM,
    sum_filter_hammingDist_le, sum_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

theorem sameAnswerBB84GuessOp_eq_sum (θ : Fin n → Bool) (P : FinitePOVM A (Fin n → Fin 2))
    (Q : FinitePOVM B (Fin n → Fin 2)) (r : ℕ) :
    sameAnswerBB84GuessOp θ P Q r = ∑ k ∈ errorPatterns n r,
      parallelBB84GuessOp θ (shiftPOVM P k) (shiftPOVM Q k) := by
  simp only [sameAnswerBB84GuessOp, parallelBB84GuessOp, guessOp, shiftPOVM,
    sum_filter_hammingDist_le, sum_kronecker]
  rw [Finset.sum_comm]

variable {ρ : Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ}

theorem effectScore_finsetSum {ι κ : Type} [Fintype κ] (s : Finset ι)
    (M : ι → Matrix κ κ ℂ) (σ : Matrix κ κ ℂ) :
    effectScore (∑ i ∈ s, M i) σ = ∑ i ∈ s, effectScore (M i) σ := by
  simp only [effectScore, Finset.sum_mul, trace_sum, Complex.re_sum]

/-- **TFKW `th:gen` with imperfect guessing**, any state and POVMs: if the first attacker may err
in at most `r` positions and the second in at most `r'`, then
`Σ_θ Tr(A^θ ρ) ≤ |B_r| |B_{r'}| (1 + 1/√2)^n`, `|B_r|` the number of error patterns. -/
theorem robustBB84Score_sum_le (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) (r r' : ℕ) :
    ∑ θ, effectScore (robustBB84GuessOp θ (P θ) (Q θ) r r') ρ ≤
      (errorPatterns n r).card * (errorPatterns n r').card * (1 + (Real.sqrt 2)⁻¹) ^ n := by
  simp only [robustBB84GuessOp_eq_sum, effectScore_finsetSum]
  rw [Finset.sum_comm]
  calc ∑ k ∈ errorPatterns n r, ∑ θ, ∑ k' ∈ errorPatterns n r',
        effectScore (parallelBB84GuessOp θ (shiftPOVM (P θ) k) (shiftPOVM (Q θ) k')) ρ
      = ∑ k ∈ errorPatterns n r, ∑ k' ∈ errorPatterns n r', ∑ θ,
        effectScore (parallelBB84GuessOp θ (shiftPOVM (P θ) k) (shiftPOVM (Q θ) k')) ρ :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ ∑ _k ∈ errorPatterns n r, ∑ _k' ∈ errorPatterns n r', (1 + (Real.sqrt 2)⁻¹) ^ n :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
          parallelBB84Score_sum_le hρ hρ1 _ _
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The common-answer version: `Σ_θ Tr(A^θ ρ) ≤ |B_r| (1 + 1/√2)^n`. -/
theorem sameAnswerBB84Score_sum_le (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) (r : ℕ) :
    ∑ θ, effectScore (sameAnswerBB84GuessOp θ (P θ) (Q θ) r) ρ ≤
      (errorPatterns n r).card * (1 + (Real.sqrt 2)⁻¹) ^ n := by
  simp only [sameAnswerBB84GuessOp_eq_sum, effectScore_finsetSum]
  rw [Finset.sum_comm]
  calc ∑ k ∈ errorPatterns n r, ∑ θ,
        effectScore (parallelBB84GuessOp θ (shiftPOVM (P θ) k) (shiftPOVM (Q θ) k)) ρ
      ≤ ∑ _k ∈ errorPatterns n r, (1 + (Real.sqrt 2)⁻¹) ^ n :=
        Finset.sum_le_sum fun k _ => parallelBB84Score_sum_le hρ hρ1 _ _
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Mean form: `2^{-n} Σ_θ Tr(A^θ ρ) ≤ |B_r| |B_{r'}| β^n`. -/
theorem robustBB84Score_mean_le (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) (r r' : ℕ) :
    (∑ θ, effectScore (robustBB84GuessOp θ (P θ) (Q θ) r r') ρ) / 2 ^ n ≤
      (errorPatterns n r).card * (errorPatterns n r').card * beta ^ n := by
  rw [beta_pow_eq, mul_div_assoc']
  exact div_le_div_of_nonneg_right (robustBB84Score_sum_le hρ hρ1 P Q r r') (by positivity)

theorem sameAnswerBB84Score_mean_le (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) (r : ℕ) :
    (∑ θ, effectScore (sameAnswerBB84GuessOp θ (P θ) (Q θ) r) ρ) / 2 ^ n ≤
      (errorPatterns n r).card * beta ^ n := by
  rw [beta_pow_eq, mul_div_assoc']
  exact div_le_div_of_nonneg_right (sameAnswerBB84Score_sum_le hρ hρ1 P Q r) (by positivity)

/-- **TFKW `eq:error`** (`|Θ| = 2`, `c = 1/2`): for error fractions `0 < γ, γ' ≤ 1/2` and
`r ≤ γ n`, `r' ≤ γ' n`, the winning probability is at most `(e^{h(γ) + h(γ')} β)^n`, `h` the
binary entropy in nats (`(2^{h₂(γ) + h₂(γ')} β)^n` in bits). -/
theorem robustBB84Score_mean_le_exp (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) {γ γ' : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 2) (hγ0' : 0 < γ') (hγ' : γ' ≤ 1 / 2) {r r' : ℕ} (hr : (r : ℝ) ≤ γ * n)
    (hr' : (r' : ℝ) ≤ γ' * n) :
    (∑ θ, effectScore (robustBB84GuessOp θ (P θ) (Q θ) r r') ρ) / 2 ^ n ≤
      (Real.exp (Real.binEntropy γ + Real.binEntropy γ') * beta) ^ n := by
  refine (robustBB84Score_mean_le hρ hρ1 P Q r r').trans ?_
  have h1 := card_errorPatterns_le_exp_binEntropy hγ0 hγ hr
  have h2 := card_errorPatterns_le_exp_binEntropy hγ0' hγ' hr'
  have hb : 0 ≤ beta ^ n := pow_nonneg (half_lt_beta.le.trans' (by norm_num)) n
  rw [mul_pow, ← Real.exp_nat_mul, mul_add, Real.exp_add]
  gcongr

/-- **The common-answer bound of `lemma:w_FS`**: `(e^{h(γ)} β)^n = λ_γ^n` for `r ≤ γ n`. -/
theorem sameAnswerBB84Score_mean_le_exp (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    {r : ℕ} (hr : (r : ℝ) ≤ γ * n) :
    (∑ θ, effectScore (sameAnswerBB84GuessOp θ (P θ) (Q θ) r) ρ) / 2 ^ n ≤
      (Real.exp (Real.binEntropy γ) * beta) ^ n := by
  refine (sameAnswerBB84Score_mean_le hρ hρ1 P Q r).trans ?_
  have h1 := card_errorPatterns_le_exp_binEntropy hγ0 hγ hr
  have hb : 0 ≤ beta ^ n := pow_nonneg (half_lt_beta.le.trans' (by norm_num)) n
  rw [mul_pow, ← Real.exp_nat_mul]
  gcongr

end Robust

/-! ### The product Breidbart attack and the MoE form -/

section Breidbart

variable {n : ℕ}

/-- `Tr(|u⟩⟨u| |w⟩⟨w|) = |⟨u|w⟩|²`. -/
theorem trace_pureState_mul_pureState_eq_ofReal {ι : Type} [Fintype ι] (u w : ι → ℂ) :
    trace (pureState u * pureState w) = ((‖star u ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
  have h : u ⬝ᵥ star w = star (star u ⬝ᵥ w) := by
    simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  rw [trace_pureState_mul_pureState, h, Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

/-- `|⟨θ_0|φ⟩|² = β` in both bases. -/
theorem norm_star_qubitBasis_zero_dotProduct_breidbartVec_sq (θ : Bool) :
    ‖star (qubitBasis θ 0) ⬝ᵥ breidbartVec‖ ^ 2 = beta := by
  have h := re_trace_bb84Effect_zero θ
  rwa [bb84Effect, trace_pureState_mul_pureState_eq_ofReal, Complex.ofReal_re] at h

/-- The product Breidbart vector `|φ⟩^{⊗n}`. -/
noncomputable def parallelBreidbartVec : (Fin n → Fin 2) → ℂ := prodVec fun _ => breidbartVec

/-- **Each basis string guesses `0…0` with probability `β^n`**: `|⟨0^θ|φ^{⊗n}⟩|² = β^n`. -/
theorem norm_star_parallelBB84Vec_zero_dotProduct_breidbart_sq (θ : Fin n → Bool) :
    ‖star (parallelBB84Vec θ 0) ⬝ᵥ parallelBreidbartVec‖ ^ 2 = beta ^ n := by
  rw [parallelBB84Vec, parallelBreidbartVec, star_prodVec_dotProduct, norm_prod,
    ← Finset.prod_pow]
  simp only [Pi.zero_apply, norm_star_qubitBasis_zero_dotProduct_breidbartVec_sq]
  simp

theorem star_parallelBreidbartVec_dotProduct_self :
    star (parallelBreidbartVec (n := n)) ⬝ᵥ parallelBreidbartVec = 1 := by
  rw [parallelBreidbartVec, star_prodVec_dotProduct]
  simp only [star_breidbartVec_dotProduct_self, Finset.prod_const_one]

/-- The deterministic POVM that always answers the all-zero string. -/
def constStringPOVM (C : Type) [Fintype C] [DecidableEq C] : FinitePOVM C (Fin n → Fin 2) where
  effect x := if x = 0 then 1 else 0
  positive x := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  normalized := by simp

/-- The product Breidbart state `|φ⟩⟨φ|^{⊗n}` on the referee, with trivial attacker systems. -/
noncomputable def parallelBreidbartState :
    Matrix ((Unit × Unit) × (Fin n → Fin 2)) ((Unit × Unit) × (Fin n → Fin 2)) ℂ :=
  ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ pureState parallelBreidbartVec

theorem posSemidef_parallelBreidbartState : (parallelBreidbartState (n := n)).PosSemidef :=
  (PosSemidef.one.kronecker PosSemidef.one).kronecker (posSemidef_vecMulVec_self_star _)

theorem trace_parallelBreidbartState : trace (parallelBreidbartState (n := n)) = 1 := by
  rw [parallelBreidbartState, trace_kronecker, trace_kronecker, pureState, trace_vecMulVec,
    dotProduct_comm, star_parallelBreidbartVec_dotProduct_self]
  simp

/-- **The product Breidbart attack** (TFKW, proof of `th:perfect`, repeated `n` times): on every
basis string it wins with probability `β^n`. -/
theorem effectScore_parallelBB84GuessOp_breidbart (θ : Fin n → Bool) :
    effectScore (parallelBB84GuessOp θ (constStringPOVM Unit) (constStringPOVM Unit))
      parallelBreidbartState = beta ^ n := by
  have hop : parallelBB84GuessOp θ (constStringPOVM Unit) (constStringPOVM Unit) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ
        pureState (parallelBB84Vec θ 0) := by
    rw [parallelBB84GuessOp, guessOp, Finset.sum_eq_single 0]
    · simp [constStringPOVM]
    · intro x _ hx
      simp [constStringPOVM, hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [effectScore, hop, parallelBreidbartState, ← mul_kronecker_mul, trace_kronecker,
    trace_pureState_mul_pureState_eq_ofReal,
    norm_star_parallelBB84Vec_zero_dotProduct_breidbart_sq, one_kronecker_one, Matrix.mul_one]
  simp only [trace_one, Fintype.card_prod, Fintype.card_unit, Nat.cast_one,
    one_mul, Complex.ofReal_re]

theorem effectScore_parallelBB84GuessOp_breidbart_mean :
    (∑ θ : Fin n → Bool, effectScore (parallelBB84GuessOp θ (constStringPOVM Unit)
      (constStringPOVM Unit)) parallelBreidbartState) / 2 ^ n = beta ^ n := by
  simp only [effectScore_parallelBB84GuessOp_breidbart, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- The `n`-round BB84 referee basis `{|x^θ⟩}` is complete. -/
theorem sum_pureState_parallelBB84Vec (θ : Fin n → Bool) :
    ∑ x, pureState (parallelBB84Vec θ x) = 1 := by
  ext r s
  have h : ∀ i, ∑ a, qubitBasis (θ i) a (r i) * star (qubitBasis (θ i) a (s i)) =
      if r i = s i then 1 else 0 := fun i => by
    have := congrFun (congrFun (pureState_qubitBasis_sum (θ i)) (r i)) (s i)
    simpa [Matrix.sum_apply, pureState, vecMulVec_apply, Matrix.one_apply] using this
  simp only [Matrix.sum_apply, pureState, vecMulVec_apply, parallelBB84Vec, prodVec,
    Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => qubitBasis (θ i) a (r i) * star (qubitBasis (θ i) a (s i)))]
  simp only [h, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs
    simp
  · simp only [hrs, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hrs
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

open NLQC.Core.MoE

/-- **The `n`-fold parallel repetition `G_BB84^{×n}`** of the BB84 monogamy game (TFKW): the
referee measures `n` qubits in the basis string `θ`. -/
noncomputable def parallelBB84MoEGame (n : ℕ) :
    MoEGame (Fin n → Fin 2) (Fin n → Bool) (Fin n → Fin 2) :=
  ⟨fun θ => rankOnePOVM (parallelBB84Vec θ) (sum_pureState_parallelBB84Vec θ)⟩

variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- **TFKW `th:perfect`, upper bound**: every MoE strategy (any state on `A ⊗ B ⊗ C`, arbitrary
POVMs) wins `G_BB84^{×n}` with probability at most `β^n`. -/
theorem pwin_parallelBB84MoEGame_le
    (S : MoEStrategy (Fin n → Fin 2) B C (Fin n → Bool) (Fin n → Fin 2)) :
    S.pwin (parallelBB84MoEGame n) ≤ beta ^ n := by
  have h := parallelBB84Score_mean_le (posSemidef_state_refereeLast S) (trace_state_refereeLast S)
    S.bob S.charlie
  rw [MoEStrategy.pwin]
  simp only [re_trace_winOp_eq_effectScore]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact h

/-- **The product Breidbart MoE strategy**: `|φ⟩^{⊗n}` for the referee, both players answer
`0…0`. -/
noncomputable def parallelBreidbartMoEStrategy :
    MoEStrategy (Fin n → Fin 2) Unit Unit (Fin n → Bool) (Fin n → Fin 2) where
  state := pureState parallelBreidbartVec ⊗ₖ (1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  state_psd := ((posSemidef_vecMulVec_self_star _).kronecker PosSemidef.one).kronecker
    PosSemidef.one
  state_trace := by
    rw [trace_kronecker, trace_kronecker, pureState, trace_vecMulVec, dotProduct_comm,
      star_parallelBreidbartVec_dotProduct_self]
    simp
  bob _ := constStringPOVM Unit
  charlie _ := constStringPOVM Unit

theorem pwin_parallelBreidbartMoEStrategy :
    (parallelBreidbartMoEStrategy (n := n)).pwin (parallelBB84MoEGame n) = beta ^ n := by
  rw [MoEStrategy.pwin]
  simp only [re_trace_winOp_eq_effectScore]
  have hst : (parallelBreidbartMoEStrategy (n := n)).state.submatrix
      (refereeLastEquiv (Fin n → Fin 2) Unit Unit) (refereeLastEquiv (Fin n → Fin 2) Unit Unit) =
        parallelBreidbartState := by
    ext ⟨⟨b, c⟩, r⟩ ⟨⟨b', c'⟩, r'⟩
    simp [parallelBreidbartMoEStrategy, parallelBreidbartState, refereeLastEquiv,
      kroneckerMap_apply]
  rw [hst, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  exact effectScore_parallelBB84GuessOp_breidbart_mean

/-- **TFKW `th:perfect`**: `p_win(G_BB84^{×n}) = (1/2 + 1/(2√2))^n = β^n`, the supremum over all
strategies attained by the product Breidbart strategy. -/
theorem parallelBB84MoE_value :
    (∀ {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (S : MoEStrategy (Fin n → Fin 2) B C (Fin n → Bool) (Fin n → Fin 2)),
        S.pwin (parallelBB84MoEGame n) ≤ beta ^ n) ∧
    (parallelBreidbartMoEStrategy (n := n)).pwin (parallelBB84MoEGame n) = beta ^ n :=
  ⟨fun S => pwin_parallelBB84MoEGame_le S, pwin_parallelBreidbartMoEStrategy⟩

end Breidbart

end NLQC.Core.BB84Game
