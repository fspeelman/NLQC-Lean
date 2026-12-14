module

public import NLQC.Core.Games.LossSixStateGame
public import NLQC.Math.AnticommutingGuess

@[expose] public section

/-!
# Guessing in orthogonal Bloch bases: the exact no-loss value
-/

namespace NLQC.Core.LossMultiBasis

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-! ### Pauli operators of Bloch vectors -/

/-- **The Pauli operator** `r · σ`. -/
noncomputable def blochSigmaOp (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := blochMatrix 0 r

theorem isHermitian_blochSigmaOp (r : Fin 3 → ℝ) : (blochSigmaOp r).IsHermitian :=
  isHermitian_blochMatrix 0 r

/-- `(r · σ)(s · σ) + (s · σ)(r · σ) = 2 (r · s) 1`. -/
theorem blochSigmaOp_mul_add_mul (r s : Fin 3 → ℝ) :
    blochSigmaOp r * blochSigmaOp s + blochSigmaOp s * blochSigmaOp r =
      ((2 * blochDot r s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochSigmaOp, blochMatrix, blochDot, Complex.ext_iff] <;> constructor <;> ring

theorem blochSigmaOp_mul_self {r : Fin 3 → ℝ} (hr : blochNormSq r = 1) :
    blochSigmaOp r * blochSigmaOp r = 1 := by
  have h := blochSigmaOp_mul_add_mul r r
  rw [blochDot_self, hr, ← two_smul ℂ (blochSigmaOp r * blochSigmaOp r)] at h
  have h2 := congrArg (fun M => (1 / 2 : ℂ) • M) h
  simp only [smul_smul] at h2
  norm_num at h2
  exact h2

theorem blochSigmaOp_anticomm {r s : Fin 3 → ℝ} (h : blochDot r s = 0) :
    blochSigmaOp r * blochSigmaOp s + blochSigmaOp s * blochSigmaOp r = 0 := by
  rw [blochSigmaOp_mul_add_mul, h]
  simp

/-- `E_a = (1 ± r · σ)/2`. -/
theorem blochBasis_eq_half (r : Fin 3 → ℝ) (a : Fin 2) :
    blochBasis r a = (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • blochSigmaOp r) := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [blochBasis, blochEffect, blochSigmaOp, blochMatrix, basisSign, Complex.ext_iff] <;> ring

/-! ### Two-outcome observables of a lossy POVM -/

section Obs

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **The observable** `A = P_0 - P_1` of a three-outcome POVM (`⊥` counts `0`). -/
noncomputable def answerObs (P : FinitePOVM A Answer) : Matrix A A ℂ :=
  P.effect (some 0) - P.effect (some 1)

theorem isHermitian_answerObs (P : FinitePOVM A Answer) : (answerObs P).IsHermitian :=
  (P.positive _).isHermitian.sub (P.positive _).isHermitian

theorem povm_sum_three (P : FinitePOVM A Answer) :
    P.effect (some 0) + P.effect (some 1) + P.effect none = 1 := by
  rw [← P.normalized, Fintype.sum_option, Fin.sum_univ_two]
  abel

/-- **The observable is a contraction**: `1 - A² ≥ 0`, from
`2(1 - A²) = (1 - A)(1 + A)(1 - A) + (1 + A)(1 - A)(1 + A)` with `1 ± A ≥ 0`. -/
theorem posSemidef_one_sub_answerObs_sq (P : FinitePOVM A Answer) :
    (1 - answerObs P * answerObs P).PosSemidef := by
  set M := answerObs P with hM
  have hMH : Mᴴ = M := (isHermitian_answerObs P).eq
  have hp : (1 + M).PosSemidef := by
    have h : 1 + M = (2 : ℂ) • P.effect (some 0) + P.effect none := by
      rw [← povm_sum_three P, hM, answerObs, two_smul]
      abel
    rw [h]
    exact ((P.positive _).smul (by norm_num)).add (P.positive _)
  have hm : (1 - M).PosSemidef := by
    have h : 1 - M = (2 : ℂ) • P.effect (some 1) + P.effect none := by
      rw [← povm_sum_three P, hM, answerObs, two_smul]
      abel
    rw [h]
    exact ((P.positive _).smul (by norm_num)).add (P.positive _)
  have hmH : (1 - M)ᴴ = 1 - M := by rw [conjTranspose_sub, conjTranspose_one, hMH]
  have hpH : (1 + M)ᴴ = 1 + M := by rw [conjTranspose_add, conjTranspose_one, hMH]
  have h1 := hp.conjTranspose_mul_mul_same (1 - M)
  have h2 := hm.conjTranspose_mul_mul_same (1 + M)
  rw [hmH] at h1
  rw [hpH] at h2
  have h : 1 - M * M = (1 / 2 : ℂ) • ((1 - M) * (1 + M) * (1 - M) + (1 + M) * (1 - M) * (1 + M)) :=
    by
    have e : (1 - M) * (1 + M) * (1 - M) + (1 + M) * (1 - M) * (1 + M) =
        (2 : ℂ) • (1 - M * M) := by
      rw [two_smul]
      noncomm_ring
    rw [e, smul_smul]
    norm_num
  rw [h]
  refine (h1.add h2).smul ?_
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact Complex.zero_le_real.mpr (by norm_num)

/-- **Kadison–Schwarz for a lossy POVM**: `A² ≤ P_0 + P_1`, from
`P_0 + P_1 - A² = (1 - A) P_0 (1 - A) + (1 + A) P_1 (1 + A) + A P_⊥ A`. -/
theorem posSemidef_answer_sub_answerObs_sq (P : FinitePOVM A Answer) :
    (P.effect (some 0) + P.effect (some 1) - answerObs P * answerObs P).PosSemidef := by
  set M := answerObs P with hM
  have hMH : Mᴴ = M := (isHermitian_answerObs P).eq
  have h : P.effect (some 0) + P.effect (some 1) - M * M =
      (1 - M)ᴴ * P.effect (some 0) * (1 - M) + (1 + M)ᴴ * P.effect (some 1) * (1 + M) +
        Mᴴ * P.effect none * M := by
    have e : (1 - M) * P.effect (some 0) * (1 - M) + (1 + M) * P.effect (some 1) * (1 + M) +
        M * P.effect none * M = P.effect (some 0) + P.effect (some 1) - M * M +
          M * (P.effect (some 0) + P.effect (some 1) + P.effect none - 1) * M := by
      rw [hM, answerObs]
      noncomm_ring
    rw [conjTranspose_sub, conjTranspose_add, conjTranspose_one, hMH, e, povm_sum_three P,
      sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [h]
  exact (((P.positive _).conjTranspose_mul_mul_same _).add
    ((P.positive _).conjTranspose_mul_mul_same _)).add ((P.positive _).conjTranspose_mul_mul_same _)

end Obs

/-! ### The reduction to observables -/

section Reduction

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Alice's observable on `(A × B) × R`. -/
noncomputable def answerObsA (P : FinitePOVM A Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  (answerObs P ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Bob's observable on `(A × B) × R`. -/
noncomputable def answerObsB (Q : FinitePOVM B Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ answerObs Q) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The referee's operator on `(A × B) × R`. -/
noncomputable def refObs (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ S

/-- **The reduction to observables**: for `E_a = (1 ± S)/2`,
`4 Σ_a (P_a ⊗ Q_a) ⊗ E_a ≤ 1 + A B + (A + B) S` whenever `1 ± S ≥ 0`. The difference is
`(P_⊥ ⊗ Q_0) ⊗ (1 + S) + (P_⊥ ⊗ Q_1) ⊗ (1 - S) + (P_⊥ ⊗ Q_⊥) ⊗ 1 + (P_0 ⊗ Q_⊥) ⊗ (1 + S) +
(P_1 ⊗ Q_⊥) ⊗ (1 - S)`: answering `⊥` only loses. -/
theorem posSemidef_corrOp_le_obs {S : Matrix (Fin 2) (Fin 2) ℂ} (hSp : (1 + S).PosSemidef)
    (hSm : (1 - S).PosSemidef) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    (1 + answerObsA P * answerObsB Q + (answerObsA P + answerObsB Q) * refObs S -
      (4 : ℂ) • corrOp (fun a => (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • S)) P Q).PosSemidef :=
  by
  set P0 := P.effect (some 0)
  set P1 := P.effect (some 1)
  set P2 := P.effect none
  set Q0 := Q.effect (some 0)
  set Q1 := Q.effect (some 1)
  set Q2 := Q.effect none
  have hP : (1 : Matrix A A ℂ) = P0 + P1 + P2 := (povm_sum_three P).symm
  have hQ : (1 : Matrix B B ℂ) = Q0 + Q1 + Q2 := (povm_sum_three Q).symm
  have h : 1 + answerObsA P * answerObsB Q + (answerObsA P + answerObsB Q) * refObs S -
      (4 : ℂ) • corrOp (fun a => (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • S)) P Q =
      (P2 ⊗ₖ Q0) ⊗ₖ (1 + S) + (P2 ⊗ₖ Q1) ⊗ₖ (1 - S) + (P2 ⊗ₖ Q2) ⊗ₖ 1 +
        (P0 ⊗ₖ Q2) ⊗ₖ (1 + S) + (P1 ⊗ₖ Q2) ⊗ₖ (1 - S) := by
    have hone : (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) =
        ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [one_kronecker_one, one_kronecker_one]
    simp only [answerObsA, answerObsB, refObs, corrOp, Fin.sum_univ_two, answerObs,
      ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul]
    rw [hone]
    rw [hP, hQ]
    ext ⟨⟨i, j⟩, r⟩ ⟨⟨i', j'⟩, r'⟩
    simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, basisSign, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [h]
  have k := fun (M : Matrix A A ℂ) (N : Matrix B B ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hG : G.PosSemidef) => posSemidef_kron3 hM hN hG
  exact ((((k _ _ _ (P.positive _) (Q.positive _) hSp).add
    (k _ _ _ (P.positive _) (Q.positive _) hSm)).add
    (k _ _ _ (P.positive _) (Q.positive _) PosSemidef.one)).add
    (k _ _ _ (P.positive _) (Q.positive _) hSp)).add
    (k _ _ _ (P.positive _) (Q.positive _) hSm)

/-- **The lossy reduction**: for `E_a = (1 ± S)/2`, `c ≥ 0` and `4λ ≤ 1 + 2c`,
`4 Σ_a (P_a ⊗ Q_a) ⊗ E_a + 4λ (P_⊥ ⊗ Q_⊥) ⊗ 1 ≤ 1 + A B + (A + B) S + c ((1 - A²) + (1 - B²))`:
the contraction slack `1 - A² ≥ P_⊥` (`posSemidef_answer_sub_answerObs_sq`) pays for the loss
weight. -/
theorem posSemidef_lossOp_le_obs {S : Matrix (Fin 2) (Fin 2) ℂ} (hSp : (1 + S).PosSemidef)
    (hSm : (1 - S).PosSemidef) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) {c lam : ℝ}
    (hc : 0 ≤ c) (hcl : 4 * lam ≤ 1 + 2 * c) :
    (1 + answerObsA P * answerObsB Q + (answerObsA P + answerObsB Q) * refObs S +
      (c : ℂ) • ((1 - answerObsA P * answerObsA P) + (1 - answerObsB Q * answerObsB Q)) -
      (4 : ℂ) • corrOp (fun a => (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • S)) P Q -
      ((4 * lam : ℝ) : ℂ) • bothOp P Q).PosSemidef := by
  set P0 := P.effect (some 0)
  set P1 := P.effect (some 1)
  set P2 := P.effect none
  set Q0 := Q.effect (some 0)
  set Q1 := Q.effect (some 1)
  set Q2 := Q.effect none
  set KA := P0 + P1 - answerObs P * answerObs P with hKA
  set KB := Q0 + Q1 - answerObs Q * answerObs Q with hKB
  have hP : (1 : Matrix A A ℂ) = P0 + P1 + P2 := (povm_sum_three P).symm
  have hQ : (1 : Matrix B B ℂ) = Q0 + Q1 + Q2 := (povm_sum_three Q).symm
  have hAA : answerObs P * answerObs P = P0 + P1 - KA := by rw [hKA, sub_sub_cancel]
  have hBB : answerObs Q * answerObs Q = Q0 + Q1 - KB := by rw [hKB, sub_sub_cancel]
  have h : 1 + answerObsA P * answerObsB Q + (answerObsA P + answerObsB Q) * refObs S +
      (c : ℂ) • ((1 - answerObsA P * answerObsA P) + (1 - answerObsB Q * answerObsB Q)) -
      (4 : ℂ) • corrOp (fun a => (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • S)) P Q -
      ((4 * lam : ℝ) : ℂ) • bothOp P Q =
      (P2 ⊗ₖ Q0) ⊗ₖ (((1 + c : ℝ) : ℂ) • 1 + S) + (P2 ⊗ₖ Q1) ⊗ₖ (((1 + c : ℝ) : ℂ) • 1 - S) +
        (P0 ⊗ₖ Q2) ⊗ₖ (((1 + c : ℝ) : ℂ) • 1 + S) + (P1 ⊗ₖ Q2) ⊗ₖ (((1 + c : ℝ) : ℂ) • 1 - S) +
        (P2 ⊗ₖ Q2) ⊗ₖ (((1 + 2 * c - 4 * lam : ℝ) : ℂ) • 1) +
        (c : ℂ) • ((KA ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((1 : Matrix A A ℂ) ⊗ₖ KB) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hone : (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) =
        ((1 : Matrix A A ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [one_kronecker_one, one_kronecker_one]
    simp only [answerObsA, answerObsB, refObs, corrOp, bothOp, Fin.sum_univ_two,
      ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul]
    rw [hAA, hBB]
    simp only [answerObs]
    rw [hone, hP, hQ]
    ext ⟨⟨i, j⟩, r⟩ ⟨⟨i', j'⟩, r'⟩
    simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, basisSign, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [h]
  have k := fun (M : Matrix A A ℂ) (N : Matrix B B ℂ) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hG : G.PosSemidef) => posSemidef_kron3 hM hN hG
  have hc1 : (0 : ℂ) ≤ ((c : ℝ) : ℂ) := Complex.zero_le_real.mpr hc
  have hI : ∀ t : ℝ, 0 ≤ t → (((t : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    fun t ht => PosSemidef.one.smul (Complex.zero_le_real.mpr ht)
  have hp : ((((1 + c : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + S).PosSemidef := by
    have : (((1 + c : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + S =
        ((c : ℝ) : ℂ) • 1 + (1 + S) := by push_cast; module
    rw [this]
    exact (hI c hc).add hSp
  have hm : ((((1 + c : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S).PosSemidef := by
    have : (((1 + c : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S =
        ((c : ℝ) : ℂ) • 1 + (1 - S) := by push_cast; module
    rw [this]
    exact (hI c hc).add hSm
  exact (((((k _ _ _ (P.positive _) (Q.positive _) hp).add
    (k _ _ _ (P.positive _) (Q.positive _) hm)).add
    (k _ _ _ (P.positive _) (Q.positive _) hp)).add
    (k _ _ _ (P.positive _) (Q.positive _) hm)).add
    (k _ _ _ (P.positive _) (Q.positive _) (hI _ (by linarith)))).add
    (((k _ _ _ (posSemidef_answer_sub_answerObs_sq P) PosSemidef.one PosSemidef.one).add
      (k _ _ _ PosSemidef.one (posSemidef_answer_sub_answerObs_sq Q) PosSemidef.one)).smul hc1)

end Reduction

/-! ### The bound for orthogonal Bloch bases -/

section Bound

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
  [DecidableEq X]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] in
theorem isHermitian_kron3_obs {R : Type} {M : Matrix A A ℂ} {N : Matrix B B ℂ}
    {G : Matrix R R ℂ} (hM : M.IsHermitian) (hN : N.IsHermitian) (hG : G.IsHermitian) :
    ((M ⊗ₖ N) ⊗ₖ G).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker, hM.eq, hN.eq, hG.eq]

theorem posSemidef_one_add_smul_blochSigmaOp {r : Fin 3 → ℝ} (hr : blochNormSq r = 1) (a : Fin 2) :
    (1 + ((basisSign a : ℝ) : ℂ) • blochSigmaOp r).PosSemidef := by
  have h := (isEffect_blochBasis hr.le a).1
  rw [blochBasis_eq_half] at h
  have h2 := h.smul (show (0 : ℂ) ≤ 2 by norm_num)
  rwa [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul] at h2

/-- **The Loewner bound for orthogonal Bloch bases**: for pairwise orthogonal unit Bloch vectors
`r_x` (`m = |X|`, `r² = m`, `m ≤ 2r + 2`), `Σ_x Σ_a (P^x_a ⊗ Q^x_a) ⊗ E^x_a ≤ ((m + r)/2) · 1`. -/
theorem posSemidef_sum_corrOp_le_of_orthogonal (r : X → Fin 3 → ℝ)
    (hr : ∀ x, blochNormSq (r x) = 1) (horth : ∀ x y, x ≠ y → blochDot (r x) (r y) = 0)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer) {t : ℝ} (ht : 0 < t)
    (htm : t ^ 2 = Fintype.card X) (hm : (Fintype.card X : ℝ) ≤ 2 * t + 2) :
    ((((Fintype.card X + t) / 2 : ℝ) : ℂ) • (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) -
      ∑ x, corrOp (blochBasis (r x)) (P x) (Q x)).PosSemidef := by
  set a : X → Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ := fun x => answerObsA (P x)
  set b : X → Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ := fun x => answerObsB (Q x)
  set s : X → Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ := fun x => refObs (blochSigmaOp (r x))
  have hmain := posSemidef_anticommuting_guess a b s
    (fun x => isHermitian_kron3_obs (isHermitian_answerObs _) isHermitian_one isHermitian_one)
    (fun x => isHermitian_kron3_obs isHermitian_one (isHermitian_answerObs _) isHermitian_one)
    (fun x => isHermitian_kron3_obs isHermitian_one isHermitian_one (isHermitian_blochSigmaOp _))
    (fun x => by
      have h : (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) - a x * a x =
          ((1 - answerObs (P x) * answerObs (P x)) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [a, answerObsA, ← mul_kronecker_mul, Matrix.mul_one, mBasis_sub_kronecker,
          one_kronecker_one]
      rw [h]
      exact posSemidef_kron3 (posSemidef_one_sub_answerObs_sq _) PosSemidef.one PosSemidef.one)
    (fun x => by
      have h : (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) - b x * b x =
          ((1 : Matrix A A ℂ) ⊗ₖ (1 - answerObs (Q x) * answerObs (Q x))) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [b, answerObsB, ← mul_kronecker_mul, Matrix.mul_one, mBasis_kronecker_sub,
          mBasis_sub_kronecker, one_kronecker_one]
      rw [h]
      exact posSemidef_kron3 PosSemidef.one (posSemidef_one_sub_answerObs_sq _) PosSemidef.one)
    (fun x y => by simp only [a, b, answerObsA, answerObsB, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun x y => by simp only [a, s, answerObsA, refObs, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun x y => by simp only [b, s, answerObsB, refObs, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun x => by simp only [s, refObs, ← mul_kronecker_mul, Matrix.mul_one,
      blochSigmaOp_mul_self (hr x), one_kronecker_one])
    (fun x y hxy => by
      simp only [s, refObs, ← mul_kronecker_mul, Matrix.mul_one, ← kronecker_add,
        blochSigmaOp_anticomm (horth x y hxy), kronecker_zero])
    ht htm hm
  have hred : ∀ x, (1 + a x * b x + (a x + b x) * s x -
      (4 : ℂ) • corrOp (blochBasis (r x)) (P x) (Q x)).PosSemidef := fun x => by
    have hE : blochBasis (r x) =
        fun a => (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • blochSigmaOp (r x)) := by
      funext a
      exact blochBasis_eq_half _ a
    rw [hE]
    have hp := posSemidef_one_add_smul_blochSigmaOp (hr x) 0
    have hm' := posSemidef_one_add_smul_blochSigmaOp (hr x) 1
    simp only [basisSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul] at hp hm'
    rw [← sub_eq_add_neg] at hm'
    exact posSemidef_corrOp_le_obs hp hm' (P x) (Q x)
  have hsum := hmain.add (posSemidef_sum Finset.univ fun x _ => hred x)
  have h4 : (0 : ℂ) ≤ (1 / 4 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  convert hsum.smul h4 using 1
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum]
  push_cast
  module

/-- **The lossy Loewner bound for orthogonal Bloch bases**: with loss weight `λ`,
`4λ ≤ 2 + 1/r` (`r² = m`, `m ≤ 2r + 2`),
`Σ_x (Σ_a (P^x_a ⊗ Q^x_a) ⊗ E^x_a + λ (P^x_⊥ ⊗ Q^x_⊥) ⊗ 1) ≤ ((m + r)/2) · 1`. -/
theorem posSemidef_sum_lossOp_le_of_orthogonal (r : X → Fin 3 → ℝ)
    (hr : ∀ x, blochNormSq (r x) = 1) (horth : ∀ x y, x ≠ y → blochDot (r x) (r y) = 0)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer) {t : ℝ} (ht : 0 < t)
    (htm : t ^ 2 = Fintype.card X) (hm : (Fintype.card X : ℝ) ≤ 2 * t + 2) {lam : ℝ}
    (hlam : 4 * lam ≤ 2 + 1 / t) :
    ((((Fintype.card X + t) / 2 : ℝ) : ℂ) • (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) -
      ∑ x, (corrOp (blochBasis (r x)) (P x) (Q x) + (lam : ℂ) • bothOp (P x) (Q x))).PosSemidef :=
  by
  set a : X → Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ := fun x => answerObsA (P x)
  set b : X → Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ := fun x => answerObsB (Q x)
  set s : X → Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ := fun x => refObs (blochSigmaOp (r x))
  set c : ℝ := (t + 1) / (2 * t) with hcdef
  have hmain := posSemidef_anticommuting_guess_slack a b s
    (fun x => isHermitian_kron3_obs (isHermitian_answerObs _) isHermitian_one isHermitian_one)
    (fun x => isHermitian_kron3_obs isHermitian_one (isHermitian_answerObs _) isHermitian_one)
    (fun x => isHermitian_kron3_obs isHermitian_one isHermitian_one (isHermitian_blochSigmaOp _))
    (fun x y => by simp only [a, b, answerObsA, answerObsB, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun x y => by simp only [a, s, answerObsA, refObs, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun x y => by simp only [b, s, answerObsB, refObs, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul])
    (fun x => by simp only [s, refObs, ← mul_kronecker_mul, Matrix.mul_one,
      blochSigmaOp_mul_self (hr x), one_kronecker_one])
    (fun x y hxy => by
      simp only [s, refObs, ← mul_kronecker_mul, Matrix.mul_one, ← kronecker_add,
        blochSigmaOp_anticomm (horth x y hxy), kronecker_zero])
    ht htm hm
  rw [← hcdef] at hmain
  have hc : 0 ≤ c := by positivity
  have hcl : 4 * lam ≤ 1 + 2 * c := by
    have : 1 + 2 * c = 2 + 1 / t := by
      rw [hcdef]
      field_simp
      ring
    linarith
  have hred : ∀ x, (1 + a x * b x + (a x + b x) * s x +
      (c : ℂ) • ((1 - a x * a x) + (1 - b x * b x)) -
      (4 : ℂ) • corrOp (blochBasis (r x)) (P x) (Q x) -
      ((4 * lam : ℝ) : ℂ) • bothOp (P x) (Q x)).PosSemidef := fun x => by
    have hE : blochBasis (r x) =
        fun a => (1 / 2 : ℂ) • (1 + ((basisSign a : ℝ) : ℂ) • blochSigmaOp (r x)) := by
      funext a
      exact blochBasis_eq_half _ a
    rw [hE]
    have hp := posSemidef_one_add_smul_blochSigmaOp (hr x) 0
    have hm' := posSemidef_one_add_smul_blochSigmaOp (hr x) 1
    simp only [basisSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul] at hp hm'
    rw [← sub_eq_add_neg] at hm'
    exact posSemidef_lossOp_le_obs hp hm' (P x) (Q x) hc hcl
  have hsum := hmain.add (posSemidef_sum Finset.univ fun x _ => hred x)
  have h4 : (0 : ℂ) ≤ (1 / 4 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  convert hsum.smul h4 using 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  push_cast
  module

/-- **The guessing bound for orthogonal Bloch bases**: for every state and all POVMs,
`Σ_x Pr_x[Correct] ≤ (m + √m)/2` (`m = |X| ≤ 3` pairwise orthogonal unit Bloch vectors). -/
theorem sum_corr_le_of_orthogonal (r : X → Fin 3 → ℝ) (hr : ∀ x, blochNormSq (r x) = 1)
    (horth : ∀ x y, x ≠ y → blochDot (r x) (r y) = 0) (hX : Fintype.card X ≤ 3)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, corr (blochBasis (r x)) (P x) (Q x) ρ ≤
      (Fintype.card X + Real.sqrt (Fintype.card X)) / 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp h0
    simp
  have hm0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast hpos
  have ht : 0 < Real.sqrt (Fintype.card X) := Real.sqrt_pos.mpr hm0
  have htm : Real.sqrt (Fintype.card X) ^ 2 = Fintype.card X := Real.sq_sqrt hm0.le
  have hm : (Fintype.card X : ℝ) ≤ 2 * Real.sqrt (Fintype.card X) + 2 := by
    have h3 : (Fintype.card X : ℝ) ≤ 3 := by exact_mod_cast hX
    nlinarith [Real.sqrt_nonneg (Fintype.card X : ℝ)]
  have h := effectScore_nonneg
    (posSemidef_sum_corrOp_le_of_orthogonal r hr horth P Q ht htm hm) hρ
  rw [effectScore_sub, effectScore_sum, effectScore_smul, effectScore_one hρ1] at h
  simp only [corr] at *
  linarith

/-- **The lossy guessing bound for orthogonal Bloch bases**: for every state and all POVMs and
`4λ ≤ 2 + 1/√m` (`m = |X| ≤ 3`), `Σ_x Pr_x[Correct] + λ Σ_x Pr_x[⊥] ≤ (m + √m)/2`. -/
theorem sum_corr_add_lam_both_le_of_orthogonal (r : X → Fin 3 → ℝ)
    (hr : ∀ x, blochNormSq (r x) = 1) (horth : ∀ x y, x ≠ y → blochDot (r x) (r y) = 0)
    (hX : Fintype.card X ≤ 3) (hX0 : 0 < Fintype.card X) (P : X → FinitePOVM A Answer)
    (Q : X → FinitePOVM B Answer) {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {lam : ℝ}
    (hlam : 4 * lam ≤ 2 + 1 / Real.sqrt (Fintype.card X)) :
    ∑ x, corr (blochBasis (r x)) (P x) (Q x) ρ + lam * ∑ x, lossBoth (P x) (Q x) ρ ≤
      (Fintype.card X + Real.sqrt (Fintype.card X)) / 2 := by
  have hm0 : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX0
  have ht : 0 < Real.sqrt (Fintype.card X) := Real.sqrt_pos.mpr hm0
  have htm : Real.sqrt (Fintype.card X) ^ 2 = Fintype.card X := Real.sq_sqrt hm0.le
  have hm : (Fintype.card X : ℝ) ≤ 2 * Real.sqrt (Fintype.card X) + 2 := by
    have h3 : (Fintype.card X : ℝ) ≤ 3 := by exact_mod_cast hX
    nlinarith [Real.sqrt_nonneg (Fintype.card X : ℝ)]
  have h := effectScore_nonneg
    (posSemidef_sum_lossOp_le_of_orthogonal r hr horth P Q ht htm hm hlam) hρ
  rw [effectScore_sub, effectScore_sum, effectScore_smul, effectScore_one hρ1] at h
  simp only [effectScore_add, effectScore_smul, Finset.sum_add_distrib] at h
  rw [Finset.mul_sum]
  simp only [corr, lossBoth] at *
  linarith

end Bound

/-! ### The six-state game -/

theorem blochDot_sixStateBloch_eq_zero {x y : Fin 3} (h : x ≠ y) :
    blochDot (sixStateBloch x) (sixStateBloch y) = 0 :=
  blochDot_sixStateBloch h

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The six-state no-loss bound**: for every state and all POVMs (answers or `⊥`), the mean
Correct probability is at most `(1 + 1/√3)/2`. -/
theorem sixState_mean_corr_le (P : Fin 3 → FinitePOVM A Answer) (Q : Fin 3 → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 ≤ (1 + (Real.sqrt 3)⁻¹) / 2 := by
  have h := sum_corr_le_of_orthogonal sixStateBloch blochNormSq_sixStateBloch
    (fun x y h => blochDot_sixStateBloch h) (by simp) P Q hρ hρ1
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have e : (3 + Real.sqrt 3) / 2 / 3 = (1 + (Real.sqrt 3)⁻¹) / 2 := by
    field_simp
    nlinarith
  calc (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 ≤ (3 + Real.sqrt 3) / 2 / 3 := by
        have := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 3)
        simpa [sixState] using this
    _ = (1 + (Real.sqrt 3)⁻¹) / 2 := e

/-- **The exact six-state no-loss value** `(1 + 1/√3)/2`: the upper bound holds for every state
and all POVMs, and the product state `(1,1,1)/√3` attains it without ever answering `⊥`. -/
theorem sixState_noLoss_value :
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (P : Fin 3 → FinitePOVM A Answer) (Q : Fin 3 → FinitePOVM B Answer)
      (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ), ρ.PosSemidef → trace ρ = 1 →
      (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 ≤ (1 + (Real.sqrt 3)⁻¹) / 2) ∧
    (∑ x, corr (sixState x) (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![1, 0, 0, 0])) / 3 = (1 + (Real.sqrt 3)⁻¹) / 2 ∧
    ∑ x, lossBoth (flagPOVM (sixStateFlagAnswer x)) (flagPOVM (sixStateFlagAnswer x))
        (sixStateAttack ![1, 0, 0, 0]) = 0 :=
  ⟨fun P Q _ hρ hρ1 => sixState_mean_corr_le P Q hρ hρ1, sixState_noLoss_bracket.2.1,
    sixState_noLoss_bracket.2.2⟩


/-- The loss weight `λ₃ = 1/2 + 1/(4√3) = (2 + 1/√3)/4 ≈ 0.6443` of the six-state certificate. -/
noncomputable def sixStateLossWeight : ℝ := (2 + 1 / Real.sqrt 3) / 4

/-- **The six-state lossy line**: for every state and all POVMs,
`mean Correct + λ₃ mean ⊥ ≤ (1 + 1/√3)/2`, `λ₃ = (2 + 1/√3)/4`. -/
theorem sixState_mean_corr_add_both_le (P : Fin 3 → FinitePOVM A Answer)
    (Q : Fin 3 → FinitePOVM B Answer) {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 +
        sixStateLossWeight * ((∑ x, lossBoth (P x) (Q x) ρ) / 3) ≤
      (1 + (Real.sqrt 3)⁻¹) / 2 := by
  have h := sum_corr_add_lam_both_le_of_orthogonal sixStateBloch blochNormSq_sixStateBloch
    (fun x y h => blochDot_sixStateBloch h) (by simp) (by simp) P Q hρ hρ1
    (lam := sixStateLossWeight) (by simp only [sixStateLossWeight]; ring_nf; rfl)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hpos : 0 < Real.sqrt 3 := by positivity
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e : (3 + Real.sqrt 3) / 2 / 3 = (1 + (Real.sqrt 3)⁻¹) / 2 := by
    field_simp
    nlinarith
  have hs : ∑ x, corr (sixState x) (P x) (Q x) ρ = ∑ x, corr (blochBasis (sixStateBloch x))
      (P x) (Q x) ρ := rfl
  rw [hs, ← e]
  linarith

/-- **The six-state loss curve near `η = 1`**: if the mean `⊥` probability is at least `1 - η`,
then `mean Correct ≤ (1 + 1/√3)/2 - λ₃ (1 - η)`; at `η = 1` this is the exact no-loss value. -/
theorem sixState_mean_corr_le_of_both (P : Fin 3 → FinitePOVM A Answer)
    (Q : Fin 3 → FinitePOVM B Answer) {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hboth : 1 - η ≤ (∑ x, lossBoth (P x) (Q x) ρ) / 3) :
    (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 ≤
      (1 + (Real.sqrt 3)⁻¹) / 2 - sixStateLossWeight * (1 - η) := by
  have h := sixState_mean_corr_add_both_le P Q hρ hρ1
  have hw : 0 ≤ sixStateLossWeight := by unfold sixStateLossWeight; positivity
  nlinarith [mul_le_mul_of_nonneg_left hboth hw]

end NLQC.Core.LossMultiBasis
