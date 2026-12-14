module

public import NLQC.Core.Games.BB84MoEGame

@[expose] public section

/-!
# The lossy BB84 monogamy game: exact loss tolerance and constrained bounds
-/

namespace NLQC.Core.LossBB84

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game
open scoped ComplexOrder Kronecker

/-- The attackers' answers: a bit `some a`, or the loss symbol `none` (`⊥`). -/
abbrev Answer : Type := Option (Fin 2)

/-! ### Linearity of test scores -/

section Linear

variable {ι : Type} [Fintype ι]

theorem effectScore_add (E F ρ : Matrix ι ι ℂ) :
    effectScore (E + F) ρ = effectScore E ρ + effectScore F ρ := by
  simp [effectScore, Matrix.add_mul, trace_add]

theorem effectScore_sub (E F ρ : Matrix ι ι ℂ) :
    effectScore (E - F) ρ = effectScore E ρ - effectScore F ρ := by
  simp [effectScore, Matrix.sub_mul, trace_sub]

theorem effectScore_smul (c : ℝ) (E ρ : Matrix ι ι ℂ) :
    effectScore ((c : ℂ) • E) ρ = c * effectScore E ρ := by
  simp [effectScore, Matrix.smul_mul, trace_smul]

theorem effectScore_sum {κ : Type} (s : Finset κ) (E : κ → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    effectScore (∑ k ∈ s, E k) ρ = ∑ k ∈ s, effectScore (E k) ρ := by
  simp [effectScore, Finset.sum_mul, trace_sum]

theorem effectScore_one [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ1 : trace ρ = 1) :
    effectScore 1 ρ = 1 := by
  simp [effectScore, hρ1]

end Linear

/-! ### The lossy game -/

/-- **The referee's weights** in basis `θ` with loss weight `lam`: the projector `|θ_a⟩⟨θ_a|` on
the answer `some a` and `lam · 1` on `⊥`. -/
noncomputable def lossEffect (θ : Bool) (lam : ℝ) : Answer → Matrix (Fin 2) (Fin 2) ℂ
  | some a => bb84Effect θ a
  | none => (lam : ℂ) • 1

theorem posSemidef_lossEffect (θ : Bool) {lam : ℝ} (hlam : 0 ≤ lam) (o : Answer) :
    (lossEffect θ lam o).PosSemidef := by
  cases o with
  | none => exact PosSemidef.one.smul (Complex.zero_le_real.mpr hlam)
  | some a => exact (isEffect_bb84Effect θ a).1

theorem isEffect_lossEffect (θ : Bool) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (o : Answer) : IsEffect (lossEffect θ lam o) := by
  cases o with
  | none =>
    refine ⟨PosSemidef.one.smul (Complex.zero_le_real.mpr hlam0), ?_⟩
    have h : (1 : Matrix (Fin 2) (Fin 2) ℂ) - (lam : ℂ) • 1 = ((1 - lam : ℝ) : ℂ) • 1 := by
      push_cast
      rw [sub_smul, one_smul]
    simp only [lossEffect]
    rw [h]
    exact PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith))
  | some a => exact isEffect_bb84Effect θ a

/-- **The block Loewner bound for the lossy game.** If `c ≥ 1 + 1/√2`, `c ≥ 1 + λ` and `c ≥ 2λ`,
then `F⁰_o + F¹_{o'} ≤ c · 1` for all answers `o, o'`. -/
theorem posSemidef_lossEffect_add {lam c : ℝ} (hc1 : 1 + (Real.sqrt 2)⁻¹ ≤ c)
    (hc2 : 1 + lam ≤ c) (hc3 : 2 * lam ≤ c) (o o' : Answer) :
    ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (lossEffect false lam o + lossEffect true lam o')).PosSemidef := by
  have hsm : ∀ r : ℝ, 0 ≤ r → ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    fun r hr => PosSemidef.one.smul (Complex.zero_le_real.mpr hr)
  cases o with
  | none =>
    cases o' with
    | none =>
      have h : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (lossEffect false lam none + lossEffect true lam none) =
          ((c - 2 * lam : ℝ) : ℂ) • 1 := by
        simp only [lossEffect]
        push_cast
        module
      rw [h]
      exact hsm _ (by linarith)
    | some b =>
      have h : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (lossEffect false lam none + lossEffect true lam (some b)) =
          ((c - 1 - lam : ℝ) : ℂ) • 1 + (1 - bb84Effect true b) := by
        simp only [lossEffect]
        push_cast
        module
      rw [h]
      exact (hsm _ (by linarith)).add (isEffect_bb84Effect true b).2
  | some a =>
    cases o' with
    | none =>
      have h : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (lossEffect false lam (some a) + lossEffect true lam none) =
          ((c - 1 - lam : ℝ) : ℂ) • 1 + (1 - bb84Effect false a) := by
        simp only [lossEffect]
        push_cast
        module
      rw [h]
      exact (hsm _ (by linarith)).add (isEffect_bb84Effect false a).2
    | some b =>
      have h : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (lossEffect false lam (some a) + lossEffect true lam (some b)) =
          ((c - (1 + (Real.sqrt 2)⁻¹) : ℝ) : ℂ) • 1 +
            ((((1 + (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              (bb84Effect false a + bb84Effect true b)) := by
        simp only [lossEffect]
        push_cast
        module
      rw [h]
      exact (hsm _ (by linarith)).add (posSemidef_bb84Effect_add a b)

section Game

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The correctness operator `Σ_a (P_a ⊗ Q_a) ⊗ |θ_a⟩⟨θ_a|`. -/
noncomputable def correctOp (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ∑ a : Fin 2, (P.effect (some a) ⊗ₖ Q.effect (some a)) ⊗ₖ bb84Effect θ a

/-- Both attackers answer the same bit: `Σ_a (P_a ⊗ Q_a) ⊗ 1`. -/
noncomputable def answeredOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ∑ a : Fin 2, (P.effect (some a) ⊗ₖ Q.effect (some a)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Both attackers answer `⊥`: `(P_⊥ ⊗ Q_⊥) ⊗ 1`. -/
noncomputable def bothOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  (P.effect none ⊗ₖ Q.effect none) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The attackers' answers differ: `Σ_{o ≠ o'} (P_o ⊗ Q_{o'}) ⊗ 1`. -/
noncomputable def mismatchOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ∑ o : Answer, ∑ o' ∈ Finset.univ.erase o,
    (P.effect o ⊗ₖ Q.effect o') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- **Correct**: both answer the referee's outcome in basis `θ` (unconditional probability). -/
noncomputable def lossCorrect (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (correctOp θ P Q) ρ

/-- Both attackers answer the same bit (Correct or Wrong). -/
noncomputable def lossAnswered (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (answeredOp P Q) ρ

/-- **Wrong**: both answer the same bit, which is not the referee's outcome. -/
noncomputable def lossWrong (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  lossAnswered P Q ρ - lossCorrect θ P Q ρ

/-- **No photon**: both answer `⊥`. -/
noncomputable def lossBoth (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (bothOp P Q) ρ

/-- **Abort**: the answers differ. -/
noncomputable def lossMismatch (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (mismatchOp P Q) ρ

/-- **The Lagrangian score** `correct + λ · both`. -/
noncomputable def lossScore (θ : Bool) (lam : ℝ) (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  lossCorrect θ P Q ρ + lam * lossBoth P Q ρ

theorem guessOp_lossEffect (θ : Bool) (lam : ℝ) (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) :
    guessOp (lossEffect θ lam) P Q = correctOp θ P Q + (lam : ℂ) • bothOp P Q := by
  rw [guessOp, Fintype.sum_option, add_comm]
  simp only [lossEffect, correctOp, bothOp, kronecker_smul]

theorem lossScore_eq_effectScore (θ : Bool) (lam : ℝ) (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    lossScore θ lam P Q ρ = effectScore (guessOp (lossEffect θ lam) P Q) ρ := by
  rw [guessOp_lossEffect, effectScore_add, effectScore_smul]
  rfl

/-- `Σ_{o, o'} (P_o ⊗ Q_{o'}) ⊗ 1 = 1` split into the diagonal and the mismatches. -/
theorem answeredOp_add_bothOp_add_mismatchOp (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) :
    answeredOp P Q + bothOp P Q + mismatchOp P Q = 1 := by
  have htot : ∑ o : Answer, ∑ o' : Answer,
      (P.effect o ⊗ₖ Q.effect o') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simp only [← sum_kronecker, ← kronecker_sum, P.normalized, Q.normalized, one_kronecker_one]
  have hsplit : ∀ o : Answer, ∑ o' : Answer,
      (P.effect o ⊗ₖ Q.effect o') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (P.effect o ⊗ₖ Q.effect o) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ∑ o' ∈ Finset.univ.erase o,
          (P.effect o ⊗ₖ Q.effect o') ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun o => (Finset.add_sum_erase _ _ (Finset.mem_univ o)).symm
  rw [← htot, Finset.sum_congr rfl fun o _ => hsplit o, Finset.sum_add_distrib,
    Fintype.sum_option]
  simp only [answeredOp, bothOp, mismatchOp]
  abel

variable {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}

/-- **The outcome probabilities sum to one**: answered + `⊥` + abort. -/
theorem lossAnswered_add_both_add_mismatch (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hρ1 : trace ρ = 1) : lossAnswered P Q ρ + lossBoth P Q ρ + lossMismatch P Q ρ = 1 := by
  rw [lossAnswered, lossBoth, lossMismatch, ← effectScore_add, ← effectScore_add,
    answeredOp_add_bothOp_add_mismatchOp, effectScore_one hρ1]

theorem lossCorrect_nonneg (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) : 0 ≤ lossCorrect θ P Q ρ :=
  effectScore_nonneg (posSemidef_sum _ fun a _ => ((P.positive _).kronecker
    (Q.positive _)).kronecker (isEffect_bb84Effect θ a).1) hρ

theorem lossBoth_nonneg (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) : 0 ≤ lossBoth P Q ρ :=
  effectScore_nonneg (((P.positive _).kronecker (Q.positive _)).kronecker PosSemidef.one) hρ

theorem lossMismatch_nonneg (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) : 0 ≤ lossMismatch P Q ρ :=
  effectScore_nonneg (posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
    ((P.positive _).kronecker (Q.positive _)).kronecker PosSemidef.one) hρ

/-- **Correct answers are answers**: `Pr[C] ≤ Pr[C or W]`. -/
theorem lossCorrect_le_answered (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) : lossCorrect θ P Q ρ ≤ lossAnswered P Q ρ := by
  have h : answeredOp P Q - correctOp θ P Q =
      ∑ a : Fin 2, (P.effect (some a) ⊗ₖ Q.effect (some a)) ⊗ₖ (1 - bb84Effect θ a) := by
    simp only [answeredOp, correctOp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext ⟨⟨i, j⟩, r⟩ ⟨⟨i', j'⟩, r'⟩
    simp only [kroneckerMap_apply, Matrix.sub_apply]
    ring
  have hp := effectScore_nonneg (ρ := ρ) (E := answeredOp P Q - correctOp θ P Q) (by
    rw [h]
    exact posSemidef_sum _ fun a _ => ((P.positive _).kronecker (Q.positive _)).kronecker
      (isEffect_bb84Effect θ a).2) hρ
  rw [effectScore_sub] at hp
  rw [lossCorrect, lossAnswered]
  linarith

theorem lossWrong_nonneg (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hρ : ρ.PosSemidef) : 0 ≤ lossWrong θ P Q ρ := by
  have := lossCorrect_le_answered θ P Q hρ
  rw [lossWrong]
  linarith

/-- **The answer rate**: `Pr[not ⊥] = Pr[C] + Pr[W] + Pr[abort] = 1 - Pr[⊥]`. -/
theorem lossCorrect_le_one_sub_both (θ : Bool) (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    lossCorrect θ P Q ρ ≤ 1 - lossBoth P Q ρ := by
  have h1 := lossCorrect_le_answered θ P Q hρ
  have h2 := lossAnswered_add_both_add_mismatch P Q hρ1
  have h3 := lossMismatch_nonneg P Q hρ
  linarith

/-! ### The dual certificate -/

/-- **The lossy two-basis bound** for every state and all decoders (chosen separately for each
basis): `Σ_θ (correct_θ + λ both_θ) ≤ c` whenever `c ≥ 1 + 1/√2`, `c ≥ 1 + λ`, `c ≥ 2λ`. -/
theorem lossScore_add_le {lam c : ℝ} (hlam : 0 ≤ lam) (hc1 : 1 + (Real.sqrt 2)⁻¹ ≤ c)
    (hc2 : 1 + lam ≤ c) (hc3 : 2 * lam ≤ c) (P₀ Q₀ : _) (P₁ Q₁ : _) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    lossScore false lam (A := A) (B := B) P₀ Q₀ ρ + lossScore true lam P₁ Q₁ ρ ≤ c := by
  rw [lossScore_eq_effectScore, lossScore_eq_effectScore]
  exact re_trace_guessOp_add_le (posSemidef_lossEffect false hlam)
    (posSemidef_lossEffect true hlam) (posSemidef_lossEffect_add hc1 hc2 hc3) P₀ P₁ Q₀ Q₁
    hρ hρ1

/-- **The value of the Lagrangian game**: `max(β, (1 + λ)/2, λ)`. -/
noncomputable def lossValue (lam : ℝ) : ℝ := max (max beta ((1 + lam) / 2)) lam

theorem beta_le_lossValue (lam : ℝ) : beta ≤ lossValue lam :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- **The Lagrangian bound** `mean(correct) + λ mean(both) ≤ max(β, (1 + λ)/2, λ)` for every
state and all decoders, `λ ≥ 0`. -/
theorem lossScore_mean_le {lam : ℝ} (hlam : 0 ≤ lam) (P₀ Q₀ P₁ Q₁ : _) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    (lossScore false lam (A := A) (B := B) P₀ Q₀ ρ + lossScore true lam P₁ Q₁ ρ) / 2 ≤
      lossValue lam := by
  have h1 : 1 + (Real.sqrt 2)⁻¹ ≤ 2 * lossValue lam := by
    have := beta_le_lossValue lam
    rw [beta] at this
    linarith
  have h2 : 1 + lam ≤ 2 * lossValue lam := by
    have := (le_max_right beta ((1 + lam) / 2)).trans (le_max_left _ lam)
    rw [lossValue]
    linarith
  have h3 : 2 * lam ≤ 2 * lossValue lam := by
    have := le_max_right (max beta ((1 + lam) / 2)) lam
    rw [lossValue]
    linarith
  have := lossScore_add_le hlam h1 h2 h3 P₀ Q₀ P₁ Q₁ hρ hρ1
  linarith

theorem inv_sqrt_two_pos : 0 < (Real.sqrt 2)⁻¹ := by positivity

theorem two_mul_inv_sqrt_two_le : 2 * (Real.sqrt 2)⁻¹ ≤ 1 + (Real.sqrt 2)⁻¹ := by
  have h : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num))
  linarith

/-- **The certificate at `λ = 1/√2`**: `mean(correct) + mean(both)/√2 ≤ β` for every state and
all decoders. -/
theorem lossScore_mean_le_beta (P₀ Q₀ P₁ Q₁ : _) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (lossScore false (Real.sqrt 2)⁻¹ (A := A) (B := B) P₀ Q₀ ρ +
      lossScore true (Real.sqrt 2)⁻¹ P₁ Q₁ ρ) / 2 ≤ beta := by
  have := lossScore_add_le inv_sqrt_two_pos.le le_rfl le_rfl two_mul_inv_sqrt_two_le P₀ Q₀ P₁ Q₁
    hρ hρ1
  rw [beta]
  linarith

theorem two_mul_beta_sub_one : 2 * beta - 1 = (Real.sqrt 2)⁻¹ := by
  rw [beta]
  ring

/-- **The constrained value** `1 - β + (η + ξ)(2β - 1) = β - (1 - η - ξ)/√2`. -/
noncomputable def lossConstrainedValue (η ξ : ℝ) : ℝ := 1 - beta + (η + ξ) * (2 * beta - 1)

theorem lossConstrainedValue_eq (η ξ : ℝ) :
    lossConstrainedValue η ξ = beta - (1 - η - ξ) * (Real.sqrt 2)⁻¹ := by
  rw [lossConstrainedValue, two_mul_beta_sub_one]
  have : beta = (1 + (Real.sqrt 2)⁻¹) / 2 := rfl
  rw [this]
  ring

/-- **The unconditional constrained bound.** If the mean probability of `⊥` is at least
`1 - η - ξ` (response rate at most `η + ξ`), the mean probability of **Correct** is at most
`1 - β + (η + ξ)(2β - 1)`, for every state and all decoders. No mismatch constraint is used. -/
theorem lossCorrect_mean_le_of_both_ge {η ξ : ℝ} (P₀ Q₀ P₁ Q₁ : _) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1)
    (hb : 1 - η - ξ ≤ (lossBoth (A := A) (B := B) P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) :
    (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ≤ lossConstrainedValue η ξ := by
  have h := lossScore_mean_le_beta P₀ Q₀ P₁ Q₁ hρ hρ1
  rw [lossScore, lossScore] at h
  rw [lossConstrainedValue_eq]
  have hpos := inv_sqrt_two_pos
  nlinarith

/-- **The exact optimum** at response rate at most `η`: `min(η, 1 - β + η(2β - 1))`, i.e.
`η` for `η ≤ 1/2` and `cos²(π/8) η + sin²(π/8)(1 - η)` for `η ≥ 1/2`. -/
noncomputable def lossOptimum (η : ℝ) : ℝ := min η (lossConstrainedValue η 0)

theorem lossConstrainedValue_zero_eq_cos (η : ℝ) :
    lossConstrainedValue η 0 =
      Real.cos (Real.pi / 8) ^ 2 * η + Real.sin (Real.pi / 8) ^ 2 * (1 - η) := by
  rw [← beta_eq_cos_sq, Real.sin_sq, ← beta_eq_cos_sq, lossConstrainedValue]
  ring

/-- **Exact loss tolerance, upper bound.** At response rate at most `η` (mean `⊥` probability at
least `1 - η`), the mean probability of Correct is at most `lossOptimum η`. -/
theorem lossCorrect_mean_le_lossOptimum {η : ℝ} (P₀ Q₀ P₁ Q₁ : _) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1)
    (hb : 1 - η ≤ (lossBoth (A := A) (B := B) P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) :
    (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ≤ lossOptimum η := by
  refine le_min ?_ (lossCorrect_mean_le_of_both_ge P₀ Q₀ P₁ Q₁ hρ hρ1 (by linarith))
  have h0 := lossCorrect_le_one_sub_both false P₀ Q₀ hρ hρ1
  have h1 := lossCorrect_le_one_sub_both true P₁ Q₁ hρ hρ1
  linarith

/-! ### Success conditional on answering -/

/-- **Success conditional on answering** (`Pr[C | not ⊥]`, the paper's `p_win` for one
strategy) from the unconditional mean probabilities of Correct and `⊥`. -/
noncomputable def condCorrect (correct both : ℝ) : ℝ := correct / (1 - both)

/-- **The conditional bound**: `Pr[C | not ⊥] ≤ (2β - 1) + (1 - β)/a` for answer rate
`a = 1 - mean(⊥) > 0`; at `a = 1` this is `β`, at `a = 1/2` it is `1`. -/
theorem condCorrect_le (P₀ Q₀ P₁ Q₁ : _) (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (ha : 0 < 1 - (lossBoth (A := A) (B := B) P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) :
    condCorrect ((lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2)
        ((lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) ≤
      (2 * beta - 1) + (1 - beta) / (1 - (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) := by
  have h := lossCorrect_mean_le_of_both_ge
    (η := 1 - (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2) (ξ := 0) P₀ Q₀ P₁ Q₁ hρ hρ1
    (by linarith)
  rw [condCorrect, div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
  rw [lossConstrainedValue] at h
  linarith

end Game

/-! ### The matching attack: a classical-flag mixture -/

section Flag

variable {K O R : Type} [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O] [Fintype R]

/-- The POVM reading a classical flag `k` and answering `g k`. -/
noncomputable def flagPOVM (g : K → O) : FinitePOVM K O where
  effect o := diagonal fun k => if g k = o then 1 else 0
  positive o := by
    refine posSemidef_diagonal_iff.mpr fun k => ?_
    split_ifs <;> simp
  normalized := by
    ext i j
    simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · simp
    · simp

/-- **The classical-flag state** `Σ_k w_k (|k⟩⟨k| ⊗ |k⟩⟨k|) ⊗ τ_k`: both attackers hold a copy
of the flag `k`, the referee holds `τ_k`. -/
noncomputable def flagState (w : K → ℝ) (τ : K → Matrix R R ℂ) :
    Matrix ((K × K) × R) ((K × K) × R) ℂ :=
  ∑ k, (w k : ℂ) • ((Matrix.single k k (1 : ℂ) ⊗ₖ Matrix.single k k (1 : ℂ)) ⊗ₖ τ k)

omit [Fintype K] in
theorem posSemidef_single_self (k : K) : (Matrix.single k k (1 : ℂ)).PosSemidef := by
  have h : Matrix.single k k (1 : ℂ) = vecMulVec (Pi.single k 1) (star (Pi.single k 1)) := by
    ext i j
    simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases hi : i = k <;> by_cases hj : j = k <;> subst_vars <;> simp_all [eq_comm]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

omit [Fintype R] in
theorem posSemidef_flagState {w : K → ℝ} (hw : ∀ k, 0 ≤ w k) {τ : K → Matrix R R ℂ}
    (hτ : ∀ k, (τ k).PosSemidef) : (flagState w τ).PosSemidef :=
  posSemidef_sum _ fun k _ => (((posSemidef_single_self k).kronecker
    (posSemidef_single_self k)).kronecker (hτ k)).smul (Complex.zero_le_real.mpr (hw k))

theorem trace_flagState (w : K → ℝ) (τ : K → Matrix R R ℂ) :
    trace (flagState w τ) = ∑ k, (w k : ℂ) * trace (τ k) := by
  simp [flagState, trace_sum, trace_smul, trace_kronecker, Matrix.trace_single_eq_same]

theorem trace_diagonal_mul_single (d : K → ℂ) (k : K) :
    trace (diagonal d * Matrix.single k k (1 : ℂ)) = d k := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single k (fun i _ hi => Finset.sum_eq_zero fun j _ => by
    simp [Ne.symm hi]) (by simp)]
  simp

/-- **Flag readouts on a flag state**: the test `(P_o ⊗ Q_{o'}) ⊗ F` succeeds with probability
`Σ_k w_k [g k = o][h k = o'] Re Tr(F τ_k)`. -/
theorem effectScore_flag (g h : K → O) (o o' : O) (F : Matrix R R ℂ) (w : K → ℝ)
    (τ : K → Matrix R R ℂ) :
    effectScore (((flagPOVM g).effect o ⊗ₖ (flagPOVM h).effect o') ⊗ₖ F) (flagState w τ) =
      ∑ k, w k * ((if g k = o then 1 else 0) * (if h k = o' then 1 else 0) *
        (trace (F * τ k)).re) := by
  rw [effectScore, flagState, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, trace_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker,
    trace_kronecker]
  simp only [flagPOVM, trace_diagonal_mul_single, smul_eq_mul]
  split_ifs <;> simp

end Flag

section FlagStrategy

/-- The referee's states of the matching attack: the Breidbart state (flag `0`), `|0⟩` (flag `1`,
guess the computational basis), `|+⟩` (flag `2`, guess the Hadamard basis), `|0⟩` (flag `3`,
abstain). -/
noncomputable def flagRef : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![pureState breidbartVec, bb84Effect false 0, bb84Effect true 0, bb84Effect false 0]

/-- The answers in basis `θ`: the Breidbart flag answers `0`; a guessing flag answers `0` if its
basis is `θ` and `⊥` otherwise; the abstaining flag answers `⊥`. -/
def flagAnswer (θ : Bool) : Fin 4 → Answer :=
  ![some 0, if θ then none else some 0, if θ then some 0 else none, none]

theorem trace_bb84Effect (θ : Bool) (a : Fin 2) : trace (bb84Effect θ a) = 1 := by
  rw [bb84Effect, pureState, trace_vecMulVec, dotProduct_comm, star_qubitBasis_dotProduct_self]

theorem re_trace_bb84Effect_mul_self (θ : Bool) (a : Fin 2) :
    (trace (bb84Effect θ a * bb84Effect θ a)).re = 1 := by
  rw [bb84Effect, trace_pureState_mul_pureState, dotProduct_comm (qubitBasis θ a),
    star_qubitBasis_dotProduct_self]
  simp

theorem trace_pureState_breidbartVec : trace (pureState breidbartVec) = 1 := by
  rw [pureState, trace_vecMulVec, dotProduct_comm, star_breidbartVec_dotProduct_self]

theorem trace_flagRef (k : Fin 4) : trace (flagRef k) = 1 := by
  fin_cases k <;> simp [flagRef, trace_bb84Effect, trace_pureState_breidbartVec]

theorem posSemidef_flagRef (k : Fin 4) : (flagRef k).PosSemidef := by
  fin_cases k <;> exact posSemidef_vecMulVec_self_star _

/-- **Correct** for the flag strategy: `w₀ β + w₁` (computational) or `w₀ β + w₂` (Hadamard). -/
theorem lossCorrect_flag (w : Fin 4 → ℝ) (θ : Bool) :
    lossCorrect θ (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ)) (flagState w flagRef) =
      w 0 * beta + (if θ then w 2 else w 1) := by
  rw [lossCorrect, correctOp, effectScore_sum]
  simp only [effectScore_flag, Fin.sum_univ_two, Fin.sum_univ_four]
  cases θ <;>
    simp [flagAnswer, flagRef, re_trace_bb84Effect_zero, re_trace_bb84Effect_mul_self]

/-- **No photon** for the flag strategy: `w₂ + w₃` (computational) or `w₁ + w₃` (Hadamard). -/
theorem lossBoth_flag (w : Fin 4 → ℝ) (θ : Bool) :
    lossBoth (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ)) (flagState w flagRef) =
      (if θ then w 1 else w 2) + w 3 := by
  rw [lossBoth, bothOp, effectScore_flag]
  simp only [Fin.sum_univ_four, Matrix.one_mul, trace_flagRef]
  cases θ <;> simp [flagAnswer]

/-- The flag strategy never gives different answers. -/
theorem lossMismatch_flag (w : Fin 4 → ℝ) (g : Fin 4 → Answer) :
    lossMismatch (flagPOVM g) (flagPOVM g) (flagState w flagRef) = 0 := by
  rw [lossMismatch, mismatchOp, effectScore_sum]
  refine Finset.sum_eq_zero fun o _ => ?_
  rw [effectScore_sum]
  refine Finset.sum_eq_zero fun o' ho' => ?_
  rw [effectScore_flag]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : o' ≠ o := Finset.ne_of_mem_erase ho'
  by_cases h1 : g k = o
  · simp [h1, hne.symm]
  · simp [h1]

/-- **The weights of the matching attack** at response rate `η`: for `η ≥ 1/2` the mixture of
Breidbart (`2η - 1`) and the two guessing flags (`1 - η` each); for `η < 1/2` the guessing flags
(`η` each) and abstention (`1 - 2η`). -/
noncomputable def flagWeights (η : ℝ) : Fin 4 → ℝ :=
  if 1 / 2 ≤ η then ![2 * η - 1, 1 - η, 1 - η, 0] else ![0, η, η, 1 - 2 * η]

theorem flagWeights_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (k : Fin 4) :
    0 ≤ flagWeights η k := by
  unfold flagWeights
  split_ifs with h <;> fin_cases k <;> simp <;> linarith

theorem sum_flagWeights (η : ℝ) : ∑ k, flagWeights η k = 1 := by
  unfold flagWeights
  split_ifs <;> simp [Fin.sum_univ_four] <;> ring

/-- **The matching attack's state** at response rate `η`. -/
noncomputable def flagStrategyState (η : ℝ) : Matrix ((Fin 4 × Fin 4) × Fin 2)
    ((Fin 4 × Fin 4) × Fin 2) ℂ :=
  flagState (flagWeights η) flagRef

theorem posSemidef_flagStrategyState {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (flagStrategyState η).PosSemidef :=
  posSemidef_flagState (flagWeights_nonneg h0 h1) posSemidef_flagRef

theorem trace_flagStrategyState (η : ℝ) : trace (flagStrategyState η) = 1 := by
  rw [flagStrategyState, trace_flagState]
  simp only [trace_flagRef, mul_one]
  exact_mod_cast sum_flagWeights η

theorem lossBoth_flagStrategy (η : ℝ) (θ : Bool) :
    lossBoth (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ)) (flagStrategyState η) =
      1 - η := by
  rw [flagStrategyState, lossBoth_flag, flagWeights]
  cases θ <;> split_ifs <;> simp <;> ring

theorem lossCorrect_flagStrategy_mean (η : ℝ) :
    (lossCorrect false (flagPOVM (flagAnswer false)) (flagPOVM (flagAnswer false))
        (flagStrategyState η) +
      lossCorrect true (flagPOVM (flagAnswer true)) (flagPOVM (flagAnswer true))
        (flagStrategyState η)) / 2 = lossOptimum η := by
  have hb : 0 < 1 - beta := by linarith [beta_lt_one]
  rw [flagStrategyState, lossCorrect_flag, lossCorrect_flag]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h : 1 / 2 ≤ η
  · have hv : lossOptimum η = 1 - beta + η * (2 * beta - 1) := by
      rw [lossOptimum, lossConstrainedValue, add_zero]
      exact min_eq_right (by nlinarith)
    rw [flagWeights]
    simp only [h, ↓reduceIte]
    simp [hv]
    ring
  · have hv : lossOptimum η = η := by
      rw [lossOptimum, lossConstrainedValue, add_zero]
      exact min_eq_left (by nlinarith)
    rw [flagWeights]
    simp only [h, ↓reduceIte]
    simp [hv]

/-- **Exact loss tolerance** (the paper's **Result**, Section 2, there obtained numerically from
the second NPA level). At response rate at most `η` the mean probability of Correct is at most
`lossOptimum η` for every state on `(A × B) × R` and all three-outcome POVMs; for every
`η ∈ [0, 1]` the flag mixture attains it with `⊥` probability exactly `1 - η` in each basis and
no mismatch. For `η ≥ 1/2`: `cos²(π/8) η + sin²(π/8)(1 - η)`. -/
theorem lossOptimum_value {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) (P₀ Q₀ P₁ Q₁ : _), ρ.PosSemidef →
      trace ρ = 1 → 1 - η ≤ (lossBoth P₀ Q₀ ρ + lossBoth P₁ Q₁ ρ) / 2 →
      (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ≤ lossOptimum η) ∧
    ((flagStrategyState η).PosSemidef ∧ trace (flagStrategyState η) = 1 ∧
      (∀ θ, lossBoth (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ))
        (flagStrategyState η) = 1 - η) ∧
      (∀ θ, lossMismatch (flagPOVM (flagAnswer θ)) (flagPOVM (flagAnswer θ))
        (flagStrategyState η) = 0) ∧
      (lossCorrect false (flagPOVM (flagAnswer false)) (flagPOVM (flagAnswer false))
          (flagStrategyState η) +
        lossCorrect true (flagPOVM (flagAnswer true)) (flagPOVM (flagAnswer true))
          (flagStrategyState η)) / 2 = lossOptimum η) :=
  ⟨fun _ P₀ Q₀ P₁ Q₁ hρ hρ1 hb => lossCorrect_mean_le_lossOptimum P₀ Q₀ P₁ Q₁ hρ hρ1 hb,
    posSemidef_flagStrategyState h0 h1, trace_flagStrategyState η, lossBoth_flagStrategy η,
    fun _ => lossMismatch_flag _ _, lossCorrect_flagStrategy_mean η⟩

/-- **Conditioning on answering raises the error rate** (counterexample to the printed step
`Pr[W | not ⊥] ≤ Pr[W]`): for the matching attack at `η = 3/4` in the computational basis,
`Pr[W] = (1 - β)/2 > 0` and `Pr[W | not ⊥] = Pr[W]/(3/4) > Pr[W]`. -/
theorem flag_condWrong_gt :
    let P := flagPOVM (flagAnswer false)
    0 < lossWrong false P P (flagStrategyState (3 / 4)) ∧
      lossWrong false P P (flagStrategyState (3 / 4)) <
        lossWrong false P P (flagStrategyState (3 / 4)) /
          (1 - lossBoth P P (flagStrategyState (3 / 4))) := by
  intro P
  have hsum := lossAnswered_add_both_add_mismatch P P (trace_flagStrategyState (3 / 4))
  have hm : lossMismatch P P (flagStrategyState (3 / 4)) = 0 := lossMismatch_flag _ _
  have hb : lossBoth P P (flagStrategyState (3 / 4)) = 1 - 3 / 4 := lossBoth_flagStrategy _ _
  have hc : lossCorrect false P P (flagStrategyState (3 / 4)) = 1 / 2 * beta + 1 / 4 := by
    rw [flagStrategyState, lossCorrect_flag, flagWeights]
    norm_num
  have hw : lossWrong false P P (flagStrategyState (3 / 4)) = (1 - beta) / 2 := by
    rw [lossWrong, hc]
    linarith
  have hβ := beta_lt_one
  rw [hw, hb]
  constructor
  · linarith
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith

end FlagStrategy

/-! ### The constrained-game interface -/

section Constrained

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem isEffect_bothOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    IsEffect (bothOp P Q) := by
  refine ⟨((P.positive _).kronecker (Q.positive _)).kronecker PosSemidef.one, ?_⟩
  have h : 1 - bothOp P Q = answeredOp P Q + mismatchOp P Q := by
    rw [← answeredOp_add_bothOp_add_mismatchOp P Q]
    abel
  rw [h]
  exact (posSemidef_sum _ fun _ _ => ((P.positive _).kronecker (Q.positive _)).kronecker
    PosSemidef.one).add (posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
      ((P.positive _).kronecker (Q.positive _)).kronecker PosSemidef.one)

theorem isEffect_mismatchOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    IsEffect (mismatchOp P Q) := by
  refine ⟨posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
    ((P.positive _).kronecker (Q.positive _)).kronecker PosSemidef.one, ?_⟩
  rw [← answeredOp_add_bothOp_add_mismatchOp P Q, add_sub_cancel_right]
  exact (posSemidef_sum _ fun _ _ => ((P.positive _).kronecker (Q.positive _)).kronecker
    PosSemidef.one).add (((P.positive _).kronecker (Q.positive _)).kronecker PosSemidef.one)

theorem isEffect_correctOp (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    IsEffect (correctOp θ P Q) := by
  have h := isEffect_guessOp (isEffect_lossEffect θ le_rfl zero_le_one) P Q
  rwa [guessOp_lossEffect, Complex.ofReal_zero, zero_smul, add_zero] at h

/-- **Feasibility** of a decoder pair at nominal response rate `η` with slack `ξ`: the
probability of `⊥` is within `ξ` of `1 - η` and the mismatch probability is at most `ξ`. -/
def LossFeasible (η ξ : ℝ) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : Prop :=
  |lossBoth P Q ρ - (1 - η)| ≤ ξ ∧ lossMismatch P Q ρ ≤ ξ

theorem LossFeasible.mono {η ξ ξ' : ℝ} {P : FinitePOVM A Answer} {Q : FinitePOVM B Answer}
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (h : LossFeasible η ξ P Q ρ)
    (hξ : ξ ≤ ξ') : LossFeasible η ξ' P Q ρ :=
  ⟨h.1.trans hξ, h.2.trans hξ⟩

/-- **Constraints after a perturbation**: decoders feasible with slack `ξ` on `ρ` are feasible
with slack `ξ + δ` on every `σ` with `D(ρ, σ) ≤ δ`. -/
theorem LossFeasible.of_traceDist_le {η ξ δ : ℝ} {P : FinitePOVM A Answer}
    {Q : FinitePOVM B Answer} {ρ σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (h : LossFeasible η ξ P Q ρ) (htr : trace ρ = trace σ)
    (hD : Broadcast.traceDist ρ σ ≤ δ) : LossFeasible η (ξ + δ) P Q σ := by
  have hb := abs_effectScore_sub_le_traceDist (isEffect_bothOp P Q) htr
  have hm := abs_effectScore_sub_le_traceDist (isEffect_mismatchOp P Q) htr
  obtain ⟨h1, h2⟩ := h
  unfold lossBoth at h1
  unfold lossMismatch at h2
  refine ⟨?_, ?_⟩
  · unfold lossBoth
    rw [abs_le] at hb h1 ⊢
    constructor <;> linarith [hb.1, hb.2, h1.1, h1.2]
  · unfold lossMismatch
    rw [abs_le] at hm
    linarith [hm.1]

/-- **Correct moves by at most the trace distance.** -/
theorem abs_lossCorrect_sub_le (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    {ρ σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (htr : trace ρ = trace σ) :
    |lossCorrect θ P Q ρ - lossCorrect θ P Q σ| ≤ Broadcast.traceDist ρ σ :=
  abs_effectScore_sub_le_traceDist (isEffect_correctOp θ P Q) htr

end Constrained

/-- **A constrained dual bound** `w(η, ξ)` (explicit hypothesis of the constrained-game theorem):
for every state on `(A × B) × R` (any finite `A`, `B`) and all decoders feasible at `(η, ξ)`,
chosen separately for each basis, the mean probability of Correct is at most `w`. -/
def IsLossConstrainedBound (η ξ w : ℝ) : Prop :=
  ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) (P₀ Q₀ P₁ Q₁ : _), ρ.PosSemidef →
    trace ρ = 1 → LossFeasible η ξ P₀ Q₀ ρ → LossFeasible η ξ P₁ Q₁ ρ →
    (lossCorrect false P₀ Q₀ ρ + lossCorrect true P₁ Q₁ ρ) / 2 ≤ w

/-- **A Lagrangian (linear) dual bound**: `mean(correct + λ both) ≤ W` for every state and all
decoders. -/
def IsLossLinearBound (lam W : ℝ) : Prop :=
  ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) (P₀ Q₀ P₁ Q₁ : _), ρ.PosSemidef →
    trace ρ = 1 → (lossScore false lam P₀ Q₀ ρ + lossScore true lam P₁ Q₁ ρ) / 2 ≤ W

/-- **The analytic certificate**: `max(β, (1 + λ)/2, λ)` is a linear bound for every `λ ≥ 0`. -/
theorem isLossLinearBound_lossValue {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLossLinearBound lam (lossValue lam) :=
  fun _ _ _ _ _ _ _ P₀ Q₀ P₁ Q₁ hρ hρ1 => lossScore_mean_le hlam P₀ Q₀ P₁ Q₁ hρ hρ1

theorem isLossLinearBound_beta : IsLossLinearBound (Real.sqrt 2)⁻¹ beta :=
  fun _ _ _ _ _ _ _ P₀ Q₀ P₁ Q₁ hρ hρ1 => lossScore_mean_le_beta P₀ Q₀ P₁ Q₁ hρ hρ1

/-- **Linear bounds give constrained bounds**: `w(η, ξ) = W - λ(1 - η - ξ)`. -/
theorem IsLossLinearBound.isLossConstrainedBound {lam W : ℝ} (h : IsLossLinearBound lam W)
    (hlam : 0 ≤ lam) (η ξ : ℝ) : IsLossConstrainedBound η ξ (W - lam * (1 - η - ξ)) := by
  intro A B _ _ _ _ ρ P₀ Q₀ P₁ Q₁ hρ hρ1 h0 h1
  have hW := h A B ρ P₀ Q₀ P₁ Q₁ hρ hρ1
  rw [lossScore, lossScore] at hW
  have hb0 := (abs_le.mp h0.1).1
  have hb1 := (abs_le.mp h1.1).1
  nlinarith

/-- **The BB84 constrained bound**: `w(η, ξ) = 1 - β + (η + ξ)(2β - 1)`, for all `η, ξ`. -/
theorem isLossConstrainedBound_lossConstrainedValue (η ξ : ℝ) :
    IsLossConstrainedBound η ξ (lossConstrainedValue η ξ) := by
  have h := isLossLinearBound_beta.isLossConstrainedBound inv_sqrt_two_pos.le η ξ
  convert h using 1
  rw [lossConstrainedValue_eq]
  ring

/-- **The separation lemma, corrected** (`lemma D>=eta Delta` of arXiv:2212.03674v3). Let `w`
be a constrained bound at `(η, ξ)`. If `ψ` with decoders feasible at `(η, ξ₀)` is Correct with
probability `≥ w + Δ` in the Hadamard basis, and `φ` with decoders feasible at `(η, ξ₀)` is in
the computational basis, then `D(ψ, φ) ≥ min(ξ - ξ₀, 2Δ)`: the relaxation slack `ξ` caps the
separation (the printed proof sets `ξ := D(ψ, φ)` for a fixed relaxation `ξ = 0.001`). -/
theorem le_traceDist_of_isLossConstrainedBound {η ξ ξ₀ w Δ : ℝ}
    (hw : IsLossConstrainedBound η ξ w) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ψ φ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hψ1 : trace ψ = 1) (hφ : φ.PosSemidef) (hφ1 : trace φ = 1)
    {P₀ Q₀ P₁ Q₁ : _} (h1 : LossFeasible η ξ₀ P₁ Q₁ ψ) (h0 : LossFeasible η ξ₀ P₀ Q₀ φ)
    (hξ : ξ₀ ≤ ξ) (hc1 : w + Δ ≤ lossCorrect true P₁ Q₁ ψ)
    (hc0 : w + Δ ≤ lossCorrect false P₀ Q₀ φ) :
    min (ξ - ξ₀) (2 * Δ) ≤ Broadcast.traceDist ψ φ := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hD1 : Broadcast.traceDist ψ φ < ξ - ξ₀ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hD2 : Broadcast.traceDist ψ φ < 2 * Δ := lt_of_lt_of_le hlt (min_le_right _ _)
  have htr : trace ψ = trace φ := by rw [hψ1, hφ1]
  have hf1 : LossFeasible η ξ P₁ Q₁ φ :=
    (h1.of_traceDist_le htr le_rfl).mono (by linarith)
  have hf0 : LossFeasible η ξ P₀ Q₀ φ := h0.mono hξ
  have hb := hw A B φ P₀ Q₀ P₁ Q₁ hφ hφ1 hf0 hf1
  have hc := abs_lossCorrect_sub_le true P₁ Q₁ htr
  have := (abs_le.mp hc).1
  linarith [(abs_le.mp hc).2]

/-- **Separation without slack from a Lagrangian bound** (`0 ≤ λ ≤ 1`): if `ψ` (Hadamard basis)
and `φ` (computational basis) each have `⊥` probability at least `1 - η` and Correct probability
at least `W - λ(1 - η) + Δ`, then `D(ψ, φ) ≥ 2Δ`. For BB84 (`λ = 1/√2`, `W = β`) and the paper's
normalization (`Correct ≥ η(w(η) + Δ)`) this is `D ≥ 2ηΔ`, twice the printed `ηΔ`. -/
theorem two_mul_le_traceDist_of_isLossLinearBound {lam W η Δ : ℝ} (hW : IsLossLinearBound lam W)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ψ φ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hψ1 : trace ψ = 1) (hφ : φ.PosSemidef) (hφ1 : trace φ = 1) {P₀ Q₀ P₁ Q₁ : _}
    (hb1 : 1 - η ≤ lossBoth P₁ Q₁ ψ) (hb0 : 1 - η ≤ lossBoth P₀ Q₀ φ)
    (hc1 : W - lam * (1 - η) + Δ ≤ lossCorrect true P₁ Q₁ ψ)
    (hc0 : W - lam * (1 - η) + Δ ≤ lossCorrect false P₀ Q₀ φ) :
    2 * Δ ≤ Broadcast.traceDist ψ φ := by
  have htr : trace ψ = trace φ := by rw [hψ1, hφ1]
  have hE := isEffect_guessOp (isEffect_lossEffect true hlam0 hlam1) P₁ Q₁
  have hc := abs_effectScore_sub_le_traceDist hE htr
  rw [← lossScore_eq_effectScore, ← lossScore_eq_effectScore] at hc
  have hb := hW A B φ P₀ Q₀ P₁ Q₁ hφ hφ1
  rw [lossScore, lossScore] at hb hc
  have := (abs_le.mp hc).2
  nlinarith

end NLQC.Core.LossBB84
