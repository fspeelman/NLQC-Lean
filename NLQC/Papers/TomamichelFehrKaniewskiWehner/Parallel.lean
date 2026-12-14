module

public import NLQC.Papers.TomamichelFehrKaniewskiWehner.BB84
public import NLQC.Core.Protocols.ParallelBB84Game

@[expose] public section

/-!
# Tomamichel–Fehr–Kaniewski–Wehner: parallel repetition of the BB84 monogamy game
-/

namespace NLQC.Papers.TomamichelFehrKaniewskiWehner

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.MoE
  NLQC.Core.BB84Game NLQC.Core.DecoderScore
open scoped ComplexOrder

/-- **`th:perfect`**: for every `n`, every strategy for `G_BB84^{×n}` (any state on
`A ⊗ B ⊗ C` with arbitrary finite `B`, `C`, arbitrary POVMs) wins with probability at most
`(1/2 + 1/(2√2))^n`, and the product Breidbart strategy attains it. -/
theorem th_perfect (n : ℕ) :
    (∀ {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (S : MoEStrategy (Fin n → Fin 2) B C (Fin n → Bool) (Fin n → Fin 2)),
        S.pwin (parallelBB84MoEGame n) ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n) ∧
    (parallelBreidbartMoEStrategy (n := n)).pwin (parallelBB84MoEGame n) =
      (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n := by
  rw [← beta_eq_tfkw]
  exact parallelBB84MoE_value

/-- **`th:gen` for orthonormal referee bases** (perfect guessing): Tomamichel's lemma with the
POVM overlap bound, for any number of bases and rounds, every state and all POVMs. -/
theorem th_gen_orthonormal {A B R X Θ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X] [Fintype Θ]
    [DecidableEq Θ] (u : Θ → X → R → ℂ)
    (hu : ∀ θ x x', star (u θ x) ⬝ᵥ u θ x' = if x = x' then 1 else 0)
    (π : Θ → Equiv.Perm Θ) (hπ : ∀ θ, Function.Injective fun k => π k θ) (c : Θ → ℝ)
    (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k θ x y, ‖star (u θ x) ⬝ᵥ u (π k θ) y‖ ≤ c k)
    (P : Θ → FinitePOVM A X) (Q : Θ → FinitePOVM B X)
    {ρ : Matrix ((A × B) × R) ((A × B) × R) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ θ, effectScore (guessOp (fun x => pureState (u θ x)) (P θ) (Q θ)) ρ ≤ ∑ k, c k :=
  sum_effectScore_guessOp_le_of_latin u hu π hπ c hc0 hc P Q hρ hρ1

/-- **`th:gen` with `Q_{γ,γ'}^n` and `eq:error`** (`|Θ| = 2`, BB84): for every state and all POVMs,
the winning probability with at most `r` errors for Bob and `r'` for Charlie is at most
`|B_r| |B_{r'}| β^n`, and at most `(e^{h(γ) + h(γ')} β)^n` when `r ≤ γ n`, `r' ≤ γ' n`. -/
theorem th_gen_bb84_errors {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ρ : Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) {γ γ' : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 2) (hγ0' : 0 < γ') (hγ' : γ' ≤ 1 / 2) {r r' : ℕ} (hr : (r : ℝ) ≤ γ * n)
    (hr' : (r' : ℝ) ≤ γ' * n) :
    (∑ θ, effectScore (robustBB84GuessOp θ (P θ) (Q θ) r r') ρ) / 2 ^ n ≤
        (errorPatterns n r).card * (errorPatterns n r').card * beta ^ n ∧
      (∑ θ, effectScore (robustBB84GuessOp θ (P θ) (Q θ) r r') ρ) / 2 ^ n ≤
        (Real.exp (Real.binEntropy γ + Real.binEntropy γ') * beta) ^ n :=
  ⟨robustBB84Score_mean_le hρ hρ1 P Q r r',
    robustBB84Score_mean_le_exp hρ hρ1 P Q hγ0 hγ hγ0' hγ' hr hr'⟩

/-- **`th:gen` with `Q_γ^n`** (Charlie must guess Bob's string): `p_win ≤ |B_r| β^n ≤
(e^{h(γ)} β)^n`. -/
theorem th_gen_bb84_common_errors {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {ρ : Matrix ((A × B) × (Fin n → Fin 2)) ((A × B) × (Fin n → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (P : (Fin n → Bool) → FinitePOVM A (Fin n → Fin 2))
    (Q : (Fin n → Bool) → FinitePOVM B (Fin n → Fin 2)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ 1 / 2) {r : ℕ} (hr : (r : ℝ) ≤ γ * n) :
    (∑ θ, effectScore (sameAnswerBB84GuessOp θ (P θ) (Q θ) r) ρ) / 2 ^ n ≤
        (errorPatterns n r).card * beta ^ n ∧
      (∑ θ, effectScore (sameAnswerBB84GuessOp θ (P θ) (Q θ) r) ρ) / 2 ^ n ≤
        (Real.exp (Real.binEntropy γ) * beta) ^ n :=
  ⟨sameAnswerBB84Score_mean_le hρ hρ1 P Q r, sameAnswerBB84Score_mean_le_exp hρ hρ1 P Q hγ0 hγ hr⟩

/-- **Erratum in the proof of `th:gen`**: for BB84, `‖|0⟩⟨0| · |+⟩⟨+|‖ ≥ 1/√2`, while
`c(G_BB84) = 1/2 < 1/√2`; the displayed bound `c(G)^t` (`t = 1`) must read `c(G)^{t/2}`. -/
theorem th_gen_display_typo :
    (Real.sqrt 2)⁻¹ ≤ opNorm (pureState (qubitBasis false 0) * pureState (qubitBasis true 0)) ∧
      (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
  refine ⟨?_, ?_⟩
  · set v := qubitBasis true 0
    have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
      have h := star_qubitBasis_dotProduct_self true 0
      rw [EuclideanSpace.norm_eq]
      have : ∑ i, ‖v i‖ ^ 2 = 1 := by
        have h2 : (∑ i, ‖v i‖ ^ 2 : ℝ) = (star v ⬝ᵥ v).re := by
          simp [dotProduct, Complex.mul_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [h2, h]; simp
      simp [this]
    have hM := norm_toCLM_le (pureState (qubitBasis false 0) * pureState (qubitBasis true 0))
      (WithLp.toLp 2 v)
    rw [hv, mul_one] at hM
    refine le_trans (le_of_eq ?_) hM
    rw [toCLM_apply]
    simp [v, pureState, qubitBasis, compVec, hadVec, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, EuclideanSpace.norm_eq, vecMulVec_apply]
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 2 := by positivity
    rw [abs_of_pos hs0, Real.sqrt_sq (by positivity)]
    field_simp
    nlinarith
  · have h : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end NLQC.Papers.TomamichelFehrKaniewskiWehner
