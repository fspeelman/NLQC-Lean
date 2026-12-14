module

public import NLQC.Core.Games.BB84MoEGame
public import NLQC.Core.Workspace.BB84WorkspaceGame

@[expose] public section

/-!
# Tomamichel–Fehr–Kaniewski–Wehner: the single-shot BB84 monogamy game
-/

namespace NLQC.Papers.TomamichelFehrKaniewskiWehner

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.MoE
  NLQC.Core.BB84Game NLQC.Core.DecoderScore
open scoped ComplexOrder

/-- The TFKW value `1/2 + 1/(2√2)` is `β`. -/
theorem beta_eq_tfkw : beta = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  rw [beta]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- **`lm:norm-monotonicity`**: if `A†A ≥ B†B`, then `‖B L‖ ≤ ‖A L‖`. -/
theorem lm_norm_monotonicity {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : (Aᴴ * A - Bᴴ * B).PosSemidef) (L : Matrix n n ℂ) : opNorm (B * L) ≤ opNorm (A * L) :=
  opNorm_mul_le_of_gram_le h L

/-- **`lm:mykittaneh`**: for `A_i ≥ 0` and permutations `π^k` that are mutually orthogonal
(`k ↦ π^k(i)` injective), `‖Σ_i A_i‖ ≤ Σ_k c_k` whenever `‖√A_i √A_{π^k(i)}‖ ≤ c_k`. -/
theorem lm_mykittaneh {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    (R : ι → Matrix d d ℂ) (hR : ∀ i, (R i).PosSemidef) (π : ι → Equiv.Perm ι)
    (hπ : ∀ i, Function.Injective fun k => π k i) (c : ι → ℝ)
    (hc : ∀ k i, opNorm (msqrt (R i) * msqrt (R (π k i))) ≤ c k) :
    opNorm (∑ i, R i) ≤ ∑ k, c k :=
  opNorm_sum_le_of_latin R hR π hπ c hc

/-- **`th:perfect` for one round**: every strategy for `G_BB84` (any state on `A ⊗ B ⊗ C`,
arbitrary finite `B`, `C`, any POVMs) wins with probability at most `1/2 + 1/(2√2)`, and the
Breidbart strategy attains it. -/
theorem th_perfect_single :
    (∀ {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (S : MoEStrategy (Fin 2) B C Bool (Fin 2)),
        S.pwin bb84MoEGame ≤ 1 / 2 + 1 / (2 * Real.sqrt 2)) ∧
    breidbartMoEStrategy.pwin bb84MoEGame = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  rw [← beta_eq_tfkw]
  exact bb84MoE_value

/-- **`th:gen` for two bases, one round, perfect guessing**: for a two-basis MoE game whose
referee measurements are orthonormal bases `u`, `v` with `|⟨u_x|v_y⟩|² ≤ c` for all `x, y`
(`c ≥ c(G)`), every strategy wins with probability at most `(1 + √c)/2`. -/
theorem th_gen_two_bases_single {A B C X : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (G : MoEGame A Bool X) (S : MoEStrategy A B C Bool X) {u v : X → A → ℂ}
    (hGu : ∀ x, (G.povm false).effect x = pureState (u x))
    (hGv : ∀ y, (G.povm true).effect y = pureState (v y))
    (hu : ∀ x, star (u x) ⬝ᵥ u x = 1) (hv : ∀ y, star (v y) ⬝ᵥ v y = 1) {c : ℝ}
    (hc : ∀ x y, ‖star (u x) ⬝ᵥ v y‖ ^ 2 ≤ c) :
    S.pwin G ≤ (1 + Real.sqrt c) / 2 :=
  pwin_le_of_rankOne G S hGu hGv hu hv fun x y =>
    Real.le_sqrt_of_sq_le (hc x y)

/-- **The fixed-state form**: for every density matrix on
`(B × C) × A` (referee qubit `A` last), the optimized scores over all two-outcome POVMs and
over all channel decoders, chosen separately for each basis, satisfy
`(s_0(ρ) + s_1(ρ))/2 ≤ 1/2 + 1/(2√2)`. -/
theorem bb84_fixedState {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {ρ : Matrix ((B × C) × Fin 2) ((B × C) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (optScore (povmTest false) ρ + optScore (povmTest true) ρ) / 2 ≤
        1 / 2 + 1 / (2 * Real.sqrt 2) ∧
      (optScore (channelTest false) ρ + optScore (channelTest true) ρ) / 2 ≤
        1 / 2 + 1 / (2 * Real.sqrt 2) := by
  rw [← beta_eq_tfkw]
  exact ⟨optScore_povmTest_mean_le hρ hρ1, optScore_channelTest_mean_le hρ hρ1⟩

/-- **The Breidbart attack in the bounded-workspace model**: without pre-shared entanglement,
from the Bell input on the intercepted qubit, Alice measures in the Breidbart basis and both
attackers output her outcome; the BB84 success is `1/2 + 1/(2√2)` on every input. -/
theorem bb84_breidbart_workspace (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (x : X) (y : Y) :
    (breidbartStrategy X Y).bb84Success f x y = 1 / 2 + 1 / (2 * Real.sqrt 2) := by
  rw [bb84Success_breidbartStrategy, beta_eq_tfkw]

end NLQC.Papers.TomamichelFehrKaniewskiWehner
