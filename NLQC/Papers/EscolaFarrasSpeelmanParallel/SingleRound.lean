module

public import NLQC.Core.Games.BB84MoEGame
public import NLQC.Core.Workspace.BoundedWorkspaceStrategy

@[expose] public section

/-!
# Escolà-Farràs–Speelman: fixed-state f-BB84 bounds for one round
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanParallel

open Matrix NLQC NLQC.Core NLQC.Core.BB84Game NLQC.Core.DecoderScore
  NLQC.Core.BoundedWorkspace
open scoped ComplexOrder

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B]

/-- **The FIS success** of the decoders `d x y` (two-outcome POVMs of both attackers) on the
fixed state `ρ`, for the basis function `f`, with uniform inputs. -/
noncomputable def fisSuccess (f : X → Y → Bool) (d : X → Y → POVMDecoder A B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  inputAverage fun x y => povmTest (f x y) (d x y) ρ

/-- The number `n_z` of inputs `(x, y)` with `f(x, y) = z`. -/
def basisCount (f : X → Y → Bool) (z : Bool) : ℕ :=
  (Finset.univ.filter fun p : X × Y => f p.1 p.2 = z).card

theorem sum_sum_ite_eq (f : X → Y → Bool) (a b : ℝ) :
    ∑ x, ∑ y, (if f x y then b else a) = basisCount f false * a + basisCount f true * b := by
  classical
  rw [← Fintype.sum_prod_type']
  simp only [basisCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases f p.1 p.2 <;> simp

theorem basisCount_add (f : X → Y → Bool) :
    (basisCount f false + basisCount f true : ℝ) = Fintype.card X * Fintype.card Y := by
  have h := sum_sum_ite_eq f 1 1
  simp only [ite_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

/-- **The FIS success against the optimized scores**: `ω ≤ (n_0 s_0(ρ) + n_1 s_1(ρ))/N`. -/
theorem fisSuccess_le_counts (f : X → Y → Bool) (d : X → Y → POVMDecoder A B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    fisSuccess f d ρ ≤ ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
      (basisCount f false * optScore (povmTest false) ρ +
        basisCount f true * optScore (povmTest true) ρ) := by
  rw [fisSuccess, inputAverage, ← sum_sum_ite_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (by positivity)
  cases f x y
  · exact (isDecoderTest_povmTest false).le_optScore _ _
  · exact (isDecoderTest_povmTest true).le_optScore _ _

theorem two_term_le {q₀ q₁ o₀ o₁ b : ℝ} (hq₀ : 0 ≤ q₀) (ho₀ : 0 ≤ o₀) (ho₁ : 0 ≤ o₁)
    (h : (o₀ + o₁) / 2 ≤ b) : q₀ * o₀ + q₁ * o₁ ≤ 2 * b * max q₀ q₁ := by
  have h0 := mul_le_mul_of_nonneg_right (le_max_left q₀ q₁) ho₀
  have h1 := mul_le_mul_of_nonneg_right (le_max_right q₀ q₁) ho₁
  have hM : 0 ≤ max q₀ q₁ := hq₀.trans (le_max_left _ _)
  nlinarith [mul_le_mul_of_nonneg_left h hM]

/-- **`lem:bound w_psi for f in F`, one round, `γ = 0`**: for every `f` and every state,
`ω ≤ 2β max(q_f(0), q_f(1))` with `q_f(z) = n_z/N`. -/
theorem lem_bound_w_psi_single (f : X → Y → Bool) (d : X → Y → POVMDecoder A B)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    fisSuccess f d ρ ≤ 2 * beta * max
      ((basisCount f false : ℝ) / (Fintype.card X * Fintype.card Y))
      ((basisCount f true : ℝ) / (Fintype.card X * Fintype.card Y)) := by
  have h := fisSuccess_le_counts f d ρ
  have hm := optScore_povmTest_mean_le hρ hρ1
  have h0 := (optScore_povmTest_mem_Icc hρ hρ1 false).1
  have h1 := (optScore_povmTest_mem_Icc hρ hρ1 true).1
  have heq : ((Fintype.card X : ℝ) * Fintype.card Y)⁻¹ *
      (basisCount f false * optScore (povmTest false) ρ +
        basisCount f true * optScore (povmTest true) ρ) =
      (basisCount f false : ℝ) / (Fintype.card X * Fintype.card Y) *
          optScore (povmTest false) ρ +
        (basisCount f true : ℝ) / (Fintype.card X * Fintype.card Y) *
          optScore (povmTest true) ρ := by
    ring
  rw [heq] at h
  exact h.trans (two_term_le (by positivity) h0 h1 hm)

/-- **`lemma:w_FS` and `coro:w_psi<=...`, one round, `γ = 0`**: for a balanced `f`
(`n_0 = n_1`), every FIS strategy on every state succeeds with probability at most `β`. -/
theorem lemma_w_FS_single (f : X → Y → Bool) (hf : basisCount f false = basisCount f true)
    (d : X → Y → POVMDecoder A B) {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) : fisSuccess f d ρ ≤ beta := by
  have h := fisSuccess_le_counts f d ρ
  have hm := optScore_povmTest_mean_le hρ hρ1
  have hc := basisCount_add f
  rw [hf] at h hc
  set N : ℝ := Fintype.card X * Fintype.card Y
  rcases (show (0 : ℝ) ≤ N by positivity).eq_or_lt with hN | hN
  · rw [← hN, _root_.inv_zero, zero_mul] at h
    linarith [half_lt_beta]
  · have hn : (basisCount f true : ℝ) ≠ 0 := by
      intro h0
      rw [h0] at hc
      linarith
    have : N⁻¹ * (basisCount f true * optScore (povmTest false) ρ +
        basisCount f true * optScore (povmTest true) ρ) =
        (optScore (povmTest false) ρ + optScore (povmTest true) ρ) / 2 := by
      rw [← hc]
      field_simp
      ring
    linarith

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- **`rmk:Breidbart_attack`, one round**: the Breidbart state with both attackers always
answering `0` succeeds with probability `β`, for every `f`. -/
theorem rmk_Breidbart_attack_single [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    fisSuccess f (fun _ _ => (constPOVM Unit, constPOVM Unit)) breidbartState = beta := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [fisSuccess, inputAverage, povmTest_breidbartState, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

end NLQC.Papers.EscolaFarrasSpeelmanParallel
