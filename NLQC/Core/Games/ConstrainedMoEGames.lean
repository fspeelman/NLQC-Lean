module

public import NLQC.Core.Games.ConstrainedExtendedGame
public import NLQC.Core.Games.LossAnticommutingBases

@[expose] public section

/-!
# Lossy monogamy games as constrained extended games
-/

namespace NLQC.Core.ConstrainedGame

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.LossBB84 NLQC.Core.LossMultiBasis NLQC.Core.BB84Game
open scoped ComplexOrder Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The lossy monogamy game** with referee bases `E x`: `q = 1/|X|` on `z = x = y`, payoff
`1` iff both answers equal the referee's outcome. -/
noncomputable def lossyMoEGame (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    ExtGame X X X (Fin 2) Answer Answer (Fin 2) where
  q z x y := if z = x then (if x = y then 1 / (Fintype.card X : ℝ) else 0) else 0
  ref z v := E z v
  pay _ _ _ v a b := if a = some v then (if b = some v then 1 else 0) else 0

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- The strategy `(ρ, P, Q)` with the same basis for both players. -/
def moeStrategy (P : X → FinitePOVM HA Answer) (Q : X → FinitePOVM HB Answer)
    (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ) :
    TensorStrategy HA HB X X Answer Answer (Fin 2) :=
  ⟨ρ, P, Q⟩

/-- **The value is the mean Correct probability.** -/
theorem value_moeStrategy (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (P : X → FinitePOVM HA Answer) (Q : X → FinitePOVM HB Answer)
    (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ) :
    value (lossyMoEGame E) (moeStrategy P Q ρ) =
      (∑ x, corr (E x) (P x) (Q x) ρ) / Fintype.card X := by
  simp only [value, linVal, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [lossyMoEGame, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single z (fun y _ hy => by simp [lossyMoEGame, Ne.symm hy]) (by simp)]
  simp only [corr, corrOp, effectScore_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (some v) (fun a _ ha => by simp [lossyMoEGame, ha]) (by simp)]
  rw [Finset.sum_eq_single (some v) (fun b _ hb => by simp [lossyMoEGame, hb]) (by simp)]
  simp only [lossyMoEGame, prob, jointOp, moeStrategy, ite_true]
  ring

/-- **The loss probability is the mean `⊥` probability.** -/
theorem lossProb_moeStrategy (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (P : X → FinitePOVM HA Answer) (Q : X → FinitePOVM HB Answer)
    (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ) :
    lossProb (lossyMoEGame E) (moeStrategy P Q ρ) none none =
      (∑ x, lossBoth (P x) (Q x) ρ) / Fintype.card X := by
  simp only [lossProb, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [lossyMoEGame, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single z (fun y _ hy => by simp [lossyMoEGame, Ne.symm hy]) (by simp)]
  simp only [lossyMoEGame, bothBot, moeStrategy, ite_true, lossBoth, bothOp]
  ring

/-- The game operator of the score is `Σ_x corrOp / |X|`. -/
theorem gameOp_lossyMoEGame (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (P : X → FinitePOVM HA Answer) (Q : X → FinitePOVM HB Answer)
    (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ) :
    gameOp (lossyMoEGame E) (moeStrategy P Q ρ)
        (fun z x y v a b => (lossyMoEGame E).q z x y * (lossyMoEGame E).pay z x y v a b) =
      ((1 / (Fintype.card X : ℝ) : ℝ) : ℂ) • ∑ x, corrOp (E x) (P x) (Q x) := by
  simp only [gameOp, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [lossyMoEGame, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single z (fun y _ hy => by simp [lossyMoEGame, Ne.symm hy]) (by simp)]
  simp only [corrOp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (some v) (fun a _ ha => by simp [lossyMoEGame, ha]) (by simp)]
  rw [Finset.sum_eq_single (some v) (fun b _ hb => by simp [lossyMoEGame, hb]) (by simp)]
  simp [lossyMoEGame, jointOp, moeStrategy]

/-- The loss operator is `Σ_x bothOp / |X|`. -/
theorem lossOp_lossyMoEGame (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (P : X → FinitePOVM HA Answer) (Q : X → FinitePOVM HB Answer)
    (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ) :
    lossOp (lossyMoEGame E) (moeStrategy P Q ρ) none none =
      ((1 / (Fintype.card X : ℝ) : ℝ) : ℂ) • ∑ x, bothOp (P x) (Q x) := by
  simp only [lossOp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z (fun x _ hx => by simp [lossyMoEGame, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single z (fun y _ hy => by simp [lossyMoEGame, Ne.symm hy]) (by simp)]
  simp [lossyMoEGame, moeStrategy, bothOp]

/-! ### The six-state game and the two-basis regression instance -/

/-- **The six-state lossy game in the interface**: under arbitrary satisfied linear constraints
(for instance no mismatch) and response rate at most `η`,
`value ≤ (1 + 1/√3)/2 - λ₃ (1 - η)`; obtained from the generic Lagrangian theorem with the
operator certificate `posSemidef_sum_lossOp_le_of_orthogonal`. -/
theorem sixState_value_le_of_respAtMost {L : Type} [Fintype L]
    (C : LinConstraints L (Fin 3) (Fin 3) (Fin 3) (Fin 2) Answer Answer)
    (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (hC : Satisfies (lossyMoEGame sixState) C (moeStrategy P Q ρ)) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤
      (1 + (Real.sqrt 3)⁻¹) / 2 - sixStateLossWeight * (1 - η) := by
  have hpos : 0 < Real.sqrt 3 := by positivity
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlam : 4 * sixStateLossWeight ≤ 2 + 1 / Real.sqrt (Fintype.card (Fin 3)) := by
    simp only [sixStateLossWeight, Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hop := posSemidef_sum_lossOp_le_of_orthogonal sixStateBloch blochNormSq_sixStateBloch
    (fun x y h => blochDot_sixStateBloch h) P Q (t := Real.sqrt 3) hpos
    (by simp [Real.sq_sqrt]) (by simp only [Fintype.card_fin, Nat.cast_ofNat]; nlinarith) hlam
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hop
  have h13 : (0 : ℂ) ≤ ((1 / 3 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  have hcert := hop.smul h13
  have h := value_le_of_lagrangian (lossyMoEGame sixState) C (moeStrategy P Q ρ) none none
    (fun _ => 0) (ν := sixStateLossWeight) (κ := (1 + (Real.sqrt 3)⁻¹) / 2)
    (by unfold sixStateLossWeight; positivity) ?_ hρ hρ1 hC hresp
  · simpa using h
  · have e : (fun z x y v a b => (lossyMoEGame sixState).q z x y *
        (lossyMoEGame sixState).pay z x y v a b - ∑ ℓ : L, (0 : ℝ) * C.α ℓ z x y v a b) =
        fun z x y v a b => (lossyMoEGame sixState).q z x y *
          (lossyMoEGame sixState).pay z x y v a b := by
      simp
    rw [e, gameOp_lossyMoEGame, lossOp_lossyMoEGame]
    convert hcert using 1
    have e2 : ((1 + (Real.sqrt 3)⁻¹) / 2 : ℝ) = 1 / 3 * ((3 + Real.sqrt 3) / 2) := by
      field_simp
      nlinarith
    rw [e2]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Finset.sum_add_distrib, ← Finset.smul_sum,
      sixState]
    push_cast
    module

/-- **Conditional success in the six-state game**: at answer rate `a = 1 - lossProb > 0`,
`Pr[Correct | not both ⊥] ≤ ((1 + 1/√3)/2 - λ₃)/a + λ₃`. -/
theorem sixState_condValue_le (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (ha : 0 < 1 - lossProb (lossyMoEGame sixState) (moeStrategy P Q ρ) none none) :
    condValue (lossyMoEGame sixState) (moeStrategy P Q ρ) none none ≤
      ((1 + (Real.sqrt 3)⁻¹) / 2 - sixStateLossWeight) /
        (1 - lossProb (lossyMoEGame sixState) (moeStrategy P Q ρ) none none) +
        sixStateLossWeight := by
  refine condValue_le ?_ ha
  rw [value_moeStrategy, lossProb_moeStrategy]
  have h := sixState_mean_corr_add_both_le P Q hρ hρ1
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  exact h

/-- **Regression: the two-basis curve in the interface.** For the lossy BB84 game at response
rate at most `η`, `value ≤ min(η, cos²(π/8) η + sin²(π/8)(1 - η))`, which is attained
(`NLQC.Core.LossBB84.lossOptimum_value`). -/
theorem twoBasis_value_le_of_respAtMost (P : Bool → FinitePOVM HA Answer)
    (Q : Bool → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame bb84Effect) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame bb84Effect) (moeStrategy P Q ρ) ≤ lossOptimum η := by
  rw [RespAtMost, lossProb_moeStrategy] at hresp
  rw [value_moeStrategy]
  simp only [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool] at hresp ⊢
  have h := lossCorrect_mean_le_lossOptimum (P false) (Q false) (P true) (Q true) hρ hρ1
    (η := η) (by linarith)
  simp only [corr_bb84Effect]
  linarith

end NLQC.Core.ConstrainedGame
