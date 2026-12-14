module

public import NLQC.Core.Games.TwoTargetGameBound
public import NLQC.Core.Protocols.KroneckerSum
public import NLQC.Core.Protocols.QubitBases
public import NLQC.Core.Localization.RankOneLocalization
public import NLQC.Math.TwoProjectors

@[expose] public section

/-!
# The sharp BB84 monogamy-of-entanglement bound
-/

namespace NLQC.Core.BB84Game

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder Kronecker

/-! ### Kronecker algebra -/

section KronAlgebra

variable {A B R X : Type}

theorem kron3_sub_middle (M : Matrix A A ℂ) (N N' : Matrix B B ℂ) (G : Matrix R R ℂ) :
    (M ⊗ₖ (N - N')) ⊗ₖ G = (M ⊗ₖ N) ⊗ₖ G - (M ⊗ₖ N') ⊗ₖ G := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply]
  ring

theorem kron3_sub_left (M M' : Matrix A A ℂ) (N : Matrix B B ℂ) (G : Matrix R R ℂ) :
    ((M - M') ⊗ₖ N) ⊗ₖ G = (M ⊗ₖ N) ⊗ₖ G - (M' ⊗ₖ N) ⊗ₖ G := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply]
  ring

theorem kron3_sub_right [DecidableEq R] (M : Matrix A A ℂ) (N : Matrix B B ℂ) (c : ℂ)
    (G G' : Matrix R R ℂ) :
    (M ⊗ₖ N) ⊗ₖ (c • (1 : Matrix R R ℂ) - (G + G')) =
      c • ((M ⊗ₖ N) ⊗ₖ (1 : Matrix R R ℂ)) - (M ⊗ₖ N) ⊗ₖ G - (M ⊗ₖ N) ⊗ₖ G' := by
  ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- `Σ_y (M ⊗ Q_y) ⊗ G = (M ⊗ 1) ⊗ G`. -/
theorem sum_kron3_middle [Fintype B] [DecidableEq B] [Fintype X] (M : Matrix A A ℂ)
    (Q : FinitePOVM B X) (G : Matrix R R ℂ) :
    ∑ y, (M ⊗ₖ Q.effect y) ⊗ₖ G = (M ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ G := by
  rw [← Q.normalized, kronecker_sum, sum_kronecker]

/-- `Σ_x (P_x ⊗ N) ⊗ G = (1 ⊗ N) ⊗ G`. -/
theorem sum_kron3_left [Fintype A] [DecidableEq A] [Fintype X] (P : FinitePOVM A X)
    (N : Matrix B B ℂ) (G : Matrix R R ℂ) :
    ∑ x, (P.effect x ⊗ₖ N) ⊗ₖ G = ((1 : Matrix A A ℂ) ⊗ₖ N) ⊗ₖ G := by
  rw [← P.normalized, sum_kronecker, sum_kronecker]

/-- `1 - P_x ≥ 0` for a POVM element. -/
theorem posSemidef_one_sub_effect [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (P : FinitePOVM A X) (x : X) : (1 - P.effect x).PosSemidef := by
  rw [← P.normalized, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]
  exact posSemidef_sum _ fun k _ => P.positive k

end KronAlgebra

/-! ### Norm monotonicity (TFKW `lm:norm-monotonicity`) -/

/-- **Norm monotonicity** (TFKW `lm:norm-monotonicity`): if `A†A ≥ B†B`, then
`‖B L‖ ≤ ‖A L‖` for every `L`. -/
theorem opNorm_mul_le_of_gram_le {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (h : (Aᴴ * A - Bᴴ * B).PosSemidef) (L : Matrix n n ℂ) : opNorm (B * L) ≤ opNorm (A * L) := by
  refine opNorm_le_of_conjTranspose_mul_self_le (B * L) (opNorm_nonneg _) ?_
  have h1 := sub_conjTranspose_mul_self_posSemidef (A * L) le_rfl
  have h2 := h.conjTranspose_mul_mul_same L
  have heq : opNorm (A * L) ^ 2 • (1 : Matrix n n ℂ) - (B * L)ᴴ * (B * L) =
      (opNorm (A * L) ^ 2 • (1 : Matrix n n ℂ) - (A * L)ᴴ * (A * L)) +
        Lᴴ * (Aᴴ * A - Bᴴ * B) * L := by
    simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [heq]
  exact h1.add h2

/-! ### The generic two-basis bound -/

section Transversal

variable {A B R X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]

/-- **The winning operator** `Π = Σ_x (P_x ⊗ Q_x) ⊗ F_x` on `(A × B) × R`: the referee's effect
`F_x` and both attackers' outcomes `x`. -/
noncomputable def guessOp (F : X → Matrix R R ℂ) (P : FinitePOVM A X) (Q : FinitePOVM B X) :
    Matrix ((A × B) × R) ((A × B) × R) ℂ :=
  ∑ x, (P.effect x ⊗ₖ Q.effect x) ⊗ₖ F x

omit [Fintype R] [DecidableEq R] [DecidableEq X] in
theorem posSemidef_guessOp {F : X → Matrix R R ℂ} (hF : ∀ x, (F x).PosSemidef)
    (P : FinitePOVM A X) (Q : FinitePOVM B X) : (guessOp F P Q).PosSemidef :=
  posSemidef_sum _ fun x _ => ((P.positive x).kronecker (Q.positive x)).kronecker (hF x)

omit [Fintype R] [DecidableEq X] in
/-- **The marginal Loewner bound.** If `F⁰_x + F¹_y ≤ c` for all `x, y`, then for POVMs `P` of
the first attacker and `Q` of the second, `Σ_x (P_x ⊗ 1) ⊗ F⁰_x + Σ_y (1 ⊗ Q_y) ⊗ F¹_y ≤ c`:
the difference is `Σ_{x,y} (P_x ⊗ Q_y) ⊗ (c - F⁰_x - F¹_y)`. Each attacker is tested alone,
the first in basis `0`, the second in basis `1`. -/
theorem posSemidef_smul_one_sub_marginal_add {F₀ F₁ : X → Matrix R R ℂ} {c : ℂ}
    (hc : ∀ x y, (c • (1 : Matrix R R ℂ) - (F₀ x + F₁ y)).PosSemidef)
    (P : FinitePOVM A X) (Q : FinitePOVM B X) :
    (c • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      (∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ x +
        ∑ y, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect y) ⊗ₖ F₁ y)).PosSemidef := by
  have h₃ : ∑ x, ∑ y, (P.effect x ⊗ₖ Q.effect y) ⊗ₖ (c • (1 : Matrix R R ℂ) - (F₀ x + F₁ y)) =
      c • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
        ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ x -
        ∑ y, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect y) ⊗ₖ F₁ y := by
    simp only [kron3_sub_right, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_kron3_middle]
    rw [Finset.sum_comm (f := fun x y => (P.effect x ⊗ₖ Q.effect y) ⊗ₖ F₁ y)]
    simp only [sum_kron3_left, one_kronecker_one]
  rw [← sub_sub, ← h₃]
  exact posSemidef_sum _ fun x _ => posSemidef_sum _ fun y _ =>
    ((P.positive x).kronecker (Q.positive y)).kronecker (hc x y)

omit [Fintype R] in
/-- **The two-basis Loewner bound.** If `F⁰_x + F¹_y ≤ c` for all `x, y`, then
`Π⁰ + Π¹ ≤ c · 1` for all POVMs `P⁰, Q⁰, P¹, Q¹`: the difference is
`Σ_x (P⁰_x ⊗ (1 - Q⁰_x)) ⊗ F⁰_x + Σ_y ((1 - P¹_y) ⊗ Q¹_y) ⊗ F¹_y
 + Σ_{x,y} (P⁰_x ⊗ Q¹_y) ⊗ (c - F⁰_x - F¹_y)`. -/
theorem posSemidef_smul_one_sub_guessOp_add {F₀ F₁ : X → Matrix R R ℂ}
    (hF₀ : ∀ x, (F₀ x).PosSemidef) (hF₁ : ∀ x, (F₁ x).PosSemidef) {c : ℂ}
    (hc : ∀ x y, (c • (1 : Matrix R R ℂ) - (F₀ x + F₁ y)).PosSemidef)
    (P₀ P₁ : FinitePOVM A X) (Q₀ Q₁ : FinitePOVM B X) :
    (c • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      (guessOp F₀ P₀ Q₀ + guessOp F₁ P₁ Q₁)).PosSemidef := by
  set T₁ := ∑ x, (P₀.effect x ⊗ₖ (1 - Q₀.effect x)) ⊗ₖ F₀ x
  set T₂ := ∑ y, ((1 - P₁.effect y) ⊗ₖ Q₁.effect y) ⊗ₖ F₁ y
  set T₃ := ∑ x, ∑ y, (P₀.effect x ⊗ₖ Q₁.effect y) ⊗ₖ (c • (1 : Matrix R R ℂ) - (F₀ x + F₁ y))
  have h₁ : T₁ = ∑ x, (P₀.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ x - guessOp F₀ P₀ Q₀ := by
    simp only [T₁, guessOp, kron3_sub_middle, Finset.sum_sub_distrib]
  have h₂ : T₂ = ∑ y, ((1 : Matrix A A ℂ) ⊗ₖ Q₁.effect y) ⊗ₖ F₁ y - guessOp F₁ P₁ Q₁ := by
    simp only [T₂, guessOp, kron3_sub_left, Finset.sum_sub_distrib]
  have h₃ : T₃ = c • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      ∑ x, (P₀.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ x -
      ∑ y, ((1 : Matrix A A ℂ) ⊗ₖ Q₁.effect y) ⊗ₖ F₁ y := by
    simp only [T₃, kron3_sub_right, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_kron3_middle]
    rw [Finset.sum_comm (f := fun x y => (P₀.effect x ⊗ₖ Q₁.effect y) ⊗ₖ F₁ y)]
    simp only [sum_kron3_left, one_kronecker_one]
  have hT : c • (1 : Matrix ((A × B) × R) ((A × B) × R) ℂ) -
      (guessOp F₀ P₀ Q₀ + guessOp F₁ P₁ Q₁) = T₁ + T₂ + T₃ := by
    rw [h₁, h₂, h₃]
    abel
  rw [hT]
  refine (PosSemidef.add (PosSemidef.add ?_ ?_) ?_)
  · exact posSemidef_sum _ fun x _ =>
      ((P₀.positive x).kronecker (posSemidef_one_sub_effect Q₀ x)).kronecker (hF₀ x)
  · exact posSemidef_sum _ fun y _ =>
      ((posSemidef_one_sub_effect P₁ y).kronecker (Q₁.positive y)).kronecker (hF₁ y)
  · exact posSemidef_sum _ fun x _ => posSemidef_sum _ fun y _ =>
      ((P₀.positive x).kronecker (Q₁.positive y)).kronecker (hc x y)

/-- **The two-basis game bound.** For every density matrix `ρ` on `(A × B) × R` and all POVMs,
`Re Tr(Π⁰ ρ) + Re Tr(Π¹ ρ) ≤ c` whenever `F⁰_x + F¹_y ≤ c` for all `x, y`. -/
theorem re_trace_guessOp_add_le {F₀ F₁ : X → Matrix R R ℂ}
    (hF₀ : ∀ x, (F₀ x).PosSemidef) (hF₁ : ∀ x, (F₁ x).PosSemidef) {c : ℝ}
    (hc : ∀ x y, ((c : ℂ) • (1 : Matrix R R ℂ) - (F₀ x + F₁ y)).PosSemidef)
    (P₀ P₁ : FinitePOVM A X) (Q₀ Q₁ : FinitePOVM B X) {ρ : Matrix ((A × B) × R) ((A × B) × R) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    effectScore (guessOp F₀ P₀ Q₀) ρ + effectScore (guessOp F₁ P₁ Q₁) ρ ≤ c := by
  have h := effectScore_nonneg (posSemidef_smul_one_sub_guessOp_add hF₀ hF₁ hc P₀ P₁ Q₀ Q₁) hρ
  rw [effectScore, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, hρ1, smul_eq_mul, mul_one, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re] at h
  rw [effectScore, effectScore]
  linarith

omit [Fintype R] in
/-- `Π` is an effect when every `F_x` is. -/
theorem isEffect_guessOp {F : X → Matrix R R ℂ} (hF : ∀ x, IsEffect (F x)) (P : FinitePOVM A X)
    (Q : FinitePOVM B X) : IsEffect (guessOp F P Q) := by
  refine ⟨posSemidef_guessOp (fun x => (hF x).1) P Q, ?_⟩
  have h : 1 - guessOp F P Q = ∑ x, (P.effect x ⊗ₖ (1 - Q.effect x)) ⊗ₖ F x +
      ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 - F x) := by
    have h1 : ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 - F x) =
        1 - ∑ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F x := by
      have hk : ∀ x, (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 - F x) =
          (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix R R ℂ) -
            (P.effect x ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F x := fun x => by
        ext ⟨⟨a, b⟩, r⟩ ⟨⟨a', b'⟩, r'⟩
        simp only [kroneckerMap_apply, Matrix.sub_apply]
        ring
      simp only [hk, Finset.sum_sub_distrib, ← sum_kronecker, P.normalized, one_kronecker_one]
    rw [h1]
    simp only [guessOp, kron3_sub_middle, Finset.sum_sub_distrib]
    abel
  rw [h]
  refine PosSemidef.add ?_ ?_
  · exact posSemidef_sum _ fun x _ =>
      ((P.positive x).kronecker (posSemidef_one_sub_effect Q x)).kronecker (hF x).1
  · exact posSemidef_sum _ fun x _ =>
      ((P.positive x).kronecker PosSemidef.one).kronecker (hF x).2

/-- **Two orthonormal bases with overlaps at most `m`** (TFKW `th:gen`, `|Θ| = 2`, `n = 1`,
perfect guessing): `Re Tr(Π⁰ ρ) + Re Tr(Π¹ ρ) ≤ 1 + m`. -/
theorem re_trace_rankOne_guessOp_add_le {u v : X → R → ℂ} (hu : ∀ x, star (u x) ⬝ᵥ u x = 1)
    (hv : ∀ y, star (v y) ⬝ᵥ v y = 1) {m : ℝ} (hm : ∀ x y, ‖star (u x) ⬝ᵥ v y‖ ≤ m)
    (P₀ P₁ : FinitePOVM A X) (Q₀ Q₁ : FinitePOVM B X) {ρ : Matrix ((A × B) × R) ((A × B) × R) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    effectScore (guessOp (fun x => pureState (u x)) P₀ Q₀) ρ +
      effectScore (guessOp (fun y => pureState (v y)) P₁ Q₁) ρ ≤ 1 + m := by
  refine re_trace_guessOp_add_le (fun x => posSemidef_vecMulVec_self_star _)
    (fun x => posSemidef_vecMulVec_self_star _) (fun x y => ?_) P₀ P₁ Q₀ Q₁ hρ hρ1
  have h := posSemidef_smul_one_sub_vecMulVec_add (hu x) (hv y)
  have hd : ((((1 + m) - (1 + ‖star (u x) ⬝ᵥ v y‖) : ℝ) : ℂ) • (1 : Matrix R R ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith [hm x y]))
  convert hd.add h using 1
  simp only [Complex.ofReal_sub, sub_smul]
  abel

end Transversal

/-! ### BB84 -/

/-- **The sharp BB84 game value** `β = (1 + 1/√2)/2 = cos²(π/8) ≈ 0.854`. -/
noncomputable def beta : ℝ := (1 + (Real.sqrt 2)⁻¹) / 2

theorem beta_eq : beta = (2 + Real.sqrt 2) / 4 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [beta]
  field_simp
  linarith

theorem beta_eq_cos_sq : beta = Real.cos (Real.pi / 8) ^ 2 := by
  rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity), beta_eq]
  norm_num

theorem beta_lt_one : beta < 1 := by
  have h : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  rw [beta]
  linarith

theorem half_lt_beta : 1 / 2 < beta := by
  have : 0 < (Real.sqrt 2)⁻¹ := by positivity
  rw [beta]
  linarith

theorem pureState_qubitBasis_sum (θ : Bool) : ∑ x, pureState (qubitBasis θ x) = 1 := by
  ext q q'
  simp only [Matrix.sum_apply, pureState, vecMulVec_apply, Pi.star_apply]
  rw [qubitBasis_complete θ q q', Matrix.one_apply]

theorem star_qubitBasis_dotProduct_self (θ : Bool) (x : Fin 2) :
    star (qubitBasis θ x) ⬝ᵥ qubitBasis θ x = 1 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  cases θ <;> fin_cases x <;>
    simp [qubitBasis, compVec, hadVec, dotProduct, Fin.sum_univ_two, hs] <;>
    linear_combination 2 * h

/-- **The BB84 overlap**: `|⟨x|H|y⟩| = 1/√2` for all bits `x, y`. -/
theorem norm_star_compVec_dotProduct_hadVec (x y : Fin 2) :
    ‖star (qubitBasis false x) ⬝ᵥ qubitBasis true y‖ = (Real.sqrt 2)⁻¹ := by
  have hpos : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  fin_cases x <;> fin_cases y <;>
    simp [qubitBasis, compVec, hadVec, dotProduct, Fin.sum_univ_two, ← Complex.ofReal_inv,
      Complex.norm_real]

/-- The referee's effect `|θ_x⟩⟨θ_x|`. -/
noncomputable def bb84Effect (θ : Bool) (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  pureState (qubitBasis θ x)

theorem isEffect_bb84Effect (θ : Bool) (x : Fin 2) : IsEffect (bb84Effect θ x) := by
  refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
  have h : 1 - bb84Effect θ x = ∑ x' ∈ Finset.univ.erase x, pureState (qubitBasis θ x') := by
    rw [bb84Effect, ← pureState_qubitBasis_sum θ, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      add_sub_cancel_left]
  rw [h]
  exact posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _

/-- **The BB84 Loewner bound** on the referee's qubit:
`|x⟩⟨x| + H|y⟩⟨y|H ≤ (1 + 1/√2) · 1`. -/
theorem posSemidef_bb84Effect_add (x y : Fin 2) :
    ((((1 + (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (bb84Effect false x + bb84Effect true y)).PosSemidef := by
  have h := posSemidef_smul_one_sub_vecMulVec_add (star_qubitBasis_dotProduct_self false x)
    (star_qubitBasis_dotProduct_self true y)
  rw [norm_star_compVec_dotProduct_hadVec] at h
  exact h

section Game

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The BB84 winning operator** `Π^θ = Σ_x (P_x ⊗ Q_x) ⊗ |θ_x⟩⟨θ_x|` on `(A × B) × R`. -/
noncomputable def bb84GuessOp (θ : Bool) (P : FinitePOVM A (Fin 2)) (Q : FinitePOVM B (Fin 2)) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  guessOp (bb84Effect θ) P Q

theorem isEffect_bb84GuessOp (θ : Bool) (P : FinitePOVM A (Fin 2)) (Q : FinitePOVM B (Fin 2)) :
    IsEffect (bb84GuessOp θ P Q) :=
  isEffect_guessOp (isEffect_bb84Effect θ) P Q

/-- **The sharp BB84 monogamy bound** (TFKW `th:perfect`, `n = 1`). For every state `ρ` on
`(A × B) × R` (arbitrary finite `A`, `B`, referee qubit last) and arbitrary two-outcome POVMs
chosen separately for each basis, `p_0 + p_1 ≤ 1 + 1/√2`. -/
theorem bb84Score_add_le {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (P Q : Bool → FinitePOVM _ (Fin 2)) :
    effectScore (bb84GuessOp false (P false) (Q false)) ρ +
      effectScore (bb84GuessOp true (P true) (Q true)) ρ ≤ 1 + (Real.sqrt 2)⁻¹ :=
  re_trace_guessOp_add_le (fun x => (isEffect_bb84Effect false x).1)
    (fun x => (isEffect_bb84Effect true x).1) posSemidef_bb84Effect_add _ _ _ _ hρ hρ1

/-- **The uniform-basis mean**: `(p_0 + p_1)/2 ≤ β`. -/
theorem bb84Score_mean_le {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (P Q : Bool → FinitePOVM _ (Fin 2)) :
    (effectScore (bb84GuessOp false (P false) (Q false)) ρ +
      effectScore (bb84GuessOp true (P true) (Q true)) ρ) / 2 ≤ beta := by
  have := bb84Score_add_le hρ hρ1 P Q
  rw [beta]
  linarith

/-! #### Arbitrary finite outcome sets -/

/-- **Coarse-graining**: a POVM with outcomes `O` followed by a guess `g : O → Fin 2`. -/
def coarsePOVM {O : Type} [Fintype O] (P : FinitePOVM A O) (g : O → Fin 2) :
    FinitePOVM A (Fin 2) where
  effect x := ∑ o ∈ Finset.univ.filter (fun o => g o = x), P.effect o
  positive x := posSemidef_sum _ fun o _ => P.positive o
  normalized := by
    rw [← P.normalized]
    exact Finset.sum_fiberwise Finset.univ g P.effect

/-- **Guessing with arbitrary finite measurements**: Alice measures `P` (outcomes `O`) and
guesses `g o`, Bob measures `Q` (outcomes `O'`) and guesses `h o'`; the success probability
in basis `θ` is `Σ_x Σ_{g o = x} Σ_{h o' = x} Tr[((P_o ⊗ Q_{o'}) ⊗ |θ_x⟩⟨θ_x|) ρ]`. -/
noncomputable def guessScore {O O' : Type} [Fintype O] [Fintype O'] (θ : Bool)
    (P : FinitePOVM A O) (g : O → Fin 2) (Q : FinitePOVM B O') (h : O' → Fin 2)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  ∑ x, ∑ o ∈ Finset.univ.filter (fun o => g o = x), ∑ o' ∈ Finset.univ.filter (fun o => h o = x),
    effectScore ((P.effect o ⊗ₖ Q.effect o') ⊗ₖ bb84Effect θ x) ρ

theorem guessScore_eq {O O' : Type} [Fintype O] [Fintype O'] (θ : Bool) (P : FinitePOVM A O)
    (g : O → Fin 2) (Q : FinitePOVM B O') (h : O' → Fin 2)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    guessScore θ P g Q h ρ = effectScore (bb84GuessOp θ (coarsePOVM P g) (coarsePOVM Q h)) ρ := by
  simp only [guessScore, bb84GuessOp, guessOp, coarsePOVM, sum_kronecker, kronecker_sum,
    effectScore, Finset.sum_mul, trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- **The sharp BB84 bound for arbitrary finite measurements with guesses** (any outcome sets,
chosen separately for each basis): `(p_0 + p_1)/2 ≤ β`. -/
theorem guessScore_mean_le {O₀ O₀' O₁ O₁' : Type} [Fintype O₀] [Fintype O₀'] [Fintype O₁]
    [Fintype O₁'] {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) (P₀ : FinitePOVM A O₀) (g₀ : O₀ → Fin 2) (Q₀ : FinitePOVM B O₀')
    (h₀ : O₀' → Fin 2) (P₁ : FinitePOVM A O₁) (g₁ : O₁ → Fin 2) (Q₁ : FinitePOVM B O₁')
    (h₁ : O₁' → Fin 2) :
    (guessScore false P₀ g₀ Q₀ h₀ ρ + guessScore true P₁ g₁ Q₁ h₁ ρ) / 2 ≤ beta := by
  rw [guessScore_eq, guessScore_eq]
  exact bb84Score_mean_le hρ hρ1 (fun θ => if θ then coarsePOVM P₁ g₁ else coarsePOVM P₀ g₀)
    (fun θ => if θ then coarsePOVM Q₁ h₁ else coarsePOVM Q₀ h₀)

end Game

/-! ### The MoE-game form -/

section MoE

open NLQC.Core.MoE

/-- **The BB84 monogamy game** `G_BB84` (TFKW): the referee measures a qubit in the
computational (`θ = false`) or Hadamard (`θ = true`) basis. -/
noncomputable def bb84MoEGame : MoEGame (Fin 2) Bool (Fin 2) :=
  ⟨fun θ => rankOnePOVM (qubitBasis θ) (pureState_qubitBasis_sum θ)⟩

variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Regrouping `((B × C) × R) ≃ ((R × B) × C)`. -/
def refereeLastEquiv (R B C : Type) : (B × C) × R ≃ (R × B) × C where
  toFun p := ((p.2, p.1.1), p.1.2)
  invFun p := ((p.1.2, p.2), p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

section General

variable {R Θ X : Type} [Fintype R] [DecidableEq R] [Fintype X]

/-- The MoE winning operator `Σ_x F_x ⊗ P_x ⊗ Q_x` on `(R × B) × C`, regrouped with the referee
last, is `guessOp`. -/
theorem winOp_submatrix_refereeLast (G : MoEGame R Θ X) (S : MoEStrategy R B C Θ X) (θ : Θ) :
    (S.winOp G θ).submatrix (refereeLastEquiv R B C) (refereeLastEquiv R B C) =
      guessOp (G.povm θ).effect (S.bob θ) (S.charlie θ) := by
  ext ⟨⟨b, c⟩, r⟩ ⟨⟨b', c'⟩, r'⟩
  simp only [MoEStrategy.winOp, guessOp, submatrix_apply, Matrix.sum_apply, kroneckerMap_apply,
    refereeLastEquiv, Equiv.coe_fn_mk]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The regrouped state of an MoE strategy is a density matrix. -/
theorem posSemidef_state_refereeLast (S : MoEStrategy R B C Θ X) :
    (S.state.submatrix (refereeLastEquiv R B C) (refereeLastEquiv R B C)).PosSemidef :=
  S.state_psd.submatrix _

theorem trace_state_refereeLast (S : MoEStrategy R B C Θ X) :
    trace (S.state.submatrix (refereeLastEquiv R B C) (refereeLastEquiv R B C)) = 1 := by
  rw [← S.state_trace]
  exact Fintype.sum_equiv _ _ _ fun _ => rfl

theorem re_trace_winOp_eq_effectScore (G : MoEGame R Θ X) (S : MoEStrategy R B C Θ X) (θ : Θ) :
    (trace (S.winOp G θ * S.state)).re =
      effectScore (guessOp (G.povm θ).effect (S.bob θ) (S.charlie θ))
        (S.state.submatrix (refereeLastEquiv R B C) (refereeLastEquiv R B C)) := by
  rw [effectScore, ← winOp_submatrix_refereeLast, submatrix_mul_equiv]
  congr 1
  exact (Fintype.sum_equiv _ _ _ fun _ => rfl).symm

/-- **Two-basis MoE games**: if `F⁰_x + F¹_y ≤ c` for all `x, y`, every strategy (any state on
`R ⊗ B ⊗ C`, arbitrary POVMs) wins with probability at most `c/2`. -/
theorem pwin_le_of_transversal [DecidableEq X] (G : MoEGame R Bool X)
    (S : MoEStrategy R B C Bool X) {c : ℝ}
    (hc : ∀ x y, ((c : ℂ) • (1 : Matrix R R ℂ) -
      ((G.povm false).effect x + (G.povm true).effect y)).PosSemidef) :
    S.pwin G ≤ c / 2 := by
  have h := re_trace_guessOp_add_le (G.povm false).positive (G.povm true).positive hc
    (S.bob false) (S.bob true) (S.charlie false) (S.charlie true) (posSemidef_state_refereeLast S)
    (trace_state_refereeLast S)
  rw [MoEStrategy.pwin, Fintype.sum_bool, re_trace_winOp_eq_effectScore,
    re_trace_winOp_eq_effectScore,
    Fintype.card_bool, Nat.cast_ofNat]
  linarith

/-- **Two orthonormal bases** (TFKW `th:gen`, `|Θ| = 2`, one round, perfect guessing):
if the referee's effects are `|u_x⟩⟨u_x|` and `|v_y⟩⟨v_y|` with `|⟨u_x|v_y⟩| ≤ m`, then
`p_win ≤ (1 + m)/2`, i.e. `(1 + √c(G))/2` with `c(G) = max |⟨u_x|v_y⟩|²`. -/
theorem pwin_le_of_rankOne [DecidableEq X] (G : MoEGame R Bool X)
    (S : MoEStrategy R B C Bool X) {u v : X → R → ℂ}
    (hGu : ∀ x, (G.povm false).effect x = pureState (u x))
    (hGv : ∀ y, (G.povm true).effect y = pureState (v y))
    (hu : ∀ x, star (u x) ⬝ᵥ u x = 1) (hv : ∀ y, star (v y) ⬝ᵥ v y = 1) {m : ℝ}
    (hm : ∀ x y, ‖star (u x) ⬝ᵥ v y‖ ≤ m) :
    S.pwin G ≤ (1 + m) / 2 := by
  refine pwin_le_of_transversal G S fun x y => ?_
  rw [hGu, hGv]
  have h := posSemidef_smul_one_sub_vecMulVec_add (hu x) (hv y)
  have hd : ((((1 + m) - (1 + ‖star (u x) ⬝ᵥ v y‖) : ℝ) : ℂ) • (1 : Matrix R R ℂ)).PosSemidef :=
    PosSemidef.one.smul (Complex.zero_le_real.mpr (by linarith [hm x y]))
  convert hd.add h using 1
  simp only [Complex.ofReal_sub, sub_smul, pureState]
  abel

end General

/-- **TFKW's single-shot bound for every MoE strategy**: `p_win(G_BB84, S) ≤ β`, for every
state on `R ⊗ B ⊗ C` and arbitrary POVMs of Bob and Charlie. -/
theorem pwin_bb84MoEGame_le (S : MoEStrategy (Fin 2) B C Bool (Fin 2)) :
    S.pwin bb84MoEGame ≤ beta := by
  have h := pwin_le_of_transversal bb84MoEGame S posSemidef_bb84Effect_add
  rw [beta]
  exact h

/-! ### The Breidbart strategy -/

/-- `cos(π/8) = √(2 + √2)/2`. -/
noncomputable def breidbartCos : ℝ := Real.sqrt (2 + Real.sqrt 2) / 2

/-- `sin(π/8) = √(2 - √2)/2`. -/
noncomputable def breidbartSin : ℝ := Real.sqrt (2 - Real.sqrt 2) / 2

theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem breidbartCos_sq : breidbartCos ^ 2 = (2 + Real.sqrt 2) / 4 := by
  rw [breidbartCos, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem breidbartSin_sq : breidbartSin ^ 2 = (2 - Real.sqrt 2) / 4 := by
  rw [breidbartSin, div_pow, Real.sq_sqrt (by linarith [sqrt_two_le_two])]
  norm_num

theorem breidbartCos_mul_sin : breidbartCos * breidbartSin = Real.sqrt 2 / 4 := by
  rw [breidbartCos, breidbartSin, div_mul_div_comm, ← Real.sqrt_mul (by positivity)]
  have h : (2 + Real.sqrt 2) * (2 - Real.sqrt 2) = 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  rw [h]
  norm_num

theorem breidbartCos_eq : breidbartCos = Real.cos (Real.pi / 8) := by
  rw [Real.cos_pi_div_eight, breidbartCos]

theorem breidbartSin_eq : breidbartSin = Real.sin (Real.pi / 8) := by
  rw [Real.sin_pi_div_eight, breidbartSin]

/-- The Breidbart vector `|φ⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩`. -/
noncomputable def breidbartVec : Fin 2 → ℂ := ![(breidbartCos : ℂ), (breidbartSin : ℂ)]

theorem breidbartCos_sq_add_sin_sq : breidbartCos ^ 2 + breidbartSin ^ 2 = 1 := by
  rw [breidbartCos_sq, breidbartSin_sq]
  ring

theorem star_breidbartVec_dotProduct_self : star breidbartVec ⬝ᵥ breidbartVec = 1 := by
  simp only [breidbartVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast (show breidbartCos * breidbartCos + breidbartSin * breidbartSin = 1 by
    nlinarith [breidbartCos_sq_add_sin_sq])

/-- `Tr(|u⟩⟨u| |v⟩⟨v|) = ⟨u|v⟩ ⟨v|u⟩`. -/
theorem trace_pureState_mul_pureState {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    trace (pureState u * pureState v) = (star u ⬝ᵥ v) * (u ⬝ᵥ star v) := by
  rw [pureState, pureState, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul]

/-- **Both bases guess `0` with probability `β`**: `|⟨θ_0|φ⟩|² = cos²(π/8)` for `θ` either
basis. -/
theorem re_trace_bb84Effect_zero (θ : Bool) :
    (trace (bb84Effect θ 0 * pureState breidbartVec)).re = beta := by
  have hc := breidbartCos_sq
  have hs := breidbartSin_sq
  have hcs := breidbartCos_mul_sin
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [bb84Effect, trace_pureState_mul_pureState, beta_eq]
  cases θ
  · simp only [qubitBasis, compVec, breidbartVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
    nlinarith
  · simp only [qubitBasis, hadVec, breidbartVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, h2]; norm_num
    nlinarith

/-- The deterministic POVM that always answers `0`. -/
def constPOVM (B : Type) [Fintype B] [DecidableEq B] : FinitePOVM B (Fin 2) where
  effect x := if x = 0 then 1 else 0
  positive x := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  normalized := by simp

/-- **The Breidbart strategy of TFKW** (proof of `th:perfect`): Bob and Charlie prepare
`|φ⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩` for the referee and both always guess `0`. -/
noncomputable def breidbartMoEStrategy : MoEStrategy (Fin 2) Unit Unit Bool (Fin 2) where
  state := pureState breidbartVec ⊗ₖ (1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  state_psd := ((posSemidef_vecMulVec_self_star _).kronecker PosSemidef.one).kronecker
    PosSemidef.one
  state_trace := by
    rw [trace_kronecker, trace_kronecker, pureState, trace_vecMulVec, dotProduct_comm,
      star_breidbartVec_dotProduct_self]
    simp
  bob _ := constPOVM Unit
  charlie _ := constPOVM Unit

theorem pwin_breidbartMoEStrategy : breidbartMoEStrategy.pwin bb84MoEGame = beta := by
  have key : ∀ θ, (trace (breidbartMoEStrategy.winOp bb84MoEGame θ *
      breidbartMoEStrategy.state)).re = beta := fun θ => by
    rw [← re_trace_bb84Effect_zero θ]
    simp only [MoEStrategy.winOp, breidbartMoEStrategy, bb84MoEGame, rankOnePOVM_effect,
      constPOVM, Fin.sum_univ_two]
    simp [bb84Effect]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, trace_kronecker]
    simp
  rw [MoEStrategy.pwin, Fintype.sum_bool, key, key, Fintype.card_bool, Nat.cast_ofNat]
  ring

/-- **The single-shot BB84 MoE value** (TFKW `th:perfect`, `n = 1`): every strategy wins with
probability at most `β = cos²(π/8)`, and the Breidbart strategy attains it. -/
theorem bb84MoE_value :
    (∀ {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (S : MoEStrategy (Fin 2) B C Bool (Fin 2)), S.pwin bb84MoEGame ≤ beta) ∧
    breidbartMoEStrategy.pwin bb84MoEGame = beta :=
  ⟨fun S => pwin_bb84MoEGame_le S, pwin_breidbartMoEStrategy⟩

end MoE

/-! ### Optimized scores over POVM decoders -/

section Optimized

variable (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A decoder: two-outcome POVMs for both attackers (arbitrary finite dimension). -/
abbrev POVMDecoder : Type := FinitePOVM A (Fin 2) × FinitePOVM B (Fin 2)

variable {A B}

/-- **The BB84 decoder test** on the pre-decoding state `ρ` for basis `θ`. -/
noncomputable def povmTest (θ : Bool) (d : POVMDecoder A B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (bb84GuessOp θ d.1 d.2) ρ

theorem isDecoderTest_povmTest (θ : Bool) : IsDecoderTest (povmTest (A := A) (B := B) θ) :=
  fun d => ⟨_, isEffect_bb84GuessOp θ d.1 d.2, fun _ => rfl⟩

/-- **The BB84 game bound for optimized scores**: for every density matrix on `(A × B) × R`,
the decoder-optimized scores satisfy `(s_0(ρ) + s_1(ρ))/2 ≤ β`; they lie in `[0, 1]` and are
1-Lipschitz in the trace distance (`IsTwoTargetGameBound`). -/
theorem isTwoTargetGameBound_povmTest :
    IsTwoTargetGameBound (povmTest (A := A) (B := B)) beta := by
  refine IsTwoTargetGameBound.of_forall isDecoderTest_povmTest
    (half_lt_beta.le.trans' (by norm_num)) fun ρ hρ hρ1 d₀ d₁ => ?_
  exact bb84Score_mean_le hρ hρ1 (fun θ => if θ then d₁.1 else d₀.1)
    (fun θ => if θ then d₁.2 else d₀.2)

theorem optScore_povmTest_mean_le {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    (optScore (povmTest false) ρ + optScore (povmTest true) ρ) / 2 ≤ beta :=
  isTwoTargetGameBound_povmTest.optScore_mean_le ρ hρ hρ1

theorem optScore_povmTest_mem_Icc {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (θ : Bool) :
    optScore (povmTest θ) ρ ∈ Set.Icc (0 : ℝ) 1 :=
  isTwoTargetGameBound_povmTest.optScore_mem_Icc hρ hρ1 θ

theorem abs_optScore_povmTest_sub_le {ρ σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}
    (htr : trace ρ = trace σ) (θ : Bool) :
    |optScore (povmTest θ) ρ - optScore (povmTest θ) σ| ≤ Broadcast.traceDist ρ σ :=
  isTwoTargetGameBound_povmTest.abs_optScore_sub_le_traceDist θ htr

/-- The Breidbart state `|φ⟩⟨φ|` on the referee, with trivial attacker systems. -/
noncomputable def breidbartState : Matrix ((Unit × Unit) × Fin 2) ((Unit × Unit) × Fin 2) ℂ :=
  ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) ⊗ₖ pureState breidbartVec

theorem posSemidef_breidbartState : breidbartState.PosSemidef :=
  (PosSemidef.one.kronecker PosSemidef.one).kronecker (posSemidef_vecMulVec_self_star _)

theorem trace_breidbartState : trace breidbartState = 1 := by
  rw [breidbartState, trace_kronecker, trace_kronecker, pureState, trace_vecMulVec,
    dotProduct_comm, star_breidbartVec_dotProduct_self]
  simp

theorem povmTest_breidbartState (θ : Bool) :
    povmTest θ (constPOVM Unit, constPOVM Unit) breidbartState = beta := by
  rw [← re_trace_bb84Effect_zero θ, povmTest, effectScore, bb84GuessOp, guessOp, breidbartState]
  simp only [constPOVM, Fin.sum_univ_two]
  simp
  rw [← mul_kronecker_mul, trace_kronecker]
  simp

/-- **Sharpness of the optimized mean bound**: on the Breidbart state both optimized scores
equal `β`. -/
theorem optScore_povmTest_breidbart (θ : Bool) :
    optScore (povmTest θ) breidbartState = beta := by
  have h := optScore_povmTest_mean_le posSemidef_breidbartState trace_breidbartState
  have hl : ∀ θ, beta ≤ optScore (povmTest θ) breidbartState := fun θ => by
    rw [← povmTest_breidbartState θ]
    exact (isDecoderTest_povmTest θ).le_optScore _ _
  cases θ
  · linarith [hl true, hl false]
  · linarith [hl true, hl false]

end Optimized

end NLQC.Core.BB84Game
