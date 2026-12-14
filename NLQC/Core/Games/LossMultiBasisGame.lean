module

public import NLQC.Core.Games.LossBB84Game
public import NLQC.Math.CommutingEffectBessel
public import NLQC.Math.QubitBloch

@[expose] public section

/-!
# The lossy monogamy game with `m` bases: an analytic loss-tolerance certificate
-/

namespace NLQC.Core.LossMultiBasis

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-! ### Answer effects and the game operators -/

section Ops

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The answer effect** `P_0 + P_1 = 1 - P_⊥`. -/
noncomputable def answerEffect {A : Type} [Fintype A] [DecidableEq A] (P : FinitePOVM A Answer) :
    Matrix A A ℂ :=
  P.effect (some 0) + P.effect (some 1)

omit [Fintype A] in
theorem answerEffect_eq [Fintype A] (P : FinitePOVM A Answer) :
    answerEffect P = 1 - P.effect none := by
  rw [← P.normalized, Fintype.sum_option, Fin.sum_univ_two, answerEffect]
  abel

theorem isEffect_answerEffect (P : FinitePOVM A Answer) : IsEffect (answerEffect P) := by
  refine ⟨(P.positive _).add (P.positive _), ?_⟩
  rw [answerEffect_eq, sub_sub_cancel]
  exact P.positive none

/-- **Correct**: `Σ_a (P_a ⊗ Q_a) ⊗ E_a`. -/
noncomputable def corrOp (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ∑ a : Fin 2, (P.effect (some a) ⊗ₖ Q.effect (some a)) ⊗ₖ E a

/-- **The probability of Correct** (unconditional). -/
noncomputable def corr (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (P : FinitePOVM A Answer)
    (Q : FinitePOVM B Answer) (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (corrOp E P Q) ρ

/-- For the BB84 effects this is `LossBB84.lossCorrect`. -/
theorem corr_bb84Effect (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    corr (bb84Effect θ) P Q ρ = lossCorrect θ P Q ρ := rfl

/-- Alice answers: `(P_ans ⊗ 1) ⊗ 1`. -/
noncomputable def aOp (P : FinitePOVM A Answer) : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  (answerEffect P ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Bob answers: `(1 ⊗ Q_ans) ⊗ 1`. -/
noncomputable def bOp (Q : FinitePOVM B Answer) : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ answerEffect Q) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Both answer (possibly different bits, possibly for different bases): `(P_ans ⊗ Q_ans) ⊗ 1`. -/
noncomputable def abOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  (answerEffect P ⊗ₖ answerEffect Q) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem mBasis_sub_kronecker {l m n p : Type} (A₁ A₂ : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [sub_mul]

theorem mBasis_kronecker_sub {l m n p : Type} (A : Matrix l m ℂ) (B₁ B₂ : Matrix n p ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [mul_sub]

theorem aOp_mul_bOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    aOp (B := B) P * bOp Q = abOp P Q := by
  simp only [aOp, bOp, abOp, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem bOp_mul_aOp (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    bOp Q * aOp (B := B) P = abOp P Q := by
  simp only [aOp, bOp, abOp, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem posSemidef_kron3 {M : Matrix A A ℂ} {N : Matrix B B ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hG : G.PosSemidef) : ((M ⊗ₖ N) ⊗ₖ G).PosSemidef :=
  (hM.kronecker hN).kronecker hG

omit [Fintype B] in
theorem isEffect_aOp (P : FinitePOVM A Answer) : IsEffect (aOp (B := B) P) := by
  refine ⟨posSemidef_kron3 (isEffect_answerEffect P).1 PosSemidef.one PosSemidef.one, ?_⟩
  have h : (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) - aOp P =
      ((1 - answerEffect P) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [aOp, mBasis_sub_kronecker, mBasis_sub_kronecker, one_kronecker_one, one_kronecker_one]
  rw [h]
  exact posSemidef_kron3 (isEffect_answerEffect P).2 PosSemidef.one PosSemidef.one

omit [Fintype A] in
theorem isEffect_bOp (Q : FinitePOVM B Answer) : IsEffect (bOp (A := A) Q) := by
  refine ⟨posSemidef_kron3 PosSemidef.one (isEffect_answerEffect Q).1 PosSemidef.one, ?_⟩
  have h : (1 : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) - bOp Q =
      ((1 : Matrix A A ℂ) ⊗ₖ (1 - answerEffect Q)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [bOp, mBasis_kronecker_sub, mBasis_sub_kronecker, one_kronecker_one, one_kronecker_one]
  rw [h]
  exact posSemidef_kron3 PosSemidef.one (isEffect_answerEffect Q).2 PosSemidef.one

end Ops

/-! ### The four ingredients -/

section Ingredients

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `Σ_a (P_a ⊗ Q_a) ⊗ E_a ≤ (P_ans ⊗ Q_ans) ⊗ 1` for effects `E_a`. -/
theorem posSemidef_abOp_sub_corrOp {E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hE : ∀ a, IsEffect (E a)) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    (abOp P Q - corrOp E P Q).PosSemidef := by
  have h : abOp P Q - corrOp E P Q =
      (P.effect (some 0) ⊗ₖ Q.effect (some 0)) ⊗ₖ (1 - E 0) +
      (P.effect (some 1) ⊗ₖ Q.effect (some 1)) ⊗ₖ (1 - E 1) +
      (P.effect (some 0) ⊗ₖ Q.effect (some 1)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (P.effect (some 1) ⊗ₖ Q.effect (some 0)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [abOp, corrOp, answerEffect, Fin.sum_univ_two]
    ext ⟨⟨i, j⟩, r⟩ ⟨⟨i', j'⟩, r'⟩
    simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  rw [h]
  exact (((posSemidef_kron3 (P.positive _) (Q.positive _) (hE 0).2).add
    (posSemidef_kron3 (P.positive _) (Q.positive _) (hE 1).2)).add
    (posSemidef_kron3 (P.positive _) (Q.positive _) PosSemidef.one)).add
    (posSemidef_kron3 (P.positive _) (Q.positive _) PosSemidef.one)

/-- **Marginal domination with block constants.** If `F⁰_o + F¹_{o'} ≤ G_{o o'}` for all
`o, o'`, then `Σ_o (P_o ⊗ 1) ⊗ F⁰_o + Σ_{o'} (1 ⊗ Q_{o'}) ⊗ F¹_{o'} ≤
Σ_{o, o'} (P_o ⊗ Q_{o'}) ⊗ G_{o o'}`. -/
theorem posSemidef_blocks_sub_marginal {R O : Type} [Fintype R] [DecidableEq R] [Fintype O]
    {F₀ F₁ : O → Matrix R R ℂ} {G : O → O → Matrix R R ℂ}
    (hG : ∀ o o', (G o o' - (F₀ o + F₁ o')).PosSemidef) (P : FinitePOVM A O)
    (Q : FinitePOVM B O) :
    (∑ o, ∑ o', (P.effect o ⊗ₖ Q.effect o') ⊗ₖ G o o' -
      (∑ o, (P.effect o ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ o +
        ∑ o', ((1 : Matrix A A ℂ) ⊗ₖ Q.effect o') ⊗ₖ F₁ o')).PosSemidef := by
  have h : ∑ o, ∑ o', (P.effect o ⊗ₖ Q.effect o') ⊗ₖ G o o' -
      (∑ o, (P.effect o ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ o +
        ∑ o', ((1 : Matrix A A ℂ) ⊗ₖ Q.effect o') ⊗ₖ F₁ o') =
      ∑ o, ∑ o', (P.effect o ⊗ₖ Q.effect o') ⊗ₖ (G o o' - (F₀ o + F₁ o')) := by
    have h1 : ∀ o, (P.effect o ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F₀ o =
        ∑ o', (P.effect o ⊗ₖ Q.effect o') ⊗ₖ F₀ o := fun o => by
      rw [← sum_kronecker, ← kronecker_sum, Q.normalized]
    have h2 : ∀ o', ((1 : Matrix A A ℂ) ⊗ₖ Q.effect o') ⊗ₖ F₁ o' =
        ∑ o, (P.effect o ⊗ₖ Q.effect o') ⊗ₖ F₁ o' := fun o' => by
      rw [← sum_kronecker, ← sum_kronecker, P.normalized]
    simp only [h1, h2]
    rw [Finset.sum_comm (f := fun o' o => (P.effect o ⊗ₖ Q.effect o') ⊗ₖ F₁ o'),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o' _ => ?_
    rw [mBasis_kronecker_sub, kronecker_add]
  rw [h]
  exact posSemidef_sum _ fun o _ => posSemidef_sum _ fun o' _ =>
    ((P.positive o).kronecker (Q.positive o')).kronecker (hG o o')

/-- `Σ_a (P_a ⊗ Q_a) ⊗ E_a ≤ Σ_a (P_a ⊗ 1) ⊗ E_a` (Bob's test dropped). -/
theorem posSemidef_marginalA_sub_corrOp {E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hE : ∀ a, (E a).PosSemidef) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    (∑ a : Fin 2, (P.effect (some a) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ E a - corrOp E P Q).PosSemidef := by
  rw [corrOp, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun a _ => ?_
  rw [← kron3_sub_middle]
  exact posSemidef_kron3 (P.positive _) (posSemidef_one_sub_effect Q _) (hE a)

/-- `Σ_a (P_a ⊗ Q_a) ⊗ E_a ≤ Σ_a (1 ⊗ Q_a) ⊗ E_a` (Alice's test dropped). -/
theorem posSemidef_marginalB_sub_corrOp {E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hE : ∀ a, (E a).PosSemidef) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    (∑ a : Fin 2, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect (some a)) ⊗ₖ E a - corrOp E P Q).PosSemidef := by
  rw [corrOp, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun a _ => ?_
  rw [← kron3_sub_left]
  exact posSemidef_kron3 (posSemidef_one_sub_effect P _) (Q.positive _) (hE a)

/-- The weights `E_a - 1` on answers and `0` on `⊥`. -/
noncomputable def shiftedWeight (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    Answer → Matrix (Fin 2) (Fin 2) ℂ
  | some a => E a - 1
  | none => 0

/-- The block constants: `-(1 - c)` on two answers, `0` otherwise. -/
noncomputable def pairBlock (c : ℝ) : Answer → Answer → Matrix (Fin 2) (Fin 2) ℂ
  | some _, some _ => (((c - 1 : ℝ)) : ℂ) • 1
  | _, _ => 0

omit [Fintype B] in
theorem sum_shiftedWeight_A (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (P : FinitePOVM A Answer) :
    ∑ o, (P.effect o ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ shiftedWeight E o =
      ∑ a : Fin 2, (P.effect (some a) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ E a - aOp P := by
  rw [Fintype.sum_option]
  simp only [shiftedWeight, kronecker_zero, zero_add, aOp, answerEffect, Fin.sum_univ_two,
    mBasis_kronecker_sub, add_kronecker]
  abel

omit [Fintype A] in
theorem sum_shiftedWeight_B (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (Q : FinitePOVM B Answer) :
    ∑ o, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect o) ⊗ₖ shiftedWeight E o =
      ∑ a : Fin 2, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect (some a)) ⊗ₖ E a - bOp Q := by
  rw [Fintype.sum_option]
  simp only [shiftedWeight, kronecker_zero, zero_add, bOp, answerEffect, Fin.sum_univ_two,
    mBasis_kronecker_sub, kronecker_add, add_kronecker]
  abel

theorem sum_pairBlock (c : ℝ) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    ∑ o, ∑ o', (P.effect o ⊗ₖ Q.effect o') ⊗ₖ pairBlock c o o' =
      (((c - 1 : ℝ)) : ℂ) • abOp P Q := by
  simp only [Fintype.sum_option, pairBlock, kronecker_zero, zero_add,
    abOp, answerEffect, Fin.sum_univ_two, kronecker_smul, add_kronecker, kronecker_add, smul_add]
  abel

/-- **The pair bound** (`x ≠ y`): if `E_a + E'_b ≤ (1 + c) · 1` for all `a, b` and all `E_a, E'_b`
are effects, then `C(E, P, Q) + C(E', P', Q') + (1 - c) (P_ans ⊗ Q'_ans) ≤ P_ans ⊗ 1 +
1 ⊗ Q'_ans` (on `(A × B) × R`). -/
theorem posSemidef_pair {E E' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hE : ∀ a, IsEffect (E a))
    (hE' : ∀ a, IsEffect (E' a)) {c : ℝ}
    (hc : ∀ a b, (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E a + E' b)).PosSemidef)
    (P P' : FinitePOVM A Answer) (Q Q' : FinitePOVM B Answer) :
    (aOp P + bOp Q' -
      (corrOp E P Q + corrOp E' P' Q' + (((1 - c : ℝ)) : ℂ) • abOp P Q')).PosSemidef := by
  have hG : ∀ o o', (pairBlock c o o' - (shiftedWeight E o + shiftedWeight E' o')).PosSemidef := by
    intro o o'
    cases o with
    | none =>
      cases o' with
      | none => simpa [pairBlock, shiftedWeight] using PosSemidef.zero
      | some b =>
        simpa [pairBlock, shiftedWeight] using (hE' b).2
    | some a =>
      cases o' with
      | none => simpa [pairBlock, shiftedWeight] using (hE a).2
      | some b =>
        have h : pairBlock c (some a) (some b) - (shiftedWeight E (some a) +
            shiftedWeight E' (some b)) =
            ((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E a + E' b) := by
          simp only [pairBlock, shiftedWeight]
          push_cast
          module
        rw [h]
        exact hc a b
  have h1 := posSemidef_blocks_sub_marginal hG P Q'
  rw [sum_pairBlock, sum_shiftedWeight_A, sum_shiftedWeight_B] at h1
  have h2 := posSemidef_marginalA_sub_corrOp (fun a => (hE a).1) P Q
  have h3 := posSemidef_marginalB_sub_corrOp (fun a => (hE' a).1) P' Q'
  have h4 := (h1.add h2).add h3
  convert h4 using 1
  push_cast
  module

/-- `P_ans ⊗ 1 + 1 ⊗ Q_ans ≤ 2 (1 - P_⊥ ⊗ Q_⊥)`. -/
theorem posSemidef_two_sub_both_sub (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    ((2 : ℂ) • (1 - bothOp P Q) - (aOp P + bOp Q)).PosSemidef := by
  have h : (2 : ℂ) • (1 - bothOp P Q) - (aOp P + bOp Q) =
      (answerEffect P ⊗ₖ (1 - answerEffect Q)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((1 - answerEffect P) ⊗ₖ answerEffect Q) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hP : P.effect none = 1 - answerEffect P := by rw [answerEffect_eq, sub_sub_cancel]
    have hQ : Q.effect none = 1 - answerEffect Q := by rw [answerEffect_eq, sub_sub_cancel]
    simp only [bothOp, aOp, bOp, hP, hQ]
    ext ⟨⟨i, j⟩, r⟩ ⟨⟨i', j'⟩, r'⟩
    simp only [kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring
  rw [h]
  exact (posSemidef_kron3 (isEffect_answerEffect P).1 (isEffect_answerEffect Q).2
    PosSemidef.one).add
    (posSemidef_kron3 (isEffect_answerEffect P).2 (isEffect_answerEffect Q).1 PosSemidef.one)

end Ingredients

/-! ### The certificate -/

section Certificate

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
  [DecidableEq X]

omit [DecidableEq X] in
theorem effectScore_real_smul {ι : Type} [Fintype ι] (r : ℝ) (E ρ : Matrix ι ι ℂ) :
    effectScore (r • E) ρ = r * effectScore E ρ := by
  simp [effectScore, Matrix.smul_mul, trace_smul]

/-- `Σ_x Σ_{y ≠ x} f y = (m - 1) Σ f`. -/
theorem sum_sum_erase_snd (f : X → ℝ) :
    ∑ x, ∑ y ∈ Finset.univ.erase x, f y = ((Fintype.card X : ℝ) - 1) * ∑ x, f x := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- `Σ_x Σ_{y ≠ x} f x = (m - 1) Σ f`. -/
theorem sum_sum_erase_fst (f : X → ℝ) :
    ∑ x, ∑ _y ∈ Finset.univ.erase x, f x = ((Fintype.card X : ℝ) - 1) * ∑ x, f x := by
  have h : ∀ x : X, ∑ _y ∈ Finset.univ.erase x, f x = ((Fintype.card X : ℝ) - 1) * f x :=
    fun x => by
      rw [Finset.sum_erase_eq_sub (f := fun _ => f x) (Finset.mem_univ x), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
  simp only [h, ← Finset.mul_sum]

/-- **The Bessel inequality for a strategy**: `Σ_x Pr[both answer, basis x] ≤ 1 +
Σ_{x ≠ y} Pr[Alice answers in basis x, Bob in basis y]` (the second probability measured with
Alice's basis-`x` and Bob's basis-`y` POVMs, which act on different systems). -/
def IsBesselStrategy (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : Prop :=
  ∑ x, effectScore (abOp (P x) (Q x)) ρ ≤
    1 + ∑ x, ∑ y ∈ Finset.univ.erase x, effectScore (abOp (P x) (Q y)) ρ

/-- **Bessel holds for at most four bases**, every state and all POVMs
(`NLQC.Math.posSemidef_one_add_mul_sub_two_sum_mul`). -/
theorem isBesselStrategy_of_card_le_four (hX : Fintype.card X ≤ 4)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    IsBesselStrategy P Q ρ := by
  have hM := posSemidef_one_add_mul_sub_two_sum_mul hX (fun x => aOp (B := B) (P x))
    (fun x => bOp (A := A) (Q x)) (fun x => (isEffect_aOp (P x)).1.isHermitian)
    (fun x => (isEffect_bOp (Q x)).1.isHermitian) (fun x => (isEffect_aOp (P x)).sub_mul_self)
    (fun x => (isEffect_bOp (Q x)).sub_mul_self)
    (fun x y => by rw [aOp_mul_bOp, bOp_mul_aOp])
  have h := effectScore_nonneg hM hρ
  simp only [Finset.sum_mul_sum, aOp_mul_bOp] at h
  rw [effectScore_sub, effectScore_add, effectScore_one hρ1, effectScore_real_smul,
    effectScore_sum, effectScore_sum] at h
  simp only [effectScore_sum] at h
  have hsplit : ∀ x, ∑ y, effectScore (abOp (P x) (Q y)) ρ =
      effectScore (abOp (P x) (Q x)) ρ +
        ∑ y ∈ Finset.univ.erase x, effectScore (abOp (P x) (Q y)) ρ :=
    fun x => (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
  simp only [hsplit, Finset.sum_add_distrib] at h
  unfold IsBesselStrategy
  linarith

/-- **The `m`-basis certificate.** If `E x a + E y b ≤ (1 + c) · 1` for `x ≠ y`, all `E x a` are
effects and the strategy satisfies the Bessel inequality, then
`(2(m-1) + 1 - c) Σ_x Pr_x[C] + 2(m-1) Σ_x Pr_x[⊥] ≤ 1 - c + 2m(m-1)`. -/
theorem sum_corr_le (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hE : ∀ x a, IsEffect (E x a))
    {c : ℝ} (hc1 : c ≤ 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hB : IsBesselStrategy P Q ρ) :
    (2 * ((Fintype.card X : ℝ) - 1) + 1 - c) * ∑ x, corr (E x) (P x) (Q x) ρ +
        2 * ((Fintype.card X : ℝ) - 1) * ∑ x, lossBoth (P x) (Q x) ρ ≤
      1 - c + 2 * (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) - 1) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul]
    linarith
  set m : ℝ := (Fintype.card X : ℝ) with hm
  have hm1 : 0 ≤ m - 1 := by
    have : (1 : ℝ) ≤ m := by
      rw [hm]
      exact_mod_cast Fintype.card_pos
    linarith
  set C : X → ℝ := fun x => corr (E x) (P x) (Q x) ρ
  set p : X → ℝ := fun x => effectScore (aOp (B := B) (P x)) ρ
  set q : X → ℝ := fun y => effectScore (bOp (A := A) (Q y)) ρ
  set r : X → X → ℝ := fun x y => effectScore (abOp (P x) (Q y)) ρ
  -- the pair bound for every ordered pair
  have hpairS : ∀ x y, x ≠ y → C x + C y + (1 - c) * r x y ≤ p x + q y := fun x y hxy => by
    have h := effectScore_nonneg (posSemidef_pair (hE x) (hE y) (hpair x y hxy) (P x) (P y) (Q x)
      (Q y)) hρ
    simp only [effectScore_sub, effectScore_add, effectScore_smul] at h
    simp only [C, p, q, r, corr]
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (hy : y ∈ Finset.univ.erase x) =>
      hpairS x y (Finset.ne_of_mem_erase hy).symm
  simp only [Finset.sum_add_distrib, sum_sum_erase_fst, sum_sum_erase_snd,
    ← Finset.mul_sum] at hsum
  -- correct ≤ both answer
  have hCr : ∀ x, C x ≤ r x x := fun x => by
    have h := effectScore_nonneg (posSemidef_abOp_sub_corrOp (hE x) (P x) (Q x)) hρ
    rw [effectScore_sub] at h
    simp only [C, r, corr]
    linarith
  -- answers bounded by non-abstention
  have hpq : ∀ x, p x + q x ≤ 2 * (1 - lossBoth (P x) (Q x) ρ) := fun x => by
    have h := effectScore_nonneg (posSemidef_two_sub_both_sub (P x) (Q x)) hρ
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at h
    rw [effectScore_sub, effectScore_add, effectScore_smul, effectScore_sub,
      effectScore_one hρ1] at h
    simp only [p, q, lossBoth]
    linarith
  have hC := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hCr x
  have hPQ := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpq x
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hPQ
  have hB' : ∑ x, r x x ≤ 1 + ∑ x, ∑ y ∈ Finset.univ.erase x, r x y := hB
  have h1 : (1 - c) * ∑ x, C x ≤ (1 - c) * (1 + ∑ x, ∑ y ∈ Finset.univ.erase x, r x y) :=
    mul_le_mul_of_nonneg_left (hC.trans hB') (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hPQ hm1
  rw [← hm] at hPQ h2
  nlinarith

/-- **The Lagrange multiplier** `λ_m = 2(m - 1)/(2(m - 1) + 1 - c)` of the certificate. -/
noncomputable def lamM (m c : ℝ) : ℝ := 2 * (m - 1) / (2 * (m - 1) + 1 - c)

theorem lamM_nonneg {m c : ℝ} (hm : 1 ≤ m) (hc : c < 1) : 0 ≤ lamM m c :=
  div_nonneg (by linarith) (by linarith)

theorem lamM_lt_one {m c : ℝ} (hm : 1 ≤ m) (hc : c < 1) : lamM m c < 1 := by
  rw [lamM, div_lt_one (by linarith)]
  linarith

theorem one_sub_lamM {m c : ℝ} (hm : 1 ≤ m) (hc : c < 1) :
    1 - lamM m c = (1 - c) / (2 * (m - 1) + 1 - c) := by
  rw [lamM, eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
  ring

/-- **The Lagrangian form**: `Σ_x (Pr_x[C] + λ_m Pr_x[⊥]) ≤ 1 + (m - 1) λ_m`, i.e.
`mean C + λ_m mean ⊥ ≤ (1 + (m - 1) λ_m)/m`. -/
theorem sum_corr_add_lamM_mul_le [Nonempty X] (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hB : IsBesselStrategy P Q ρ) :
    ∑ x, corr (E x) (P x) (Q x) ρ + lamM (Fintype.card X) c * ∑ x, lossBoth (P x) (Q x) ρ ≤
      1 + ((Fintype.card X : ℝ) - 1) * lamM (Fintype.card X) c := by
  have h := sum_corr_le E hE hc1.le hpair P Q hρ hρ1 hB
  have hm : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card X : ℝ)
  have hK : 0 < 2 * (m - 1) + 1 - c := by linarith
  have hKl : (2 * (m - 1) + 1 - c) * lamM m c = 2 * (m - 1) := by
    rw [lamM, mul_div_cancel₀ _ hK.ne']
  refine le_of_mul_le_mul_left ?_ hK
  rw [mul_add, mul_add, ← mul_assoc, hKl, mul_left_comm, hKl]
  nlinarith

/-- **Constrained bound**: at mean `⊥` probability at least `1 - η` (response rate at most `η`),
`Σ_x Pr_x[C] ≤ (1 - λ_m) + λ_m m η`, i.e. `mean C ≤ (1 - λ_m)/m + λ_m η`. -/
theorem sum_corr_le_of_both [Nonempty X] (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hB : IsBesselStrategy P Q ρ) {η : ℝ}
    (hb : (Fintype.card X : ℝ) * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    ∑ x, corr (E x) (P x) (Q x) ρ ≤
      (1 - lamM (Fintype.card X) c) + lamM (Fintype.card X) c * (Fintype.card X * η) := by
  have h := sum_corr_add_lamM_mul_le E hE hc1 hpair P Q hρ hρ1 hB
  have hm : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hl := lamM_nonneg hm hc1
  have := mul_le_mul_of_nonneg_left hb hl
  nlinarith

/-- **The exact loss threshold `1/m`, upper half.** If the response rate is at most `η` with
`η > 1/m`, the mean Correct probability is strictly below `η`: the attackers cannot reproduce
an honest prover with transmission `η` and no error. -/
theorem sum_corr_lt_of_inv_lt [Nonempty X] (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hB : IsBesselStrategy P Q ρ) {η : ℝ} (hη : 1 < (Fintype.card X : ℝ) * η)
    (hb : (Fintype.card X : ℝ) * (1 - η) ≤ ∑ x, lossBoth (P x) (Q x) ρ) :
    ∑ x, corr (E x) (P x) (Q x) ρ < Fintype.card X * η := by
  have h := sum_corr_le_of_both E hE hc1 hpair P Q hρ hρ1 hB hb
  have hm : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hl := lamM_lt_one hm hc1
  nlinarith

/-- **Zero error ⇒ response rate at most `1/m`** (the paper's numerical observation "`p_ans ≤ 1/m`
for `p_err = 0`"). If in every basis the attackers are never Wrong (`answered = correct`) and
never mismatch, then `Σ_x Pr_x[both answer] ≤ 1`. -/
theorem sum_answered_le_one_of_noError [Nonempty X] (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c : ℝ} (hc1 : c < 1)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hB : IsBesselStrategy P Q ρ)
    (hW : ∀ x, lossAnswered (P x) (Q x) ρ = corr (E x) (P x) (Q x) ρ)
    (hM : ∀ x, lossMismatch (P x) (Q x) ρ = 0) :
    ∑ x, lossAnswered (P x) (Q x) ρ ≤ 1 := by
  have h := sum_corr_le E hE hc1.le hpair P Q hρ hρ1 hB
  have hboth : ∀ x, lossBoth (P x) (Q x) ρ = 1 - corr (E x) (P x) (Q x) ρ := fun x => by
    have := lossAnswered_add_both_add_mismatch (P x) (Q x) hρ1
    rw [hW x, hM x] at this
    linarith
  simp only [hboth, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  simp only [hW]
  have hc : 0 < 1 - c := by linarith
  nlinarith

end Certificate

/-! ### Classical-flag attacks -/

section Attack

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **Correct for a flag attack**: both attackers read the flag `k` and answer `g k`; the
referee holds `τ k`. -/
theorem corr_flag (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (g : K → Answer) (w : K → ℝ)
    (τ : K → Matrix (Fin 2) (Fin 2) ℂ) :
    corr E (flagPOVM g) (flagPOVM g) (flagState w τ) =
      ∑ k, w k * ∑ a : Fin 2, (if g k = some a then 1 else 0) * (trace (E a * τ k)).re := by
  rw [corr, corrOp, effectScore_sum]
  simp only [effectScore_flag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- **`⊥` for a flag attack.** -/
theorem lossBoth_flagAttack (g : K → Answer) (w : K → ℝ) (τ : K → Matrix (Fin 2) (Fin 2) ℂ) :
    lossBoth (flagPOVM g) (flagPOVM g) (flagState w τ) =
      ∑ k, w k * ((if g k = none then 1 else 0) * (trace (τ k)).re) := by
  rw [lossBoth, bothOp, effectScore_flag]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.one_mul]
  split_ifs <;> ring

/-- **Both answer (a bit) for a flag attack.** -/
theorem lossAnswered_flagAttack (g : K → Answer) (w : K → ℝ)
    (τ : K → Matrix (Fin 2) (Fin 2) ℂ) :
    lossAnswered (flagPOVM g) (flagPOVM g) (flagState w τ) =
      ∑ k, w k * ∑ a : Fin 2, (if g k = some a then 1 else 0) * (trace (τ k)).re := by
  rw [lossAnswered, answeredOp, effectScore_sum]
  simp only [effectScore_flag, Matrix.one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

/-- **A flag attack never mismatches.** -/
theorem lossMismatch_flagAttack (g : K → Answer) (w : K → ℝ)
    (τ : K → Matrix (Fin 2) (Fin 2) ℂ) :
    lossMismatch (flagPOVM g) (flagPOVM g) (flagState w τ) = 0 := by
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

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The guessing attack** at rate `η ≤ 1/m`: with probability `m η` (flag `0`) the referee's
qubit is prepared in a state `τ₀` that is certainly `0` in basis `x₀`, and both attackers answer
`0` in basis `x₀` and `⊥` otherwise; with probability `1 - m η` (flag `1`) they abstain. -/
def guessAnswer (x₀ x : X) : Fin 2 → Answer := ![if x = x₀ then some 0 else none, none]

/-- The flag weights of the guessing attack. -/
noncomputable def guessWeights (s : ℝ) : Fin 2 → ℝ := ![s, 1 - s]

/-- **The guessing attack attains the threshold.** If `τ₀` is a density matrix with
`Re Tr(E x₀ 0 · τ₀) = 1` and `0 ≤ m η ≤ 1`, the attack has response rate exactly `η`
(`Σ_x Pr_x[⊥] = m(1 - η)`), is Correct with mean probability exactly `η` (`Σ_x Pr_x[C] = m η`),
and is never Wrong and never mismatches. -/
theorem guessAttack_spec (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (x₀ : X)
    {τ₀ : Matrix (Fin 2) (Fin 2) ℂ} (hτ1 : trace τ₀ = 1) (hτE : (trace (E x₀ 0 * τ₀)).re = 1)
    (η : ℝ) :
    (∑ x, corr (E x) (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
        (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) =
        (Fintype.card X : ℝ) * η) ∧
    (∑ x, lossBoth (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
        (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) =
        (Fintype.card X : ℝ) * (1 - η)) ∧
    (∀ x, lossAnswered (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
        (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) =
      corr (E x) (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
        (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀)) ∧
    (∀ x, lossMismatch (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
        (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) = 0) := by
  have hre : (trace τ₀).re = 1 := by rw [hτ1]; simp
  have hC : ∀ x, corr (E x) (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
      (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) =
      if x = x₀ then (Fintype.card X : ℝ) * η else 0 := fun x => by
    rw [corr_flag]
    simp only [Fin.sum_univ_two]
    by_cases hx : x = x₀
    · subst hx
      simp [guessAnswer, guessWeights, hτE]
    · simp [guessAnswer, guessWeights, hx]
  have hA : ∀ x, lossAnswered (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
      (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) =
      if x = x₀ then (Fintype.card X : ℝ) * η else 0 := fun x => by
    rw [lossAnswered_flagAttack]
    simp only [Fin.sum_univ_two]
    by_cases hx : x = x₀
    · subst hx
      simp [guessAnswer, guessWeights, hre]
    · simp [guessAnswer, guessWeights, hx]
  have hB : ∀ x, lossBoth (flagPOVM (guessAnswer x₀ x)) (flagPOVM (guessAnswer x₀ x))
      (flagState (guessWeights ((Fintype.card X : ℝ) * η)) fun _ => τ₀) =
      if x = x₀ then 1 - (Fintype.card X : ℝ) * η else 1 := fun x => by
    rw [lossBoth_flagAttack]
    simp only [Fin.sum_univ_two]
    by_cases hx : x = x₀
    · subst hx
      simp [guessAnswer, guessWeights, hre]
    · simp [guessAnswer, guessWeights, hx, hre]
  refine ⟨?_, ?_, fun x => by rw [hC, hA], fun x => lossMismatch_flagAttack _ _ _⟩
  · simp only [hC, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hB]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq',
      Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Finset.card_erase_of_mem,
      Finset.card_univ, nsmul_eq_mul, one_smul, mul_one]
    have h1 : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
    push_cast [h1]
    ring

end Attack

/-! ### Pair averaging (the two-basis certificate on every pair) -/

section Pairs

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
  [DecidableEq X]

/-- The referee weights `E_a` on answers and `μ · 1` on `⊥`. -/
noncomputable def mLossEffect (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (μ : ℝ) :
    Answer → Matrix (Fin 2) (Fin 2) ℂ
  | some a => E a
  | none => (μ : ℂ) • 1

theorem guessOp_mLossEffect (E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (μ : ℝ)
    (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    guessOp (mLossEffect E μ) P Q = corrOp E P Q + (μ : ℂ) • bothOp P Q := by
  rw [guessOp, Fintype.sum_option, add_comm]
  simp only [mLossEffect, corrOp, bothOp, kronecker_smul]

theorem posSemidef_mLossEffect {E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hE : ∀ a, IsEffect (E a))
    {μ : ℝ} (hμ : 0 ≤ μ) (o : Answer) : (mLossEffect E μ o).PosSemidef := by
  cases o with
  | none => exact PosSemidef.one.smul (Complex.zero_le_real.mpr hμ)
  | some a => exact (hE a).1

/-- **The lossy block bound** for two bases with overlap `c`: `F_o + F'_{o'} ≤ V · 1` whenever
`V ≥ 1 + c`, `V ≥ 1 + μ`, `V ≥ 2μ`. -/
theorem posSemidef_mLossEffect_add {E E' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hE : ∀ a, IsEffect (E a)) (hE' : ∀ a, IsEffect (E' a)) {c μ V : ℝ}
    (hc : ∀ a b, (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E a + E' b)).PosSemidef)
    (h1 : 1 + c ≤ V) (h2 : 1 + μ ≤ V) (h3 : 2 * μ ≤ V) (o o' : Answer) :
    ((V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (mLossEffect E μ o + mLossEffect E' μ o')).PosSemidef := by
  have hsm : ∀ t : ℝ, 0 ≤ t → ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    fun t ht => PosSemidef.one.smul (Complex.zero_le_real.mpr ht)
  cases o with
  | none =>
    cases o' with
    | none =>
      have h : (V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (mLossEffect E μ none + mLossEffect E' μ none) = ((V - 2 * μ : ℝ) : ℂ) • 1 := by
        simp only [mLossEffect]
        push_cast
        module
      rw [h]
      exact hsm _ (by linarith)
    | some b =>
      have h : (V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (mLossEffect E μ none + mLossEffect E' μ (some b)) =
          ((V - 1 - μ : ℝ) : ℂ) • 1 + (1 - E' b) := by
        simp only [mLossEffect]
        push_cast
        module
      rw [h]
      exact (hsm _ (by linarith)).add (hE' b).2
  | some a =>
    cases o' with
    | none =>
      have h : (V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (mLossEffect E μ (some a) + mLossEffect E' μ none) =
          ((V - 1 - μ : ℝ) : ℂ) • 1 + (1 - E a) := by
        simp only [mLossEffect]
        push_cast
        module
      rw [h]
      exact (hsm _ (by linarith)).add (hE a).2
    | some b =>
      have h : (V : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (mLossEffect E μ (some a) + mLossEffect E' μ (some b)) =
          ((V - (1 + c) : ℝ) : ℂ) • 1 +
            (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E a + E' b)) := by
        simp only [mLossEffect]
        push_cast
        module
      rw [h]
      exact (hsm _ (by linarith)).add (hc a b)

/-- **Pair averaging.** With overlap `c` on every pair of distinct bases and `m ≥ 2`,
`Σ_x (Pr_x[C] + μ Pr_x[⊥]) ≤ (m/2) max(1 + c, 1 + μ, 2μ)` for every state and all POVMs (no
Bessel inequality needed). For `m = 2` this is the sharp lossy BB84 certificate. -/
theorem sum_lossScore_le_pairs (E : X → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hE : ∀ x a, IsEffect (E x a)) {c μ V : ℝ} (hμ : 0 ≤ μ)
    (hpair : ∀ x y, x ≠ y → ∀ a b,
      (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (E x a + E y b)).PosSemidef)
    (h1 : 1 + c ≤ V) (h2 : 1 + μ ≤ V) (h3 : 2 * μ ≤ V) (hX : 2 ≤ Fintype.card X)
    (P : X → FinitePOVM A Answer) (Q : X → FinitePOVM B Answer)
    {ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, (corr (E x) (P x) (Q x) ρ + μ * lossBoth (P x) (Q x) ρ) ≤
      (Fintype.card X : ℝ) * V / 2 := by
  set G : X → ℝ := fun x => corr (E x) (P x) (Q x) ρ + μ * lossBoth (P x) (Q x) ρ
  have hG : ∀ x, G x = effectScore (guessOp (mLossEffect (E x) μ) (P x) (Q x)) ρ := fun x => by
    rw [guessOp_mLossEffect, effectScore_add, effectScore_smul]
    rfl
  have hp : ∀ x y, x ≠ y → G x + G y ≤ V := fun x y hxy => by
    rw [hG, hG]
    exact re_trace_guessOp_add_le (posSemidef_mLossEffect (hE x) hμ)
      (posSemidef_mLossEffect (hE y) hμ)
      (posSemidef_mLossEffect_add (hE x) (hE y) (hpair x y hxy) h1 h2 h3) (P x) (P y) (Q x)
      (Q y) hρ hρ1
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (hy : y ∈ Finset.univ.erase x) =>
      hp x y (Finset.ne_of_mem_erase hy).symm
  simp only [Finset.sum_add_distrib, sum_sum_erase_snd, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul] at hsum
  have hm : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
  have hcast : ((Fintype.card X - 1 : ℕ) : ℝ) = (Fintype.card X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, ← Finset.mul_sum] at hsum
  change ∑ x, G x ≤ _
  rw [le_div_iff₀ (by norm_num)]
  by_contra hcon
  rw [not_le] at hcon
  have hpos : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_left hcon hpos]

end Pairs

/-! ### Bloch bases -/

section Bloch

/-- The signs `+1, -1` of the two basis vectors. -/
def basisSign : Fin 2 → ℝ := ![1, -1]

theorem basisSign_sq (a : Fin 2) : basisSign a ^ 2 = 1 := by
  fin_cases a <;> simp [basisSign]

/-- **The qubit basis with Bloch vector `r`**: `E 0 = (1 + r · σ)/2`, `E 1 = (1 - r · σ)/2`. -/
noncomputable def blochBasis (r : Fin 3 → ℝ) (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochEffect (basisSign a • r)

theorem isEffect_blochBasis {r : Fin 3 → ℝ} (hr : blochNormSq r ≤ 1) (a : Fin 2) :
    IsEffect (blochBasis r a) := by
  have hn : blochNormSq (basisSign a • r) ≤ 1 := by
    have : blochNormSq (basisSign a • r) = basisSign a ^ 2 * blochNormSq r := by
      simp only [blochNormSq, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, basisSign_sq, one_mul]
    exact hr
  refine ⟨posSemidef_blochEffect hn, ?_⟩
  rw [blochBasis, one_sub_blochEffect]
  exact posSemidef_blochEffect (by rwa [blochNormSq_neg])

/-- **The overlap hypothesis for Bloch bases**: `1 + |r · s| ≤ 2c²` (unit `r, s`, `c ≥ 0`). -/
theorem blochBasis_pair {r s : Fin 3 → ℝ} (hr : blochNormSq r = 1) (hs : blochNormSq s = 1)
    {c : ℝ} (hc : 0 ≤ c) (h : 1 + |blochDot r s| ≤ 2 * c ^ 2) (a b : Fin 2) :
    (((1 + c : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (blochBasis r a + blochBasis s b)).PosSemidef :=
  posSemidef_smul_one_sub_blochEffect_add_of_dot hr hs hc h _ _ (basisSign_sq a) (basisSign_sq b)

/-- `Re Tr(E_a τ) = (1 ± r · n)/2` for the Bloch state `τ = (1 + n · σ)/2`. -/
theorem re_trace_blochBasis_mul (r n : Fin 3 → ℝ) (a : Fin 2) :
    (trace (blochBasis r a * blochEffect n)).re = (1 + basisSign a * blochDot r n) / 2 := by
  rw [blochBasis, re_trace_blochEffect_mul]
  congr 2
  simp only [blochDot, Pi.smul_apply, smul_eq_mul]
  ring

end Bloch

end NLQC.Core.LossMultiBasis
