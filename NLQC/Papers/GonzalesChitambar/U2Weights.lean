module

public import NLQC.Papers.GonzalesChitambar.ProtocolU2
public import NLQC.Core.Protocols.LabStageSuccess

@[expose] public section

/-!
# Gonzales–Chitambar, protocol U2: the success probability
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-! ### Sums over histories -/

theorem sum_labIterType_succ {B X M : Type} [Fintype B] [Fintype X] [AddCommMonoid M] (r : ℕ)
    (f : labIterType B X (r + 1) → M) :
    ∑ h, f h = ∑ h₁ : labIterType B X r, ∑ h₂ : X, f (h₁, h₂) :=
  Fintype.sum_prod_type f

/-! ### One passing round -/

section Round

variable {A S : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype S] [DecidableEq S]

/-- **The weight of a passing round with Alice's outcome `a`** is `|A|⁻²`, whatever the input:
`Σ_{t₀, b} K† K = |A|⁻² 𝟙`. -/
theorem gcRound_pass_gram {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {W : unitaryGroup A ℂ}
    (hm : mode s = .pass W) (s' : SB) (a : S) :
    ∑ t₀ : A, ∑ b : S, ((gcRound E a₀ mode op).branch s s' (.inl (a, t₀)) b)ᴴ *
      (gcRound E a₀ mode op).branch s s' (.inl (a, t₀)) b =
        ((Fintype.card A : ℂ) ^ 2)⁻¹ • (1 : Matrix (A × A) (A × A) ℂ) := by
  set U : S → Matrix A A ℂ := fun b => (E.W a * (W : Matrix A A ℂ)) *
    (E.W b * (op s' : Matrix A A ℂ)) with hUdef
  have hUU : ∀ b, (U b)ᴴ * U b = 1 := fun b => by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (mul_mem (mul_mem (E.mem a) W.2) (mul_mem (E.mem b) (op s').2))
  set eU : A → Matrix A A ℂ := fun t₀ => of fun i j => if i = a₀ ∧ j = t₀ then 1 else 0
  have hR : ∀ t₀ b, (gcRound E a₀ mode op).branch s s' (.inl (a, t₀)) b =
      eU t₀ ⊗ₖ ((((invSqrtCard A : ℝ) : ℂ) ^ 4) • U b) := fun t₀ b => by
    rw [gcRound_branch_pass _ _ _ _ hm]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [of_apply, kronecker_apply, eU, Matrix.smul_apply, smul_eq_mul, hUdef]
    split_ifs <;> simp
  have hee : ∀ t₀, (eU t₀)ᴴ * eU t₀ = of fun i j => if i = t₀ ∧ j = t₀ then 1 else 0 :=
    fun t₀ => by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, eU, of_apply, apply_ite star, star_one,
        star_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single a₀ (fun x _ hx => by simp [hx]) (by simp)]
      by_cases h1 : i = t₀ <;> by_cases h2 : j = t₀ <;> simp [h1, h2]
  have hsum : ∑ t₀ : A, (of fun i j => if i = t₀ ∧ j = t₀ then (1 : ℂ) else 0) =
      (1 : Matrix A A ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, of_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hκ : ((invSqrtCard A : ℝ) : ℂ) ^ 2 * (Fintype.card A : ℂ) = 1 := invSqrtCard_sq_complex
  have hS : (Fintype.card S : ℂ) = (Fintype.card A : ℂ) ^ 2 := card_errorBasis E
  have hd : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ t₀ b, ((gcRound E a₀ mode op).branch s s' (.inl (a, t₀)) b)ᴴ *
      (gcRound E a₀ mode op).branch s s' (.inl (a, t₀)) b =
        (of fun i j => if i = t₀ ∧ j = t₀ then (1 : ℂ) else 0) ⊗ₖ
          ((((invSqrtCard A : ℝ) : ℂ) ^ 8) • (1 : Matrix A A ℂ)) := fun t₀ b => by
    rw [hR, conjTranspose_kronecker, ← mul_kronecker_mul, hee, conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul, star_pow, Complex.star_def,
      Complex.conj_ofReal, ← pow_add]
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, ← sum_kronecker, hsum, kronecker_smul, one_kronecker_one,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hS]
  congr 1
  rw [show ((invSqrtCard A : ℝ) : ℂ) ^ 8 = (((invSqrtCard A : ℝ) : ℂ) ^ 2) ^ 4 by ring,
    eq_inv_of_mul_eq_one_left hκ]
  field_simp

end Round

/-! ### Step 2 -/

/-- The weight of the histories of the Step-2 chain that leave Alice not halted with known error
`e`, after `M` middle rounds, starting from `e₀`. -/
noncomputable def gcPassW : ℕ → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ
  | 0, e₀, e => if e = e₀ then 1 else 0
  | M + 1, e₀, _ => (1 / 4) * ∑ e : Fin 2 × Fin 2, if e.1 ≠ 0 then gcPassW M e₀ e else 0

/-- The weight of a middle round of Step 2 that keeps Alice in `pass`. -/
noncomputable def gcRoundTwoW : GCStateTwo → ℝ
  | .pass e => if e.1 ≠ 0 then 1 / 4 else 0
  | .held _ => 0

theorem gcRoundTwo_passGram (γ : ℝ) (r : ℕ) (s : GCStateTwo) (sb : Fin 2 × Fin 2)
    (a : Fin 2 × Fin 2) :
    ∑ o, ∑ b, (if gcStepTwoA s o = .pass a then
      ((gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ r)).branch s sb o b)ᴴ *
        (gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ r)).branch s sb o b else 0) =
      (gcRoundTwoW s : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [Fintype.sum_sum_type]
  cases s with
  | pass e =>
    by_cases he : e.1 = 0
    · have hm := gcModeTwo_hold_of_eq he
      have h0 : ∀ o b, (gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ r)).branch (.pass e) sb
          (.inl o) b = 0 := fun o b =>
        gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl)
      simp only [h0, conjTranspose_zero, Matrix.zero_mul, ite_self, Finset.sum_const_zero,
        gcStepTwoA, reduceCtorEq, ↓reduceIte, zero_add, gcRoundTwoW, he, ne_eq,
        not_true_eq_false, Complex.ofReal_zero, zero_smul]
    · have hm := gcModeTwo_pass_of_ne he
      simp only [gcStepTwoA, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero,
        GCStateTwo.pass.injEq, gcRoundTwoW, he, ne_eq, not_false_eq_true]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun x _ hx => by simp [hx])
        (by simp)]
      simp only [↓reduceIte]
      rw [gcRound_pass_gram _ _ _ _ hm]
      norm_num
  | held x =>
    simp [gcStepTwoA, gcRoundTwoW]

theorem gcRoundTwoW_eq (s : GCStateTwo) :
    (gcRoundTwoW s : ℂ) = ∑ e : Fin 2 × Fin 2, if s = .pass e ∧ e.1 ≠ 0 then (1 / 4 : ℂ) else 0 := by
  cases s with
  | pass e =>
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases he : e.1 = 0 <;> simp [gcRoundTwoW, he]
  | held x => simp [gcRoundTwoW]

theorem gcPassForm_gram_gcG0 :
    (gcPassForm (0 : Fin 2) (1 : ℂ) gcG0)ᴴ * gcPassForm 0 1 gcG0 =
      (1 : Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ) := by
  ext ⟨u, i⟩ ⟨u', i'⟩
  fin_cases i <;> fin_cases i' <;>
    simp [gcPassForm, gcG0, Matrix.mul_apply, Fintype.sum_prod_type]

/-- **Weights of the non-halted histories of Step 2.** After `M` middle rounds, the histories in
which Alice has not halted and holds known error `e` have total weight `gcPassW M e_in e`. -/
theorem gcStepTwoChain_passWeight {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ)
    (c : cA) (d : cB) (e : Fin 2 × Fin 2) :
    ∑ h, ∑ h', (if gcStateTwoA eIn M c h = .pass e then
      ((gcStepTwoChain γ eIn M).branch c d h h')ᴴ * (gcStepTwoChain γ eIn M).branch c d h h'
        else 0) = (gcPassW M (eIn c) e : ℂ) • (1 : Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ) := by
  induction M generalizing e with
  | zero =>
    change ∑ h : Unit, ∑ h' : Unit, (if GCStateTwo.pass (eIn c) = .pass e then
      ((gcInitTwo cA cB).branch c d h h')ᴴ * (gcInitTwo cA cB).branch c d h h' else 0) = _
    simp only [Fintype.sum_unique, gcInitTwo_branch, gcPassForm_gram_gcG0, GCStateTwo.pass.injEq,
      gcPassW]
    by_cases h : e = eIn c
    · simp [h]
    · simp [h, Ne.symm h]
  | succ M ih =>
    set R := fun r => gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ r)
    have hB : ∀ h h', (gcStepTwoChain γ eIn (M + 1)).branch c d h h' =
        (R (M + 1)).branch (gcStateTwoA eIn M c h.1) (gcStateTwoB M d h'.1) h.2 h'.2 *
          (gcStepTwoChain γ eIn M).branch c d h.1 h'.1 := fun h h' =>
      LabStage.branch_iterate_succ (gcInitTwo cA cB) R (fun c _ => GCStateTwo.pass (eIn c))
        (fun _ _ => (0 : Fin 2 × Fin 2)) (fun _ => gcStepTwoA) (fun _ u b => u + b) M c d h h'
    have hs : ∀ h, gcStateTwoA eIn (M + 1) c h = gcStepTwoA (gcStateTwoA eIn M c h.1) h.2 :=
      fun _ => rfl
    set B := fun h₁ h₁' => (gcStepTwoChain γ eIn M).branch c d h₁ h₁'
    calc ∑ h, ∑ h', (if gcStateTwoA eIn (M + 1) c h = .pass e then
          ((gcStepTwoChain γ eIn (M + 1)).branch c d h h')ᴴ *
            (gcStepTwoChain γ eIn (M + 1)).branch c d h h' else 0)
        = ∑ h₁, ∑ h₁', (B h₁ h₁')ᴴ * (∑ h₂, ∑ h₂',
            (if gcStepTwoA (gcStateTwoA eIn M c h₁) h₂ = .pass e then
              ((R (M + 1)).branch (gcStateTwoA eIn M c h₁) (gcStateTwoB M d h₁') h₂ h₂')ᴴ *
                (R (M + 1)).branch (gcStateTwoA eIn M c h₁) (gcStateTwoB M d h₁') h₂ h₂'
              else 0)) * B h₁ h₁' := by
          rw [sum_labIterType_succ]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          simp only [sum_labIterType_succ (r := M), Matrix.mul_sum, Matrix.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁' _ => Finset.sum_congr rfl fun h₂ _ =>
            Finset.sum_congr rfl fun h₂' _ => ?_
          rw [hs (h₁, h₂), hB (h₁, h₂) (h₁', h₂')]
          split_ifs
          · simp only [conjTranspose_mul, Matrix.mul_assoc, B]
          · simp
      _ = ∑ h₁, ∑ h₁', (gcRoundTwoW (gcStateTwoA eIn M c h₁) : ℂ) • ((B h₁ h₁')ᴴ * B h₁ h₁') := by
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₁' _ => ?_
          rw [gcRoundTwo_passGram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ∑ e' : Fin 2 × Fin 2, (if e'.1 ≠ 0 then (1 / 4 : ℂ) else 0) •
            ∑ h₁, ∑ h₁', (if gcStateTwoA eIn M c h₁ = .pass e' then
              (B h₁ h₁')ᴴ * B h₁ h₁' else 0) := by
          simp only [gcRoundTwoW_eq, Finset.sum_smul, Finset.smul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁' _ => Finset.sum_congr rfl fun e' _ => ?_
          by_cases h1 : gcStateTwoA eIn M c h₁ = .pass e' <;> by_cases h2 : e'.1 = 0 <;>
            simp [h1, h2]
      _ = _ := by
          simp only [B, ih, smul_smul, ← Finset.sum_smul, gcPassW]
          congr 1
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          split_ifs <;> simp

theorem card_fst_ne_zero_fin2 :
    ∑ e : Fin 2 × Fin 2, (if e.1 ≠ 0 then (1 : ℝ) else 0) = 2 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem gcPassW_succ (M : ℕ) (e₀ e : Fin 2 × Fin 2) :
    gcPassW (M + 1) e₀ e =
      (1 / 4) * ∑ e' : Fin 2 × Fin 2, if e'.1 ≠ 0 then gcPassW M e₀ e' else 0 := rfl

/-- The total weight of the non-halted histories with an `X` part after `M` rounds. -/
theorem gcPassW_fail (M : ℕ) (e₀ : Fin 2 × Fin 2) :
    ∑ e : Fin 2 × Fin 2, (if e.1 ≠ 0 then gcPassW M e₀ e else 0) =
      (if e₀.1 ≠ 0 then 1 else 0) * (1 / 2) ^ M := by
  induction M with
  | zero =>
    simp only [gcPassW, pow_zero, mul_one]
    rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [he]) (by simp)]
    simp
  | succ M ih =>
    simp only [gcPassW_succ, ih]
    have h := card_fst_ne_zero_fin2
    calc ∑ e : Fin 2 × Fin 2, (if e.1 ≠ 0 then 1 / 4 * ((if e₀.1 ≠ 0 then 1 else 0) *
          (1 / 2 : ℝ) ^ M) else 0)
        = (∑ e : Fin 2 × Fin 2, (if e.1 ≠ 0 then (1 : ℝ) else 0)) *
            (1 / 4 * ((if e₀.1 ≠ 0 then 1 else 0) * (1 / 2 : ℝ) ^ M)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
      _ = _ := by rw [h, pow_succ]; ring

theorem ite_gcFailTwo_eq_sum {M : Type} [AddCommMonoid M] (s : GCStateTwo) (X : M) :
    (if gcFailTwo s then X else 0) =
      ∑ e : Fin 2 × Fin 2, if s = .pass e ∧ e.1 ≠ 0 then X else 0 := by
  cases s with
  | pass e =>
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [gcFailTwo]
  | held x => simp [gcFailTwo]

/-- **Step 2 fails with probability `[e_in has an X part] 2^{-M}`** (`N = M + 1` rounds), for
every context: the total weight of its failing histories is that scalar times the identity. -/
theorem gcStepTwo_failWeight {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ)
    (c : cA) (d : cB) :
    ∑ h, ∑ h', (if gcFailTwo (gcStateTwoA eIn M c h.1.1) then
      ((gcStepTwo γ eIn M).branch c d h h')ᴴ * (gcStepTwo γ eIn M).branch c d h h' else 0) =
      (((if (eIn c).1 ≠ 0 then 1 else 0) * (1 / 2) ^ M : ℝ) : ℂ) •
        (1 : Matrix (Unit × Fin 2) (Unit × Fin 2) ℂ) := by
  rw [gcStepTwo]
  refine (LabStage.sum_andThen_gram _ _ c d
    (fun (x : labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) _ =>
        gcFailTwo (gcStateTwoA eIn M c x.1))).trans ?_
  refine (LabStage.sum_andThen_gram _ _ c d
    (fun (x : labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M) _ =>
      gcFailTwo (gcStateTwoA eIn M c x))).trans ?_
  simp only [ite_gcFailTwo_eq_sum]
  have hc : ∀ x, ∑ x_1 : labIterType Unit (Fin 2 × Fin 2) M, ∑ e : Fin 2 × Fin 2,
      (if gcStateTwoA eIn M c x = .pass e ∧ e.1 ≠ 0 then
        ((gcStepTwoChain γ eIn M).branch c d x x_1)ᴴ * (gcStepTwoChain γ eIn M).branch c d x x_1
          else 0) = ∑ e : Fin 2 × Fin 2, ∑ x_1 : labIterType Unit (Fin 2 × Fin 2) M,
      (if gcStateTwoA eIn M c x = .pass e ∧ e.1 ≠ 0 then
        ((gcStepTwoChain γ eIn M).branch c d x x_1)ᴴ * (gcStepTwoChain γ eIn M).branch c d x x_1
          else 0) := fun x => Finset.sum_comm
  simp only [hc]
  rw [Finset.sum_comm]
  have h : ∀ e : Fin 2 × Fin 2, ∑ h, ∑ h', (if gcStateTwoA eIn M c h = .pass e ∧ e.1 ≠ 0 then
      ((gcStepTwoChain γ eIn M).branch c d h h')ᴴ * (gcStepTwoChain γ eIn M).branch c d h h'
        else 0) = ((if e.1 ≠ 0 then gcPassW M (eIn c) e else 0 : ℝ) : ℂ) • 1 := fun e => by
    by_cases he : e.1 = 0
    · simp [he]
    · simp only [he, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      exact gcStepTwoChain_passWeight γ eIn M c d e
  simp only [h, ← Finset.sum_smul, ← Complex.ofReal_sum, gcPassW_fail]

/-! ### Step 4 -/

theorem gcPassForm_gram {A I : Type} [Fintype A] [DecidableEq A] [Fintype I] (a₀ : A) (k : ℂ)
    (G : Matrix A I ℂ) :
    (gcPassForm a₀ k G)ᴴ * gcPassForm a₀ k G = (star k * k) • (Gᴴ * G) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, gcPassForm, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single a₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp only [↓reduceIte, star_mul']
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The weight of the histories of the Step-4 chain that leave Alice not halted with known error
`e`, after the prelude and `M` middle rounds; `a₀` is her known error on Bob's qubit. -/
noncomputable def gcPassW4 : ℕ → (Fin 2 × Fin 2) → GCIdx2 → ℝ
  | 0, a₀, e => if e.2 = a₀ then 1 / 4 else 0
  | M + 1, a₀, _ => (1 / 16) * ∑ e : GCIdx2, if ¬ gcCommTz e then gcPassW4 M a₀ e else 0

/-- The weight of a middle round of Step 4 that keeps Alice in `pass`. -/
noncomputable def gcRoundFourW : GCStateFour → ℝ
  | .pass e => if ¬ gcCommTz e then 1 / 16 else 0
  | .held => 0

theorem gcRoundFour_passGram (β : ℝ) (r : ℕ) (s : GCStateFour) (sb : GCIdx2) (a : GCIdx2) :
    ∑ o, ∑ b, (if gcStepFourA s o = .pass a then
      ((gcRound gcBasis4 0 gcModeFour (gcOpFour β r)).branch s sb o b)ᴴ *
        (gcRound gcBasis4 0 gcModeFour (gcOpFour β r)).branch s sb o b else 0) =
      (gcRoundFourW s : ℂ) • (1 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
        ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) := by
  rw [Fintype.sum_sum_type]
  cases s with
  | pass e =>
    by_cases he : gcCommTz e
    · have hm : gcModeFour (.pass e) = .hold (gcP2U e) := by simp [gcModeFour, he]
      have h0 : ∀ o b, (gcRound gcBasis4 0 gcModeFour (gcOpFour β r)).branch (.pass e) sb
          (.inl o) b = 0 := fun o b =>
        gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl)
      simp only [h0, gcStepFourA, reduceCtorEq, ↓reduceIte, gcRoundFourW, he]
      simp
    · have hm : gcModeFour (.pass e) = .pass (gcP2U e) := by simp [gcModeFour, he]
      simp only [gcStepFourA, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero,
        GCStateFour.pass.injEq, gcRoundFourW, he, not_false_eq_true]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun x _ hx => by simp [hx])
        (by simp)]
      simp only [↓reduceIte]
      rw [gcRound_pass_gram _ _ _ _ hm]
      norm_num
  | held =>
    simp [gcStepFourA, gcRoundFourW]

theorem gcRoundFourW_eq (s : GCStateFour) :
    (gcRoundFourW s : ℂ) = ∑ e : GCIdx2, if s = .pass e ∧ ¬ gcCommTz e then (1 / 16 : ℂ) else 0 := by
  cases s with
  | pass e =>
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    by_cases he : gcCommTz e <;> simp [gcRoundFourW, he]
  | held => simp [gcRoundFourW]

theorem gcPreludeFour_gram (cA cB : Type) (c : cA) (d : cB) (a : Fin 2 × Fin 2) (y : Unit) :
    ((gcPreludeFour cA cB).branch c d a y)ᴴ * (gcPreludeFour cA cB).branch c d a y =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [gcPreludeFour_branch, gcPassForm_gram, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← star_eq_conjTranspose, star_pauliW_mul_self, conjTranspose_one, Matrix.one_mul,
    one_kronecker_one, star_pow, star_invSqrtCard, ← pow_add]
  congr 1
  have h := invSqrtCard_sq_complex (A := Fin 2)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  rw [show (2 + 2 : ℕ) = 2 * 2 from rfl, pow_mul, eq_inv_of_mul_eq_one_left h]
  push_cast
  norm_num

/-- **Weights of the non-halted histories of Step 4.** -/
theorem gcStepFourChain_passWeight {cA cB : Type} (β : ℝ) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) (c : cA) (d : cB) (e : GCIdx2) :
    ∑ h, ∑ h', (if gcStateFourA a₀ M c h = .pass e then
      ((gcStepFourChain β a₀ b₀ M).branch c d h h')ᴴ * (gcStepFourChain β a₀ b₀ M).branch c d h h'
        else 0) = (gcPassW4 M (a₀ c) e : ℂ) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  induction M generalizing e with
  | zero =>
    change ∑ h : Fin 2 × Fin 2, ∑ h' : Unit, (if GCStateFour.pass (h, a₀ c) = .pass e then
      ((gcPreludeFour cA cB).branch c d h h')ᴴ * (gcPreludeFour cA cB).branch c d h h' else 0) = _
    simp only [Fintype.sum_unique, gcPreludeFour_gram, GCStateFour.pass.injEq, gcPassW4]
    rw [Finset.sum_eq_single e.1 (fun x _ hx => by
      simp only [ite_eq_right_iff]; intro h; exact absurd (congrArg Prod.fst h) hx) (by simp)]
    by_cases h : e.2 = a₀ c
    · have : (e.1, a₀ c) = e := Prod.ext rfl h.symm
      simp [h, this]
    · have : (e.1, a₀ c) ≠ e := fun h' => h (by rw [← h'])
      simp [h, this]
  | succ M ih =>
    set R := fun r => gcRound gcBasis4 0 gcModeFour (gcOpFour β r)
    have hB : ∀ h h', (gcStepFourChain β a₀ b₀ (M + 1)).branch c d h h' =
        (R (M + 1)).branch (gcStateFourA a₀ M c h.1) (gcStateFourB b₀ M d h'.1) h.2 h'.2 *
          (gcStepFourChain β a₀ b₀ M).branch c d h.1 h'.1 := fun h h' =>
      LabStage.branch_iterate_succ (gcPreludeFour cA cB) R
        (fun c a => GCStateFour.pass (a, a₀ c)) (fun d _ => ((b₀ d, 0) : GCIdx2))
        (fun _ => gcStepFourA) (fun _ _ b => b) M c d h h'
    have hs : ∀ h, gcStateFourA a₀ (M + 1) c h = gcStepFourA (gcStateFourA a₀ M c h.1) h.2 :=
      fun _ => rfl
    set B := fun h₁ h₁' => (gcStepFourChain β a₀ b₀ M).branch c d h₁ h₁'
    calc ∑ h, ∑ h', (if gcStateFourA a₀ (M + 1) c h = .pass e then
          ((gcStepFourChain β a₀ b₀ (M + 1)).branch c d h h')ᴴ *
            (gcStepFourChain β a₀ b₀ (M + 1)).branch c d h h' else 0)
        = ∑ h₁, ∑ h₁', (B h₁ h₁')ᴴ * (∑ h₂, ∑ h₂',
            (if gcStepFourA (gcStateFourA a₀ M c h₁) h₂ = .pass e then
              ((R (M + 1)).branch (gcStateFourA a₀ M c h₁) (gcStateFourB b₀ M d h₁') h₂ h₂')ᴴ *
                (R (M + 1)).branch (gcStateFourA a₀ M c h₁) (gcStateFourB b₀ M d h₁') h₂ h₂'
              else 0)) * B h₁ h₁' := by
          rw [sum_labIterType_succ]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          simp only [sum_labIterType_succ (r := M), Matrix.mul_sum, Matrix.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁' _ => Finset.sum_congr rfl fun h₂ _ =>
            Finset.sum_congr rfl fun h₂' _ => ?_
          rw [hs (h₁, h₂), hB (h₁, h₂) (h₁', h₂')]
          split_ifs
          · simp only [conjTranspose_mul, Matrix.mul_assoc, B]
          · simp
      _ = ∑ h₁, ∑ h₁', (gcRoundFourW (gcStateFourA a₀ M c h₁) : ℂ) • ((B h₁ h₁')ᴴ * B h₁ h₁') := by
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₁' _ => ?_
          rw [gcRoundFour_passGram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = ∑ e' : GCIdx2, (if ¬ gcCommTz e' then (1 / 16 : ℂ) else 0) •
            ∑ h₁, ∑ h₁', (if gcStateFourA a₀ M c h₁ = .pass e' then
              (B h₁ h₁')ᴴ * B h₁ h₁' else 0) := by
          simp only [gcRoundFourW_eq, Finset.sum_smul, Finset.smul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁ _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h₁' _ => Finset.sum_congr rfl fun e' _ => ?_
          by_cases h1 : gcStateFourA a₀ M c h₁ = .pass e' <;> by_cases h2 : gcCommTz e' <;>
            simp [h1, h2]
      _ = _ := by
          simp only [B, ih, smul_smul, ← Finset.sum_smul, gcPassW4]
          congr 1
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          split_ifs <;> simp

theorem card_not_commTz :
    ∑ e : GCIdx2, (if ¬ gcCommTz e then (1 : ℝ) else 0) = 8 := by
  simp only [gcCommTz, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem card_not_commTz_snd (a₀ : Fin 2 × Fin 2) :
    ∑ e : GCIdx2, (if ¬ gcCommTz e then (if e.2 = a₀ then (1 : ℝ) else 0) else 0) = 2 := by
  obtain ⟨u, v⟩ := a₀
  fin_cases u <;> fin_cases v <;>
    simp only [gcCommTz, Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq] <;> norm_num

/-- The total weight of the non-halted, non-commuting histories of Step 4: `2^{-(M+1)}`. -/
theorem gcPassW4_fail (M : ℕ) (a₀ : Fin 2 × Fin 2) :
    ∑ e : GCIdx2, (if ¬ gcCommTz e then gcPassW4 M a₀ e else 0) = (1 / 2) ^ (M + 1) := by
  induction M with
  | zero =>
    simp only [gcPassW4]
    have h := card_not_commTz_snd a₀
    calc ∑ e : GCIdx2, (if ¬ gcCommTz e then (if e.2 = a₀ then (1 / 4 : ℝ) else 0) else 0)
        = (1 / 4) * ∑ e : GCIdx2, (if ¬ gcCommTz e then (if e.2 = a₀ then (1 : ℝ) else 0)
            else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
      _ = _ := by rw [h]; norm_num
  | succ M ih =>
    have hs : ∀ e, gcPassW4 (M + 1) a₀ e =
        (1 / 16) * ∑ e' : GCIdx2, if ¬ gcCommTz e' then gcPassW4 M a₀ e' else 0 := fun _ => rfl
    simp only [hs, ih]
    calc ∑ e : GCIdx2, (if ¬ gcCommTz e then 1 / 16 * (1 / 2 : ℝ) ^ (M + 1) else 0)
        = (∑ e : GCIdx2, (if ¬ gcCommTz e then (1 : ℝ) else 0)) *
            (1 / 16 * (1 / 2 : ℝ) ^ (M + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
      _ = _ := by rw [card_not_commTz, pow_succ (1 / 2 : ℝ) (M + 1)]; ring

theorem ite_gcFailFour_eq_sum {M : Type} [AddCommMonoid M] (s : GCStateFour) (X : M) :
    (if gcFailFour s then X else 0) =
      ∑ e : GCIdx2, if s = .pass e ∧ ¬ gcCommTz e then X else 0 := by
  cases s with
  | pass e =>
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [gcFailFour]
  | held => simp [gcFailFour]

/-- **Step 4 fails with probability `2^{-N}`** (`N = M + 1` rounds), for every context. -/
theorem gcStepFour_failWeight {cA cB : Type} (β : ℝ) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) (c : cA) (d : cB) :
    ∑ h, ∑ h', (if gcFailFour (gcStateFourA a₀ M c h.1) then
      ((gcStepFour β a₀ b₀ M).branch c d h h')ᴴ * (gcStepFour β a₀ b₀ M).branch c d h h'
        else 0) = (((1 / 2) ^ (M + 1) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [gcStepFour]
  refine (LabStage.sum_andThen_gram _ _ c d
    (fun (x : labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M) _ => gcFailFour (gcStateFourA a₀ M c x))).trans ?_
  simp only [ite_gcFailFour_eq_sum]
  have hc : ∀ x, ∑ x_1 : labIterType Unit GCIdx2 M, ∑ e : GCIdx2,
      (if gcStateFourA a₀ M c x = .pass e ∧ ¬ gcCommTz e then
        ((gcStepFourChain β a₀ b₀ M).branch c d x x_1)ᴴ *
          (gcStepFourChain β a₀ b₀ M).branch c d x x_1 else 0) =
      ∑ e : GCIdx2, ∑ x_1 : labIterType Unit GCIdx2 M,
      (if gcStateFourA a₀ M c x = .pass e ∧ ¬ gcCommTz e then
        ((gcStepFourChain β a₀ b₀ M).branch c d x x_1)ᴴ *
          (gcStepFourChain β a₀ b₀ M).branch c d x x_1 else 0) := fun x => Finset.sum_comm
  simp only [hc]
  rw [Finset.sum_comm]
  have h : ∀ e : GCIdx2, ∑ h, ∑ h', (if gcStateFourA a₀ M c h = .pass e ∧ ¬ gcCommTz e then
      ((gcStepFourChain β a₀ b₀ M).branch c d h h')ᴴ * (gcStepFourChain β a₀ b₀ M).branch c d h h'
        else 0) = ((if ¬ gcCommTz e then gcPassW4 M (a₀ c) e else 0 : ℝ) : ℂ) • 1 := fun e => by
    by_cases he : gcCommTz e
    · simp [he]
    · simp only [he, not_false_eq_true, and_true, ↓reduceIte]
      exact gcStepFourChain_passWeight β a₀ b₀ M c d e
  simp only [h, ← Finset.sum_smul, ← Complex.ofReal_sum, gcPassW4_fail]

/-! ### The whole protocol -/

theorem gcStepOne_gram (x y : Fin 2) :
    (gcStepOne.branch () () x y)ᴴ * gcStepOne.branch () () x y =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  set V := (pauliW (y, 0) ⊗ₖ pauliW (x, 0)) * (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
    cnot
  have hV : V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
    mul_mem (mul_mem (kronecker_mem_unitaryGroup (pauliW_mem_unitaryGroup _)
      (pauliW_mem_unitaryGroup _)) (kronecker_mem_unitaryGroup hadamardGate_mem_unitaryGroup
        (one_mem _))) cnot_mem_unitaryGroup
  rw [gcStepOne_branch_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV]
  congr 1
  have h2 := invSqrtCard_sq_complex (A := Fin 2)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h2
  have h1 : star invSqrtTwo * invSqrtTwo = 1 / 2 := by
    rw [show star invSqrtTwo = invSqrtTwo from star_invSqrtTwo, invSqrtTwo_sq]
  have hs : ∀ z : ℂ, z = -1 ∨ z = 1 → star z * z = 1 := by
    rintro z (rfl | rfl) <;> simp
  have hz := hs (if x = 1 ∧ y = 1 then (-1 : ℂ) else 1) (by split_ifs <;> simp)
  have hk : (invSqrtCard (Fin 2) : ℂ) ^ 2 = 1 / 2 := by
    rw [eq_div_iff (two_ne_zero)]; exact h2
  calc star (invSqrtTwo * (invSqrtCard (Fin 2) : ℂ) * (if x = 1 ∧ y = 1 then -1 else 1)) *
        (invSqrtTwo * (invSqrtCard (Fin 2) : ℂ) * (if x = 1 ∧ y = 1 then -1 else 1))
      = (star invSqrtTwo * invSqrtTwo) * (invSqrtCard (Fin 2) : ℂ) ^ 2 *
          (star (if x = 1 ∧ y = 1 then (-1 : ℂ) else 1) * (if x = 1 ∧ y = 1 then -1 else 1)) := by
        simp only [star_mul', star_invSqrtCard]; ring
    _ = _ := by rw [h1, hk, hz]; push_cast; ring

theorem gcStepTwoFull_succWeight {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ)
    (c : cA) (d : cB) :
    ∑ h, ∑ h', (if ¬ gcFailTwo (gcStateTwoA eIn M c h.1.1) then
      ((gcStepTwoFull γ eIn M).branch c d h h')ᴴ * (gcStepTwoFull γ eIn M).branch c d h h'
        else 0) = (((1 - (if (eIn c).1 ≠ 0 then 1 else 0) * (1 / 2) ^ M : ℝ)) : ℂ) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have h := LabStage.sum_gram_not _ c d
    (fun (h : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2) _ =>
        gcFailTwo (gcStateTwoA eIn M c h.1.1)) (gcStepTwo_failWeight γ eIn M c d)
  have h' := LabStage.sum_gram_mapLab _ (Equiv.prodPUnit (Fin 2)).symm (Equiv.refl _)
    (Equiv.prodPUnit (Fin 2)).symm (Equiv.refl _) c d _
    (LabStage.sum_gram_idleA _ (Fin 2) c d _ h)
  rw [gcStepTwoFull]
  refine h'.trans ?_
  push_cast
  rfl

theorem gcStepThree_succWeight {cA cB : Type} (α : ℝ) (eInB : cB → Fin 2 × Fin 2) (M : ℕ)
    (c : cA) (d : cB) :
    ∑ h, ∑ h', (if ¬ gcFailTwo (gcStateTwoA eInB M d h'.1.1) then
      ((gcStepThree α eInB M).branch c d h h')ᴴ * (gcStepThree α eInB M).branch c d h h'
        else 0) = (((1 - (if (eInB d).1 ≠ 0 then 1 else 0) * (1 / 2) ^ M : ℝ)) : ℂ) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [gcStepThree]
  exact LabStage.sum_gram_swap _ d c _ (gcStepTwoFull_succWeight α eInB M d c)

theorem gcStepFour_succWeight {cA cB : Type} (β : ℝ) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) (c : cA) (d : cB) :
    ∑ h, ∑ h', (if ¬ gcFailFour (gcStateFourA a₀ M c h.1) then
      ((gcStepFour β a₀ b₀ M).branch c d h h')ᴴ * (gcStepFour β a₀ b₀ M).branch c d h h'
        else 0) = (((1 - (1 / 2) ^ (M + 1) : ℝ)) : ℂ) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  refine (LabStage.sum_gram_not _ c d (fun (h : labIterType (Fin 2 × Fin 2)
    ((GCIdx2 × (Fin 2 × Fin 2)) ⊕ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M × (Fin 2 × Fin 2)) _ =>
      gcFailFour (gcStateFourA a₀ M c h.1)) (gcStepFour_failWeight β a₀ b₀ M c d)).trans ?_
  push_cast
  rfl

/-- Alice's records in Step 4. -/
abbrev GCOutFourA (M : ℕ) := labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
  ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M × (Fin 2 × Fin 2)

/-- Bob's records in Step 4. -/
abbrev GCOutFourB (M : ℕ) := labIterType Unit GCIdx2 M × GCIdx2

instance (M : ℕ) (x₁ : Fin 2) (h₂ : GCOutTwoA M) : Decidable (gcU2FailTwo M x₁ h₂) := by
  unfold gcU2FailTwo; infer_instance

instance (M : ℕ) (y₁ : Fin 2) (y₂ : GCOutTwoB M) (h₃ : GCOutTwoA M) :
    Decidable (gcU2FailThree M y₁ y₂ h₃) := by
  unfold gcU2FailThree; infer_instance

instance (M : ℕ) (x₁ : Fin 2) (h₂ : GCOutTwoA M) (x₃ : GCOutTwoB M) (h₄ : GCOutFourA M) :
    Decidable (gcU2FailFour M x₁ h₂ x₃ h₄) := by
  unfold gcU2FailFour; infer_instance

/-- Success of Steps 2–4 of U2, a function of the records of Steps 1–4. -/
def gcU2Ok4 (M : ℕ) (x : ((Fin 2 × GCOutTwoA M) × GCOutTwoB M) × GCOutFourA M)
    (y : ((Fin 2 × GCOutTwoB M) × GCOutTwoA M) × GCOutFourB M) : Prop :=
  ¬ gcU2FailTwo M x.1.1.1 x.1.1.2 ∧ ¬ gcU2FailThree M y.1.1.1 y.1.1.2 y.1.2 ∧
    ¬ gcU2FailFour M x.1.1.1 x.1.1.2 x.1.2 x.2

/-- **Success of protocol U2** (no failure in Steps 2–4), known to both parties after the
exchange. -/
def gcU2Ok (M : ℕ) (x : (((Fin 2 × GCOutTwoA M) × GCOutTwoB M) × GCOutFourA M) ×
    (Unit × (Fin 2 × Fin 2))) (y : (((Fin 2 × GCOutTwoB M) × GCOutTwoA M) × GCOutFourB M) ×
      (Unit × Unit)) : Prop :=
  gcU2Ok4 M x.1 y.1

instance (M : ℕ) x y : Decidable (gcU2Ok4 M x y) := by unfold gcU2Ok4; infer_instance

instance (M : ℕ) x y : Decidable (gcU2Ok M x y) := by unfold gcU2Ok; infer_instance

set_option synthInstance.maxSize 8192 in
/-- **[GC, Theorem 1]: protocol U2 succeeds with probability `(1 - 2^{-N})³`** (`N = M + 1`
rounds per rotation), for every input: the successful branches have total weight
`(1 - 2^{-N})³ 𝟙`. -/
theorem gcProtocolU2_succWeight (α β γ : ℝ) (M : ℕ) :
    ∑ x, ∑ y, (if gcU2Ok M x y then ((gcProtocolU2 α β γ M).branch () () x y)ᴴ *
      (gcProtocolU2 α β γ M).branch () () x y else 0) =
      (((1 - (1 / 2) ^ (M + 1)) ^ 3 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  set s4 : ℂ := ((1 - (1 / 2) ^ (M + 1) : ℝ) : ℂ)
  set s2 : Fin 2 → ℂ := fun x₁ => ((1 - (if x₁ ≠ 0 then 1 else 0) * (1 / 2) ^ M : ℝ) : ℂ)
  have e0 : ∀ x y, (if gcU2Ok M x y then ((gcProtocolU2 α β γ M).branch () () x y)ᴴ *
      (gcProtocolU2 α β γ M).branch () () x y else 0) = (if gcU2Ok M x y then (1 : ℂ) •
        (((gcProtocolU2 α β γ M).branch () () x y)ᴴ *
          (gcProtocolU2 α β γ M).branch () () x y) else 0) := fun x y => by rw [one_smul]
  simp only [e0]
  rw [gcProtocolU2]
  -- Step 5
  refine (LabStage.sum_andThen_gram_weighted _ _ () () _ (gcU2Ok4 M)
    (fun _ _ (_ : Unit × (Fin 2 × Fin 2)) (_ : Unit × Unit) => True) (fun x y => by
      simp [gcU2Ok]) (fun _ _ => 1) (fun _ _ => 1) (fun x₁ y₁ => by
        simp only [↓reduceIte, one_smul]; exact LabStage.sum_branch_gram _ _ _)).trans ?_
  -- Step 4
  refine (LabStage.sum_andThen_gram_weighted _ _ () () _
    (fun (x : (Fin 2 × GCOutTwoA M) × GCOutTwoB M) (y : (Fin 2 × GCOutTwoB M) × GCOutTwoA M) =>
      ¬ gcU2FailTwo M x.1.1 x.1.2 ∧ ¬ gcU2FailThree M y.1.1 y.1.2 y.2)
    (fun x y (x₂ : GCOutFourA M) (_ : GCOutFourB M) => ¬ gcU2FailFour M x.1.1 x.1.2 x.2 x₂)
    (fun x y => by simp only [gcU2Ok4, and_assoc]) (fun _ _ => 1 * 1) (fun _ _ => s4)
    (fun x₁ y₁ => gcStepFour_succWeight β _ _ M ((), x₁) ((), y₁))).trans ?_
  -- Step 3
  refine (LabStage.sum_andThen_gram_weighted _ _ () () _
    (fun (x : Fin 2 × GCOutTwoA M) (_ : Fin 2 × GCOutTwoB M) => ¬ gcU2FailTwo M x.1 x.2)
    (fun _ y (_ : GCOutTwoB M) (y₂ : GCOutTwoA M) => ¬ gcU2FailThree M y.1 y.2 y₂)
    (fun x y => Iff.rfl) (fun _ _ => 1 * 1 * s4)
    (fun _ y => ((1 - (if y.1 ≠ 0 then 1 else 0) * (1 / 2) ^ M : ℝ) : ℂ))
    (fun x₁ y₁ => gcStepThree_succWeight α _ M ((), x₁) ((), y₁))).trans ?_
  -- Step 2
  refine (LabStage.sum_andThen_gram_weighted _ _ () () _ (fun (_ _ : Fin 2) => True)
    (fun x₁ _ (x₂ : GCOutTwoA M) (_ : GCOutTwoB M) => ¬ gcU2FailTwo M x₁ x₂)
    (fun x y => by simp) (fun _ (y : Fin 2) => 1 * 1 * s4 *
      ((1 - (if y ≠ 0 then 1 else 0) * (1 / 2) ^ M : ℝ) : ℂ))
    (fun x₁ _ => s2 x₁) (fun x₁ y₁ => gcStepTwoFull_succWeight γ _ M ((), x₁) ((), y₁))).trans ?_
  -- Step 1
  simp only [↓reduceIte, gcStepOne_gram, smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [Fin.sum_univ_two, s2, s4]
  push_cast
  norm_num
  ring

end NLQC.Papers.GonzalesChitambar
