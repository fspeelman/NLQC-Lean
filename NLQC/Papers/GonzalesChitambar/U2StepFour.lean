module

public import NLQC.Papers.GonzalesChitambar.U2StepTwo
public import NLQC.Core.Channels.ChoiParallel

@[expose] public section

/-!
# Gonzales–Chitambar, protocol U2, Step 4: `T_z(β)` by angle doubling
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-- Pauli indices of two qubits. -/
abbrev GCIdx2 := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- The two-qubit Pauli basis `σ_s ⊗ σ_t`. -/
def gcBasis4 : UnitaryErrorBasis (Fin 2 × Fin 2) GCIdx2 := pauliBasis.prod pauliBasis

theorem gcBasis4_W (g : GCIdx2) : gcBasis4.W g = gcP2 g := rfl

/-- `σ_g` as a unitary. -/
def gcP2U (g : GCIdx2) : unitaryGroup (Fin 2 × Fin 2) ℂ := ⟨gcP2 g, gcP2_mem_unitaryGroup g⟩

/-- Alice's local state in Step 4. -/
inductive GCStateFour
  /-- Not halted; `e` is her known error on the two qubits. -/
  | pass (e : GCIdx2)
  /-- Halted. -/
  | held
  deriving DecidableEq

/-- `σ_e` commutes with `T_z` iff it has an even number of `X` components. -/
def gcCommTz (e : GCIdx2) : Prop := e.1.1 + e.2.1 = 0

instance (e : GCIdx2) : Decidable (gcCommTz e) := inferInstanceAs (Decidable (_ = _))

theorem gcSgn2_of_comm {e : GCIdx2} (he : gcCommTz e) : gcSgn2 e = 1 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  simp only [gcCommTz] at he
  fin_cases a <;> fin_cases c <;> simp_all [gcSgn2, sgnZ]

theorem gcSgn2_of_not_comm {e : GCIdx2} (he : ¬ gcCommTz e) : gcSgn2 e = -1 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
  simp only [gcCommTz] at he
  fin_cases a <;> fin_cases c <;> simp_all [gcSgn2, sgnZ]

/-- Alice's mode in Step 4: halt iff her known error commutes with `T_z`; after halting
she does nothing to the kept qubits. -/
noncomputable def gcModeFour : GCStateFour → GCMode (Fin 2 × Fin 2)
  | .pass e => if gcCommTz e then .hold (gcP2U e) else .pass (gcP2U e)
  | .held => .idle fun _ => 1

/-- Alice's state update in a middle round of Step 4. -/
def gcStepFourA : GCStateFour → (GCIdx2 × (Fin 2 × Fin 2)) ⊕ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) →
    GCStateFour
  | .pass _, .inl o => .pass o.1
  | _, _ => .held

/-- Bob's operation in round `r`: undo his last teleportation error `f`, then
`T_z(2^{r-1} β)`. -/
noncomputable def gcOpFour (β : ℝ) (r : ℕ) (f : GCIdx2) : unitaryGroup (Fin 2 × Fin 2) ℂ :=
  ⟨gcTz (2 ^ (r - 1) * β) * star (gcP2 f),
    mul_mem (gcTz_mem_unitaryGroup _) (Unitary.star_mem (gcP2_mem_unitaryGroup f))⟩

/-! ### The prelude: Alice teleports the first qubit -/

/-- Alice Bell-measures her qubit with her half of one pair; her register becomes `|0⟩`. -/
noncomputable def gcPreludeKrausA (a : Fin 2 × Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun t p => if t = 0 then pauliW a p.2 p.1 * (invSqrtCard (Fin 2) : ℂ) else 0

/-- Bob's register becomes (received qubit, own qubit). -/
def gcPreludeKrausB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun t q => if t = (q.2, q.1) then 1 else 0

theorem gcPreludeKrausA_normalized : ∑ a, (gcPreludeKrausA a)ᴴ * gcPreludeKrausA a = 1 := by
  ext ⟨α, p⟩ ⟨α', p'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcPreludeKrausA, of_apply,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul', star_invSqrtCard]
  have h : ∀ a, star (pauliW a p α) * (invSqrtCard (Fin 2) : ℂ) *
      (pauliW a p' α' * (invSqrtCard (Fin 2) : ℂ)) =
      (invSqrtCard (Fin 2) : ℂ) ^ 2 * (pauliW a p' α' * star (pauliW a p α)) := fun a => by ring
  simp only [h, ← Finset.mul_sum]
  rw [show (∑ a, pauliW a p' α' * star (pauliW a p α)) = _ from pauliBasis.complete p' α' p α]
  by_cases h1 : p' = p <;> by_cases h2 : α' = α
  · subst h1 h2
    have := invSqrtCard_sq_complex (A := Fin 2)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at this
    simp only [and_self, ite_true, Matrix.one_apply_eq]
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linear_combination this
  · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

theorem gcPreludeKrausB_normalized : (gcPreludeKrausB)ᴴ * gcPreludeKrausB = 1 := by
  ext ⟨β, q⟩ ⟨β', q'⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, gcPreludeKrausB, of_apply, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : q = q' <;> by_cases h2 : β = β' <;> simp [h1, h2]

/-- **The prelude of Step 4** (one Bell pair). -/
noncomputable def gcPreludeFour (cA cB : Type) :
    LabStage cA cB (Fin 2) (Fin 2) (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2) (Fin 2)
      (Fin 2 × Fin 2) Unit where
  resource := maxEntangled (Fin 2)
  resource_unit := isUnitVector_maxEntangled'
  krausA _ a := gcPreludeKrausA a
  krausB _ _ := gcPreludeKrausB
  normalizedA _ := gcPreludeKrausA_normalized
  normalizedB _ := by rw [Fintype.sum_unique]; exact gcPreludeKrausB_normalized

theorem gcPreludeFour_branch (cA cB : Type) (c : cA) (d : cB) (a : Fin 2 × Fin 2) (y : Unit) :
    (gcPreludeFour cA cB).branch c d a y =
      gcPassForm 0 ((invSqrtCard (Fin 2) : ℂ) ^ 2)
        (pauliW a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨t, u, w⟩ ⟨α, β⟩
  rw [LabStage.branch_apply]
  simp only [gcPreludeFour, gcPreludeKrausA, gcPreludeKrausB, maxEntangled, gcPassForm, of_apply,
    kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single u (fun p _ hp => Finset.sum_eq_zero fun q _ => by
    by_cases hq : p = q
    · subst hq; simp [Prod.ext_iff, Ne.symm hp]
    · simp [hq]) (by simp)]
  rw [Finset.sum_eq_single u (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
  by_cases ht : t = 0 <;> by_cases hw : w = β <;> simp [ht, hw, Prod.ext_iff]
  ring

/-! ### The chain and its invariant -/

/-- The prelude and `M` middle rounds of Step 4. -/
noncomputable def gcStepFourChain {cA cB : Type} (β : ℝ) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) :=
  LabStage.iterate (gcPreludeFour cA cB)
    (fun r => gcRound gcBasis4 0 gcModeFour (gcOpFour β r))
    (fun c a => GCStateFour.pass (a, a₀ c)) (fun d _ => ((b₀ d, 0) : GCIdx2))
    (fun _ => gcStepFourA) (fun _ _ b => b) M

/-- Alice's state after the prelude and `M` middle rounds. -/
def gcStateFourA {cA : Type} (a₀ : cA → Fin 2 × Fin 2) (M : ℕ) (c : cA)
    (h : labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M) : GCStateFour :=
  LabStage.iterState (fun c a => GCStateFour.pass (a, a₀ c)) (fun _ => gcStepFourA) M c h

/-- Bob's last teleportation error after the prelude and `M` middle rounds. -/
def gcStateFourB {cB : Type} (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) (d : cB)
    (h : labIterType Unit GCIdx2 M) : GCIdx2 :=
  LabStage.iterState (fun d _ => ((b₀ d, 0) : GCIdx2)) (fun _ _ b => b) M d h

/-- The invariant of Step 4 (GC's Eqs. (step4-1), (step4-2) before the last round). -/
def GCFourInv (β : ℝ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (M : ℕ) (sa : GCStateFour)
    (sb : GCIdx2) (B : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ) : Prop :=
  match sa with
  | .pass e => ∃ k : ℂ, B = gcPassForm 0 k (gcP2 (e + sb) * gcTz (-((2 : ℝ) ^ M - 1) * β) * X)
  | .held => ∃ (k : ℂ) (u : GCIdx2) (x : Fin 2 × Fin 2), B = gcHoldForm k (gcP2 u * gcTz β * X) x

theorem idx2_add_self (g : GCIdx2) : g + g = 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

theorem idx2_frame (v w f u : GCIdx2) (h : u = v + f) : v + (w + (f + u)) = w := by
  subst h
  rw [add_comm v f, ← add_assoc f f v, idx2_add_self, zero_add, add_comm w v, ← add_assoc,
    idx2_add_self, zero_add]

/-- One round of the two-qubit frame. -/
theorem gcFrame4_one {I : Type} (v w f u : GCIdx2) (φ θ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) I ℂ) :
    ∃ c : ℂ, gcP2 v * (gcP2 w * (gcTz φ * star (gcP2 f))) * (gcP2 u * gcTz θ * X) =
      c • (gcP2 (v + (w + (f + u))) * gcTz (gcSgn2 (f + u) * φ + θ) * X) := by
  obtain ⟨c₁, h₁⟩ := star_gcP2_mul_canon f u θ X
  obtain ⟨c₂, h₂⟩ := gcP2_mul_canon w (f + u) (gcSgn2 (f + u) * φ + θ) X
  obtain ⟨c₃, h₃⟩ := gcP2_mul_canon v (w + (f + u)) (gcSgn2 (f + u) * φ + θ) X
  refine ⟨c₁ * c₂ * c₃, ?_⟩
  have e : gcP2 v * (gcP2 w * (gcTz φ * star (gcP2 f))) * (gcP2 u * gcTz θ * X) =
      gcP2 v * (gcP2 w * (gcTz φ * (star (gcP2 f) * (gcP2 u * gcTz θ * X)))) := by
    simp only [Matrix.mul_assoc]
  rw [e, h₁, Matrix.mul_smul, gcTz_mul_canon, Matrix.mul_smul, h₂, Matrix.mul_smul,
    Matrix.mul_smul, h₃, smul_smul, smul_smul]

theorem gcFrame4_two {I : Type} (a v w f u : GCIdx2) (φ θ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) I ℂ) :
    ∃ c : ℂ, gcP2 a * gcP2 v * (gcP2 w * (gcTz φ * star (gcP2 f))) * (gcP2 u * gcTz θ * X) =
      c • (gcP2 (a + (v + (w + (f + u)))) * gcTz (gcSgn2 (f + u) * φ + θ) * X) := by
  obtain ⟨c₁, h₁⟩ := gcFrame4_one v w f u φ θ X
  obtain ⟨c₂, h₂⟩ := gcP2_mul_canon a (v + (w + (f + u))) (gcSgn2 (f + u) * φ + θ) X
  refine ⟨c₁ * c₂, ?_⟩
  have e : gcP2 a * gcP2 v * (gcP2 w * (gcTz φ * star (gcP2 f))) * (gcP2 u * gcTz θ * X) =
      gcP2 a * (gcP2 v * (gcP2 w * (gcTz φ * star (gcP2 f))) * (gcP2 u * gcTz θ * X)) := by
    simp only [Matrix.mul_assoc]
  rw [e, h₁, Matrix.mul_smul, h₂, smul_smul, mul_comm]

theorem gcFour_angle (e : GCIdx2) (M : ℕ) (β : ℝ) :
    gcSgn2 e * (2 ^ (M + 1 - 1) * β) + -((2 : ℝ) ^ M - 1) * β =
      if gcCommTz e then β else -((2 : ℝ) ^ (M + 1) - 1) * β := by
  rw [Nat.add_sub_cancel]
  by_cases he : gcCommTz e
  · simp only [he, ↓reduceIte, gcSgn2_of_comm he]
    ring
  · simp only [he, ↓reduceIte, gcSgn2_of_not_comm he, pow_succ]
    ring

/-- **One middle round of Step 4** preserves the invariant. -/
theorem gcFourInv_round (β : ℝ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (M : ℕ)
    (sa : GCStateFour) (sb : GCIdx2)
    (B : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ)
    (hB : GCFourInv β X M sa sb B)
    (o : (GCIdx2 × (Fin 2 × Fin 2)) ⊕ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) (b : GCIdx2) :
    GCFourInv β X (M + 1) (gcStepFourA sa o) b
      ((gcRound gcBasis4 0 gcModeFour (gcOpFour β (M + 1))).branch sa sb o b * B) := by
  have hN : gcBasis4.W b * ((gcOpFour β (M + 1) sb : unitaryGroup (Fin 2 × Fin 2) ℂ) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        gcP2 b * (gcTz (2 ^ (M + 1 - 1) * β) * star (gcP2 sb)) := rfl
  cases sa with
  | pass e =>
    obtain ⟨k, rfl⟩ := hB
    have hW : ((gcP2U e : unitaryGroup (Fin 2 × Fin 2) ℂ) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = gcP2 e := rfl
    have hang := gcFour_angle e M β
    by_cases he : gcCommTz e
    · have hm : gcModeFour (.pass e) = .hold (gcP2U e) := by simp [gcModeFour, he]
      rcases o with ⟨a, t₀⟩ | ⟨x, t₀⟩
      · refine ⟨0, ?_⟩
        rw [gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
          gcPassForm_zero]
      · rw [gcRound_branch_hold _ _ _ _ hm, holdShape_mul_passForm, hW, hN]
        obtain ⟨c, hc⟩ := gcFrame4_one e b sb (e + sb) (2 ^ (M + 1 - 1) * β)
          (-((2 : ℝ) ^ M - 1) * β) (X)
        simp only [he, ↓reduceIte] at hang
        rw [hc, idx2_frame e b sb (e + sb) rfl, add_comm sb (e + sb), add_assoc,
          idx2_add_self, add_zero, hang, gcHoldForm_smul]
        exact ⟨_, b, x, rfl⟩
    · have hm : gcModeFour (.pass e) = .pass (gcP2U e) := by simp [gcModeFour, he]
      rcases o with ⟨a, t₀⟩ | ⟨x, t₀⟩
      · rw [gcRound_branch_pass _ _ _ _ hm, passShape_mul_passForm, hW, hN, gcBasis4_W]
        obtain ⟨c, hc⟩ := gcFrame4_two a e b sb (e + sb) (2 ^ (M + 1 - 1) * β)
          (-((2 : ℝ) ^ M - 1) * β) X
        simp only [he, ↓reduceIte] at hang
        rw [hc, idx2_frame e b sb (e + sb) rfl, add_comm sb (e + sb), add_assoc,
          idx2_add_self, add_zero, hang, gcPassForm_smul]
        exact ⟨_, rfl⟩
      · refine ⟨0, 0, 0, ?_⟩
        rw [gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
          gcHoldForm_zero]
  | held =>
    obtain ⟨k, u, x, rfl⟩ := hB
    have hm : gcModeFour .held = .idle fun _ => 1 := rfl
    rcases o with ⟨a, t₀⟩ | ⟨y, x'⟩
    · refine ⟨0, 0, 0, ?_⟩
      rw [gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
        gcHoldForm_zero]
    · rw [gcRound_branch_idle _ _ _ _ hm, idleShape_mul_holdForm]
      simp only [OneMemClass.coe_one, Matrix.one_mul]
      exact ⟨_, u, x', rfl⟩

theorem gcOutForm_smul {A I : Type} (k c : ℂ) (G : Matrix A I ℂ) :
    gcOutForm k (c • G) = gcOutForm (k * c) G := by
  ext; simp [gcOutForm, mul_assoc]

theorem pauliW_add_mul_star (u v : Fin 2 × Fin 2) :
    ∃ s : ℂ, s ≠ 0 ∧ pauliW (u + v) * star (pauliW v) = s • pauliW u := by
  rw [star_pauliW, Matrix.mul_smul, pauliW_mul_pauliW, smul_smul, add_assoc, fin2_add_self,
    add_zero]
  refine ⟨_, mul_ne_zero ?_ ?_, rfl⟩ <;> split_ifs <;> norm_num

/-- After the prelude: `σ_{a₁} ⊗ I = s σ_{(a₁, a₀) + (b₀, 0)} (σ_{b₀} ⊗ σ_{a₀})†`. -/
theorem gcPrelude_frame (a₁ a₀ b₀ : Fin 2 × Fin 2) :
    ∃ s : ℂ, s ≠ 0 ∧ gcP2 ((a₁, a₀) + (b₀, 0)) * star (gcP2 (b₀, a₀)) =
      s • (pauliW a₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨s, hs, h⟩ := pauliW_add_mul_star a₁ b₀
  refine ⟨s, hs, ?_⟩
  have h1 : pauliW a₀ * star (pauliW a₀) = 1 :=
    mem_unitaryGroup_iff.mp (pauliW_mem_unitaryGroup _)
  simp only [gcP2, Prod.mk_add_mk, add_zero]
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
    ← star_eq_conjTranspose, ← mul_kronecker_mul, h, h1, smul_kronecker]

/-- **The invariant of Step 4** after the prelude and `M` middle rounds. -/
theorem gcStepFourChain_inv {cA cB : Type} (β : ℝ) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) (c : cA) (d : cB)
    (h : labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M) (h' : labIterType Unit GCIdx2 M) :
    GCFourInv β (star (gcP2 (b₀ d, a₀ c))) M (gcStateFourA a₀ M c h) (gcStateFourB b₀ M d h')
      ((gcStepFourChain β a₀ b₀ M).branch c d h h') := by
  induction M with
  | zero =>
    obtain ⟨s, hs, hfr⟩ := gcPrelude_frame h (a₀ c) (b₀ d)
    refine ⟨(invSqrtCard (Fin 2) : ℂ) ^ 2 / s, ?_⟩
    change (gcPreludeFour cA cB).branch c d h h' = _
    rw [gcPreludeFour_branch cA cB c d h h', show gcStateFourB b₀ 0 d h' = (b₀ d, 0) from rfl]
    simp only [pow_zero, sub_self, neg_zero, zero_mul, gcTz_zero, Matrix.mul_one]
    rw [hfr, gcPassForm_smul, div_mul_cancel₀ _ hs]
  | succ M ih =>
    have e := LabStage.branch_iterate_succ (gcPreludeFour cA cB)
      (fun r => gcRound gcBasis4 0 gcModeFour (gcOpFour β r))
      (fun c a => GCStateFour.pass (a, a₀ c)) (fun d _ => ((b₀ d, 0) : GCIdx2))
      (fun _ => gcStepFourA) (fun _ _ b => b) M c d h h'
    change GCFourInv β _ (M + 1) (gcStepFourA (gcStateFourA a₀ M c h.1) h.2) h'.2
      ((gcStepFourChain β a₀ b₀ (M + 1)).branch c d h h')
    rw [gcStepFourChain, e]
    exact gcFourInv_round β _ M _ _ _ (ih h.1 h'.1) h.2 h'.2

/-- `T_z(-(2^{M+1} - 1) β) = ± T_z(β)` when `2^{M+1} β ∈ 2πℤ`. -/
theorem gcTz_doubling_dyadic {β : ℝ} {M : ℕ} {p : ℤ}
    (hβ : (2 : ℝ) ^ (M + 1) * β = 2 * Real.pi * p) :
    gcTz (-((2 : ℝ) ^ (M + 1) - 1) * β) = ((-1 : ℂ) ^ (-(-p))) • gcTz β := by
  rw [← gcTz_add_two_pi_mul]
  congr 1
  push_cast
  linear_combination -hβ

/-- **Failure of Step 4**: Alice has not halted before the last half-round and her known
error does not commute with `T_z`. -/
def gcFailFour : GCStateFour → Prop
  | .pass e => ¬ gcCommTz e
  | .held => False

instance : DecidablePred gcFailFour := fun s => by
  cases s <;> unfold gcFailFour <;> infer_instance

/-- **The last half-round of Step 4**, for every successful branch (and for all branches when
`2^{M+1} β ∈ 2πℤ`): both qubits end at Alice as `k σ_g T_z(β) X`. -/
theorem gcFour_last_of_ok {β : ℝ} {M : ℕ}
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (sa : GCStateFour)
    (hok : GCDyadic M β ∨ ¬ gcFailFour sa) (sb : GCIdx2)
    (B : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ)
    (hB : GCFourInv β X M sa sb B) (o : Fin 2 × Fin 2) (b : GCIdx2) :
    ∃ (k : ℂ) (g : GCIdx2),
      (gcLastKeep gcBasis4 gcModeFour (gcOpFour β (M + 1))).branch sa sb o b * B =
        gcOutForm k (gcP2 g * gcTz β * X) := by
  have hN : gcBasis4.W b * ((gcOpFour β (M + 1) sb : unitaryGroup (Fin 2 × Fin 2) ℂ) :
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        gcP2 b * (gcTz (2 ^ (M + 1 - 1) * β) * star (gcP2 sb)) := rfl
  cases sa with
  | pass e =>
    obtain ⟨k, rfl⟩ := hB
    have hm : gcModeFour (.pass e) = .pass (gcP2U e) ∨ gcModeFour (.pass e) = .hold (gcP2U e) := by
      by_cases he : gcCommTz e
      · exact Or.inr (by simp [gcModeFour, he])
      · exact Or.inl (by simp [gcModeFour, he])
    rw [gcLastKeep_branch_keep _ _ _ hm, keepShape_mul_passForm,
      show ((gcP2U e : unitaryGroup (Fin 2 × Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        = gcP2 e from rfl, hN]
    obtain ⟨c, hc⟩ := gcFrame4_one e b sb (e + sb) (2 ^ (M + 1 - 1) * β)
      (-((2 : ℝ) ^ M - 1) * β) X
    rw [hc, idx2_frame e b sb (e + sb) rfl, add_comm sb (e + sb), add_assoc, idx2_add_self,
      add_zero, gcFour_angle]
    by_cases he : gcCommTz e
    · simp only [he, ↓reduceIte, gcOutForm_smul]
      exact ⟨_, b, rfl⟩
    · obtain ⟨p, hβ⟩ := hok.resolve_right (fun h => h he)
      simp only [he, ↓reduceIte, gcTz_doubling_dyadic hβ, Matrix.smul_mul, Matrix.mul_smul,
        gcOutForm_smul]
      exact ⟨_, b, rfl⟩
  | held =>
    obtain ⟨k, u, x, rfl⟩ := hB
    have hm : gcModeFour .held = .idle fun _ => 1 := rfl
    rw [gcLastKeep_branch_idle _ _ _ hm, idleKeepShape_mul_holdForm]
    exact ⟨_, u, rfl⟩

/-- **The last half-round of Step 4** for `2^{M+1} β ∈ 2πℤ`: both qubits end at Alice as
`k σ_g T_z(β) X`. -/
theorem gcFour_last {β : ℝ} {M : ℕ} {p : ℤ} (hβ : (2 : ℝ) ^ (M + 1) * β = 2 * Real.pi * p)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (sa : GCStateFour) (sb : GCIdx2)
    (B : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 2 × Fin 2) ℂ)
    (hB : GCFourInv β X M sa sb B) (o : Fin 2 × Fin 2) (b : GCIdx2) :
    ∃ (k : ℂ) (g : GCIdx2),
      (gcLastKeep gcBasis4 gcModeFour (gcOpFour β (M + 1))).branch sa sb o b * B =
        gcOutForm k (gcP2 g * gcTz β * X) :=
  gcFour_last_of_ok X sa (Or.inl ⟨p, hβ⟩) sb B hB o b

/-- **Step 4 of protocol U2** with `N = M + 1` rounds (`4N - 1` Bell pairs). -/
noncomputable def gcStepFour {cA cB : Type} (β : ℝ) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (M : ℕ) :=
  (gcStepFourChain β a₀ b₀ M).andThen
    ((gcLastKeep gcBasis4 gcModeFour (gcOpFour β (M + 1))).comap
      (fun p => gcStateFourA a₀ M p.1 p.2) (fun q => gcStateFourB b₀ M q.1 q.2))

/-- **[GC, Step 4h]**: every successful branch of Step 4, and every branch if
`2^N β ∈ 2πℤ` (`N = M + 1` rounds), leaves both qubits at Alice as
`k σ_g T_z(β) (σ_{b₀} ⊗ σ_{a₀})†`, where `a₀` is known to Alice and `b₀` to Bob. -/
theorem gcStepFour_branch_of_ok {cA cB : Type} {β : ℝ} {M : ℕ} (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (c : cA) (d : cB)
    (h : labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M × (Fin 2 × Fin 2))
    (h' : labIterType Unit GCIdx2 M × GCIdx2)
    (hok : GCDyadic M β ∨ ¬ gcFailFour (gcStateFourA a₀ M c h.1)) :
    ∃ (k : ℂ) (g : GCIdx2), (gcStepFour β a₀ b₀ M).branch c d h h' =
      gcOutForm k (gcP2 g * gcTz β * star (gcP2 (b₀ d, a₀ c))) := by
  rw [gcStepFour, LabStage.branch_andThen, LabStage.branch_comap]
  exact gcFour_last_of_ok _ _ hok _ _ (gcStepFourChain_inv β a₀ b₀ M c d h.1 h'.1) h.2 h'.2

/-- **[GC, Step 4h] for dyadic angles.** If `2^N β ∈ 2πℤ` (`N = M + 1` rounds), every branch
of Step 4 leaves both qubits at Alice as `k σ_g T_z(β) (σ_{b₀} ⊗ σ_{a₀})†`, where `a₀` is
known to Alice and `b₀` to Bob. -/
theorem gcStepFour_branch {cA cB : Type} {β : ℝ} {M : ℕ} {p : ℤ}
    (hβ : (2 : ℝ) ^ (M + 1) * β = 2 * Real.pi * p) (a₀ : cA → Fin 2 × Fin 2)
    (b₀ : cB → Fin 2 × Fin 2) (c : cA) (d : cB)
    (h : labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M × (Fin 2 × Fin 2))
    (h' : labIterType Unit GCIdx2 M × GCIdx2) :
    ∃ (k : ℂ) (g : GCIdx2), (gcStepFour β a₀ b₀ M).branch c d h h' =
      gcOutForm k (gcP2 g * gcTz β * star (gcP2 (b₀ d, a₀ c))) :=
  gcStepFour_branch_of_ok a₀ b₀ c d h h' (Or.inl ⟨p, hβ⟩)

end NLQC.Papers.GonzalesChitambar
