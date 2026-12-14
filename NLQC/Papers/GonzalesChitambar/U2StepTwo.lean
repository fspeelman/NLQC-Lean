module

public import NLQC.Papers.GonzalesChitambar.AngleDoublingRounds
public import NLQC.Papers.GonzalesChitambar.U2Algebra

@[expose] public section

/-!
# Gonzales–Chitambar, protocol U2, Step 2: `I ⊗ R_z(γ)` by angle doubling
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-- Alice's local state in Step 2. -/
inductive GCStateTwo
  /-- Not halted; `e` is her known Pauli error on the data. -/
  | pass (e : Fin 2 × Fin 2)
  /-- Halted; `x` is her last computational-basis outcome on a pair half. -/
  | held (x : Fin 2)
  deriving DecidableEq

/-- Alice's mode in Step 2: halt iff her known error commutes with `Z`; after halting,
correct the bit flips detected by the halting subroutine. -/
noncomputable def gcModeTwo : GCStateTwo → GCMode (Fin 2)
  | .pass e => if e.1 = 0 then .hold (gcPauliU e) else .pass (gcPauliU e)
  | .held x => .idle fun y => gcPauliU (y + x, 0)

/-- Alice's state update in a middle round of Step 2. -/
def gcStepTwoA : GCStateTwo → ((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2) → GCStateTwo
  | .pass _, .inl o => .pass o.1
  | .pass _, .inr o => .held o.1
  | .held _, .inr o => .held o.2
  | .held x, .inl _ => .held x

/-- Bob's rotation in round `r`: `R_z(± 2^{r-1} γ)`, with `-` iff his accumulated error
has an `X` component. -/
noncomputable def gcOpTwo (γ : ℝ) (r : ℕ) (u : Fin 2 × Fin 2) : unitaryGroup (Fin 2) ℂ :=
  ⟨gcRz (sgnZ u * 2 ^ (r - 1) * γ), gcRz_mem_unitaryGroup _⟩

/-- `|0⟩`. -/
def gcKet0 : Matrix (Fin 2) Unit ℂ := of fun t _ => if t = 0 then 1 else 0

/-- Alice prepares the dummy `|0⟩`; nothing else happens. -/
noncomputable def gcInitTwo (cA cB : Type) : LabStage cA cB Unit (Fin 2) (Fin 2) (Fin 2) Unit Unit
    Unit Unit :=
  LabStage.noResource (fun _ _ => gcKet0) (fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ => by ext; simp [gcKet0, Matrix.mul_apply])
    (fun _ => by simp)

/-- The dummy preparation and `M` middle rounds of Step 2. -/
noncomputable def gcStepTwoChain {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ) :=
  LabStage.iterate (gcInitTwo cA cB)
    (fun r => gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ r))
    (fun c _ => GCStateTwo.pass (eIn c)) (fun _ _ => (0 : Fin 2 × Fin 2))
    (fun _ => gcStepTwoA) (fun _ u b => u + b) M

/-- Alice's state after `M` middle rounds. -/
def gcStateTwoA {cA : Type} (eIn : cA → Fin 2 × Fin 2) (M : ℕ) (c : cA)
    (h : labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M) : GCStateTwo :=
  LabStage.iterState (fun c _ => GCStateTwo.pass (eIn c)) (fun _ => gcStepTwoA) M c h

/-- Bob's accumulated error index after `M` middle rounds. -/
def gcStateTwoB {cB : Type} (M : ℕ) (d : cB) (h : labIterType Unit (Fin 2 × Fin 2) M) :
    Fin 2 × Fin 2 :=
  LabStage.iterState (fun _ _ => (0 : Fin 2 × Fin 2)) (fun _ u b => u + b) M d h

/-- The identity `Unit × Q → Q` on the input register. -/
def gcG0 : Matrix (Fin 2) (Unit × Fin 2) ℂ := of fun k q => if k = q.2 then 1 else 0

/-- The invariant of Step 2 (GC's Eqs. (Before_Halting), (No_Halting_Final) and the
parity property of Step 2f, before the last round). -/
def GCTwoInv (γ : ℝ) (eIn : Fin 2 × Fin 2) (M : ℕ) (sa : GCStateTwo) (sb : Fin 2 × Fin 2)
    (B : Matrix (Fin 2 × Fin 2) (Unit × Fin 2) ℂ) : Prop :=
  match sa with
  | .pass e => ∃ k : ℂ, B = gcPassForm 0 k
      (pauliW (e + sb) * gcRz (-((2 : ℝ) ^ M - 1) * γ) * (star (pauliW eIn) * gcG0))
  | .held x => ∃ (k : ℂ) (u : Fin 2 × Fin 2), (k = 0 ∨ u.1 = sb.1) ∧
      B = gcHoldForm k (pauliW u * gcRz γ * (star (pauliW eIn) * gcG0)) x

/-! ### Algebra of the forms -/

section Forms

variable {A I : Type} [DecidableEq A]

theorem gcPassForm_zero (a₀ : A) (G : Matrix A I ℂ) : gcPassForm a₀ 0 G = 0 := by
  ext; simp [gcPassForm]

theorem gcHoldForm_zero (G : Matrix A I ℂ) (x : A) : gcHoldForm 0 G x = 0 := by
  ext; simp [gcHoldForm]

theorem gcPassForm_smul (a₀ : A) (k c : ℂ) (G : Matrix A I ℂ) :
    gcPassForm a₀ k (c • G) = gcPassForm a₀ (k * c) G := by
  ext; simp [gcPassForm, mul_assoc]

theorem gcHoldForm_smul (k c : ℂ) (G : Matrix A I ℂ) (x : A) :
    gcHoldForm k (c • G) x = gcHoldForm (k * c) G x := by
  ext; simp [gcHoldForm, mul_assoc]

end Forms

theorem fin2_add_self (s : Fin 2 × Fin 2) : s + s = 0 := by
  obtain ⟨a, b⟩ := s
  fin_cases a <;> fin_cases b <;> rfl

theorem fin2_add_add_self (e x : Fin 2 × Fin 2) : e + (x + e) = x := by
  rw [add_comm x e, ← add_assoc, fin2_add_self, zero_add]

/-- One round of the Pauli frame: `σ_v (σ_w R_z(φ)) (σ_u R_z(θ) X) ∝ σ_{v+w+u} R_z(±φ + θ) X`. -/
theorem gcFrame_one {I : Type} (v w u : Fin 2 × Fin 2) (φ θ : ℝ) (X : Matrix (Fin 2) I ℂ) :
    ∃ c : ℂ, pauliW v * (pauliW w * gcRz φ) * (pauliW u * gcRz θ * X) =
      c • (pauliW (v + (w + u)) * gcRz (sgnZ u * φ + θ) * X) := by
  obtain ⟨c₁, h₁⟩ := pauliW_mul_canon w u (sgnZ u * φ + θ) X
  obtain ⟨c₂, h₂⟩ := pauliW_mul_canon v (w + u) (sgnZ u * φ + θ) X
  refine ⟨c₁ * c₂, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, gcRz_mul_canon, h₁, Matrix.mul_smul, h₂, smul_smul]

/-- Two Paulis on the left. -/
theorem gcFrame_two {I : Type} (a v w u : Fin 2 × Fin 2) (φ θ : ℝ) (X : Matrix (Fin 2) I ℂ) :
    ∃ c : ℂ, pauliW a * pauliW v * (pauliW w * gcRz φ) * (pauliW u * gcRz θ * X) =
      c • (pauliW (a + (v + (w + u))) * gcRz (sgnZ u * φ + θ) * X) := by
  obtain ⟨c₁, h₁⟩ := gcFrame_one v w u φ θ X
  obtain ⟨c₂, h₂⟩ := pauliW_mul_canon a (v + (w + u)) (sgnZ u * φ + θ) X
  refine ⟨c₁ * c₂, ?_⟩
  have e : pauliW a * pauliW v * (pauliW w * gcRz φ) * (pauliW u * gcRz θ * X) =
      pauliW a * (pauliW v * (pauliW w * gcRz φ) * (pauliW u * gcRz θ * X)) := by
    simp only [Matrix.mul_assoc]
  rw [e, h₁, Matrix.mul_smul, h₂, smul_smul, mul_comm]

theorem gcRz_apply_of_ne (θ : ℝ) {i j : Fin 2} (h : i ≠ j) : gcRz θ i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [gcRz, involutionRotation, pauliZ]

theorem pauliW_mul_gcRz_apply_eq_zero (b : Fin 2 × Fin 2) (φ : ℝ) {y x : Fin 2}
    (h : y ≠ x + b.1) : (pauliW b * gcRz φ) y x = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = x
  · subst hj
    simp [pauliW, h]
  · simp [gcRz_apply_of_ne φ hj]

theorem gcInitTwo_branch (cA cB : Type) (c : cA) (d : cB) (x y : Unit) :
    (gcInitTwo cA cB).branch c d x y = gcPassForm 0 1 gcG0 := by
  rw [gcInitTwo, LabStage.branch_noResource]
  ext ⟨t, k⟩ ⟨u, β⟩
  simp only [kronecker_apply, gcKet0, gcPassForm, gcG0, Matrix.one_apply, of_apply]
  by_cases h1 : t = 0 <;> by_cases h2 : k = β <;> simp [h1, h2]

theorem gcModeTwo_pass_of_ne {e : Fin 2 × Fin 2} (he : e.1 ≠ 0) :
    gcModeTwo (.pass e) = .pass (gcPauliU e) := by
  simp [gcModeTwo, he]

theorem gcModeTwo_hold_of_eq {e : Fin 2 × Fin 2} (he : e.1 = 0) :
    gcModeTwo (.pass e) = .hold (gcPauliU e) := by
  simp [gcModeTwo, he]

theorem sgnZ_of_fst_eq_zero {e : Fin 2 × Fin 2} (he : e.1 = 0) : sgnZ e = 1 := by
  simp [sgnZ, he]

theorem sgnZ_of_fst_ne_zero {e : Fin 2 × Fin 2} (he : e.1 ≠ 0) : sgnZ e = -1 := by
  have : e.1 = 1 := by omega
  simp [sgnZ, this]

theorem fin2_frame_index (e b c : Fin 2 × Fin 2) : e + (b + (e + c)) = b + c := by
  rw [add_left_comm b e, ← add_assoc, fin2_add_self, zero_add]

theorem gcTwo_angle (e sb : Fin 2 × Fin 2) (M : ℕ) (γ : ℝ) :
    sgnZ (e + sb) * (sgnZ sb * 2 ^ (M + 1 - 1) * γ) + -((2 : ℝ) ^ M - 1) * γ =
      if e.1 = 0 then γ else -((2 : ℝ) ^ (M + 1) - 1) * γ := by
  rw [sgnZ_add, Nat.add_sub_cancel]
  have h := sgnZ_mul_self sb
  by_cases he : e.1 = 0
  · simp only [he, ↓reduceIte, sgnZ_of_fst_eq_zero he]
    linear_combination (2 : ℝ) ^ M * γ * h
  · simp only [he, ↓reduceIte, sgnZ_of_fst_ne_zero he, pow_succ]
    linear_combination -((2 : ℝ) ^ M * γ * h)

/-- **One middle round of Step 2** preserves the invariant. -/
theorem gcTwoInv_round (γ : ℝ) (eIn : Fin 2 × Fin 2) (M : ℕ) (sa : GCStateTwo)
    (sb : Fin 2 × Fin 2) (B : Matrix (Fin 2 × Fin 2) (Unit × Fin 2) ℂ)
    (hB : GCTwoInv γ eIn M sa sb B) (o : ((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2))
    (b : Fin 2 × Fin 2) :
    GCTwoInv γ eIn (M + 1) (gcStepTwoA sa o) (sb + b)
      ((gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ (M + 1))).branch sa sb o b * B) := by
  set X := star (pauliW eIn) * gcG0
  have hN : pauliBasis.W b * ((gcOpTwo γ (M + 1) sb : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = pauliW b * gcRz (sgnZ sb * 2 ^ (M + 1 - 1) * γ) := rfl
  cases sa with
  | pass e =>
    obtain ⟨k, rfl⟩ := hB
    have hW : ((gcPauliU e : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      pauliW e := rfl
    have hang := gcTwo_angle e sb M γ
    by_cases he : e.1 = 0
    · have hm := gcModeTwo_hold_of_eq he
      rcases o with ⟨a, t₀⟩ | ⟨x, t₀⟩
      · refine ⟨0, ?_⟩
        rw [gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
          gcPassForm_zero]
      · rw [gcRound_branch_hold _ _ _ _ hm, holdShape_mul_passForm, hW, hN]
        obtain ⟨c, hc⟩ := gcFrame_one e b (e + sb) (sgnZ sb * 2 ^ (M + 1 - 1) * γ)
          (-((2 : ℝ) ^ M - 1) * γ) X
        simp only [he, ↓reduceIte] at hang
        rw [hc, hang, fin2_frame_index, gcHoldForm_smul]
        exact ⟨_, b + sb, Or.inr (by rw [add_comm]), rfl⟩
    · have hm := gcModeTwo_pass_of_ne he
      rcases o with ⟨a, t₀⟩ | ⟨x, t₀⟩
      · rw [gcRound_branch_pass _ _ _ _ hm, passShape_mul_passForm, hW, hN]
        obtain ⟨c, hc⟩ := gcFrame_two a e b (e + sb) (sgnZ sb * 2 ^ (M + 1 - 1) * γ)
          (-((2 : ℝ) ^ M - 1) * γ) X
        simp only [he, ↓reduceIte] at hang
        rw [show pauliBasis.W a = pauliW a from rfl, hc, hang, fin2_frame_index,
          gcPassForm_smul, add_comm b sb]
        exact ⟨_, rfl⟩
      · refine ⟨0, 0, Or.inl rfl, ?_⟩
        rw [gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
          gcHoldForm_zero]
  | held x =>
    obtain ⟨k, u, hu, rfl⟩ := hB
    have hm : gcModeTwo (.held x) = .idle fun y => gcPauliU (y + x, 0) := rfl
    rcases o with ⟨a, t₀⟩ | ⟨y, x'⟩
    · refine ⟨0, 0, Or.inl rfl, ?_⟩
      rw [gcRound_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
        gcHoldForm_zero]
    · rw [gcRound_branch_idle _ _ _ _ hm, idleShape_mul_holdForm, hN]
      obtain ⟨c, hc⟩ := pauliW_mul_canon (y + x, 0) u γ X
      rw [show ((gcPauliU (y + x, 0) : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          pauliW (y + x, 0) from rfl, hc, gcHoldForm_smul]
      refine ⟨_, (y + x, 0) + u, ?_, rfl⟩
      by_cases hy : y = x + b.1
      · rcases hu with hu | hu
        · left; rw [hu]; ring
        · right
          simp only [Prod.fst_add, hu, hy]
          have key : ∀ p q r : Fin 2, r + p + r + q = q + p := by decide
          exact key _ _ _
      · left
        rw [pauliW_mul_gcRz_apply_eq_zero b _ hy]
        ring

/-- **The invariant of Step 2** after the dummy preparation and `M` middle rounds. -/
theorem gcStepTwoChain_inv {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ) (c : cA)
    (d : cB) (h : labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M)
    (h' : labIterType Unit (Fin 2 × Fin 2) M) :
    GCTwoInv γ (eIn c) M (gcStateTwoA eIn M c h) (gcStateTwoB M d h')
      ((gcStepTwoChain γ eIn M).branch c d h h') := by
  induction M with
  | zero =>
    refine ⟨1, ?_⟩
    change (gcInitTwo cA cB).branch c d h h' = _
    rw [gcInitTwo_branch cA cB c d h h', show gcStateTwoB 0 d h' = 0 from rfl, add_zero]
    have hP : pauliW (eIn c) * star (pauliW (eIn c)) = 1 :=
      mem_unitaryGroup_iff.mp (pauliW_mem_unitaryGroup _)
    simp only [pow_zero, sub_self, neg_zero, zero_mul, gcRz_zero, Matrix.mul_one,
      ← Matrix.mul_assoc, hP, Matrix.one_mul]
  | succ M ih =>
    have e := LabStage.branch_iterate_succ (gcInitTwo cA cB)
      (fun r => gcRound pauliBasis 0 gcModeTwo (gcOpTwo γ r))
      (fun c _ => GCStateTwo.pass (eIn c)) (fun _ _ => (0 : Fin 2 × Fin 2))
      (fun _ => gcStepTwoA) (fun _ u b => u + b) M c d h h'
    change GCTwoInv γ (eIn c) (M + 1) (gcStepTwoA (gcStateTwoA eIn M c h.1) h.2)
      (gcStateTwoB M d h'.1 + h'.2) ((gcStepTwoChain γ eIn (M + 1)).branch c d h h')
    rw [gcStepTwoChain, e]
    exact gcTwoInv_round γ (eIn c) M _ _ _ (ih h.1 h'.1) h.2 h'.2

/-! ### The last round and Bob's correction -/

/-- Alice's last teleportation outcome in Step 2. -/
def gcLastOutTwo : ((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)) → Fin 2 × Fin 2
  | .inl o => o.1
  | .inr o => o.2

/-- `R_z(-(2^{M+1} - 1) γ) = ± R_z(γ)` when `2^{M+1} γ ∈ 2πℤ`. -/
theorem gcRz_doubling_dyadic {γ : ℝ} {M : ℕ} {p : ℤ}
    (hγ : (2 : ℝ) ^ (M + 1) * γ = 2 * Real.pi * p) :
    gcRz (-((2 : ℝ) ^ (M + 1) - 1) * γ) = ((-1 : ℂ) ^ (-p)) • gcRz γ := by
  rw [← gcRz_add_two_pi_mul]
  congr 1
  push_cast
  linear_combination -hγ

/-- **Failure of Step 2**: Alice has not halted before the last round and her known error
does not commute with `Z` (the rotation would go the wrong way). -/
def gcFailTwo : GCStateTwo → Prop
  | .pass e => e.1 ≠ 0
  | .held _ => False

instance : DecidablePred gcFailTwo := fun s => by
  cases s <;> unfold gcFailTwo <;> infer_instance

/-- `2^{M+1} γ ∈ 2πℤ`. -/
def GCDyadic (M : ℕ) (γ : ℝ) : Prop := ∃ p : ℤ, (2 : ℝ) ^ (M + 1) * γ = 2 * Real.pi * p

/-- **The last round of Step 2**, for every successful branch (and for all branches when
`γ ∈ 2^{-M} π ℤ`): the data at Bob is `σ_{a+v} R_z(γ) σ_{e_in}†`, `a` Alice's last outcome,
with `v₁` equal to the `X` part of Bob's accumulated error (or the branch vanishes). -/
theorem gcTwo_last_of_ok {γ : ℝ} {M : ℕ} (eIn : Fin 2 × Fin 2) (sa : GCStateTwo)
    (hok : GCDyadic M γ ∨ ¬ gcFailTwo sa) (sb : Fin 2 × Fin 2)
    (B : Matrix (Fin 2 × Fin 2) (Unit × Fin 2) ℂ) (hB : GCTwoInv γ eIn M sa sb B)
    (o : ((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2))) (b : Fin 2 × Fin 2) :
    ∃ (k : ℂ) (v : Fin 2 × Fin 2), (k = 0 ∨ v.1 = (sb + b).1) ∧
      (gcLastSend pauliBasis 0 gcModeTwo (gcOpTwo γ (M + 1))).branch sa sb o b * B =
        gcPassForm 0 k (pauliW (gcLastOutTwo o + v) * gcRz γ * (star (pauliW eIn) * gcG0)) := by
  set X := star (pauliW eIn) * gcG0
  have hN : pauliBasis.W b * ((gcOpTwo γ (M + 1) sb : unitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = pauliW b * gcRz (sgnZ sb * 2 ^ (M + 1 - 1) * γ) := rfl
  cases sa with
  | pass e =>
    obtain ⟨k, rfl⟩ := hB
    have hm : gcModeTwo (.pass e) = .pass (gcPauliU e) ∨
        gcModeTwo (.pass e) = .hold (gcPauliU e) := by
      by_cases he : e.1 = 0
      · exact Or.inr (gcModeTwo_hold_of_eq he)
      · exact Or.inl (gcModeTwo_pass_of_ne he)
    rcases o with ⟨a, t₀⟩ | ⟨y, a⟩
    · rw [gcLastSend_branch_pass _ _ _ _ hm, passShape_mul_passForm,
        show ((gcPauliU e : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = pauliW e
          from rfl, hN, show pauliBasis.W a = pauliW a from rfl]
      obtain ⟨c, hc⟩ := gcFrame_two a e b (e + sb) (sgnZ sb * 2 ^ (M + 1 - 1) * γ)
        (-((2 : ℝ) ^ M - 1) * γ) X
      rw [hc, gcTwo_angle, fin2_frame_index, gcPassForm_smul]
      by_cases he : e.1 = 0
      · simp only [he, ↓reduceIte]
        exact ⟨_, b + sb, Or.inr (by rw [add_comm]), rfl⟩
      · obtain ⟨p, hγ⟩ := hok.resolve_right (fun h => h he)
        simp only [he, ↓reduceIte, gcRz_doubling_dyadic hγ, Matrix.smul_mul, Matrix.mul_smul,
          gcPassForm_smul]
        exact ⟨_, b + sb, Or.inr (by rw [add_comm]), rfl⟩
    · refine ⟨0, 0, Or.inl rfl, ?_⟩
      rw [gcLastSend_branch_eq_zero _ _ _ _ _ _ _ _ (by rcases hm with hm | hm <;> rw [hm] <;> rfl),
        Matrix.zero_mul, gcPassForm_zero]
  | held x =>
    obtain ⟨k, u, hu, rfl⟩ := hB
    have hm : gcModeTwo (.held x) = .idle fun y => gcPauliU (y + x, 0) := rfl
    rcases o with ⟨a, t₀⟩ | ⟨y, a⟩
    · refine ⟨0, 0, Or.inl rfl, ?_⟩
      rw [gcLastSend_branch_eq_zero _ _ _ _ _ _ _ _ (by rw [hm]; rfl), Matrix.zero_mul,
        gcPassForm_zero]
    · rw [gcLastSend_branch_idle _ _ _ _ hm, idleSendShape_mul_holdForm, hN,
        show pauliBasis.W a = pauliW a from rfl,
        show ((gcPauliU (y + x, 0) : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          pauliW (y + x, 0) from rfl]
      obtain ⟨c₁, h₁⟩ := pauliW_mul_canon (y + x, 0) u γ X
      obtain ⟨c₂, h₂⟩ := pauliW_mul_canon a ((y + x, 0) + u) γ X
      rw [Matrix.mul_assoc, h₁, Matrix.mul_smul, h₂, smul_smul, gcPassForm_smul]
      refine ⟨_, (y + x, 0) + u, ?_, rfl⟩
      by_cases hy : y = x + b.1
      · rcases hu with hu | hu
        · left; rw [hu]; ring
        · right
          simp only [Prod.fst_add, hu, hy]
          have key : ∀ p q r : Fin 2, r + p + r + q = q + p := by decide
          exact key _ _ _
      · left
        rw [pauliW_mul_gcRz_apply_eq_zero b _ hy]
        ring


/-- **The last round of Step 2.** For `γ ∈ 2^{-M} π ℤ` (that is, `2^{M+1} γ ∈ 2πℤ`), every
branch leaves the data at Bob as `σ_{a+v} R_z(γ) σ_{e_in}†`, `a` Alice's last outcome,
with `v₁` equal to the `X` part of Bob's accumulated error (or the branch vanishes). -/
theorem gcTwo_last {γ : ℝ} {M : ℕ} {p : ℤ} (hγ : (2 : ℝ) ^ (M + 1) * γ = 2 * Real.pi * p)
    (eIn : Fin 2 × Fin 2) (sa : GCStateTwo) (sb : Fin 2 × Fin 2)
    (B : Matrix (Fin 2 × Fin 2) (Unit × Fin 2) ℂ) (hB : GCTwoInv γ eIn M sa sb B)
    (o : ((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2))) (b : Fin 2 × Fin 2) :
    ∃ (k : ℂ) (v : Fin 2 × Fin 2), (k = 0 ∨ v.1 = (sb + b).1) ∧
      (gcLastSend pauliBasis 0 gcModeTwo (gcOpTwo γ (M + 1))).branch sa sb o b * B =
        gcPassForm 0 k (pauliW (gcLastOutTwo o + v) * gcRz γ * (star (pauliW eIn) * gcG0)) :=
  gcTwo_last_of_ok eIn sa (Or.inl ⟨p, hγ⟩) sb B hB o b

/-- `⟨t|`. -/
def gcBra (t : Fin 2) : Matrix Unit (Fin 2) ℂ := of fun _ j => if j = t then 1 else 0

theorem gcBra_normalized : ∑ t, (gcBra t)ᴴ * gcBra t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gcBra, Matrix.mul_apply]

/-- Alice discards the dummy (measures it); Bob applies `σ_{corr}†`. -/
noncomputable def gcFinalTwo {cA cB : Type} (corr : cB → Fin 2 × Fin 2) :
    LabStage cA cB (Fin 2) (Fin 2) Unit (Fin 2) Unit Unit (Fin 2) Unit :=
  LabStage.noResource (fun _ t => gcBra t) (fun d _ => star (pauliW (corr d)))
    (fun _ => gcBra_normalized)
    (fun d => by
      rw [Fintype.sum_unique, ← star_eq_conjTranspose, star_star]
      exact mem_unitaryGroup_iff.mp (pauliW_mem_unitaryGroup _))

theorem gcFinalTwo_mul_passForm {cA cB I : Type} (corr : cB → Fin 2 × Fin 2) (c : cA) (d : cB)
    (t : Fin 2) (y : Unit) (k : ℂ) (G : Matrix (Fin 2) I ℂ) :
    (gcFinalTwo corr).branch c d t y * gcPassForm 0 k G =
      of fun x i => k * (if t = 0 then 1 else 0) * (star (pauliW (corr d)) * G) x.2 i := by
  ext ⟨u, k'⟩ i
  simp only [gcFinalTwo, LabStage.branch_noResource, Matrix.mul_apply, Fintype.sum_prod_type,
    kronecker_apply, gcBra, gcPassForm, of_apply]
  rw [Finset.sum_eq_single t (fun x _ hx => by simp [hx]) (by simp)]
  by_cases ht : t = 0
  · subst ht
    simp only [ite_true, one_mul, mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [ht]

/-- **Step 2 of protocol U2** with `N = M + 1` rounds: the dummy preparation, `M` middle
rounds, the last round and Bob's correction. -/
noncomputable def gcStepTwo {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ) :=
  ((gcStepTwoChain (cB := cB) γ eIn M).andThen
    ((gcLastSend pauliBasis 0 gcModeTwo (gcOpTwo γ (M + 1))).comap
      (fun p => gcStateTwoA eIn M p.1 p.2) (fun q => gcStateTwoB M q.1 q.2))).andThen
    (gcFinalTwo fun q => gcStateTwoB M q.1 q.2.1 + q.2.2)

theorem mul_gcG0_apply {I : Type} (N : Matrix I (Fin 2) ℂ) (i : I) (q : Unit × Fin 2) :
    (N * gcG0) i q = N i q.2 := by
  simp [Matrix.mul_apply, gcG0]

/-- **[GC, Step 2g]**: every successful branch of Step 2 (Alice halted, or the last rotation
went the right way), and every branch if `2^N γ ∈ 2πℤ` (`N = M + 1` rounds), is
`k (I ⊗ σ_a Z^ν R_z(γ) σ_{e_in}†)`, where `a` is Alice's last teleportation outcome (known to
Alice) and `ν` depends on both records. -/
theorem gcStepTwo_branch_of_ok {cA cB : Type} {γ : ℝ} {M : ℕ} (eIn : cA → Fin 2 × Fin 2)
    (c : cA) (d : cB)
    (h : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2)
    (h' : (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit)
    (hok : GCDyadic M γ ∨ ¬ gcFailTwo (gcStateTwoA eIn M c h.1.1)) :
    ∃ (k : ℂ) (ν : Fin 2), (gcStepTwo γ eIn M).branch c d h h' = of fun x y =>
      k * (pauliW (gcLastOutTwo h.1.2) * pauliW (0, ν) * gcRz γ * star (pauliW (eIn c)))
        x.2 y.2 := by
  rw [gcStepTwo, LabStage.branch_andThen, LabStage.branch_andThen, LabStage.branch_comap]
  obtain ⟨k, v, hv, hlast⟩ := gcTwo_last_of_ok (eIn c) _ hok _ _
    (gcStepTwoChain_inv γ eIn M c d h.1.1 h'.1.1) h.1.2 h'.1.2
  rw [hlast]
  set sbb := gcStateTwoB M d h'.1.1 + h'.1.2
  set a := gcLastOutTwo h.1.2
  set X := star (pauliW (eIn c)) * gcG0
  obtain ⟨c₁, h₁⟩ := star_pauliW_mul_canon sbb (a + v) γ X
  rcases hv with hv | hv
  · refine ⟨0, 0, ?_⟩
    rw [hv, gcPassForm_zero, Matrix.mul_zero]
    ext; simp
  · refine ⟨k * (if h.2 = 0 then 1 else 0) * c₁, (sbb + v).2, ?_⟩
    have hidx : sbb + (a + v) = a + (0, (sbb + v).2) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]
        rw [hv]
        have key : ∀ p q : Fin 2, p + (q + p) = q + 0 := by decide
        exact key _ _
      · simp only [Prod.snd_add]
        abel
    have hP : pauliW a * pauliW (0, (sbb + v).2) = pauliW (a + (0, (sbb + v).2)) := by
      rw [pauliW_mul_pauliW]
      simp
    rw [gcFinalTwo_mul_passForm, show gcStateTwoB M d h'.1.1 + h'.1.2 = sbb from rfl, h₁, hidx,
      ← hP]
    ext x y
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, X]
    simp only [← Matrix.mul_assoc]
    rw [mul_gcG0_apply]
    ring

/-- **[GC, Step 2g] for dyadic angles.** If `2^N γ ∈ 2πℤ` (`N = M + 1` rounds), every
branch of Step 2 is `k (I ⊗ σ_a Z^ν R_z(γ) σ_{e_in}†)`, where `a` is Alice's last
teleportation outcome (known to Alice) and `ν` depends on both records. -/
theorem gcStepTwo_branch {cA cB : Type} {γ : ℝ} {M : ℕ} {p : ℤ}
    (hγ : (2 : ℝ) ^ (M + 1) * γ = 2 * Real.pi * p) (eIn : cA → Fin 2 × Fin 2) (c : cA) (d : cB)
    (h : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2)
    (h' : (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit) :
    ∃ (k : ℂ) (ν : Fin 2), (gcStepTwo γ eIn M).branch c d h h' = of fun x y =>
      k * (pauliW (gcLastOutTwo h.1.2) * pauliW (0, ν) * gcRz γ * star (pauliW (eIn c)))
        x.2 y.2 :=
  gcStepTwo_branch_of_ok eIn c d h h' (Or.inl ⟨p, hγ⟩)

end NLQC.Papers.GonzalesChitambar
