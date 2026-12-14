module

public import NLQC.Core.Protocols.SixStateLevelTwo
public import NLQC.Core.Protocols.SixStateLevelOneGame
public import NLQC.Math.OperatorMomentPsd

@[expose] public section

/-!
# Level-two certificates bound the lossy six-state game
-/

namespace NLQC.Core.SixStateLevelTwo

open Matrix NLQC.Math NLQC.Math.KeyedSum NLQC NLQC.ClassicalCommunication
  NLQC.Core.ConstrainedGame NLQC.Core.LossMultiBasis NLQC.Core.DecoderScore NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-! ### Word operators -/

section Words

variable {H : Type} [Fintype H] [DecidableEq H] (P : Fin 3 → FinitePOVM H Answer)

/-- **The letter operator**: `2x + a ↦ P^x_a` (zero for codes `≥ 6`). -/
noncomputable def opL (l : ℕ) : Matrix H H ℂ :=
  if h : l < 6 then (P ⟨l / 2, by omega⟩).effect (some ⟨l % 2, by omega⟩) else 0

/-- **The word operator**: the product of the letter operators, left to right. -/
noncomputable def wop : List ℕ → Matrix H H ℂ
  | [] => 1
  | l :: w => opL P l * wop w

theorem wop_append (u v : List ℕ) : wop P (u ++ v) = wop P u * wop P v := by
  induction u with
  | nil => simp [wop]
  | cons l u ih => rw [List.cons_append, wop, wop, ih, Matrix.mul_assoc]

theorem opL_conjTranspose (l : ℕ) : (opL P l)ᴴ = opL P l := by
  unfold opL
  split_ifs
  · exact ((P _).positive _).isHermitian.eq
  · exact conjTranspose_zero

theorem wop_conjTranspose (w : List ℕ) : (wop P w)ᴴ = wop P w.reverse := by
  induction w with
  | nil => simp [wop]
  | cons l w ih =>
    rw [wop, conjTranspose_mul, ih, opL_conjTranspose, List.reverse_cons, wop_append]
    simp [wop]

theorem opL_mul_self (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) (l : ℕ) :
    opL P l * opL P l = opL P l := by
  unfold opL
  split_ifs
  · rw [hP _ _ _]
    simp
  · simp

theorem opL_mul_eq_zero (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) {l m : ℕ} (hlm : l ≠ m)
    (h : l / 2 = m / 2) : opL P l * opL P m = 0 := by
  unfold opL
  by_cases hl : l < 6
  · have hm : m < 6 := by omega
    simp only [hl, hm, dite_true]
    have hx : (⟨l / 2, by omega⟩ : Fin 3) = ⟨m / 2, by omega⟩ := Fin.ext h
    rw [hx, hP _ _ _]
    have : (some ⟨l % 2, by omega⟩ : Answer) ≠ some ⟨m % 2, by omega⟩ := by
      intro he
      simp only [Option.some.injEq, Fin.mk.injEq] at he
      omega
    simp [this]
  · simp [hl]

/-- **The normal form computes the word operator** (projective measurements). -/
theorem wop_rdW (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) :
    ∀ w : List ℕ, (∀ u, rdW w = some u → wop P w = wop P u) ∧ (rdW w = none → wop P w = 0)
  | [] => ⟨fun u h => by simp only [rdW, Option.some.injEq] at h; rw [← h], fun h => by
      simp [rdW] at h⟩
  | l :: w => by
    obtain ⟨ih1, ih2⟩ := wop_rdW hP w
    rcases hw : rdW w with _ | ⟨_ | ⟨m, u⟩⟩
    · have h0 := ih2 hw
      refine ⟨fun v h => by simp [rdW, hw] at h, fun _ => ?_⟩
      rw [wop, h0, Matrix.mul_zero]
    · have h1 := ih1 [] hw
      refine ⟨fun v h => ?_, fun h => by simp [rdW, hw] at h⟩
      simp only [rdW, hw, Option.some.injEq] at h
      rw [← h, wop, h1]
      simp [wop]
    · have h1 := ih1 (m :: u) hw
      by_cases hlm : l = m
      · subst hlm
        refine ⟨fun v h => ?_, fun h => by simp [rdW, hw] at h⟩
        simp only [rdW, hw, ite_true, Option.some.injEq] at h
        rw [← h, wop, h1, wop, ← Matrix.mul_assoc, opL_mul_self P hP]
      · by_cases hb : l / 2 = m / 2
        · refine ⟨fun v h => by simp [rdW, hw, hlm, hb] at h, fun _ => ?_⟩
          rw [wop, h1, wop, ← Matrix.mul_assoc, opL_mul_eq_zero P hP hlm hb, Matrix.zero_mul]
        · refine ⟨fun v h => ?_, fun h => by simp [rdW, hw, hlm, hb] at h⟩
          simp only [rdW, hw, hlm, hb, ite_false, Option.some.injEq] at h
          rw [← h, wop, h1]
          rfl

theorem wop_rdW_some (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) {w u : List ℕ}
    (h : rdW w = some u) : wop P w = wop P u := (wop_rdW P hP w).1 u h

theorem wop_rdW_none (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) {w : List ℕ}
    (h : rdW w = none) : wop P w = 0 := (wop_rdW P hP w).2 h

end Words

/-! ### Codes -/

/-- The normal form keeps letters and does not lengthen words. -/
theorem rdW_sub : ∀ (w u : List ℕ), rdW w = some u → (∀ l ∈ u, l ∈ w) ∧ u.length ≤ w.length
  | [], u, h => by simp only [rdW, Option.some.injEq] at h; subst h; simp
  | l :: w, v, h => by
    rcases hw : rdW w with _ | ⟨_ | ⟨m, u⟩⟩
    · simp [rdW, hw] at h
    · simp only [rdW, hw, Option.some.injEq] at h
      subst h
      simp
    · obtain ⟨h1, h2⟩ := rdW_sub w (m :: u) hw
      by_cases hlm : l = m
      · subst hlm
        simp only [rdW, hw, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨fun x hx => List.mem_cons_of_mem _ (h1 x hx), ?_⟩
        simp only [List.length_cons] at h2 ⊢
        omega
      · by_cases hb : l / 2 = m / 2
        · simp [rdW, hw, hlm, hb] at h
        · simp only [rdW, hw, hlm, hb, ite_false, Option.some.injEq] at h
          subst h
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (h1 x hx)
          · simp only [List.length_cons] at h2 ⊢
            omega

theorem decW_encW : ∀ (w : List ℕ) (k : ℕ), (∀ l ∈ w, l < 6) → w.length ≤ k →
    decW k (encW w) = w
  | [], k, _, _ => by cases k <;> simp [decW, encW]
  | l :: w, k, hl, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have h6 : l < 6 := hl l List.mem_cons_self
    have hw := decW_encW w k (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by simpa using hk)
    have e1 : (l + 1 + 7 * encW w) % 7 - 1 = l := by omega
    have e2 : (l + 1 + 7 * encW w) / 7 = encW w := by omega
    simp only [encW, decW, show l + 1 + 7 * encW w ≠ 0 by omega, ite_false, e1, e2, hw]

theorem piL_lt {l : ℕ} (h : l < 6) : piL l < 6 := by
  unfold piL
  split_ifs <;> omega

/-! ### Entries as operators -/

section Ents

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)

/-- The block of an entry. -/
noncomputable def blkE (e : Ent) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(e.re00 : ℂ) + e.im00 * Complex.I, (e.re01 : ℂ) + e.im01 * Complex.I;
    (e.re10 : ℂ) + e.im10 * Complex.I, (e.re11 : ℂ) + e.im11 * Complex.I]

/-- A real integer block. -/
noncomputable def blkR (y00 y01 y10 y11 : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(y00 : ℂ), y01; y10, y11]

/-- The operator `A(α) ⊗ B(β)` of a word pair. -/
noncomputable def opW (α β : List ℕ) : Matrix (HA × HB) (HA × HB) ℂ := wop P α ⊗ₖ wop Q β

/-- **The operator of an entry**: `(A(α) ⊗ B(β)) ⊗ block`, `α`, `β` decoded from the code. -/
noncomputable def wt (e : Ent) : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ :=
  opW P Q (decW 8 (Nat.unpair e.code).1) (decW 8 (Nat.unpair e.code).2) ⊗ₖ blkE e

theorem blkE_add (e f : Ent) : blkE (e.add f) = blkE e + blkE f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blkE, Ent.add] <;> ring

theorem wt_add (e f : Ent) (h : e.code = f.code) : wt P Q (e.add f) = wt P Q e + wt P Q f := by
  rw [wt, wt, wt, blkE_add, kronecker_add, ← h]
  rfl

theorem blkE_of_nz (e : Ent) (h : e.nz = false) : blkE e = 0 := by
  simp only [Ent.nz, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blkE, h1, h2, h3, h4, h5, h6, h7, h8]

/-- **Equal normal forms give equal operators.** -/
theorem sum_wt_eq_of_nf_eq {l l' : List Ent} (h : nf l = nf l') :
    (l.map (wt P Q)).sum = (l'.map (wt P Q)).sum :=
  sum_map_eq_of_normal_eq (wt P Q) (fun a b hab => wt_add P Q a b (by simpa using hab))
    (fun a ha => by rw [wt, blkE_of_nz a ha, kronecker_zero]) h

/-- **The normal form is the same operator.** -/
theorem sum_wt_nf (l : List Ent) : ((nf l).map (wt P Q)).sum = (l.map (wt P Q)).sum :=
  sum_map_normal (wt P Q) (fun a b hab => wt_add P Q a b (by simpa using hab))
    (fun a ha => by rw [wt, blkE_of_nz a ha, kronecker_zero]) l

/-- A list with a given normal form has its operator. -/
theorem sum_wt_of_nf_eq {l g : List Ent} (h : nf l = g) :
    (l.map (wt P Q)).sum = (g.map (wt P Q)).sum := by
  rw [← sum_wt_nf P Q l, h]

/-- The phase of `mkEnt`. -/
noncomputable def phs : ℕ → ℂ
  | 0 => 1
  | 1 => Complex.I
  | _ => -Complex.I

/-- A word of length at most two in the letters `< 6`. -/
def Good (w : List ℕ) : Prop := w.length ≤ 2 ∧ ∀ l ∈ w, l < 6

theorem good_map_piL {w : List ℕ} (h : Good w) : Good (w.map piL) :=
  ⟨by simpa using h.1, fun l hl => by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact piL_lt (h.2 l' hl')⟩

theorem decW_of_rdW {a a' u : List ℕ} (ha : Good a) (ha' : Good a')
    (h : rdW (a.reverse ++ a') = some u) : decW 8 (encW u) = u := by
  obtain ⟨h1, h2⟩ := rdW_sub _ _ h
  refine decW_encW u 8 (fun l hl => ?_) ?_
  · rcases List.mem_append.mp (h1 l hl) with hl | hl
    · exact ha.2 l (List.mem_reverse.mp hl)
    · exact ha'.2 l hl
  · simp only [List.length_append, List.length_reverse] at h2
    have := ha.1
    have := ha'.1
    omega

variable (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x))
  (hQ : ∀ x, SixStateLevelOne.IsProjPOVM (Q x))
include hP hQ

theorem sum_wt_mkEnt {a a' b b' : List ℕ} (ha : Good a) (ha' : Good a') (hb : Good b)
    (hb' : Good b') (ph : ℕ) (y00 y01 y10 y11 : ℤ) :
    ((mkEnt (keyOf a a' b b') ph y00 y01 y10 y11).map (wt P Q)).sum =
      (((wop P a)ᴴ * wop P a') ⊗ₖ ((wop Q b)ᴴ * wop Q b')) ⊗ₖ (phs ph • blkR y00 y01 y10 y11) := by
  rw [wop_conjTranspose, wop_conjTranspose, ← wop_append, ← wop_append]
  unfold keyOf
  rcases hα : rdW (a.reverse ++ a') with _ | α
  · simp [mkEnt, wop_rdW_none P hP hα]
  rcases hβ : rdW (b.reverse ++ b') with _ | β
  · simp [mkEnt, wop_rdW_none Q hQ hβ]
  have eα := decW_of_rdW ha ha' hα
  have eβ := decW_of_rdW hb hb' hβ
  rw [wop_rdW_some P hP hα, wop_rdW_some Q hQ hβ]
  rcases ph with _ | _ | ph <;>
    simp only [mkEnt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wt,
      Nat.unpair_pair, eα, eβ, opW] <;>
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [blkE, blkR, phs, mul_comm]

/-- The operator `L = A(a) B(b) + i A(π a) B(π b)`. -/
noncomputable def Lw (a b : List ℕ) : Matrix (HA × HB) (HA × HB) ℂ :=
  opW P Q a b + Complex.I • opW P Q (a.map piL) (b.map piL)

omit hP hQ in
theorem opW_conj_mul (a b a' b' : List ℕ) :
    (opW P Q a b)ᴴ * opW P Q a' b' = ((wop P a)ᴴ * wop P a') ⊗ₖ ((wop Q b)ᴴ * wop Q b') := by
  rw [opW, opW, conjTranspose_kronecker, mul_kronecker_mul]

/-- **The entries of a word pair are `L_s† L_t ⊗ y`.** -/
theorem sum_wt_pairEnts {a b a' b' : List ℕ} (ha : Good a) (hb : Good b) (ha' : Good a')
    (hb' : Good b') (y00 y01 y10 y11 : ℤ) :
    ((pairEnts a b a' b' y00 y01 y10 y11).map (wt P Q)).sum =
      ((Lw P Q a b)ᴴ * Lw P Q a' b') ⊗ₖ blkR y00 y01 y10 y11 := by
  have pa := good_map_piL ha
  have pb := good_map_piL hb
  have pa' := good_map_piL ha'
  have pb' := good_map_piL hb'
  simp only [pairEnts, List.map_append, List.sum_append, sum_wt_mkEnt P Q hP hQ ha ha' hb hb',
    sum_wt_mkEnt P Q hP hQ pa pa' pb pb', sum_wt_mkEnt P Q hP hQ ha pa' hb pb',
    sum_wt_mkEnt P Q hP hQ pa ha' pb hb']
  simp only [Lw, conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, opW_conj_mul, phs,
    add_kronecker, smul_kronecker, kronecker_smul, one_smul]
  match_scalars <;> simp

/-- **The entries of a row pair.** -/
theorem sum_wt_rowEnts {a b : List ℕ} (ha : Good a) (hb : Good b) :
    ∀ (as' bs' : List (List ℕ)) (r0 r1 : List ℤ), bs'.length = as'.length →
      r0.length = 2 * as'.length → r1.length = 2 * as'.length → (∀ w ∈ as', Good w) →
      (∀ w ∈ bs', Good w) →
      ((rowEnts a b as' bs' r0 r1).map (wt P Q)).sum =
        ∑ t ∈ Finset.range as'.length, ((Lw P Q a b)ᴴ * Lw P Q (as'.getD t []) (bs'.getD t [])) ⊗ₖ
          blkR (r0.getD (2 * t) 0) (r0.getD (2 * t + 1) 0) (r1.getD (2 * t) 0)
            (r1.getD (2 * t + 1) 0)
  | [], bs', r0, r1, _, _, _, _, _ => by
    rw [show rowEnts a b [] bs' r0 r1 = [] from rfl]
    simp
  | a' :: as', [], _, _, hl, _, _, _, _ => by simp at hl
  | a' :: as', b' :: bs', r0, r1, hl, h0, h1, hA, hB => by
    obtain ⟨y00, y01, r0, rfl⟩ : ∃ y00 y01 r0', r0 = y00 :: y01 :: r0' := by
      match r0, h0 with
      | y00 :: y01 :: r0', _ => exact ⟨y00, y01, r0', rfl⟩
    obtain ⟨y10, y11, r1, rfl⟩ : ∃ y10 y11 r1', r1 = y10 :: y11 :: r1' := by
      match r1, h1 with
      | y10 :: y11 :: r1', _ => exact ⟨y10, y11, r1', rfl⟩
    rw [rowEnts, List.map_append, List.sum_append,
      sum_wt_pairEnts P Q hP hQ ha hb (hA a' List.mem_cons_self) (hB b' List.mem_cons_self),
      sum_wt_rowEnts ha hb as' bs' r0 r1 (by simpa using hl) (by simp at h0; omega)
        (by simp at h1; omega) (fun w hw => hA w (List.mem_cons_of_mem _ hw))
        (fun w hw => hB w (List.mem_cons_of_mem _ hw)),
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, mul_zero, zero_add, List.getD_cons_succ,
      show ∀ t, 2 * (t + 1) = 2 * t + 1 + 1 from fun t => by ring]
    rw [add_comm]

/-- **The entries of the row pairs** (all of `[s₀, s₀ + |as|)` inside `[lo, hi)`). -/
theorem sum_wt_allEnts {lo hi : ℕ} {WA WB : List (List ℕ)} (hWA : ∀ w ∈ WA, Good w)
    (hWB : ∀ w ∈ WB, Good w) (hl : WB.length = WA.length) :
    ∀ (s₀ : ℕ) (as bs : List (List ℕ)) (rs : List (List ℤ)), bs.length = as.length →
      rs.length = 2 * as.length → (∀ r ∈ rs, r.length = 2 * WA.length) →
      (∀ w ∈ as, Good w) → (∀ w ∈ bs, Good w) → lo ≤ s₀ → s₀ + as.length ≤ hi →
      ((allEnts lo hi WA WB s₀ as bs rs).map (wt P Q)).sum =
        ∑ s ∈ Finset.range as.length, ∑ t ∈ Finset.range WA.length,
          ((Lw P Q (as.getD s []) (bs.getD s []))ᴴ * Lw P Q (WA.getD t []) (WB.getD t [])) ⊗ₖ
            blkR ((rs.getD (2 * s) []).getD (2 * t) 0) ((rs.getD (2 * s) []).getD (2 * t + 1) 0)
              ((rs.getD (2 * s + 1) []).getD (2 * t) 0)
              ((rs.getD (2 * s + 1) []).getD (2 * t + 1) 0)
  | s₀, [], bs, rs, _, _, _, _, _, _, _ => by
    rw [show allEnts lo hi WA WB s₀ [] bs rs = [] from rfl]
    simp
  | _, _ :: _, [], _, hl', _, _, _, _, _, _ => by simp at hl'
  | s₀, a :: as, b :: bs, rs, hl', hr, hrow, hA, hB, h1, h2 => by
    obtain ⟨r0, r1, rs, rfl⟩ : ∃ r0 r1 rs', rs = r0 :: r1 :: rs' := by
      match rs, hr with
      | r0 :: r1 :: rs', _ => exact ⟨r0, r1, rs', rfl⟩
    have hc : lo ≤ s₀ ∧ s₀ < hi := by simp at h2; omega
    rw [allEnts]
    simp only [hc.1, hc.2, and_self, ↓reduceIte]
    rw [List.map_append, List.sum_append,
      sum_wt_rowEnts P Q hP hQ (hA a List.mem_cons_self) (hB b List.mem_cons_self) WA WB r0 r1 hl
        (hrow r0 (by simp)) (hrow r1 (by simp)) hWA hWB,
      sum_wt_allEnts hWA hWB hl (s₀ + 1) as bs rs (by simpa using hl') (by simp at hr; omega)
        (fun r hr' => hrow r (by simp [hr'])) (fun w hw => hA w (List.mem_cons_of_mem _ hw))
        (fun w hw => hB w (List.mem_cons_of_mem _ hw)) (by omega) (by simp at h2; omega),
      List.length_cons, Finset.sum_range_succ' _ as.length]
    simp only [List.getD_cons_zero, mul_zero, zero_add, List.getD_cons_succ,
      show ∀ t, 2 * (t + 1) = 2 * t + 1 + 1 from fun t => by ring]
    rw [add_comm]

end Ents

/-- **Splitting the row-pair range.** -/
theorem sum_allEnts_split {M : Type*} [AddCommMonoid M] (f : Ent → M) {lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (WA WB : List (List ℕ)) :
    ∀ (s₀ : ℕ) (as bs : List (List ℕ)) (rs : List (List ℤ)),
      ((allEnts lo mid WA WB s₀ as bs rs).map f).sum +
        ((allEnts mid hi WA WB s₀ as bs rs).map f).sum =
        ((allEnts lo hi WA WB s₀ as bs rs).map f).sum
  | s₀, a :: as, b :: bs, r0 :: r1 :: rs => by
    have ih := sum_allEnts_split f h1 h2 WA WB (s₀ + 1) as bs rs
    simp only [allEnts, List.map_append, List.sum_append, ← ih]
    split_ifs <;> (try simp) <;> first | omega | abel
  | _, [], _, _ => by simp [allEnts]
  | _, _ :: _, [], _ => by simp [allEnts]
  | _, _ :: _, _ :: _, [] => by simp [allEnts]
  | _, _ :: _, _ :: _, [_] => by simp [allEnts]

/-! ### The target -/

section Target

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)

theorem opL_two_mul (x : Fin 3) : opL P (2 * x) = (P x).effect (some 0) := by
  fin_cases x <;> rfl

theorem opL_two_mul_add_one (x : Fin 3) : opL P (2 * x + 1) = (P x).effect (some 1) := by
  fin_cases x <;> rfl

omit [DecidableEq HA] [DecidableEq HB] in
theorem sub_kron {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext
  simp [sub_mul]

omit [DecidableEq HA] [DecidableEq HB] in
theorem kron_sub {α β γ δ : Type*} (A : Matrix α β ℂ) (B C : Matrix γ δ ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext
  simp [mul_sub]

omit [DecidableEq HA] [DecidableEq HB] in
theorem neg_kron {α β γ δ : Type*} (A : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (-A) ⊗ₖ C = -(A ⊗ₖ C) := by
  ext
  simp

omit [DecidableEq HA] [DecidableEq HB] in
theorem kron_neg {α β γ δ : Type*} (A : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    A ⊗ₖ (-C) = -(A ⊗ₖ C) := by
  ext
  simp

theorem abEnt_code (lam half : ℤ) (x a b : ℕ) :
    (abEnt lam half x a b).code = Nat.pair (encW [2 * x + a]) (encW [2 * x + b]) := rfl

theorem decW_one {l : ℕ} (h : l < 6) : decW 8 (encW [l]) = [l] :=
  decW_encW [l] 8 (by simpa using h) (by simp)

theorem blkE_lam (c : ℕ) (lam : ℤ) : blkE ⟨c, lam, 0, 0, lam, 0, 0, 0, 0⟩ = (lam : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blkE]

theorem blkE_abEnt (lam half : ℤ) (x : Fin 3) (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    blkE (abEnt lam half x a b) = -((lam : ℂ) • 1) -
      (if a = b then ((2 * half : ℤ) : ℂ) else 0) • sixState x ⟨a, ha⟩ := by
  ext i j
  fin_cases x <;> interval_cases a <;> interval_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [blkE, abEnt, v2r, v2i, SixStateLevelOne.sixState_apply, SixStateLevelOne.v2r,
      SixStateLevelOne.v2i] <;> ring

theorem effect_none_eq (R : FinitePOVM HA Answer) :
    R.effect none = 1 - R.effect (some 0) - R.effect (some 1) := by
  have h := R.normalized
  rw [Fintype.sum_option, Fin.sum_univ_two] at h
  rw [← h]
  abel

/-- **The entries of basis `x`**: `lam · 1 - 2 half Correct_x - lam ⊥⊥_x`. -/
theorem sum_wt_basisEnts (lam half : ℤ) (x : Fin 3) :
    ((basisEnts lam half x).map (wt P Q)).sum =
      (lam : ℂ) • ((1 ⊗ₖ 1) ⊗ₖ 1) - ((2 * half : ℤ) : ℂ) • corrOp (sixState x) (P x) (Q x) -
        (lam : ℂ) • bothOp (P x) (Q x) := by
  have d0 := decW_one (l := 2 * x) (by omega)
  have d1 := decW_one (l := 2 * x + 1) (by omega)
  have z : decW 8 0 = [] := rfl
  simp only [basisEnts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wt,
    Nat.unpair_pair, opW, d0, d1, z, blkE_lam, blkE_abEnt lam half x 0 0 (by omega) (by omega),
    blkE_abEnt lam half x 0 1 (by omega) (by omega), blkE_abEnt lam half x 1 0 (by omega)
      (by omega), blkE_abEnt lam half x 1 1 (by omega) (by omega), add_zero, wop, mul_one,
    opL_two_mul, opL_two_mul_add_one]
  simp only [corrOp, bothOp, effect_none_eq, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one,
    ite_true, show (0 : ℕ) ≠ 1 from by decide, show (1 : ℕ) ≠ 0 from by decide, ite_false,
    zero_smul, sub_zero, kron_sub, sub_kron, kronecker_smul, kron_neg]
  simp only [abEnt_code, add_zero, Nat.unpair_pair, d0, d1, wop, mul_one, opL_two_mul,
    opL_two_mul_add_one]
  module

/-- **The scaled target**: `kap · 1 - 2 half Σ_x Correct_x - lam Σ_x ⊥⊥_x`. -/
theorem sum_wt_tgtEnts (kap lam half : ℤ) :
    ((tgtEnts kap lam half).map (wt P Q)).sum =
      (kap : ℂ) • 1 - ((2 * half : ℤ) : ℂ) • ∑ x, corrOp (sixState x) (P x) (Q x) -
        (lam : ℂ) • ∑ x, bothOp (P x) (Q x) := by
  have h0 := sum_wt_basisEnts P Q lam half 0
  have h1 := sum_wt_basisEnts P Q lam half 1
  have h2 := sum_wt_basisEnts P Q lam half 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have z : decW 8 0 = [] := rfl
  rw [tgtEnts, List.map_cons, List.sum_cons, List.map_append, List.map_append, List.sum_append,
    List.sum_append, h0, h1, h2]
  simp only [wt, Nat.unpair_pair, z, opW, wop, blkE_lam, Fin.sum_univ_three, kronecker_smul,
    one_kronecker_one]
  push_cast
  module

end Target

/-! ### Certificates -/

section Cert

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)

/-- The matrix `N` of a certificate on (word, referee qubit). -/
noncomputable def Cert.Nc (C : Cert) : Matrix (Fin C.m × Fin 2) (Fin C.m × Fin 2) ℂ :=
  fun p q => (PsdCert.ofRows C.rowsZ (2 * p.1 + p.2) (2 * q.1 + q.2) : ℂ)

theorem Cert.Nc_posSemidef (C : Cert) (h : C.PsdOk) : C.Nc.PosSemidef := by
  have h0 := PsdCert.posSemidef_of_checkRows (𝕜 := ℂ) h
  have := h0.submatrix fun p : Fin C.m × Fin 2 =>
    (⟨2 * p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩ : Fin (2 * C.m))
  convert this using 1
  ext p q
  rfl

/-- The operator `L_s` of a certificate. -/
noncomputable def Cert.L (C : Cert) (s : Fin C.m) : Matrix (HA × HB) (HA × HB) ℂ :=
  Lw P Q (C.wa.getD s []) (C.wb.getD s [])

/-- **The certificate operator** `Σ_{s,t} L_s† L_t ⊗ N_{st}` is positive semidefinite. -/
theorem Cert.posSemidef_op (C : Cert) (h : C.PsdOk) :
    (∑ s, ∑ t, ((C.L P Q s)ᴴ * C.L P Q t) ⊗ₖ blockOf C.Nc s t).PosSemidef :=
  posSemidef_sum_conjTranspose_mul_kronecker (C.L P Q) (C.Nc_posSemidef h)

theorem Cert.rows_shape (C : Cert) (h : C.PsdOk) :
    C.rowsZ.length = 2 * C.m ∧ ∀ r ∈ C.rowsZ, r.length = 2 * C.m := by
  simp only [Cert.PsdOk, PsdCert.checkRows, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

/-- **The entries of a certificate sum to its operator.** -/
theorem Cert.sum_wt_ents (C : Cert) (hw : C.WordsOk) (hpsd : C.PsdOk)
    (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) (hQ : ∀ x, SixStateLevelOne.IsProjPOVM (Q x)) :
    ((C.ents 0 C.m).map (wt P Q)).sum =
      ∑ s, ∑ t, ((C.L P Q s)ᴴ * C.L P Q t) ⊗ₖ blockOf C.Nc s t := by
  obtain ⟨hlb, hA, hB⟩ := hw
  obtain ⟨hr1, hr2⟩ := C.rows_shape hpsd
  rw [Cert.ents, sum_wt_allEnts P Q hP hQ hA hB hlb 0 C.wa C.wb C.rowsZ hlb hr1 hr2 hA hB le_rfl
    (by simp [Cert.m])]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOf, Cert.Nc, blkR, PsdCert.ofRows]

/-- Splitting the row-pair range of a certificate. -/
theorem Cert.sum_ents_split (C : Cert) {M : Type*} [AddCommMonoid M] (f : Ent → M)
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ((C.ents lo mid).map f).sum + ((C.ents mid hi).map f).sum = ((C.ents lo hi).map f).sum :=
  sum_allEnts_split f h1 h2 C.wa C.wb 0 C.wa C.wb C.rowsZ

/-- **The fiber identity** of a certificate: its entries and the target are the same operator
(for all measurements; checked through normal forms). -/
def Cert.FibOk (C : Cert) : Prop :=
  ∀ (HA HB : Type) [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
    (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer),
    ((C.ents 0 C.m).map (wt P Q)).sum = ((tgtEnts C.kap C.lam C.half).map (wt P Q)).sum

/-- **Soundness for projective measurements**:
`2 half Σ_x Pr_x[C] + lam Σ_x Pr_x[⊥, ⊥] ≤ kap`. -/
theorem Cert.sum_corr_le_proj (C : Cert) (hw : C.WordsOk) (hpsd : C.PsdOk) (hfib : C.FibOk)
    (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) (hQ : ∀ x, SixStateLevelOne.IsProjPOVM (Q x))
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    ((2 * C.half : ℤ) : ℝ) * ∑ x, corr (sixState x) (P x) (Q x) ρ +
      (C.lam : ℝ) * ∑ x, lossBoth (P x) (Q x) ρ ≤ C.kap := by
  have hK := C.posSemidef_op P Q hpsd
  rw [← C.sum_wt_ents P Q hw hpsd hP hQ, hfib HA HB P Q, sum_wt_tgtEnts] at hK
  have h0 := cg_zero_le_trace_mul hK hρ
  have h1 := (Complex.nonneg_iff.mp h0).1
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Finset.sum_mul, trace_sub,
    trace_smul, trace_sum, hρ1, Complex.sub_re, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, mul_one] at h1
  simp only [corr, lossBoth, effectScore]
  push_cast at h1 ⊢
  linarith

end Cert

/-! ### All finite strategies -/

section General

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- **A checked level-two certificate bounds every strategy** (arbitrary finite POVMs):
`Σ_x Pr_x[Correct] + λ Σ_x Pr_x[⊥, ⊥] ≤ κ`, `κ = kap / (2 half)`, `λ = lam / (2 half)`. -/
theorem Cert.sum_corr_add_lam_both_le (C : Cert) (hh : 0 < C.half) (hw : C.WordsOk)
    (hpsd : C.PsdOk) (hfib : C.FibOk) (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ +
        (C.lam : ℝ) / (2 * C.half) * ∑ x, lossBoth (P x) (Q x) ρ ≤ (C.kap : ℝ) / (2 * C.half) := by
  obtain ⟨V, F, hV, hF0, hF1, hF2, hF3⟩ := Naimark.exists_projective_dilation
    (fun x => (P x).effect) (fun x => (P x).positive) (fun x => (P x).normalized)
  obtain ⟨W, F', hW, hF0', hF1', hF2', hF3'⟩ := Naimark.exists_projective_dilation
    (fun x => (Q x).effect) (fun x => (Q x).positive) (fun x => (Q x).normalized)
  let _ : DecidableEq (HA × Answer ⊕ HA × Answer) := fun a b => instDecidableEqSum a b
  let _ : DecidableEq (HB × Answer ⊕ HB × Answer) := fun a b => instDecidableEqSum a b
  let P' : Fin 3 → FinitePOVM (HA × Answer ⊕ HA × Answer) Answer := fun x =>
    ⟨F x, hF0 x, hF1 x⟩
  let Q' : Fin 3 → FinitePOVM (HB × Answer ⊕ HB × Answer) Answer := fun x =>
    ⟨F' x, hF0' x, hF1' x⟩
  let U := (V ⊗ₖ W) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU : Uᴴ * U = 1 := by
    simp only [U, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV, hW,
      Matrix.one_mul, one_kronecker_one]
  set ρ' := U * ρ * Uᴴ
  have hρ' : ρ'.PosSemidef := hρ.mul_mul_conjTranspose_same U
  have hρ1' : trace ρ' = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hρ1]
  have hcorr : ∀ x, corr (sixState x) (P' x) (Q' x) ρ' = corr (sixState x) (P x) (Q x) ρ := by
    intro x
    rw [corr, corr, SixStateLevelOne.effectScore_conj, corrOp, corrOp, Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [SixStateLevelOne.kron_conj]
    simp only [P', Q', hF3, hF3']
  have hboth : ∀ x, lossBoth (P' x) (Q' x) ρ' = lossBoth (P x) (Q x) ρ := by
    intro x
    rw [lossBoth, lossBoth, SixStateLevelOne.effectScore_conj, bothOp, bothOp,
      SixStateLevelOne.kron_conj]
    simp only [P', Q', hF3, hF3']
  have h := C.sum_corr_le_proj P' Q' hw hpsd hfib (fun x => hF2 x) (fun x => hF2' x) hρ' hρ1'
  simp only [hcorr, hboth] at h
  have hd : (0 : ℝ) < 2 * C.half := by positivity
  have e : (C.lam : ℝ) / (2 * C.half) * (∑ x, lossBoth (P x) (Q x) ρ) * (2 * C.half) =
      C.lam * ∑ x, lossBoth (P x) (Q x) ρ := by
    field_simp
  rw [le_div_iff₀ hd, add_mul, e]
  push_cast at h
  linarith

/-- **The game value** at response rate at most `η`: `value ≤ κ/3 - λ (1 - η)`. -/
theorem Cert.value_le_of_respAtMost (C : Cert) (hh : 0 < C.half) (hlam : 0 ≤ C.lam)
    (hw : C.WordsOk) (hpsd : C.PsdOk) (hfib : C.FibOk) (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤
      (C.kap : ℝ) / (2 * C.half) / 3 - (C.lam : ℝ) / (2 * C.half) * (1 - η) := by
  have h := C.sum_corr_add_lam_both_le hh hw hpsd hfib P Q hρ hρ1
  rw [RespAtMost, lossProb_moeStrategy] at hresp
  rw [value_moeStrategy]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hresp ⊢
  have hl : 0 ≤ (C.lam : ℝ) / (2 * C.half) := div_nonneg (by exact_mod_cast hlam) (by positivity)
  have := mul_le_mul_of_nonneg_left hresp hl
  linarith

end General

end NLQC.Core.SixStateLevelTwo
