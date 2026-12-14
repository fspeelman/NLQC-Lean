module

public import NLQC.Core.CDQS.ClassicalCDS
public import NLQC.Math.NondetClasses

@[expose] public section

/-!
# Perfectly correct CDS and `0`-rectangle covers
-/

namespace NLQC.Core

open Finset NLQC.Math

namespace CDS

variable {X Y : Type}

/-- **Perfect correctness separates the supports**: on a `1`-input no message pair has positive
probability for both secrets. -/
theorem transcript_disjoint_of_correct {C : CDS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.Correct f 0) {x : X} {y : Y} (hf : f x y = true) (p : C.MA × C.MB) :
    C.transcript x y 0 p = 0 ∨ C.transcript x y 1 p = 0 := by
  obtain ⟨dec, hdec⟩ := hc x y hf
  have hzero : ∀ s, ∀ q, dec q ≠ s → C.transcript x y s q = 0 := by
    intro s
    have hs := hdec s
    have hsplit : ∀ q, C.transcript x y s q = (if dec q = s then C.transcript x y s q else 0) +
        (if dec q = s then 0 else C.transcript x y s q) := fun q => by
      by_cases h : dec q = s <;> simp [h]
    have hsum := C.sum_transcript x y s
    rw [Finset.sum_congr rfl fun q _ => hsplit q, Finset.sum_add_distrib] at hsum
    have hrest : ∑ q, (if dec q = s then 0 else C.transcript x y s q) = 0 := by
      have hnn : 0 ≤ ∑ q, (if dec q = s then 0 else C.transcript x y s q) :=
        Finset.sum_nonneg fun q _ => by
          by_cases h : dec q = s <;> simp [h, C.transcript_nonneg]
      unfold successProb at hs
      linarith
    intro q hq
    have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => by
      by_cases h : dec q = s <;> simp [h, C.transcript_nonneg]).mp hrest q (Finset.mem_univ _)
    simpa [hq] using this
  by_cases h : dec p = 0
  · right
    exact hzero 1 p (by rw [h]; decide)
  · left
    exact hzero 0 p h

/-- **Privacy `δ < 1` forces a common message pair** on a `0`-input. -/
theorem exists_common_of_private {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (hp : C.Private f δ) (hδ : δ < 1) {x : X} {y : Y} (hf : f x y = false) :
    ∃ p, 0 < C.transcript x y 0 p ∧ 0 < C.transcript x y 1 p := by
  obtain ⟨sim, _, _, hs⟩ := hp x y hf
  by_contra hcon
  push Not at hcon
  have hdis : ∀ p, |C.transcript x y 0 p - C.transcript x y 1 p| =
      C.transcript x y 0 p + C.transcript x y 1 p := by
    intro p
    have h0 := C.transcript_nonneg x y 0 p
    have h1 := C.transcript_nonneg x y 1 p
    rcases h0.eq_or_lt with e | e
    · rw [← e, zero_sub, abs_neg, abs_of_nonneg h1, zero_add]
    · have := hcon p e
      have e1 : C.transcript x y 1 p = 0 := le_antisymm this h1
      rw [e1, sub_zero, add_zero, abs_of_nonneg h0]
  have htri : ∀ p, |C.transcript x y 0 p - C.transcript x y 1 p| ≤
      |C.transcript x y 0 p - sim p| + |C.transcript x y 1 p - sim p| := fun p => by
    calc |C.transcript x y 0 p - C.transcript x y 1 p|
        = |(C.transcript x y 0 p - sim p) - (C.transcript x y 1 p - sim p)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => htri p
  rw [Finset.sum_congr rfl fun p _ => hdis p, Finset.sum_add_distrib, Finset.sum_add_distrib,
    C.sum_transcript, C.sum_transcript] at hsum
  linarith [hs 0, hs 1]

/-- A positive transcript entry comes from a positive term. -/
theorem exists_pos_term {C : CDS X Y (Fin 2)} {x : X} {y : Y} {s : Fin 2} {p : C.MA × C.MB}
    (h : 0 < C.transcript x y s p) :
    ∃ r, 0 < C.shared r ∧ 0 < C.encA x s r p.1 ∧ 0 < C.encB y r p.2 := by
  by_contra hcon
  push Not at hcon
  have : C.transcript x y s p ≤ 0 := Finset.sum_nonpos fun r _ => by
    have h0 := C.shared_nonneg r
    have h1 := C.encA_nonneg x s r p.1
    have h2 := C.encB_nonneg y r p.2
    rcases h0.eq_or_lt with e | e
    · rw [← e]; simp
    rcases h1.eq_or_lt with e' | e'
    · rw [← e']; simp
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg e.le e'.le) (hcon r e e')
  linarith

/-- A positive term gives a positive transcript entry. -/
theorem transcript_pos_of_term {C : CDS X Y (Fin 2)} {x : X} {y : Y} {s : Fin 2} {a : C.MA}
    {b : C.MB} {r : C.R} (h0 : 0 < C.shared r) (h1 : 0 < C.encA x s r a)
    (h2 : 0 < C.encB y r b) : 0 < C.transcript x y s (a, b) := by
  have hle : C.shared r * C.encA x s r a * C.encB y r b ≤ C.transcript x y s (a, b) :=
    Finset.single_le_sum (f := fun r => C.shared r * C.encA x s r a * C.encB y r b)
      (fun r _ => mul_nonneg (mul_nonneg (C.shared_nonneg r) (C.encA_nonneg _ _ _ _))
        (C.encB_nonneg _ _ _)) (Finset.mem_univ r)
  exact lt_of_lt_of_le (mul_pos (mul_pos h0 h1) h2) hle

/-- **`Cov⁰(f) ≤ |R|²`** for a perfectly correct, `δ`-private (`δ < 1`) one-bit CDS protocol. -/
theorem oneCover_not_le_card_sq {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (hc : C.Correct f 0) (hp : C.Private f δ) (hδ : δ < 1) :
    oneCover (fun x y => !f x y) ≤ Fintype.card C.R ^ 2 := by
  let A : C.R × C.R → Set X := fun rr => {x | ∃ a, 0 < C.shared rr.1 ∧ 0 < C.shared rr.2 ∧
    0 < C.encA x 0 rr.1 a ∧ 0 < C.encA x 1 rr.2 a}
  let B : C.R × C.R → Set Y := fun rr => {y | ∃ b, 0 < C.encB y rr.1 b ∧ 0 < C.encB y rr.2 b}
  have h := oneCover_le_card (f := fun x y => !f x y) A B ?_ ?_
  · rwa [Fintype.card_prod, ← sq] at h
  · rintro ⟨r, r'⟩ x ⟨a, hr, hr', ha0, ha1⟩ y ⟨b, hb0, hb1⟩
    cases hf : f x y
    · rfl
    · exfalso
      rcases transcript_disjoint_of_correct hc hf (a, b) with h0 | h1
      · exact (transcript_pos_of_term hr ha0 hb0).ne' h0
      · exact (transcript_pos_of_term hr' ha1 hb1).ne' h1
  · intro x y hf
    have hf' : f x y = false := by simpa using hf
    obtain ⟨p, h0, h1⟩ := exists_common_of_private hp hδ hf'
    obtain ⟨r, hr, ha, hb⟩ := exists_pos_term h0
    obtain ⟨r', hr', ha', hb'⟩ := exists_pos_term h1
    exact ⟨(r, r'), ⟨p.1, hr, hr', ha, ha'⟩, ⟨p.2, hb, hb'⟩⟩

/-- **`pcCDS(f) ≥ ½ coNP^cc(f) - 1`**: `N^cc(¬f) ≤ 2 log₂ |R| + 2`. -/
theorem ndetCC_not_le {C : CDS X Y (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (hc : C.Correct f 0) (hp : C.Private f δ) (hδ : δ < 1) :
    (ndetCC (fun x y => !f x y) : ℝ) ≤ 2 * Real.logb 2 (Fintype.card C.R) + 2 := by
  have h1 := oneCover_not_le_card_sq hc hp hδ
  have hR := C.card_R_pos
  have h2 : Nat.clog 2 (oneCover fun x y => !f x y) ≤ Nat.clog 2 (Fintype.card C.R ^ 2) :=
    Nat.clog_mono_right _ h1
  have h3 := clog_lt_logb_add_one 2 (show 1 ≤ Fintype.card C.R ^ 2 from Nat.one_le_pow _ _ hR)
  have h4 : Real.logb 2 ((Fintype.card C.R ^ 2 : ℕ) : ℝ) = 2 * Real.logb 2 (Fintype.card C.R) := by
    push_cast
    rw [Real.logb_pow]
    norm_num
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, h4] at h3
  have h5 : (Nat.clog 2 (oneCover fun x y => !f x y) : ℝ) ≤
      Nat.clog 2 (Fintype.card C.R ^ 2) := by exact_mod_cast h2
  unfold ndetCC
  push_cast
  linarith

end CDS

/-- **`pCDS`**: the families with perfectly correct and perfectly private one-bit CDS
protocols of polylogarithmic randomness `log₂ |R|`. -/
def InPCDS (F : BitFamily) : Prop :=
  ∃ C : (n : ℕ) → CDS (Fin n → Bool) (Fin n → Bool) (Fin 2),
    (∀ n, (C n).Correct (F n) 0 ∧ (C n).Private (F n) 0) ∧
      IsPolylogBounded fun n => Real.logb 2 (Fintype.card (C n).R)

/-- **`pCDS ⊆ coNP^cc`**. -/
theorem InPCDS.inCoNPcc {F : BitFamily} (h : InPCDS F) : InCoNPcc F := by
  obtain ⟨C, hC, hpoly⟩ := h
  exact hpoly.of_le_affine (a := 2) (b := 2) (by norm_num) fun n =>
    CDS.ndetCC_not_le (hC n).1 (hC n).2 (by norm_num)

end NLQC.Core
