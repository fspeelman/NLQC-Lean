module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Classical conditional disclosure of secrets (CDS)
-/

namespace NLQC.Core

open Finset

/-- **A classical CDS protocol** (`def:robust-cds`): shared randomness `π` on `R`, Alice's
stochastic encoder `P^x_{s,r}` on `M_A`, Bob's `Q^y_r` on `M_B`. -/
structure CDS (X Y S : Type) where
  /-- The shared random variable's range. -/
  R : Type
  /-- Alice's message alphabet. -/
  MA : Type
  /-- Bob's message alphabet. -/
  MB : Type
  [fR : Fintype R]
  [fMA : Fintype MA]
  [fMB : Fintype MB]
  [dR : DecidableEq R]
  [dMA : DecidableEq MA]
  [dMB : DecidableEq MB]
  /-- The law `π` of the shared randomness. -/
  shared : R → ℝ
  shared_nonneg : ∀ r, 0 ≤ shared r
  shared_sum : ∑ r, shared r = 1
  /-- Alice's encoder `P^x_{s,r}(a)`. -/
  encA : X → S → R → MA → ℝ
  encA_nonneg : ∀ x s r a, 0 ≤ encA x s r a
  encA_sum : ∀ x s r, ∑ a, encA x s r a = 1
  /-- Bob's encoder `Q^y_r(b)`. -/
  encB : Y → R → MB → ℝ
  encB_nonneg : ∀ y r b, 0 ≤ encB y r b
  encB_sum : ∀ y r, ∑ b, encB y r b = 1

attribute [instance] CDS.fR CDS.fMA CDS.fMB CDS.dR CDS.dMA CDS.dMB

namespace CDS

variable {X Y S : Type}

/-- The shared randomness has at least one value. -/
theorem card_R_pos (C : CDS X Y S) : 0 < Fintype.card C.R := by
  have : Nonempty C.R := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := C.shared_sum
    simp at this
  exact Fintype.card_pos

/-- **The transcript distribution** `T_s^{x,y}(a, b) = Σ_r π_r P^x_{s,r}(a) Q^y_r(b)`
(`eq:transcript_distribution`). -/
def transcript (C : CDS X Y S) (x : X) (y : Y) (s : S) (p : C.MA × C.MB) : ℝ :=
  ∑ r, C.shared r * C.encA x s r p.1 * C.encB y r p.2

theorem transcript_nonneg (C : CDS X Y S) (x : X) (y : Y) (s : S) (p : C.MA × C.MB) :
    0 ≤ C.transcript x y s p :=
  Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (C.shared_nonneg r) (C.encA_nonneg _ _ _ _))
    (C.encB_nonneg _ _ _)

theorem sum_transcript (C : CDS X Y S) (x : X) (y : Y) (s : S) :
    ∑ p, C.transcript x y s p = 1 := by
  simp only [transcript]
  rw [Finset.sum_comm, ← C.shared_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum, C.encB_sum, mul_one, C.encA_sum]

variable [DecidableEq S]

/-- The probability that the decoder `dec` outputs `s` on the transcript for the secret `s`. -/
def successProb (C : CDS X Y S) (x : X) (y : Y) (dec : C.MA × C.MB → S) (s : S) : ℝ :=
  ∑ p, if dec p = s then C.transcript x y s p else 0

/-- **`ε`-correct CDS**: on the `1`-inputs a decoder recovers every secret with probability
`≥ 1 - ε`. -/
def Correct (C : CDS X Y S) (f : X → Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, f x y = true → ∃ dec : C.MA × C.MB → S, ∀ s, 1 - ε ≤ C.successProb x y dec s

/-- **`δ`-private CDS** (full `ℓ₁` norm, as in the paper): on the `0`-inputs a simulator
distribution, independent of the secret, is `δ`-close to every transcript distribution. -/
def Private (C : CDS X Y S) (f : X → Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, f x y = false → ∃ sim : C.MA × C.MB → ℝ, (∀ p, 0 ≤ sim p) ∧ ∑ p, sim p = 1 ∧
    ∀ s, ∑ p, |C.transcript x y s p - sim p| ≤ δ

omit [DecidableEq S] in
theorem Private.mono {C : CDS X Y S} {f : X → Y → Bool} {δ δ' : ℝ} (h : C.Private f δ)
    (hle : δ ≤ δ') : C.Private f δ' := fun x y hf => by
  obtain ⟨sim, h0, h1, hs⟩ := h x y hf
  exact ⟨sim, h0, h1, fun s => (hs s).trans hle⟩

theorem Correct.mono {C : CDS X Y S} {f : X → Y → Bool} {ε ε' : ℝ} (h : C.Correct f ε)
    (hle : ε ≤ ε') : C.Correct f ε' := fun x y hf => by
  obtain ⟨dec, hd⟩ := h x y hf
  exact ⟨dec, fun s => le_trans (by linarith) (hd s)⟩

/-! ### Parallel composition -/

section Par

variable {S' : Type} [DecidableEq S']

/-- **Two CDS protocols side by side**: secret `(s, s')`, shared randomness `(r, r')` with the
product law, messages `(a, a')` and `(b, b')`. -/
@[reducible] def par (C : CDS X Y S) (C' : CDS X Y S') : CDS X Y (S × S') where
  R := C.R × C'.R
  MA := C.MA × C'.MA
  MB := C.MB × C'.MB
  shared r := C.shared r.1 * C'.shared r.2
  shared_nonneg r := mul_nonneg (C.shared_nonneg _) (C'.shared_nonneg _)
  shared_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, C'.shared_sum, mul_one, C.shared_sum]
  encA x s r a := C.encA x s.1 r.1 a.1 * C'.encA x s.2 r.2 a.2
  encA_nonneg _ _ _ _ := mul_nonneg (C.encA_nonneg _ _ _ _) (C'.encA_nonneg _ _ _ _)
  encA_sum x s r := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, C'.encA_sum, mul_one, C.encA_sum]
  encB y r b := C.encB y r.1 b.1 * C'.encB y r.2 b.2
  encB_nonneg _ _ _ := mul_nonneg (C.encB_nonneg _ _ _) (C'.encB_nonneg _ _ _)
  encB_sum y r := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, C'.encB_sum, mul_one, C.encB_sum]

variable (C : CDS X Y S) (C' : CDS X Y S')

omit [DecidableEq S] [DecidableEq S'] in
/-- The transcript of the parallel protocol is the product of the transcripts. -/
theorem transcript_par (x : X) (y : Y) (s : S × S') (p : (C.MA × C'.MA) × (C.MB × C'.MB)) :
    (C.par C').transcript x y s p =
      C.transcript x y s.1 (p.1.1, p.2.1) * C'.transcript x y s.2 (p.1.2, p.2.2) := by
  simp only [transcript, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The regrouping of the parallel transcript alphabet. -/
def parEquiv : ((C.MA × C'.MA) × (C.MB × C'.MB)) ≃ ((C.MA × C.MB) × (C'.MA × C'.MB)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq S] [DecidableEq S'] in
/-- A sum over the parallel transcript alphabet as a double sum. -/
theorem sum_parEquiv (g : (C.MA × C'.MA) × (C.MB × C'.MB) → ℝ) :
    ∑ p, g p = ∑ u : C.MA × C.MB, ∑ v : C'.MA × C'.MB, g ((u.1, v.1), (u.2, v.2)) := by
  rw [← Fintype.sum_prod_type', ← (parEquiv C C').symm.sum_comp]
  rfl

variable {C C'}

/-- **Correctness adds** under parallel composition: decode both secrets. -/
theorem Correct.par {f : X → Y → Bool} {ε ε' : ℝ} (h : C.Correct f ε) (h' : C'.Correct f ε') :
    (C.par C').Correct f (ε + ε') := by
  intro x y hf
  obtain ⟨dec, hdec⟩ := h x y hf
  obtain ⟨dec', hdec'⟩ := h' x y hf
  refine ⟨fun p => (dec (p.1.1, p.2.1), dec' (p.1.2, p.2.2)), fun s => ?_⟩
  have hT := C.transcript_nonneg x y s.1
  have hT' := C'.transcript_nonneg x y s.2
  have h1 := C.sum_transcript x y s.1
  have h1' := C'.sum_transcript x y s.2
  -- failure of the pair is at most the sum of the failures
  have key : (C.par C').successProb x y (fun p => (dec (p.1.1, p.2.1), dec' (p.1.2, p.2.2))) s ≥
      C.successProb x y dec s.1 + C'.successProb x y dec' s.2 - 1 := by
    simp only [successProb, sum_parEquiv C C', transcript_par, Prod.ext_iff]
    have e : ∀ u : C.MA × C.MB, ∀ v : C'.MA × C'.MB,
        (if dec u = s.1 ∧ dec' v = s.2 then C.transcript x y s.1 u * C'.transcript x y s.2 v
          else 0) ≥ (if dec u = s.1 then C.transcript x y s.1 u else 0) * C'.transcript x y s.2 v
            + C.transcript x y s.1 u * (if dec' v = s.2 then C'.transcript x y s.2 v else 0)
            - C.transcript x y s.1 u * C'.transcript x y s.2 v := by
      intro u v
      have := mul_nonneg (hT u) (hT' v)
      by_cases a : dec u = s.1 <;> by_cases b : dec' v = s.2 <;>
        simp only [a, b, and_self, and_true, and_false, ↓reduceIte,
          zero_mul, mul_zero] <;> linarith
    calc (∑ u : C.MA × C.MB, ∑ v : C'.MA × C'.MB,
          if dec u = s.1 ∧ dec' v = s.2 then C.transcript x y s.1 u * C'.transcript x y s.2 v
            else 0)
        ≥ ∑ u : C.MA × C.MB, ∑ v : C'.MA × C'.MB,
          ((if dec u = s.1 then C.transcript x y s.1 u else 0) * C'.transcript x y s.2 v
            + C.transcript x y s.1 u * (if dec' v = s.2 then C'.transcript x y s.2 v else 0)
            - C.transcript x y s.1 u * C'.transcript x y s.2 v) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => e u v
      _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, h1', mul_one, h1, one_mul]
  have := hdec s.1
  have := hdec' s.2
  linarith

omit [DecidableEq S] [DecidableEq S'] in
/-- **Privacy adds** under parallel composition: the product simulator. -/
theorem Private.par {f : X → Y → Bool} {δ δ' : ℝ} (h : C.Private f δ) (h' : C'.Private f δ') :
    (C.par C').Private f (δ + δ') := by
  intro x y hf
  obtain ⟨sim, hsim0, hsim1, hsim⟩ := h x y hf
  obtain ⟨sim', hsim0', hsim1', hsim'⟩ := h' x y hf
  refine ⟨fun p => sim (p.1.1, p.2.1) * sim' (p.1.2, p.2.2), fun p => mul_nonneg (hsim0 _)
    (hsim0' _), ?_, fun s => ?_⟩
  · rw [sum_parEquiv C C']
    simp_rw [← Finset.mul_sum, hsim1', mul_one, hsim1]
  · rw [sum_parEquiv C C']
    simp only [transcript_par]
    have h1' := C'.sum_transcript x y s.2
    have e : ∀ u : C.MA × C.MB, ∀ v : C'.MA × C'.MB,
        |C.transcript x y s.1 u * C'.transcript x y s.2 v - sim u * sim' v| ≤
          |C.transcript x y s.1 u - sim u| * C'.transcript x y s.2 v +
            sim u * |C'.transcript x y s.2 v - sim' v| := by
      intro u v
      have e1 : C.transcript x y s.1 u * C'.transcript x y s.2 v - sim u * sim' v =
          (C.transcript x y s.1 u - sim u) * C'.transcript x y s.2 v +
            sim u * (C'.transcript x y s.2 v - sim' v) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (C'.transcript_nonneg x y s.2 v),
        abs_of_nonneg (hsim0 u)]
    calc ∑ u : C.MA × C.MB, ∑ v : C'.MA × C'.MB,
          |C.transcript x y s.1 u * C'.transcript x y s.2 v - sim u * sim' v|
        ≤ ∑ u : C.MA × C.MB, ∑ v : C'.MA × C'.MB,
          (|C.transcript x y s.1 u - sim u| * C'.transcript x y s.2 v +
            sim u * |C'.transcript x y s.2 v - sim' v|) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => e u v
      _ = ∑ u : C.MA × C.MB, |C.transcript x y s.1 u - sim u| +
          ∑ u : C.MA × C.MB, sim u * ∑ v : C'.MA × C'.MB,
            |C'.transcript x y s.2 v - sim' v| := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1', mul_one]
      _ ≤ δ + ∑ u : C.MA × C.MB, sim u * δ' := by
          gcongr with u
          · exact hsim s.1
          · exact hsim0 u
          · exact hsim' s.2
      _ = δ + δ' := by rw [← Finset.sum_mul, hsim1, one_mul]

end Par

end CDS

end NLQC.Core
