module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
# Marshall Hall's sumset theorem and regular continued-fraction convergence
-/

namespace NLQC.Math

open Set Filter Topology

/-! ### Part 1: Abstract gap-monotone thickness-1 binary tree -/

/-- A binary tree of closed real intervals `[lo i, hi i]`, where `child i false` is the left child
and `child i true` is the right child. -/
structure GapMonotoneTree (ι : Type*) where
  /-- The root node. -/
  root : ι
  /-- The two children of a node (`false` = left, `true` = right). -/
  child : ι → Bool → ι
  /-- Left endpoint of a node's interval. -/
  lo : ι → ℝ
  /-- Right endpoint of a node's interval. -/
  hi : ι → ℝ

namespace GapMonotoneTree

variable {ι : Type*} (T : GapMonotoneTree ι)

/-- Length of a node's interval. -/
def len (i : ι) : ℝ := T.hi i - T.lo i

/-- Gap between the left and right children of a node. -/
def gap (i : ι) : ℝ := T.lo (T.child i true) - T.hi (T.child i false)

/-- Axioms of a **gap-monotone thickness-1 binary tree** with length-to-gap constant `C > 2`. -/
structure IsHallTree (C : ℝ) : Prop where
  hC : 2 < C
  lo_lt_hi : ∀ i, T.lo i < T.hi i
  lo_left : ∀ i, T.lo (T.child i false) = T.lo i
  hi_right : ∀ i, T.hi (T.child i true) = T.hi i
  gap_nonneg : ∀ i, 0 ≤ T.gap i
  thickness : ∀ i b, T.gap i ≤ T.len (T.child i b)
  gap_mono : ∀ i b, T.gap (T.child i b) ≤ T.gap i
  len_le : ∀ i, T.len i ≤ C * T.gap i

variable {T}

namespace IsHallTree

variable {C : ℝ} (hT : T.IsHallTree C)
include hT

theorem len_pos (i : ι) : 0 < T.len i := sub_pos.mpr (hT.lo_lt_hi i)

theorem gap_pos (i : ι) : 0 < T.gap i := by
  have hlen := hT.len_pos i
  have hle := hT.len_le i
  have hC0 : 0 < C := by linarith [hT.hC]
  nlinarith

theorem hi_left_le_lo_right (i : ι) : T.hi (T.child i false) ≤ T.lo (T.child i true) :=
  sub_nonneg.mp (hT.gap_nonneg i)

theorem lo_le_lo_child (i : ι) (b : Bool) : T.lo i ≤ T.lo (T.child i b) := by
  cases b
  · exact (hT.lo_left i).ge
  · rw [← hT.lo_left i]
    exact (hT.lo_lt_hi _).le.trans (hT.hi_left_le_lo_right i)

theorem hi_child_le_hi (i : ι) (b : Bool) : T.hi (T.child i b) ≤ T.hi i := by
  cases b
  · rw [← hT.hi_right i]
    exact (hT.hi_left_le_lo_right i).trans (hT.lo_lt_hi _).le
  · exact (hT.hi_right i).le

/-- Exact decomposition: left child + gap + right child = parent. -/
theorem len_decomp (i : ι) :
    T.len (T.child i false) + T.gap i + T.len (T.child i true) = T.len i := by
  have h1 := hT.lo_left i
  have h2 := hT.hi_right i
  unfold len gap
  linarith

theorem gap_le_len (i : ι) : T.gap i ≤ T.len i := by
  have h := hT.len_decomp i
  have h0 := hT.len_pos (T.child i false)
  have h1 := hT.len_pos (T.child i true)
  linarith

theorem len_child_le_sub_two_gap (i : ι) (b : Bool) :
    T.len (T.child i b) ≤ T.len i - 2 * T.gap i := by
  have h := hT.len_decomp i
  have h0 := hT.thickness i false
  have h1 := hT.thickness i true
  cases b <;> linarith

/-- Geometric contraction along any edge: each child has length at most `(1 - 2 / C)` times its
parent. -/
theorem len_child_le_mul (i : ι) (b : Bool) :
    T.len (T.child i b) ≤ (1 - 2 / C) * T.len i := by
  have hC0 : 0 < C := by linarith [hT.hC]
  have hsub := hT.len_child_le_sub_two_gap i b
  have hgle : T.len i / C ≤ T.gap i := (div_le_iff₀ hC0).mpr (by linarith [hT.len_le i])
  have hcalc : (1 - 2 / C) * T.len i = T.len i - 2 * (T.len i / C) := by
    field_simp
  linarith

omit hT in
/-- Extract an infinite downward path from a stuttering sequence that takes infinitely many
child steps. -/
private theorem extract_infinite_path (f : ℕ → ι) (d : ℕ → ℕ) (b : ℕ → Bool)
    (hf0 : f 0 = T.root) (hd0 : d 0 = 0)
    (hstep : ∀ n, (f (n + 1) = f n ∧ d (n + 1) = d n) ∨
      (f (n + 1) = T.child (f n) (b n) ∧ d (n + 1) = d n + 1))
    (hinf : ∀ n₀, ∃ n, n₀ ≤ n ∧ d (n + 1) = d n + 1) :
    ∃ (p : ℕ → ι) (bp : ℕ → Bool) (t : ℕ → ℕ),
      (∀ k, p k = f (t k)) ∧ p 0 = T.root ∧ ∀ k, p (k + 1) = T.child (p k) (bp k) := by
  classical
  have hd_le_succ : ∀ n, d n ≤ d (n + 1) := fun n => by
    rcases hstep n with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd_succ_le : ∀ n, d (n + 1) ≤ d n + 1 := fun n => by
    rcases hstep n with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd_mono : Monotone d := monotone_nat_of_le_succ hd_le_succ
  have hf_const : ∀ m n, m ≤ n → d m = d n → f m = f n := by
    intro m n hmn hdmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        have h1 : d m ≤ d n := hd_mono hle
        have h2 : d n ≤ d (n + 1) := hd_le_succ n
        have hdn : d m = d n := by omega
        have hdn1 : d (n + 1) = d n := by omega
        have hfm : f m = f n := ih hle hdn
        rcases hstep n with ⟨hfn, _⟩ | ⟨_, hinc⟩
        · exact hfm.trans hfn.symm
        · omega
  have hreach : ∀ k, ∃ n, d n = k := by
    intro k
    induction k with
    | zero => exact ⟨0, hd0⟩
    | succ k ih =>
      obtain ⟨n₀, hn₀⟩ := ih
      have hex : ∃ m, d (n₀ + m + 1) = d (n₀ + m) + 1 := by
        obtain ⟨n, hge, hinc⟩ := hinf n₀
        refine ⟨n - n₀, ?_⟩
        have heq : n₀ + (n - n₀) = n := by omega
        simpa [heq] using hinc
      let m := Nat.find hex
      have hm_spec : d (n₀ + m + 1) = d (n₀ + m) + 1 := Nat.find_spec hex
      have hdm : d (n₀ + m) = k := by
        suffices ∀ j ≤ m, d (n₀ + j) = k from this m le_rfl
        intro j
        induction j with
        | zero => intro _; simpa using hn₀
        | succ j ihj =>
          intro hjm
          have hlt : j < m := by omega
          have hnot : d (n₀ + j + 1) ≠ d (n₀ + j) + 1 := Nat.find_min hex hlt
          have hprev := ihj hlt.le
          have hle1 := hd_le_succ (n₀ + j)
          have hle2 := hd_succ_le (n₀ + j)
          rw [← Nat.add_assoc]
          omega
      exact ⟨n₀ + m + 1, by omega⟩
  let t : ℕ → ℕ := fun k => Nat.find (hreach k)
  have ht_spec : ∀ k, d (t k) = k := fun k => Nat.find_spec (hreach k)
  have ht0 : t 0 = 0 := by
    have hle : t 0 ≤ 0 := Nat.find_min' (hreach 0) hd0
    omega
  refine ⟨fun k => f (t k), fun k => b (t (k + 1) - 1), t, fun _ => rfl, ?_, ?_⟩
  · dsimp only
    rw [ht0, hf0]
  · intro k
    dsimp only
    have ht_pos : 0 < t (k + 1) := by
      by_contra h0
      have htz : t (k + 1) = 0 := by omega
      have := ht_spec (k + 1)
      rw [htz, hd0] at this
      omega
    set m := t (k + 1) - 1 with hm_def
    have hm_succ : m + 1 = t (k + 1) := by omega
    have hm_lt : m < t (k + 1) := by omega
    have hm_ne : d m ≠ k + 1 := Nat.find_min (hreach (k + 1)) hm_lt
    have hm_d_succ : d (m + 1) = k + 1 := by rw [hm_succ]; exact ht_spec (k + 1)
    have hle1 := hd_le_succ m
    have hle2 := hd_succ_le m
    have hdm : d m = k := by omega
    have htk_le : t k ≤ m := Nat.find_min' (hreach k) hdm
    have hfm : f (t k) = f m := hf_const (t k) m htk_le (by rw [ht_spec k, hdm])
    rw [← hm_succ, hfm]
    rcases hstep m with ⟨_, heq⟩ | ⟨hch, _⟩
    · omega
    · exact hch

/-- **Pair-Refinement Theorem.** In any gap-monotone thickness-1 binary tree (`C > 2`), every
target `z ∈ [2 lo root, 2 hi root]` is the sum `x + y` of the limit points of two infinite paths
starting at the root. -/
theorem exists_paths_sum_eq {z : ℝ} (hz : z ∈ Icc (2 * T.lo T.root) (2 * T.hi T.root)) :
    ∃ (p q : ℕ → ι) (bp bq : ℕ → Bool) (x y : ℝ),
      p 0 = T.root ∧ (∀ k, p (k + 1) = T.child (p k) (bp k)) ∧
      q 0 = T.root ∧ (∀ k, q (k + 1) = T.child (q k) (bq k)) ∧
      (∀ k, T.lo (p k) ≤ x ∧ x ≤ T.hi (p k)) ∧
      (∀ k, T.lo (q k) ≤ y ∧ y ≤ T.hi (q k)) ∧
      x + y = z := by
  classical
  let Inv : ι → ι → Prop := fun i j =>
    T.lo i + T.lo j ≤ z ∧ z ≤ T.hi i + T.hi j ∧ T.gap i ≤ T.len j ∧ T.gap j ≤ T.len i
  let bLOf : ι → ι → Bool := fun i j =>
    if z ≤ T.hi (T.child i false) + T.hi j then false else true
  let bROf : ι → ι → Bool := fun i j =>
    if z ≤ T.hi i + T.hi (T.child j false) then false else true
  let step : ι × ι × ℕ × ℕ → ι × ι × ℕ × ℕ := fun ⟨i, j, dL, dR⟩ =>
    if T.gap j ≤ T.gap i then
      (T.child i (bLOf i j), j, dL + 1, dR)
    else
      (i, T.child j (bROf i j), dL, dR + 1)
  let st : ℕ → ι × ι × ℕ × ℕ := fun n => step^[n] (T.root, T.root, 0, 0)
  let seqI : ℕ → ι := fun n => (st n).1
  let seqJ : ℕ → ι := fun n => (st n).2.1
  let dL : ℕ → ℕ := fun n => (st n).2.2.1
  let dR : ℕ → ℕ := fun n => (st n).2.2.2
  have hst_succ : ∀ n, st (n + 1) = step (st n) := fun n =>
    Function.iterate_succ_apply' step n _
  set ρ : ℝ := 1 - 2 / C with hρ_def
  have hC0 : 0 < C := by linarith [hT.hC]
  have hρ_pos : 0 < ρ := by
    rw [hρ_def, sub_pos, div_lt_one hC0]
    exact hT.hC
  have hρ_lt_one : ρ < 1 := by
    rw [hρ_def]
    have : 0 < 2 / C := div_pos (by norm_num) hC0
    linarith
  -- Maintain the invariant, depth sum, and geometric length bounds.
  have hmain : ∀ n, Inv (seqI n) (seqJ n) ∧ dL n + dR n = n ∧
      T.len (seqI n) ≤ ρ ^ dL n * T.len T.root ∧
      T.len (seqJ n) ≤ ρ ^ dR n * T.len T.root := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨?_, ?_, hT.gap_le_len T.root, hT.gap_le_len T.root⟩, rfl, ?_, ?_⟩
      · change T.lo T.root + T.lo T.root ≤ z; linarith [hz.1]
      · change z ≤ T.hi T.root + T.hi T.root; linarith [hz.2]
      · simp [seqI, dL, st]
      · simp [seqJ, dR, st]
    | succ n ih =>
      obtain ⟨⟨hlo, hhi, hgi, hgj⟩, hsum, hlenI, hlenJ⟩ := ih
      set i := seqI n
      set j := seqJ n
      by_cases hgap : T.gap j ≤ T.gap i
      · have hseq : st (n + 1) = (T.child i (bLOf i j), j, dL n + 1, dR n) := by
          rw [hst_succ]; simp [step, seqI, seqJ, dL, dR, i, j, hgap]
        have hi' : seqI (n + 1) = T.child i (bLOf i j) := by simp [seqI, hseq]
        have hj' : seqJ (n + 1) = j := by simp [seqJ, hseq]
        have hdL' : dL (n + 1) = dL n + 1 := by simp [dL, hseq]
        have hdR' : dR (n + 1) = dR n := by simp [dR, hseq]
        rw [hi', hj', hdL', hdR']
        refine ⟨⟨?_, ?_, (hT.gap_mono i _).trans hgi, hgap.trans (hT.thickness i _)⟩,
          by omega, ?_, hlenJ⟩
        · by_cases hz' : z ≤ T.hi (T.child i false) + T.hi j
          · simp only [bLOf, hz', ↓reduceIte, hT.lo_left]
            exact hlo
          · simp only [bLOf, hz', ↓reduceIte]
            have hgap_def : T.gap i = T.lo (T.child i true) - T.hi (T.child i false) := rfl
            have hlen_def : T.len j = T.hi j - T.lo j := rfl
            linarith
        · by_cases hz' : z ≤ T.hi (T.child i false) + T.hi j
          · simp only [bLOf, hz', ↓reduceIte]
          · simp only [bLOf, hz', ↓reduceIte, hT.hi_right]
            exact hhi
        · calc T.len (T.child i (bLOf i j))
              ≤ ρ * T.len i := hT.len_child_le_mul i _
            _ ≤ ρ * (ρ ^ dL n * T.len T.root) := mul_le_mul_of_nonneg_left hlenI hρ_pos.le
            _ = ρ ^ (dL n + 1) * T.len T.root := by rw [pow_succ']; ring
      · have hseq : st (n + 1) = (i, T.child j (bROf i j), dL n, dR n + 1) := by
          rw [hst_succ]; simp [step, seqI, seqJ, dL, dR, i, j, hgap]
        have hi' : seqI (n + 1) = i := by simp [seqI, hseq]
        have hj' : seqJ (n + 1) = T.child j (bROf i j) := by simp [seqJ, hseq]
        have hdL' : dL (n + 1) = dL n := by simp [dL, hseq]
        have hdR' : dR (n + 1) = dR n + 1 := by simp [dR, hseq]
        have hgap' : T.gap i ≤ T.gap j := le_of_not_ge hgap
        rw [hi', hj', hdL', hdR']
        refine ⟨⟨?_, ?_, hgap'.trans (hT.thickness j _), (hT.gap_mono j _).trans hgj⟩,
          by omega, hlenI, ?_⟩
        · by_cases hz' : z ≤ T.hi i + T.hi (T.child j false)
          · simp only [bROf, hz', ↓reduceIte, hT.lo_left]
            exact hlo
          · simp only [bROf, hz', ↓reduceIte]
            have hgap_def : T.gap j = T.lo (T.child j true) - T.hi (T.child j false) := rfl
            have hlen_def : T.len i = T.hi i - T.lo i := rfl
            linarith
        · by_cases hz' : z ≤ T.hi i + T.hi (T.child j false)
          · simp only [bROf, hz', ↓reduceIte]
          · simp only [bROf, hz', ↓reduceIte, hT.hi_right]
            exact hhi
        · calc T.len (T.child j (bROf i j))
              ≤ ρ * T.len j := hT.len_child_le_mul j _
            _ ≤ ρ * (ρ ^ dR n * T.len T.root) := mul_le_mul_of_nonneg_left hlenJ hρ_pos.le
            _ = ρ ^ (dR n + 1) * T.len T.root := by rw [pow_succ']; ring
  -- Step characterizations for both coordinates.
  have hstepI : ∀ n, (seqI (n + 1) = seqI n ∧ dL (n + 1) = dL n) ∨
      (seqI (n + 1) = T.child (seqI n) (bLOf (seqI n) (seqJ n)) ∧ dL (n + 1) = dL n + 1) := by
    intro n
    by_cases hgap : T.gap (seqJ n) ≤ T.gap (seqI n)
    · right; simp [seqI, dL, hst_succ, step, seqJ, hgap]
    · left; simp [seqI, dL, hst_succ, step, seqJ, hgap]
  have hstepJ : ∀ n, (seqJ (n + 1) = seqJ n ∧ dR (n + 1) = dR n) ∨
      (seqJ (n + 1) = T.child (seqJ n) (bROf (seqI n) (seqJ n)) ∧ dR (n + 1) = dR n + 1) := by
    intro n
    by_cases hgap : T.gap (seqJ n) ≤ T.gap (seqI n)
    · left; simp [seqJ, dR, hst_succ, step, seqI, hgap]
    · right; simp [seqJ, dR, hst_succ, step, seqI, hgap]
  -- Both lengths decay as `C * ρ^(n / 2) * T.len T.root → 0`.
  have hlen_both : ∀ n, T.len (seqI n) ≤ C * ρ ^ (n / 2) * T.len T.root ∧
      T.len (seqJ n) ≤ C * ρ ^ (n / 2) * T.len T.root := by
    intro n
    obtain ⟨⟨_, _, hgi, hgj⟩, hsum, hlenI, hlenJ⟩ := hmain n
    have hI_le_J : T.len (seqI n) ≤ C * T.len (seqJ n) :=
      (hT.len_le (seqI n)).trans (mul_le_mul_of_nonneg_left hgi hC0.le)
    have hJ_le_I : T.len (seqJ n) ≤ C * T.len (seqI n) :=
      (hT.len_le (seqJ n)).trans (mul_le_mul_of_nonneg_left hgj hC0.le)
    have hC1 : (1 : ℝ) ≤ C := by linarith [hT.hC]
    have hroot_nn : 0 ≤ T.len T.root := (hT.len_pos T.root).le
    have hpr_nn : 0 ≤ ρ ^ (n / 2) * T.len T.root :=
      mul_nonneg (pow_nonneg hρ_pos.le (n / 2)) hroot_nn
    by_cases hd : n / 2 ≤ dL n
    · have hpow : ρ ^ dL n ≤ ρ ^ (n / 2) := pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hd
      have hI' : T.len (seqI n) ≤ ρ ^ (n / 2) * T.len T.root :=
        hlenI.trans (mul_le_mul_of_nonneg_right hpow hroot_nn)
      refine ⟨hI'.trans (by nlinarith), hJ_le_I.trans ?_⟩
      calc C * T.len (seqI n) ≤ C * (ρ ^ (n / 2) * T.len T.root) :=
            mul_le_mul_of_nonneg_left hI' hC0.le
        _ = C * ρ ^ (n / 2) * T.len T.root := by ring
    · have hdR : n / 2 ≤ dR n := by omega
      have hpow : ρ ^ dR n ≤ ρ ^ (n / 2) := pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hdR
      have hJ' : T.len (seqJ n) ≤ ρ ^ (n / 2) * T.len T.root :=
        hlenJ.trans (mul_le_mul_of_nonneg_right hpow hroot_nn)
      refine ⟨hI_le_J.trans ?_, hJ'.trans (by nlinarith)⟩
      calc C * T.len (seqJ n) ≤ C * (ρ ^ (n / 2) * T.len T.root) :=
            mul_le_mul_of_nonneg_left hJ' hC0.le
        _ = C * ρ ^ (n / 2) * T.len T.root := by ring
  have hdiv2 : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have hbound_zero : Tendsto (fun n => C * ρ ^ (n / 2) * T.len T.root) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ρ ^ (n / 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt_one).comp hdiv2
    simpa using (h1.const_mul C).mul_const (T.len T.root)
  have hlenI_zero : Tendsto (fun n => T.len (seqI n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hT.len_pos _).le) (fun n => (hlen_both n).1) hbound_zero
  have hlenJ_zero : Tendsto (fun n => T.len (seqJ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hT.len_pos _).le) (fun n => (hlen_both n).2) hbound_zero
  -- Hence both coordinates must step infinitely often.
  have hinfI : ∀ n₀, ∃ n, n₀ ≤ n ∧ dL (n + 1) = dL n + 1 := by
    intro n₀
    by_contra hno
    push Not at hno
    have hconst : ∀ m, seqI (n₀ + m) = seqI n₀ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rcases hstepI (n₀ + m) with ⟨heq, _⟩ | ⟨_, hinc⟩
        · simpa [Nat.add_assoc] using heq.trans ihm
        · exact (hno (n₀ + m) (Nat.le_add_right n₀ m) hinc).elim
    have hev : ∀ᶠ n in atTop, T.len (seqI n) < T.len (seqI n₀) :=
      hlenI_zero.eventually (gt_mem_nhds (hT.len_pos (seqI n₀)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hlt := hN (max N n₀) (le_max_left N n₀)
    have hge : n₀ ≤ max N n₀ := le_max_right N n₀
    have heq : seqI (max N n₀) = seqI n₀ := by
      have := hconst (max N n₀ - n₀)
      rwa [Nat.add_sub_of_le hge] at this
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hinfJ : ∀ n₀, ∃ n, n₀ ≤ n ∧ dR (n + 1) = dR n + 1 := by
    intro n₀
    by_contra hno
    push Not at hno
    have hconst : ∀ m, seqJ (n₀ + m) = seqJ n₀ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        rcases hstepJ (n₀ + m) with ⟨heq, _⟩ | ⟨_, hinc⟩
        · simpa [Nat.add_assoc] using heq.trans ihm
        · exact (hno (n₀ + m) (Nat.le_add_right n₀ m) hinc).elim
    have hev : ∀ᶠ n in atTop, T.len (seqJ n) < T.len (seqJ n₀) :=
      hlenJ_zero.eventually (gt_mem_nhds (hT.len_pos (seqJ n₀)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hlt := hN (max N n₀) (le_max_left N n₀)
    have hge : n₀ ≤ max N n₀ := le_max_right N n₀
    have heq : seqJ (max N n₀) = seqJ n₀ := by
      have := hconst (max N n₀ - n₀)
      rwa [Nat.add_sub_of_le hge] at this
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  -- Extract infinite paths for both coordinates.
  obtain ⟨p, bp, tL, hp_eq, hp0, hp_step⟩ :=
    extract_infinite_path seqI dL (fun n => bLOf (seqI n) (seqJ n)) rfl rfl hstepI hinfI
  obtain ⟨q, bq, tR, hq_eq, hq0, hq_step⟩ :=
    extract_infinite_path seqJ dR (fun n => bROf (seqI n) (seqJ n)) rfl rfl hstepJ hinfJ
  -- Monotone endpoints give limit points `x` and `y`.
  have hloI_mono : Monotone (fun n => T.lo (seqI n)) :=
    monotone_nat_of_le_succ fun n => by
      rcases hstepI n with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h]; exact hT.lo_le_lo_child _ _
  have hhiI_anti : Antitone (fun n => T.hi (seqI n)) :=
    antitone_nat_of_succ_le fun n => by
      rcases hstepI n with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h]; exact hT.hi_child_le_hi _ _
  have hloJ_mono : Monotone (fun n => T.lo (seqJ n)) :=
    monotone_nat_of_le_succ fun n => by
      rcases hstepJ n with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h]; exact hT.lo_le_lo_child _ _
  have hhiJ_anti : Antitone (fun n => T.hi (seqJ n)) :=
    antitone_nat_of_succ_le fun n => by
      rcases hstepJ n with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h]; exact hT.hi_child_le_hi _ _
  have hloI_le_hiI : ∀ m n, T.lo (seqI m) ≤ T.hi (seqI n) := fun m n =>
    (hloI_mono (le_max_left m n)).trans
      ((hT.lo_lt_hi _).le.trans (hhiI_anti (le_max_right m n)))
  have hloJ_le_hiJ : ∀ m n, T.lo (seqJ m) ≤ T.hi (seqJ n) := fun m n =>
    (hloJ_mono (le_max_left m n)).trans
      ((hT.lo_lt_hi _).le.trans (hhiJ_anti (le_max_right m n)))
  have hbddI : BddAbove (range fun n => T.lo (seqI n)) :=
    ⟨T.hi (seqI 0), by rintro _ ⟨n, rfl⟩; exact hloI_le_hiI n 0⟩
  have hbddJ : BddAbove (range fun n => T.lo (seqJ n)) :=
    ⟨T.hi (seqJ 0), by rintro _ ⟨n, rfl⟩; exact hloJ_le_hiJ n 0⟩
  let x : ℝ := ⨆ n, T.lo (seqI n)
  let y : ℝ := ⨆ n, T.lo (seqJ n)
  have hx_mem : ∀ n, T.lo (seqI n) ≤ x ∧ x ≤ T.hi (seqI n) := fun n =>
    ⟨le_ciSup hbddI n, ciSup_le fun m => hloI_le_hiI m n⟩
  have hy_mem : ∀ n, T.lo (seqJ n) ≤ y ∧ y ≤ T.hi (seqJ n) := fun n =>
    ⟨le_ciSup hbddJ n, ciSup_le fun m => hloJ_le_hiJ m n⟩
  refine ⟨p, q, bp, bq, x, y, hp0, hp_step, hq0, hq_step,
    fun k => by rw [hp_eq k]; exact hx_mem (tL k),
    fun k => by rw [hq_eq k]; exact hy_mem (tR k), ?_⟩
  have hclose : ∀ n, |x + y - z| ≤ T.len (seqI n) + T.len (seqJ n) := by
    intro n
    obtain ⟨⟨hz1, hz2, _, _⟩, _, _, _⟩ := hmain n
    obtain ⟨hx1, hx2⟩ := hx_mem n
    obtain ⟨hy1, hy2⟩ := hy_mem n
    rw [abs_le]
    unfold len
    constructor <;> linarith
  have hsum_zero : Tendsto (fun n => T.len (seqI n) + T.len (seqJ n)) atTop (𝓝 0) := by
    simpa using hlenI_zero.add hlenJ_zero
  have hle0 : |x + y - z| ≤ 0 := ge_of_tendsto' hsum_zero hclose
  have heq0 : x + y - z = 0 := abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  linarith

end IsHallTree

end GapMonotoneTree

/-! ### Part 2: Finite and infinite regular continued fractions -/

/-- Value of a finite regular continued fraction `[0; a₁, …, a_k] = 1 / (a₁ + 1 / (a₂ + ⋯))`. -/
noncomputable def hallCFVal : List ℕ → ℝ
  | [] => 0
  | a :: t => 1 / ((a : ℝ) + hallCFVal t)

/-- Möbius action of a finite continued-fraction word `w` on a tail parameter `t`:
`cfMobius [a₁, …, a_k] t = 1 / (a₁ + 1 / (⋯ + 1 / (a_k + t)))`. -/
noncomputable def cfMobius : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: rest, t => 1 / ((a : ℝ) + cfMobius rest t)

theorem cfMobius_zero (w : List ℕ) : cfMobius w 0 = hallCFVal w := by
  induction w with
  | nil => rfl
  | cons a rest ih => simp [cfMobius, hallCFVal, ih]

theorem cfMobius_append (w₁ w₂ : List ℕ) (t : ℝ) :
    cfMobius (w₁ ++ w₂) t = cfMobius w₁ (cfMobius w₂ t) := by
  induction w₁ with
  | nil => rfl
  | cons a rest ih => simp [cfMobius, ih]

theorem cfMobius_concat (w : List ℕ) (d : ℕ) (t : ℝ) :
    cfMobius (w ++ [d]) t = cfMobius w (1 / ((d : ℝ) + t)) := by
  rw [cfMobius_append]; rfl

/-- Entries of the `2 × 2` continued-fraction convergent matrix `[[pPrev, p], [qPrev, q]]`. -/
structure CFMat where
  pPrev : ℕ
  p : ℕ
  qPrev : ℕ
  q : ℕ

namespace CFMat

/-- Identity matrix `[[1, 0], [0, 1]]`. -/
def id : CFMat := ⟨1, 0, 0, 1⟩

/-- Single-digit step matrix `[[0, 1], [1, a]]`. -/
def step (a : ℕ) : CFMat := ⟨0, 1, 1, a⟩

/-- Matrix product in `M₂(ℕ)`. -/
def mul (A B : CFMat) : CFMat :=
  ⟨A.pPrev * B.pPrev + A.p * B.qPrev,
   A.pPrev * B.p + A.p * B.q,
   A.qPrev * B.pPrev + A.q * B.qPrev,
   A.qPrev * B.p + A.q * B.q⟩

theorem id_mul (A : CFMat) : id.mul A = A := by
  cases A; simp [id, mul]

theorem mul_id (A : CFMat) : A.mul id = A := by
  cases A; simp [id, mul]

theorem mul_assoc (A B C : CFMat) : (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  simp only [mul, mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem det_mul (A B : CFMat) :
    ((A.mul B).pPrev : ℤ) * (A.mul B).q - (A.mul B).p * (A.mul B).qPrev =
      ((A.pPrev : ℤ) * A.q - A.p * A.qPrev) * ((B.pPrev : ℤ) * B.q - B.p * B.qPrev) := by
  simp only [mul]
  push_cast
  ring

end CFMat

/-- Convergent matrix of a digit word `w = [a₀, …, a_{n-1}]`. -/
def cfMat : List ℕ → CFMat
  | [] => CFMat.id
  | a :: rest => (CFMat.step a).mul (cfMat rest)

theorem cfMat_nil : cfMat [] = CFMat.id := rfl

theorem cfMat_cons (a : ℕ) (rest : List ℕ) :
    cfMat (a :: rest) = (CFMat.step a).mul (cfMat rest) := rfl

theorem cfMat_append (w₁ w₂ : List ℕ) : cfMat (w₁ ++ w₂) = (cfMat w₁).mul (cfMat w₂) := by
  induction w₁ with
  | nil => simp [cfMat, CFMat.id_mul]
  | cons a rest ih => simp [cfMat, ih, CFMat.mul_assoc]

theorem cfMat_concat (w : List ℕ) (d : ℕ) :
    cfMat (w ++ [d]) = (cfMat w).mul (CFMat.step d) := by
  rw [cfMat_append]; simp [cfMat, CFMat.mul_id]

/-- Determinant identity `p_{n-1} q_n - p_n q_{n-1} = (-1)^n`. -/
theorem cfMat_det (w : List ℕ) :
    ((cfMat w).pPrev : ℤ) * (cfMat w).q - (cfMat w).p * (cfMat w).qPrev = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => simp [cfMat, CFMat.id]
  | cons a rest ih =>
    rw [cfMat_cons, CFMat.det_mul, ih, List.length_cons, pow_succ']
    simp [CFMat.step]

/-- For every word with positive digits, `q ≥ 1` and `qPrev ≤ q`. -/
theorem cfMat_q_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    1 ≤ (cfMat w).q ∧ (cfMat w).qPrev ≤ (cfMat w).q := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; simp [cfMat, CFMat.id]
  | append_singleton w d ih =>
    intro hw
    have hw' : ∀ c ∈ w, 1 ≤ c := fun c hc => hw c (List.mem_append_left _ hc)
    have hd : 1 ≤ d := hw d (List.mem_append_right _ (List.mem_singleton_self d))
    obtain ⟨hq1, hqle⟩ := ih hw'
    rw [cfMat_concat]
    simp only [CFMat.mul, CFMat.step, mul_zero, mul_one, zero_add]
    have hmul : (cfMat w).q ≤ (cfMat w).q * d := Nat.le_mul_of_pos_right _ (by omega)
    constructor <;> omega

theorem cfMat_q_pos {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : 0 < ((cfMat w).q : ℝ) := by
  exact_mod_cast (cfMat_q_bounds w hw).1

theorem cfMat_denom_pos {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    0 < ((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * t := by
  have hq : 0 < ((cfMat w).q : ℝ) := cfMat_q_pos hw
  have hqp : 0 ≤ ((cfMat w).qPrev : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Closed form of the Möbius action in terms of `cfMat w`. -/
theorem cfMobius_eq_div : ∀ (w : List ℕ), (∀ d ∈ w, 1 ≤ d) → ∀ {t : ℝ}, 0 ≤ t →
    cfMobius w t =
      (((cfMat w).p : ℝ) + ((cfMat w).pPrev : ℝ) * t) /
        (((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * t)
  | [], _, t, _ => by simp [cfMobius, cfMat, CFMat.id]
  | a :: rest, hw, t, ht => by
    have ha : 1 ≤ a := hw a List.mem_cons_self
    have hrest : ∀ d ∈ rest, 1 ≤ d := fun d hd => hw d (List.mem_cons_of_mem a hd)
    have ih := cfMobius_eq_div rest hrest ht
    have hden_rest : 0 < ((cfMat rest).q : ℝ) + ((cfMat rest).qPrev : ℝ) * t :=
      cfMat_denom_pos hrest ht
    have hden_cons : 0 < ((cfMat (a :: rest)).q : ℝ) + ((cfMat (a :: rest)).qPrev : ℝ) * t :=
      cfMat_denom_pos hw ht
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
    have hnum_nn : 0 ≤ ((cfMat rest).p : ℝ) + ((cfMat rest).pPrev : ℝ) * t := by positivity
    have hsum_pos : 0 < (a : ℝ) + (((cfMat rest).p : ℝ) + ((cfMat rest).pPrev : ℝ) * t) /
        (((cfMat rest).q : ℝ) + ((cfMat rest).qPrev : ℝ) * t) := by positivity
    simp only [cfMobius, ih, cfMat_cons, CFMat.mul, CFMat.step, zero_mul, one_mul, zero_add] at hden_cons ⊢
    push_cast at hden_cons ⊢
    rw [div_eq_div_iff hsum_pos.ne' hden_cons.ne']
    have hmul : ((a : ℝ) + (((cfMat rest).p : ℝ) + ((cfMat rest).pPrev : ℝ) * t) /
        (((cfMat rest).q : ℝ) + ((cfMat rest).qPrev : ℝ) * t)) *
        (((cfMat rest).q : ℝ) + ((cfMat rest).qPrev : ℝ) * t) =
        ((cfMat rest).p : ℝ) + (a : ℝ) * ((cfMat rest).q : ℝ) +
          (((cfMat rest).pPrev : ℝ) + (a : ℝ) * ((cfMat rest).qPrev : ℝ)) * t := by
      rw [add_mul, div_mul_cancel₀ _ hden_rest.ne']
      ring
    linarith

/-- Exact difference formula for `cfMobius w` on `[0, ∞)`. -/
theorem cfMobius_sub {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cfMobius w v - cfMobius w u =
      (-1 : ℝ) ^ w.length * (v - u) /
        ((((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * u) *
          (((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * v)) := by
  have hdu := cfMat_denom_pos hw hu
  have hdv := cfMat_denom_pos hw hv
  rw [cfMobius_eq_div w hw hv, cfMobius_eq_div w hw hu]
  have hdet : (((cfMat w).pPrev : ℝ) * (cfMat w).q - (cfMat w).p * (cfMat w).qPrev) =
      (-1 : ℝ) ^ w.length := by
    exact_mod_cast cfMat_det w
  rw [div_sub_div _ _ hdv.ne' hdu.ne']
  congr 1
  · linear_combination (v - u) * hdet
  · ring

/-- Exact absolute distance formula for `cfMobius w` on `[0, ∞)`. -/
theorem abs_cfMobius_sub {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |cfMobius w v - cfMobius w u| =
      |v - u| /
        ((((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * u) *
          (((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * v)) := by
  have hdu := cfMat_denom_pos hw hu
  have hdv := cfMat_denom_pos hw hv
  rw [cfMobius_sub hw hu hv, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (mul_pos hdu hdv)]

theorem cfMobius_lt_of_even {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (heven : Even w.length)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : cfMobius w u < cfMobius w v := by
  have hv : 0 ≤ v := hu.trans huv.le
  have hsub := cfMobius_sub hw hu hv
  have hsign : (-1 : ℝ) ^ w.length = 1 := heven.neg_one_pow
  rw [hsign, one_mul] at hsub
  have hpos : 0 < (v - u) /
      ((((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * u) *
        (((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * v)) :=
    div_pos (sub_pos.mpr huv) (mul_pos (cfMat_denom_pos hw hu) (cfMat_denom_pos hw hv))
  linarith

theorem cfMobius_lt_of_odd {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (hodd : Odd w.length)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : cfMobius w v < cfMobius w u := by
  have hv : 0 ≤ v := hu.trans huv.le
  have hsub := cfMobius_sub hw hu hv
  have hsign : (-1 : ℝ) ^ w.length = -1 := hodd.neg_one_pow
  rw [hsign, neg_one_mul, neg_div] at hsub
  have hpos : 0 < (v - u) /
      ((((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * u) *
        (((cfMat w).q : ℝ) + ((cfMat w).qPrev : ℝ) * v)) :=
    div_pos (sub_pos.mpr huv) (mul_pos (cfMat_denom_pos hw hu) (cfMat_denom_pos hw hv))
  linarith

/-- **Bernstein criterion for Möbius length comparisons.** If the three Bernstein coefficients on
`r ∈ [0, 1]` are nonnegative, then `|T_w(v) - T_w(u)| ≤ K · |T_w(v') - T_w(u')|` holds uniformly
for every finite continued-fraction word `w` with positive digits. -/
theorem mobius_len_le_of_bernstein {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {u v u' v' K : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hu' : 0 ≤ u') (huv' : u' ≤ v')
    (h0 : v - u ≤ K * (v' - u'))
    (h1 : (v - u) * (2 + u' + v') ≤ K * (v' - u') * (2 + u + v))
    (h2 : (v - u) * ((1 + u') * (1 + v')) ≤ K * (v' - u') * ((1 + u) * (1 + v))) :
    |cfMobius w v - cfMobius w u| ≤ K * |cfMobius w v' - cfMobius w u'| := by
  have hv : 0 ≤ v := hu.trans huv
  have hv' : 0 ≤ v' := hu'.trans huv'
  rw [abs_cfMobius_sub hw hu hv, abs_cfMobius_sub hw hu' hv',
    abs_of_nonneg (sub_nonneg.mpr huv), abs_of_nonneg (sub_nonneg.mpr huv')]
  have hq : 0 < ((cfMat w).q : ℝ) := cfMat_q_pos hw
  have hqle : ((cfMat w).qPrev : ℝ) ≤ ((cfMat w).q : ℝ) := by
    exact_mod_cast (cfMat_q_bounds w hw).2
  set q : ℝ := ((cfMat w).q : ℝ)
  set r : ℝ := ((cfMat w).qPrev : ℝ) / q
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hq.le
  have hr1 : r ≤ 1 := (div_le_one hq).mpr hqle
  have hqprev : ((cfMat w).qPrev : ℝ) = q * r := by
    simp only [r]; field_simp [hq.ne']
  have hd_u : 0 < 1 + r * u := by nlinarith
  have hd_v : 0 < 1 + r * v := by nlinarith
  have hd_u' : 0 < 1 + r * u' := by nlinarith
  have hd_v' : 0 < 1 + r * v' := by nlinarith
  have hfactor : ∀ x, q + ((cfMat w).qPrev : ℝ) * x = q * (1 + r * x) := fun x => by
    rw [hqprev]; ring
  rw [hfactor u, hfactor v, hfactor u', hfactor v']
  have hden1 : 0 < q * (1 + r * u) * (q * (1 + r * v)) := by positivity
  have hden2 : 0 < q * (1 + r * u') * (q * (1 + r * v')) := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
  have hbern :
      (K * (v' - u') * ((1 + r * u) * (1 + r * v)) -
          (v - u) * ((1 + r * u') * (1 + r * v'))) =
        (K * (v' - u') - (v - u)) * (1 - r) ^ 2 +
        (K * (v' - u') * (2 + u + v) - (v - u) * (2 + u' + v')) * (r * (1 - r)) +
        (K * (v' - u') * ((1 + u) * (1 + v)) - (v - u) * ((1 + u') * (1 + v'))) * r ^ 2 := by
    ring
  have hpoly : (v - u) * ((1 + r * u') * (1 + r * v')) ≤
      K * (v' - u') * ((1 + r * u) * (1 + r * v)) := by
    have ht1 : 0 ≤ (K * (v' - u') - (v - u)) * (1 - r) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have ht2 : 0 ≤ (K * (v' - u') * (2 + u + v) - (v - u) * (2 + u' + v')) * (r * (1 - r)) :=
      mul_nonneg (by linarith) (mul_nonneg hr0 (by linarith))
    have ht3 : 0 ≤ (K * (v' - u') * ((1 + u) * (1 + v)) - (v - u) * ((1 + u') * (1 + v'))) * r ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hmul := mul_le_mul_of_nonneg_left hpoly hq2
  linarith

/-- Length-`k` prefix `[a 0, …, a (k - 1)]` of an infinite digit sequence `a : ℕ → ℕ`. -/
def cfPrefix (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin k => a i)

theorem cfPrefix_length (a : ℕ → ℕ) (k : ℕ) : (cfPrefix a k).length = k := by
  simp [cfPrefix]

theorem cfPrefix_zero (a : ℕ → ℕ) : cfPrefix a 0 = [] := rfl

theorem cfPrefix_succ (a : ℕ → ℕ) (k : ℕ) :
    cfPrefix a (k + 1) = cfPrefix a k ++ [a k] := by
  apply List.ext_getElem
  · simp [cfPrefix]
  · intro i hi1 hi2
    simp only [cfPrefix, List.getElem_ofFn]
    by_cases h : i < k
    · rw [List.getElem_append_left (by simp [h])]
      simp
    · have hik : i = k := by simp [cfPrefix] at hi1; omega
      subst hik
      rw [List.getElem_append_right (by simp)]
      simp

theorem cfPrefix_add (a : ℕ → ℕ) (k m : ℕ) :
    cfPrefix a (k + m) = cfPrefix a k ++ cfPrefix (fun j => a (k + j)) m := by
  induction m with
  | zero => simp [cfPrefix_zero]
  | succ m ih =>
    rw [← Nat.add_assoc, cfPrefix_succ, ih, cfPrefix_succ, List.append_assoc]

theorem mem_cfPrefix_of_forall {a : ℕ → ℕ} {P : ℕ → Prop} (h : ∀ g, P (a g)) (k : ℕ) :
    ∀ d ∈ cfPrefix a k, P d := by
  intro d hd
  simp only [cfPrefix, List.mem_ofFn] at hd
  rcases hd with ⟨i, rfl⟩
  exact h i

/-- `k`-th convergent numerator `p_k` of an infinite digit sequence `a : ℕ → ℕ`. -/
def cfNum (a : ℕ → ℕ) (k : ℕ) : ℕ := (cfMat (cfPrefix a k)).p

/-- `k`-th convergent denominator `q_k` of an infinite digit sequence `a : ℕ → ℕ`. -/
def cfDen (a : ℕ → ℕ) (k : ℕ) : ℕ := (cfMat (cfPrefix a k)).q

theorem cfNum_zero (a : ℕ → ℕ) : cfNum a 0 = 0 := rfl

theorem cfDen_zero (a : ℕ → ℕ) : cfDen a 0 = 1 := rfl

theorem cfNum_one (a : ℕ → ℕ) : cfNum a 1 = 1 := by
  simp [cfNum, cfPrefix_succ, cfPrefix_zero, cfMat, CFMat.step, CFMat.mul, CFMat.id]

theorem cfDen_one (a : ℕ → ℕ) : cfDen a 1 = a 0 := by
  simp [cfDen, cfPrefix_succ, cfPrefix_zero, cfMat, CFMat.step, CFMat.mul, CFMat.id]

theorem cfMat_cfPrefix_succ_pPrev (a : ℕ → ℕ) (k : ℕ) :
    (cfMat (cfPrefix a (k + 1))).pPrev = cfNum a k := by
  rw [cfPrefix_succ, cfMat_concat]
  simp [CFMat.mul, CFMat.step, cfNum]

theorem cfMat_cfPrefix_succ_qPrev (a : ℕ → ℕ) (k : ℕ) :
    (cfMat (cfPrefix a (k + 1))).qPrev = cfDen a k := by
  rw [cfPrefix_succ, cfMat_concat]
  simp [CFMat.mul, CFMat.step, cfDen]

theorem cfNum_add_two (a : ℕ → ℕ) (k : ℕ) :
    cfNum a (k + 2) = a (k + 1) * cfNum a (k + 1) + cfNum a k := by
  unfold cfNum
  rw [cfPrefix_succ a (k + 1), cfMat_concat]
  simp only [CFMat.mul, CFMat.step, mul_one]
  rw [cfMat_cfPrefix_succ_pPrev]
  unfold cfNum
  ring

theorem cfDen_add_two (a : ℕ → ℕ) (k : ℕ) :
    cfDen a (k + 2) = a (k + 1) * cfDen a (k + 1) + cfDen a k := by
  unfold cfDen
  rw [cfPrefix_succ a (k + 1), cfMat_concat]
  simp only [CFMat.mul, CFMat.step, mul_one]
  rw [cfMat_cfPrefix_succ_qPrev]
  unfold cfDen
  ring

theorem cfDen_pos {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (k : ℕ) : 0 < (cfDen a k : ℝ) :=
  cfMat_q_pos (mem_cfPrefix_of_forall ha k)

theorem cfDen_ge_self {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) : ∀ k, k ≤ cfDen a k
  | 0 => by simp [cfDen_zero]
  | 1 => by rw [cfDen_one]; exact ha 0
  | k + 2 => by
    rw [cfDen_add_two]
    have h1 := cfDen_ge_self ha (k + 1)
    have h0 := cfDen_ge_self ha k
    have hpos : 1 ≤ cfDen a k := (cfMat_q_bounds _ (mem_cfPrefix_of_forall ha k)).1
    have ha1 : 1 ≤ a (k + 1) := ha (k + 1)
    have hmul : cfDen a (k + 1) ≤ a (k + 1) * cfDen a (k + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- **Golden-ratio lower bound on convergent denominators:**
`q_k ≥ φ^{k - 1}` for all `k ≥ 1`, where `φ = (1 + √5) / 2`. -/
theorem cfDen_ge_goldenRatio_pow (a : ℕ → ℕ) (ha : ∀ g, 1 ≤ a g) {k : ℕ} (hk : 1 ≤ k) :
    ((1 + Real.sqrt 5) / 2) ^ (k - 1) ≤ (cfDen a k : ℝ) := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hφ_sq : φ ^ 2 = φ + 1 := by rw [hφ]; linear_combination h5 / 4
  have hφ_lt_two : φ < 2 := by rw [hφ]; nlinarith
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 =>
      simp only [Nat.sub_self, pow_zero, cfDen_one]
      exact_mod_cast ha 0
    | 2 =>
      simp only [show 2 - 1 = 1 from rfl, pow_one]
      have h2 : cfDen a 2 = a 1 * a 0 + 1 := by
        rw [cfDen_add_two a 0, cfDen_one, cfDen_zero]
      have hge2 : 2 ≤ cfDen a 2 := by
        rw [h2]
        have := Nat.mul_le_mul (ha 1) (ha 0)
        omega
      have hge2R : (2 : ℝ) ≤ (cfDen a 2 : ℝ) := by exact_mod_cast hge2
      linarith
    | m + 3 =>
      have h1 := ih (m + 2) (by omega) (by omega)
      have h0 := ih (m + 1) (by omega) (by omega)
      have hrec : (cfDen a (m + 3) : ℝ) =
          (a (m + 2) : ℝ) * (cfDen a (m + 2) : ℝ) + (cfDen a (m + 1) : ℝ) := by
        exact_mod_cast cfDen_add_two a (m + 1)
      have haR : (1 : ℝ) ≤ (a (m + 2) : ℝ) := by exact_mod_cast ha (m + 2)
      have hden_nn : 0 ≤ (cfDen a (m + 2) : ℝ) := Nat.cast_nonneg _
      have hmul : (cfDen a (m + 2) : ℝ) ≤ (a (m + 2) : ℝ) * (cfDen a (m + 2) : ℝ) :=
        le_mul_of_one_le_left hden_nn haR
      have hpow : φ ^ (m + 2) = φ ^ (m + 1) + φ ^ m := by
        calc φ ^ (m + 2) = φ ^ m * φ ^ 2 := by rw [pow_add]
          _ = φ ^ m * (φ + 1) := by rw [hφ_sq]
          _ = φ ^ (m + 1) + φ ^ m := by rw [pow_succ]; ring
      simp only [show m + 3 - 1 = m + 2 from rfl]
      simp only [show m + 2 - 1 = m + 1 from rfl, show m + 1 - 1 = m from rfl] at h1 h0
      linarith

/-- Consecutive convergent difference:
`[0; a₀, …, a_k] - [0; a₀, …, a_{k-1}] = (-1)^k / (q_k q_{k+1})`. -/
theorem hallCFVal_cfPrefix_succ_sub {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (k : ℕ) :
    hallCFVal (cfPrefix a (k + 1)) - hallCFVal (cfPrefix a k) =
      (-1 : ℝ) ^ k / ((cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ)) := by
  have hw := mem_cfPrefix_of_forall ha k
  have hak : 0 < (a k : ℝ) := by exact_mod_cast ha k
  have hinv_nn : 0 ≤ (1 : ℝ) / (a k : ℝ) := by positivity
  have hstep : hallCFVal (cfPrefix a (k + 1)) = cfMobius (cfPrefix a k) (1 / (a k : ℝ)) := by
    rw [← cfMobius_zero, cfPrefix_succ, cfMobius_concat, add_zero]
  rw [hstep, ← cfMobius_zero, cfMobius_sub hw le_rfl hinv_nn, cfPrefix_length, sub_zero, mul_zero,
    add_zero]
  have hqnext : ((cfDen a (k + 1) : ℝ)) =
      (a k : ℝ) * ((cfMat (cfPrefix a k)).q : ℝ) + ((cfMat (cfPrefix a k)).qPrev : ℝ) := by
    unfold cfDen
    rw [cfPrefix_succ, cfMat_concat]
    simp only [CFMat.mul, CFMat.step, mul_one]
    push_cast
    ring
  have hqk : ((cfMat (cfPrefix a k)).q : ℝ) = (cfDen a k : ℝ) := rfl
  have hqk0 : (cfDen a k : ℝ) ≠ 0 := (cfDen_pos ha k).ne'
  have hqk1 : (cfDen a (k + 1) : ℝ) ≠ 0 := (cfDen_pos ha (k + 1)).ne'
  have hden2 : (cfDen a k : ℝ) + ((cfMat (cfPrefix a k)).qPrev : ℝ) * (1 / (a k : ℝ)) =
      (cfDen a (k + 1) : ℝ) / (a k : ℝ) := by
    rw [hqnext, hqk]
    field_simp [hak.ne']
  rw [hqk, hden2]
  field_simp [hak.ne', hqk0, hqk1]

private theorem hallCFVal_cfPrefix_even_step {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (n : ℕ) :
    hallCFVal (cfPrefix a (2 * n)) < hallCFVal (cfPrefix a (2 * n + 2)) ∧
      hallCFVal (cfPrefix a (2 * n + 2)) < hallCFVal (cfPrefix a (2 * n + 1)) := by
  have hw := mem_cfPrefix_of_forall ha (2 * n)
  have heven : Even (cfPrefix a (2 * n)).length := by
    rw [cfPrefix_length]; exact ⟨n, by omega⟩
  have h0 : hallCFVal (cfPrefix a (2 * n)) = cfMobius (cfPrefix a (2 * n)) 0 :=
    (cfMobius_zero _).symm
  have h1 : hallCFVal (cfPrefix a (2 * n + 1)) = cfMobius (cfPrefix a (2 * n)) (1 / (a (2 * n) : ℝ)) := by
    rw [← cfMobius_zero, cfPrefix_succ, cfMobius_concat, add_zero]
  have h2 : hallCFVal (cfPrefix a (2 * n + 2)) =
      cfMobius (cfPrefix a (2 * n)) (1 / ((a (2 * n) : ℝ) + 1 / (a (2 * n + 1) : ℝ))) := by
    rw [← cfMobius_zero, cfPrefix_succ, cfPrefix_succ, cfMobius_concat, cfMobius_concat, add_zero]
  have ha0 : 0 < (a (2 * n) : ℝ) := by exact_mod_cast ha (2 * n)
  have ha1 : 0 < (a (2 * n + 1) : ℝ) := by exact_mod_cast ha (2 * n + 1)
  have ht_pos : 0 < 1 / ((a (2 * n) : ℝ) + 1 / (a (2 * n + 1) : ℝ)) := by positivity
  have ht_lt : 1 / ((a (2 * n) : ℝ) + 1 / (a (2 * n + 1) : ℝ)) < 1 / (a (2 * n) : ℝ) := by
    exact one_div_lt_one_div_of_lt ha0 (by linarith [one_div_pos.mpr ha1])
  rw [h0, h1, h2]
  exact ⟨cfMobius_lt_of_even hw heven le_rfl ht_pos,
    cfMobius_lt_of_even hw heven ht_pos.le ht_lt⟩

private theorem hallCFVal_cfPrefix_odd_step {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (n : ℕ) :
    hallCFVal (cfPrefix a (2 * n + 2)) < hallCFVal (cfPrefix a (2 * n + 3)) ∧
      hallCFVal (cfPrefix a (2 * n + 3)) < hallCFVal (cfPrefix a (2 * n + 1)) := by
  have hw := mem_cfPrefix_of_forall ha (2 * n + 1)
  have hodd : Odd (cfPrefix a (2 * n + 1)).length := by
    rw [cfPrefix_length]; exact ⟨n, rfl⟩
  have h1 : hallCFVal (cfPrefix a (2 * n + 1)) = cfMobius (cfPrefix a (2 * n + 1)) 0 :=
    (cfMobius_zero _).symm
  have h2 : hallCFVal (cfPrefix a (2 * n + 2)) =
      cfMobius (cfPrefix a (2 * n + 1)) (1 / (a (2 * n + 1) : ℝ)) := by
    rw [← cfMobius_zero, cfPrefix_succ, cfMobius_concat, add_zero]
  have h3 : hallCFVal (cfPrefix a (2 * n + 3)) =
      cfMobius (cfPrefix a (2 * n + 1)) (1 / ((a (2 * n + 1) : ℝ) + 1 / (a (2 * n + 2) : ℝ))) := by
    rw [← cfMobius_zero, cfPrefix_succ, cfPrefix_succ, cfMobius_concat, cfMobius_concat, add_zero]
  have ha1 : 0 < (a (2 * n + 1) : ℝ) := by exact_mod_cast ha (2 * n + 1)
  have ha2 : 0 < (a (2 * n + 2) : ℝ) := by exact_mod_cast ha (2 * n + 2)
  have ht_pos : 0 < 1 / ((a (2 * n + 1) : ℝ) + 1 / (a (2 * n + 2) : ℝ)) := by positivity
  have ht_lt : 1 / ((a (2 * n + 1) : ℝ) + 1 / (a (2 * n + 2) : ℝ)) < 1 / (a (2 * n + 1) : ℝ) :=
    one_div_lt_one_div_of_lt ha1 (by linarith [one_div_pos.mpr ha2])
  rw [h1, h2, h3]
  exact ⟨cfMobius_lt_of_odd hw hodd ht_pos.le ht_lt,
    cfMobius_lt_of_odd hw hodd le_rfl ht_pos⟩

theorem hallCFVal_cfPrefix_even_strictMono {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) :
    StrictMono (fun n => hallCFVal (cfPrefix a (2 * n))) :=
  strictMono_nat_of_lt_succ fun n => by
    simpa [Nat.mul_succ] using (hallCFVal_cfPrefix_even_step ha n).1

theorem hallCFVal_cfPrefix_odd_strictAnti {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) :
    StrictAnti (fun n => hallCFVal (cfPrefix a (2 * n + 1))) :=
  strictAnti_nat_of_succ_lt fun n => by
    simpa [Nat.mul_succ] using (hallCFVal_cfPrefix_odd_step ha n).2

theorem hallCFVal_cfPrefix_even_lt_odd {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (m n : ℕ) :
    hallCFVal (cfPrefix a (2 * m)) < hallCFVal (cfPrefix a (2 * n + 1)) := by
  have h1 : hallCFVal (cfPrefix a (2 * m)) ≤ hallCFVal (cfPrefix a (2 * max m n)) :=
    (hallCFVal_cfPrefix_even_strictMono ha).monotone (le_max_left m n)
  have h2 : hallCFVal (cfPrefix a (2 * max m n)) < hallCFVal (cfPrefix a (2 * max m n + 1)) :=
    (hallCFVal_cfPrefix_even_step ha (max m n)).1.trans (hallCFVal_cfPrefix_even_step ha (max m n)).2
  have h3 : hallCFVal (cfPrefix a (2 * max m n + 1)) ≤ hallCFVal (cfPrefix a (2 * n + 1)) :=
    (hallCFVal_cfPrefix_odd_strictAnti ha).antitone (le_max_right m n)
  linarith

/-- Value `[0; a₀, a₁, a₂, …]` of an infinite regular continued fraction, defined as the supremum
of its even convergents. -/
noncomputable def cfInf (a : ℕ → ℕ) : ℝ :=
  ⨆ n, hallCFVal (cfPrefix a (2 * n))

theorem bddAbove_hallCFVal_even {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) :
    BddAbove (range fun n => hallCFVal (cfPrefix a (2 * n))) :=
  ⟨hallCFVal (cfPrefix a 1), by
    rintro _ ⟨n, rfl⟩
    exact (hallCFVal_cfPrefix_even_lt_odd ha n 0).le⟩

theorem hallCFVal_cfPrefix_even_lt_cfInf {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (n : ℕ) :
    hallCFVal (cfPrefix a (2 * n)) < cfInf a :=
  lt_of_lt_of_le (hallCFVal_cfPrefix_even_strictMono ha (Nat.lt_succ_self n))
    (le_ciSup (bddAbove_hallCFVal_even ha) (n + 1))

theorem cfInf_lt_hallCFVal_cfPrefix_odd {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (n : ℕ) :
    cfInf a < hallCFVal (cfPrefix a (2 * n + 1)) := by
  have hle : cfInf a ≤ hallCFVal (cfPrefix a (2 * (n + 1) + 1)) :=
    ciSup_le fun m => (hallCFVal_cfPrefix_even_lt_odd ha m (n + 1)).le
  exact lt_of_le_of_lt hle (hallCFVal_cfPrefix_odd_strictAnti ha (Nat.lt_succ_self n))

theorem cfInf_mem_Ioo_zero_one {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) :
    0 < cfInf a ∧ cfInf a < 1 := by
  have h0 : 0 < cfInf a := by
    have := hallCFVal_cfPrefix_even_lt_cfInf ha 0
    simpa [cfPrefix_zero, hallCFVal] using this
  have h1 : cfInf a < 1 := by
    have hlt := cfInf_lt_hallCFVal_cfPrefix_odd ha 0
    have hval : hallCFVal (cfPrefix a 1) = 1 / (a 0 : ℝ) := by
      simp [cfPrefix_succ, cfPrefix_zero, hallCFVal]
    have ha0 : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast ha 0
    have hle : 1 / (a 0 : ℝ) ≤ 1 := div_le_one_of_le₀ ha0 (by linarith)
    linarith
  exact ⟨h0, h1⟩

/-- **Standard convergent approximation bound:** for every `k : ℕ`,
`|cfInf a - [0; a₀, …, a_{k-1}]| < 1 / (q_k q_{k+1})`. -/
theorem abs_cfInf_sub_hallCFVal_lt_inv_mul {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (k : ℕ) :
    |cfInf a - hallCFVal (cfPrefix a k)| < 1 / ((cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ)) := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have hlo := hallCFVal_cfPrefix_even_lt_cfInf ha n
    have hhi := cfInf_lt_hallCFVal_cfPrefix_odd ha n
    have hdiff := hallCFVal_cfPrefix_succ_sub ha (2 * n)
    have hsign : (-1 : ℝ) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by omega⟩
    rw [hsign] at hdiff
    rw [abs_of_pos (sub_pos.mpr hlo)]
    linarith
  · have hhi := cfInf_lt_hallCFVal_cfPrefix_odd ha n
    have hlo : hallCFVal (cfPrefix a (2 * n + 1 + 1)) < cfInf a := by
      simpa [Nat.mul_succ] using hallCFVal_cfPrefix_even_lt_cfInf ha (n + 1)
    have hdiff := hallCFVal_cfPrefix_succ_sub ha (2 * n + 1)
    have hsign : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    rw [hsign, neg_div] at hdiff
    rw [abs_of_neg (sub_neg.mpr hhi)]
    linarith

/-- **Exponential convergent approximation bound (`eq:cf-error`):** for every `k ≥ 1`,
`|cfInf a - [0; a₀, …, a_{k-1}]| < (1 / 2)^(k - 1)`. -/
theorem abs_cfInf_sub_hallCFVal_lt {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) {k : ℕ} (hk : 1 ≤ k) :
    |cfInf a - hallCFVal (cfPrefix a k)| < (1 / 2 : ℝ) ^ (k - 1) := by
  have hlt := abs_cfInf_sub_hallCFVal_lt_inv_mul ha k
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hφ_gt_one : 1 < φ := by rw [hφ]; nlinarith
  have hφ_sq_gt_two : 2 < φ ^ 2 := by rw [hφ]; nlinarith
  have hqk := cfDen_ge_goldenRatio_pow a ha hk
  have hqk1 := cfDen_ge_goldenRatio_pow a ha (by omega : 1 ≤ k + 1)
  simp only [Nat.add_sub_cancel] at hqk1
  have hprod_ge : (2 : ℝ) ^ (k - 1) ≤ (cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ) := by
    have h1 : φ ^ (k - 1) * φ ^ k ≤ (cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ) :=
      mul_le_mul hqk hqk1 (pow_nonneg (by linarith) _) (cfDen_pos ha k).le
    have h2 : φ ^ (k - 1) * φ ^ k = φ * (φ ^ 2) ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rhs; rw [hk', pow_succ]
      rw [← mul_assoc, ← mul_pow, ← sq]
      ring
    have h3 : (2 : ℝ) ^ (k - 1) ≤ (φ ^ 2) ^ (k - 1) :=
      pow_le_pow_left₀ (by norm_num) hφ_sq_gt_two.le (k - 1)
    have h4 : (2 : ℝ) ^ (k - 1) ≤ φ * (φ ^ 2) ^ (k - 1) :=
      h3.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) _) hφ_gt_one.le)
    linarith
  have hinv_le : 1 / ((cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ)) ≤ (1 / 2 : ℝ) ^ (k - 1) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) hprod_ge
  exact hlt.trans_le hinv_le

/-- The finite convergents `[0; a₀, …, a_{k-1}]` converge to `cfInf a`. -/
theorem tendsto_hallCFVal_cfInf {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) :
    Tendsto (fun k => hallCFVal (cfPrefix a k)) atTop (𝓝 (cfInf a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hlt := abs_cfInf_sub_hallCFVal_lt_inv_mul ha k
  rw [Real.dist_eq, abs_sub_comm]
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hqk : (k : ℝ) ≤ (cfDen a k : ℝ) := by exact_mod_cast cfDen_ge_self ha k
  have hqk1 : (1 : ℝ) ≤ (cfDen a (k + 1) : ℝ) := by
    exact_mod_cast (cfMat_q_bounds _ (mem_cfPrefix_of_forall ha (k + 1))).1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hprod : (k : ℝ) ≤ (cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ) :=
    hqk.trans (le_mul_of_one_le_right (by linarith) hqk1)
  have h1 : 1 / ((cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ)) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos hprod
  have h2 : 1 / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have hN' : 1 / ε < (k : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hkN)
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  exact hlt.trans_le h1 |>.trans h2

/-- Fundamental nesting identity: `cfInf a = cfMobius (cfPrefix a k) (cfInf (fun j => a (k + j)))`. -/
theorem cfInf_eq_cfMobius {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g) (k : ℕ) :
    cfInf a = cfMobius (cfPrefix a k) (cfInf (fun j => a (k + j))) := by
  have ha_shift : ∀ j, 1 ≤ a (k + j) := fun j => ha (k + j)
  have hadd : Tendsto (fun m => k + m) atTop atTop := by
    simpa [add_comm] using tendsto_add_atTop_nat k
  have hlim1 : Tendsto (fun m => hallCFVal (cfPrefix a (k + m))) atTop (𝓝 (cfInf a)) :=
    (tendsto_hallCFVal_cfInf ha).comp hadd
  have htail : Tendsto (fun m => hallCFVal (cfPrefix (fun j => a (k + j)) m)) atTop
      (𝓝 (cfInf (fun j => a (k + j)))) := tendsto_hallCFVal_cfInf ha_shift
  have hw := mem_cfPrefix_of_forall ha k
  set t₀ := cfInf (fun j => a (k + j))
  have ht₀_nn : 0 ≤ t₀ := (cfInf_mem_Ioo_zero_one ha_shift).1.le
  have hden₀ : ((cfMat (cfPrefix a k)).q : ℝ) + ((cfMat (cfPrefix a k)).qPrev : ℝ) * t₀ ≠ 0 :=
    (cfMat_denom_pos hw ht₀_nn).ne'
  have hcont : ContinuousAt
      (fun t => (((cfMat (cfPrefix a k)).p : ℝ) + ((cfMat (cfPrefix a k)).pPrev : ℝ) * t) /
        (((cfMat (cfPrefix a k)).q : ℝ) + ((cfMat (cfPrefix a k)).qPrev : ℝ) * t)) t₀ := by
    fun_prop (disch := exact hden₀)
  have hlim2 : Tendsto
      (fun m => cfMobius (cfPrefix a k) (hallCFVal (cfPrefix (fun j => a (k + j)) m)))
      atTop (𝓝 (cfMobius (cfPrefix a k) t₀)) := by
    have hcomp := hcont.tendsto.comp htail
    rw [cfMobius_eq_div _ hw ht₀_nn]
    refine hcomp.congr fun m => ?_
    have hm_nn : 0 ≤ hallCFVal (cfPrefix (fun j => a (k + j)) m) := by
      have h0 : (0 : ℝ) = hallCFVal (cfPrefix (fun j => a (k + j)) 0) := rfl
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · rw [h0]; exact (hallCFVal_cfPrefix_even_strictMono ha_shift).monotone (Nat.zero_le n)
      · rw [h0]; exact (hallCFVal_cfPrefix_even_lt_odd ha_shift 0 n).le
    exact (cfMobius_eq_div _ hw hm_nn).symm
  have hlim2' : Tendsto (fun m => hallCFVal (cfPrefix a (k + m))) atTop
      (𝓝 (cfMobius (cfPrefix a k) t₀)) := by
    refine hlim2.congr fun m => ?_
    symm
    rw [← cfMobius_zero, cfPrefix_add, cfMobius_append, cfMobius_zero]
  exact tendsto_nhds_unique hlim1 hlim2'

/-! ### Part 3: Marshall Hall's sumset theorem `G(4) + G(4) = [√2 - 1, 4(√2 - 1)]` -/

/-- Left endpoint `(√2 - 1) / 2 = [0; 4, 1, 4, 1, …]` of Hall's Cantor set `G(4)`. -/
noncomputable def hallMin : ℝ := (Real.sqrt 2 - 1) / 2

/-- Right endpoint `2 (√2 - 1) = [0; 1, 4, 1, 4, …]` of Hall's Cantor set `G(4)`. -/
noncomputable def hallMax : ℝ := 2 * (Real.sqrt 2 - 1)

/-- Marshall Hall's Cantor set `G(4) = {[0; a₀, a₁, …] : a_g ∈ {1, 2, 3, 4}}`. -/
def hallG4 : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ g, 1 ≤ a g ∧ a g ≤ 4) ∧ cfInf a = x}

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt_two_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [sqrt_two_sq]

theorem sqrt_two_bounds : 1414 / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < 1415 / 1000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem hallMin_pos : 0 < hallMin := by
  unfold hallMin; linarith [sqrt_two_bounds.1]

theorem hallMin_lt_hallMax : hallMin < hallMax := by
  unfold hallMin hallMax; linarith [sqrt_two_bounds.1]

theorem one_div_one_add_hallMin : 1 / (1 + hallMin) = hallMax := by
  unfold hallMin hallMax
  have hne : (1 : ℝ) + (Real.sqrt 2 - 1) / 2 ≠ 0 := by linarith [sqrt_two_bounds.1]
  rw [div_eq_iff hne]
  nlinarith [sqrt_two_sq]

theorem one_div_four_add_hallMax : 1 / (4 + hallMax) = hallMin := by
  unfold hallMin hallMax
  have hne : (4 : ℝ) + 2 * (Real.sqrt 2 - 1) ≠ 0 := by linarith [sqrt_two_bounds.1]
  rw [div_eq_iff hne]
  nlinarith [sqrt_two_sq]

theorem cfMobius_mem_hallIcc {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d ∧ d ≤ 4)
    {t : ℝ} (ht : t ∈ Icc hallMin hallMax) :
    cfMobius w t ∈ Icc hallMin hallMax := by
  induction w with
  | nil => exact ht
  | cons a rest ih =>
    have ha := hw a List.mem_cons_self
    have hr := ih (fun d hd => hw d (List.mem_cons_of_mem a hd))
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha4 : (a : ℝ) ≤ 4 := by exact_mod_cast ha.2
    have hlo_pos : 0 < 1 + hallMin := by linarith [hallMin_pos]
    have hden_pos : 0 < (a : ℝ) + cfMobius rest t := by linarith [hr.1, hallMin_pos]
    simp only [cfMobius, mem_Icc]
    constructor
    · rw [← one_div_four_add_hallMax]
      exact one_div_le_one_div_of_le hden_pos (by linarith [hr.2])
    · rw [← one_div_one_add_hallMin]
      exact one_div_le_one_div_of_le hlo_pos (by linarith [hr.1])

theorem cfInf_mem_hallIcc {a : ℕ → ℕ} (ha : ∀ g, 1 ≤ a g ∧ a g ≤ 4) :
    cfInf a ∈ Icc hallMin hallMax := by
  have hpos : ∀ g, 1 ≤ a g := fun g => (ha g).1
  have hseq : ∀ k, cfMobius (cfPrefix a k) hallMin ∈ Icc hallMin hallMax := fun k =>
    cfMobius_mem_hallIcc (mem_cfPrefix_of_forall ha k) ⟨le_rfl, hallMin_lt_hallMax.le⟩
  have hdiff_zero : Tendsto (fun k => |cfMobius (cfPrefix a k) hallMin - hallCFVal (cfPrefix a k)|)
      atTop (𝓝 0) := by
    have hbound : ∀ k, |cfMobius (cfPrefix a k) hallMin - hallCFVal (cfPrefix a k)| ≤
        hallMin / ((cfDen a k : ℝ) ^ 2) := by
      intro k
      have hw := mem_cfPrefix_of_forall hpos k
      rw [← cfMobius_zero, abs_cfMobius_sub hw le_rfl hallMin_pos.le, sub_zero,
        abs_of_pos hallMin_pos, mul_zero, add_zero]
      have hq : 0 < (cfDen a k : ℝ) := cfDen_pos hpos k
      have hqp : 0 ≤ ((cfMat (cfPrefix a k)).qPrev : ℝ) := Nat.cast_nonneg _
      have hqpm : 0 ≤ ((cfMat (cfPrefix a k)).qPrev : ℝ) * hallMin :=
        mul_nonneg hqp hallMin_pos.le
      have hden_ge : (cfDen a k : ℝ) ^ 2 ≤
          ((cfMat (cfPrefix a k)).q : ℝ) *
            (((cfMat (cfPrefix a k)).q : ℝ) + ((cfMat (cfPrefix a k)).qPrev : ℝ) * hallMin) := by
        change (cfDen a k : ℝ) ^ 2 ≤ (cfDen a k : ℝ) *
          ((cfDen a k : ℝ) + ((cfMat (cfPrefix a k)).qPrev : ℝ) * hallMin)
        nlinarith
      exact div_le_div_of_nonneg_left hallMin_pos.le (sq_pos_of_pos hq) hden_ge
    have h0 : Tendsto (fun k => hallMin / ((cfDen a k : ℝ) ^ 2)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (hallMin / ε)
      refine ⟨max N 1, fun k hk => ?_⟩
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
      have hkN : N ≤ k := le_trans (le_max_left N 1) hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hqk : (k : ℝ) ≤ (cfDen a k : ℝ) := by exact_mod_cast cfDen_ge_self hpos k
      have hsq : (k : ℝ) ≤ (cfDen a k : ℝ) ^ 2 := by
        have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hallMin_pos (sq_pos_of_pos (cfDen_pos hpos k)))]
      calc hallMin / (cfDen a k : ℝ) ^ 2 ≤ hallMin / (k : ℝ) :=
            div_le_div_of_nonneg_left hallMin_pos.le hk_pos hsq
        _ < ε := by
            rw [div_lt_iff₀ hk_pos]
            have hN' : hallMin / ε < (k : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hkN)
            have := (div_lt_iff₀ hε).mp hN'
            linarith
    exact squeeze_zero (fun _ => abs_nonneg _) hbound h0
  have hlim : Tendsto (fun k => cfMobius (cfPrefix a k) hallMin) atTop (𝓝 (cfInf a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_hallCFVal_cfInf hpos) (ε / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
    have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq] at h1 ⊢
    rw [Real.dist_eq, sub_zero, abs_abs] at h2
    have htri := abs_sub_le (cfMobius (cfPrefix a k) hallMin) (hallCFVal (cfPrefix a k)) (cfInf a)
    linarith
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hseq)

/-- Every element of `G(4)` lies in `[hallMin, hallMax]`. -/
theorem hallG4_subset_Icc : hallG4 ⊆ Icc hallMin hallMax := by
  rintro x ⟨a, ha, rfl⟩
  exact cfInf_mem_hallIcc ha

section HallTreeEndpoints

/-! Exact `ℚ(√2)` normal forms for the 16 sub-cylinder endpoints of `G(4)`. -/

private theorem hall_u4_eq : 1 / (4 + hallMin) = 14 / 47 - 2 / 47 * Real.sqrt 2 := by
  unfold hallMin
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (4 : ℝ) + (Real.sqrt 2 - 1) / 2 ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_l3_eq : 1 / (3 + hallMax) = -1 / 7 + 2 / 7 * Real.sqrt 2 := by
  unfold hallMax
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (3 : ℝ) + 2 * (Real.sqrt 2 - 1) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_u3_eq : 1 / (3 + hallMin) = 10 / 23 - 2 / 23 * Real.sqrt 2 := by
  unfold hallMin
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (3 : ℝ) + (Real.sqrt 2 - 1) / 2 ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_l2_eq : 1 / (2 + hallMax) = Real.sqrt 2 / 4 := by
  unfold hallMax
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (2 : ℝ) + 2 * (Real.sqrt 2 - 1) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_u2_eq : 1 / (2 + hallMin) = 6 / 7 - 2 / 7 * Real.sqrt 2 := by
  unfold hallMin
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (2 : ℝ) + (Real.sqrt 2 - 1) / 2 ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_l1_eq : 1 / (1 + hallMax) = 1 / 7 + 2 / 7 * Real.sqrt 2 := by
  unfold hallMax
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (1 : ℝ) + 2 * (Real.sqrt 2 - 1) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv1_l1_eq :
    1 / (1 + 1 / (1 + hallMax)) = 1 - Real.sqrt 2 / 4 := by
  rw [hall_l1_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (1 : ℝ) + (1 / 7 + 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv1_u2_eq :
    1 / (1 + 1 / (2 + hallMin)) = 13 / 23 + 2 / 23 * Real.sqrt 2 := by
  rw [hall_u2_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.2] : (1 : ℝ) + (6 / 7 - 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv2_l1_eq :
    1 / (2 + 1 / (1 + hallMax)) = 15 / 31 - 2 / 31 * Real.sqrt 2 := by
  rw [hall_l1_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (2 : ℝ) + (1 / 7 + 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv2_u2_eq :
    1 / (2 + 1 / (2 + hallMin)) = 5 / 14 + 1 / 28 * Real.sqrt 2 := by
  rw [hall_u2_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.2] : (2 : ℝ) + (6 / 7 - 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv3_l1_eq :
    1 / (3 + 1 / (1 + hallMax)) = 11 / 34 - 1 / 34 * Real.sqrt 2 := by
  rw [hall_l1_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (3 : ℝ) + (1 / 7 + 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv3_u2_eq :
    1 / (3 + 1 / (2 + hallMin)) = 27 / 103 + 2 / 103 * Real.sqrt 2 := by
  rw [hall_u2_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.2] : (3 : ℝ) + (6 / 7 - 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv4_l1_eq :
    1 / (4 + 1 / (1 + hallMax)) = 29 / 119 - 2 / 119 * Real.sqrt 2 := by
  rw [hall_l1_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.1] : (4 : ℝ) + (1 / 7 + 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

private theorem hall_inv4_u2_eq :
    1 / (4 + 1 / (2 + hallMin)) = 17 / 82 + 1 / 82 * Real.sqrt 2 := by
  rw [hall_u2_eq]
  rw [div_eq_iff (by linarith [sqrt_two_bounds.2] : (4 : ℝ) + (6 / 7 - 2 / 7 * Real.sqrt 2) ≠ 0)]
  nlinarith [sqrt_two_sq]

end HallTreeEndpoints

/-- Valid finite prefix word with digits in `{1, 2, 3, 4}`. -/
abbrev HallWord := {w : List ℕ // ∀ d ∈ w, 1 ≤ d ∧ d ≤ 4}

/-- Node of the 3-stage Hall subdivision tree: a valid digit prefix together with a stage
`s ∈ Fin 3` tracking which of the three gaps `G₁₂, G₂₃, G₃₄` is split next. -/
abbrev HallNode := HallWord × Fin 3

/-- Append a valid digit `d ∈ {1, 2, 3, 4}` to a `HallWord`. -/
def HallWord.snoc (w : HallWord) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) : HallWord :=
  ⟨w.1 ++ [d], fun c hc => by
    rcases List.mem_append.mp hc with h | h
    · exact w.2 c h
    · simp only [List.mem_singleton] at h; subst h; exact hd⟩

/-- Untransformed left endpoint of a stage inside `[hallMin, hallMax]`. -/
noncomputable def hallStageLo : Fin 3 → ℝ
  | ⟨0, _⟩ => hallMin
  | ⟨1, _⟩ => hallMin
  | ⟨2, _⟩ => hallMin

/-- Untransformed right endpoint of a stage inside `[hallMin, hallMax]`. -/
noncomputable def hallStageHi : Fin 3 → ℝ
  | ⟨0, _⟩ => hallMax
  | ⟨1, _⟩ => 1 / (2 + hallMin)
  | ⟨2, _⟩ => 1 / (3 + hallMin)

/-- Smaller-`t` child of a Hall node before orientation flip. -/
def hallInnerLow : HallNode → HallNode
  | (w, ⟨0, _⟩) => (w, ⟨1, by omega⟩)
  | (w, ⟨1, _⟩) => (w, ⟨2, by omega⟩)
  | (w, ⟨2, _⟩) => (w.snoc 4 ⟨by omega, by omega⟩, ⟨0, by omega⟩)

/-- Larger-`t` child of a Hall node before orientation flip. -/
def hallInnerHigh : HallNode → HallNode
  | (w, ⟨0, _⟩) => (w.snoc 1 ⟨by omega, by omega⟩, ⟨0, by omega⟩)
  | (w, ⟨1, _⟩) => (w.snoc 2 ⟨by omega, by omega⟩, ⟨0, by omega⟩)
  | (w, ⟨2, _⟩) => (w.snoc 3 ⟨by omega, by omega⟩, ⟨0, by omega⟩)

/-- The Hall binary interval tree on `HallNode`, accounting for the orientation flip of `cfMobius w`
at odd word lengths. -/
noncomputable def hallTree : GapMonotoneTree HallNode where
  root := (⟨[], fun _ h => by simp at h⟩, ⟨0, by omega⟩)
  child := fun ⟨w, s⟩ b =>
    if w.1.length % 2 = 0 then
      if b then hallInnerHigh (w, s) else hallInnerLow (w, s)
    else
      if b then hallInnerLow (w, s) else hallInnerHigh (w, s)
  lo := fun ⟨w, s⟩ =>
    if w.1.length % 2 = 0 then
      cfMobius w.1 (hallStageLo s)
    else
      cfMobius w.1 (hallStageHi s)
  hi := fun ⟨w, s⟩ =>
    if w.1.length % 2 = 0 then
      cfMobius w.1 (hallStageHi s)
    else
      cfMobius w.1 (hallStageLo s)

section HallTreeVerification

private theorem hallTree_child_mem (w : HallWord) (s : Fin 3) (b : Bool) :
    hallTree.child (w, s) b = hallInnerLow (w, s) ∨
      hallTree.child (w, s) b = hallInnerHigh (w, s) := by
  dsimp only [hallTree]
  split_ifs <;> simp

private theorem hallStage_bounds (s : Fin 3) :
    0 ≤ hallStageLo s ∧ hallStageLo s < hallStageHi s := by
  fin_cases s
  · exact ⟨hallMin_pos.le, hallMin_lt_hallMax⟩
  · refine ⟨hallMin_pos.le, ?_⟩
    simp only [hallStageLo, hallStageHi]
    rw [hall_u2_eq, hallMin]
    linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]
  · refine ⟨hallMin_pos.le, ?_⟩
    simp only [hallStageLo, hallStageHi]
    rw [hall_u3_eq, hallMin]
    linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

private theorem hallTree_len_eq (w : HallWord) (s : Fin 3) :
    hallTree.len (w, s) = |cfMobius w.1 (hallStageHi s) - cfMobius w.1 (hallStageLo s)| := by
  have hw : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
  obtain ⟨h0, hlt⟩ := hallStage_bounds s
  unfold GapMonotoneTree.len hallTree
  by_cases hp : w.1.length % 2 = 0
  · simp only [hp, ↓reduceIte]
    have heven : Even w.1.length := Nat.even_iff.mpr hp
    exact (abs_of_pos (sub_pos.mpr (cfMobius_lt_of_even hw heven h0 hlt))).symm
  · simp only [hp, ↓reduceIte]
    have hodd : Odd w.1.length := Nat.odd_iff.mpr (by omega)
    have hlt' := cfMobius_lt_of_odd hw hodd h0 hlt
    rw [abs_of_neg (sub_neg.mpr hlt')]
    ring

private theorem hallTree_len_snoc (w : HallWord) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) :
    hallTree.len (w.snoc d hd, ⟨0, by omega⟩) =
      |cfMobius w.1 (1 / ((d : ℝ) + hallMin)) - cfMobius w.1 (1 / ((d : ℝ) + hallMax))| := by
  rw [hallTree_len_eq]
  simp only [HallWord.snoc, hallStageLo, hallStageHi, cfMobius_concat]
  rw [abs_sub_comm]

private theorem hallTree_lo_snoc_even {w : HallWord} (hp : w.1.length % 2 = 0)
    (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) :
    hallTree.lo (w.snoc d hd, ⟨0, by omega⟩) = cfMobius w.1 (1 / ((d : ℝ) + hallMax)) := by
  have hp' : ¬ (w.1 ++ [d]).length % 2 = 0 := by simp; omega
  dsimp only [hallTree, HallWord.snoc]
  simp only [hp', ↓reduceIte, hallStageHi, cfMobius_concat]

private theorem hallTree_hi_snoc_even {w : HallWord} (hp : w.1.length % 2 = 0)
    (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) :
    hallTree.hi (w.snoc d hd, ⟨0, by omega⟩) = cfMobius w.1 (1 / ((d : ℝ) + hallMin)) := by
  have hp' : ¬ (w.1 ++ [d]).length % 2 = 0 := by simp; omega
  dsimp only [hallTree, HallWord.snoc]
  simp only [hp', ↓reduceIte, hallStageLo, cfMobius_concat]

private theorem hallTree_lo_snoc_odd {w : HallWord} (hp : ¬ w.1.length % 2 = 0)
    (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) :
    hallTree.lo (w.snoc d hd, ⟨0, by omega⟩) = cfMobius w.1 (1 / ((d : ℝ) + hallMin)) := by
  have hp' : (w.1 ++ [d]).length % 2 = 0 := by simp; omega
  dsimp only [hallTree, HallWord.snoc]
  simp only [hp', ↓reduceIte, hallStageLo, cfMobius_concat]

private theorem hallTree_hi_snoc_odd {w : HallWord} (hp : ¬ w.1.length % 2 = 0)
    (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) :
    hallTree.hi (w.snoc d hd, ⟨0, by omega⟩) = cfMobius w.1 (1 / ((d : ℝ) + hallMax)) := by
  have hp' : (w.1 ++ [d]).length % 2 = 0 := by simp; omega
  dsimp only [hallTree, HallWord.snoc]
  simp only [hp', ↓reduceIte, hallStageHi, cfMobius_concat]

private theorem hallTree_gap_eq (w : HallWord) (s : Fin 3) :
    hallTree.gap (w, s) =
      match s with
      | ⟨0, _⟩ => |cfMobius w.1 (1 / (1 + hallMax)) - cfMobius w.1 (1 / (2 + hallMin))|
      | ⟨1, _⟩ => |cfMobius w.1 (1 / (2 + hallMax)) - cfMobius w.1 (1 / (3 + hallMin))|
      | ⟨2, _⟩ => |cfMobius w.1 (1 / (3 + hallMax)) - cfMobius w.1 (1 / (4 + hallMin))| := by
  have hw : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
  have hu2_nn : 0 ≤ 1 / (2 + hallMin) := by rw [hall_u2_eq]; linarith [sqrt_two_bounds.2]
  have hu2_lt_l1 : 1 / (2 + hallMin) < 1 / (1 + hallMax) := by
    rw [hall_u2_eq, hall_l1_eq]; linarith [sqrt_two_bounds.1]
  have hu3_nn : 0 ≤ 1 / (3 + hallMin) := by rw [hall_u3_eq]; linarith [sqrt_two_bounds.2]
  have hu3_lt_l2 : 1 / (3 + hallMin) < 1 / (2 + hallMax) := by
    rw [hall_u3_eq, hall_l2_eq]; linarith [sqrt_two_bounds.1]
  have hu4_nn : 0 ≤ 1 / (4 + hallMin) := by rw [hall_u4_eq]; linarith [sqrt_two_bounds.2]
  have hu4_lt_l3 : 1 / (4 + hallMin) < 1 / (3 + hallMax) := by
    rw [hall_u4_eq, hall_l3_eq]; linarith [sqrt_two_bounds.1]
  unfold GapMonotoneTree.gap
  by_cases hp : w.1.length % 2 = 0
  · have heven : Even w.1.length := Nat.even_iff.mpr hp
    have hchT : hallTree.child (w, s) true = hallInnerHigh (w, s) := by
      dsimp only [hallTree]; simp only [hp, ↓reduceIte]
    have hchF : hallTree.child (w, s) false = hallInnerLow (w, s) := by
      dsimp only [hallTree]; simp only [hp, ↓reduceIte, Bool.false_eq_true]
    rw [hchT, hchF]
    fin_cases s
    · simp only [hallInnerHigh, hallInnerLow, hallTree_lo_snoc_even hp, Nat.cast_one]
      have hhi : hallTree.hi (w, ⟨1, by omega⟩) = cfMobius w.1 (1 / (2 + hallMin)) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      rw [hhi]
      exact (abs_of_pos (sub_pos.mpr (cfMobius_lt_of_even hw heven hu2_nn hu2_lt_l1))).symm
    · simp only [hallInnerHigh, hallInnerLow, hallTree_lo_snoc_even hp, Nat.cast_ofNat]
      have hhi : hallTree.hi (w, ⟨2, by omega⟩) = cfMobius w.1 (1 / (3 + hallMin)) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      rw [hhi]
      exact (abs_of_pos (sub_pos.mpr (cfMobius_lt_of_even hw heven hu3_nn hu3_lt_l2))).symm
    · simp only [hallInnerHigh, hallInnerLow, hallTree_lo_snoc_even hp, hallTree_hi_snoc_even hp,
        Nat.cast_ofNat]
      exact (abs_of_pos (sub_pos.mpr (cfMobius_lt_of_even hw heven hu4_nn hu4_lt_l3))).symm
  · have hodd : Odd w.1.length := Nat.odd_iff.mpr (by omega)
    have hchT : hallTree.child (w, s) true = hallInnerLow (w, s) := by
      dsimp only [hallTree]; simp only [hp, ↓reduceIte]
    have hchF : hallTree.child (w, s) false = hallInnerHigh (w, s) := by
      dsimp only [hallTree]; simp only [hp, ↓reduceIte, Bool.false_eq_true]
    rw [hchT, hchF]
    fin_cases s
    · simp only [hallInnerHigh, hallInnerLow, hallTree_hi_snoc_odd hp, Nat.cast_one]
      have hlo : hallTree.lo (w, ⟨1, by omega⟩) = cfMobius w.1 (1 / (2 + hallMin)) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      rw [hlo]
      have h := cfMobius_lt_of_odd hw hodd hu2_nn hu2_lt_l1
      rw [abs_of_neg (sub_neg.mpr h)]; ring
    · simp only [hallInnerHigh, hallInnerLow, hallTree_hi_snoc_odd hp, Nat.cast_ofNat]
      have hlo : hallTree.lo (w, ⟨2, by omega⟩) = cfMobius w.1 (1 / (3 + hallMin)) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      rw [hlo]
      have h := cfMobius_lt_of_odd hw hodd hu3_nn hu3_lt_l2
      rw [abs_of_neg (sub_neg.mpr h)]; ring
    · simp only [hallInnerHigh, hallInnerLow, hallTree_lo_snoc_odd hp, hallTree_hi_snoc_odd hp,
        Nat.cast_ofNat]
      have h := cfMobius_lt_of_odd hw hodd hu4_nn hu4_lt_l3
      rw [abs_of_neg (sub_neg.mpr h)]; ring

private theorem hallTree_gap_snoc (w : HallWord) (d : ℕ) (hd : 1 ≤ d ∧ d ≤ 4) :
    hallTree.gap (w.snoc d hd, ⟨0, by omega⟩) =
      |cfMobius w.1 (1 / ((d : ℝ) + 1 / (2 + hallMin))) -
        cfMobius w.1 (1 / ((d : ℝ) + 1 / (1 + hallMax)))| := by
  rw [hallTree_gap_eq]
  simp only [HallWord.snoc, cfMobius_concat]
  rw [abs_sub_comm]

private theorem mobius_len_le_one_of_bernstein {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {u v u' v' : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hu' : 0 ≤ u') (huv' : u' ≤ v')
    (h0 : v - u ≤ v' - u')
    (h1 : (v - u) * (2 + u' + v') ≤ (v' - u') * (2 + u + v))
    (h2 : (v - u) * ((1 + u') * (1 + v')) ≤ (v' - u') * ((1 + u) * (1 + v))) :
    |cfMobius w v - cfMobius w u| ≤ |cfMobius w v' - cfMobius w u'| := by
  have h := mobius_len_le_of_bernstein hw (K := 1) hu huv hu' huv'
    (by linarith) (by linarith) (by linarith)
  simpa only [one_mul] using h

/-- **Marshall Hall's 4-branch subdivision satisfies `IsHallTree 7`.** -/
theorem hallTree_isHallTree : hallTree.IsHallTree 7 where
  hC := by norm_num
  lo_lt_hi := by
    rintro ⟨w, s⟩
    have hw : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
    obtain ⟨h0, hlt⟩ := hallStage_bounds s
    unfold hallTree
    by_cases hp : w.1.length % 2 = 0
    · simp only [hp, ↓reduceIte]
      exact cfMobius_lt_of_even hw (Nat.even_iff.mpr hp) h0 hlt
    · simp only [hp, ↓reduceIte]
      exact cfMobius_lt_of_odd hw (Nat.odd_iff.mpr (by omega)) h0 hlt
  lo_left := by
    rintro ⟨w, s⟩
    by_cases hp : w.1.length % 2 = 0
    · have hch : hallTree.child (w, s) false = hallInnerLow (w, s) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, Bool.false_eq_true]
      rw [hch]
      fin_cases s
      · dsimp only [hallInnerLow, hallTree]; simp only [hp, ↓reduceIte, hallStageLo]
      · dsimp only [hallInnerLow, hallTree]; simp only [hp, ↓reduceIte, hallStageLo]
      · simp only [hallInnerLow, hallTree_lo_snoc_even hp, Nat.cast_ofNat, one_div_four_add_hallMax]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageLo]
    · have hch : hallTree.child (w, s) false = hallInnerHigh (w, s) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, Bool.false_eq_true]
      rw [hch]
      fin_cases s
      · simp only [hallInnerHigh, hallTree_lo_snoc_odd hp, Nat.cast_one, one_div_one_add_hallMin]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      · simp only [hallInnerHigh, hallTree_lo_snoc_odd hp, Nat.cast_ofNat]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      · simp only [hallInnerHigh, hallTree_lo_snoc_odd hp, Nat.cast_ofNat]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
  hi_right := by
    rintro ⟨w, s⟩
    by_cases hp : w.1.length % 2 = 0
    · have hch : hallTree.child (w, s) true = hallInnerHigh (w, s) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte]
      rw [hch]
      fin_cases s
      · simp only [hallInnerHigh, hallTree_hi_snoc_even hp, Nat.cast_one, one_div_one_add_hallMin]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      · simp only [hallInnerHigh, hallTree_hi_snoc_even hp, Nat.cast_ofNat]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
      · simp only [hallInnerHigh, hallTree_hi_snoc_even hp, Nat.cast_ofNat]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageHi]
    · have hch : hallTree.child (w, s) true = hallInnerLow (w, s) := by
        dsimp only [hallTree]; simp only [hp, ↓reduceIte]
      rw [hch]
      fin_cases s
      · dsimp only [hallInnerLow, hallTree]; simp only [hp, ↓reduceIte, hallStageLo]
      · dsimp only [hallInnerLow, hallTree]; simp only [hp, ↓reduceIte, hallStageLo]
      · simp only [hallInnerLow, hallTree_hi_snoc_odd hp, Nat.cast_ofNat, one_div_four_add_hallMax]
        dsimp only [hallTree]; simp only [hp, ↓reduceIte, hallStageLo]
  gap_nonneg := by
    rintro ⟨w, s⟩
    rw [hallTree_gap_eq]
    fin_cases s <;> exact abs_nonneg _
  thickness := by
    rintro ⟨w, s⟩ b
    have hw : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
    have hsq := sqrt_two_sq
    have hcb := sqrt_two_cube
    have hs_lo := sqrt_two_bounds.1
    have hs_hi := sqrt_two_bounds.2
    rcases hallTree_child_mem w s b with hch | hch <;> rw [hch, hallTree_gap_eq]
    · fin_cases s
      · -- Stage 0, innerLow = (w, 1): G₁₂ ≤ I₁
        simp only [hallInnerLow]
        rw [hallTree_len_eq]
        simp only [hallStageLo, hallStageHi]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u2_eq]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq]; linarith)
          hallMin_pos.le
          (by rw [hall_u2_eq, hallMin]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq, hallMin]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq, hallMin]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq, hallMin]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 1, innerLow = (w, 2): G₂₃ ≤ I₂
        simp only [hallInnerLow]
        rw [hallTree_len_eq]
        simp only [hallStageLo, hallStageHi]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u3_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq]; linarith)
          hallMin_pos.le
          (by rw [hall_u3_eq, hallMin]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hallMin]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hallMin]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hallMin]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 2, innerLow = (w.snoc 4, 0): G₃₄ ≤ B₄
        simp only [hallInnerLow]
        rw [hallTree_len_snoc]
        simp only [Nat.cast_ofNat]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u4_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [one_div_four_add_hallMax]; exact hallMin_pos.le)
          (by rw [one_div_four_add_hallMax, hall_u4_eq, hallMin]; linarith)
          (by rw [one_div_four_add_hallMax, hall_u4_eq, hall_l3_eq, hallMin]; linarith)
          (by rw [one_div_four_add_hallMax, hall_u4_eq, hall_l3_eq, hallMin]; ring_nf; rw [hsq]; linarith)
          (by rw [one_div_four_add_hallMax, hall_u4_eq, hall_l3_eq, hallMin]; ring_nf; rw [hsq, hcb]; linarith)
    · fin_cases s
      · -- Stage 0, innerHigh = (w.snoc 1, 0): G₁₂ ≤ B₁
        simp only [hallInnerHigh]
        rw [hallTree_len_snoc]
        simp only [Nat.cast_one]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u2_eq]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq]; linarith)
          (by rw [hall_l1_eq]; linarith)
          (by rw [one_div_one_add_hallMin, hall_l1_eq, hallMax]; linarith)
          (by rw [one_div_one_add_hallMin, hall_u2_eq, hall_l1_eq, hallMax]; linarith)
          (by rw [one_div_one_add_hallMin, hall_u2_eq, hall_l1_eq, hallMax]; ring_nf; rw [hsq]; linarith)
          (by rw [one_div_one_add_hallMin, hall_u2_eq, hall_l1_eq, hallMax]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 1, innerHigh = (w.snoc 2, 0): G₂₃ ≤ B₂
        simp only [hallInnerHigh]
        rw [hallTree_len_snoc]
        simp only [Nat.cast_ofNat]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u3_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq]; linarith)
          (by rw [hall_l2_eq]; linarith)
          (by rw [hall_l2_eq, hall_u2_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hall_u2_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hall_u2_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hall_u2_eq]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 2, innerHigh = (w.snoc 3, 0): G₃₄ ≤ B₃
        simp only [hallInnerHigh]
        rw [hallTree_len_snoc]
        simp only [Nat.cast_ofNat]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u4_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [hall_l3_eq]; linarith)
          (by rw [hall_l3_eq, hall_u3_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq, hall_u3_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq, hall_u3_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq, hall_u3_eq]; ring_nf; rw [hsq, hcb]; linarith)
  gap_mono := by
    rintro ⟨w, s⟩ b
    have hw : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
    have hsq := sqrt_two_sq
    have hcb := sqrt_two_cube
    have hs_lo := sqrt_two_bounds.1
    have hs_hi := sqrt_two_bounds.2
    rcases hallTree_child_mem w s b with hch | hch <;> rw [hch]
    · fin_cases s
      · -- Stage 0, innerLow = (w, 1): G₂₃ ≤ G₁₂
        simp only [hallInnerLow]
        rw [hallTree_gap_eq, hallTree_gap_eq]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u3_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq]; linarith)
          (by rw [hall_u2_eq]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hall_u2_eq, hall_l1_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hall_u2_eq, hall_l1_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq, hall_u2_eq, hall_l1_eq]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 1, innerLow = (w, 2): G₃₄ ≤ G₂₃
        simp only [hallInnerLow]
        rw [hallTree_gap_eq, hallTree_gap_eq]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_u4_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [hall_u3_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq, hall_u3_eq, hall_l2_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq, hall_u3_eq, hall_l2_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq, hall_u3_eq, hall_l2_eq]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 2, innerLow = (w.snoc 4, 0): gap(B₄) ≤ G₃₄
        simp only [hallInnerLow]
        rw [hallTree_gap_snoc, hallTree_gap_eq]
        simp only [Nat.cast_ofNat]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_inv4_l1_eq]; linarith)
          (by rw [hall_inv4_l1_eq, hall_inv4_u2_eq]; linarith)
          (by rw [hall_u4_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [hall_inv4_l1_eq, hall_inv4_u2_eq, hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [hall_inv4_l1_eq, hall_inv4_u2_eq, hall_u4_eq, hall_l3_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_inv4_l1_eq, hall_inv4_u2_eq, hall_u4_eq, hall_l3_eq]; ring_nf; rw [hsq, hcb]; linarith)
    · fin_cases s
      · -- Stage 0, innerHigh = (w.snoc 1, 0): gap(B₁) ≤ G₁₂
        simp only [hallInnerHigh]
        rw [hallTree_gap_snoc, hallTree_gap_eq]
        simp only [Nat.cast_one]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_inv1_l1_eq]; linarith)
          (by rw [hall_inv1_l1_eq, hall_inv1_u2_eq]; linarith)
          (by rw [hall_u2_eq]; linarith)
          (by rw [hall_u2_eq, hall_l1_eq]; linarith)
          (by rw [hall_inv1_l1_eq, hall_inv1_u2_eq, hall_u2_eq, hall_l1_eq]; linarith)
          (by rw [hall_inv1_l1_eq, hall_inv1_u2_eq, hall_u2_eq, hall_l1_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_inv1_l1_eq, hall_inv1_u2_eq, hall_u2_eq, hall_l1_eq]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 1, innerHigh = (w.snoc 2, 0): gap(B₂) ≤ G₂₃
        simp only [hallInnerHigh]
        rw [hallTree_gap_snoc, hallTree_gap_eq]
        simp only [Nat.cast_ofNat]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_inv2_l1_eq]; linarith)
          (by rw [hall_inv2_l1_eq, hall_inv2_u2_eq]; linarith)
          (by rw [hall_u3_eq]; linarith)
          (by rw [hall_u3_eq, hall_l2_eq]; linarith)
          (by rw [hall_inv2_l1_eq, hall_inv2_u2_eq, hall_u3_eq, hall_l2_eq]; linarith)
          (by rw [hall_inv2_l1_eq, hall_inv2_u2_eq, hall_u3_eq, hall_l2_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_inv2_l1_eq, hall_inv2_u2_eq, hall_u3_eq, hall_l2_eq]; ring_nf; rw [hsq, hcb]; linarith)
      · -- Stage 2, innerHigh = (w.snoc 3, 0): gap(B₃) ≤ G₃₄
        simp only [hallInnerHigh]
        rw [hallTree_gap_snoc, hallTree_gap_eq]
        simp only [Nat.cast_ofNat]
        exact mobius_len_le_one_of_bernstein hw
          (by rw [hall_inv3_l1_eq]; linarith)
          (by rw [hall_inv3_l1_eq, hall_inv3_u2_eq]; linarith)
          (by rw [hall_u4_eq]; linarith)
          (by rw [hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [hall_inv3_l1_eq, hall_inv3_u2_eq, hall_u4_eq, hall_l3_eq]; linarith)
          (by rw [hall_inv3_l1_eq, hall_inv3_u2_eq, hall_u4_eq, hall_l3_eq]; ring_nf; rw [hsq]; linarith)
          (by rw [hall_inv3_l1_eq, hall_inv3_u2_eq, hall_u4_eq, hall_l3_eq]; ring_nf; rw [hsq, hcb]; linarith)
  len_le := by
    rintro ⟨w, s⟩
    have hw : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
    have hsq := sqrt_two_sq
    have hcb := sqrt_two_cube
    have hs_lo := sqrt_two_bounds.1
    have hs_hi := sqrt_two_bounds.2
    rw [hallTree_len_eq, hallTree_gap_eq]
    fin_cases s
    · -- Stage 0: I₀ ≤ 7 * G₁₂
      simp only [hallStageLo, hallStageHi]
      exact mobius_len_le_of_bernstein hw (K := 7)
        hallMin_pos.le hallMin_lt_hallMax.le
        (by rw [hall_u2_eq]; linarith)
        (by rw [hall_u2_eq, hall_l1_eq]; linarith)
        (by rw [hall_u2_eq, hall_l1_eq, hallMin, hallMax]; linarith)
        (by rw [hall_u2_eq, hall_l1_eq, hallMin, hallMax]; ring_nf; rw [hsq]; linarith)
        (by rw [hall_u2_eq, hall_l1_eq, hallMin, hallMax]; ring_nf; rw [hsq, hcb]; linarith)
    · -- Stage 1: I₁ ≤ 7 * G₂₃
      simp only [hallStageLo, hallStageHi]
      exact mobius_len_le_of_bernstein hw (K := 7)
        hallMin_pos.le (by rw [hall_u2_eq, hallMin]; linarith)
        (by rw [hall_u3_eq]; linarith)
        (by rw [hall_u3_eq, hall_l2_eq]; linarith)
        (by rw [hall_u2_eq, hall_u3_eq, hall_l2_eq, hallMin]; linarith)
        (by rw [hall_u2_eq, hall_u3_eq, hall_l2_eq, hallMin]; ring_nf; rw [hsq]; linarith)
        (by rw [hall_u2_eq, hall_u3_eq, hall_l2_eq, hallMin]; ring_nf; rw [hsq, hcb]; linarith)
    · -- Stage 2: I₂ ≤ 7 * G₃₄
      simp only [hallStageLo, hallStageHi]
      exact mobius_len_le_of_bernstein hw (K := 7)
        hallMin_pos.le (by rw [hall_u3_eq, hallMin]; linarith)
        (by rw [hall_u4_eq]; linarith)
        (by rw [hall_u4_eq, hall_l3_eq]; linarith)
        (by rw [hall_u3_eq, hall_u4_eq, hall_l3_eq, hallMin]; linarith)
        (by rw [hall_u3_eq, hall_u4_eq, hall_l3_eq, hallMin]; ring_nf; rw [hsq]; linarith)
        (by rw [hall_u3_eq, hall_u4_eq, hall_l3_eq, hallMin]; ring_nf; rw [hsq, hcb]; linarith)

/-- Every infinite path in `hallTree` determines a digit sequence in `{1, 2, 3, 4}` whose
continued fraction equals the unique point in the intersection of the path's intervals. -/
private theorem exists_seq_of_hallTree_path (p : ℕ → HallNode) (bp : ℕ → Bool) (x : ℝ)
    (hp0 : p 0 = hallTree.root) (hp_step : ∀ k, p (k + 1) = hallTree.child (p k) (bp k))
    (hx : ∀ k, hallTree.lo (p k) ≤ x ∧ x ≤ hallTree.hi (p k)) :
    ∃ a : ℕ → ℕ, (∀ g, 1 ≤ a g ∧ a g ≤ 4) ∧ cfInf a = x := by
  -- Every step extends the word prefix and increases the potential `3 * length + stage`.
  have hstep_info : ∀ k, (p k).1.1 <+: (p (k + 1)).1.1 ∧
      3 * (p k).1.1.length + (p k).2.val + 1 ≤
        3 * (p (k + 1)).1.1.length + (p (k + 1)).2.val := by
    intro k
    rw [hp_step k]
    rcases p k with ⟨w, s⟩
    rcases hallTree_child_mem w s (bp k) with h | h <;> rw [h] <;> fin_cases s <;>
      simp [hallInnerLow, hallInnerHigh, HallWord.snoc] <;> omega
  have hpref : ∀ m n, m ≤ n → (p m).1.1 <+: (p n).1.1 := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; exact List.prefix_rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact List.prefix_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hstep_info n).1
  have hpot : ∀ k, k ≤ 3 * (p k).1.1.length + (p k).2.val := by
    intro k
    induction k with
    | zero => simp [hp0, hallTree]
    | succ k ih => have := (hstep_info k).2; omega
  have hlen_ge : ∀ n, n < (p (3 * n + 3)).1.1.length := by
    intro n
    have h1 := hpot (3 * n + 3)
    have h2 : (p (3 * n + 3)).2.val ≤ 2 := Nat.lt_succ_iff.mp (p (3 * n + 3)).2.isLt
    omega
  let a : ℕ → ℕ := fun n => (p (3 * n + 3)).1.1[n]'(hlen_ge n)
  have ha : ∀ g, 1 ≤ a g ∧ a g ≤ 4 := fun g =>
    (p (3 * g + 3)).1.2 _ (List.getElem_mem _)
  have hword_eq : ∀ k, (p k).1.1 = cfPrefix a (p k).1.1.length := by
    intro k
    apply List.ext_getElem (by simp [cfPrefix])
    intro j hj1 hj2
    simp only [cfPrefix, List.getElem_ofFn, a]
    set m := max k (3 * j + 3)
    have hpm1 : (p k).1.1 <+: (p m).1.1 := hpref k m (le_max_left _ _)
    have hpm2 : (p (3 * j + 3)).1.1 <+: (p m).1.1 := hpref (3 * j + 3) m (le_max_right _ _)
    have h1 := List.IsPrefix.getElem hpm1 hj1
    have h2 := List.IsPrefix.getElem hpm2 (hlen_ge j)
    exact h1.trans h2.symm
  refine ⟨a, ha, ?_⟩
  -- Both `x` and `cfInf a` lie in the full cylinder `T_{w_k}([hallMin, hallMax])`.
  have hpos : ∀ g, 1 ≤ a g := fun g => (ha g).1
  have hclose : ∀ n, |cfInf a - x| ≤ (hallMax - hallMin) / ((cfDen a n : ℝ) ^ 2) := by
    intro n
    set k := 3 * n + 3
    set w := (p k).1
    set s := (p k).2
    set L := w.1.length
    have hw_eq : w.1 = cfPrefix a L := hword_eq k
    have hL_ge : n ≤ L := (hlen_ge n).le
    have hw_pos : ∀ d ∈ w.1, 1 ≤ d := fun d hd => (w.2 d hd).1
    -- `x ∈ [lo (w, 0), hi (w, 0)]` because `[lo (w, s), hi (w, s)] ⊆ [lo (w, 0), hi (w, 0)]`.
    have hx_cyl : hallTree.lo (w, ⟨0, by omega⟩) ≤ x ∧ x ≤ hallTree.hi (w, ⟨0, by omega⟩) := by
      have hstage_le : ∀ t : Fin 3, hallStageHi t ≤ hallMax := fun t => by
        fin_cases t
        · exact le_rfl
        · simp only [hallStageHi]; rw [hall_u2_eq, hallMax]; linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]
        · simp only [hallStageHi]; rw [hall_u3_eq, hallMax]; linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]
      have hstage_lo : ∀ t : Fin 3, hallStageLo t = hallMin := fun t => by fin_cases t <;> rfl
      have hs_le : hallStageHi s ≤ hallMax := hstage_le s
      have hs_lo : hallStageLo s = hallMin := hstage_lo s
      have hs_hi_nn : 0 ≤ hallStageHi s :=
        (hallStage_bounds s).1.trans (hallStage_bounds s).2.le
      obtain ⟨hx1, hx2⟩ := hx k
      have hx1' : hallTree.lo (w, s) ≤ x := hx1
      have hx2' : x ≤ hallTree.hi (w, s) := hx2
      dsimp only [hallTree] at hx1' hx2' ⊢
      by_cases hp : w.1.length % 2 = 0
      · simp only [hp, ↓reduceIte, hs_lo] at hx1' hx2'
        simp only [hp, ↓reduceIte, hallStageLo, hallStageHi]
        refine ⟨hx1', hx2'.trans ?_⟩
        rcases eq_or_lt_of_le hs_le with heq | hlt
        · rw [heq]
        · exact (cfMobius_lt_of_even hw_pos (Nat.even_iff.mpr hp) hs_hi_nn hlt).le
      · simp only [hp, ↓reduceIte, hs_lo] at hx1' hx2'
        simp only [hp, ↓reduceIte, hallStageLo, hallStageHi]
        refine ⟨?_, hx2'⟩
        rcases eq_or_lt_of_le hs_le with heq | hlt
        · rw [heq] at hx1'; exact hx1'
        · exact (cfMobius_lt_of_odd hw_pos (Nat.odd_iff.mpr (by omega)) hs_hi_nn hlt).le.trans hx1'
    -- `cfInf a ∈ [lo (w, 0), hi (w, 0)]` by nesting `cfInf a = cfMobius (cfPrefix a L) tail`.
    have hcf_cyl : hallTree.lo (w, ⟨0, by omega⟩) ≤ cfInf a ∧
        cfInf a ≤ hallTree.hi (w, ⟨0, by omega⟩) := by
      have hnest := cfInf_eq_cfMobius hpos L
      rw [← hw_eq] at hnest
      set t := cfInf (fun j => a (L + j))
      have ht : t ∈ Icc hallMin hallMax := cfInf_mem_hallIcc (fun j => ha (L + j))
      rw [hnest]
      unfold hallTree
      by_cases hp : w.1.length % 2 = 0
      · simp only [hp, ↓reduceIte, hallStageLo, hallStageHi]
        have heven : Even w.1.length := Nat.even_iff.mpr hp
        constructor
        · rcases eq_or_lt_of_le ht.1 with heq | hlt
          · rw [heq]
          · exact (cfMobius_lt_of_even hw_pos heven hallMin_pos.le hlt).le
        · rcases eq_or_lt_of_le ht.2 with heq | hlt
          · rw [heq]
          · exact (cfMobius_lt_of_even hw_pos heven (hallMin_pos.le.trans ht.1) hlt).le
      · simp only [hp, ↓reduceIte, hallStageLo, hallStageHi]
        have hodd : Odd w.1.length := Nat.odd_iff.mpr (by omega)
        constructor
        · rcases eq_or_lt_of_le ht.2 with heq | hlt
          · rw [heq]
          · exact (cfMobius_lt_of_odd hw_pos hodd (hallMin_pos.le.trans ht.1) hlt).le
        · rcases eq_or_lt_of_le ht.1 with heq | hlt
          · rw [heq]
          · exact (cfMobius_lt_of_odd hw_pos hodd hallMin_pos.le hlt).le
    have hdist_le : |cfInf a - x| ≤ hallTree.len (w, ⟨0, by omega⟩) := by
      rw [abs_le]
      unfold GapMonotoneTree.len
      constructor <;> linarith [hx_cyl.1, hx_cyl.2, hcf_cyl.1, hcf_cyl.2]
    have hlen_bound : hallTree.len (w, ⟨0, by omega⟩) ≤
        (hallMax - hallMin) / ((cfDen a L : ℝ) ^ 2) := by
      rw [hallTree_len_eq]
      simp only [hallStageLo, hallStageHi]
      rw [abs_cfMobius_sub hw_pos hallMin_pos.le (hallMin_pos.le.trans hallMin_lt_hallMax.le),
        abs_of_pos (sub_pos.mpr hallMin_lt_hallMax), hw_eq]
      have hq : 0 < (cfDen a L : ℝ) := cfDen_pos hpos L
      have hqp : 0 ≤ ((cfMat (cfPrefix a L)).qPrev : ℝ) := Nat.cast_nonneg _
      have h1 : 0 ≤ ((cfMat (cfPrefix a L)).qPrev : ℝ) * hallMin :=
        mul_nonneg hqp hallMin_pos.le
      have h2 : 0 ≤ ((cfMat (cfPrefix a L)).qPrev : ℝ) * hallMax :=
        mul_nonneg hqp (hallMin_pos.le.trans hallMin_lt_hallMax.le)
      have hden_ge : (cfDen a L : ℝ) ^ 2 ≤
          (((cfMat (cfPrefix a L)).q : ℝ) + ((cfMat (cfPrefix a L)).qPrev : ℝ) * hallMin) *
            (((cfMat (cfPrefix a L)).q : ℝ) + ((cfMat (cfPrefix a L)).qPrev : ℝ) * hallMax) := by
        change (cfDen a L : ℝ) ^ 2 ≤
          ((cfDen a L : ℝ) + ((cfMat (cfPrefix a L)).qPrev : ℝ) * hallMin) *
            ((cfDen a L : ℝ) + ((cfMat (cfPrefix a L)).qPrev : ℝ) * hallMax)
        nlinarith
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hallMin_lt_hallMax.le) (sq_pos_of_pos hq) hden_ge
    have hden_mono : (cfDen a n : ℝ) ≤ (cfDen a L : ℝ) := by
      have hmono : Monotone (cfDen a) := monotone_nat_of_le_succ fun m => by
        cases m with
        | zero => rw [cfDen_zero, cfDen_one]; exact (ha 0).1
        | succ m =>
          rw [cfDen_add_two]
          have hmul : cfDen a (m + 1) ≤ a (m + 1) * cfDen a (m + 1) :=
            Nat.le_mul_of_pos_left _ (by have := (ha (m + 1)).1; omega)
          omega
      exact_mod_cast hmono hL_ge
    have hsq_mono : (cfDen a n : ℝ) ^ 2 ≤ (cfDen a L : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [cfDen_pos hpos n, cfDen_pos hpos L]) hden_mono
    have hfinal : (hallMax - hallMin) / ((cfDen a L : ℝ) ^ 2) ≤
        (hallMax - hallMin) / ((cfDen a n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hallMin_lt_hallMax.le)
        (sq_pos_of_pos (cfDen_pos hpos n)) hsq_mono
    exact hdist_le.trans (hlen_bound.trans hfinal)
  have hzero : Tendsto (fun n => (hallMax - hallMin) / ((cfDen a n : ℝ) ^ 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdiff_pos : 0 < hallMax - hallMin := sub_pos.mpr hallMin_lt_hallMax
    obtain ⟨N, hN⟩ := exists_nat_gt ((hallMax - hallMin) / ε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hqn : (n : ℝ) ≤ (cfDen a n : ℝ) := by exact_mod_cast cfDen_ge_self hpos n
    have hsq : (n : ℝ) ≤ (cfDen a n : ℝ) ^ 2 := by
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    rw [Real.dist_eq, sub_zero,
      abs_of_pos (div_pos hdiff_pos (sq_pos_of_pos (cfDen_pos hpos n)))]
    calc (hallMax - hallMin) / (cfDen a n : ℝ) ^ 2 ≤ (hallMax - hallMin) / (n : ℝ) :=
          div_le_div_of_nonneg_left hdiff_pos.le hn_pos hsq
      _ < ε := by
          rw [div_lt_iff₀ hn_pos]
          have hN' : (hallMax - hallMin) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
          have := (div_lt_iff₀ hε).mp hN'
          linarith
  have hle0 : |cfInf a - x| ≤ 0 := ge_of_tendsto' hzero hclose
  have heq0 : cfInf a - x = 0 := abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  linarith

end HallTreeVerification

/-- **Marshall Hall's theorem (existential form, `thm:hall`):** every
`z ∈ [√2 - 1, 4 (√2 - 1)]` is the sum `cfInf a + cfInf b` of two infinite continued fractions
with partial quotients in `{1, 2, 3, 4}`. -/
theorem exists_hallG4_add_eq {z : ℝ} (hz : z ∈ Icc (Real.sqrt 2 - 1) (4 * (Real.sqrt 2 - 1))) :
    ∃ a b : ℕ → ℕ, (∀ g, 1 ≤ a g ∧ a g ≤ 4) ∧ (∀ g, 1 ≤ b g ∧ b g ≤ 4) ∧
      cfInf a + cfInf b = z := by
  have hroot_lo : hallTree.lo hallTree.root = hallMin := by simp [hallTree, hallStageLo, cfMobius]
  have hroot_hi : hallTree.hi hallTree.root = hallMax := by simp [hallTree, hallStageHi, cfMobius]
  have hz' : z ∈ Icc (2 * hallTree.lo hallTree.root) (2 * hallTree.hi hallTree.root) := by
    rw [hroot_lo, hroot_hi]
    unfold hallMin hallMax
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨p, q, bp, bq, x, y, hp0, hp_step, hq0, hq_step, hx, hy, hxy⟩ :=
    hallTree_isHallTree.exists_paths_sum_eq hz'
  obtain ⟨a, ha, hax⟩ := exists_seq_of_hallTree_path p bp x hp0 hp_step hx
  obtain ⟨b, hb, hby⟩ := exists_seq_of_hallTree_path q bq y hq0 hq_step hy
  exact ⟨a, b, ha, hb, by rw [hax, hby, hxy]⟩

open scoped Pointwise in
/-- **Marshall Hall's sumset theorem (`thm:hall`, Hall 1947, Theorem 3.1):**
`G(4) + G(4) = [√2 - 1, 4 (√2 - 1)]`. -/
theorem hallG4_add_hallG4_eq_Icc :
    hallG4 + hallG4 = Icc (Real.sqrt 2 - 1) (4 * (Real.sqrt 2 - 1)) := by
  ext z
  constructor
  · rw [Set.mem_add]
    rintro ⟨x, hx, y, hy, rfl⟩
    have hx' := hallG4_subset_Icc hx
    have hy' := hallG4_subset_Icc hy
    unfold hallMin hallMax at hx' hy'
    exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩
  · intro hz
    obtain ⟨a, b, ha, hb, hsum⟩ := exists_hallG4_add_eq hz
    rw [← hsum]
    exact Set.add_mem_add ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

end NLQC.Math
