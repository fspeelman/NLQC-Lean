module

public import NLQC.Math.DistributionalSMP
public import NLQC.Math.Forster

@[expose] public section

/-!
# One-way and SMP distributional lower bounds for Hadamard sign matrices
-/

namespace NLQC.Math

open Finset

section Hadamard

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The sign matrix of `f` has **pairwise orthogonal rows**. -/
def HasOrthogonalSignRows (f : X → Y → Bool) : Prop :=
  ∀ x x', x ≠ x' → ∑ y, signMatrix f x y * signMatrix f x' y = 0

omit [Fintype X] [Fintype Y] in
theorem signMatrix_mul_self (f : X → Y → Bool) (x : X) (y : Y) :
    signMatrix f x y * signMatrix f x y = 1 := by
  unfold signMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

omit [Fintype X] [Fintype Y] in
theorem abs_signMatrix (f : X → Y → Bool) (x : X) (y : Y) : |signMatrix f x y| = 1 := by
  unfold signMatrix
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

omit [Fintype X] [Fintype Y] in
/-- The product of two sign matrices is `1` where the functions agree and `-1` elsewhere. -/
theorem signMatrix_mul_signMatrix (f g : X → Y → Bool) (x : X) (y : Y) :
    signMatrix f x y * signMatrix g x y = if g x y = f x y then 1 else -1 := by
  unfold signMatrix
  simp only [Matrix.of_apply]
  cases f x y <;> cases g x y <;> norm_num

/-- **Advantage identity**: `Σ_{x,y} S_f S_g = |X||Y| - 2·#{g ≠ f}`. -/
theorem sum_signMatrix_mul_signMatrix (f g : X → Y → Bool) :
    ∑ x, ∑ y, signMatrix f x y * signMatrix g x y =
      Fintype.card X * Fintype.card Y - 2 * (#{xy : X × Y | g xy.1 xy.2 ≠ f xy.1 xy.2} : ℕ) := by
  classical
  simp_rw [signMatrix_mul_signMatrix]
  rw [← Fintype.sum_prod_type' (fun x y => if g x y = f x y then (1 : ℝ) else -1)]
  have h : ∀ xy : X × Y, (if g xy.1 xy.2 = f xy.1 xy.2 then (1 : ℝ) else -1) =
      1 - 2 * (if g xy.1 xy.2 ≠ f xy.1 xy.2 then 1 else 0) := by
    intro xy
    by_cases hxy : g xy.1 xy.2 = f xy.1 xy.2 <;> simp [hxy]; norm_num
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [Fintype.card_prod]

variable {f : X → Y → Bool}

omit [Fintype X] in
/-- **Column sums of a Hadamard sign matrix**: `Σ_y (Σ_{x ∈ A} S_f(x, y))² = |Y| |A|`. -/
theorem sum_sq_sum_signMatrix (hf : HasOrthogonalSignRows f) (A : Finset X) :
    ∑ y, (∑ x ∈ A, signMatrix f x y) ^ 2 = Fintype.card Y * #A := by
  classical
  have hrow : ∀ x x', ∑ y, signMatrix f x y * signMatrix f x' y =
      if x = x' then (Fintype.card Y : ℝ) else 0 := by
    intro x x'
    split_ifs with h
    · subst h
      simp [signMatrix_mul_self]
    · exact hf x x' h
  calc ∑ y, (∑ x ∈ A, signMatrix f x y) ^ 2
      = ∑ x ∈ A, ∑ x' ∈ A, ∑ y, signMatrix f x y * signMatrix f x' y := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
    _ = ∑ _x ∈ A, (Fintype.card Y : ℝ) := by
        refine sum_congr rfl fun x hx => ?_
        simp only [hrow, sum_ite_eq, hx, ↓reduceIte]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

omit [Fintype X] in
/-- **Column-sum bound**: `Σ_y |Σ_{x ∈ A} S_f(x, y)| ≤ |Y| √|A|`. -/
theorem sum_abs_sum_signMatrix_le (hf : HasOrthogonalSignRows f) (A : Finset X) :
    ∑ y, |∑ x ∈ A, signMatrix f x y| ≤ Fintype.card Y * √(#A : ℝ) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ => (1 : ℝ))
    (fun y => |∑ x ∈ A, signMatrix f x y|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  rw [sum_sq_sum_signMatrix hf A, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  exact h

omit [Fintype X] in
/-- **Strict column-sum bound**: if `|A| ≥ 2` and some column of `S_f` is constant on `A`, then
`Σ_y |Σ_{x ∈ A} S_f(x, y)| < |Y| √|A|` (equality in Cauchy–Schwarz would force all
`|v_y| = √|A|`, while the constant column has `|v_{y₀}| = |A|`). -/
theorem sum_abs_sum_signMatrix_lt (hf : HasOrthogonalSignRows f) {A : Finset X}
    (hA : 2 ≤ #A) {y₀ : Y} (hy₀ : ∀ x ∈ A, ∀ x' ∈ A, f x y₀ = f x' y₀) :
    ∑ y, |∑ x ∈ A, signMatrix f x y| < Fintype.card Y * √(#A : ℝ) := by
  classical
  set w : Y → ℝ := fun y => |∑ x ∈ A, signMatrix f x y| with hw
  set N : ℝ := (Fintype.card Y : ℝ) with hN
  set a : ℝ := (#A : ℝ) with ha
  set S : ℝ := ∑ y, w y with hS
  have hQ : ∑ y, w y ^ 2 = N * a := by
    simp only [hw, sq_abs]
    exact sum_sq_sum_signMatrix hf A
  have hle : S ≤ N * √a := sum_abs_sum_signMatrix_le hf A
  -- the constant column
  obtain ⟨x₀, hx₀⟩ : A.Nonempty := card_pos.mp (by omega)
  have hw₀ : w y₀ = a := by
    have : ∀ x ∈ A, signMatrix f x y₀ = signMatrix f x₀ y₀ := fun x hx => by
      unfold signMatrix; simp only [Matrix.of_apply, hy₀ x hx x₀ hx₀]
    simp only [hw, sum_congr rfl this, sum_const, nsmul_eq_mul, abs_mul, abs_signMatrix,
      mul_one, ha, Nat.abs_cast]
  have ha2 : (2 : ℝ) ≤ a := by rw [ha]; exact_mod_cast hA
  have hN0 : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨y₀⟩
  -- variance identity
  have hvar : ∑ y, (N * w y - S) ^ 2 = N * (N * (N * a) - S ^ 2) := by
    have h1 : ∀ y, (N * w y - S) ^ 2 = N ^ 2 * w y ^ 2 - 2 * N * S * w y + S ^ 2 := fun y => by
      ring
    simp_rw [h1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hS, hQ, sum_const, card_univ,
      nsmul_eq_mul, ← hN]
    ring
  by_contra hlt
  push Not at hlt
  have hsa : 0 ≤ √a := Real.sqrt_nonneg a
  have hsq : √a * √a = a := Real.mul_self_sqrt (by linarith)
  have hS2 : N * (N * a) ≤ S ^ 2 := by
    have := mul_self_le_mul_self (by positivity) hlt
    nlinarith
  have hterm : (N * w y₀ - S) ^ 2 ≤ 0 := by
    have := single_le_sum (f := fun y => (N * w y - S) ^ 2) (fun y _ => sq_nonneg _)
      (mem_univ y₀)
    rw [hvar] at this
    nlinarith
  have heq : N * a = S := by
    rw [← hw₀]
    nlinarith [sq_nonneg (N * w y₀ - S)]
  -- `a ≤ √a` contradicts `a ≥ 2`
  have h3 : a ≤ √a := by
    have := heq.le.trans hle
    exact le_of_mul_le_mul_left this hN0
  nlinarith

omit [Fintype X] in
/-- **Lindsey's lemma**: `|Σ_{x ∈ A, y ∈ B} S_f(x, y)| ≤ √(|A| |B| |Y|)`. -/
theorem abs_sum_rect_signMatrix_le (hf : HasOrthogonalSignRows f) (A : Finset X)
    (B : Finset Y) :
    |∑ x ∈ A, ∑ y ∈ B, signMatrix f x y| ≤ √((#A : ℝ) * #B * Fintype.card Y) := by
  classical
  rw [sum_comm (f := fun x y => signMatrix f x y)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun y => if y ∈ B then (1 : ℝ) else 0)
    (fun y => ∑ x ∈ A, signMatrix f x y)
  have hL : ∑ y, (if y ∈ B then (1 : ℝ) else 0) * ∑ x ∈ A, signMatrix f x y =
      ∑ y ∈ B, ∑ x ∈ A, signMatrix f x y := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  have hB : ∑ y, (if y ∈ B then (1 : ℝ) else 0) ^ 2 = #B := by
    simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_boole, filter_mem_eq_inter, univ_inter]
  have h' := Real.sum_mul_le_sqrt_mul_sqrt univ (fun y => -(if y ∈ B then (1 : ℝ) else 0))
    (fun y => ∑ x ∈ A, signMatrix f x y)
  simp only [neg_mul, sum_neg_distrib, neg_sq] at h'
  rw [hL, hB, sum_sq_sum_signMatrix hf A] at h h'
  rw [abs_le]
  have hr : √(#B : ℝ) * √((Fintype.card Y : ℝ) * #A) = √((#A : ℝ) * #B * Fintype.card Y) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [hr] at h h'
  constructor <;> linarith

/-- **One-way protocols against a Hadamard sign matrix**: if Alice sends `m(x) ∈ ι` and Bob
outputs a `[-1, 1]`-valued `o(m(x), y)`, then `Σ_{x,y} S_f(x, y) o(m(x), y) ≤ |Y| √(|ι| |X|)`. -/
theorem sum_signMatrix_mul_oneWay_le (hf : HasOrthogonalSignRows f) {ι : Type*} [Fintype ι]
    (m : X → ι) (o : ι → Y → ℝ) (ho : ∀ i y, |o i y| ≤ 1) :
    ∑ x, ∑ y, signMatrix f x y * o (m x) y ≤
      Fintype.card Y * √((Fintype.card ι : ℝ) * Fintype.card X) := by
  classical
  have hfib : ∑ x, ∑ y, signMatrix f x y * o (m x) y =
      ∑ i, ∑ y, o i y * ∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y := by
    rw [← sum_fiberwise univ m (fun x => ∑ y, signMatrix f x y * o (m x) y)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
    ring
  have hterm : ∀ i, ∑ y, o i y * ∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y ≤
      Fintype.card Y * √(#(univ.filter fun x => m x = i) : ℝ) := by
    intro i
    refine le_trans (sum_le_sum fun y _ => ?_) (sum_abs_sum_signMatrix_le hf _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ho i y)
  have hcs : ∑ i, √(#(univ.filter fun x => m x = i) : ℝ) ≤
      √((Fintype.card ι : ℝ) * Fintype.card X) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ => (1 : ℝ))
      (fun i => √(#(univ.filter fun x => m x = i) : ℝ))
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg _)] at h
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)] at h
    have hc : (∑ i, (#(univ.filter fun x => m x = i) : ℝ)) = Fintype.card X := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (m x)), card_univ]
    rwa [hc] at h
  rw [hfib]
  calc ∑ i, ∑ y, o i y * ∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y
      ≤ ∑ i, (Fintype.card Y : ℝ) * √(#(univ.filter fun x => m x = i) : ℝ) :=
        sum_le_sum fun i _ => hterm i
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)

/-- **Strict one-way bound**: if `|ι| < |X|` and `S_f` has a constant column, the inequality of
`sum_signMatrix_mul_oneWay_le` is strict (some message is sent for two inputs). -/
theorem sum_signMatrix_mul_oneWay_lt (hf : HasOrthogonalSignRows f) {ι : Type*} [Fintype ι]
    (m : X → ι) (o : ι → Y → ℝ) (ho : ∀ i y, |o i y| ≤ 1)
    (hcard : Fintype.card ι < Fintype.card X) {y₀ : Y} (hy₀ : ∀ x x', f x y₀ = f x' y₀) :
    ∑ x, ∑ y, signMatrix f x y * o (m x) y <
      Fintype.card Y * √((Fintype.card ι : ℝ) * Fintype.card X) := by
  classical
  obtain ⟨x₁, x₂, hne, hm⟩ := Fintype.exists_ne_map_eq_of_card_lt m hcard
  have hfib : ∑ x, ∑ y, signMatrix f x y * o (m x) y =
      ∑ i, ∑ y, o i y * ∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y := by
    rw [← sum_fiberwise univ m (fun x => ∑ y, signMatrix f x y * o (m x) y)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
    ring
  have hterm : ∀ i, ∑ y, o i y * ∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y ≤
      ∑ y, |∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y| := by
    intro i
    refine sum_le_sum fun y _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ho i y)
  have hlt : ∑ i, ∑ y, |∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y| <
      ∑ i, (Fintype.card Y : ℝ) * √(#(univ.filter fun x => m x = i) : ℝ) := by
    refine sum_lt_sum (fun i _ => sum_abs_sum_signMatrix_le hf _) ⟨m x₁, mem_univ _, ?_⟩
    refine sum_abs_sum_signMatrix_lt hf ?_ fun x _ x' _ => hy₀ x x'
    have hsub : ({x₁, x₂} : Finset X) ⊆ univ.filter fun x => m x = m x₁ := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · rw [mem_singleton.mp hx]; simp [hm]
    have := card_le_card hsub
    rwa [card_pair hne] at this
  have hcs : ∑ i, √(#(univ.filter fun x => m x = i) : ℝ) ≤
      √((Fintype.card ι : ℝ) * Fintype.card X) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ => (1 : ℝ))
      (fun i => √(#(univ.filter fun x => m x = i) : ℝ))
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (Nat.cast_nonneg _)] at h
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)] at h
    have hc : (∑ i, (#(univ.filter fun x => m x = i) : ℝ)) = Fintype.card X := by
      rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (m x)), card_univ]
    rwa [hc] at h
  rw [hfib]
  calc _ ≤ ∑ i, ∑ y, |∑ x ∈ univ.filter (fun x => m x = i), signMatrix f x y| :=
        sum_le_sum fun i _ => hterm i
    _ < ∑ i, (Fintype.card Y : ℝ) * √(#(univ.filter fun x => m x = i) : ℝ) := hlt
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)

end Hadamard

section Protocols

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **`D^{1,u}_μ(f) ≤ c`**: some deterministic one-way protocol, in which Alice sends a message of
at most `c` bits and Bob outputs a function of the message and `y`, errs on at most a `μ`
fraction of the uniformly distributed input pairs. -/
def HasUniformOneWayProtocol (f : X → Y → Bool) (c : ℕ) (μ : ℝ) : Prop :=
  ∃ b ≤ c, ∃ (msg : X → Fin b → Bool) (out : (Fin b → Bool) → Y → Bool),
    (#{xy : X × Y | out (msg xy.1) xy.2 ≠ f xy.1 xy.2} : ℝ) ≤
      μ * (Fintype.card X * Fintype.card Y)

/-- **`D^{1,u}_μ(f) ≥ k`**: no one-way protocol with fewer than `k` bits errs on at most a `μ`
fraction of the input pairs. -/
def UniformOneWayLowerBound (f : X → Y → Bool) (k : ℕ) (μ : ℝ) : Prop :=
  ∀ c < k, ¬ HasUniformOneWayProtocol f c μ

/-- **`D^{∥,u}_μ ≥ D^{1,u}_μ`**: an SMP protocol whose longest message has `c` bits is a one-way
protocol with Alice's message (Bob evaluates the referee on his own message). -/
theorem hasUniformOneWayProtocol_of_hasUniformSMPProtocol {f : X → Y → Bool} {c : ℕ} {μ : ℝ}
    (h : HasUniformSMPProtocol f c μ) : HasUniformOneWayProtocol f c μ :=
  let ⟨P, hA, _, hP⟩ := h
  ⟨P.bitsA, hA, P.msgA, fun a y => P.referee a (P.msgB y), hP⟩

theorem UniformOneWayLowerBound.uniformSMPLowerBound {f : X → Y → Bool} {k : ℕ} {μ : ℝ}
    (h : UniformOneWayLowerBound f k μ) : UniformSMPLowerBound f k μ :=
  fun c hc hP => h c hc (hasUniformOneWayProtocol_of_hasUniformSMPProtocol hP)

variable {f : X → Y → Bool}

/-- The advantage of a one-way protocol with `b`-bit messages:
`|X||Y| - 2·#errors ≤ |Y| √(2^b |X|)`. -/
theorem card_mul_card_sub_two_mul_errors_le (hf : HasOrthogonalSignRows f) {b : ℕ}
    (msg : X → Fin b → Bool) (out : (Fin b → Bool) → Y → Bool) :
    (Fintype.card X * Fintype.card Y : ℝ) -
        2 * (#{xy : X × Y | out (msg xy.1) xy.2 ≠ f xy.1 xy.2} : ℕ) ≤
      Fintype.card Y * √((2 : ℝ) ^ b * Fintype.card X) := by
  rw [← sum_signMatrix_mul_signMatrix f (fun x y => out (msg x) y)]
  have h := sum_signMatrix_mul_oneWay_le hf msg (fun i y => signMatrix out i y)
    (fun i y => (abs_signMatrix out i y).le)
  have hc : (Fintype.card (Fin b → Bool) : ℝ) = 2 ^ b := by simp
  rw [hc] at h
  exact h

/-- The strict form of `card_mul_card_sub_two_mul_errors_le` when `2^b < |X|` and `S_f` has a
constant column. -/
theorem card_mul_card_sub_two_mul_errors_lt (hf : HasOrthogonalSignRows f) {b : ℕ}
    (msg : X → Fin b → Bool) (out : (Fin b → Bool) → Y → Bool) (hb : 2 ^ b < Fintype.card X)
    {y₀ : Y} (hy₀ : ∀ x x', f x y₀ = f x' y₀) :
    (Fintype.card X * Fintype.card Y : ℝ) -
        2 * (#{xy : X × Y | out (msg xy.1) xy.2 ≠ f xy.1 xy.2} : ℕ) <
      Fintype.card Y * √((2 : ℝ) ^ b * Fintype.card X) := by
  rw [← sum_signMatrix_mul_signMatrix f (fun x y => out (msg x) y)]
  have h := sum_signMatrix_mul_oneWay_lt hf msg (fun i y => signMatrix out i y)
    (fun i y => (abs_signMatrix out i y).le)
    (by simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hb) hy₀
  have hc : (Fintype.card (Fin b → Bool) : ℝ) = 2 ^ b := by simp
  rw [hc] at h
  exact h

/-- From the advantage bound `(1 - 2μ)|X||Y| ≤ |Y| t` with `t = √(2^b |X|)` to
`(1 - 2μ)² |X| ≤ 2^b`. -/
private theorem sq_mul_le_of_adv {μ cX cY B t : ℝ} (hμ : μ ≤ 1 / 2) (hX : 0 ≤ cX) (hY : 0 < cY)
    (hB : 0 ≤ B) (ht : t = √(B * cX)) (h : (1 - 2 * μ) * (cX * cY) ≤ cY * t) :
    (1 - 2 * μ) ^ 2 * cX ≤ B := by
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have htt : t * t = B * cX := by rw [ht]; exact Real.mul_self_sqrt (by positivity)
  have h1 : (1 - 2 * μ) * cX ≤ t := by
    have : cY * ((1 - 2 * μ) * cX) ≤ cY * t := by linarith
    exact le_of_mul_le_mul_left this hY
  have hu : 0 ≤ (1 - 2 * μ) * cX := mul_nonneg (by linarith) hX
  have h2 := mul_self_le_mul_self hu h1
  rcases hX.lt_or_eq with hX' | hX'
  · have : ((1 - 2 * μ) ^ 2 * cX) * cX ≤ B * cX := by nlinarith
    exact le_of_mul_le_mul_right this hX'
  · rw [← hX']; simpa using hB

private theorem sq_mul_lt_of_adv {μ cX cY B t : ℝ} (hμ : μ ≤ 1 / 2) (hX : 0 < cX) (hY : 0 < cY)
    (hB : 0 ≤ B) (ht : t = √(B * cX)) (h : (1 - 2 * μ) * (cX * cY) < cY * t) :
    (1 - 2 * μ) ^ 2 * cX < B := by
  have htt : t * t = B * cX := by rw [ht]; exact Real.mul_self_sqrt (by positivity)
  have h1 : (1 - 2 * μ) * cX < t := by
    have : cY * ((1 - 2 * μ) * cX) < cY * t := by linarith
    exact lt_of_mul_lt_mul_left this hY.le
  have hu : 0 ≤ (1 - 2 * μ) * cX := mul_nonneg (by linarith) hX.le
  have h2 := mul_self_lt_mul_self hu h1
  have : ((1 - 2 * μ) ^ 2 * cX) * cX < B * cX := by nlinarith
  exact lt_of_mul_lt_mul_right this hX.le

/-- **Discrepancy bound for one-way protocols**: if `S_f` has orthogonal rows and a one-way
protocol with messages of at most `c` bits errs on at most a `μ ≤ 1/2` fraction of the pairs,
then `(1 - 2μ)² |X| ≤ 2^c`. -/
theorem sq_mul_card_le_two_pow_of_hasUniformOneWayProtocol [Nonempty Y]
    (hf : HasOrthogonalSignRows f) {c : ℕ} {μ : ℝ} (hμ : μ ≤ 1 / 2)
    (h : HasUniformOneWayProtocol f c μ) :
    (1 - 2 * μ) ^ 2 * Fintype.card X ≤ 2 ^ c := by
  obtain ⟨b, hb, msg, out, herr⟩ := h
  have hadv := card_mul_card_sub_two_mul_errors_le hf msg out
  have hb' : (2 : ℝ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hb
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine le_trans (sq_mul_le_of_adv (cX := Fintype.card X) hμ (Nat.cast_nonneg _) hY
    (by positivity) rfl ?_) hb'
  linarith

/-- **Strict discrepancy bound**: if moreover `2^c < |X|` and `S_f` has a constant column, then
`(1 - 2μ)² |X| < 2^c`. -/
theorem sq_mul_card_lt_two_pow_of_hasUniformOneWayProtocol (hf : HasOrthogonalSignRows f)
    {y₀ : Y} (hy₀ : ∀ x x', f x y₀ = f x' y₀) {c : ℕ} {μ : ℝ} (hμ : μ ≤ 1 / 2)
    (hc : 2 ^ c < Fintype.card X) (h : HasUniformOneWayProtocol f c μ) :
    (1 - 2 * μ) ^ 2 * Fintype.card X < 2 ^ c := by
  obtain ⟨b, hb, msg, out, herr⟩ := h
  have hbX : 2 ^ b < Fintype.card X :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hb) hc
  have hadv := card_mul_card_sub_two_mul_errors_lt hf msg out hbX hy₀
  have hb' : (2 : ℝ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hb
  have hX : (0 : ℝ) < Fintype.card X := by
    have : 0 < Fintype.card X := lt_of_le_of_lt (Nat.zero_le _) hbX
    exact_mod_cast this
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨y₀⟩
  refine lt_of_lt_of_le (sq_mul_lt_of_adv hμ hX hY (by positivity) rfl ?_) hb'
  linarith

omit [Fintype X] in
/-- Precomposing with bijections preserves orthogonal sign rows. -/
theorem HasOrthogonalSignRows.comp_equiv (hf : HasOrthogonalSignRows f) {X' Y' : Type*}
    [Fintype Y'] (e₁ : X' ≃ X) (e₂ : Y' ≃ Y) :
    HasOrthogonalSignRows fun x y => f (e₁ x) (e₂ y) := by
  intro x x' hx
  have h := hf (e₁ x) (e₁ x') (e₁.injective.ne hx)
  rw [← Equiv.sum_comp e₂] at h
  simpa [signMatrix] using h

end Protocols

section InnerProduct

/-- `IP_n` has orthogonal sign rows: `Σ_y (-1)^{x·y} (-1)^{x'·y} = 2ⁿ [x = x']`. -/
theorem hasOrthogonalSignRows_innerProduct (n : ℕ) : HasOrthogonalSignRows (innerProduct n) := by
  intro x x' hx
  have hz : x + x' ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rcases zmod_two_cases' (x i) with h1 | h1 <;> rcases zmod_two_cases' (x' i) with h2 | h2 <;>
      simp_all
  have hmul : ∀ y, signMatrix (innerProduct n) x y * signMatrix (innerProduct n) x' y =
      zmodTwoChar (y ⬝ᵥ (x + x')) := fun y => by
    rw [signMatrix_innerProduct, signMatrix_innerProduct, neg_mul_neg, ← zmodTwoChar_add,
      dotProduct_add, dotProduct_comm y x, dotProduct_comm y x']
  simp only [hmul, sum_zmodTwoChar_dotProduct, hz, ↓reduceIte]

theorem innerProduct_zero_right (n : ℕ) (x : Fin n → ZMod 2) : innerProduct n x 0 = false := by
  simp [innerProduct]

/-- **Inner product, one-way and SMP**: every one-way protocol with `c < n` bits and error
`≤ μ ≤ 1/2` under the uniform distribution has `(1 - 2μ)² 2^n < 2^c`. -/
theorem sq_mul_two_pow_lt_of_hasUniformOneWayProtocol_innerProduct {n c : ℕ} {μ : ℝ}
    (hμ : μ ≤ 1 / 2) (hc : c < n) (h : HasUniformOneWayProtocol (innerProduct n) c μ) :
    (1 - 2 * μ) ^ 2 * 2 ^ n < 2 ^ c := by
  have hX : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
  have := sq_mul_card_lt_two_pow_of_hasUniformOneWayProtocol (hasOrthogonalSignRows_innerProduct n)
    (y₀ := 0) (fun x x' => by rw [innerProduct_zero_right, innerProduct_zero_right]) hμ
    (by rw [hX]; exact Nat.pow_lt_pow_right (by norm_num) hc) h
  rwa [hX, Nat.cast_pow, Nat.cast_ofNat] at this

/-- From `(1/4) 2^n < 2^c` for all `c < n`: no protocol with `c ≤ n - 2` bits. -/
private theorem lt_of_quarter {n c : ℕ} (hc : c < n - 1)
    (h : (1 - 2 * (1 / 4 : ℝ)) ^ 2 * 2 ^ n < 2 ^ c) : False := by
  have hn : n = (n - 2) + 2 := by omega
  have h1 : (2 : ℝ) ^ c ≤ 2 ^ (n - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hn, pow_add] at h
  norm_num at h
  linarith

/-- **`D^{1,u}_{1/4}(IP_n) ≥ n - 1`.** -/
theorem uniformOneWayLowerBound_innerProduct (n : ℕ) :
    UniformOneWayLowerBound (innerProduct n) (n - 1) (1 / 4) := fun c hc hP =>
  lt_of_quarter hc (sq_mul_two_pow_lt_of_hasUniformOneWayProtocol_innerProduct (by norm_num)
    (by omega) hP)

/-- **`D^{∥,u}_{1/4}(IP_n) ≥ n - 1`** (longest message). -/
theorem uniformSMPLowerBound_innerProduct (n : ℕ) :
    UniformSMPLowerBound (innerProduct n) (n - 1) (1 / 4) :=
  (uniformOneWayLowerBound_innerProduct n).uniformSMPLowerBound

/-- The bijection `Bool ≃ ZMod 2` (`true ↦ 1`). -/
def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := bif b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by rcases zmod_two_cases' z with rfl | rfl <;> decide

/-- The inner product `IP_n(x, y) = Σ_i x_i y_i mod 2` on Boolean strings. -/
def innerProductBool (n : ℕ) (x y : Fin n → Bool) : Bool :=
  innerProduct n (fun i => boolEquivZModTwo (x i)) (fun i => boolEquivZModTwo (y i))

theorem hasOrthogonalSignRows_innerProductBool (n : ℕ) :
    HasOrthogonalSignRows (innerProductBool n) :=
  (hasOrthogonalSignRows_innerProduct n).comp_equiv (Equiv.piCongrRight fun _ => boolEquivZModTwo)
    (Equiv.piCongrRight fun _ => boolEquivZModTwo)

theorem innerProductBool_false_right (n : ℕ) (x : Fin n → Bool) :
    innerProductBool n x (fun _ => false) = false := by
  have : (fun _ : Fin n => boolEquivZModTwo false) = 0 := by funext; rfl
  rw [innerProductBool, this, innerProduct_zero_right]

/-- **Boolean inner product, one-way and SMP**: `(1 - 2μ)² 2^n < 2^c` for every one-way protocol
with `c < n` bits and error `≤ μ ≤ 1/2`. -/
theorem sq_mul_two_pow_lt_of_hasUniformOneWayProtocol_innerProductBool {n c : ℕ} {μ : ℝ}
    (hμ : μ ≤ 1 / 2) (hc : c < n) (h : HasUniformOneWayProtocol (innerProductBool n) c μ) :
    (1 - 2 * μ) ^ 2 * 2 ^ n < 2 ^ c := by
  have hX : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have := sq_mul_card_lt_two_pow_of_hasUniformOneWayProtocol
    (hasOrthogonalSignRows_innerProductBool n) (y₀ := fun _ => false)
    (fun x x' => by rw [innerProductBool_false_right, innerProductBool_false_right]) hμ
    (by rw [hX]; exact Nat.pow_lt_pow_right (by norm_num) hc) h
  rwa [hX, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **`D^{1,u}_{1/4}(IP_n) ≥ n - 1`** on Boolean strings. -/
theorem uniformOneWayLowerBound_innerProductBool (n : ℕ) :
    UniformOneWayLowerBound (innerProductBool n) (n - 1) (1 / 4) := fun c hc hP =>
  lt_of_quarter hc (sq_mul_two_pow_lt_of_hasUniformOneWayProtocol_innerProductBool
    (by norm_num) (by omega) hP)

/-- **`D^{∥,u}_{1/4}(IP_n) ≥ n - 1`** on Boolean strings (longest message). -/
theorem uniformSMPLowerBound_innerProductBool (n : ℕ) :
    UniformSMPLowerBound (innerProductBool n) (n - 1) (1 / 4) :=
  (uniformOneWayLowerBound_innerProductBool n).uniformSMPLowerBound

/-- Splitting off the first coordinate: `IP_{m+1}(x, y) = x₀ y₀ ⊕ IP_m(tail x, tail y)`. -/
theorem innerProductBool_succ (m : ℕ) (x y : Fin (m + 1) → Bool) :
    innerProductBool (m + 1) x y =
      ((x 0 && y 0) ^^ innerProductBool m (Fin.tail x) (Fin.tail y)) := by
  unfold innerProductBool innerProduct
  rw [dotProduct, Fin.sum_univ_succ]
  change decide (boolEquivZModTwo (x 0) * boolEquivZModTwo (y 0) +
      ∑ i : Fin m, boolEquivZModTwo (x i.succ) * boolEquivZModTwo (y i.succ) = 1) =
    ((x 0 && y 0) ^^ decide (∑ i : Fin m, boolEquivZModTwo (x i.succ) *
      boolEquivZModTwo (y i.succ) = 1))
  generalize ∑ i : Fin m, boolEquivZModTwo (x i.succ) * boolEquivZModTwo (y i.succ) = s
  cases x 0 <;> cases y 0 <;> rcases zmod_two_cases' s with rfl | rfl <;> decide

/-- **A matching protocol**: Alice and Bob send all but their first bit and the referee outputs
the inner product of the tails; it errs exactly when `x₀ = y₀ = 1`, on a quarter of the pairs.
Hence `D^{∥,u}_{1/4}(IP_{m+1}) ≤ m`. -/
theorem hasUniformSMPProtocol_innerProductBool_succ (m : ℕ) :
    HasUniformSMPProtocol (innerProductBool (m + 1)) m (1 / 4) := by
  classical
  refine ⟨⟨m, m, Fin.tail, Fin.tail, innerProductBool m⟩, le_rfl, le_rfl, ?_⟩
  set T : Finset (Fin (m + 1) → Bool) := univ.filter fun x => x 0 = true with hT
  have hsub : (univ.filter fun xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) =>
      innerProductBool m (Fin.tail xy.1) (Fin.tail xy.2) ≠ innerProductBool (m + 1) xy.1 xy.2) ⊆
      T ×ˢ T := by
    intro xy hxy
    simp only [mem_filter, mem_univ, true_and, innerProductBool_succ] at hxy
    simp only [hT, mem_product, mem_filter, mem_univ, true_and]
    revert hxy
    cases xy.1 0 <;> cases xy.2 0 <;> simp
  have hS : #T = 2 ^ m := by
    have : T = univ.image fun t : Fin m → Bool => (Fin.cons true t : Fin (m + 1) → Bool) := by
      ext x
      simp only [hT, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hx
        exact ⟨Fin.tail x, by rw [← hx, Fin.cons_self_tail]⟩
      · rintro ⟨t, rfl⟩
        rfl
    rw [this, card_image_of_injective _ fun a b h => by simpa using congrArg Fin.tail h,
      card_univ]
    simp
  have hc := card_le_card hsub
  rw [card_product, hS] at hc
  have hc' : (#(univ.filter fun xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) =>
      innerProductBool m (Fin.tail xy.1) (Fin.tail xy.2) ≠ innerProductBool (m + 1) xy.1 xy.2) :
      ℝ) ≤ 2 ^ m * 2 ^ m := by exact_mod_cast hc
  have hX : (Fintype.card (Fin (m + 1) → Bool) : ℝ) = 2 ^ (m + 1) := by simp
  change (#(univ.filter fun xy : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) =>
      innerProductBool m (Fin.tail xy.1) (Fin.tail xy.2) ≠ innerProductBool (m + 1) xy.1 xy.2) :
      ℝ) ≤ _
  rw [hX]
  refine hc'.trans (le_of_eq ?_)
  ring

/-- **`D^{1,u}_{1/4}(IP_n) = D^{∥,u}_{1/4}(IP_n) = n - 1`** for `n ≥ 1`: the protocol sending
`n - 1` bits each errs on a quarter of the pairs, and no one-way (hence no SMP) protocol with
fewer bits does. -/
theorem uniformSMP_innerProductBool_eq {n : ℕ} (hn : 1 ≤ n) :
    HasUniformSMPProtocol (innerProductBool n) (n - 1) (1 / 4) ∧
      UniformSMPLowerBound (innerProductBool n) (n - 1) (1 / 4) ∧
      HasUniformOneWayProtocol (innerProductBool n) (n - 1) (1 / 4) ∧
      UniformOneWayLowerBound (innerProductBool n) (n - 1) (1 / 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hasUniformSMPProtocol_innerProductBool_succ m
  simp only [Nat.add_sub_cancel]
  exact ⟨h, by simpa using uniformSMPLowerBound_innerProductBool (m + 1),
    hasUniformOneWayProtocol_of_hasUniformSMPProtocol h,
    by simpa using uniformOneWayLowerBound_innerProductBool (m + 1)⟩

end InnerProduct

end NLQC.Math
