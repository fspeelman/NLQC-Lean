module

public import NLQC.Math.AdaptiveProcess
public import NLQC.Math.MultiplicativeChernoff

@[expose] public section

/-!
# Chernoff bounds for adaptive processes
-/

namespace NLQC.Math

open Finset

namespace AdaptiveLaw

variable {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω)

/-! ### Basic facts -/

theorem prob_succ (r : ℕ) (E : List Ω → Prop) (h : List Ω) :
    L.prob (r + 1) E h = ∑ o, L.law h o * L.prob r E (o :: h) := rfl

theorem prob_zero (E : List Ω → Prop) [DecidablePred E] (h : List Ω) :
    L.prob 0 E h = if E h then 1 else 0 := by
  unfold prob
  rw [expect_zero]
  by_cases hE : E h <;> simp [hE]

/-- **Monotonicity of `prob` in the event**, needing the inclusion only on histories reached
after `r` rounds. -/
theorem prob_mono {r : ℕ} {E E' : List Ω → Prop} {h : List Ω}
    (hE : ∀ l : List Ω, l.length = h.length + r → E l → E' l) :
    L.prob r E h ≤ L.prob r E' h := by
  classical
  unfold prob
  refine L.expect_mono fun l hl => ?_
  by_cases h1 : E l
  · simp [h1, hE l hl h1]
  · by_cases h2 : E' l <;> simp [h1, h2]

theorem prob_le_one (r : ℕ) (E : List Ω → Prop) (h : List Ω) : L.prob r E h ≤ 1 := by
  classical
  have := L.expect_mono (r := r) (h := h) (F := fun l => if E l then (1 : ℝ) else 0)
    (G := fun _ => 1) fun l _ => by split_ifs <;> norm_num
  rw [expect_const] at this
  unfold prob
  convert this

/-- **Markov's inequality**: if `G ≥ 0`, and `G ≥ 1` on the event, then `Pr[E] ≤ E[G]`. -/
theorem prob_le_expect {r : ℕ} {E : List Ω → Prop} {G : List Ω → ℝ} {h : List Ω}
    (hG0 : ∀ l : List Ω, l.length = h.length + r → 0 ≤ G l)
    (hG1 : ∀ l : List Ω, l.length = h.length + r → E l → 1 ≤ G l) :
    L.prob r E h ≤ L.expect r G h := by
  classical
  unfold prob
  refine L.expect_mono fun l hl => ?_
  split_ifs with hE
  · exact hG1 l hl hE
  · exact hG0 l hl

/-- If `G ≤ 1`, and `G ≤ 0` off the event, then `E[G] ≤ Pr[E]`. -/
theorem expect_le_prob {r : ℕ} {E : List Ω → Prop} {G : List Ω → ℝ} {h : List Ω}
    (hG1 : ∀ l : List Ω, l.length = h.length + r → G l ≤ 1)
    (hG0 : ∀ l : List Ω, l.length = h.length + r → ¬E l → G l ≤ 0) :
    L.expect r G h ≤ L.prob r E h := by
  classical
  unfold prob
  refine L.expect_mono fun l hl => ?_
  split_ifs with hE
  · exact hG1 l hl
  · exact hG0 l hl hE

include L in
theorem nonempty_of_adaptiveLaw : Nonempty Ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have := L.sum_law []
    simp at this
  · exact hΩ

/-- A bound `c k` on the conditional mean of a nonnegative weight is nonnegative. -/
theorem nonneg_of_sum_law_mul_le {g : Ω → ℝ} (hg : ∀ o, 0 ≤ g o) {c : ℕ → ℝ}
    (hc : ∀ h : List Ω, ∑ o, L.law h o * g o ≤ c h.length) (k : ℕ) : 0 ≤ c k := by
  obtain ⟨o₀⟩ := L.nonempty_of_adaptiveLaw
  have := (Finset.sum_nonneg fun o _ => mul_nonneg (L.law_nonneg (List.replicate k o₀) o)
    (hg o)).trans (hc (List.replicate k o₀))
  simpa using this

/-! ### Product weights -/

omit [Fintype Ω] in
theorem prod_map_nonneg {g : Ω → ℝ} (hg : ∀ o, 0 ≤ g o) (l : List Ω) :
    0 ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (hg o) ih

/-- **Product weights, upper bound.** If the conditional mean of `g ≥ 0` after a history of
length `k` is at most `c k`, then `E[∏ g(oᵢ)] ≤ ∏_k c k · (initial weight)`. -/
theorem expect_prod_map_le {g : Ω → ℝ} (hg : ∀ o, 0 ≤ g o) {c : ℕ → ℝ}
    (hc : ∀ h : List Ω, ∑ o, L.law h o * g o ≤ c h.length) (r : ℕ) (h : List Ω) :
    L.expect r (fun l => (l.map g).prod) h ≤
      (∏ k ∈ range r, c (h.length + k)) * (h.map g).prod := by
  have hc0 := L.nonneg_of_sum_law_mul_le hg hc
  induction r generalizing h with
  | zero => simp [expect_zero]
  | succ r ih =>
    rw [expect_succ]
    have hshift : ∏ k ∈ range r, c ((h.length + 1) + k) =
        ∏ k ∈ range r, c (h.length + (k + 1)) :=
      Finset.prod_congr rfl fun k _ => by rw [Nat.add_right_comm, add_assoc]
    calc ∑ o, L.law h o * L.expect r (fun l => (l.map g).prod) (o :: h)
        ≤ ∑ o, L.law h o *
            ((∏ k ∈ range r, c ((o :: h).length + k)) * ((o :: h).map g).prod) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih (o :: h))
            (L.law_nonneg h o)
      _ = (∏ k ∈ range r, c ((h.length + 1) + k)) * (h.map g).prod *
            ∑ o, L.law h o * g o := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          simp only [List.length_cons, List.map_cons, List.prod_cons]
          ring
      _ ≤ (∏ k ∈ range r, c ((h.length + 1) + k)) * (h.map g).prod * c h.length :=
          mul_le_mul_of_nonneg_left (hc h)
            (mul_nonneg (prod_nonneg fun k _ => hc0 _) (prod_map_nonneg hg h))
      _ = (∏ k ∈ range (r + 1), c (h.length + k)) * (h.map g).prod := by
          rw [prod_range_succ', hshift, add_zero]
          ring

/-- **Product weights, lower bound.** If the conditional mean of `g ≥ 0` after a history of
length `k` is at least `c k ≥ 0`, then `E[∏ g(oᵢ)] ≥ ∏_k c k · (initial weight)`. -/
theorem le_expect_prod_map {g : Ω → ℝ} (hg : ∀ o, 0 ≤ g o) {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k)
    (hc : ∀ h : List Ω, c h.length ≤ ∑ o, L.law h o * g o) (r : ℕ) (h : List Ω) :
    (∏ k ∈ range r, c (h.length + k)) * (h.map g).prod ≤
      L.expect r (fun l => (l.map g).prod) h := by
  induction r generalizing h with
  | zero => simp [expect_zero]
  | succ r ih =>
    rw [expect_succ]
    have hshift : ∏ k ∈ range r, c ((h.length + 1) + k) =
        ∏ k ∈ range r, c (h.length + (k + 1)) :=
      Finset.prod_congr rfl fun k _ => by rw [Nat.add_right_comm, add_assoc]
    calc (∏ k ∈ range (r + 1), c (h.length + k)) * (h.map g).prod
        = (∏ k ∈ range r, c ((h.length + 1) + k)) * (h.map g).prod * c h.length := by
          rw [prod_range_succ', hshift, add_zero]
          ring
      _ ≤ (∏ k ∈ range r, c ((h.length + 1) + k)) * (h.map g).prod *
            ∑ o, L.law h o * g o :=
          mul_le_mul_of_nonneg_left (hc h)
            (mul_nonneg (prod_nonneg fun k _ => hc0 _) (prod_map_nonneg hg h))
      _ = ∑ o, L.law h o *
            ((∏ k ∈ range r, c ((o :: h).length + k)) * ((o :: h).map g).prod) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun o _ => ?_
          simp only [List.length_cons, List.map_cons, List.prod_cons]
          ring
      _ ≤ ∑ o, L.law h o * L.expect r (fun l => (l.map g).prod) (o :: h) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih (o :: h))
            (L.law_nonneg h o)

/-! ### Counting outcomes in an event -/

section Count

variable {S : Ω → Prop} [DecidablePred S]

omit [Fintype Ω] in
/-- The number of outcomes of the history `l` in `S`. -/
def countIn (S : Ω → Prop) [DecidablePred S] (l : List Ω) : ℕ :=
  l.countP (fun o => decide (S o))

/-- The conditional probability of `S` after the history `h`. -/
noncomputable def condProb (S : Ω → Prop) [DecidablePred S] (h : List Ω) : ℝ :=
  ∑ o ∈ Finset.univ.filter S, L.law h o

omit [Fintype Ω] in
@[simp] theorem countIn_nil : countIn S [] = 0 := rfl

omit [Fintype Ω] in
theorem countIn_cons (o : Ω) (l : List Ω) :
    countIn S (o :: l) = countIn S l + if S o then 1 else 0 := by
  simp [countIn, List.countP_cons]

omit [Fintype Ω] in
theorem countIn_le_length (l : List Ω) : countIn S l ≤ l.length :=
  List.countP_le_length

omit [Fintype Ω] in
theorem countIn_add_countIn_not (l : List Ω) :
    countIn S l + countIn (fun o => ¬S o) l = l.length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    rw [countIn_cons, countIn_cons, List.length_cons, ← ih]
    by_cases hS : S o <;> simp [hS] <;> omega

omit [Fintype Ω] in
theorem countIn_eq_length_iff (l : List Ω) : countIn S l = l.length ↔ ∀ o ∈ l, S o := by
  simp [countIn, List.countP_eq_length]

theorem condProb_nonneg (h : List Ω) : 0 ≤ L.condProb S h :=
  Finset.sum_nonneg fun o _ => L.law_nonneg h o

theorem condProb_le_one (h : List Ω) : L.condProb S h ≤ 1 := by
  rw [← L.sum_law h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun o _ _ => L.law_nonneg h o

theorem condProb_not (h : List Ω) : L.condProb (fun o => ¬S o) h = 1 - L.condProb S h := by
  rw [← L.sum_law h, ← Finset.sum_filter_add_sum_filter_not Finset.univ S]
  simp only [condProb]
  ring

theorem sum_law_mul_ite (h : List Ω) (a b : ℝ) :
    ∑ o, L.law h o * (if S o then a else b) = L.condProb S h * a + (1 - L.condProb S h) * b := by
  rw [← L.condProb_not]
  simp only [mul_ite, condProb, Finset.sum_mul]
  exact Finset.sum_ite _ _

/-! ### The product rule -/

omit [Fintype Ω] in
theorem prod_map_indicator (l : List Ω) :
    (l.map fun o => if S o then (1 : ℝ) else 0).prod = if ∀ o ∈ l, S o then 1 else 0 := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hS : S o <;> simp [hS]

/-- **Product rule** (all rounds land in `S`): if `S` has conditional probability at most `p`
after every history, then `Pr[all r outcomes in S] ≤ p ^ r`. -/
theorem prob_forall_le_pow {p : ℝ} (hS : ∀ h, L.condProb S h ≤ p) (r : ℕ) :
    L.prob r (fun l => ∀ o ∈ l, S o) [] ≤ p ^ r := by
  have hmean : ∀ h : List Ω, ∑ o, L.law h o * (if S o then (1 : ℝ) else 0) ≤
      (fun _ => p) h.length := fun h => by
    rw [L.sum_law_mul_ite]
    simpa using hS h
  have h1 := L.expect_prod_map_le (g := fun o => if S o then (1 : ℝ) else 0)
    (c := fun _ => p) (fun o => by split_ifs <;> norm_num) hmean r []
  simp only [prod_const, card_range, List.map_nil, List.prod_nil, mul_one] at h1
  refine (L.prob_le_expect (fun l _ => prod_map_nonneg (fun o => by split_ifs <;> norm_num) l)
    fun l _ hl => ?_).trans h1
  simp only [prod_map_indicator, iff_true_intro hl, ↓reduceIte, le_refl]

/-- **Product rule, lower bound**: if `S` has conditional probability at least `p ≥ 0` after
every history, then `Pr[all r outcomes in S] ≥ p ^ r`. -/
theorem pow_le_prob_forall {p : ℝ} (hp : 0 ≤ p) (hS : ∀ h, p ≤ L.condProb S h) (r : ℕ) :
    p ^ r ≤ L.prob r (fun l => ∀ o ∈ l, S o) [] := by
  have hmean : ∀ h : List Ω, (fun _ => p) h.length ≤
      ∑ o, L.law h o * (if S o then (1 : ℝ) else 0) := fun h => by
    rw [L.sum_law_mul_ite]
    simpa using hS h
  have h1 := L.le_expect_prod_map (g := fun o => if S o then (1 : ℝ) else 0)
    (c := fun _ => p) (fun o => by split_ifs <;> norm_num) (fun _ => hp) hmean r []
  simp only [prod_const, card_range, List.map_nil, List.prod_nil, mul_one] at h1
  refine h1.trans (L.expect_le_prob (fun l _ => ?_) fun l _ hl => ?_)
  · rw [prod_map_indicator]
    split_ifs <;> norm_num
  · simp only [prod_map_indicator, iff_false_intro hl, ↓reduceIte, le_refl]

/-! ### Stochastic domination by the binomial law -/

/-- The binomial upper tail `Pr[Bin(r, p) ≥ t]`. -/
noncomputable def binomialTail (r : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1) with t ≤ k, (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k)

/-- `Pr[Bin(r, p) + c ≥ t]`, by the recursion on the first trial. -/
noncomputable def binomialTailFrom (p : ℝ) (t : ℕ) : ℕ → ℕ → ℝ
  | 0, c => if t ≤ c then 1 else 0
  | r + 1, c => p * binomialTailFrom p t r (c + 1) + (1 - p) * binomialTailFrom p t r c

/-- Pascal's rule for binomial weights. -/
theorem choose_mul_pow_succ_succ (p : ℝ) (r k : ℕ) :
    ((r + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (r + 1 - (k + 1)) =
      p * ((r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k)) +
      (1 - p) * ((r.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (r - (k + 1))) := by
  rw [Nat.choose_succ_succ', Nat.cast_add]
  rcases Nat.lt_or_ge r (k + 1) with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, show r + 1 - (k + 1) = r - k by omega]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, r = k + 1 + j := ⟨r - (k + 1), by omega⟩
    rw [show k + 1 + j + 1 - (k + 1) = j + 1 by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - (k + 1) = j by omega]
    ring

/-- The closed form of `binomialTailFrom`. -/
theorem binomialTailFrom_eq (p : ℝ) (t r c : ℕ) :
    binomialTailFrom p t r c = ∑ k ∈ Finset.range (r + 1),
      if t ≤ k + c then (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) else 0 := by
  induction r generalizing c with
  | zero => simp [binomialTailFrom]
  | succ r ih =>
    rw [binomialTailFrom, ih, ih, Finset.sum_range_succ' _ (r + 1)]
    have hq : (∑ k ∈ Finset.range (r + 1),
        if t ≤ k + c then (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) else 0) =
        ∑ k ∈ Finset.range (r + 1 + 1),
          if t ≤ k + c then (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) else 0 := by
      rw [Finset.sum_range_succ _ (r + 1), Nat.choose_succ_self]
      simp
    rw [hq, Finset.sum_range_succ' _ (r + 1)]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [choose_mul_pow_succ_succ, show k + (c + 1) = k + 1 + c by omega]
      split_ifs <;> ring
    · split_ifs
      · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, pow_succ]
        ring
      · simp

theorem binomialTail_eq_binomialTailFrom (r : ℕ) (p : ℝ) (t : ℕ) :
    binomialTail r p t = binomialTailFrom p t r 0 := by
  rw [binomialTailFrom_eq, binomialTail, Finset.sum_filter]
  simp

theorem binomialTailFrom_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t r c : ℕ) :
    binomialTailFrom p t r c ≤ binomialTailFrom p t r (c + 1) := by
  induction r generalizing c with
  | zero =>
    simp only [binomialTailFrom]
    split_ifs <;> first | omega | norm_num
  | succ r ih =>
    simp only [binomialTailFrom]
    have h1 := ih (c + 1)
    have h2 := ih c
    have hq : 0 ≤ 1 - p := by linarith
    nlinarith

/-- The one-step recursion of a function of the count. -/
theorem sum_law_mul_countIn_cons (h : List Ω) (φ : ℕ → ℝ) :
    ∑ o, L.law h o * φ (countIn S (o :: h)) =
      L.condProb S h * φ (countIn S h + 1) + (1 - L.condProb S h) * φ (countIn S h) := by
  rw [← L.sum_law_mul_ite]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [countIn_cons]
  by_cases hS : S o <;> simp [hS]

/-- Domination with an offset: started from the history `h`,
`Pr[countIn S ≥ t] ≤ Pr[Bin(r, p) + countIn S h ≥ t]`. -/
theorem prob_countIn_ge_le_binomialTailFrom {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hS : ∀ h, L.condProb S h ≤ p) (r t : ℕ) (h : List Ω) :
    L.prob r (fun l => t ≤ countIn S l) h ≤ binomialTailFrom p t r (countIn S h) := by
  induction r generalizing h with
  | zero => rw [prob_zero]; rfl
  | succ r ih =>
    rw [prob_succ]
    calc ∑ o, L.law h o * L.prob r (fun l => t ≤ countIn S l) (o :: h)
        ≤ ∑ o, L.law h o * binomialTailFrom p t r (countIn S (o :: h)) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _) (L.law_nonneg h o)
      _ = L.condProb S h * binomialTailFrom p t r (countIn S h + 1) +
            (1 - L.condProb S h) * binomialTailFrom p t r (countIn S h) :=
          L.sum_law_mul_countIn_cons h _
      _ ≤ binomialTailFrom p t (r + 1) (countIn S h) := by
          have hm := binomialTailFrom_mono hp0 hp1 t r (countIn S h)
          have := hS h
          simp only [binomialTailFrom]
          nlinarith

/-- Domination from below with an offset. -/
theorem binomialTailFrom_le_prob_countIn_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hS : ∀ h, p ≤ L.condProb S h) (r t : ℕ) (h : List Ω) :
    binomialTailFrom p t r (countIn S h) ≤ L.prob r (fun l => t ≤ countIn S l) h := by
  induction r generalizing h with
  | zero => rw [prob_zero]; rfl
  | succ r ih =>
    rw [prob_succ]
    calc binomialTailFrom p t (r + 1) (countIn S h)
        ≤ L.condProb S h * binomialTailFrom p t r (countIn S h + 1) +
            (1 - L.condProb S h) * binomialTailFrom p t r (countIn S h) := by
          have hm := binomialTailFrom_mono hp0 hp1 t r (countIn S h)
          have := hS h
          simp only [binomialTailFrom]
          nlinarith
      _ = ∑ o, L.law h o * binomialTailFrom p t r (countIn S (o :: h)) :=
          (L.sum_law_mul_countIn_cons h _).symm
      _ ≤ ∑ o, L.law h o * L.prob r (fun l => t ≤ countIn S l) (o :: h) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _) (L.law_nonneg h o)

/-- **Stochastic domination by the binomial law** (BCS `lem:bound-by-iid`, upper part): if `S`
has conditional probability at most `p` after every history, then
`Pr[countIn S ≥ t] ≤ Pr[Bin(r, p) ≥ t]`. -/
theorem prob_countIn_ge_le_binomialTail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hS : ∀ h, L.condProb S h ≤ p) (r t : ℕ) :
    L.prob r (fun l => t ≤ countIn S l) [] ≤ binomialTail r p t := by
  rw [binomialTail_eq_binomialTailFrom]
  exact L.prob_countIn_ge_le_binomialTailFrom hp0 hp1 hS r t []

/-- **Stochastic domination by the binomial law** (lower part): if `S` has conditional
probability at least `p` after every history, then `Pr[Bin(r, p) ≥ t] ≤ Pr[countIn S ≥ t]`. -/
theorem binomialTail_le_prob_countIn_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hS : ∀ h, p ≤ L.condProb S h) (r t : ℕ) :
    binomialTail r p t ≤ L.prob r (fun l => t ≤ countIn S l) [] := by
  rw [binomialTail_eq_binomialTailFrom]
  exact L.binomialTailFrom_le_prob_countIn_ge hp0 hp1 hS r t []

/-! ### Binary relative entropy -/

/-- The binary relative entropy `D(q‖p) = q log(q/p) + (1-q) log((1-q)/(1-p))` (natural
logarithm). -/
noncomputable def binKL (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

theorem binKL_comm_one_sub (q p : ℝ) : binKL (1 - q) (1 - p) = binKL q p := by
  simp only [binKL, sub_sub_cancel]
  ring

theorem binKL_one (p : ℝ) : binKL 1 p = -Real.log p := by
  simp [binKL, Real.log_inv]

/-- **Variational (Gibbs) lower bound**: `θ q - log(1 - p + p e^θ) ≤ D(q‖p)` for every `θ`
(concavity of the logarithm). -/
theorem mul_sub_log_le_binKL {q p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (θ : ℝ) : θ * q - Real.log (1 - p + p * Real.exp θ) ≤ binKL q p := by
  have hpe : 0 < p * Real.exp θ := by positivity
  have h1p : 0 < 1 - p := by linarith
  rcases hq0.eq_or_lt with rfl | hq0'
  · have hK : binKL 0 p = -Real.log (1 - p) := by simp [binKL, Real.log_inv]
    rw [hK]
    have := Real.log_le_log h1p (by linarith : 1 - p ≤ 1 - p + p * Real.exp θ)
    linarith
  rcases hq1.eq_or_lt with rfl | hq1'
  · rw [binKL_one]
    have := Real.log_le_log hpe (by linarith : p * Real.exp θ ≤ 1 - p + p * Real.exp θ)
    rw [Real.log_mul hp0.ne' (Real.exp_pos θ).ne', Real.log_exp] at this
    linarith
  have h1q : 0 < 1 - q := by linarith
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (div_pos hpe hq0'))
    (Set.mem_Ioi.mpr (div_pos h1p h1q)) hq0 h1q.le (by ring : q + (1 - q) = 1)
  have e1 : q * (p * Real.exp θ / q) + (1 - q) * ((1 - p) / (1 - q)) =
      1 - p + p * Real.exp θ := by
    field_simp
    ring
  simp only [smul_eq_mul] at hc
  rw [e1, Real.log_div hpe.ne' hq0'.ne', Real.log_mul hp0.ne' (Real.exp_pos θ).ne',
    Real.log_exp, Real.log_div h1p.ne' h1q.ne'] at hc
  simp only [binKL]
  rw [Real.log_div hq0'.ne' hp0.ne', Real.log_div h1q.ne' h1p.ne']
  linarith

/-- **Binary Pinsker inequality**: `2 (q - p)² ≤ D(q‖p)`, from the variational bound at
`θ = 4(q - p)` and Hoeffding's lemma. -/
theorem two_mul_sq_le_binKL {q p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * (q - p) ^ 2 ≤ binKL q p := by
  set θ := 4 * (q - p) with hθ
  have h1 := mul_sub_log_le_binKL hp0 hp1 hq0 hq1 θ
  have hH := binary_exp_le hp0.le hp1.le θ
  have h2 : 1 - p + p * Real.exp θ ≤ Real.exp (θ * p + θ ^ 2 / 8) := by
    have e1 : p * Real.exp θ = p * Real.exp (θ * (1 - p)) * Real.exp (θ * p) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have e2 : 1 - p = (1 - p) * Real.exp (-(θ * p)) * Real.exp (θ * p) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have e3 : Real.exp (θ * p + θ ^ 2 / 8) = Real.exp (θ ^ 2 / 8) * Real.exp (θ * p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e3]
    calc 1 - p + p * Real.exp θ
        = (p * Real.exp (θ * (1 - p)) + (1 - p) * Real.exp (-(θ * p))) * Real.exp (θ * p) := by
          rw [add_mul, ← e1, ← e2]
          ring
      _ ≤ Real.exp (θ ^ 2 / 8) * Real.exp (θ * p) :=
          mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le
  have h3 : Real.log (1 - p + p * Real.exp θ) ≤ θ * p + θ ^ 2 / 8 := by
    rw [Real.log_le_iff_le_exp (add_pos_of_pos_of_nonneg (by linarith) (by positivity))]
    exact h2
  have : θ * q - (θ * p + θ ^ 2 / 8) = 2 * (q - p) ^ 2 := by
    rw [hθ]
    ring
  linarith

theorem binKL_nonneg {q p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ binKL q p :=
  le_trans (by positivity) (two_mul_sq_le_binKL hp0 hp1 hq0 hq1)

/-! ### Relative-entropy (Chernoff–Hoeffding) bounds for counts -/

omit [Fintype Ω] in
theorem prod_map_ite_one (a : ℝ) (l : List Ω) :
    (l.map fun o => if S o then a else 1).prod = a ^ countIn S l := by
  induction l with
  | nil => simp
  | cons o l ih =>
    rw [List.map_cons, List.prod_cons, ih, countIn_cons]
    by_cases hS : S o <;> simp [hS, pow_succ, mul_comm]

/-- **The moment generating function bound for counts**: for `θ ≥ 0`,
`Pr[countIn S ≥ s] ≤ (1 - p + p e^θ)^r e^{-θ s}` when `condProb S ≤ p` after every history. -/
theorem prob_countIn_ge_le_pow_mgf {p : ℝ} (hS : ∀ h, L.condProb S h ≤ p) {θ : ℝ}
    (hθ : 0 ≤ θ) (s : ℝ) (r : ℕ) :
    L.prob r (fun l => s ≤ countIn S l) [] ≤
      (1 - p + p * Real.exp θ) ^ r * Real.exp (-(θ * s)) := by
  have he : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  have hg : ∀ o, 0 ≤ (fun o => if S o then Real.exp θ else 1) o := fun o => by
    dsimp only
    split_ifs
    · exact (Real.exp_pos θ).le
    · exact zero_le_one
  have hmean : ∀ h : List Ω, ∑ o, L.law h o * (fun o => if S o then Real.exp θ else 1) o ≤
      (fun _ => 1 - p + p * Real.exp θ) h.length := fun h => by
    simp only [L.sum_law_mul_ite]
    nlinarith [hS h]
  have h1 := L.expect_prod_map_le (g := fun o => if S o then Real.exp θ else 1)
    (c := fun _ => 1 - p + p * Real.exp θ) hg hmean r []
  simp only [prod_const, card_range, List.map_nil, List.prod_nil, mul_one] at h1
  have h2 := L.prob_le_expect (r := r) (h := []) (E := fun l => s ≤ countIn S l)
    (G := fun l => (l.map fun o => if S o then Real.exp θ else 1).prod * Real.exp (-(θ * s)))
    (fun l _ => mul_nonneg (prod_map_nonneg hg l) (Real.exp_pos _).le)
    (fun l _ hl => by
      simp only [prod_map_ite_one, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith))
  rw [expect_mul_const] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)

/-- **Chernoff–Hoeffding bound, upper tail** (adaptive): if `S` has conditional probability
at most `p ∈ (0, 1)` after every history and `p ≤ t ≤ 1`, then
`Pr[countIn S ≥ t r] ≤ e^{-r D(t‖p)}`. -/
theorem prob_countIn_ge_le_exp_binKL {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpt : p ≤ t)
    (ht1 : t ≤ 1) (hS : ∀ h, L.condProb S h ≤ p) (r : ℕ) :
    L.prob r (fun l => t * r ≤ countIn S l) [] ≤ Real.exp (-(r * binKL t p)) := by
  rcases ht1.eq_or_lt with rfl | ht1'
  · rw [binKL_one, show -(r * -Real.log p) = r * Real.log p by ring, Real.exp_nat_mul,
      Real.exp_log hp]
    refine le_trans (L.prob_mono fun l hl hE => ?_) (L.prob_forall_le_pow hS r)
    simp only [List.length_nil, zero_add] at hl
    rw [← countIn_eq_length_iff]
    have h1 := countIn_le_length (S := S) l
    have h2 : (r : ℝ) ≤ countIn S l := by simpa using hE
    have h3 : r ≤ countIn S l := by exact_mod_cast h2
    omega
  · have ht0 : 0 < t := hp.trans_le hpt
    have h1t : 0 < 1 - t := by linarith
    have h1p : 0 < 1 - p := by linarith
    set a := t * (1 - p) / (p * (1 - t)) with ha
    have ha0 : 0 < a := by positivity
    have ha1 : 1 ≤ a := by
      rw [ha, le_div_iff₀ (by positivity)]
      nlinarith
    have h := L.prob_countIn_ge_le_pow_mgf hS (Real.log_nonneg ha1) (t * r) r
    rw [Real.exp_log ha0] at h
    refine h.trans (le_of_eq ?_)
    have hc : 1 - p + p * a = (1 - p) / (1 - t) := by
      rw [ha]
      field_simp
      ring
    have hpow : ((1 - p) / (1 - t)) ^ r = Real.exp (r * Real.log ((1 - p) / (1 - t))) := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos h1p h1t)]
    rw [hc, hpow, ← Real.exp_add]
    congr 1
    have la : Real.log a = Real.log t + Real.log (1 - p) - Real.log p - Real.log (1 - t) := by
      rw [ha, Real.log_div (by positivity) (by positivity), Real.log_mul ht0.ne' h1p.ne',
        Real.log_mul hp.ne' h1t.ne']
      ring
    simp only [binKL]
    rw [la, Real.log_div h1p.ne' h1t.ne', Real.log_div ht0.ne' hp.ne',
      Real.log_div h1t.ne' h1p.ne']
    ring

/-- **Chernoff–Hoeffding bound, lower tail** (adaptive): if `S` has conditional probability
at least `p ∈ (0, 1)` after every history and `0 ≤ t ≤ p`, then
`Pr[countIn S ≤ t r] ≤ e^{-r D(t‖p)}`. -/
theorem prob_countIn_le_le_exp_binKL {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht0 : 0 ≤ t)
    (htp : t ≤ p) (hS : ∀ h, p ≤ L.condProb S h) (r : ℕ) :
    L.prob r (fun l => (countIn S l : ℝ) ≤ t * r) [] ≤ Real.exp (-(r * binKL t p)) := by
  have hS' : ∀ h, L.condProb (fun o => ¬S o) h ≤ 1 - p := fun h => by
    rw [condProb_not]
    linarith [hS h]
  have h := L.prob_countIn_ge_le_exp_binKL (S := fun o => ¬S o) (by linarith) (by linarith)
    (by linarith : 1 - p ≤ 1 - t) (by linarith) hS' r
  rw [binKL_comm_one_sub] at h
  refine le_trans (L.prob_mono fun l hl hE => ?_) h
  simp only [List.length_nil, zero_add] at hl
  have h1 := countIn_add_countIn_not (S := S) l
  rw [hl] at h1
  have h2 : (countIn S l : ℝ) + countIn (fun o => ¬S o) l = r := by exact_mod_cast h1
  linarith

theorem prob_countIn_gt_le_exp_binKL {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpt : p ≤ t)
    (ht1 : t ≤ 1) (hS : ∀ h, L.condProb S h ≤ p) (r : ℕ) :
    L.prob r (fun l => t * r < countIn S l) [] ≤ Real.exp (-(r * binKL t p)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_countIn_ge_le_exp_binKL hp hp1 hpt ht1 hS r)

theorem prob_countIn_lt_le_exp_binKL {p t : ℝ} (hp : 0 < p) (hp1 : p < 1) (ht0 : 0 ≤ t)
    (htp : t ≤ p) (hS : ∀ h, p ≤ L.condProb S h) (r : ℕ) :
    L.prob r (fun l => (countIn S l : ℝ) < t * r) [] ≤ Real.exp (-(r * binKL t p)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_countIn_le_le_exp_binKL hp hp1 ht0 htp hS r)

end Count

/-! ### Multiplicative bounds for adaptive `[0, 1]` scores -/

section Score

variable {T : Ω → ℝ}

omit [Fintype Ω] in
theorem prod_map_exp_mul (T : Ω → ℝ) (θ : ℝ) (l : List Ω) :
    (l.map fun o => Real.exp (θ * T o)).prod = Real.exp (θ * scoreSum T l) := by
  induction l with
  | nil => simp [scoreSum]
  | cons o l ih => rw [List.map_cons, List.prod_cons, ih, scoreSum_cons, mul_add, Real.exp_add]

/-- **The moment generating function bound for adaptive `[0, 1]` scores, upper tail.** If the
conditional mean of the score after a history of length `k` is at most `m k`, then for `θ ≥ 0`,
`Pr[Σ T ≥ a] ≤ exp(-(θ a - (e^θ - 1) Σ_{k<r} m k))`. -/
theorem prob_scoreSum_ge_le_exp_mgf (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, ∑ o, L.law h o * T o ≤ m h.length) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ)
    (r : ℕ) :
    L.prob r (fun l => a ≤ scoreSum T l) [] ≤
      Real.exp (-(θ * a - (Real.exp θ - 1) * ∑ k ∈ range r, m k)) := by
  have he : 0 ≤ Real.exp θ - 1 := by linarith [Real.one_le_exp hθ]
  have hstep : ∀ h : List Ω, ∑ o, L.law h o * Real.exp (θ * T o) ≤
      (fun k => Real.exp (m k * (Real.exp θ - 1))) h.length := by
    intro h
    calc ∑ o, L.law h o * Real.exp (θ * T o)
        ≤ ∑ o, L.law h o * (1 + T o * (Real.exp θ - 1)) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
            (exp_mul_le_one_add_mul_exp_sub_one (hT0 o) (hT1 o) θ) (L.law_nonneg h o)
      _ = 1 + (∑ o, L.law h o * T o) * (Real.exp θ - 1) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, L.sum_law, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun o _ => by ring
      _ ≤ 1 + m h.length * (Real.exp θ - 1) := by
          linarith [mul_le_mul_of_nonneg_right (hmean h) he]
      _ ≤ Real.exp (m h.length * (Real.exp θ - 1)) := by
          linarith [Real.add_one_le_exp (m h.length * (Real.exp θ - 1))]
  have hg : ∀ o, 0 ≤ Real.exp (θ * T o) := fun o => (Real.exp_pos _).le
  have h1 := L.expect_prod_map_le (g := fun o => Real.exp (θ * T o))
    (c := fun k => Real.exp (m k * (Real.exp θ - 1))) hg hstep r []
  simp only [List.length_nil, zero_add, List.map_nil, List.prod_nil, mul_one,
    ← Real.exp_sum] at h1
  have h2 := L.prob_le_expect (r := r) (h := []) (E := fun l => a ≤ scoreSum T l)
    (G := fun l => (l.map fun o => Real.exp (θ * T o)).prod * Real.exp (-(θ * a)))
    (fun l _ => mul_nonneg (prod_map_nonneg hg l) (Real.exp_pos _).le)
    (fun l _ hl => by
      simp only [prod_map_exp_mul, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith))
  rw [expect_mul_const] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← Real.exp_add, ← Finset.sum_mul]
  congr 1
  ring

/-- **The moment generating function bound for adaptive `[0, 1]` scores, lower tail.** If the
conditional mean of the score after a history of length `k` is at least `m k`, then for `θ ≥ 0`,
`Pr[Σ T ≤ a] ≤ exp(θ a + (e^{-θ} - 1) Σ_{k<r} m k)`. -/
theorem prob_scoreSum_le_le_exp_mgf (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, m h.length ≤ ∑ o, L.law h o * T o) {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ)
    (r : ℕ) :
    L.prob r (fun l => scoreSum T l ≤ a) [] ≤
      Real.exp (θ * a + (Real.exp (-θ) - 1) * ∑ k ∈ range r, m k) := by
  have he : Real.exp (-θ) - 1 ≤ 0 := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : -θ ≤ 0)]
  have hstep : ∀ h : List Ω, ∑ o, L.law h o * Real.exp (-θ * T o) ≤
      (fun k => Real.exp (m k * (Real.exp (-θ) - 1))) h.length := by
    intro h
    calc ∑ o, L.law h o * Real.exp (-θ * T o)
        ≤ ∑ o, L.law h o * (1 + T o * (Real.exp (-θ) - 1)) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
            (exp_mul_le_one_add_mul_exp_sub_one (hT0 o) (hT1 o) (-θ)) (L.law_nonneg h o)
      _ = 1 + (∑ o, L.law h o * T o) * (Real.exp (-θ) - 1) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, L.sum_law, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun o _ => by ring
      _ ≤ 1 + m h.length * (Real.exp (-θ) - 1) := by
          linarith [mul_le_mul_of_nonpos_right (hmean h) he]
      _ ≤ Real.exp (m h.length * (Real.exp (-θ) - 1)) := by
          linarith [Real.add_one_le_exp (m h.length * (Real.exp (-θ) - 1))]
  have hg : ∀ o, 0 ≤ Real.exp (-θ * T o) := fun o => (Real.exp_pos _).le
  have h1 := L.expect_prod_map_le (g := fun o => Real.exp (-θ * T o))
    (c := fun k => Real.exp (m k * (Real.exp (-θ) - 1))) hg hstep r []
  simp only [List.length_nil, zero_add, List.map_nil, List.prod_nil, mul_one,
    ← Real.exp_sum] at h1
  have h2 := L.prob_le_expect (r := r) (h := []) (E := fun l => scoreSum T l ≤ a)
    (G := fun l => (l.map fun o => Real.exp (-θ * T o)).prod * Real.exp (θ * a))
    (fun l _ => mul_nonneg (prod_map_nonneg hg l) (Real.exp_pos _).le)
    (fun l _ hl => by
      simp only [prod_map_exp_mul, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith))
  rw [expect_mul_const] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (le_of_eq ?_))
  rw [← Real.exp_add, ← Finset.sum_mul]
  congr 1
  ring

/-- Conditional mean bounds of nonnegative scores are nonnegative. -/
theorem sum_mean_bound_nonneg (hT0 : ∀ o, 0 ≤ T o) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, ∑ o, L.law h o * T o ≤ m h.length) (r : ℕ) :
    0 ≤ ∑ k ∈ range r, m k :=
  Finset.sum_nonneg fun k _ => L.nonneg_of_sum_law_mul_le hT0 hmean k

/-- **Bennett form of the multiplicative Chernoff bound** (adaptive, `[0, 1]` scores,
round-dependent conditional mean bounds `m k`, `μ ≥ Σ_{k<r} m k`, `δ ≥ 0`):
`Pr[Σ T ≥ (1 + δ) μ] ≤ exp(-μ((1 + δ) log(1 + δ) - δ))`. -/
theorem prob_scoreSum_ge_le_bennett (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, ∑ o, L.law h o * T o ≤ m h.length) {μ δ : ℝ} (r : ℕ)
    (hμ : ∑ k ∈ range r, m k ≤ μ) (hδ : 0 ≤ δ) :
    L.prob r (fun l => (1 + δ) * μ ≤ scoreSum T l) [] ≤
      Real.exp (-(μ * ((1 + δ) * Real.log (1 + δ) - δ))) := by
  have h1δ : 0 < 1 + δ := by linarith
  have h := L.prob_scoreSum_ge_le_exp_mgf hT0 hT1 hmean
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + δ))
    ((1 + δ) * μ) r
  rw [Real.exp_log h1δ] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have : (1 + δ - 1) * ∑ k ∈ range r, m k ≤ (1 + δ - 1) * μ :=
    mul_le_mul_of_nonneg_left hμ (by linarith)
  nlinarith

/-- **Multiplicative Chernoff bound, upper tail** (adaptive, `[0, 1]` scores, conditional mean
after a history of length `k` at most `m k`, `μ ≥ Σ_{k<r} m k`, `δ ≥ 0`):
`Pr[Σ T ≥ (1 + δ) μ] ≤ exp(-δ² μ / (2 + δ))`. -/
theorem prob_scoreSum_ge_le_mul (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, ∑ o, L.law h o * T o ≤ m h.length) {μ δ : ℝ} (r : ℕ)
    (hμ : ∑ k ∈ range r, m k ≤ μ) (hδ : 0 ≤ δ) :
    L.prob r (fun l => (1 + δ) * μ ≤ scoreSum T l) [] ≤ Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  have hμ0 : 0 ≤ μ := (L.sum_mean_bound_nonneg hT0 hmean r).trans hμ
  refine (L.prob_scoreSum_ge_le_bennett hT0 hT1 hmean r hμ hδ).trans (Real.exp_le_exp.mpr ?_)
  have := mul_le_mul_of_nonneg_left (sq_div_two_add_le_bennett hδ) hμ0
  have e : δ ^ 2 * μ / (2 + δ) = μ * (δ ^ 2 / (2 + δ)) := by ring
  linarith

/-- **The doubling Chernoff bound** (EFSS `lem:chernoff`, adaptive form):
`Pr[Σ T ≥ 2μ] ≤ exp(-μ/3)` when `μ ≥ Σ_{k<r} m k`. -/
theorem prob_scoreSum_ge_two_mul_le (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, ∑ o, L.law h o * T o ≤ m h.length) {μ : ℝ} (r : ℕ)
    (hμ : ∑ k ∈ range r, m k ≤ μ) :
    L.prob r (fun l => 2 * μ ≤ scoreSum T l) [] ≤ Real.exp (-(μ / 3)) := by
  have h := L.prob_scoreSum_ge_le_mul hT0 hT1 hmean r hμ zero_le_one
  norm_num at h
  convert h using 3

/-- **The doubling Chernoff bound, strict form** (EFSS `lem:chernoff`, adaptive):
`Pr[Σ T > 2μ] ≤ exp(-μ/3)`. -/
theorem prob_scoreSum_gt_two_mul_le (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, ∑ o, L.law h o * T o ≤ m h.length) {μ : ℝ} (r : ℕ)
    (hμ : ∑ k ∈ range r, m k ≤ μ) :
    L.prob r (fun l => 2 * μ < scoreSum T l) [] ≤ Real.exp (-(μ / 3)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_scoreSum_ge_two_mul_le hT0 hT1 hmean r hμ)

/-- **Multiplicative Chernoff bound, lower tail** (adaptive, `[0, 1]` scores, conditional mean
after a history of length `k` at least `m k`, `μ ≤ Σ_{k<r} m k`, `δ ≥ 0`):
`Pr[Σ T ≤ (1 - δ) μ] ≤ exp(-δ² μ / 2)`. -/
theorem prob_scoreSum_le_le_mul (hT0 : ∀ o, 0 ≤ T o) (hT1 : ∀ o, T o ≤ 1) {m : ℕ → ℝ}
    (hmean : ∀ h : List Ω, m h.length ≤ ∑ o, L.law h o * T o) {μ δ : ℝ} (r : ℕ)
    (hμ : μ ≤ ∑ k ∈ range r, m k) (hδ : 0 ≤ δ) :
    L.prob r (fun l => scoreSum T l ≤ (1 - δ) * μ) [] ≤ Real.exp (-(δ ^ 2 * μ / 2)) := by
  rcases lt_or_ge μ 0 with hμ0 | hμ0
  · refine (L.prob_le_one _ _ _).trans (Real.one_le_exp ?_)
    have : δ ^ 2 * μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hμ0.le
    linarith
  refine (L.prob_scoreSum_le_le_exp_mgf hT0 hT1 hmean hδ ((1 - δ) * μ) r).trans
    (Real.exp_le_exp.mpr ?_)
  have he := exp_le_one_add_add_sq_div_two_of_nonpos (by linarith : -δ ≤ 0)
  have he1 : Real.exp (-δ) - 1 ≤ 0 := by linarith [Real.exp_le_one_iff.mpr (by linarith : -δ ≤ 0)]
  have h1 : (Real.exp (-δ) - 1) * ∑ k ∈ range r, m k ≤ (Real.exp (-δ) - 1) * μ :=
    mul_le_mul_of_nonpos_left hμ he1
  have h2 : (Real.exp (-δ) - 1) * μ ≤ (-δ + (-δ) ^ 2 / 2) * μ :=
    mul_le_mul_of_nonneg_right (by linarith) hμ0
  nlinarith

end Score

/-! ### Multiplicative and Hoeffding bounds for counts -/

section CountBounds

variable {S : Ω → Prop} [DecidablePred S]

omit [Fintype Ω] in
theorem scoreSum_indicator (l : List Ω) :
    scoreSum (fun o => if S o then (1 : ℝ) else 0) l = countIn S l := by
  induction l with
  | nil => simp [scoreSum]
  | cons o l ih =>
    rw [scoreSum_cons, ih, countIn_cons]
    by_cases hS : S o <;> simp [hS, add_comm]

theorem sum_law_mul_indicator (h : List Ω) :
    ∑ o, L.law h o * (if S o then (1 : ℝ) else 0) = L.condProb S h := by
  rw [L.sum_law_mul_ite]
  ring

/-- **Multiplicative Chernoff bound for counts, upper tail** (adaptive): if `S` has conditional
probability at most `p` after every history and `0 ≤ δ ≤ 1`, then
`Pr[countIn S ≥ (1 + δ) p r] ≤ exp(-δ² p r / 3)`. -/
theorem prob_countIn_ge_le_mul {p : ℝ} (hp : 0 < p) (_hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hS : ∀ h, L.condProb S h ≤ p) (r : ℕ) :
    L.prob r (fun l => (1 + δ) * p * r ≤ countIn S l) [] ≤ Real.exp (-(δ ^ 2 * p * r / 3)) := by
  have h := L.prob_scoreSum_ge_le_mul (T := fun o => if S o then (1 : ℝ) else 0)
    (fun o => by split_ifs <;> norm_num) (fun o => by split_ifs <;> norm_num) (m := fun _ => p)
    (fun h => by rw [L.sum_law_mul_indicator]; exact hS h) (μ := p * r) r
    (by simp [mul_comm]) hδ
  refine le_trans (L.prob_mono fun l _ hl => ?_) (h.trans (Real.exp_le_exp.mpr ?_))
  · rw [scoreSum_indicator]
    linarith
  · have h0 : 0 ≤ δ ^ 2 * (p * r) := by positivity
    have h3 : δ ^ 2 * (p * r) / 3 ≤ δ ^ 2 * (p * r) / (2 + δ) :=
      div_le_div_of_nonneg_left h0 (by linarith) (by linarith)
    have e : δ ^ 2 * p * r / 3 = δ ^ 2 * (p * r) / 3 := by ring
    linarith

/-- **Multiplicative Chernoff bound for counts, lower tail** (adaptive): if `S` has conditional
probability at least `p` after every history and `0 ≤ δ ≤ 1`, then
`Pr[countIn S ≤ (1 - δ) p r] ≤ exp(-δ² p r / 2)`. -/
theorem prob_countIn_le_le_mul {p : ℝ} (_hp : 0 < p) (_hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (_hδ1 : δ ≤ 1) (hS : ∀ h, p ≤ L.condProb S h) (r : ℕ) :
    L.prob r (fun l => (countIn S l : ℝ) ≤ (1 - δ) * p * r) [] ≤
      Real.exp (-(δ ^ 2 * p * r / 2)) := by
  have h := L.prob_scoreSum_le_le_mul (T := fun o => if S o then (1 : ℝ) else 0)
    (fun o => by split_ifs <;> norm_num) (fun o => by split_ifs <;> norm_num) (m := fun _ => p)
    (fun h => by rw [L.sum_law_mul_indicator]; exact hS h) (μ := p * r) r
    (by simp [mul_comm]) hδ
  refine le_trans (L.prob_mono fun l _ hl => ?_) (h.trans (le_of_eq ?_))
  · rw [scoreSum_indicator]
    linarith
  · congr 1
    ring

theorem prob_countIn_gt_le_mul {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hS : ∀ h, L.condProb S h ≤ p) (r : ℕ) :
    L.prob r (fun l => (1 + δ) * p * r < countIn S l) [] ≤ Real.exp (-(δ ^ 2 * p * r / 3)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_countIn_ge_le_mul hp hp1 hδ hδ1 hS r)

theorem prob_countIn_lt_le_mul {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hS : ∀ h, p ≤ L.condProb S h) (r : ℕ) :
    L.prob r (fun l => (countIn S l : ℝ) < (1 - δ) * p * r) [] ≤
      Real.exp (-(δ ^ 2 * p * r / 2)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_countIn_le_le_mul hp hp1 hδ hδ1 hS r)

/-- **Hoeffding bound for counts, upper tail** (adaptive): if `S` has conditional probability
at most `p` after every history and `s ≥ 0`, then `Pr[countIn S ≥ (p + s) r] ≤ exp(-2 r s²)`. -/
theorem prob_countIn_ge_le_hoeffding {p s : ℝ} (hS : ∀ h, L.condProb S h ≤ p) (hs : 0 ≤ s)
    (r : ℕ) :
    L.prob r (fun l => (p + s) * r ≤ countIn S l) [] ≤ Real.exp (-(2 * r * s ^ 2)) := by
  have h := L.prob_scoreSum_ge_le (T := fun o => if S o then (1 : ℝ) else 0) (a := 0) (b := 1)
    (fun o => by split_ifs <;> norm_num) zero_lt_one
    (fun h => by rw [L.sum_law_mul_indicator]; exact hS h) hs r
  refine le_trans (L.prob_mono fun l _ hl => ?_) (h.trans (le_of_eq ?_))
  · rw [scoreSum_indicator]
    linarith
  · norm_num

/-- **Hoeffding bound for counts, lower tail** (adaptive): if `S` has conditional probability
at least `p` after every history and `s ≥ 0`, then `Pr[countIn S ≤ (p - s) r] ≤ exp(-2 r s²)`. -/
theorem prob_countIn_le_le_hoeffding {p s : ℝ} (hS : ∀ h, p ≤ L.condProb S h) (hs : 0 ≤ s)
    (r : ℕ) :
    L.prob r (fun l => (countIn S l : ℝ) ≤ (p - s) * r) [] ≤ Real.exp (-(2 * r * s ^ 2)) := by
  have hS' : ∀ h, L.condProb (fun o => ¬S o) h ≤ 1 - p := fun h => by
    rw [condProb_not]
    linarith [hS h]
  refine le_trans (L.prob_mono fun l hl hE => ?_)
    (L.prob_countIn_ge_le_hoeffding (S := fun o => ¬S o) hS' hs r)
  simp only [List.length_nil, zero_add] at hl
  have h1 := countIn_add_countIn_not (S := S) l
  rw [hl] at h1
  have h2 : (countIn S l : ℝ) + countIn (fun o => ¬S o) l = r := by exact_mod_cast h1
  linarith

theorem prob_countIn_gt_le_hoeffding {p s : ℝ} (hS : ∀ h, L.condProb S h ≤ p) (hs : 0 ≤ s)
    (r : ℕ) :
    L.prob r (fun l => (p + s) * r < countIn S l) [] ≤ Real.exp (-(2 * r * s ^ 2)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_countIn_ge_le_hoeffding hS hs r)

theorem prob_countIn_lt_le_hoeffding {p s : ℝ} (hS : ∀ h, p ≤ L.condProb S h) (hs : 0 ≤ s)
    (r : ℕ) :
    L.prob r (fun l => (countIn S l : ℝ) < (p - s) * r) [] ≤ Real.exp (-(2 * r * s ^ 2)) :=
  (L.prob_mono fun _ _ hl => hl.le).trans (L.prob_countIn_le_le_hoeffding hS hs r)

end CountBounds

end AdaptiveLaw

end NLQC.Math
