module

public import NLQC.Math.AdaptiveChernoff
public import NLQC.Math.TranspositionSum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-!
# Random SWAP tests estimate a transposition-sum eigenvalue
-/

namespace NLQC.Math

open Matrix Equiv Finset

/-! ### Adaptive laws: union bound and the i.i.d. Bernoulli law -/

namespace AdaptiveLaw

variable {Ω : Type*} [Fintype Ω] (L : AdaptiveLaw Ω)

theorem expect_add (r : ℕ) (F G : List Ω → ℝ) (h : List Ω) :
    L.expect r (fun l => F l + G l) h = L.expect r F h + L.expect r G h := by
  induction r generalizing h with
  | zero => rfl
  | succ r ih => simp only [expect_succ, ih, mul_add, Finset.sum_add_distrib]

/-- **Union bound** for adaptive processes. -/
theorem prob_or_le_add_prob (r : ℕ) (E E' : List Ω → Prop) (h : List Ω) :
    L.prob r (fun l => E l ∨ E' l) h ≤ L.prob r E h + L.prob r E' h := by
  classical
  unfold prob
  rw [← expect_add]
  refine L.expect_mono fun l _ => ?_
  by_cases h1 : E l <;> by_cases h2 : E' l <;> simp [h1, h2]

end AdaptiveLaw

/-- The i.i.d. Bernoulli process with `Pr[true] = p`. -/
noncomputable def bernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : AdaptiveLaw Bool where
  law _ x := if x then p else 1 - p
  law_nonneg _ x := by cases x <;> simp [hp0, hp1]
  sum_law _ := by simp

theorem condProb_bernoulliLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : List Bool) :
    (bernoulliLaw p hp0 hp1).condProb (· = true) h = p := by
  simp [AdaptiveLaw.condProb, bernoulliLaw, Finset.filter_eq']

/-- The outcome sign `+1` for `true`, `-1` for `false`. -/
def boolSign (x : Bool) : ℝ := if x then 1 else -1

/-- The mean of the score `∑ boolSign` grows by `2p - 1` per round. -/
theorem expect_bernoulliLaw_scoreSum {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    (h : List Bool) :
    (bernoulliLaw p hp0 hp1).expect L (AdaptiveLaw.scoreSum boolSign) h =
      AdaptiveLaw.scoreSum boolSign h + L * (2 * p - 1) := by
  induction L generalizing h with
  | zero => simp [AdaptiveLaw.expect_zero]
  | succ L ih =>
    rw [AdaptiveLaw.expect_succ, Fintype.sum_bool, ih, ih]
    simp only [AdaptiveLaw.scoreSum_cons, bernoulliLaw, boolSign, ite_true, Bool.false_eq_true,
      ite_false]
    push_cast
    ring

theorem scoreSum_boolSign (l : List Bool) :
    AdaptiveLaw.scoreSum boolSign l =
      2 * (AdaptiveLaw.countIn (· = true) l : ℝ) - l.length := by
  induction l with
  | nil => simp [AdaptiveLaw.scoreSum]
  | cons x l ih =>
    rw [AdaptiveLaw.scoreSum_cons, ih, AdaptiveLaw.countIn_cons]
    cases x
    · simp only [boolSign, Bool.false_eq_true, ite_false, List.length_cons]
      push_cast; ring
    · simp only [boolSign, ite_true, List.length_cons]
      push_cast; ring

/-! ### Sequential instruments -/

section Sequential

variable {n Ω : Type*} [Fintype n] [Fintype Ω]

/-- **The expectation of a function of the outcome record** of `L` sequential instruments
`Φ : Ω → (states → states)` (unnormalized states), starting from `σ` after the record `h`
(most recent outcome first): `∑_{x₁…x_L} F(x_L ⋯ x₁ h) Re Tr Φ_{x_L} ⋯ Φ_{x₁}(σ)`. -/
noncomputable def seqOutcomeExpect (Φ : Ω → Matrix n n ℂ → Matrix n n ℂ) :
    ℕ → (List Ω → ℝ) → Matrix n n ℂ → List Ω → ℝ
  | 0, F, σ, h => F h * (trace σ).re
  | L + 1, F, σ, h => ∑ x, seqOutcomeExpect Φ L F (Φ x σ) (x :: h)

/-- The probability of an event on the outcome record. -/
noncomputable def seqOutcomeProb (Φ : Ω → Matrix n n ℂ → Matrix n n ℂ) (L : ℕ)
    (E : List Ω → Prop) (σ : Matrix n n ℂ) (h : List Ω) : ℝ :=
  open Classical in seqOutcomeExpect Φ L (fun l => if E l then 1 else 0) σ h

/-- **Instruments with a state-independent outcome law on an invariant set**: if `Φ_x` maps
the set `S` into itself and `Re Tr Φ_x(σ) = q(x) Re Tr σ` on `S`, the outcome record is the
i.i.d. process with law `q`. -/
theorem seqOutcomeExpect_eq_of_trace {Φ : Ω → Matrix n n ℂ → Matrix n n ℂ}
    {S : Set (Matrix n n ℂ)} (Q : AdaptiveLaw Ω) (hQ : ∀ h x, Q.law h x = Q.law [] x)
    (hS : ∀ x, ∀ σ ∈ S, Φ x σ ∈ S) (htr : ∀ x, ∀ σ ∈ S, (trace (Φ x σ)).re =
      Q.law [] x * (trace σ).re) (L : ℕ) (F : List Ω → ℝ) {σ : Matrix n n ℂ} (hσ : σ ∈ S)
    (h : List Ω) : seqOutcomeExpect Φ L F σ h = (trace σ).re * Q.expect L F h := by
  induction L generalizing σ h with
  | zero => simp [seqOutcomeExpect, AdaptiveLaw.expect_zero, mul_comm]
  | succ L ih =>
    simp only [seqOutcomeExpect, AdaptiveLaw.expect_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih (hS x σ hσ), htr x σ hσ, hQ h x]
    ring

end Sequential

/-! ### Random SWAP tests -/

section SwapTest

variable {r : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (ρ : Perm (Fin r) →* Matrix n n ℂ)

/-- **The SWAP-test projector** `Π_x = (1 + x ρ(a b))/2`, `x = ±1`. -/
noncomputable def swapTestProj (a b : Fin r) (x : Bool) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + Complex.ofReal (boolSign x) • ρ (swap a b))

/-- **One random SWAP test** with outcome `x`: a uniformly random ordered pair `a ≠ b`, then
`Π_x`; the pair is forgotten. -/
noncomputable def randomSwapTestMap (x : Bool) (σ : Matrix n n ℂ) : Matrix n n ℂ :=
  ((r * (r - 1) : ℕ) : ℂ)⁻¹ •
    ∑ a, ∑ b, if a ≠ b then swapTestProj ρ a b x * σ * swapTestProj ρ a b x else 0

theorem half_one_add_smul_mul_self {M : Matrix n n ℂ} (hM : M * M = 1) {c : ℂ}
    (hc : c * c = 1) :
    ((1 / 2 : ℂ) • (1 + c • M)) * ((1 / 2 : ℂ) • (1 + c • M)) = (1 / 2 : ℂ) • (1 + c • M) := by
  have h2 : (1 + c • M) * (1 + c • M) = (2 : ℂ) • (1 + c • M) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hM, smul_smul, hc]
    module
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, smul_smul]
  norm_num

theorem swapTestProj_mul_self (a b : Fin r) (x : Bool) :
    swapTestProj ρ a b x * swapTestProj ρ a b x = swapTestProj ρ a b x :=
  half_one_add_smul_mul_self (map_swap_mul_self ρ a b) (by cases x <;> simp [boolSign])

theorem commute_transpositionSum_swapTestProj (a b : Fin r) (x : Bool) :
    Commute (transpositionSum ρ) (swapTestProj ρ a b x) := by
  unfold swapTestProj
  exact ((Commute.one_right _).add_right
    ((commute_transpositionSum ρ _).smul_right _)).smul_right _

theorem sum_offDiag_one : ∑ a : Fin r, ∑ b : Fin r, (if a ≠ b then (1 : ℂ) else 0) =
    ((r * (r - 1) : ℕ) : ℂ) := by
  have : ∀ a : Fin r, ∑ b : Fin r, (if a ≠ b then (1 : ℂ) else 0) = ((r - 1 : ℕ) : ℂ) := by
    intro a
    rw [Finset.sum_boole]
    congr 1
    rw [Finset.filter_ne, Finset.card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  simp only [this, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {ρ}

/-- **[AN, Eq. (13)]**: on the `k`-eigenspace of `K`, a random SWAP test has outcome `x` with
probability `½(1 + x · 2k/(r(r-1)))`. -/
theorem trace_randomSwapTestMap (hr : 2 ≤ r) {k : ℂ} {σ : Matrix n n ℂ}
    (hσ : transpositionSum ρ * σ = k • σ) (x : Bool) :
    trace (randomSwapTestMap ρ x σ) =
      (1 / 2 : ℂ) * (1 + ((boolSign x : ℝ) : ℂ) * (2 * k / ((r * (r - 1) : ℕ) : ℂ))) *
        trace σ := by
  have hB : ((r * (r - 1) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have hterm : ∀ a b : Fin r, trace (swapTestProj ρ a b x * σ * swapTestProj ρ a b x) =
      (1 / 2 : ℂ) * (trace σ + ((boolSign x : ℝ) : ℂ) * trace (ρ (swap a b) * σ)) := by
    intro a b
    rw [trace_mul_comm, ← Matrix.mul_assoc, swapTestProj_mul_self]
    simp only [swapTestProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul,
      trace_add, smul_eq_mul]
  have hK : ∑ a : Fin r, ∑ b : Fin r,
      (if a ≠ b then trace (ρ (swap a b) * σ) else 0) = 2 * k * trace σ := by
    have e : (∑ a : Fin r, ∑ b : Fin r, if a ≠ b then trace (ρ (swap a b) * σ) else 0) =
        trace ((∑ a : Fin r, ∑ b : Fin r, if a ≠ b then ρ (swap a b) else 0) * σ) := by
      rw [Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [e, sum_offDiag_swap, Matrix.smul_mul, hσ, smul_smul, trace_smul, smul_eq_mul]
  rw [randomSwapTestMap, trace_smul, trace_sum]
  simp only [trace_sum, apply_ite trace, trace_zero, hterm]
  have e : ∀ a b : Fin r, (if a ≠ b then (1 / 2 : ℂ) *
      (trace σ + ((boolSign x : ℝ) : ℂ) * trace (ρ (swap a b) * σ)) else 0) =
      (1 / 2 : ℂ) * (trace σ * (if a ≠ b then 1 else 0) +
        ((boolSign x : ℝ) : ℂ) * (if a ≠ b then trace (ρ (swap a b) * σ) else 0)) := by
    intro a b; split_ifs <;> simp
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, sum_offDiag_one, hK, smul_eq_mul]
  field_simp

/-- The random SWAP test preserves the `k`-eigenspace of `K`. -/
theorem mul_randomSwapTestMap {k : ℂ} {σ : Matrix n n ℂ}
    (hσ : transpositionSum ρ * σ = k • σ) (x : Bool) :
    transpositionSum ρ * randomSwapTestMap ρ x σ = k • randomSwapTestMap ρ x σ := by
  simp only [randomSwapTestMap, Matrix.mul_smul, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (commute_transpositionSum_swapTestProj ρ a b x).eq, Matrix.mul_assoc _ _ σ, hσ]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm k]
  · simp

/-- The outcome law `Pr[+] = ½(1 + 2k/(r(r-1)))` of a random SWAP test on a `k`-eigenstate. -/
noncomputable def swapTestLaw (r : ℕ) (k : ℝ) (hk : 2 * |k| ≤ r * (r - 1 : ℝ))
    (hr : 2 ≤ r) : AdaptiveLaw Bool :=
  bernoulliLaw ((1 + 2 * k / (r * (r - 1 : ℝ))) / 2)
    (by
      have : 0 < (r : ℝ) * (r - 1) := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      have h1 : -1 ≤ 2 * k / (r * (r - 1 : ℝ)) := by
        rw [le_div_iff₀ this]; linarith [neg_abs_le k]
      linarith)
    (by
      have : 0 < (r : ℝ) * (r - 1) := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith
      have h1 : 2 * k / (r * (r - 1 : ℝ)) ≤ 1 := by
        rw [div_le_iff₀ this]; linarith [le_abs_self k]
      linarith)

theorem natCast_mul_pred (hr : 2 ≤ r) :
    (((r * (r - 1) : ℕ) : ℂ)) = (((r : ℝ) * ((r : ℝ) - 1) : ℝ) : ℂ) := by
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
  push_cast
  ring

/-- **The outcome record of random SWAP tests on a `k`-eigenstate is i.i.d.** ([AN, proof of
Claim `claim:estimate`]): for every function `F` of the record, its expectation under the
measurement statistics is `Tr σ` times its expectation under `swapTestLaw`. -/
theorem seqOutcomeExpect_randomSwapTest (hr : 2 ≤ r) {k : ℝ} (hk : 2 * |k| ≤ r * (r - 1 : ℝ))
    {σ : Matrix n n ℂ} (hσ : transpositionSum ρ * σ = (k : ℂ) • σ) (L : ℕ) (F : List Bool → ℝ)
    (h : List Bool) :
    seqOutcomeExpect (randomSwapTestMap ρ) L F σ h =
      (trace σ).re * (swapTestLaw r k hk hr).expect L F h := by
  refine seqOutcomeExpect_eq_of_trace (S := {σ | transpositionSum ρ * σ = (k : ℂ) • σ}) _
    (fun _ _ => rfl) (fun x σ hσ => mul_randomSwapTestMap hσ x) (fun x σ hσ => ?_) L F hσ h
  have hσ' : transpositionSum ρ * σ = (k : ℂ) • σ := hσ
  rw [trace_randomSwapTestMap hr hσ' x, natCast_mul_pred hr]
  have e : ((1 / 2 : ℂ) * (1 + ((boolSign x : ℝ) : ℂ) *
      (2 * (k : ℂ) / (((r : ℝ) * ((r : ℝ) - 1) : ℝ) : ℂ)))) =
      (((1 / 2 : ℝ) * (1 + boolSign x * (2 * k / ((r : ℝ) * ((r : ℝ) - 1)))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  congr 1
  cases x <;> simp [swapTestLaw, bernoulliLaw, boolSign] <;> ring

/-- The estimator `k̂ = (B/L) ∑ⱼ xⱼ` with `B = r(r-1)/2` ([AN, Eq. (14)]). -/
noncomputable def swapEstimate (r L : ℕ) (l : List Bool) : ℝ :=
  ((r : ℝ) * (r - 1) / 2) / L * AdaptiveLaw.scoreSum boolSign l

/-- **The estimator is unbiased**: its mean under the measurement statistics of `L ≥ 1` random
SWAP tests on a normalized `k`-eigenstate `σ` is `k`. -/
theorem seqOutcomeExpect_swapEstimate (hr : 2 ≤ r) {k : ℝ} (hk : 2 * |k| ≤ r * (r - 1 : ℝ))
    {σ : Matrix n n ℂ} (hσ : transpositionSum ρ * σ = (k : ℂ) • σ) (htr : (trace σ).re = 1)
    {L : ℕ} (hL : 0 < L) :
    seqOutcomeExpect (randomSwapTestMap ρ) L (swapEstimate r L) σ [] = k := by
  have hR : 0 < (r : ℝ) * (r - 1) := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [seqOutcomeExpect_randomSwapTest hr hk hσ, htr, one_mul]
  have := AdaptiveLaw.expect_mul_const (swapTestLaw r k hk hr) L
    (((r : ℝ) * (r - 1) / 2) / L) (AdaptiveLaw.scoreSum boolSign) []
  rw [show swapEstimate r L =
    (fun l => AdaptiveLaw.scoreSum boolSign l * ((r : ℝ) * (r - 1) / 2 / L)) by
      funext l; simp only [swapEstimate]; ring, this]
  unfold swapTestLaw
  rw [expect_bernoulliLaw_scoreSum]
  simp only [AdaptiveLaw.scoreSum, List.map_nil, List.sum_nil, zero_add]
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hr0 : (r : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  field_simp
  ring

/-- **[AN, Eq. (14)], Hoeffding**: on a normalized `k`-eigenstate, `L` random SWAP tests give
`Pr[|k̂ - k| ≥ ½] ≤ 2 exp(-L/(8B²))`, `B = r(r-1)/2`. -/
theorem seqOutcomeProb_swapEstimate_dev_le (hr : 2 ≤ r) {k : ℝ}
    (hk : 2 * |k| ≤ r * (r - 1 : ℝ)) {σ : Matrix n n ℂ}
    (hσ : transpositionSum ρ * σ = (k : ℂ) • σ) (htr : (trace σ).re = 1) (L : ℕ) :
    seqOutcomeProb (randomSwapTestMap ρ) L (fun l => 1 / 2 ≤ |swapEstimate r L l - k|) σ [] ≤
      2 * Real.exp (-(L / (8 * ((r : ℝ) * (r - 1) / 2) ^ 2))) := by
  set B : ℝ := (r : ℝ) * (r - 1) / 2 with hBdef
  have hB : 0 < B := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    rw [hBdef]; nlinarith
  set Q := swapTestLaw r k hk hr
  have hP : seqOutcomeProb (randomSwapTestMap ρ) L
      (fun l => 1 / 2 ≤ |swapEstimate r L l - k|) σ [] =
      Q.prob L (fun l => 1 / 2 ≤ |swapEstimate r L l - k|) [] := by
    unfold seqOutcomeProb AdaptiveLaw.prob
    rw [seqOutcomeExpect_randomSwapTest hr hk hσ, htr, one_mul]
  rw [hP]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    have := Q.prob_le_one 0 (fun l => 1 / 2 ≤ |swapEstimate r 0 l - k|) []
    simp only [Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    linarith
  set p : ℝ := (1 + 2 * k / ((r : ℝ) * (r - 1))) / 2 with hpdef
  set s : ℝ := 1 / (4 * B) with hsdef
  have hs : 0 ≤ s := by rw [hsdef]; positivity
  have hcond : ∀ h, Q.condProb (· = true) h = p := fun h => condProb_bernoulliLaw _ _ h
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hincl : ∀ l : List Bool, l.length = ([] : List Bool).length + L →
      1 / 2 ≤ |swapEstimate r L l - k| →
      ((p + s) * L ≤ AdaptiveLaw.countIn (· = true) l ∨
        (AdaptiveLaw.countIn (· = true) l : ℝ) ≤ (p - s) * L) := by
    intro l hl hdev
    simp only [List.length_nil, zero_add] at hl
    have hest : swapEstimate r L l - k =
        (2 * B / L) * ((AdaptiveLaw.countIn (· = true) l : ℝ) - p * L) := by
      rw [swapEstimate, scoreSum_boolSign, hl, hpdef]
      have h2B : (r : ℝ) * (r - 1) = 2 * B := by rw [hBdef]; ring
      rw [h2B]
      field_simp
      ring
    rw [hest, abs_mul, abs_of_pos (by positivity)] at hdev
    rcases le_abs'.mp (show L / (4 * B) ≤ |(AdaptiveLaw.countIn (· = true) l : ℝ) - p * L| by
      rw [div_le_iff₀ (by positivity)]
      have := hdev
      rw [div_mul_eq_mul_div, le_div_iff₀ hLR] at this
      nlinarith [abs_nonneg ((AdaptiveLaw.countIn (· = true) l : ℝ) - p * L)]) with h | h
    · right
      have : (p - s) * L = p * L - L / (4 * B) := by rw [hsdef]; field_simp
      linarith
    · left
      have : (p + s) * L = p * L + L / (4 * B) := by rw [hsdef]; field_simp
      linarith
  calc Q.prob L (fun l => 1 / 2 ≤ |swapEstimate r L l - k|) []
      ≤ Q.prob L (fun l => (p + s) * L ≤ AdaptiveLaw.countIn (· = true) l ∨
          (AdaptiveLaw.countIn (· = true) l : ℝ) ≤ (p - s) * L) [] := Q.prob_mono hincl
    _ ≤ Q.prob L (fun l => (p + s) * L ≤ AdaptiveLaw.countIn (· = true) l) [] +
          Q.prob L (fun l => (AdaptiveLaw.countIn (· = true) l : ℝ) ≤ (p - s) * L) [] :=
        Q.prob_or_le_add_prob L _ _ []
    _ ≤ Real.exp (-(2 * L * s ^ 2)) + Real.exp (-(2 * L * s ^ 2)) :=
        add_le_add (Q.prob_countIn_ge_le_hoeffding (fun h => (hcond h).le) hs L)
          (Q.prob_countIn_le_le_hoeffding (fun h => (hcond h).ge) hs L)
    _ = 2 * Real.exp (-(L / (8 * B ^ 2))) := by
        rw [← two_mul]
        congr 2
        rw [hsdef]
        field_simp
        ring

theorem abs_sub_ge_half_of_round_ne {x : ℝ} {z : ℤ} (h : round x ≠ z) : 1 / 2 ≤ |x - z| := by
  by_contra hlt
  push Not at hlt
  apply h
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at hlt
  constructor <;> linarith

/-- **[AN, Claim `claim:estimate`], statistics**: for a unit eigenvector `ψ` of `K` (`r ≥ 2`), the
eigenvalue is an integer `z` with `2|z| ≤ r(r-1)`, and `L` random SWAP tests followed by rounding
`k̂ = (B/L) ∑ xⱼ` misidentify it with probability at most `2 exp(-L/(8B²))`. -/
theorem seqOutcomeProb_round_swapEstimate_ne_le (hr : 2 ≤ r) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {c : ℂ} (hc : transpositionSum ρ *ᵥ ψ = c • ψ) (L : ℕ) :
    ∃ z : ℤ, c = z ∧ 2 * |z| ≤ (r : ℤ) * (r - 1) ∧
      seqOutcomeProb (randomSwapTestMap ρ) L (fun l => round (swapEstimate r L l) ≠ z)
        (vecMulVec ψ (star ψ)) [] ≤
        2 * Real.exp (-(L / (8 * ((r : ℝ) * (r - 1) / 2) ^ 2))) := by
  have hψ0 : ψ ≠ 0 := by
    rintro rfl; simp at hψ
  obtain ⟨z, rfl, hz⟩ := exists_int_of_transpositionSum_mulVec ρ hψ0 hc
  have hk : 2 * |(z : ℝ)| ≤ r * (r - 1 : ℝ) := by
    have : ((2 * |z| : ℤ) : ℝ) ≤ (((r : ℤ) * (r - 1) : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at this
    exact this
  have hσ : transpositionSum ρ * vecMulVec ψ (star ψ) = ((z : ℝ) : ℂ) • vecMulVec ψ (star ψ) := by
    rw [mul_vecMulVec, hc, smul_vecMulVec]
    push_cast; rfl
  have htr : (trace (vecMulVec ψ (star ψ))).re = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hψ, Complex.one_re]
  refine ⟨z, rfl, hz, le_trans ?_ (seqOutcomeProb_swapEstimate_dev_le hr hk hσ htr L)⟩
  unfold seqOutcomeProb
  rw [seqOutcomeExpect_randomSwapTest hr hk hσ, seqOutcomeExpect_randomSwapTest hr hk hσ]
  refine mul_le_mul_of_nonneg_left ?_ (by rw [htr]; norm_num)
  exact (swapTestLaw r _ hk hr).prob_mono fun l _ hl => abs_sub_ge_half_of_round_ne hl

/-- **Sample count** ([AN, Claim `claim:estimate`]): `L ≥ 8B² log(2/δ)` random SWAP tests
identify the eigenvalue with error probability at most `δ`. -/
theorem seqOutcomeProb_round_swapEstimate_ne_le_of_le (hr : 2 ≤ r) {ψ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {c : ℂ} (hc : transpositionSum ρ *ᵥ ψ = c • ψ) {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (2 / δ) ≤ L) :
    ∃ z : ℤ, c = z ∧
      seqOutcomeProb (randomSwapTestMap ρ) L (fun l => round (swapEstimate r L l) ≠ z)
        (vecMulVec ψ (star ψ)) [] ≤ δ := by
  obtain ⟨z, hcz, -, hP⟩ := seqOutcomeProb_round_swapEstimate_ne_le hr hψ hc L
  refine ⟨z, hcz, hP.trans ?_⟩
  have hB : 0 < 8 * ((r : ℝ) * (r - 1) / 2) ^ 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : 0 < (r : ℝ) * (r - 1) / 2 := by nlinarith
    positivity
  have h1 : Real.log (2 / δ) ≤ L / (8 * ((r : ℝ) * (r - 1) / 2) ^ 2) := by
    rw [le_div_iff₀ hB]; linarith
  calc 2 * Real.exp (-(L / (8 * ((r : ℝ) * (r - 1) / 2) ^ 2)))
      ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
        gcongr
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

end SwapTest

end NLQC.Math
