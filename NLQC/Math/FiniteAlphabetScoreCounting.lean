module

public import NLQC.Math.FiniteScoreCounting
public import NLQC.Math.MultiplicativeChernoff
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-!
# Counting score tables against a uniformly random function with a finite alphabet
-/

namespace NLQC.Math

open Finset Real MeasureTheory ProbabilityTheory

/-! ### One input -/

section Single

variable {L : Type*} [Fintype L] [Nonempty L]

/-- **Hoeffding's lemma for a uniform label**: for `a : L → [0, 1]` with mean `m`,
`Σ_ℓ e^{t (a ℓ - m)} ≤ |L| e^{t²/8}`. -/
theorem alphabetScore_sum_exp_le {a : L → ℝ} (ha0 : ∀ ℓ, 0 ≤ a ℓ) (ha1 : ∀ ℓ, a ℓ ≤ 1)
    (t : ℝ) :
    ∑ ℓ, exp (t * (a ℓ - (∑ ℓ', a ℓ') / Fintype.card L)) ≤
      Fintype.card L * exp (t ^ 2 / 8) := by
  let _ : MeasurableSpace L := ⊤
  have _ : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  -- the uniform distribution on `L`
  have hsum : ∑ _ℓ : L, ((Fintype.card L : ENNReal))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  set μ := (PMF.ofFintype (fun _ : L => ((Fintype.card L : ENNReal))⁻¹) hsum).toMeasure
  have hX : AEMeasurable a μ := (measurable_of_countable a).aemeasurable
  have hb : ∀ᵐ ω ∂μ, a ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun ω => ⟨ha0 ω, ha1 ω⟩
  have h := (hasSubgaussianMGF_of_mem_Icc hX hb).mgf_le t
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hmean : μ[a] = (∑ ℓ, a ℓ) / Fintype.card L := by
    rw [PMF.integral_eq_sum]
    simp [PMF.ofFintype_apply, Finset.mul_sum, div_eq_inv_mul]
  rw [mgf, PMF.integral_eq_sum, hmean] at h
  simp only [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Finset.mul_sum] at h
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) * t ^ 2 / 2 = t ^ 2 / 8 := by
    simp
    ring
  rw [hc, inv_mul_le_iff₀ hL] at h
  exact h

/-- **Convexity bound for a uniform label**: for `a : L → [0, 1]` with mean at most `b` and
`λ ≥ 0`, `Σ_ℓ e^{λ a ℓ} ≤ |L| e^{b (e^λ - 1)}`. -/
theorem alphabetScore_sum_exp_mul_le {a : L → ℝ} (ha0 : ∀ ℓ, 0 ≤ a ℓ) (ha1 : ∀ ℓ, a ℓ ≤ 1)
    {b lam : ℝ} (hb : (∑ ℓ, a ℓ) / Fintype.card L ≤ b) (hlam : 0 ≤ lam) :
    ∑ ℓ, exp (lam * a ℓ) ≤ Fintype.card L * exp (b * (exp lam - 1)) := by
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ ℓ, exp (lam * a ℓ) ≤ 1 + a ℓ * (exp lam - 1) := fun ℓ => by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ lam) (sub_nonneg.mpr (ha1 ℓ))
      (ha0 ℓ) (by ring : 1 - a ℓ + a ℓ = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    calc exp (lam * a ℓ) = exp (a ℓ * lam) := by rw [mul_comm]
      _ ≤ 1 - a ℓ + a ℓ * exp lam := h
      _ = 1 + a ℓ * (exp lam - 1) := by ring
  have he : 0 ≤ exp lam - 1 := by linarith [one_le_exp hlam]
  have hsum : ∑ ℓ, a ℓ ≤ Fintype.card L * b := by
    rwa [div_le_iff₀ hL, mul_comm] at hb
  calc ∑ ℓ, exp (lam * a ℓ) ≤ ∑ ℓ, (1 + a ℓ * (exp lam - 1)) := sum_le_sum fun ℓ _ => hpt ℓ
    _ = Fintype.card L + (∑ ℓ, a ℓ) * (exp lam - 1) := by
        rw [sum_add_distrib, ← sum_mul]
        simp
    _ ≤ Fintype.card L + Fintype.card L * b * (exp lam - 1) := by gcongr
    _ = Fintype.card L * (1 + b * (exp lam - 1)) := by ring
    _ ≤ Fintype.card L * exp (b * (exp lam - 1)) := by
        gcongr
        linarith [add_one_le_exp (b * (exp lam - 1))]

end Single

/-! ### One table -/

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Nonempty L]

omit [DecidableEq L] [Nonempty L] in
/-- The number of functions: `|I → L| = |L| ^ |I|`. -/
theorem alphabetScore_card_fun : Fintype.card (I → L) = Fintype.card L ^ Fintype.card I := by
  simp

omit [DecidableEq L] in
/-- **Hoeffding's inequality for one table, sum form**: at most `|L|^N e^{-2Nη²}` functions have
`N (b + η) ≤ Σᵢ a i (f i)`. -/
theorem alphabetScore_card_sum_ge_le (a : I → L → ℝ) (ha0 : ∀ i ℓ, 0 ≤ a i ℓ)
    (ha1 : ∀ i ℓ, a i ℓ ≤ 1) {b η : ℝ} (hb : ∀ i, (∑ ℓ, a i ℓ) / Fintype.card L ≤ b)
    (hη : 0 ≤ η) :
    (#{f : I → L | (Fintype.card I : ℝ) * (b + η) ≤ ∑ i, a i (f i)} : ℝ) ≤
      (Fintype.card L : ℝ) ^ Fintype.card I * exp (-(2 * Fintype.card I * η ^ 2)) := by
  set N := Fintype.card I with hN
  set m : I → ℝ := fun i => (∑ ℓ, a i ℓ) / Fintype.card L with hm
  have hpt : ∀ f : I → L, (N : ℝ) * (b + η) ≤ ∑ i, a i (f i) →
      1 ≤ exp (4 * η * ∑ i, (a i (f i) - m i)) * exp (-(4 * η * (N * η))) := by
    intro f hf
    rw [← exp_add]
    apply one_le_exp
    have hmb : ∑ i, m i ≤ N * b := by
      calc ∑ i, m i ≤ ∑ _i : I, b := sum_le_sum fun i _ => hb i
        _ = N * b := by simp [hN]
    have hdev : (N : ℝ) * η ≤ ∑ i, (a i (f i) - m i) := by
      rw [sum_sub_distrib]
      linarith
    nlinarith
  have hcard : (#{f : I → L | (N : ℝ) * (b + η) ≤ ∑ i, a i (f i)} : ℝ) ≤
      ∑ f : I → L, exp (4 * η * ∑ i, (a i (f i) - m i)) * exp (-(4 * η * (N * η))) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun f _ => ?_
    split_ifs with h
    · simpa using hpt f h
    · positivity
  have hmgf : ∑ f : I → L, exp (4 * η * ∑ i, (a i (f i) - m i)) =
      ∏ i, ∑ ℓ, exp (4 * η * (a i ℓ - m i)) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum, exp_sum]
  have hfac : ∀ i, ∑ ℓ, exp (4 * η * (a i ℓ - m i)) ≤
      Fintype.card L * exp ((4 * η) ^ 2 / 8) :=
    fun i => alphabetScore_sum_exp_le (ha0 i) (ha1 i) (4 * η)
  have hprod : ∏ i, ∑ ℓ, exp (4 * η * (a i ℓ - m i)) ≤
      ∏ _i : I, (Fintype.card L : ℝ) * exp ((4 * η) ^ 2 / 8) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hfac i
  rw [prod_const, card_univ, mul_pow, ← exp_nat_mul] at hprod
  calc (#{f : I → L | (N : ℝ) * (b + η) ≤ ∑ i, a i (f i)} : ℝ)
      ≤ ∑ f : I → L, exp (4 * η * ∑ i, (a i (f i) - m i)) * exp (-(4 * η * (N * η))) := hcard
    _ = (∏ i, ∑ ℓ, exp (4 * η * (a i ℓ - m i))) * exp (-(4 * η * (N * η))) := by
        rw [← sum_mul, hmgf]
    _ ≤ ((Fintype.card L : ℝ) ^ N * exp (N * ((4 * η) ^ 2 / 8))) *
          exp (-(4 * η * (N * η))) := by gcongr
    _ = (Fintype.card L : ℝ) ^ N * exp (-(2 * N * η ^ 2)) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

omit [DecidableEq L] in
/-- **The multiplicative (MGF) bound for one table, sum form**: for `λ ≥ 0`, at most
`|L|^N e^{-N(λ s - b(e^λ - 1))}` functions have `N s ≤ Σᵢ a i (f i)`. -/
theorem alphabetScore_card_sum_ge_le_mgf (a : I → L → ℝ) (ha0 : ∀ i ℓ, 0 ≤ a i ℓ)
    (ha1 : ∀ i ℓ, a i ℓ ≤ 1) {b s lam : ℝ} (hb : ∀ i, (∑ ℓ, a i ℓ) / Fintype.card L ≤ b)
    (hlam : 0 ≤ lam) :
    (#{f : I → L | (Fintype.card I : ℝ) * s ≤ ∑ i, a i (f i)} : ℝ) ≤
      (Fintype.card L : ℝ) ^ Fintype.card I *
        exp (-(Fintype.card I * (lam * s - b * (exp lam - 1)))) := by
  set N := Fintype.card I with hN
  have hcard : (#{f : I → L | (N : ℝ) * s ≤ ∑ i, a i (f i)} : ℝ) ≤
      ∑ f : I → L, exp (lam * ∑ i, a i (f i)) * exp (-(lam * (N * s))) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun f _ => ?_
    split_ifs with h
    · rw [← exp_add, Nat.cast_one]
      apply one_le_exp
      nlinarith
    · positivity
  have hmgf : ∑ f : I → L, exp (lam * ∑ i, a i (f i)) = ∏ i, ∑ ℓ, exp (lam * a i ℓ) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum, exp_sum]
  have hprod : ∏ i, ∑ ℓ, exp (lam * a i ℓ) ≤
      ∏ _i : I, (Fintype.card L : ℝ) * exp (b * (exp lam - 1)) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
      alphabetScore_sum_exp_mul_le (ha0 i) (ha1 i) (hb i) hlam
  rw [prod_const, card_univ, mul_pow, ← exp_nat_mul] at hprod
  calc (#{f : I → L | (N : ℝ) * s ≤ ∑ i, a i (f i)} : ℝ)
      ≤ ∑ f : I → L, exp (lam * ∑ i, a i (f i)) * exp (-(lam * (N * s))) := hcard
    _ = (∏ i, ∑ ℓ, exp (lam * a i ℓ)) * exp (-(lam * (N * s))) := by rw [← sum_mul, hmgf]
    _ ≤ ((Fintype.card L : ℝ) ^ N * exp (N * (b * (exp lam - 1)))) * exp (-(lam * (N * s))) := by
        gcongr
    _ = (Fintype.card L : ℝ) ^ N * exp (-(N * (lam * s - b * (exp lam - 1)))) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

omit [DecidableEq L] [Nonempty L] in
/-- An average threshold is a sum threshold when `N > 0`, and both bounds are at least the
number of functions when `N = 0`. -/
theorem alphabetScore_card_avg_ge_le_of_sum {a : I → L → ℝ} {s B : ℝ}
    (hsum : (#{f : I → L | (Fintype.card I : ℝ) * s ≤ ∑ i, a i (f i)} : ℝ) ≤ B)
    (h0 : Fintype.card I = 0 → 1 ≤ B) :
    (#{f : I → L | s ≤ (∑ i, a i (f i)) / Fintype.card I} : ℝ) ≤ B := by
  rcases (Fintype.card I).eq_zero_or_pos with h | hpos
  · calc (#{f : I → L | s ≤ (∑ i, a i (f i)) / Fintype.card I} : ℝ)
        ≤ Fintype.card (I → L) := by exact_mod_cast card_le_univ _
      _ = 1 := by rw [alphabetScore_card_fun, h]; simp
      _ ≤ B := h0 h
  · have hNpos : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
    refine le_trans ?_ hsum
    refine Nat.cast_le.mpr (card_le_card fun f hf => ?_)
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    rw [le_div_iff₀ hNpos] at hf
    linarith

/-! ### Families of tables -/

section Family

variable {κ : Type*}

omit [Nonempty L] in
/-- Union bound for bad-function counts. -/
theorem alphabetScore_card_exists_le (C : Finset κ) (P : κ → (I → L) → Prop)
    [∀ c, DecidablePred (P c)] {B : ℝ} (hB : ∀ c ∈ C, (#{f : I → L | P c f} : ℝ) ≤ B) :
    (#{f : I → L | ∃ c ∈ C, P c f} : ℝ) ≤ #C * B := by
  have hsub : ({f : I → L | ∃ c ∈ C, P c f} : Finset (I → L)) ⊆
      C.biUnion fun c => {f : I → L | P c f} := by
    intro f hf
    simpa using hf
  calc (#{f : I → L | ∃ c ∈ C, P c f} : ℝ) ≤ #(C.biUnion fun c => {f : I → L | P c f}) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ C, (#{f : I → L | P c f} : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c ∈ C, B := sum_le_sum hB
    _ = #C * B := by rw [sum_const, nsmul_eq_mul]

omit [DecidableEq L] in
/-- From a bad-function count to a clipped probability. -/
theorem alphabetScore_prob_le_min_of_card_le {P : (I → L) → Prop} [DecidablePred P] {B : ℝ}
    (h : (#{f : I → L | P f} : ℝ) ≤ (Fintype.card L : ℝ) ^ Fintype.card I * B) :
    (#{f : I → L | P f} : ℝ) / Fintype.card (I → L) ≤ min 1 B := by
  have hpos : (0 : ℝ) < Fintype.card (I → L) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, alphabetScore_card_fun]
  push_cast
  rw [min_mul_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · rw [one_mul]
    have := card_le_univ ({f : I → L | P f} : Finset (I → L))
    rw [alphabetScore_card_fun] at this
    exact_mod_cast this
  · linarith

/-- **Additive bound for a finite family of tables (finite alphabet).** For a uniformly random
`f : I → L`, tables with values in `[0, 1]` and per-input label means at most `b`, and `η ≥ 0`:
`Pr_f[∃ c ∈ C, (Σᵢ a_c i (f i)) / N ≥ b + η] ≤ min 1 (|C| e^{-2Nη²})`. -/
theorem alphabetScore_prob_exists_avg_ge_le (C : Finset κ) (a : κ → I → L → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i ℓ, 0 ≤ a c i ℓ) (ha1 : ∀ c ∈ C, ∀ i ℓ, a c i ℓ ≤ 1) {b η : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (∑ ℓ, a c i ℓ) / Fintype.card L ≤ b) (hη : 0 ≤ η) :
    (#{f : I → L | ∃ c ∈ C, b + η ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) /
        Fintype.card (I → L) ≤
      min 1 (#C * exp (-(2 * Fintype.card I * η ^ 2))) := by
  refine alphabetScore_prob_le_min_of_card_le ?_
  refine (alphabetScore_card_exists_le C _ fun c hc => alphabetScore_card_avg_ge_le_of_sum
    (alphabetScore_card_sum_ge_le (a c) (ha0 c hc) (ha1 c hc) (hb c hc) hη) fun h0 => ?_).trans
    (le_of_eq (by ring))
  rw [h0]
  simp

/-- **Multiplicative bound for a finite family of tables.** For every `λ ≥ 0` and threshold `s`,
`Pr_f[∃ c ∈ C, (Σᵢ a_c i (f i)) / N ≥ s] ≤ min 1 (|C| e^{-N(λ s - b(e^λ - 1))})`. -/
theorem alphabetScore_prob_exists_avg_ge_le_mgf (C : Finset κ) (a : κ → I → L → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i ℓ, 0 ≤ a c i ℓ) (ha1 : ∀ c ∈ C, ∀ i ℓ, a c i ℓ ≤ 1) {b s lam : ℝ}
    (hb : ∀ c ∈ C, ∀ i, (∑ ℓ, a c i ℓ) / Fintype.card L ≤ b) (hlam : 0 ≤ lam) :
    (#{f : I → L | ∃ c ∈ C, s ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) /
        Fintype.card (I → L) ≤
      min 1 (#C * exp (-(Fintype.card I * (lam * s - b * (exp lam - 1))))) := by
  refine alphabetScore_prob_le_min_of_card_le ?_
  refine (alphabetScore_card_exists_le C _ fun c hc => alphabetScore_card_avg_ge_le_of_sum
    (alphabetScore_card_sum_ge_le_mgf (a c) (ha0 c hc) (ha1 c hc) (hb c hc) hlam)
      fun h0 => ?_).trans (le_of_eq (by ring))
  rw [h0]
  simp

/-- **Relative-entropy form** (`λ = log(s/b)`, `0 < b ≤ s`):
`Pr_f[∃ c ∈ C, avg ≥ s] ≤ min 1 (|C| e^{-N(s log(s/b) - s + b)})`. -/
theorem alphabetScore_prob_exists_avg_ge_le_rel (C : Finset κ) (a : κ → I → L → ℝ)
    (ha0 : ∀ c ∈ C, ∀ i ℓ, 0 ≤ a c i ℓ) (ha1 : ∀ c ∈ C, ∀ i ℓ, a c i ℓ ≤ 1) {b s : ℝ}
    (hb0 : 0 < b) (hbs : b ≤ s) (hb : ∀ c ∈ C, ∀ i, (∑ ℓ, a c i ℓ) / Fintype.card L ≤ b) :
    (#{f : I → L | ∃ c ∈ C, s ≤ (∑ i, a c i (f i)) / Fintype.card I} : ℝ) /
        Fintype.card (I → L) ≤
      min 1 (#C * exp (-(Fintype.card I * (s * log (s / b) - s + b)))) := by
  have hs0 : 0 < s := hb0.trans_le hbs
  have hlam : 0 ≤ log (s / b) := log_nonneg ((one_le_div hb0).mpr hbs)
  have h := alphabetScore_prob_exists_avg_ge_le_mgf C a ha0 ha1 hb hlam (s := s)
  rwa [exp_log (div_pos hs0 hb0), show log (s / b) * s - b * (s / b - 1) = s * log (s / b) - s + b
    by field_simp; ring] at h

end Family

/-! ### Multiplicative Chernoff bound with per-input means -/

section PerInput

omit [DecidableEq L] in
/-- **The MGF bound for one table with per-input means**: if `Σᵢ (Σ_ℓ a i ℓ)/|L| ≤ μ` and
`θ ≥ 0`, at most `|L|^N e^{-(θ s - (e^θ - 1) μ)}` functions have `s ≤ Σᵢ a i (f i)`. -/
theorem alphabetScore_card_sum_ge_le_mgf_sum (a : I → L → ℝ) (ha0 : ∀ i ℓ, 0 ≤ a i ℓ)
    (ha1 : ∀ i ℓ, a i ℓ ≤ 1) {μ θ : ℝ} (hμ : ∑ i, (∑ ℓ, a i ℓ) / Fintype.card L ≤ μ)
    (hθ : 0 ≤ θ) (s : ℝ) :
    (#{f : I → L | s ≤ ∑ i, a i (f i)} : ℝ) ≤
      (Fintype.card L : ℝ) ^ Fintype.card I * exp (-(θ * s - (exp θ - 1) * μ)) := by
  set N := Fintype.card I with hN
  have he : 0 ≤ exp θ - 1 := by linarith [one_le_exp hθ]
  have hcard : (#{f : I → L | s ≤ ∑ i, a i (f i)} : ℝ) ≤
      ∑ f : I → L, exp (θ * ∑ i, a i (f i)) * exp (-(θ * s)) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun f _ => ?_
    split_ifs with h
    · rw [← exp_add, Nat.cast_one]
      apply one_le_exp
      nlinarith
    · positivity
  have hmgf : ∑ f : I → L, exp (θ * ∑ i, a i (f i)) = ∏ i, ∑ ℓ, exp (θ * a i ℓ) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [mul_sum, exp_sum]
  have hprod : ∏ i, ∑ ℓ, exp (θ * a i ℓ) ≤
      ∏ i, (Fintype.card L : ℝ) * exp ((∑ ℓ, a i ℓ) / Fintype.card L * (exp θ - 1)) :=
    Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
      alphabetScore_sum_exp_mul_le (ha0 i) (ha1 i) le_rfl hθ
  rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, ← sum_mul] at hprod
  calc (#{f : I → L | s ≤ ∑ i, a i (f i)} : ℝ)
      ≤ ∑ f : I → L, exp (θ * ∑ i, a i (f i)) * exp (-(θ * s)) := hcard
    _ = (∏ i, ∑ ℓ, exp (θ * a i ℓ)) * exp (-(θ * s)) := by rw [← sum_mul, hmgf]
    _ ≤ ((Fintype.card L : ℝ) ^ N *
          exp ((∑ i, (∑ ℓ, a i ℓ) / Fintype.card L) * (exp θ - 1))) * exp (-(θ * s)) := by
        gcongr
    _ ≤ ((Fintype.card L : ℝ) ^ N * exp (μ * (exp θ - 1))) * exp (-(θ * s)) := by
        gcongr
    _ = (Fintype.card L : ℝ) ^ N * exp (-(θ * s - (exp θ - 1) * μ)) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

omit [DecidableEq L] in
/-- **Multiplicative Chernoff bound for a uniformly random function** (one table, per-input
means): if `Σᵢ (Σ_ℓ a i ℓ)/|L| ≤ μ` and `δ ≥ 0`, then
`Pr_f[Σᵢ a i (f i) ≥ (1 + δ) μ] ≤ e^{-δ²μ/(2+δ)}`. -/
theorem alphabetScore_prob_sum_ge_le_mul (a : I → L → ℝ) (ha0 : ∀ i ℓ, 0 ≤ a i ℓ)
    (ha1 : ∀ i ℓ, a i ℓ ≤ 1) {μ δ : ℝ} (hμ : ∑ i, (∑ ℓ, a i ℓ) / Fintype.card L ≤ μ)
    (hδ : 0 ≤ δ) :
    (#{f : I → L | (1 + δ) * μ ≤ ∑ i, a i (f i)} : ℝ) / Fintype.card (I → L) ≤
      exp (-(δ ^ 2 * μ / (2 + δ))) := by
  have hμ0 : 0 ≤ μ := le_trans (sum_nonneg fun i _ => div_nonneg (sum_nonneg fun ℓ _ => ha0 i ℓ)
    (Nat.cast_nonneg _)) hμ
  have h1δ : 0 < 1 + δ := by linarith
  have h := alphabetScore_card_sum_ge_le_mgf_sum a ha0 ha1 hμ
    (log_nonneg (by linarith : (1 : ℝ) ≤ 1 + δ)) ((1 + δ) * μ)
  rw [exp_log h1δ] at h
  have hpos : (0 : ℝ) < Fintype.card (I → L) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, alphabetScore_card_fun]
  push_cast
  refine h.trans ?_
  rw [mul_comm]
  gcongr
  have := mul_le_mul_of_nonneg_left (sq_div_two_add_le_bennett hδ) hμ0
  have e : δ ^ 2 * μ / (2 + δ) = μ * (δ ^ 2 / (2 + δ)) := by ring
  nlinarith

omit [DecidableEq L] in
/-- **The doubling form** (Escolà-Farràs–Škorić–Speelman `lem:chernoff` for a uniformly random
function): if `Σᵢ (Σ_ℓ a i ℓ)/|L| ≤ μ`, then `Pr_f[Σᵢ a i (f i) > 2μ] ≤ e^{-μ/3}`. -/
theorem alphabetScore_prob_sum_gt_two_mul_le (a : I → L → ℝ) (ha0 : ∀ i ℓ, 0 ≤ a i ℓ)
    (ha1 : ∀ i ℓ, a i ℓ ≤ 1) {μ : ℝ} (hμ : ∑ i, (∑ ℓ, a i ℓ) / Fintype.card L ≤ μ) :
    (#{f : I → L | 2 * μ < ∑ i, a i (f i)} : ℝ) / Fintype.card (I → L) ≤ exp (-(μ / 3)) := by
  have h := alphabetScore_prob_sum_ge_le_mul a ha0 ha1 hμ zero_le_one
  norm_num at h
  refine le_trans ?_ h
  rw [alphabetScore_card_fun]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun f hf => by
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact hf.le

end PerInput

end NLQC.Math
