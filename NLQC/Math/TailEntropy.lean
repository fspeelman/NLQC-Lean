module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Entropy from Schmidt-tail bounds

`sum_negMulLog_ge_of_tails`: if every `ℓ` entries of a probability vector `μ`
carry mass at most `ℓ/s + a`, then for every `K`,
`H(μ) ≥ log 2 · (K (1 − a) − 2^{K+1}/s)` (natural logarithms).
`logb_ge_of_tails`: with `2^K ≤ s`, the entropy in bits is at least
`K (1 − a) − 2`.

The proof is a dyadic layer-cake bound: `log₂(1/x) ≥ #{k ≤ K : x ≤ 2^{-k}}`, and
the entries above `2^{-k}` are at most `2^k` in number, so they carry mass at
most `2^k/s + a`. `sum_negMulLog_ge_of_levels` keeps a separate mass bound `b_k`
for each level; it is linear in these bounds, so it averages over ensembles
(the multiscale cyclic bound). This replaces the sharp Fannes-type continuity bound `log s − h₂(b) − b log(s − 1)`
by an elementary bound losing only an additive constant.
-/

namespace NLQC.Math

open Real

/-- `log(1/x)` dominates `log 2` times the number of dyadic levels below `x`. -/
theorem sum_levels_le_neg_log {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (if x ≤ ((2 : ℝ) ^ (k + 1))⁻¹ then Real.log 2 else 0) ≤
      -Real.log x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  induction K with
  | zero => simpa using Real.log_nonpos hx0.le hx1
  | succ K ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · have hsum : ∑ k ∈ Finset.range K,
          (if x ≤ ((2 : ℝ) ^ (k + 1))⁻¹ then Real.log 2 else 0) ≤ K * Real.log 2 := by
        calc _ ≤ ∑ _k ∈ Finset.range K, Real.log 2 :=
              Finset.sum_le_sum fun k _ => by split_ifs <;> linarith
          _ = K * Real.log 2 := by simp
      have hlog : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ -Real.log x := by
        have h1 := Real.log_le_log hx0 h
        rw [Real.log_inv, Real.log_pow] at h1
        push_cast at h1 ⊢
        linarith
      push_cast at hlog
      linarith
    · simpa using ih

/-- The per-entry layer-cake bound. -/
theorem mul_sum_levels_le_negMulLog {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (K : ℕ) :
    x * ∑ k ∈ Finset.range K, (if x ≤ ((2 : ℝ) ^ (k + 1))⁻¹ then Real.log 2 else 0) ≤
      negMulLog x := by
  rcases hx0.eq_or_lt with rfl | hpos
  · simp
  · rw [negMulLog, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (sum_levels_le_neg_log hpos hx1 K) hx0

/-- **Entropy from tails.** If every `ℓ` entries of the probability vector `μ`
carry mass at most `ℓ/s + a`, then `H(μ) ≥ log 2 · (K (1 − a) − 2^{K+1}/s)`. -/
theorem sum_negMulLog_ge_of_tails {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) {s a : ℝ} (hs : 0 < s)
    (htail : ∀ T : Finset ι, ∑ i ∈ T, μ i ≤ T.card / s + a) (K : ℕ) :
    Real.log 2 * (K * (1 - a) - 2 ^ (K + 1) / s) ≤ ∑ i, negMulLog (μ i) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle1 : ∀ i, μ i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  -- the mass below level `k`
  have hlevel : ∀ k : ℕ, 1 - a - 2 ^ (k + 1) / s ≤
      ∑ i ∈ Finset.univ.filter (fun i => μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹), μ i := by
    intro k
    set T := Finset.univ.filter (fun i => ¬ μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹)
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹) μ
    rw [h1] at hsplit
    have hcard : (T.card : ℝ) ≤ 2 ^ (k + 1) := by
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
      have h2 : (T.card : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
        calc (T.card : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ = ∑ _i ∈ T, ((2 : ℝ) ^ (k + 1))⁻¹ := by
              simp
          _ ≤ ∑ i ∈ T, μ i := Finset.sum_le_sum fun i hi => by
              simp only [T, Finset.mem_filter] at hi; linarith [hi.2]
          _ ≤ ∑ i, μ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => h0 i
          _ = 1 := h1
      have h3 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rwa [mul_inv_le_iff₀ h3, one_mul] at h2
    have hT := htail T
    have : (T.card : ℝ) / s ≤ 2 ^ (k + 1) / s := div_le_div_of_nonneg_right hcard hs.le
    linarith
  -- sum over the entries and swap
  calc Real.log 2 * (K * (1 - a) - 2 ^ (K + 1) / s)
      ≤ Real.log 2 * ∑ k ∈ Finset.range K, (1 - a - 2 ^ (k + 1) / s) := by
        apply mul_le_mul_of_nonneg_left _ hl2.le
        have hgeom : ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) ≤ 2 ^ (K + 1) := by
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, pow_succ _ (K + 1)]
            nlinarith [pow_pos (two_pos (α := ℝ)) (K + 1)]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have he : ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) / s =
            (∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1)) / s := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        have := div_le_div_of_nonneg_right hgeom hs.le
        linarith
    _ ≤ Real.log 2 * ∑ k ∈ Finset.range K,
          ∑ i ∈ Finset.univ.filter (fun i => μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹), μ i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hlevel k) hl2.le
    _ = ∑ i, μ i * ∑ k ∈ Finset.range K,
          (if μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹ then Real.log 2 else 0) := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ i, negMulLog (μ i) :=
        Finset.sum_le_sum fun i _ => mul_sum_levels_le_negMulLog (h0 i) (hle1 i) K

/-- In bits, with `2^K ≤ s`: `H(μ) ≥ K (1 − a) − 2`. -/
theorem ge_of_tails_bits {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) {s a : ℝ}
    (htail : ∀ T : Finset ι, ∑ i ∈ T, μ i ≤ T.card / s + a) {K : ℕ}
    (hK : (2 : ℝ) ^ K ≤ s) :
    K * (1 - a) - 2 ≤ (∑ i, negMulLog (μ i)) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hK
  have h := sum_negMulLog_ge_of_tails h0 h1 hs htail K
  have h2 : (2 : ℝ) ^ (K + 1) / s ≤ 2 := by
    rw [div_le_iff₀ hs, pow_succ]; linarith
  rw [le_div_iff₀ hl2]
  nlinarith

/-- **Entropy from level-wise mass bounds.** If every `2^{k+1}` entries of the
probability vector `μ` carry mass at most `b k`, then
`H(μ) ≥ log 2 · ∑_{k<K} (1 − b k)`. -/
theorem sum_negMulLog_ge_of_levels {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) (b : ℕ → ℝ)
    (hb : ∀ k (T : Finset ι), T.card ≤ 2 ^ (k + 1) → ∑ i ∈ T, μ i ≤ b k) (K : ℕ) :
    Real.log 2 * ∑ k ∈ Finset.range K, (1 - b k) ≤ ∑ i, negMulLog (μ i) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle1 : ∀ i, μ i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hlevel : ∀ k : ℕ, 1 - b k ≤
      ∑ i ∈ Finset.univ.filter (fun i => μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹), μ i := by
    intro k
    set T := Finset.univ.filter (fun i => ¬ μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹)
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹) μ
    rw [h1] at hsplit
    have hcard : (T.card : ℝ) ≤ 2 ^ (k + 1) := by
      have h2 : (T.card : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
        calc (T.card : ℝ) * ((2 : ℝ) ^ (k + 1))⁻¹ = ∑ _i ∈ T, ((2 : ℝ) ^ (k + 1))⁻¹ := by
              simp
          _ ≤ ∑ i ∈ T, μ i := Finset.sum_le_sum fun i hi => by
              simp only [T, Finset.mem_filter] at hi; linarith [hi.2]
          _ ≤ ∑ i, μ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => h0 i
          _ = 1 := h1
      have h3 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rwa [mul_inv_le_iff₀ h3, one_mul] at h2
    have hT := hb k T (by exact_mod_cast hcard)
    linarith
  calc Real.log 2 * ∑ k ∈ Finset.range K, (1 - b k)
      ≤ Real.log 2 * ∑ k ∈ Finset.range K,
          ∑ i ∈ Finset.univ.filter (fun i => μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹), μ i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hlevel k) hl2.le
    _ = ∑ i, μ i * ∑ k ∈ Finset.range K,
          (if μ i ≤ ((2 : ℝ) ^ (k + 1))⁻¹ then Real.log 2 else 0) := by
        simp only [Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ i, negMulLog (μ i) :=
        Finset.sum_le_sum fun i _ => mul_sum_levels_le_negMulLog (h0 i) (hle1 i) K

/-- `∑_{d<2M} 2^{-⌊d/2⌋} = 4 − 4 · 2^{-M}`. -/
theorem sum_range_two_mul_half_pow (M : ℕ) :
    ∑ d ∈ Finset.range (2 * M), ((1 : ℝ) / 2) ^ (d / 2) = 4 - 4 * ((1 : ℝ) / 2) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (2 * M + 1) / 2 = M by omega, show 2 * M / 2 = M by omega, pow_succ]
    ring

/-- `∑_{d<N} 2^{-⌊d/2⌋} ≤ 4`. -/
theorem sum_range_half_pow_div_two_le (N : ℕ) :
    ∑ d ∈ Finset.range N, ((1 : ℝ) / 2) ^ (d / 2) ≤ 4 := by
  calc ∑ d ∈ Finset.range N, ((1 : ℝ) / 2) ^ (d / 2)
      ≤ ∑ d ∈ Finset.range (2 * N), ((1 : ℝ) / 2) ^ (d / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          fun _ _ _ => by positivity
    _ = 4 - 4 * ((1 : ℝ) / 2) ^ N := sum_range_two_mul_half_pow N
    _ ≤ 4 := by have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
                linarith

/-- **Chord bound for `−x log x`.** For `1/s < p` and `0 ≤ x ≤ p`,
`x log s − K (x − 1/s)₊ ≤ −x log x` with `K = p log(sp)/(p − 1/s)`: below `1/s`
this is `x ≤ 1/s`, above it the chord of the concave `negMulLog` on `[1/s, p]`. -/
theorem negMulLog_ge_chord {s p x : ℝ} (hs : 0 < s) (hp : 1 / s < p) (hx0 : 0 ≤ x)
    (hxp : x ≤ p) :
    x * Real.log s - p * Real.log (s * p) / (p - 1 / s) * max (x - 1 / s) 0 ≤ negMulLog x := by
  have hd : 0 < p - 1 / s := by linarith
  rcases le_or_gt x (1 / s) with hx | hx
  · rw [max_eq_right (by linarith), mul_zero, sub_zero]
    rcases hx0.eq_or_lt with rfl | hpos
    · simp
    · rw [negMulLog, neg_mul, ← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hpos.le
      have : Real.log x ≤ Real.log (1 / s) := Real.log_le_log hpos hx
      rw [one_div, Real.log_inv] at this
      linarith
  · rw [max_eq_left (by linarith)]
    set θ := (p - x) / (p - 1 / s)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have hθ1 : 0 ≤ 1 - θ := by
      rw [sub_nonneg, div_le_one hd]; linarith
    have hθm : θ * (p - 1 / s) = p - x := div_mul_cancel₀ _ hd.ne'
    have hxθ : θ * (1 / s) + (1 - θ) * p = x := by linear_combination (-1 : ℝ) * hθm
    have hc := concaveOn_negMulLog.2 (x := 1 / s) (y := p) (by simp [hs.le])
      (Set.mem_Ici.mpr (by linarith [one_div_pos.mpr hs])) hθ0 hθ1 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hxθ] at hc
    have h1 : negMulLog (1 / s) = 1 / s * Real.log s := by
      rw [negMulLog, one_div, Real.log_inv]; ring
    have h2 : negMulLog p = -(p * Real.log p) := by rw [negMulLog]; ring
    have hsp : Real.log (s * p) = Real.log s + Real.log p :=
      Real.log_mul hs.ne' (by linarith [one_div_pos.mpr hs])
    have hk : (x - 1 / s) / (p - 1 / s) = 1 - θ := by
      rw [div_eq_iff hd.ne']; linear_combination hθm
    rw [h1, h2] at hc
    have e : x * Real.log s - p * Real.log (s * p) / (p - 1 / s) * (x - 1 / s) =
        x * Real.log s - p * Real.log (s * p) * (1 - θ) := by
      rw [div_mul_eq_mul_div, mul_div_assoc, hk]
    have e2 : x * Real.log s = θ * (1 / s) * Real.log s + (1 - θ) * p * Real.log s := by
      rw [← hxθ]; ring
    rw [e, hsp]
    nlinarith [hc, e2]

/-- The mass above `1/s` is at most `b` when every `ℓ` entries carry at most
`ℓ/s + b`. -/
theorem sum_max_sub_le_of_tails {ι : Type*} [Fintype ι] {μ : ι → ℝ} {s b : ℝ}
    (htail : ∀ T : Finset ι, ∑ i ∈ T, μ i ≤ T.card / s + b) :
    ∑ i, max (μ i - 1 / s) 0 ≤ b := by
  classical
  set T := Finset.univ.filter (fun i => 1 / s < μ i)
  have h : ∑ i, max (μ i - 1 / s) 0 = ∑ i ∈ T, (μ i - 1 / s) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith [not_lt.mp hi])
  rw [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have := htail T
  have e : (T.card : ℝ) / s = T.card * (1 / s) := by ring
  linarith

/-- **Entropy from the excess above `1/s`** (natural logarithms): if all entries
are at most `p > 1/s` and the mass above `1/s` is at most `b`, then
`H(μ) ≥ log s − b p log(sp)/(p − 1/s)`. -/
theorem sum_negMulLog_ge_of_excess {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) {s p b : ℝ} (hs : 0 < s) (hp : 1 / s < p)
    (hle : ∀ i, μ i ≤ p) (hb : ∑ i, max (μ i - 1 / s) 0 ≤ b) :
    Real.log s - p * Real.log (s * p) / (p - 1 / s) * b ≤ ∑ i, negMulLog (μ i) := by
  have hK : 0 ≤ p * Real.log (s * p) / (p - 1 / s) := by
    have hsp : 1 ≤ s * p := by
      have := mul_lt_mul_of_pos_left hp hs
      rw [mul_one_div_cancel hs.ne'] at this; linarith
    exact div_nonneg (mul_nonneg (by linarith [one_div_pos.mpr hs]) (Real.log_nonneg hsp))
      (by linarith)
  calc Real.log s - p * Real.log (s * p) / (p - 1 / s) * b
      ≤ Real.log s - p * Real.log (s * p) / (p - 1 / s) * ∑ i, max (μ i - 1 / s) 0 := by
        nlinarith
    _ = ∑ i, (μ i * Real.log s -
          p * Real.log (s * p) / (p - 1 / s) * max (μ i - 1 / s) 0) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul, Finset.mul_sum]
    _ ≤ ∑ i, negMulLog (μ i) :=
        Finset.sum_le_sum fun i _ => negMulLog_ge_chord hs hp (h0 i) (hle i)

/-- **Sharp tail entropy bound** (natural logarithms): if every `ℓ` entries of
the probability vector `μ` carry at most `ℓ/s + b`, `s ≥ 1`, `b ≥ 0`, then
`H(μ) ≥ log s − (1/s + b) log(1 + s b)`. At `b = 0` this is `log s`. -/
theorem sum_negMulLog_ge_sharp {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) {s b : ℝ} (hs : 1 ≤ s) (hb : 0 ≤ b)
    (htail : ∀ T : Finset ι, ∑ i ∈ T, μ i ≤ T.card / s + b) :
    Real.log s - (1 / s + b) * Real.log (1 + s * b) ≤ ∑ i, negMulLog (μ i) := by
  classical
  have hs0 : 0 < s := by linarith
  have hle : ∀ i, μ i ≤ 1 / s + b := fun i => by simpa using htail {i}
  have hexc := sum_max_sub_le_of_tails htail
  rcases hb.eq_or_lt with rfl | hbpos
  · simp only [add_zero, mul_zero, Real.log_one, mul_zero, sub_zero]
    calc Real.log s = ∑ i, μ i * Real.log s := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ i, negMulLog (μ i) := Finset.sum_le_sum fun i _ => by
          have := negMulLog_ge_chord (p := 1 / s + 1) hs0 (by linarith) (h0 i)
            (by linarith [hle i])
          rwa [max_eq_right (by linarith [hle i]), mul_zero, sub_zero] at this
  · have h := sum_negMulLog_ge_of_excess h0 h1 hs0 (p := 1 / s + b) (by linarith) hle hexc
    have e : (1 / s + b) * Real.log (s * (1 / s + b)) / (1 / s + b - 1 / s) * b =
        (1 / s + b) * Real.log (1 + s * b) := by
      rw [show s * (1 / s + b) = 1 + s * b by field_simp, add_sub_cancel_left]
      field_simp
    linarith

/-- **Linear tail entropy bound** (natural logarithms): with `s > 1`,
`H(μ) ≥ log s · (1 − s b/(s − 1))`. Linear in `b`, so it averages over
ensembles. -/
theorem sum_negMulLog_ge_linear {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1) {s b : ℝ} (hs : 1 < s)
    (hb : ∑ i, max (μ i - 1 / s) 0 ≤ b) :
    Real.log s * (1 - s * b / (s - 1)) ≤ ∑ i, negMulLog (μ i) := by
  have hs0 : 0 < s := by linarith
  have hle : ∀ i, μ i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have h := sum_negMulLog_ge_of_excess h0 h1 hs0 (p := 1)
    (by rw [div_lt_one hs0]; exact hs) hle hb
  have e : 1 * Real.log (s * 1) / (1 - 1 / s) * b = Real.log s * (s * b / (s - 1)) := by
    have : s - 1 ≠ 0 := by linarith
    rw [mul_one, one_mul]; field_simp
  rw [e] at h
  linarith [show Real.log s * (1 - s * b / (s - 1)) =
    Real.log s - Real.log s * (s * b / (s - 1)) by ring]

end NLQC.Math
