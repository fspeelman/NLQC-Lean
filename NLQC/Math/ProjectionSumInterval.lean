module

public import NLQC.Math.ProjectionSumNaimark
public import NLQC.Math.SpectralTetrisSharp
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# The rational interval of scalar projection sums, elementarily
-/

namespace NLQC.Math

/-- `α` is the scalar `KL/M` of an equal-rank certificate `EqualRankProjections K L M`,
`0 < M`. -/
def IsEqualRankScalar (K : ℕ) (α : ℝ) : Prop :=
  ∃ L M : ℕ, 0 < M ∧ (K * L : ℝ) / M = α ∧ Nonempty (EqualRankProjections K L M)

namespace IsEqualRankScalar

variable {K : ℕ} {α : ℝ}

theorem isScalarProjectionSum (h : IsEqualRankScalar K α) : IsScalarProjectionSum K α := by
  obtain ⟨L, M, hM, rfl, ⟨C⟩⟩ := h
  exact IsScalarProjectionSum.of_equalRankProjections C hM

/-- Complement: `α ↦ K - α`. -/
theorem complScalar (hK : 0 < K) (h : IsEqualRankScalar K α) (hα : α ≤ K) :
    IsEqualRankScalar K (K - α) := by
  obtain ⟨L, M, hM, rfl, ⟨C⟩⟩ := h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hLM : L ≤ M := by
    rw [div_le_iff₀ hM'] at hα
    have : (L : ℝ) ≤ M := le_of_mul_le_mul_left (by linarith) hK'
    exact_mod_cast this
  refine ⟨M - L, M, hM, ?_, ⟨C.complRank hLM⟩⟩
  rw [Nat.cast_sub hLM]
  field_simp

/-- Naimark dual: `α ↦ α/(α - 1)` for `α > 1`. -/
theorem naimarkScalar (h : IsEqualRankScalar K α) (hα : 1 < α) :
    IsEqualRankScalar K (α / (α - 1)) := by
  obtain ⟨L, M, hM, rfl, ⟨C⟩⟩ := h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hML' : (M : ℝ) < K * L := by rwa [one_lt_div hM'] at hα
  have hML : M < K * L := by exact_mod_cast hML'
  refine ⟨L, K * L - M, Nat.sub_pos_of_lt hML, ?_, C.exists_naimarkRank hM hML⟩
  rw [Nat.cast_sub hML.le]
  push_cast
  rw [div_sub_one hM'.ne', div_div_div_cancel_right₀ hM'.ne']

/-- **The inverse step**: a realization of `β' < K - 1` gives one of
`(K - β')/(K - β' - 1)` (complement, then Naimark). -/
theorem complScalar_naimarkScalar (hK : 0 < K) {β' : ℝ} (h : IsEqualRankScalar K β')
    (h2 : β' < K - 1) :
    IsEqualRankScalar K ((K - β') / (K - β' - 1)) :=
  (h.complScalar hK (by linarith)).naimarkScalar (by linarith)

/-- **Sharp spectral tetris**: `p/q` with `2q ≤ p` and `p + 2q < Kq`. -/
theorem of_tetris {p q : ℕ} (hq : 0 < q) (h2 : 2 * q ≤ p) (hpK : p + 2 * q < K * q) :
    IsEqualRankScalar K ((p : ℝ) / q) := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp at hpK
    · exact hK
  have hadm : SpectralTetris.AdmissibleSharp K p (K * q) := by
    refine ⟨Nat.mul_pos hK hq, ?_, ?_⟩
    · calc 2 * (K * q) = K * (2 * q) := by ring
        _ ≤ K * p := Nat.mul_le_mul_left K h2
    · calc K * p + 2 * (K * q) = K * (p + 2 * q) := by ring
        _ < K * (K * q) := Nat.mul_lt_mul_of_pos_left hpK hK
  refine ⟨p, K * q, Nat.mul_pos hK hq, ?_, ⟨EqualRankProjections.spectralTetrisSharp hadm⟩⟩
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  push_cast
  field_simp

end IsEqualRankScalar

/-- A nonnegative rational is `p/q` with `p q : ℕ`, `0 < q`. -/
theorem exists_nat_div_eq_rat {β : ℚ} (hβ : 0 ≤ β) :
    ∃ p q : ℕ, 0 < q ∧ (β : ℝ) = (p : ℝ) / q := by
  refine ⟨β.num.toNat, β.den, β.den_pos, ?_⟩
  have h : ((β.num.toNat : ℕ) : ℤ) = β.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hβ)
  rw [Rat.cast_def]
  congr 1
  exact_mod_cast h.symm

/-- **The middle range** `[2, K - 2]`, for `K ≥ 5`. -/
theorem isEqualRankScalar_of_two_le {K : ℕ} (hK : 5 ≤ K) {β : ℚ} (h2 : 2 ≤ β)
    (hb : (β : ℝ) ≤ K - 2) : IsEqualRankScalar K β := by
  rcases lt_or_eq_of_le hb with hb | hb
  · obtain ⟨p, q, hq, hpq⟩ := exists_nat_div_eq_rat (by linarith : (0 : ℚ) ≤ β)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h2' : (2 : ℝ) ≤ p / q := by rw [← hpq]; exact_mod_cast h2
    rw [le_div_iff₀ hq'] at h2'
    rw [hpq, div_lt_iff₀ hq'] at hb
    rw [hpq]
    refine IsEqualRankScalar.of_tetris hq (by exact_mod_cast h2') ?_
    have : (p : ℝ) + 2 * q < K * q := by linarith
    exact_mod_cast this
  · have h := IsEqualRankScalar.of_tetris (K := K) (p := 2) (q := 1) one_pos le_rfl (by omega)
    have h' := h.complScalar (by omega) (by
      have : (5 : ℝ) ≤ K := by exact_mod_cast hK
      norm_num; linarith)
    rw [hb]
    convert h' using 1
    norm_num

/-- `K² - 4K` is not a perfect square for `K ≥ 5`: it lies strictly between `(K-3)²` and
`(K-2)²`. -/
theorem not_isSquare_sq_sub {K : ℕ} (hK : 5 ≤ K) : ¬ IsSquare (K ^ 2 - 4 * K) := by
  rintro ⟨r, hr⟩
  have h4 : 4 * K ≤ K ^ 2 := by nlinarith
  have hz : (r : ℤ) * r + 4 * K = (K : ℤ) ^ 2 := by
    have : r * r + 4 * K = K ^ 2 := by omega
    exact_mod_cast this
  have hK' : (5 : ℤ) ≤ K := by exact_mod_cast hK
  have hr0 : (0 : ℤ) ≤ r := by positivity
  rcases le_or_gt ((r : ℤ) + 3) K with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ K - r - 3) (by linarith : (0 : ℤ) ≤ K - 3 + r)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ r - K + 2)
      (by nlinarith : (0 : ℤ) ≤ r + K - 2)]

/-- A rational root of `β² - Kβ + K` would make `K² - 4K` a rational square. -/
theorem sq_sub_mul_add_ne_zero {K : ℕ} (hK : 5 ≤ K) (β : ℚ) : β ^ 2 - K * β + K ≠ 0 := by
  intro h
  apply not_isSquare_sq_sub hK
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨2 * β - K, ?_⟩
  have h4 : 4 * K ≤ K ^ 2 := by nlinarith
  rw [Nat.cast_sub h4]
  push_cast
  linear_combination -4 * h

/-- **The low range** `{q < 0} ∩ (-∞, 2)` by induction on the step bound `n`:
if `2 - β ≤ n (-q(β))` then `β` is realized. -/
theorem isEqualRankScalar_of_lt_two {K : ℕ} (hK : 5 ≤ K) :
    ∀ n : ℕ, ∀ β : ℚ, β < 2 → β ^ 2 - K * β + K < 0 →
      2 - β ≤ n * (-(β ^ 2 - K * β + K)) → IsEqualRankScalar K β := by
  have hK0 : 0 < K := by omega
  have hKQ : (5 : ℚ) ≤ K := by exact_mod_cast hK
  intro n
  induction n with
  | zero =>
    intro β hβ _ hn
    simp at hn
    linarith
  | succ n ih =>
    intro β hβ hq hn
    set Q := β ^ 2 - K * β + K with hQ
    have hβ1 : 1 < β := by nlinarith
    have hb0 : 0 < β - 1 := by linarith
    set β' : ℚ := K - β / (β - 1) with hβ'
    have hb0' : β - 1 ≠ 0 := hb0.ne'
    have hq' : β' ^ 2 - K * β' + K = Q / (β - 1) ^ 2 := by
      rw [hβ', hQ]; field_simp; ring
    have hq'le : β' ^ 2 - K * β' + K ≤ Q := by
      rw [hq', div_le_iff₀ (by positivity)]
      have h1 : (β - 1) ^ 2 < 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonpos_left h1.le hq.le]
    have hstep : β' - β = -Q / (β - 1) := by
      rw [hβ', hQ]; field_simp; ring
    have hstep' : -Q ≤ β' - β := by
      rw [hstep, le_div_iff₀ hb0]
      nlinarith [mul_le_mul_of_nonneg_left (show β - 1 ≤ 1 by linarith) (show 0 ≤ -Q by linarith)]
    have hlt : β' < K - 2 := by
      rw [hβ']
      have : 2 < β / (β - 1) := by rw [lt_div_iff₀ hb0]; linarith
      linarith
    have hq'neg : β' ^ 2 - K * β' + K < 0 := by linarith
    have hβ'1 : 1 < β' := by nlinarith
    have hreal : IsEqualRankScalar K (β' : ℝ) := by
      rcases lt_or_ge β' 2 with h2 | h2
      · refine ih β' h2 hq'neg ?_
        have hn' : (n : ℚ) * (-Q) ≤ n * (-(β' ^ 2 - K * β' + K)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
        push_cast at hn
        nlinarith
      · exact isEqualRankScalar_of_two_le hK h2 (by exact_mod_cast hlt.le)
    have hres := hreal.complScalar_naimarkScalar hK0 (by
      have : (β' : ℝ) < K - 2 := by exact_mod_cast hlt
      linarith)
    convert hres using 1
    have hbR : (0 : ℝ) < (β : ℝ) - 1 := by exact_mod_cast hb0
    rw [hβ']
    push_cast
    have e : (K : ℝ) - (K - (β : ℝ) / (β - 1)) = β / (β - 1) := by ring
    rw [e, div_sub_one hbR.ne', div_div_div_cancel_right₀ hbR.ne']
    field_simp
    ring

/-- `{q < 0}` below `2`, without the step bound. -/
theorem isEqualRankScalar_of_lt_two' {K : ℕ} (hK : 5 ≤ K) {β : ℚ} (hβ : β < 2)
    (hq : β ^ 2 - K * β + K < 0) : IsEqualRankScalar K β := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 - β) / (-(β ^ 2 - K * β + K)))
  refine isEqualRankScalar_of_lt_two hK n β hβ hq ?_
  rwa [div_le_iff₀ (by linarith)] at hn

/-- **Every rational of the interval is an equal-rank scalar**, for `K ≥ 5`. -/
theorem isEqualRankScalar_of_mem_interval {K : ℕ} (hK : 5 ≤ K) {β : ℚ}
    (h1 : ((K : ℝ) - √((K : ℝ) ^ 2 - 4 * K)) / 2 ≤ (β : ℝ))
    (h2 : (β : ℝ) ≤ ((K : ℝ) + √((K : ℝ) ^ 2 - 4 * K)) / 2) : IsEqualRankScalar K β := by
  have hKR : (5 : ℝ) ≤ K := by exact_mod_cast hK
  have hD : (0 : ℝ) ≤ (K : ℝ) ^ 2 - 4 * K := by nlinarith
  set s := √((K : ℝ) ^ 2 - 4 * K) with hs
  have hs2 : s ^ 2 = (K : ℝ) ^ 2 - 4 * K := Real.sq_sqrt hD
  have hprod : (2 * (β : ℝ) - K + s) * (2 * β - K - s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hqR : (β : ℝ) ^ 2 - K * β + K ≤ 0 := by nlinarith
  have hqle : β ^ 2 - K * β + K ≤ 0 := by exact_mod_cast hqR
  have hq : β ^ 2 - K * β + K < 0 :=
    lt_of_le_of_ne hqle (sq_sub_mul_add_ne_zero hK β)
  rcases lt_or_ge β 2 with hb | hb
  · exact isEqualRankScalar_of_lt_two' hK hb hq
  · rcases le_or_gt (β : ℝ) (K - 2) with hb' | hb'
    · exact isEqualRankScalar_of_two_le hK hb hb'
    · have hc : (K - β : ℚ) < 2 := by
        have : (β : ℝ) > K - 2 := hb'
        have : (K : ℚ) - 2 < β := by exact_mod_cast this
        linarith
      have hqc : (K - β : ℚ) ^ 2 - K * (K - β) + K < 0 := by nlinarith
      have h := (isEqualRankScalar_of_lt_two' hK hc hqc).complScalar (by omega) (by
        push_cast
        have : (0 : ℝ) ≤ β := by exact_mod_cast (show (0 : ℚ) ≤ β by linarith)
        linarith)
      convert h using 1
      push_cast
      ring

/-- **`thm:krs`, rational interval part, proved**: for `K ≥ 5` every rational `α` in
`[(K - √(K² - 4K))/2, (K + √(K² - 4K))/2]` is a sum of `K` orthogonal projections on a nonzero
finite-dimensional complex Hilbert space. -/
theorem projectionSumIntervalRat {K : ℕ} (hK : 5 ≤ K) : ProjectionSumIntervalRat K :=
  fun _ h1 h2 => (isEqualRankScalar_of_mem_interval hK h1 h2).isScalarProjectionSum

/-- `thm:krs` for every `K ≥ 5`, proved. -/
theorem projectionSumIntervalRatFromFive : ProjectionSumIntervalRatFromFive :=
  fun _ hK => projectionSumIntervalRat hK

end NLQC.Math
