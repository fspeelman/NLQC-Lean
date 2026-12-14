module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Convex combinations of points on the unit circle
-/

namespace NLQC.Math

open Finset

/-- Moving along the segment from the midpoint `(z + v)/2` towards a unit point `z` does not
decrease the modulus when `‖v‖ ≤ 1`. -/
theorem normSq_midpoint_le {z v : ℂ} (hz : ‖z‖ = 1) (hv : ‖v‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Complex.normSq ((z + v) / 2) ≤ Complex.normSq ((z + v) / 2 + (t / 2 : ℝ) * (z - v)) := by
  rw [Complex.normSq_add]
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at this
    nlinarith [this]
  have hv2 : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have := Complex.normSq_eq_norm_sq v
    rw [Complex.normSq_apply] at this
    nlinarith [this, norm_nonneg v]
  have hre : ((z + v) / 2 * (starRingEnd ℂ) ((t / 2 : ℝ) * (z - v))).re =
      t / 4 * ((z.re ^ 2 + z.im ^ 2) - (v.re ^ 2 + v.im ^ 2)) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, map_mul, Complex.conj_ofReal, map_sub]
    norm_num
    ring
  rw [hre]
  have : 0 ≤ t / 4 * ((z.re ^ 2 + z.im ^ 2) - (v.re ^ 2 + v.im ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [Complex.normSq_nonneg ((t / 2 : ℝ) * (z - v))]

/-- **Unit-circle combinations**: for unit `zᵢ`, weights `nᵢ ≥ 1` and a probability vector `q`,
`‖∑ nᵢ zᵢ‖ ≤ 2 ‖∑ qᵢ zᵢ‖ + ∑ nᵢ - 2`. -/
theorem norm_sum_le_two_mul_norm_sum_add {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) (n q : ι → ℝ) (hn : ∀ i ∈ s, 1 ≤ n i)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∑ i ∈ s, q i = 1) :
    ‖∑ i ∈ s, (n i : ℂ) * z i‖ ≤ 2 * ‖∑ i ∈ s, (q i : ℂ) * z i‖ + (∑ i ∈ s, n i) - 2 := by
  by_cases hA : ∀ i ∈ s, 2 * q i ≤ n i
  · -- every weight is at most half its multiplicity
    have hsplit : ∑ i ∈ s, (n i : ℂ) * z i =
        2 * ∑ i ∈ s, (q i : ℂ) * z i + ∑ i ∈ s, ((n i - 2 * q i : ℝ) : ℂ) * z i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have hrest : ‖∑ i ∈ s, ((n i - 2 * q i : ℝ) : ℂ) * z i‖ ≤ (∑ i ∈ s, n i) - 2 := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [show (∑ i ∈ s, n i) - 2 = ∑ i ∈ s, (n i - 2 * q i) by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1]; ring]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_mul, hz i hi, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hA i hi])]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  · simp only [not_forall, not_le, exists_prop] at hA
    obtain ⟨j, hj, hjq⟩ := hA
    have hnj := hn j hj
    have hqj1 : q j ≤ 1 := by
      rw [← hq1]; exact Finset.single_le_sum hq hj
    set r := ∑ i ∈ s.erase j, q i with hr
    have hrq : r = 1 - q j := by
      rw [hr, ← hq1, ← Finset.add_sum_erase s q hj]; ring
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun i hi => hq i (Finset.mem_of_mem_erase hi)
    have hqi_le : ∀ i ∈ s.erase j, q i ≤ r := fun i hi =>
      Finset.single_le_sum (fun k hk => hq k (Finset.mem_of_mem_erase hk)) hi
    have hNsplit : ∑ i ∈ s, n i = n j + ∑ i ∈ s.erase j, n i := (Finset.add_sum_erase s n hj).symm
    set w := ∑ i ∈ s.erase j, (q i : ℂ) * z i with hw
    have hwn : ‖w‖ ≤ r := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_mul, hz i (Finset.mem_of_mem_erase hi), mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hq i (Finset.mem_of_mem_erase hi))]
    have hqsum : ∑ i ∈ s, (q i : ℂ) * z i = (q j : ℂ) * z j + w :=
      (Finset.add_sum_erase s _ hj).symm
    have hnsum : ∑ i ∈ s, (n i : ℂ) * z i = (n j : ℂ) * z j + ∑ i ∈ s.erase j, (n i : ℂ) * z i :=
      (Finset.add_sum_erase s _ hj).symm
    rcases hr0.eq_or_lt with hr00 | hrpos
    · -- all weight sits on `zⱼ`
      have hq1' : q j = 1 := by linarith
      have hw0 : w = 0 := by
        rw [← norm_eq_zero]; exact le_antisymm (hr00 ▸ hwn) (norm_nonneg _)
      rw [hqsum, hw0, hq1', add_zero, Complex.ofReal_one, one_mul, hz j hj]
      have h1 : ‖∑ i ∈ s, (n i : ℂ) * z i‖ ≤ ∑ i ∈ s, n i := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_mul, hz i hi, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hn i hi])]
      linarith
    · -- the excess weight on `zⱼ`
      set v := w / (r : ℂ) with hv
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
      have hvn : ‖v‖ ≤ 1 := by
        rw [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0, div_le_one hrpos]
        exact hwn
      have hwv : w = (r : ℂ) * v := by rw [hv]; field_simp
      have hmid : ‖(z j + v) / 2‖ ≤ ‖∑ i ∈ s, (q i : ℂ) * z i‖ := by
        have key := normSq_midpoint_le (hz j hj) hvn (t := 2 * q j - 1) (by linarith)
        have he : (z j + v) / 2 + ((2 * q j - 1) / 2 : ℝ) * (z j - v) =
            ∑ i ∈ s, (q i : ℂ) * z i := by
          rw [hqsum, hwv, hrq]; push_cast; ring
        rw [he, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at key
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp key
      have hsplit : ∑ i ∈ s, (n i : ℂ) * z i = 2 * ((z j + v) / 2) +
          (((n j - 1 : ℝ) : ℂ) * z j + ∑ i ∈ s.erase j, ((n i - q i / r : ℝ) : ℂ) * z i) := by
        rw [hnsum]
        have hv' : v = ∑ i ∈ s.erase j, ((q i / r : ℝ) : ℂ) * z i := by
          rw [hv, hw, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; field_simp
        rw [hv']
        have : ∑ i ∈ s.erase j, ((n i - q i / r : ℝ) : ℂ) * z i =
            ∑ i ∈ s.erase j, (n i : ℂ) * z i - ∑ i ∈ s.erase j, ((q i / r : ℝ) : ℂ) * z i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
        rw [this]; push_cast; ring
      have hrest : ‖((n j - 1 : ℝ) : ℂ) * z j + ∑ i ∈ s.erase j, ((n i - q i / r : ℝ) : ℂ) * z i‖
          ≤ (∑ i ∈ s, n i) - 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hz j hj, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have h2 : ‖∑ i ∈ s.erase j, ((n i - q i / r : ℝ) : ℂ) * z i‖ ≤
            ∑ i ∈ s.erase j, (n i - q i / r) := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun i hi => ?_
          have hqr : q i / r ≤ 1 := (div_le_one hrpos).mpr (hqi_le i hi)
          rw [norm_mul, hz i (Finset.mem_of_mem_erase hi), mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hn i (Finset.mem_of_mem_erase hi)])]
        have h3 : ∑ i ∈ s.erase j, (n i - q i / r) = (∑ i ∈ s.erase j, n i) - 1 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hr, div_self hrpos.ne']
        linarith
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
      linarith

end NLQC.Math
