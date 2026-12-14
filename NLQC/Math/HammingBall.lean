module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import NLQC.Math.BinEntropyFormula

@[expose] public section

/-!
# Binary Hamming balls: volume, unions and the entropy estimate

For a finite index set `ι` with `N = |ι|` elements and Boolean tables `x : ι → Bool`:

* `hammingBallVolume N r = Σ_{j=0}^r C(N, j)`, the volume `V(N, r)`;
  `card_hammingBall`: the tables within Hamming distance `r` of `x` number exactly `V(N, r)`.
* **Unions** (`card_filter_exists_hammingDist_le`, `card_filter_exists_mem_hammingDist_le`): for a
  family of at most `M` tables, the tables within distance `r` of some member number at most
  `M · V(N, r)`.
* **Entropy estimate.** `hammingBallVolume_le_inv_pow`: for `0 < p ≤ 1/2` and `r ≤ N`,
  `V(N, r) ≤ p^(-r) (1-p)^(-(N-r))` (from `1 = Σ_j C(N, j) p^j (1-p)^(N-j)`);
  `hammingBallVolume_le_exp_binEntropy`: if moreover `r ≤ pN`, `V(N, r) ≤ exp(N h(p))` with the
  natural-log binary entropy `h = Real.binEntropy`; `hammingBallVolume_le_exp_binEntropy_div`:
  for `2r ≤ N`, `V(N, r) ≤ exp(N h(r/N))`; `hammingBallVolume_le_two_rpow`: the base-2 form
  `V(N, λN) ≤ 2^(N h₂(λ))` (MacWilliams–Sloane, p. 310).
-/

namespace NLQC.Math

open Finset

/-- **The binary Hamming-ball volume** `V(N, r) = Σ_{j=0}^r C(N, j)`. -/
def hammingBallVolume (N r : ℕ) : ℕ := ∑ j ∈ range (r + 1), N.choose j

theorem hammingBallVolume_pos (N r : ℕ) : 0 < hammingBallVolume N r :=
  Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

section Ball

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The subsets of `ι` with at most `r` elements number `V(|ι|, r)`. -/
theorem card_filter_card_le_powerset (r : ℕ) :
    #{s ∈ (univ : Finset ι).powerset | s.card ≤ r} = hammingBallVolume (Fintype.card ι) r := by
  have h : ({s ∈ (univ : Finset ι).powerset | s.card ≤ r} : Finset (Finset ι)) =
      (range (r + 1)).biUnion fun j => powersetCard j (univ : Finset ι) := by
    ext s
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
      mem_powersetCard]
    exact ⟨fun hs => ⟨s.card, Nat.lt_succ_of_le hs, rfl⟩,
      fun ⟨j, hj, hjs⟩ => hjs ▸ Nat.le_of_lt_succ hj⟩
  rw [h, card_biUnion]
  · simp [hammingBallVolume, card_powersetCard]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun s hi hj =>
      hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

/-- **The Hamming ball** of radius `r` around a Boolean table has exactly `V(N, r)` points. -/
theorem card_hammingBall (x : ι → Bool) (r : ℕ) :
    #{y : ι → Bool | hammingDist x y ≤ r} = hammingBallVolume (Fintype.card ι) r := by
  rw [← card_filter_card_le_powerset r]
  refine card_nbij' (fun y => (univ.filter fun i => x i ≠ y i : Finset ι)) (fun s i => if i ∈ s then !x i else x i)
    ?_ ?_ ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, mem_powerset, subset_univ] at hy ⊢
    exact hy
  · intro s hs
    simp only [coe_filter, mem_powerset, subset_univ, true_and, mem_univ] at hs ⊢
    refine le_of_eq_of_le (congrArg card ?_) hs
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  · intro y _
    funext i
    by_cases hi : x i = y i
    · simp [hi]
    · cases h : x i <;> cases h' : y i <;> simp_all
  · intro s _
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

/-- **Union of Hamming balls around an indexed family**: if the tables `T k` are indexed by a
finite type `κ`, the tables within distance `r` of some `T k` number at most `|κ| · V(N, r)`. -/
theorem card_filter_exists_hammingDist_le {κ : Type*} [Fintype κ] (T : κ → ι → Bool) (r : ℕ) :
    #{y : ι → Bool | ∃ k, hammingDist y (T k) ≤ r} ≤
      Fintype.card κ * hammingBallVolume (Fintype.card ι) r := by
  classical
  have hsub : ({y : ι → Bool | ∃ k, hammingDist y (T k) ≤ r} : Finset (ι → Bool)) ⊆
      univ.biUnion fun k => ({y : ι → Bool | hammingDist (T k) y ≤ r} : Finset (ι → Bool)) := by
    intro y hy
    obtain ⟨k, hk⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨mem_univ _, by
      rwa [hammingDist_comm]⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simp [card_hammingBall]

/-- **Union of Hamming balls around a finite family** `C`: at most `|C| · V(N, r)` tables lie
within distance `r` of some member. -/
theorem card_filter_exists_mem_hammingDist_le (C : Finset (ι → Bool)) (r : ℕ) :
    #{y : ι → Bool | ∃ c ∈ C, hammingDist y c ≤ r} ≤
      C.card * hammingBallVolume (Fintype.card ι) r := by
  have h := card_filter_exists_hammingDist_le (fun c : C => (c : ι → Bool)) r
  rw [Fintype.card_coe] at h
  refine le_trans (card_le_card fun y hy => ?_) h
  obtain ⟨c, hc, hyc⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_univ _, ⟨c, hc⟩, hyc⟩

omit [DecidableEq ι] in
/-- An agreement count of at least `|ι| - r` is a Hamming distance of at most `r`. -/
theorem hammingDist_le_of_card_agree {x y : ι → Bool} {r : ℕ}
    (h : Fintype.card ι ≤ #{i | x i = y i} + r) : hammingDist x y ≤ r := by
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => x i = y i)
  rw [card_univ] at hsum
  have hd : hammingDist x y = #{i | ¬ x i = y i} := rfl
  omega

end Ball

/-! ### The entropy estimate -/

section Entropy

open Real

/-- **Binomial-tail estimate**: for `0 < p ≤ 1/2` and `r ≤ N`,
`V(N, r) ≤ (p^r (1 - p)^(N - r))⁻¹`. -/
theorem hammingBallVolume_le_inv_pow {N r : ℕ} (hr : r ≤ N) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) : (hammingBallVolume N r : ℝ) ≤ (p ^ r * (1 - p) ^ (N - r))⁻¹ := by
  have hq0 : 0 < 1 - p := by linarith
  have hpq : p ≤ 1 - p := by linarith
  have hw : 0 < p ^ r * (1 - p) ^ (N - r) := by positivity
  rw [← one_div, le_div_iff₀ hw, mul_comm]
  have hsum : (∑ j ∈ range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ)) = 1 := by
    rw [← add_pow]
    simp
  have hterm : ∀ j ∈ range (r + 1), p ^ r * (1 - p) ^ (N - r) * (N.choose j : ℝ) ≤
      p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) := fun j hj => by
    have hj : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have e1 : p ^ r = p ^ j * p ^ (r - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    have e2 : (1 - p) ^ (N - j) = (1 - p) ^ (r - j) * (1 - p) ^ (N - r) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e1, e2]
    have h3 : p ^ (r - j) ≤ (1 - p) ^ (r - j) := pow_le_pow_left₀ hp0.le hpq _
    have h4 : 0 ≤ p ^ j := by positivity
    have h5 : 0 ≤ (1 - p) ^ (N - r) := by positivity
    calc p ^ j * p ^ (r - j) * (1 - p) ^ (N - r)
        ≤ p ^ j * (1 - p) ^ (r - j) * (1 - p) ^ (N - r) := by gcongr
      _ = p ^ j * ((1 - p) ^ (r - j) * (1 - p) ^ (N - r)) := by ring
  calc p ^ r * (1 - p) ^ (N - r) * (hammingBallVolume N r : ℝ)
      = ∑ j ∈ range (r + 1), p ^ r * (1 - p) ^ (N - r) * (N.choose j : ℝ) := by
        rw [hammingBallVolume, Nat.cast_sum, mul_sum]
    _ ≤ ∑ j ∈ range (r + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) := sum_le_sum hterm
    _ ≤ ∑ j ∈ range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) ?_
        intro j _ _
        positivity
    _ = 1 := hsum

/-- **Entropy estimate**: for `0 < p ≤ 1/2` and `r ≤ pN`, `V(N, r) ≤ exp(N h(p))`, with
`h = Real.binEntropy` the binary entropy in nats. -/
theorem hammingBallVolume_le_exp_binEntropy {N r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hr : (r : ℝ) ≤ p * N) : (hammingBallVolume N r : ℝ) ≤ exp (N * binEntropy p) := by
  have hq0 : 0 < 1 - p := by linarith
  have hrN : r ≤ N := by
    have : (r : ℝ) ≤ N := hr.trans (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    exact_mod_cast this
  refine (hammingBallVolume_le_inv_pow hrN hp0 hp).trans ?_
  rw [← exp_log (by positivity : 0 < (p ^ r * (1 - p) ^ (N - r))⁻¹)]
  refine exp_le_exp.mpr ?_
  rw [log_inv, log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub hrN,
    NLQC.Math.binEntropy_eq_mul_log_inv, log_inv, log_inv]
  have hlp : log p ≤ log (1 - p) := log_le_log hp0 (by linarith)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr) (sub_nonpos.mpr hlp)]

/-- **Entropy estimate at the radius**: for `2r ≤ N`, `V(N, r) ≤ exp(N h(r/N))`. -/
theorem hammingBallVolume_le_exp_binEntropy_div {N r : ℕ} (h2r : 2 * r ≤ N) :
    (hammingBallVolume N r : ℝ) ≤ exp (N * binEntropy (r / N)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hammingBallVolume]
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine hammingBallVolume_le_exp_binEntropy (by positivity) ?_ ?_
  · rw [div_le_iff₀ hN]
    have : (2 * r : ℝ) ≤ N := by exact_mod_cast h2r
    linarith
  · rw [div_mul_cancel₀ _ hN.ne']

/-- **The base-2 entropy estimate** (MacWilliams–Sloane): for `2r ≤ N`,
`V(N, r) ≤ 2^(N h₂(r/N))` with `h₂ = h / ln 2` the binary entropy in bits. -/
theorem hammingBallVolume_le_two_rpow {N r : ℕ} (h2r : 2 * r ≤ N) :
    (hammingBallVolume N r : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (binEntropy (r / N) / log 2)) := by
  rw [rpow_def_of_pos (by norm_num)]
  have h := hammingBallVolume_le_exp_binEntropy_div h2r
  have hl : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  convert h using 2
  field_simp

end Entropy

end NLQC.Math
