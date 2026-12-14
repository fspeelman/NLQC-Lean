module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Spectral tetris for equal-rank tight fusion frames
-/

namespace NLQC.Math

open Matrix Finset

/-! ### Orthonormal families -/

section Orthonormal

variable {ι n : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The sum of the rank-one projections of a real orthonormal family is symmetric. -/
theorem transpose_sum_vecMulVec_self (u : ι → n → ℝ) :
    (∑ a, vecMulVec (u a) (u a))ᵀ = ∑ a, vecMulVec (u a) (u a) := by
  rw [transpose_sum]
  simp only [transpose_vecMulVec]

/-- The sum of the rank-one projections of a real orthonormal family is idempotent. -/
theorem sum_vecMulVec_self_mul_self [Fintype n] {u : ι → n → ℝ}
    (hu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) :
    (∑ a, vecMulVec (u a) (u a)) * (∑ a, vecMulVec (u a) (u a)) =
      ∑ a, vecMulVec (u a) (u a) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  simp only [vecMulVec_mul_vecMulVec, hu, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The sum of the rank-one projections of a real orthonormal family has trace `|ι|`. -/
theorem trace_sum_vecMulVec_self [Fintype n] {u : ι → n → ℝ}
    (hu : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) :
    (∑ a, vecMulVec (u a) (u a)).trace = Fintype.card ι := by
  rw [trace_sum]
  simp only [trace_vecMulVec, hu, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

end Orthonormal

namespace SpectralTetris

/-! ### The scaled residuals -/

/-- The residual `M r_i` at coordinate `i` (`r₀ = N / M`). -/
def residual (N M : ℕ) : ℕ → ℕ
  | 0 => N
  | i + 1 => if residual N M i % M = 0 then N else N + residual N M i % M - 2 * M

/-- The number `⌊r_i⌋` of copies of `e_i`. -/
def copies (N M i : ℕ) : ℕ := residual N M i / M

/-- `M a_i`, the scaled fractional part of `r_i`. -/
def frac (N M i : ℕ) : ℕ := residual N M i % M

/-- `1` if a pair `ψ_{i,±}` is appended after the copies of `e_i`, else `0`. -/
def pair (N M i : ℕ) : ℕ := if frac N M i = 0 then 0 else 1

/-- The number of listed vectors in block `i`: copies of `e_i`, then possibly a pair. -/
def blockLen (N M i : ℕ) : ℕ := copies N M i + 2 * pair N M i

variable {N M : ℕ}

theorem residual_zero : residual N M 0 = N := rfl

theorem residual_succ (i : ℕ) :
    residual N M (i + 1) = if frac N M i = 0 then N else N + frac N M i - 2 * M := rfl

theorem pair_le_one (i : ℕ) : pair N M i ≤ 1 := by
  unfold pair; split_ifs <;> omega

theorem frac_eq_zero_of_pair_eq_zero {i : ℕ} (h : pair N M i = 0) : frac N M i = 0 := by
  by_contra h'
  simp [pair, h'] at h

theorem pair_eq_one_of_frac_ne_zero {i : ℕ} (h : frac N M i ≠ 0) : pair N M i = 1 := by
  simp [pair, h]

theorem frac_lt (hM : 0 < M) (i : ℕ) : frac N M i < M := Nat.mod_lt _ hM

theorem mul_copies_add_frac (i : ℕ) : M * copies N M i + frac N M i = residual N M i :=
  Nat.div_add_mod _ _

theorem residual_le (hM : 0 < M) (i : ℕ) : residual N M i ≤ N := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    rw [residual_succ]
    have := frac_lt (N := N) hM i
    split_ifs <;> omega

/-- `M ⌊r_i⌋ + 2M [a_i > 0] + M r_{i+1} = M r_i + N`. -/
theorem residual_succ_add (hN : 2 * M ≤ N) (i : ℕ) :
    M * copies N M i + 2 * M * pair N M i + residual N M (i + 1) = residual N M i + N := by
  have h := mul_copies_add_frac (N := N) (M := M) i
  rw [residual_succ]
  unfold pair
  split_ifs with h0
  · omega
  · have : 2 * M * 1 = 2 * M := by ring
    omega

/-- **Telescoping**: `M ∑_{i<n} b_i + M r_n = (n + 1) N`. -/
theorem mul_sum_blockLen_add_residual (hN : 2 * M ≤ N) (n : ℕ) :
    M * ∑ i ∈ range n, blockLen N M i + residual N M n = (n + 1) * N := by
  induction n with
  | zero => simp [residual_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h := residual_succ_add hN n
    have e : M * blockLen N M n = M * copies N M n + 2 * M * pair N M n := by
      unfold blockLen; ring
    rw [e]
    nlinarith

/-- **The last coordinate has no pair**: `M ∣ M r_{M-1}`. -/
theorem frac_pred_eq_zero (hM : 0 < M) (hN : 2 * M ≤ N) : frac N M (M - 1) = 0 := by
  have h := mul_sum_blockLen_add_residual hN (M - 1)
  rw [Nat.sub_add_cancel hM] at h
  unfold frac
  have h2 : (M * ∑ i ∈ range (M - 1), blockLen N M i + residual N M (M - 1)) % M = 0 := by
    rw [h, Nat.mul_mod_right]
  rwa [Nat.mul_add_mod] at h2

theorem pair_pred_eq_zero (hM : 0 < M) (hN : 2 * M ≤ N) : pair N M (M - 1) = 0 := by
  simp [pair, frac_pred_eq_zero hM hN]

theorem residual_self (hM : 0 < M) (hN : 2 * M ≤ N) : residual N M M = N := by
  have h := residual_succ (N := N) (M := M) (M - 1)
  rw [Nat.sub_add_cancel hM, frac_pred_eq_zero hM hN] at h
  simpa using h

/-- **The blocks list `N` vectors in total.** -/
theorem sum_blockLen (hM : 0 < M) (hN : 2 * M ≤ N) : ∑ i ∈ range M, blockLen N M i = N := by
  have h := mul_sum_blockLen_add_residual hN M
  rw [residual_self hM hN] at h
  have h' : M * ∑ i ∈ range M, blockLen N M i = M * N := by
    have : (M + 1) * N = M * N + N := by ring
    omega
  exact Nat.eq_of_mul_eq_mul_left hM h'

/-- `⌊r_i⌋ + 4 ≤ K` when `N + 4M ≤ K M`. -/
theorem copies_add_four_le {K : ℕ} (hM : 0 < M) (hK : N + 4 * M ≤ K * M) (i : ℕ) :
    copies N M i + 4 ≤ K := by
  have h1 : copies N M i ≤ N / M := Nat.div_le_div_right (residual_le hM i)
  have h2 : N / M + 4 ≤ K := by
    have : (N + 4 * M) / M ≤ K * M / M := Nat.div_le_div_right hK
    rwa [Nat.add_mul_div_right _ _ hM, Nat.mul_div_cancel _ hM] at this
  omega

/-! ### The start indices and the colouring invariant -/

/-- The list index of the first vector of block `i`. -/
def start (N M i : ℕ) : ℕ := ∑ l ∈ range i, blockLen N M l

theorem start_succ (i : ℕ) : start N M (i + 1) = start N M i + blockLen N M i :=
  Finset.sum_range_succ _ _

/-- A listed vector `(i, o)` (block `i`, offset `o`) meets coordinate `j` if `j = i`, or if
`j = i + 1` and it belongs to the pair. -/
def Meets (N M i o j : ℕ) : Prop := j = i ∨ (j = i + 1 ∧ copies N M i ≤ o)

/-- A vector meeting coordinate `j` has list index in `[s_j - 2, s_j + b_j)`. -/
theorem start_le_index_add_two {i o j : ℕ} (ho : o < blockLen N M i) (h : Meets N M i o j) :
    start N M j ≤ start N M i + o + 2 ∧ start N M i + o < start N M j + blockLen N M j := by
  rcases h with rfl | ⟨rfl, hc⟩
  · omega
  · rw [start_succ]
    have := pair_le_one (N := N) (M := M) i
    unfold blockLen at ho ⊢
    constructor <;> omega

/-- **The support/colouring invariant**: two listed vectors meeting a common coordinate have list
indices less than `K` apart, when `N + 4M ≤ K M`. -/
theorem index_lt_add_of_common {K : ℕ} (hM : 0 < M) (hK : N + 4 * M ≤ K * M) {i o i' o' j : ℕ}
    (ho : o < blockLen N M i) (ho' : o' < blockLen N M i') (h : Meets N M i o j)
    (h' : Meets N M i' o' j) : start N M i' + o' < start N M i + o + K := by
  have a := start_le_index_add_two ho h
  have b := start_le_index_add_two ho' h'
  have c := copies_add_four_le (K := K) hM hK j
  have d := pair_le_one (N := N) (M := M) j
  unfold blockLen at a b
  omega

/-! ### The vectors -/

/-- The `o`-th vector of block `i`, coordinate `j`: `e_i` for `o < ⌊r_i⌋`, then
`ψ_{i,±} = √(a_i/2) e_i ± √(1 - a_i/2) e_{i+1}`. -/
noncomputable def vec (N M i o j : ℕ) : ℝ :=
  if o < copies N M i then (if j = i then 1 else 0)
  else if j = i then Real.sqrt ((frac N M i : ℝ) / (2 * M))
  else if j = i + 1 then
    (if o = copies N M i then 1 else -1) * Real.sqrt (1 - (frac N M i : ℝ) / (2 * M))
  else 0

/-- **Support**: the vector `(i, o)` vanishes off the coordinates it meets. -/
theorem vec_ne_zero {i o j : ℕ} (h : vec N M i o j ≠ 0) : Meets N M i o j := by
  unfold vec at h
  unfold Meets
  split_ifs at h with h1 h2 h3 h4 <;> first | omega | (exact absurd rfl h)

theorem frac_div_two_mul_le (hM : 0 < M) (i : ℕ) : (frac N M i : ℝ) / (2 * M) ≤ 1 / 2 := by
  have h := frac_lt (N := N) hM i
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_iff₀ (by positivity)]
  have : (frac N M i : ℝ) ≤ M := by exact_mod_cast h.le
  linarith

theorem sqrt_frac_sq (i : ℕ) :
    Real.sqrt ((frac N M i : ℝ) / (2 * M)) * Real.sqrt ((frac N M i : ℝ) / (2 * M)) =
      (frac N M i : ℝ) / (2 * M) :=
  Real.mul_self_sqrt (by positivity)

theorem sqrt_one_sub_frac_sq (hM : 0 < M) (i : ℕ) :
    Real.sqrt (1 - (frac N M i : ℝ) / (2 * M)) * Real.sqrt (1 - (frac N M i : ℝ) / (2 * M)) =
      1 - (frac N M i : ℝ) / (2 * M) :=
  Real.mul_self_sqrt (by linarith [frac_div_two_mul_le (N := N) hM i])

/-- The copies part of a block: `⌊r_i⌋ e_i e_iᵀ`. -/
theorem sum_range_copies_vec_mul_vec (i j j' : ℕ) :
    ∑ o ∈ range (copies N M i), vec N M i o j * vec N M i o j' =
      if j = i ∧ j' = i then (copies N M i : ℝ) else 0 := by
  rw [Finset.sum_congr rfl (g := fun _ => if j = i ∧ j' = i then (1 : ℝ) else 0) fun o ho => by
    rw [Finset.mem_range] at ho
    simp only [vec, ho, ↓reduceIte]
    by_cases hj : j = i <;> by_cases hj' : j' = i <;> simp [hj, hj']]
  split_ifs <;> simp

/-- **One block of the frame operator**: `r_i e_i e_iᵀ + (λ - r_{i+1}) e_{i+1} e_{i+1}ᵀ`. -/
theorem sum_vec_mul_vec_block (hM : 0 < M) (hN : 2 * M ≤ N) (i j j' : ℕ) :
    ∑ o ∈ range (blockLen N M i), vec N M i o j * vec N M i o j' =
      if j = j' then
        (if j = i then (residual N M i : ℝ) / M
         else if j = i + 1 then ((N : ℝ) - residual N M (i + 1)) / M else 0)
      else 0 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcf := mul_copies_add_frac (N := N) (M := M) i
  have hcfR : (M : ℝ) * copies N M i + frac N M i = residual N M i := by exact_mod_cast hcf
  have hsucc := residual_succ_add hN i
  have hα := sqrt_frac_sq (N := N) (M := M) i
  have hβ := sqrt_one_sub_frac_sq (N := N) hM i
  unfold blockLen
  rw [Finset.sum_range_add, sum_range_copies_vec_mul_vec]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (pair_le_one (N := N) (M := M) i) with hp | hp
  · -- no pair: `a_i = 0`, `r_{i+1} = λ`
    have hf := frac_eq_zero_of_pair_eq_zero hp
    have hr : residual N M (i + 1) = N := by rw [residual_succ]; simp [hf]
    rw [hp, hr]
    rw [hf, Nat.cast_zero, add_zero] at hcfR
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, add_zero, sub_self, zero_div]
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj hj'; simp [← hcfR, hM']
    · simp [hj, hj', Ne.symm hj']
    · simp [hj, hj']
    · simp [hj, hj']
  · -- a pair: `r_{i+1} + 2M = M a_i + N`
    have hr : (residual N M (i + 1) : ℝ) + 2 * M = frac N M i + N := by
      rw [hp] at hsucc
      have : residual N M (i + 1) + 2 * M = frac N M i + N := by omega
      exact_mod_cast this
    rw [hp]
    simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [vec, lt_irrefl, ↓reduceIte, show ¬ copies N M i + 1 < copies N M i by omega,
      show copies N M i + 1 ≠ copies N M i by omega, add_zero]
    by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj hj'
      simp only [and_self, ↓reduceIte]
      rw [hα, ← hcfR]
      field_simp
      ring
    · subst hj
      by_cases hj'' : j' = j + 1
      · subst hj''; simp
      · simp [hj', hj'', Ne.symm hj']
    · subst hj'
      by_cases hj'' : j = j' + 1
      · subst hj''; simp
      · simp [hj, hj'']
    · by_cases hj1 : j = i + 1 <;> by_cases hj1' : j' = i + 1
      · subst hj1 hj1'
        simp only [hj, and_false, ↓reduceIte, one_mul, neg_mul, mul_neg, neg_neg, zero_add]
        rw [hβ]
        field_simp
        linear_combination 2 * hr
      · simp [hj', hj1, hj1']
        intro h; omega
      · simp [hj, hj1, hj1']
      · simp [hj, hj', hj1, hj1']

/-- The diagonal of the summed blocks: `r_j/M + [j ≥ 1] (λ - r_j)/M = λ`. -/
theorem sum_range_block_diag {j : ℕ} (hj : j < M) :
    ∑ i ∈ range M, (if j = i then (residual N M i : ℝ) / M
         else if j = i + 1 then ((N : ℝ) - residual N M (i + 1)) / M else 0) = N / M := by
  have e : ∀ i, (if j = i then (residual N M i : ℝ) / M
      else if j = i + 1 then ((N : ℝ) - residual N M (i + 1)) / M else 0) =
      (if i = j then (residual N M i : ℝ) / M else 0) +
        (if i + 1 = j then ((N : ℝ) - residual N M (i + 1)) / M else 0) := fun i => by
    by_cases h1 : j = i
    · subst h1; simp
    · simp [h1, Ne.symm h1, eq_comm]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_range, hj, ↓reduceIte]
  cases j with
  | zero =>
    rw [Finset.sum_eq_zero fun i _ => by simp, residual_zero, add_zero]
  | succ j =>
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (fun h => by
      exact absurd (Finset.mem_range.mpr (by omega)) h)]
    simp only [↓reduceIte]
    ring

/-- **Unit norm**: every listed vector of a block `i < M` has norm one. -/
theorem sum_vec_mul_self (hM : 0 < M) (hN : 2 * M ≤ N) {i o : ℕ} (hi : i < M)
    (ho : o < blockLen N M i) : ∑ j : Fin M, vec N M i o j * vec N M i o j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => vec N M i o j * vec N M i o j) M]
  by_cases hc : o < copies N M i
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [vec, hc, hb]) (fun h => absurd
      (Finset.mem_range.mpr hi) h)]
    simp [vec, hc]
  · have hp : pair N M i = 1 := by
      have := pair_le_one (N := N) (M := M) i
      unfold blockLen at ho
      omega
    have hi1 : i + 1 < M := by
      have h0 := pair_pred_eq_zero hM hN
      by_contra h
      have : i = M - 1 := by omega
      rw [← this, hp] at h0
      exact one_ne_zero h0
    rw [Finset.sum_eq_add i (i + 1) (by omega) (fun b _ hb => by simp [vec, hc, hb.1, hb.2])
      (fun h => absurd (Finset.mem_range.mpr hi) h) (fun h => absurd (Finset.mem_range.mpr hi1) h)]
    simp only [vec, hc, ↓reduceIte, show i + 1 ≠ i by omega]
    rw [sqrt_frac_sq]
    split_ifs
    · rw [one_mul, sqrt_one_sub_frac_sq hM]; ring
    · rw [neg_one_mul, neg_mul_neg, sqrt_one_sub_frac_sq hM]; ring

/-! ### The frame on `ℝ^M` -/

/-- The listed vectors: block `i : Fin M`, offset `o < b_i`. -/
abbrev Idx (N M : ℕ) : Type := (i : Fin M) × Fin (blockLen N M i)

/-- The listed vector `v` as an element of `ℝ^M`. -/
noncomputable def frameVec (v : Idx N M) : Fin M → ℝ := fun j => vec N M v.1 v.2 j

/-- **The frame operator** of the spectral-tetris list is `(N / M) I`. -/
theorem frameOperator_eq (hM : 0 < M) (hN : 2 * M ≤ N) :
    ∑ v : Idx N M, vecMulVec (frameVec v) (frameVec v) =
      ((N : ℝ) / M) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  ext j j'
  rw [Matrix.sum_apply, Fintype.sum_sigma]
  simp only [vecMulVec_apply, frameVec]
  simp only [fun i : Fin M => Fin.sum_univ_eq_sum_range
    (fun o => vec N M i o j * vec N M i o j') (blockLen N M i), sum_vec_mul_vec_block hM hN]
  rw [Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) = j' then
    (if (j : ℕ) = i then (residual N M i : ℝ) / M
      else if (j : ℕ) = i + 1 then ((N : ℝ) - residual N M (i + 1)) / M else 0) else 0) M]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte]
    exact sum_range_block_diag j.2
  · have : (j : ℕ) ≠ j' := fun h => hjj (Fin.ext h)
    simp [hjj, this]

/-- The list index of a listed vector is `s_i + o`. -/
theorem finSigmaFinEquiv_val (v : Idx N M) :
    ((finSigmaFinEquiv v : Fin (∑ i : Fin M, blockLen N M i)) : ℕ) = start N M v.1 + v.2 := by
  rw [finSigmaFinEquiv_apply, start]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l => blockLen N M l) v.1

/-- **The hypotheses of `lem:frames`**: `0 < M`, `2M ≤ KL`, `KL + 4M ≤ KM`. -/
structure Admissible (K L M : ℕ) : Prop where
  pos : 0 < M
  two_mul_le : 2 * M ≤ K * L
  add_four_mul_le : K * L + 4 * M ≤ K * M

variable {K L : ℕ}

theorem Admissible.card_eq (h : Admissible K L M) :
    L * K = ∑ i : Fin M, blockLen (K * L) M i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => blockLen (K * L) M i) M, sum_blockLen h.pos h.two_mul_le,
    Nat.mul_comm]

/-- The list, in the order `n = k + K j`: colour `k`, position `j` in the colour class. -/
def Admissible.listEquiv (h : Admissible K L M) : Fin L × Fin K ≃ Idx (K * L) M :=
  (finProdFinEquiv.trans (finCongr h.card_eq)).trans finSigmaFinEquiv.symm

theorem Admissible.index_listEquiv (h : Admissible K L M) (j : Fin L) (k : Fin K) :
    start (K * L) M (h.listEquiv (j, k)).1 + (h.listEquiv (j, k)).2 = k + K * j := by
  rw [← finSigmaFinEquiv_val, Admissible.listEquiv]
  simp

/-- The `j`-th vector of colour `k`, `φ_{k + K j}`. -/
noncomputable def Admissible.colourVec (h : Admissible K L M) (k : Fin K) (j : Fin L) :
    Fin M → ℝ :=
  frameVec (h.listEquiv (j, k))

/-- **Each colour class is orthonormal** (the colouring invariant `index_lt_add_of_common`). -/
theorem Admissible.orthonormal (h : Admissible K L M) (k : Fin K) (j j' : Fin L) :
    h.colourVec k j ⬝ᵥ h.colourVec k j' = if j = j' then 1 else 0 := by
  have hM := h.pos
  have hN := h.two_mul_le
  have e1 := h.index_listEquiv j k
  have e2 := h.index_listEquiv j' k
  set v := h.listEquiv (j, k)
  set v' := h.listEquiv (j', k)
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte, colourVec, dotProduct, frameVec]
    exact sum_vec_mul_self hM hN v.1.2 v.2.2
  · simp only [hjj, ↓reduceIte, colourVec, dotProduct, frameVec]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_contra hne
    have h1 := vec_ne_zero (left_ne_zero_of_mul hne)
    have h2 := vec_ne_zero (right_ne_zero_of_mul hne)
    have a := index_lt_add_of_common hM h.add_four_mul_le v.2.2 v'.2.2 h1 h2
    have b := index_lt_add_of_common hM h.add_four_mul_le v'.2.2 v.2.2 h2 h1
    have a' : K * j' < K * (j + 1) := by rw [mul_add]; omega
    have b' : K * j < K * (j' + 1) := by rw [mul_add]; omega
    have := Nat.lt_of_mul_lt_mul_left a'
    have := Nat.lt_of_mul_lt_mul_left b'
    exact hjj (Fin.ext (by omega))

/-- **The projection of colour `k`**: `g_k = ∑ⱼ φ_{k + K j} φ_{k + K j}ᵀ`. -/
noncomputable def Admissible.proj (h : Admissible K L M) (k : Fin K) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ j, vecMulVec (h.colourVec k j) (h.colourVec k j)

theorem Admissible.proj_transpose (h : Admissible K L M) (k : Fin K) :
    (h.proj k)ᵀ = h.proj k :=
  transpose_sum_vecMulVec_self _

theorem Admissible.proj_mul_self (h : Admissible K L M) (k : Fin K) :
    h.proj k * h.proj k = h.proj k :=
  sum_vecMulVec_self_mul_self (h.orthonormal k)

theorem Admissible.proj_trace (h : Admissible K L M) (k : Fin K) : (h.proj k).trace = L := by
  rw [Admissible.proj, trace_sum_vecMulVec_self (h.orthonormal k), Fintype.card_fin]

/-- **The projections sum to `(K L / M) I`.** -/
theorem Admissible.sum_proj (h : Admissible K L M) :
    ∑ k, h.proj k = ((K * L : ℝ) / M) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  have e : ∑ k, h.proj k = ∑ v : Idx (K * L) M, vecMulVec (frameVec v) (frameVec v) := by
    simp only [Admissible.proj, Admissible.colourVec]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact h.listEquiv.sum_comp (fun v => vecMulVec (frameVec v) (frameVec v))
  rw [e, frameOperator_eq h.pos h.two_mul_le]
  push_cast
  rfl

end SpectralTetris

end NLQC.Math
