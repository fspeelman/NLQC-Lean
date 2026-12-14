module

public import NLQC.Math.PsdFace
public import NLQC.Math.PsdCertRows

@[expose] public section

/-!
# Exact positive-semidefiniteness certificates for singular matrices over `ℚ(√2)`

A symmetric matrix `N = R₀ + √2 R₁` with integer rows `R₀`, `R₁` (an integer scaling of a matrix
over `ℚ(√2)`) is certified positive semidefinite by a finite integer computation, even when `N` is
singular with an irrational kernel:

* **kernel** (`kerOk`, `pivOk`): integer columns `K = (K₀ + √2 K₁)/s` with `N K = 0`
  (two integer identities, `R₀K₀ + 2R₁K₁ = 0` and `R₀K₁ + R₁K₀ = 0`), whose rows at the pivots
  `qs` are `s` times the identity;
* **the face** (`rowSumOk`, `PsdCert.checkRows` on `aRows`): with the rows and columns `qs`
  removed, `b N - (b R₀ + a R₁ - c I) = c I + (b√2 - a) R₁` is diagonally dominant as soon as
  `Σ_j |R₁ i j| · |2b² - a²| ≤ c a` (since `|b√2 - a| ≤ |2b² - a²| / a`), and the integer matrix
  `b R₀ + a R₁ - c I` is checked by the row-list `LDLᵀ` checker.

Soundness (`posSemidef_of_checks`) combines `NLQC.Math.posSemidef_add_of_rowSum_le` (the rational
approximation `a/b ≈ √2`) and the facial reduction `NLQC.Math.posSemidef_of_mul_eq_zero`.
-/

namespace NLQC.Math.PsdCertSqrtTwo

open Matrix NLQC.Math.PsdCert
open scoped ComplexOrder

/-- The entries of the integer matrix of the face check: zero on the rows and columns `qs`,
`b R₀ + a R₁ - c I` elsewhere. -/
def aEnt (qs : List ℕ) (R0 R1 : List (List ℤ)) (a b c : ℤ) (i j : ℕ) : ℤ :=
  if qs.contains i || qs.contains j then 0 else
    b * ofRows R0 i j + a * ofRows R1 i j - (if i = j then c else 0)

/-- Row `i` of the face matrix, from the entries `j₀, j₀ + 1, …` of the rows of `R₀` and `R₁`. -/
def aRow (qs : List ℕ) (a b c : ℤ) (i : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | j, x :: xs, y :: ys =>
    (if qs.contains i || qs.contains j then 0 else b * x + a * y - (if i = j then c else 0)) ::
      aRow qs a b c i (j + 1) xs ys
  | _, _, _ => []

/-- **The rows of the face matrix** (rows `i₀, i₀ + 1, …`), walking `R₀` and `R₁` once. -/
def aRows (qs : List ℕ) (a b c : ℤ) : ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ)
  | i, r0 :: rs0, r1 :: rs1 => aRow qs a b c i 0 r0 r1 :: aRows qs a b c (i + 1) rs0 rs1
  | _, _, _ => []

/-- `Σ_j |x_j|` over the entries `j₀, j₀ + 1, …` outside `qs`. -/
def maskAbs (qs : List ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | j, x :: xs => (if qs.contains j then 0 else |x|) + maskAbs qs (j + 1) xs

/-- The kernel identities of one row pair against the columns. -/
def kerRow (r0 r1 : List ℤ) : List (List ℤ) → List (List ℤ) → Bool
  | x0 :: xs0, x1 :: xs1 =>
    (decide (dot r0 x0 + 2 * dot r1 x1 = 0) && decide (dot r0 x1 + dot r1 x0 = 0)) &&
      kerRow r0 r1 xs0 xs1
  | _, _ => true

/-- The row-sum bounds of the rows `i₀, i₀ + 1, …` outside `qs`. -/
def rowSumRows (qs : List ℕ) (fac bound : ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | i, r :: rs => (qs.contains i || decide (maskAbs qs 0 r * fac ≤ bound)) &&
    rowSumRows qs fac bound (i + 1) rs

/-- **Certificate data**: pivots, kernel columns (rational and `√2` parts, scale `s`), the
approximation `a/b` of `√2`, the margin `c` and the `LDLᵀ` data of `aRows`. -/
structure Data2 where
  /-- The pivots `q c`. -/
  qs : List ℕ
  /-- The rational parts of the kernel columns. -/
  k0 : List (List ℤ)
  /-- The `√2` parts of the kernel columns. -/
  k1 : List (List ℤ)
  /-- The pivot scale. -/
  s : ℕ
  /-- Numerator of the approximation of `√2`. -/
  a : ℕ
  /-- Denominator of the approximation of `√2`. -/
  b : ℕ
  /-- The margin. -/
  c : ℕ
  /-- The `LDLᵀ` data of `aRows`. -/
  psd : PsdCert.Data

/-- `n` rows of length `n`, symmetric. -/
def shapeOk (n : ℕ) (R : List (List ℤ)) : Bool :=
  decide (R.length = n) && R.all (fun r => decide (r.length = n)) && decide (transposeR n R = R)

/-- **The kernel identities** `R₀K₀ + 2R₁K₁ = 0`, `R₀K₁ + R₁K₀ = 0`. -/
def kerOk (n : ℕ) (R0 R1 : List (List ℤ)) (D : Data2) : Bool :=
  decide (D.k0.length = D.qs.length) && decide (D.k1.length = D.qs.length) &&
    (List.range n).all fun i => kerRow (R0.getD i []) (R1.getD i []) D.k0 D.k1

/-- **The pivots**: in range, and the kernel columns are `s` times the identity there. -/
def pivOk (n : ℕ) (D : Data2) : Bool :=
  decide (0 < D.s) && (List.range D.qs.length).all fun c => decide (D.qs.getD c 0 < n) &&
    (List.range D.qs.length).all fun c' =>
      decide ((D.k0.getD c' []).getD (D.qs.getD c 0) 0 = if c = c' then (D.s : ℤ) else 0) &&
        decide ((D.k1.getD c' []).getD (D.qs.getD c 0) 0 = 0)

/-- **The row sums** of the face part of `R₁` against the margin. -/
def rowSumOk (R1 : List (List ℤ)) (D : Data2) : Bool :=
  decide (0 < D.a) && decide (0 < D.b) &&
    rowSumRows D.qs |2 * (D.b : ℤ) ^ 2 - (D.a : ℤ) ^ 2| ((D.c : ℤ) * D.a) 0 R1

/-- The face check by the row-list checker (split into chunks by
`NLQC.Math.PsdCert.checkRows_of_chunks`). -/
def faceOk (n : ℕ) (R0 R1 : List (List ℤ)) (D : Data2) : Bool :=
  checkRows n (aRows D.qs D.a D.b D.c 0 R0 R1) D.psd.t (D.psd.d.map zz)
    (D.psd.w.map (List.map zz))

/-! ### Soundness -/

section Sound

variable {𝕜 : Type*} [RCLike 𝕜]

theorem ofRows_symm {n : ℕ} {R : List (List ℤ)} (h : shapeOk n R = true) {i j : ℕ}
    (hj : j < n) : ofRows R i j = ofRows R j i := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have := getD_transposeR n R i j hj
  rw [h.2] at this
  simpa [ofRows] using this.symm

theorem row_length {n : ℕ} {R : List (List ℤ)} (h : shapeOk n R = true) {i : ℕ} (hi : i < n) :
    (R.getD i []).length = n := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hi' : i < R.length := by omega
  rw [List.getD_eq_getElem _ _ hi']
  exact h.1.2 _ (List.getElem_mem hi')

theorem dot_row_eq {n : ℕ} {R : List (List ℤ)} (h : shapeOk n R = true) {i : ℕ} (hi : i < n)
    (v : List ℤ) : dot (R.getD i []) v = ∑ j : Fin n, ofRows R i j * v.getD j 0 := by
  rw [dot_eq_sum, row_length h hi, ← Fin.sum_univ_eq_sum_range (fun j => (R.getD i []).getD j 0 *
    v.getD j 0) n]
  rfl

theorem shape_length {n : ℕ} {R : List (List ℤ)} (h : shapeOk n R = true) : R.length = n := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem getD_aRow (qs : List ℕ) (a b c : ℤ) (i : ℕ) :
    ∀ (j₀ j : ℕ) (xs ys : List ℤ), j < xs.length → j < ys.length →
      (aRow qs a b c i j₀ xs ys).getD j 0 =
        if qs.contains i || qs.contains (j₀ + j) then 0 else
          b * xs.getD j 0 + a * ys.getD j 0 - (if i = j₀ + j then c else 0)
  | j₀, 0, x :: xs, y :: ys, _, _ => by simp [aRow]
  | j₀, j + 1, x :: xs, y :: ys, hx, hy => by
    rw [aRow, List.getD_cons_succ,
      getD_aRow qs a b c i (j₀ + 1) j xs ys (by simpa using hx) (by simpa using hy)]
    simp only [List.getD_cons_succ, show j₀ + 1 + j = j₀ + (j + 1) by omega]
  | _, _, [], _, hx, _ => by simp at hx
  | _, _, _ :: _, [], _, hy => by simp at hy

theorem getD_aRows (qs : List ℕ) (a b c : ℤ) :
    ∀ (i₀ i : ℕ) (R0 R1 : List (List ℤ)), i < R0.length → i < R1.length →
      (aRows qs a b c i₀ R0 R1).getD i [] = aRow qs a b c (i₀ + i) 0 (R0.getD i []) (R1.getD i [])
  | i₀, 0, r0 :: rs0, r1 :: rs1, _, _ => by simp [aRows]
  | i₀, i + 1, r0 :: rs0, r1 :: rs1, h0, h1 => by
    rw [aRows, List.getD_cons_succ,
      getD_aRows qs a b c (i₀ + 1) i rs0 rs1 (by simpa using h0) (by simpa using h1)]
    simp only [List.getD_cons_succ, show i₀ + 1 + i = i₀ + (i + 1) by omega]
  | _, _, [], _, h0, _ => by simp at h0
  | _, _, _ :: _, [], _, h1 => by simp at h1

theorem ofRows_aRows {n : ℕ} {qs : List ℕ} {R0 R1 : List (List ℤ)} {a b c : ℤ}
    (h0 : shapeOk n R0 = true) (h1 : shapeOk n R1 = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ofRows (aRows qs a b c 0 R0 R1) i j = aEnt qs R0 R1 a b c i j := by
  rw [ofRows, getD_aRows qs a b c 0 i R0 R1 (by rw [shape_length h0]; exact hi)
    (by rw [shape_length h1]; exact hi), getD_aRow qs a b c _ 0 j _ _
    (by rw [row_length h0 hi]; exact hj) (by rw [row_length h1 hi]; exact hj)]
  simp [aEnt, ofRows]

theorem maskAbs_eq (qs : List ℕ) : ∀ (j₀ : ℕ) (r : List ℤ),
    maskAbs qs j₀ r = ∑ j ∈ Finset.range r.length,
      (if qs.contains (j₀ + j) then 0 else |r.getD j 0|)
  | j₀, [] => by simp [maskAbs]
  | j₀, x :: xs => by
    rw [maskAbs, maskAbs_eq qs (j₀ + 1) xs, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero,
      show ∀ j, j₀ + 1 + j = j₀ + (j + 1) from fun j => by omega]
    ring

theorem rowSumRows_spec (qs : List ℕ) (fac bound : ℤ) :
    ∀ (i₀ : ℕ) (R : List (List ℤ)), rowSumRows qs fac bound i₀ R = true → ∀ i < R.length,
      qs.contains (i₀ + i) = true ∨ maskAbs qs 0 (R.getD i []) * fac ≤ bound
  | _, [], _, i, hi => by simp at hi
  | i₀, r :: rs, h, i, hi => by
    rw [rowSumRows, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := rowSumRows_spec qs fac bound (i₀ + 1) rs h.2 i (by simpa using hi)
      rwa [show i₀ + 1 + i = i₀ + (i + 1) by omega] at this

theorem kerRow_spec (r0 r1 : List ℤ) : ∀ (K0 K1 : List (List ℤ)), kerRow r0 r1 K0 K1 = true →
    ∀ c < K0.length, c < K1.length →
      dot r0 (K0.getD c []) + 2 * dot r1 (K1.getD c []) = 0 ∧
        dot r0 (K1.getD c []) + dot r1 (K0.getD c []) = 0
  | [], _, _, c, hc, _ => by simp at hc
  | _ :: _, [], _, c, _, hc => by simp at hc
  | x0 :: xs0, x1 :: xs1, h, c, h0, h1 => by
    rw [kerRow, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    cases c with
    | zero => simpa using h.1
    | succ c => simpa using kerRow_spec r0 r1 xs0 xs1 h.2 c (by simpa using h0) (by simpa using h1)

/-- **A check over `List.range n` in chunks** of `c` consecutive indices. -/
theorem all_range_of_chunks (f : ℕ → Bool) (n c m : ℕ) (hlen : n ≤ c * m)
    (h : ∀ k < m, (List.range' (c * k) c).all f = true) : (List.range n).all f = true := by
  simp only [List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hlen; omega
    · exact h0
  refine h (i / c) ?_ i ?_
  · rw [Nat.div_lt_iff_lt_mul hc]; rw [mul_comm] at hlen; omega
  · rw [List.mem_range'_1]
    constructor
    · exact Nat.mul_div_le i c
    · have := Nat.lt_mul_div_succ i hc; rw [Nat.mul_add, mul_one] at this; omega

/-- The real matrix `R₀ + √2 R₁` on `Fin n`. -/
noncomputable def realMat (n : ℕ) (R0 R1 : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (ofRows R0 i j : ℝ) + Real.sqrt 2 * ofRows R1 i j

theorem isHermitian_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, M i j = M j i) :
    (M.map ((↑) : ℝ → 𝕜)).IsHermitian := by
  ext i j
  simp [h j i]

theorem abs_sqrt_two_sub_le {a b : ℕ} (ha : 0 < a) :
    |(b : ℝ) * Real.sqrt 2 - a| ≤ |2 * (b : ℝ) ^ 2 - (a : ℝ) ^ 2| / a := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hpos : (a : ℝ) ≤ b * Real.sqrt 2 + a := by
    have : 0 ≤ (b : ℝ) * Real.sqrt 2 := by positivity
    linarith
  have hid : |(b : ℝ) * Real.sqrt 2 - a| * (b * Real.sqrt 2 + a) = |2 * (b : ℝ) ^ 2 - a ^ 2| := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ b * Real.sqrt 2 + a by linarith), ← abs_mul]
    congr 1
    nlinarith
  rw [le_div_iff₀ ha', ← hid]
  exact mul_le_mul_of_nonneg_left hpos (abs_nonneg _)

/-- **Soundness**: the checks give `R₀ + √2 R₁ ⪰ 0` (cast to any `RCLike` field). -/
theorem posSemidef_of_checks {n : ℕ} {R0 R1 : List (List ℤ)} {D : Data2}
    (h0 : shapeOk n R0 = true) (h1 : shapeOk n R1 = true) (hk : kerOk n R0 R1 D = true)
    (hp : pivOk n D = true) (hr : rowSumOk R1 D = true) (hf : faceOk n R0 R1 D = true) :
    ((realMat n R0 R1).map ((↑) : ℝ → 𝕜)).PosSemidef := by
  set k := D.qs.length
  simp only [pivOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  obtain ⟨hs, hp⟩ := hp
  simp only [rowSumOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨ha, hb⟩, hr⟩ := hr
  simp only [kerOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hk
  obtain ⟨⟨hl0, hl1⟩, hk⟩ := hk
  have hsym : ∀ i j : Fin n, realMat n R0 R1 i j = realMat n R0 R1 j i := fun i j => by
    simp [realMat, ofRows_symm h0 j.2, ofRows_symm h1 j.2]
  have hN := isHermitian_ofReal (𝕜 := 𝕜) hsym
  -- the pivots and the kernel
  let q : Fin k → Fin n := fun c => ⟨D.qs.getD c 0, (hp c c.2).1⟩
  have hq : ∀ i : Fin n, (∃ c, q c = i) ↔ D.qs.contains i = true := by
    intro i
    rw [List.contains_iff_mem]
    constructor
    · rintro ⟨c, rfl⟩
      simp only [q, List.getD_eq_getElem _ _ c.2]
      exact List.getElem_mem _
    · intro hi
      obtain ⟨c, hc, he⟩ := List.getElem_of_mem hi
      exact ⟨⟨c, hc⟩, Fin.ext (by simp only [q]; rw [List.getD_eq_getElem _ _ hc, he])⟩
  let K : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun j c =>
    ((((D.k0.getD c []).getD j 0 : ℝ) + Real.sqrt 2 * (D.k1.getD c []).getD j 0) / D.s : ℝ)
  have hK : ∀ c c', K (q c) c' = if c = c' then 1 else 0 := by
    intro c c'
    have h1 := ((hp c c.2).2 c' c'.2).1
    have h2 := ((hp c c.2).2 c' c'.2).2
    simp only [K, q, of_apply, h1, h2, Int.cast_zero, mul_zero, add_zero]
    have hs' : (D.s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    by_cases hcc : c = c'
    · subst hcc
      simp [hs']
    · have : (c : ℕ) ≠ c' := fun h => hcc (Fin.ext h)
      simp [this, hcc]
  have hNK : (realMat n R0 R1).map ((↑) : ℝ → 𝕜) * K = 0 := by
    ext i c
    obtain ⟨e1, e2⟩ := kerRow_spec _ _ _ _ (hk i i.2) c (by rw [hl0]; exact c.2)
      (by rw [hl1]; exact c.2)
    rw [dot_row_eq h0 i.2, dot_row_eq h1 i.2] at e1 e2
    have e1' : (∑ j : Fin n, (ofRows R0 i j : ℝ) * (D.k0.getD c []).getD j 0) +
        2 * ∑ j : Fin n, (ofRows R1 i j : ℝ) * (D.k1.getD c []).getD j 0 = 0 := by
      exact_mod_cast e1
    have e2' : (∑ j : Fin n, (ofRows R0 i j : ℝ) * (D.k1.getD c []).getD j 0) +
        ∑ j : Fin n, (ofRows R1 i j : ℝ) * (D.k0.getD c []).getD j 0 = 0 := by
      exact_mod_cast e2
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have key : ∑ j : Fin n, ((ofRows R0 i j : ℝ) + Real.sqrt 2 * ofRows R1 i j) *
        (((D.k0.getD c []).getD j 0 : ℝ) + Real.sqrt 2 * (D.k1.getD c []).getD j 0) = 0 := by
      have : ∀ j : Fin n, ((ofRows R0 i j : ℝ) + Real.sqrt 2 * ofRows R1 i j) *
          (((D.k0.getD c []).getD j 0 : ℝ) + Real.sqrt 2 * (D.k1.getD c []).getD j 0) =
          ((ofRows R0 i j : ℝ) * (D.k0.getD c []).getD j 0 +
            2 * ((ofRows R1 i j : ℝ) * (D.k1.getD c []).getD j 0)) +
          Real.sqrt 2 * ((ofRows R0 i j : ℝ) * (D.k1.getD c []).getD j 0 +
            (ofRows R1 i j : ℝ) * (D.k0.getD c []).getD j 0) := fun j => by
        linear_combination ((ofRows R1 i j : ℝ) * (D.k1.getD c []).getD j 0) * hs2
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [e2', mul_zero, add_zero, ← e1']
    rw [Matrix.mul_apply]
    simp only [map_apply, realMat, of_apply, K, Matrix.zero_apply]
    have : ∑ j : Fin n, (((ofRows R0 i j : ℝ) + Real.sqrt 2 * ofRows R1 i j : ℝ) : 𝕜) *
        ((((D.k0.getD c []).getD j 0 : ℝ) + Real.sqrt 2 * (D.k1.getD c []).getD j 0) / D.s : ℝ) =
        (((∑ j : Fin n, ((ofRows R0 i j : ℝ) + Real.sqrt 2 * ofRows R1 i j) *
        (((D.k0.getD c []).getD j 0 : ℝ) + Real.sqrt 2 * (D.k1.getD c []).getD j 0)) / D.s : ℝ)
          : 𝕜) := by
      push_cast [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, key, zero_div, RCLike.ofReal_zero]
  refine posSemidef_of_mul_eq_zero hN K q hK hNK ?_
  -- the face
  set R1m : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if D.qs.contains i || D.qs.contains j then 0 else (ofRows R1 i j : ℝ)
  set e : Fin n → ℝ := fun i => if D.qs.contains i then 0 else (D.c : ℝ)
  set A : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j =>
    ((aEnt D.qs R0 R1 D.a D.b D.c i j : ℝ) : 𝕜)
  set E : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j =>
    ((((D.b : ℝ) * Real.sqrt 2 - D.a) * R1m i j : ℝ) : 𝕜)
  have hApsd : ((A + diagonal fun i => (e i : 𝕜)) - diagonal fun i => (e i : 𝕜)).PosSemidef := by
    rw [add_sub_cancel_right]
    have := posSemidef_of_checkRows (𝕜 := 𝕜) hf
    convert this using 1
    ext i j
    simp [A, ofRows_aRows h0 h1 i.2 j.2]
  have hE : E.IsHermitian := by
    ext i j
    simp only [E, R1m, conjTranspose_apply, of_apply, RCLike.star_def, RCLike.conj_ofReal]
    rw [Bool.or_comm, ofRows_symm h1 i.2]
  have hrow : ∀ i, ∑ j, ‖E i j‖ ≤ e i := by
    intro i
    simp only [E, of_apply, RCLike.norm_ofReal, abs_mul]
    rw [← Finset.mul_sum]
    by_cases hi : D.qs.contains i = true
    · have hi' : (i : ℕ) ∈ D.qs := by simpa using hi
      simp [e, R1m, hi']
    · have hri := (rowSumRows_spec _ _ _ 0 R1 hr i
        (by rw [shape_length h1]; exact i.2)).resolve_left (by simpa using hi)
      rw [maskAbs_eq, row_length h1 i.2, ← Fin.sum_univ_eq_sum_range (fun j => if D.qs.contains
        (0 + j) then 0 else |(R1.getD i []).getD j 0|) n] at hri
      simp only [zero_add] at hri
      have hsum : ∑ j : Fin n, |R1m i j| = ((∑ j : Fin n, (if D.qs.contains j then 0 else
          |ofRows R1 i j|) : ℤ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [R1m, of_apply, hi, Bool.false_or]
        split_ifs <;> simp
      have hri' : ((∑ j : Fin n, (if D.qs.contains j then 0 else |ofRows R1 i j|) : ℤ) : ℝ) *
          |2 * (D.b : ℝ) ^ 2 - (D.a : ℝ) ^ 2| ≤ D.c * D.a := by
        exact_mod_cast hri
      have hab := abs_sqrt_two_sub_le (b := D.b) ha
      have hS : 0 ≤ ((∑ j : Fin n, (if D.qs.contains j then 0 else |ofRows R1 i j|) : ℤ) : ℝ) := by
        rw [← hsum]
        exact Finset.sum_nonneg fun j _ => abs_nonneg _
      have ha' : (0 : ℝ) < D.a := by exact_mod_cast ha
      simp only [e, hi, Bool.false_eq_true, ↓reduceIte]
      rw [hsum]
      calc |(D.b : ℝ) * Real.sqrt 2 - D.a| *
            ((∑ j : Fin n, (if D.qs.contains j then 0 else |ofRows R1 i j|) : ℤ) : ℝ)
          ≤ |2 * (D.b : ℝ) ^ 2 - (D.a : ℝ) ^ 2| / D.a *
            ((∑ j : Fin n, (if D.qs.contains j then 0 else |ofRows R1 i j|) : ℤ) : ℝ) :=
            mul_le_mul_of_nonneg_right hab hS
        _ ≤ D.c := by
            rw [div_mul_eq_mul_div, div_le_iff₀ ha']
            linarith
  have hsum := posSemidef_add_of_rowSum_le hApsd hE hrow
  have hb' : (0 : ℝ) < D.b := by exact_mod_cast hb
  have heq : maskRange q ((realMat n R0 R1).map ((↑) : ℝ → 𝕜)) =
      ((1 / (D.b : ℝ) : ℝ) : 𝕜) • (A + diagonal (fun i => (e i : 𝕜)) + E) := by
    ext i j
    simp only [maskRange, of_apply, hq, Matrix.smul_apply, Matrix.add_apply, A, E, e, R1m, aEnt,
      map_apply, realMat, diagonal_apply, smul_eq_mul]
    by_cases hi : D.qs.contains i = true <;> by_cases hj : D.qs.contains j = true <;>
      by_cases hij : i = j <;> simp_all [Fin.val_inj] <;> field_simp <;> ring
  rw [heq]
  exact hsum.smul (by positivity)

end Sound

end NLQC.Math.PsdCertSqrtTwo
