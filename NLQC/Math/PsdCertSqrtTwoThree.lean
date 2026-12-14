module

public import NLQC.Math.PsdCertSqrtTwo

@[expose] public section

/-!
# Exact positive-semidefiniteness certificates for singular matrices over `ℚ(√2, √3)`

The four-component version of `NLQC.Math.PsdCertSqrtTwo`: a symmetric matrix
`N = R₀₀ + √2 R₁₀ + √3 R₀₁ + √6 R₁₁` with integer rows (`√6` written `√2 √3`) is certified
positive semidefinite by

* **kernel** (`kerOk4`, `pivOk4`): integer columns `K = (K₀₀ + √2 K₁₀ + √3 K₀₁ + √6 K₁₁)/s` with
  `N K = 0` (four integer identities, the coordinates of `N K` in the basis `1, √2, √3, √6`), whose
  rows at the pivots `qs` are `s` times the identity;
* **the face** (`rowSumOk4`, `faceOk4`): rational approximations `a₂/b`, `a₃/b`, `a₆/b` of `√2`,
  `√3`, `√6`; with the rows and columns `qs` removed, `b N - (b R₀₀ + a₂ R₁₀ + a₃ R₀₁ + a₆ R₁₁ - c I)`
  is diagonally dominant as soon as `Σ_k ρ_k |k b² - a_k²| / a_k ≤ c` for the row sums `ρ_k` of the
  irrational parts (checked with denominators cleared), and the integer face matrix is checked by
  the row-list `LDLᵀ` checker.

Soundness: `posSemidef_of_checks4`.
-/

namespace NLQC.Math.PsdCertSqrtTwoThree

open Matrix NLQC.Math.PsdCert NLQC.Math.PsdCertSqrtTwo
open scoped ComplexOrder

/-- Row `i` of the face matrix from the entries `j₀, j₀ + 1, …` of the four row lists. -/
def aRow4 (qs : List ℕ) (b a2 a3 a6 c : ℤ) (i : ℕ) :
    ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | j, x :: xs, y :: ys, z :: zs, w :: ws =>
    (if qs.contains i || qs.contains j then 0 else
      b * x + a2 * y + a3 * z + a6 * w - (if i = j then c else 0)) ::
      aRow4 qs b a2 a3 a6 c i (j + 1) xs ys zs ws
  | _, _, _, _, _ => []

/-- **The rows of the face matrix** (rows `i₀, i₀ + 1, …`). -/
def aRows4 (qs : List ℕ) (b a2 a3 a6 c : ℤ) :
    ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ)
  | i, r :: rs, s :: ss, t :: ts, u :: us =>
    aRow4 qs b a2 a3 a6 c i 0 r s t u :: aRows4 qs b a2 a3 a6 c (i + 1) rs ss ts us
  | _, _, _, _, _ => []

/-- The four kernel identities of one row quadruple against the columns. -/
def kerRow4 (r00 r10 r01 r11 : List ℤ) :
    List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | k00 :: ks00, k10 :: ks10, k01 :: ks01, k11 :: ks11 =>
    (decide (dot r00 k00 + 2 * dot r10 k10 + 3 * dot r01 k01 + 6 * dot r11 k11 = 0) &&
      decide (dot r00 k10 + dot r10 k00 + 3 * (dot r01 k11 + dot r11 k01) = 0) &&
      decide (dot r00 k01 + dot r01 k00 + 2 * (dot r10 k11 + dot r11 k10) = 0) &&
      decide (dot r00 k11 + dot r11 k00 + dot r10 k01 + dot r01 k10 = 0)) &&
      kerRow4 r00 r10 r01 r11 ks00 ks10 ks01 ks11
  | _, _, _, _ => true

/-- The row-sum bounds of the rows `i₀, i₀ + 1, …` outside `qs` (denominators cleared). -/
def rowSumRows4 (qs : List ℕ) (f10 f01 f11 bound : ℤ) :
    ℕ → List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | i, r :: rs, s :: ss, t :: ts =>
    (qs.contains i || decide (maskAbs qs 0 r * f10 + maskAbs qs 0 s * f01 +
      maskAbs qs 0 t * f11 ≤ bound)) && rowSumRows4 qs f10 f01 f11 bound (i + 1) rs ss ts
  | _, _, _, _ => true

/-- **Certificate data**: pivots, kernel columns (four parts, scale `s`), the approximations
`a₂/b`, `a₃/b`, `a₆/b` of `√2`, `√3`, `√6`, the margin `c` and the `LDLᵀ` data of the face. -/
structure Data4 where
  /-- The pivots. -/
  qs : List ℕ
  /-- The rational parts of the kernel columns. -/
  k00 : List (List ℤ)
  /-- The `√2` parts of the kernel columns. -/
  k10 : List (List ℤ)
  /-- The `√3` parts of the kernel columns. -/
  k01 : List (List ℤ)
  /-- The `√6` parts of the kernel columns. -/
  k11 : List (List ℤ)
  /-- The pivot scale. -/
  s : ℕ
  /-- The common denominator of the approximations. -/
  b : ℕ
  /-- Numerator of the approximation of `√2`. -/
  a2 : ℕ
  /-- Numerator of the approximation of `√3`. -/
  a3 : ℕ
  /-- Numerator of the approximation of `√6`. -/
  a6 : ℕ
  /-- The margin. -/
  c : ℕ
  /-- The `LDLᵀ` data of the face matrix. -/
  psd : PsdCert.Data

/-- **The kernel identities.** -/
def kerOk4 (n : ℕ) (R00 R10 R01 R11 : List (List ℤ)) (D : Data4) : Bool :=
  decide (D.k00.length = D.qs.length) && decide (D.k10.length = D.qs.length) &&
    decide (D.k01.length = D.qs.length) && decide (D.k11.length = D.qs.length) &&
    (List.range n).all fun i => kerRow4 (R00.getD i []) (R10.getD i []) (R01.getD i [])
      (R11.getD i []) D.k00 D.k10 D.k01 D.k11

/-- **The pivots**: in range, and the kernel columns are `s` times the identity there. -/
def pivOk4 (n : ℕ) (D : Data4) : Bool :=
  decide (0 < D.s) && (List.range D.qs.length).all fun c => decide (D.qs.getD c 0 < n) &&
    (List.range D.qs.length).all fun c' =>
      decide ((D.k00.getD c' []).getD (D.qs.getD c 0) 0 = if c = c' then (D.s : ℤ) else 0) &&
        decide ((D.k10.getD c' []).getD (D.qs.getD c 0) 0 = 0) &&
        decide ((D.k01.getD c' []).getD (D.qs.getD c 0) 0 = 0) &&
        decide ((D.k11.getD c' []).getD (D.qs.getD c 0) 0 = 0)

/-- **The row sums** of the irrational parts against the margin:
`Σ_k ρ_k |k b² - a_k²| Π_{l ≠ k} a_l ≤ c a₂ a₃ a₆`. -/
def rowSumOk4 (R10 R01 R11 : List (List ℤ)) (D : Data4) : Bool :=
  decide (0 < D.b) && decide (0 < D.a2) && decide (0 < D.a3) && decide (0 < D.a6) &&
    rowSumRows4 D.qs (|2 * (D.b : ℤ) ^ 2 - (D.a2 : ℤ) ^ 2| * D.a3 * D.a6)
      (|3 * (D.b : ℤ) ^ 2 - (D.a3 : ℤ) ^ 2| * D.a2 * D.a6)
      (|6 * (D.b : ℤ) ^ 2 - (D.a6 : ℤ) ^ 2| * D.a2 * D.a3) ((D.c : ℤ) * D.a2 * D.a3 * D.a6) 0
      R10 R01 R11

/-- The face check by the row-list checker. -/
def faceOk4 (n : ℕ) (R00 R10 R01 R11 : List (List ℤ)) (D : Data4) : Bool :=
  checkRows n (aRows4 D.qs D.b D.a2 D.a3 D.a6 D.c 0 R00 R10 R01 R11) D.psd.t (D.psd.d.map zz)
    (D.psd.w.map (List.map zz))

/-! ### Soundness -/

section Sound

variable {𝕜 : Type*} [RCLike 𝕜]

theorem getD_aRow4 (qs : List ℕ) (b a2 a3 a6 c : ℤ) (i : ℕ) :
    ∀ (j₀ j : ℕ) (xs ys zs ws : List ℤ), j < xs.length → j < ys.length → j < zs.length →
      j < ws.length →
      (aRow4 qs b a2 a3 a6 c i j₀ xs ys zs ws).getD j 0 =
        if qs.contains i || qs.contains (j₀ + j) then 0 else
          b * xs.getD j 0 + a2 * ys.getD j 0 + a3 * zs.getD j 0 + a6 * ws.getD j 0 -
            (if i = j₀ + j then c else 0)
  | j₀, 0, x :: xs, y :: ys, z :: zs, w :: ws, _, _, _, _ => by simp [aRow4]
  | j₀, j + 1, x :: xs, y :: ys, z :: zs, w :: ws, hx, hy, hz, hw => by
    rw [aRow4, List.getD_cons_succ, getD_aRow4 qs b a2 a3 a6 c i (j₀ + 1) j xs ys zs ws
      (by simpa using hx) (by simpa using hy) (by simpa using hz) (by simpa using hw)]
    simp only [List.getD_cons_succ, show j₀ + 1 + j = j₀ + (j + 1) by omega]
  | _, _, [], _, _, _, hx, _, _, _ => by simp at hx
  | _, _, _ :: _, [], _, _, _, hy, _, _ => by simp at hy
  | _, _, _ :: _, _ :: _, [], _, _, _, hz, _ => by simp at hz
  | _, _, _ :: _, _ :: _, _ :: _, [], _, _, _, hw => by simp at hw

theorem getD_aRows4 (qs : List ℕ) (b a2 a3 a6 c : ℤ) :
    ∀ (i₀ i : ℕ) (R S T U : List (List ℤ)), i < R.length → i < S.length → i < T.length →
      i < U.length →
      (aRows4 qs b a2 a3 a6 c i₀ R S T U).getD i [] =
        aRow4 qs b a2 a3 a6 c (i₀ + i) 0 (R.getD i []) (S.getD i []) (T.getD i []) (U.getD i [])
  | i₀, 0, r :: rs, s :: ss, t :: ts, u :: us, _, _, _, _ => by simp [aRows4]
  | i₀, i + 1, r :: rs, s :: ss, t :: ts, u :: us, h0, h1, h2, h3 => by
    rw [aRows4, List.getD_cons_succ, getD_aRows4 qs b a2 a3 a6 c (i₀ + 1) i rs ss ts us
      (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)]
    simp only [List.getD_cons_succ, show i₀ + 1 + i = i₀ + (i + 1) by omega]
  | _, _, [], _, _, _, h, _, _, _ => by simp at h
  | _, _, _ :: _, [], _, _, _, h, _, _ => by simp at h
  | _, _, _ :: _, _ :: _, [], _, _, _, h, _ => by simp at h
  | _, _, _ :: _, _ :: _, _ :: _, [], _, _, _, h => by simp at h

theorem ofRows_aRows4 {n : ℕ} {qs : List ℕ} {R S T U : List (List ℤ)} {b a2 a3 a6 c : ℤ}
    (hR : shapeOk n R = true) (hS : shapeOk n S = true) (hT : shapeOk n T = true)
    (hU : shapeOk n U = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ofRows (aRows4 qs b a2 a3 a6 c 0 R S T U) i j =
      if qs.contains i || qs.contains j then 0 else
        b * ofRows R i j + a2 * ofRows S i j + a3 * ofRows T i j + a6 * ofRows U i j -
          (if i = j then c else 0) := by
  rw [ofRows, getD_aRows4 qs b a2 a3 a6 c 0 i R S T U (by rw [shape_length hR]; exact hi)
    (by rw [shape_length hS]; exact hi) (by rw [shape_length hT]; exact hi)
    (by rw [shape_length hU]; exact hi), getD_aRow4 qs b a2 a3 a6 c _ 0 j _ _ _ _
    (by rw [row_length hR hi]; exact hj) (by rw [row_length hS hi]; exact hj)
    (by rw [row_length hT hi]; exact hj) (by rw [row_length hU hi]; exact hj)]
  simp [ofRows]

theorem rowSumRows4_spec (qs : List ℕ) (f10 f01 f11 bound : ℤ) :
    ∀ (i₀ : ℕ) (R S T : List (List ℤ)), rowSumRows4 qs f10 f01 f11 bound i₀ R S T = true →
      ∀ i < R.length, i < S.length → i < T.length →
        qs.contains (i₀ + i) = true ∨ maskAbs qs 0 (R.getD i []) * f10 +
          maskAbs qs 0 (S.getD i []) * f01 + maskAbs qs 0 (T.getD i []) * f11 ≤ bound
  | _, [], _, _, _, i, hi, _, _ => by simp at hi
  | _, _ :: _, [], _, _, i, _, hi, _ => by simp at hi
  | _, _ :: _, _ :: _, [], _, i, _, _, hi => by simp at hi
  | i₀, r :: rs, s :: ss, t :: ts, h, i, h0, h1, h2 => by
    rw [rowSumRows4, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := rowSumRows4_spec qs f10 f01 f11 bound (i₀ + 1) rs ss ts h.2 i (by simpa using h0)
        (by simpa using h1) (by simpa using h2)
      rwa [show i₀ + 1 + i = i₀ + (i + 1) by omega] at this

theorem kerRow4_spec (r00 r10 r01 r11 : List ℤ) :
    ∀ (K00 K10 K01 K11 : List (List ℤ)), kerRow4 r00 r10 r01 r11 K00 K10 K01 K11 = true →
      ∀ c < K00.length, c < K10.length → c < K01.length → c < K11.length →
        dot r00 (K00.getD c []) + 2 * dot r10 (K10.getD c []) + 3 * dot r01 (K01.getD c []) +
            6 * dot r11 (K11.getD c []) = 0 ∧
          dot r00 (K10.getD c []) + dot r10 (K00.getD c []) +
            3 * (dot r01 (K11.getD c []) + dot r11 (K01.getD c [])) = 0 ∧
          dot r00 (K01.getD c []) + dot r01 (K00.getD c []) +
            2 * (dot r10 (K11.getD c []) + dot r11 (K10.getD c [])) = 0 ∧
          dot r00 (K11.getD c []) + dot r11 (K00.getD c []) + dot r10 (K01.getD c []) +
            dot r01 (K10.getD c []) = 0
  | [], _, _, _, _, c, hc, _, _, _ => by simp at hc
  | _ :: _, [], _, _, _, c, _, hc, _, _ => by simp at hc
  | _ :: _, _ :: _, [], _, _, c, _, _, hc, _ => by simp at hc
  | _ :: _, _ :: _, _ :: _, [], _, c, _, _, _, hc => by simp at hc
  | x :: xs, y :: ys, z :: zs, w :: ws, h, c, h0, h1, h2, h3 => by
    rw [kerRow4, Bool.and_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases c with
    | zero => exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
    | succ c =>
      simpa using kerRow4_spec r00 r10 r01 r11 xs ys zs ws h.2 c (by simpa using h0)
        (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- The real matrix `R₀₀ + √2 R₁₀ + √3 R₀₁ + √2 √3 R₁₁` on `Fin n`. -/
noncomputable def realMat4 (n : ℕ) (R00 R10 R01 R11 : List (List ℤ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (ofRows R00 i j : ℝ) + Real.sqrt 2 * ofRows R10 i j +
    Real.sqrt 3 * ofRows R01 i j + Real.sqrt 2 * Real.sqrt 3 * ofRows R11 i j

theorem abs_mul_sub_le {x s : ℝ} (hs0 : 0 ≤ s) (hs : s ^ 2 = x) {a b : ℕ} (ha : 0 < a) :
    |(b : ℝ) * s - a| ≤ |x * (b : ℝ) ^ 2 - (a : ℝ) ^ 2| / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hpos : (a : ℝ) ≤ b * s + a := by
    have : 0 ≤ (b : ℝ) * s := by positivity
    linarith
  have hid : |(b : ℝ) * s - a| * (b * s + a) = |x * (b : ℝ) ^ 2 - a ^ 2| := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ b * s + a by linarith), ← abs_mul]
    congr 1
    rw [← hs]
    ring
  rw [le_div_iff₀ ha', ← hid]
  exact mul_le_mul_of_nonneg_left hpos (abs_nonneg _)

theorem sum_mul_eq_zero {n : ℕ} (A0 A1 A2 A3 B0 B1 B2 B3 : Fin n → ℤ)
    (f1 : ∑ j, A0 j * B0 j + 2 * ∑ j, A1 j * B1 j + 3 * ∑ j, A2 j * B2 j +
      6 * ∑ j, A3 j * B3 j = 0)
    (f2 : ∑ j, A0 j * B1 j + ∑ j, A1 j * B0 j + 3 * (∑ j, A2 j * B3 j + ∑ j, A3 j * B2 j) = 0)
    (f3 : ∑ j, A0 j * B2 j + ∑ j, A2 j * B0 j + 2 * (∑ j, A1 j * B3 j + ∑ j, A3 j * B1 j) = 0)
    (f4 : ∑ j, A0 j * B3 j + ∑ j, A3 j * B0 j + ∑ j, A1 j * B2 j + ∑ j, A2 j * B1 j = 0) :
    ∑ j, ((A0 j : ℝ) + Real.sqrt 2 * A1 j + Real.sqrt 3 * A2 j +
      Real.sqrt 2 * Real.sqrt 3 * A3 j) * ((B0 j : ℝ) + Real.sqrt 2 * B1 j + Real.sqrt 3 * B2 j +
      Real.sqrt 2 * Real.sqrt 3 * B3 j) = 0 := by
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have g1 : ∑ j, (A0 j : ℝ) * B0 j + 2 * ∑ j, (A1 j : ℝ) * B1 j + 3 * ∑ j, (A2 j : ℝ) * B2 j +
      6 * ∑ j, (A3 j : ℝ) * B3 j = 0 := by exact_mod_cast f1
  have g2 : ∑ j, (A0 j : ℝ) * B1 j + ∑ j, (A1 j : ℝ) * B0 j +
      3 * (∑ j, (A2 j : ℝ) * B3 j + ∑ j, (A3 j : ℝ) * B2 j) = 0 := by exact_mod_cast f2
  have g3 : ∑ j, (A0 j : ℝ) * B2 j + ∑ j, (A2 j : ℝ) * B0 j +
      2 * (∑ j, (A1 j : ℝ) * B3 j + ∑ j, (A3 j : ℝ) * B1 j) = 0 := by exact_mod_cast f3
  have g4 : ∑ j, (A0 j : ℝ) * B3 j + ∑ j, (A3 j : ℝ) * B0 j + ∑ j, (A1 j : ℝ) * B2 j +
      ∑ j, (A2 j : ℝ) * B1 j = 0 := by exact_mod_cast f4
  have : ∀ j, ((A0 j : ℝ) + Real.sqrt 2 * A1 j + Real.sqrt 3 * A2 j +
      Real.sqrt 2 * Real.sqrt 3 * A3 j) * ((B0 j : ℝ) + Real.sqrt 2 * B1 j + Real.sqrt 3 * B2 j +
      Real.sqrt 2 * Real.sqrt 3 * B3 j) =
      ((A0 j : ℝ) * B0 j + 2 * ((A1 j : ℝ) * B1 j) + 3 * ((A2 j : ℝ) * B2 j) +
        6 * ((A3 j : ℝ) * B3 j)) +
      Real.sqrt 2 * ((A0 j : ℝ) * B1 j + (A1 j : ℝ) * B0 j +
        3 * ((A2 j : ℝ) * B3 j + (A3 j : ℝ) * B2 j)) +
      Real.sqrt 3 * ((A0 j : ℝ) * B2 j + (A2 j : ℝ) * B0 j +
        2 * ((A1 j : ℝ) * B3 j + (A3 j : ℝ) * B1 j)) +
      Real.sqrt 2 * Real.sqrt 3 * ((A0 j : ℝ) * B3 j + (A3 j : ℝ) * B0 j + (A1 j : ℝ) * B2 j +
        (A2 j : ℝ) * B1 j) := fun j => by
    linear_combination ((A1 j : ℝ) * B1 j + Real.sqrt 3 * ((A1 j : ℝ) * B3 j +
      (A3 j : ℝ) * B1 j) + 3 * ((A3 j : ℝ) * B3 j)) * s2 + ((A2 j : ℝ) * B2 j +
      Real.sqrt 2 * ((A2 j : ℝ) * B3 j + (A3 j : ℝ) * B2 j) +
      Real.sqrt 2 * Real.sqrt 2 * ((A3 j : ℝ) * B3 j)) * s3
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination g1 + Real.sqrt 2 * g2 + Real.sqrt 3 * g3 + Real.sqrt 2 * Real.sqrt 3 * g4

/-- **Soundness**: the checks give `R₀₀ + √2 R₁₀ + √3 R₀₁ + √6 R₁₁ ⪰ 0`. -/
theorem posSemidef_of_checks4 {n : ℕ} {R00 R10 R01 R11 : List (List ℤ)} {D : Data4}
    (h00 : shapeOk n R00 = true) (h10 : shapeOk n R10 = true) (h01 : shapeOk n R01 = true)
    (h11 : shapeOk n R11 = true) (hk : kerOk4 n R00 R10 R01 R11 D = true)
    (hp : pivOk4 n D = true) (hr : rowSumOk4 R10 R01 R11 D = true)
    (hf : faceOk4 n R00 R10 R01 R11 D = true) :
    ((realMat4 n R00 R10 R01 R11).map ((↑) : ℝ → 𝕜)).PosSemidef := by
  set k := D.qs.length
  simp only [pivOk4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  obtain ⟨hs, hp⟩ := hp
  simp only [rowSumOk4, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨hb, ha2⟩, ha3⟩, ha6⟩, hr⟩ := hr
  simp only [kerOk4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hk
  obtain ⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hk⟩ := hk
  have hsym : ∀ i j : Fin n, realMat4 n R00 R10 R01 R11 i j = realMat4 n R00 R10 R01 R11 j i :=
    fun i j => by
      simp [realMat4, ofRows_symm h00 j.2, ofRows_symm h10 j.2, ofRows_symm h01 j.2,
        ofRows_symm h11 j.2]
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
  -- the kernel entries
  let kv : ℕ → ℕ → ℝ := fun j c => ((D.k00.getD c []).getD j 0 : ℝ) +
    Real.sqrt 2 * (D.k10.getD c []).getD j 0 + Real.sqrt 3 * (D.k01.getD c []).getD j 0 +
    Real.sqrt 2 * Real.sqrt 3 * (D.k11.getD c []).getD j 0
  let K : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun j c => ((kv j c / D.s : ℝ) : 𝕜)
  have hK : ∀ c c', K (q c) c' = if c = c' then 1 else 0 := by
    intro c c'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := (hp c c.2).2 c' c'.2
    simp only [K, q, kv, of_apply, h1, h2, h3, h4, Int.cast_zero, mul_zero, add_zero]
    have hs' : (D.s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    by_cases hcc : c = c'
    · subst hcc
      simp [hs']
    · have : (c : ℕ) ≠ c' := fun h => hcc (Fin.ext h)
      simp [this, hcc]
  have hNK : (realMat4 n R00 R10 R01 R11).map ((↑) : ℝ → 𝕜) * K = 0 := by
    ext i c
    obtain ⟨e1, e2, e3, e4⟩ := kerRow4_spec _ _ _ _ _ _ _ _ (hk i i.2) c (by rw [hl0]; exact c.2)
      (by rw [hl1]; exact c.2) (by rw [hl2]; exact c.2) (by rw [hl3]; exact c.2)
    simp only [dot_row_eq h00 i.2, dot_row_eq h10 i.2, dot_row_eq h01 i.2, dot_row_eq h11 i.2]
      at e1 e2 e3 e4
    have key := sum_mul_eq_zero (fun j => ofRows R00 i j) (fun j => ofRows R10 i j)
      (fun j => ofRows R01 i j) (fun j => ofRows R11 i j) (fun j => (D.k00.getD c []).getD j 0)
      (fun j => (D.k10.getD c []).getD j 0) (fun j => (D.k01.getD c []).getD j 0)
      (fun j => (D.k11.getD c []).getD j 0) e1 e2 e3 e4
    rw [Matrix.mul_apply]
    simp only [map_apply, realMat4, of_apply, K, kv, Matrix.zero_apply]
    have : ∑ j : Fin n, (((ofRows R00 i j : ℝ) + Real.sqrt 2 * ofRows R10 i j +
        Real.sqrt 3 * ofRows R01 i j + Real.sqrt 2 * Real.sqrt 3 * ofRows R11 i j : ℝ) : 𝕜) *
        (((((D.k00.getD c []).getD j 0 : ℝ) + Real.sqrt 2 * (D.k10.getD c []).getD j 0 +
          Real.sqrt 3 * (D.k01.getD c []).getD j 0 +
          Real.sqrt 2 * Real.sqrt 3 * (D.k11.getD c []).getD j 0) / D.s : ℝ) : 𝕜) =
        (((∑ j : Fin n, ((ofRows R00 i j : ℤ) + Real.sqrt 2 * (ofRows R10 i j : ℤ) +
        Real.sqrt 3 * (ofRows R01 i j : ℤ) + Real.sqrt 2 * Real.sqrt 3 * (ofRows R11 i j : ℤ)) *
        (((D.k00.getD c []).getD j 0 : ℤ) + Real.sqrt 2 * ((D.k10.getD c []).getD j 0 : ℤ) +
        Real.sqrt 3 * ((D.k01.getD c []).getD j 0 : ℤ) +
        Real.sqrt 2 * Real.sqrt 3 * ((D.k11.getD c []).getD j 0 : ℤ))) / D.s : ℝ) : 𝕜) := by
      push_cast [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, key, zero_div, RCLike.ofReal_zero]
  refine posSemidef_of_mul_eq_zero hN K q hK hNK ?_
  -- the face
  let mk : List (List ℤ) → Matrix (Fin n) (Fin n) ℝ := fun R => Matrix.of fun i j =>
    if D.qs.contains i || D.qs.contains j then 0 else (ofRows R i j : ℝ)
  set e : Fin n → ℝ := fun i => if D.qs.contains i then 0 else (D.c : ℝ)
  set A : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j =>
    ((ofRows (aRows4 D.qs D.b D.a2 D.a3 D.a6 D.c 0 R00 R10 R01 R11) i j : ℝ) : 𝕜)
  set d2 : ℝ := (D.b : ℝ) * Real.sqrt 2 - D.a2
  set d3 : ℝ := (D.b : ℝ) * Real.sqrt 3 - D.a3
  set d6 : ℝ := (D.b : ℝ) * (Real.sqrt 2 * Real.sqrt 3) - D.a6
  set E : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j =>
    ((d2 * mk R10 i j + d3 * mk R01 i j + d6 * mk R11 i j : ℝ) : 𝕜)
  have hApsd : ((A + diagonal fun i => (e i : 𝕜)) - diagonal fun i => (e i : 𝕜)).PosSemidef := by
    rw [add_sub_cancel_right]
    convert posSemidef_of_checkRows (𝕜 := 𝕜) hf using 1
    ext i j
    simp [A]
  have hE : E.IsHermitian := by
    ext i j
    simp only [E, mk, conjTranspose_apply, of_apply, RCLike.star_def, RCLike.conj_ofReal]
    rw [Bool.or_comm, ofRows_symm h10 i.2, ofRows_symm h01 i.2, ofRows_symm h11 i.2]
  have hrow : ∀ i, ∑ j, ‖E i j‖ ≤ e i := by
    intro i
    have hb2 := abs_mul_sub_le (b := D.b) (Real.sqrt_nonneg 2) (Real.sq_sqrt (by norm_num)) ha2
    have hb3 := abs_mul_sub_le (b := D.b) (Real.sqrt_nonneg 3) (Real.sq_sqrt (by norm_num)) ha3
    have h6sq : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hb6 := abs_mul_sub_le (b := D.b) (by positivity) h6sq ha6
    have hnorm : ∀ j, ‖E i j‖ ≤ |d2| * |mk R10 i j| + |d3| * |mk R01 i j| +
        |d6| * |mk R11 i j| := fun j => by
      simp only [E, of_apply, RCLike.norm_ofReal, ← abs_mul]
      exact abs_add_three _ _ _
    refine (Finset.sum_le_sum fun j _ => hnorm j).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases hi : D.qs.contains i = true
    · have hi' : (i : ℕ) ∈ D.qs := by simpa using hi
      simp [e, mk, hi']
    · have hri := (rowSumRows4_spec _ _ _ _ _ 0 R10 R01 R11 hr i
        (by rw [shape_length h10]; exact i.2) (by rw [shape_length h01]; exact i.2)
        (by rw [shape_length h11]; exact i.2)).resolve_left (by simpa using hi)
      have hm : ∀ R, shapeOk n R = true → ∑ j : Fin n, |mk R i j| =
          ((maskAbs D.qs 0 (R.getD i []) : ℤ) : ℝ) := fun R hR => by
        rw [maskAbs_eq, row_length hR i.2, ← Fin.sum_univ_eq_sum_range (fun j =>
          if D.qs.contains (0 + j) then 0 else |(R.getD i []).getD j 0|) n]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mk, of_apply, hi, Bool.false_or, zero_add]
        split_ifs <;> simp [ofRows]
      rw [hm R10 h10, hm R01 h01, hm R11 h11]
      have hm2 : 0 ≤ ((maskAbs D.qs 0 (R10.getD i []) : ℤ) : ℝ) := by
        rw [← hm R10 h10]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
      have hm3 : 0 ≤ ((maskAbs D.qs 0 (R01.getD i []) : ℤ) : ℝ) := by
        rw [← hm R01 h01]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
      have hm6 : 0 ≤ ((maskAbs D.qs 0 (R11.getD i []) : ℤ) : ℝ) := by
        rw [← hm R11 h11]; exact Finset.sum_nonneg fun j _ => abs_nonneg _
      have hri' : ((maskAbs D.qs 0 (R10.getD i []) : ℤ) : ℝ) * (|2 * (D.b : ℝ) ^ 2 - (D.a2 : ℝ) ^ 2| * D.a3 * D.a6) +
          ((maskAbs D.qs 0 (R01.getD i []) : ℤ) : ℝ) * (|3 * (D.b : ℝ) ^ 2 - (D.a3 : ℝ) ^ 2| * D.a2 * D.a6) +
          ((maskAbs D.qs 0 (R11.getD i []) : ℤ) : ℝ) * (|6 * (D.b : ℝ) ^ 2 - (D.a6 : ℝ) ^ 2| * D.a2 * D.a3) ≤
            D.c * D.a2 * D.a3 * D.a6 := by
        exact_mod_cast hri
      set m2 := ((maskAbs D.qs 0 (R10.getD i []) : ℤ) : ℝ)
      set m3 := ((maskAbs D.qs 0 (R01.getD i []) : ℤ) : ℝ)
      set m6 := ((maskAbs D.qs 0 (R11.getD i []) : ℤ) : ℝ)
      have pa2 : (0 : ℝ) < D.a2 := by exact_mod_cast ha2
      have pa3 : (0 : ℝ) < D.a3 := by exact_mod_cast ha3
      have pa6 : (0 : ℝ) < D.a6 := by exact_mod_cast ha6
      simp only [e, hi, Bool.false_eq_true, ↓reduceIte]
      have t2 := mul_le_mul_of_nonneg_right hb2 hm2
      have t3 := mul_le_mul_of_nonneg_right hb3 hm3
      have t6 := mul_le_mul_of_nonneg_right hb6 hm6
      rw [div_mul_eq_mul_div] at t2 t3 t6
      have u2 : |2 * (D.b : ℝ) ^ 2 - (D.a2 : ℝ) ^ 2| * m2 / D.a2 =
          m2 * (|2 * (D.b : ℝ) ^ 2 - (D.a2 : ℝ) ^ 2| * D.a3 * D.a6) / (D.a2 * D.a3 * D.a6) := by
        field_simp
      have u3 : |3 * (D.b : ℝ) ^ 2 - (D.a3 : ℝ) ^ 2| * m3 / D.a3 =
          m3 * (|3 * (D.b : ℝ) ^ 2 - (D.a3 : ℝ) ^ 2| * D.a2 * D.a6) / (D.a2 * D.a3 * D.a6) := by
        field_simp
      have u6 : |6 * (D.b : ℝ) ^ 2 - (D.a6 : ℝ) ^ 2| * m6 / D.a6 =
          m6 * (|6 * (D.b : ℝ) ^ 2 - (D.a6 : ℝ) ^ 2| * D.a2 * D.a3) / (D.a2 * D.a3 * D.a6) := by
        field_simp
      have hden : (0 : ℝ) < D.a2 * D.a3 * D.a6 := by positivity
      have hfin : (m2 * (|2 * (D.b : ℝ) ^ 2 - (D.a2 : ℝ) ^ 2| * D.a3 * D.a6) +
          m3 * (|3 * (D.b : ℝ) ^ 2 - (D.a3 : ℝ) ^ 2| * D.a2 * D.a6) +
          m6 * (|6 * (D.b : ℝ) ^ 2 - (D.a6 : ℝ) ^ 2| * D.a2 * D.a3)) / (D.a2 * D.a3 * D.a6) ≤
            D.c := by
        rw [div_le_iff₀ hden]
        linarith
      rw [u2] at t2
      rw [u3] at t3
      rw [u6] at t6
      rw [add_div, add_div] at hfin
      linarith
  have hsum := posSemidef_add_of_rowSum_le hApsd hE hrow
  have hb' : (0 : ℝ) < D.b := by exact_mod_cast hb
  have heq : maskRange q ((realMat4 n R00 R10 R01 R11).map ((↑) : ℝ → 𝕜)) =
      ((1 / (D.b : ℝ) : ℝ) : 𝕜) • (A + diagonal (fun i => (e i : 𝕜)) + E) := by
    ext i j
    simp only [maskRange, of_apply, hq, Matrix.smul_apply, Matrix.add_apply, A, E, e, mk, d2, d3,
      d6, map_apply, realMat4, diagonal_apply, smul_eq_mul, ofRows_aRows4 h00 h10 h01 h11 i.2 j.2]
    by_cases hi : D.qs.contains i = true <;> by_cases hj : D.qs.contains j = true <;>
      by_cases hij : i = j <;> simp_all [Fin.val_inj] <;> field_simp <;> ring
  rw [heq]
  exact hsum.smul (by positivity)

end Sound

end NLQC.Math.PsdCertSqrtTwoThree
