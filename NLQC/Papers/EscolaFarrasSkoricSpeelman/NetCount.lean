module

public import NLQC.Core.Workspace.RandomWorkspaceCounting

@[expose] public section

/-!
# Net size and failure probability for the committed parallel protocol
-/

namespace NLQC.Papers.EscolaFarrasSkoricSpeelman

open NLQC.Core.BoundedWorkspace Real

/-- `ln 13 ≤ 8/3` (`13³ = 2197 ≤ e⁸`). -/
theorem log_thirteen_le : Real.log 13 ≤ 8 / 3 := by
  have h : Real.log 2197 ≤ 8 := by
    exact_mod_cast log_le_of_le_exp_one_pow (by norm_num) 8 (by norm_num)
  have h3 : Real.log 2197 = 3 * Real.log 13 := by
    rw [show (2197 : ℝ) = 13 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

/-- **The arithmetic of `thm:main` is correct.** For `1 ≤ k ≤ m < n`, `2^(-k/4) ≤ ε ≤ 1` and
`4q ≤ n - k/4 - log₂ n - 7`, the printed count
`ln|𝒩| ≤ 2 · 2^m d² Λ + 2N (d² (m ln 2 + ln(q + 1)) + 2 d⁴ Λ)` (`eq:netcount`, `Λ = ln(1 + 12/ε)`,
`N = 2^n`, `d = 2^q`) satisfies `ln|𝒩| - εN²/3 ≤ -n ln 2`, so the failure probability of
`lem:uniform` is at most `2^(-n)`. -/
theorem thm_main_arith {n q k m : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m < n)
    (hε1 : ε ≤ 1) (hεk : (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ ε)
    (hcond : 4 * (q : ℝ) ≤ n - k / 4 - Real.logb 2 n - 7) :
    2 * 2 ^ m * ((2 : ℝ) ^ q) ^ 2 * Real.log (1 + 12 / ε) +
        2 * 2 ^ n * (((2 : ℝ) ^ q) ^ 2 * (m * Real.log 2 + Real.log (q + 1)) +
          2 * ((2 : ℝ) ^ q) ^ 4 * Real.log (1 + 12 / ε)) - ε * ((2 : ℝ) ^ n) ^ 2 / 3 ≤
      -(n * Real.log 2) := by
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hεk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hq4 : 4 * (q : ℝ) ≤ n := by linarith
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
  have hl2 : Real.log 2 < 5 / 7 := by linarith [Real.log_two_lt_d9]
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℝ := 2 ^ n with hN
  set d2 : ℝ := ((2 : ℝ) ^ q) ^ 2
  set d4 : ℝ := ((2 : ℝ) ^ q) ^ 4
  set Λ := Real.log (1 + 12 / ε)
  -- `Λ ≤ ln 13 + (k/4) ln 2`
  have hΛ : Λ ≤ Real.log 13 + k / 4 * Real.log 2 := by
    have h1 : 1 + 12 / ε ≤ 13 / ε := by
      have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
      have e : 13 / ε = 1 / ε + 12 / ε := by ring
      linarith
    have h2 : Real.log (1 + 12 / ε) ≤ Real.log (13 / ε) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (13 / ε) = Real.log 13 - Real.log ε :=
      Real.log_div (by norm_num) hε0.ne'
    have h4 : -(k / 4 * Real.log 2) ≤ Real.log ε := by
      have := Real.log_le_log (by positivity) hεk
      rw [Real.log_rpow (by norm_num)] at this
      linarith
    linarith
  have hΛ0 : 0 ≤ Λ := by
    have : 0 < 12 / ε := by positivity
    exact Real.log_nonneg (by linarith)
  -- `N ≥ 128 n d⁴ / ε`
  have hNε : 128 * n * d4 ≤ N * ε := by
    have hlog : Real.logb 2 n ≤ n - 4 * q - k / 4 - 7 := by linarith
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - 4 * q - k / 4 - 7) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hn0).mp hlog
    have hsplit : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ ((n : ℝ) - 4 * q - k / 4 - 7) *
        (2 : ℝ) ^ ((4 * q : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 4) * (2 : ℝ) ^ (7 : ℝ) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hd4 : (2 : ℝ) ^ ((4 * q : ℕ) : ℝ) = d4 := by
      rw [Real.rpow_natCast, pow_mul, ← pow_mul, mul_comm, pow_mul]
    have h7 : (2 : ℝ) ^ (7 : ℝ) = 128 := by norm_num
    have hk4 : (2 : ℝ) ^ ((k : ℝ) / 4) * ε ≥ 1 := by
      have : (2 : ℝ) ^ ((k : ℝ) / 4) * (2 : ℝ) ^ (-(k : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        ring_nf
        exact Real.rpow_zero 2
      have hpos : 0 < (2 : ℝ) ^ ((k : ℝ) / 4) := by positivity
      nlinarith
    have hN' : N = (2 : ℝ) ^ (n : ℝ) := by rw [hN, Real.rpow_natCast]
    rw [hd4, h7] at hsplit
    have hd40 : 0 < d4 := by positivity
    have hpos : 0 < (2 : ℝ) ^ ((k : ℝ) / 4) := by positivity
    rw [hN', hsplit]
    calc 128 * n * d4 = n * (128 * d4) * 1 := by ring
      _ ≤ n * (128 * d4) * ((2 : ℝ) ^ ((k : ℝ) / 4) * ε) :=
          mul_le_mul_of_nonneg_left hk4 (by positivity)
      _ ≤ (2 : ℝ) ^ ((n : ℝ) - 4 * q - k / 4 - 7) * (128 * d4) * ((2 : ℝ) ^ ((k : ℝ) / 4) * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
            (by positivity)
      _ = _ := by ring
  -- the count is at most `N d⁴ (6Λ + 2m ln 2 + 2q) ≤ 19 n N d⁴`
  have h2m : (2 : ℝ) ^ m ≤ N := pow_le_pow_right₀ (by norm_num) hmn.le
  have hd24 : d2 ≤ d4 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    exact pow_le_pow_right₀ this (by norm_num)
  have hd20 : 0 ≤ d2 := by positivity
  have hlogq : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by positivity)
    linarith
  have hlogq0 : 0 ≤ Real.log (q + 1) := by
    have : (0 : ℝ) ≤ q := by positivity
    exact Real.log_nonneg (by linarith)
  have hN0 : 0 < N := by positivity
  have hcount : 2 * 2 ^ m * d2 * Λ + 2 * N * (d2 * (m * Real.log 2 + Real.log (q + 1)) +
      2 * d4 * Λ) ≤ N * d4 * (6 * Λ + 2 * m * Real.log 2 + 2 * q) := by
    have e1 : 2 * 2 ^ m * d2 * Λ ≤ 2 * N * d4 * Λ := by
      have : (2 : ℝ) ^ m * d2 ≤ N * d4 := mul_le_mul h2m hd24 hd20 hN0.le
      nlinarith
    have e2 : d2 * (m * Real.log 2 + Real.log (q + 1)) ≤ d4 * (m * Real.log 2 + q) := by
      have hm0 : (0 : ℝ) ≤ m * Real.log 2 := by positivity
      have : m * Real.log 2 + Real.log (q + 1) ≤ m * Real.log 2 + q := by linarith
      exact mul_le_mul hd24 this (by positivity) (by positivity)
    have e2' := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * N)
    have e3 : N * d4 * (6 * Λ + 2 * m * Real.log 2 + 2 * q) =
        2 * N * d4 * Λ + 2 * N * (d4 * (m * Real.log 2 + q)) + 4 * N * d4 * Λ := by ring
    have e4 : 2 * N * (d2 * (m * Real.log 2 + Real.log (q + 1)) + 2 * d4 * Λ) =
        2 * N * (d2 * (m * Real.log 2 + Real.log (q + 1))) + 4 * N * d4 * Λ := by ring
    rw [e3, e4]
    linarith
  have hbr : 6 * Λ + 2 * m * Real.log 2 + 2 * q ≤ 19 * n := by
    have h13 := log_thirteen_le
    have hk2 : (k : ℝ) * Real.log 2 ≤ n * (5 / 7) := mul_le_mul hkn hl2.le hl2'.le hn0.le
    have hm2 : (m : ℝ) * Real.log 2 ≤ n * (5 / 7) := mul_le_mul hmn' hl2.le hl2'.le hn0.le
    have : 6 * Λ ≤ 16 + 3 / 2 * (k * Real.log 2) := by linarith
    linarith
  have hd40 : 0 < d4 := by positivity
  have h19 : N * d4 * (6 * Λ + 2 * m * Real.log 2 + 2 * q) ≤ 19 / 128 * ε * N ^ 2 := by
    calc N * d4 * (6 * Λ + 2 * m * Real.log 2 + 2 * q) ≤ N * d4 * (19 * n) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = 19 / 128 * N * (128 * n * d4) := by ring
      _ ≤ 19 / 128 * N * (N * ε) := mul_le_mul_of_nonneg_left hNε (by positivity)
      _ = 19 / 128 * ε * N ^ 2 := by ring
  -- `ε N² ≥ 128 n ≥ 6 n ln 2`
  have hεN : 6 * n * Real.log 2 ≤ ε * N ^ 2 := by
    have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
    have hd41 : 1 ≤ d4 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h1 : 128 * n ≤ N * ε := by
      have := mul_le_mul_of_nonneg_left hd41 (by positivity : (0 : ℝ) ≤ 128 * n)
      linarith
    have h2 : 128 * n * 1 ≤ N * ε * N :=
      mul_le_mul h1 hN1 zero_le_one (by positivity)
    have h3 : n * Real.log 2 ≤ n * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hn0.le
    have e : ε * N ^ 2 = N * ε * N := by ring
    rw [e]
    linarith
  have hfin := hcount.trans h19
  have hpos : 0 ≤ ε * N ^ 2 := by positivity
  linarith

end NLQC.Papers.EscolaFarrasSkoricSpeelman
