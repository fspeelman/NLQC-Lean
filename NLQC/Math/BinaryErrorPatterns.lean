module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import NLQC.Math.BinEntropyFormula

@[expose] public section

/-!
# Binary error patterns of bounded weight

The error patterns `k : Fin n → Fin 2` of Hamming weight at most `r` (`errorPatterns n r`).
For `0 < γ ≤ 1/2` and `r ≤ γ n` there are at most `exp(n h(γ))` of them, `h = Real.binEntropy`
the binary entropy in nats (`card_errorPatterns_le_exp_binEntropy`); in bits this is the familiar
`2^{n h₂(γ)}`. Proof: `Σ_k γ^{|k|} (1 - γ)^{n - |k|} = 1` (`sum_errorWeight`) and every pattern
of weight `≤ γ n` has weight `γ^{|k|} (1 - γ)^{n - |k|} ≥ exp(-n h(γ))`
(`exp_neg_mul_binEntropy_le_errorWeight`).
-/

namespace NLQC.Math

open Finset Real

variable {n : ℕ}

/-- The error patterns of Hamming weight at most `r`. -/
def errorPatterns (n r : ℕ) : Finset (Fin n → Fin 2) :=
  univ.filter fun k => hammingNorm k ≤ r

theorem mem_errorPatterns {r : ℕ} {k : Fin n → Fin 2} :
    k ∈ errorPatterns n r ↔ hammingNorm k ≤ r := by
  simp [errorPatterns]

theorem zero_mem_errorPatterns (r : ℕ) : (0 : Fin n → Fin 2) ∈ errorPatterns n r := by
  simp [errorPatterns]

theorem errorPatterns_zero : errorPatterns n 0 = {0} := by
  ext k
  simp [errorPatterns]

/-- The weight `γ^{|k|} (1 - γ)^{n - |k|}` of an error pattern, as a product over positions. -/
noncomputable def errorWeight (γ : ℝ) (k : Fin n → Fin 2) : ℝ :=
  ∏ i, if k i = 0 then 1 - γ else γ

/-- **The weights sum to one**: `Σ_k γ^{|k|} (1 - γ)^{n - |k|} = (γ + (1 - γ))^n = 1`. -/
theorem sum_errorWeight (γ : ℝ) : ∑ k : Fin n → Fin 2, errorWeight γ k = 1 := by
  simp only [errorWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) => if b = 0 then 1 - γ else γ)]
  simp [Fin.sum_univ_two]

theorem errorWeight_eq (γ : ℝ) (k : Fin n → Fin 2) :
    errorWeight γ k = γ ^ hammingNorm k * (1 - γ) ^ (n - hammingNorm k) := by
  rw [errorWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => k i = 0)
  have h2 : hammingNorm k = #(univ.filter fun i => ¬k i = 0) := by simp [hammingNorm]
  simp only [card_univ, Fintype.card_fin] at h
  omega

theorem errorWeight_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : Fin n → Fin 2) :
    0 ≤ errorWeight γ k :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

/-- **Every pattern of weight `≤ γ n` has weight at least `exp(-n h(γ))`** (`0 < γ ≤ 1/2`). -/
theorem exp_neg_mul_binEntropy_le_errorWeight {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    {k : Fin n → Fin 2} (hk : (hammingNorm k : ℝ) ≤ γ * n) :
    exp (-(n * binEntropy γ)) ≤ errorWeight γ k := by
  have hγ1 : 0 < 1 - γ := by linarith
  have hkn : hammingNorm k ≤ n := by
    simpa using (hammingNorm_le_card_fintype (x := k))
  rw [errorWeight_eq]
  have hpos : 0 < γ ^ hammingNorm k * (1 - γ) ^ (n - hammingNorm k) := by positivity
  rw [← exp_log hpos, exp_le_exp, log_mul (by positivity) (by positivity), log_pow, log_pow,
    Nat.cast_sub hkn, NLQC.Math.binEntropy_eq_mul_log_inv, log_inv, log_inv]
  have hlog : log γ ≤ log (1 - γ) := log_le_log hγ0 (by linarith)
  set j : ℝ := (hammingNorm k : ℝ)
  have : 0 ≤ (γ * n - j) * (log (1 - γ) - log γ) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Volume of a Hamming ball**: for `0 < γ ≤ 1/2` and `r ≤ γ n`, at most `exp(n h(γ))` binary
error patterns have weight at most `r` (`2^{n h₂(γ)}` in bits). -/
theorem card_errorPatterns_le_exp_binEntropy {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) {r : ℕ}
    (hr : (r : ℝ) ≤ γ * n) : ((errorPatterns n r).card : ℝ) ≤ exp (n * binEntropy γ) := by
  have h1 : ((errorPatterns n r).card : ℝ) * exp (-(n * binEntropy γ)) ≤ 1 := by
    calc ((errorPatterns n r).card : ℝ) * exp (-(n * binEntropy γ))
        = ∑ _k ∈ errorPatterns n r, exp (-(n * binEntropy γ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ errorPatterns n r, errorWeight γ k := by
          refine sum_le_sum fun k hk => exp_neg_mul_binEntropy_le_errorWeight hγ0 hγ ?_
          have := mem_errorPatterns.mp hk
          exact (Nat.cast_le.mpr this).trans hr
      _ ≤ ∑ k : Fin n → Fin 2, errorWeight γ k :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
            errorWeight_nonneg hγ0.le (by linarith) k
      _ = 1 := sum_errorWeight γ
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h1
  exact h1

end NLQC.Math
