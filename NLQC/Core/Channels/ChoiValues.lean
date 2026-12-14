module

public import NLQC.Core.Channels.ChoiTwoQubit
public import NLQC.Core.Unitaries.TwoQubit
public import NLQC.Core.Protocols.DiagonalProtocol
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import NLQC.Math.BinEntropyFormula

@[expose] public section

/-!
# Choi entropies of named two-qubit gates

Closed forms from `choiEntropy_cartanCore`, with `h(p) = binEntropy p / log 2`
the binary entropy in bits:

* `choiEntropy_cartanCore_ab0`: `S(Choi(U(a, b, 0))) = h(cos²a) + h(cos²b)`;
* `choiEntropy_cartanCore_00c`: `S(Choi(U(0, 0, c))) = h(cos²c)`;
* `choiEntropy_cartanCore_quarter_quarter`: `S(Choi(U(π/4, π/4, c))) = 2` for
  every `c` (the fSim family `fSim(π/2, φ)`, e.g. Sycamore, and iSWAP);
* `choiEntropy_controlledPhase`: `S(Choi(diag(1, 1, 1, e^{iθ}))) = h(cos²(θ/4))`;
  controlled-`Z` has `1` (`choiEntropy_controlledZ`).

Certified values (`binEntropy` is increasing on `[0, 1/2]`, and logarithms are
bounded by their Taylor series, `Real.abs_log_sub_add_sum_range_le`):

* controlled-`S` (`θ = π/2`): `0.59 < S(Choi) < 0.61` (`choiEntropy_controlledS_mem`);
* controlled-`T` (`θ = π/4`): `0.22 < S(Choi) < 0.24` (`choiEntropy_controlledT_mem`);
* `U(π/8, π/8, 0)` (√iSWAP up to local unitaries): `1.18 < S < 1.22`;
* `U(π/4, π/8, 0)` (the B gate up to local unitaries): `1.59 < S < 1.61`.
-/

namespace NLQC.Core

open Matrix Real
open scoped Kronecker

/-! ## Closed forms -/

section ClosedForms

theorem one_sub_cos_sq (x : ℝ) : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by
  rw [← Real.sin_sq_add_cos_sq x]; ring

/-- `h(cos²a)` in nats as a sum of `negMulLog`s. -/
theorem binEntropy_cos_sq (x : ℝ) :
    binEntropy (Real.cos x ^ 2) = negMulLog (Real.cos x ^ 2) + negMulLog (Real.sin x ^ 2) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, one_sub_cos_sq]

theorem choiEntropy_cartanCore_ab0 (a b : ℝ) :
    choiEntropy (cartanCore a b 0) =
      (binEntropy (Real.cos a ^ 2) + binEntropy (Real.cos b ^ 2)) / Real.log 2 := by
  rw [choiEntropy_cartanCore, Fin.sum_univ_four, binEntropy_cos_sq, binEntropy_cos_sq]
  simp [cartanWeight, negMulLog_mul]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  congr 1
  linear_combination (negMulLog (Real.cos a ^ 2) + negMulLog (Real.sin a ^ 2)) * hb +
    (negMulLog (Real.cos b ^ 2) + negMulLog (Real.sin b ^ 2)) * ha

theorem choiEntropy_cartanCore_00c (c : ℝ) :
    choiEntropy (cartanCore 0 0 c) = binEntropy (Real.cos c ^ 2) / Real.log 2 := by
  rw [choiEntropy_cartanCore, Fin.sum_univ_four, binEntropy_cos_sq]
  simp [cartanWeight]

theorem choiEntropy_cartanCore_quarter_quarter (c : ℝ) :
    choiEntropy (cartanCore (π / 4) (π / 4) c) = 2 := by
  rw [choiEntropy_cartanCore, Fin.sum_univ_four]
  have hc : Real.cos (π / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hs : Real.sin (π / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have h1 := Real.sin_sq_add_cos_sq c
  have hw : ∀ j, cartanWeight (π / 4) (π / 4) c j = 1 / 4 := by
    intro j
    fin_cases j <;> simp only [cartanWeight, hc, hs] <;> simp <;> linear_combination h1 / 4
  simp only [hw]
  have hq : negMulLog (1 / 4 : ℝ) = Real.log 2 / 2 := by
    rw [negMulLog, show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [hq]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp
  ring

/-- `diag(1, 1, 1, e^{iθ})` is a Cartan core `U(0, 0, θ/4)` up to local unitaries
and a phase. -/
theorem choiEntropy_controlledPhase (θ : ℝ) :
    choiEntropy (controlledPhase θ) = binEntropy (Real.cos (θ / 4) ^ 2) / Real.log 2 := by
  have hθ : θ = 4 * (θ / 4) := by ring
  set α := θ / 4
  rw [hθ, controlledPhase_eq]
  have hZ := pauliZ_isHermitianInvolution
  have hR := cosSinRotation_mem_unitaryGroup_of hZ (-α)
  have he : Complex.exp ((α : ℂ) * Complex.I) • involutionRotation pauliZ (-α) ∈
      unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff'.mp hR,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have hzero : ∀ T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, involutionRotation T 0 = 1 :=
    fun T => by rw [involutionRotation_eq_cos_sin]; simp
  have hcore : involutionRotation pauliZZ α = cartanCore 0 0 α := by
    rw [cartanCore, hzero, hzero, Matrix.one_mul, Matrix.one_mul]
  rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← smul_kronecker, hcore,
    choiEntropy_local _ he hR (one_mem _) (one_mem _), choiEntropy_cartanCore_00c]

theorem controlledZ_eq_controlledPhase : controlledZ = controlledPhase π := by
  ext p q
  simp [controlledZ, controlledPhase, qubitCornerPhase, diagonal_apply, Complex.exp_pi_mul_I]

/-- Controlled-`Z` has Choi entropy `1`. -/
theorem choiEntropy_controlledZ : choiEntropy controlledZ = 1 := by
  rw [controlledZ_eq_controlledPhase, choiEntropy_controlledPhase,
    show π / 4 = π / 4 from rfl]
  have hc : Real.cos (π / 4) ^ 2 = 2⁻¹ := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [hc, binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

end ClosedForms

/-! ## Certified values -/

section Bounds

/-- Taylor bounds for `−log(1 − x)`, `0 ≤ x < 1`. -/
theorem neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤
        -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤
        (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) n
  rw [abs_of_nonneg hx0] at h
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- `binEntropy p = p log(1/p) + (1 − p) log(1/(1 − p))` bounded from the bounds
of the two logarithms. -/
theorem binEntropy_mem_of_log_bounds {p l₁ u₁ l₂ u₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₁ : l₁ ≤ Real.log p⁻¹) (h₁' : Real.log p⁻¹ ≤ u₁)
    (h₂ : l₂ ≤ Real.log (1 - p)⁻¹) (h₂' : Real.log (1 - p)⁻¹ ≤ u₂) :
    p * l₁ + (1 - p) * l₂ ≤ binEntropy p ∧ binEntropy p ≤ p * u₁ + (1 - p) * u₂ := by
  rw [NLQC.Math.binEntropy_eq_mul_log_inv]
  have hq : 0 ≤ 1 - p := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ hp0, mul_le_mul_of_nonneg_left h₁' hp0,
    mul_le_mul_of_nonneg_left h₂ hq, mul_le_mul_of_nonneg_left h₂' hq]

/-- `log(1/p)` for `p = 2^{-k} (1 − x)⁻¹ ...`: rewriting `log(2^k (1 − x))`. -/
theorem log_two_pow_mul_one_sub (k : ℕ) {x : ℝ} (hx : x < 1) :
    Real.log (2 ^ k * (1 - x)) = k * Real.log 2 + Real.log (1 - x) := by
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]

theorem binEntropy_lower_0145 : 0.59 * Real.log 2 < binEntropy 0.145 := by
  have e1 : Real.log (0.145 : ℝ)⁻¹ = 3 * Real.log 2 + Real.log (25 / 29) := by
    rw [show (0.145 : ℝ)⁻¹ = 2 ^ 3 * (25 / 29) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]; push_cast; ring
  have e2 : Real.log (1 - (0.145 : ℝ))⁻¹ = -Real.log (171 / 200) := by
    rw [Real.log_inv]; norm_num
  obtain ⟨-, a1⟩ := neg_log_one_sub_bounds (x := 4 / 29) (by norm_num) (by norm_num) 8
  obtain ⟨a2, -⟩ := neg_log_one_sub_bounds (x := 0.145) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at a1 a2
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have b := (binEntropy_mem_of_log_bounds (p := 0.145) (by norm_num) (by norm_num)
    (le_of_eq e1.symm) (le_of_eq e1) (le_of_eq e2.symm) (le_of_eq e2)).1
  norm_num at b hl hu ⊢
  linarith

theorem binEntropy_upper_0148 : binEntropy 0.148 < 0.61 * Real.log 2 := by
  have e1 : Real.log (0.148 : ℝ)⁻¹ = 3 * Real.log 2 + Real.log (125 / 148) := by
    rw [show (0.148 : ℝ)⁻¹ = 2 ^ 3 * (125 / 148) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]; push_cast; ring
  have e2 : Real.log (1 - (0.148 : ℝ))⁻¹ = -Real.log (213 / 250) := by
    rw [Real.log_inv]; norm_num
  obtain ⟨a1, -⟩ := neg_log_one_sub_bounds (x := 23 / 148) (by norm_num) (by norm_num) 8
  obtain ⟨-, a2⟩ := neg_log_one_sub_bounds (x := 0.148) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at a1 a2
  have hu := Real.log_two_lt_d9
  have hl := Real.log_two_gt_d9
  have b := (binEntropy_mem_of_log_bounds (p := 0.148) (by norm_num) (by norm_num)
    (le_of_eq e1.symm) (le_of_eq e1) (le_of_eq e2.symm) (le_of_eq e2)).2
  norm_num at b hu hl ⊢
  linarith

theorem binEntropy_lower_0037 : 0.22 * Real.log 2 < binEntropy 0.037 := by
  have e1 : Real.log (0.037 : ℝ)⁻¹ = 5 * Real.log 2 + Real.log (125 / 148) := by
    rw [show (0.037 : ℝ)⁻¹ = 2 ^ 5 * (125 / 148) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]; push_cast; ring
  have e2 : Real.log (1 - (0.037 : ℝ))⁻¹ = -Real.log (963 / 1000) := by
    rw [Real.log_inv]; norm_num
  obtain ⟨-, a1⟩ := neg_log_one_sub_bounds (x := 23 / 148) (by norm_num) (by norm_num) 8
  obtain ⟨a2, -⟩ := neg_log_one_sub_bounds (x := 0.037) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at a1 a2
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have b := (binEntropy_mem_of_log_bounds (p := 0.037) (by norm_num) (by norm_num)
    (le_of_eq e1.symm) (le_of_eq e1) (le_of_eq e2.symm) (le_of_eq e2)).1
  norm_num at b hl hu ⊢
  linarith

theorem binEntropy_upper_0039 : binEntropy 0.039 < 0.24 * Real.log 2 := by
  have e1 : Real.log (0.039 : ℝ)⁻¹ = 5 * Real.log 2 + Real.log (125 / 156) := by
    rw [show (0.039 : ℝ)⁻¹ = 2 ^ 5 * (125 / 156) by norm_num, Real.log_mul (by norm_num)
      (by norm_num), Real.log_pow]; push_cast; ring
  have e2 : Real.log (1 - (0.039 : ℝ))⁻¹ = -Real.log (961 / 1000) := by
    rw [Real.log_inv]; norm_num
  obtain ⟨a1, -⟩ := neg_log_one_sub_bounds (x := 31 / 156) (by norm_num) (by norm_num) 8
  obtain ⟨-, a2⟩ := neg_log_one_sub_bounds (x := 0.039) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at a1 a2
  have hu := Real.log_two_lt_d9
  have hl := Real.log_two_gt_d9
  have b := (binEntropy_mem_of_log_bounds (p := 0.039) (by norm_num) (by norm_num)
    (le_of_eq e1.symm) (le_of_eq e1) (le_of_eq e2.symm) (le_of_eq e2)).2
  norm_num at b hu hl ⊢
  linarith

/-- `binEntropy` is monotone on `[0, 1/2]`. -/
theorem binEntropy_le_of_le {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1 / 2) :
    binEntropy p ≤ binEntropy q :=
  binEntropy_strictMonoOn.monotoneOn ⟨hp, by linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hpq

/-- `0.59 log 2 < h(cos²(π/8)) < 0.61 log 2` (nats). -/
theorem binEntropy_cos_sq_pi_div_eight_mem :
    0.59 * Real.log 2 < binEntropy (Real.cos (π / 8) ^ 2) ∧
      binEntropy (Real.cos (π / 8) ^ 2) < 0.61 * Real.log 2 := by
  have hc : Real.cos (π / 8) ^ 2 = 1 - (2 - √2) / 4 := by
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : (1.408 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < (1.42 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [hc, binEntropy_one_sub]
  constructor
  · exact binEntropy_lower_0145.trans_le
      (binEntropy_le_of_le (by norm_num) (by linarith) (by linarith))
  · exact (binEntropy_le_of_le (by linarith) (by linarith) (by norm_num)).trans_lt
      binEntropy_upper_0148

/-- `0.22 log 2 < h(cos²(π/16)) < 0.24 log 2` (nats). -/
theorem binEntropy_cos_sq_pi_div_sixteen_mem :
    0.22 * Real.log 2 < binEntropy (Real.cos (π / 16) ^ 2) ∧
      binEntropy (Real.cos (π / 16) ^ 2) < 0.24 * Real.log 2 := by
  have hc : Real.cos (π / 16) ^ 2 = 1 - (2 - √(2 + √2)) / 4 := by
    rw [Real.cos_pi_div_sixteen, div_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : (1.400336 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √2 < (1.429904 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (1.844 : ℝ) < √(2 + √2) := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  have h4 : √(2 + √2) < (1.852 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
  rw [hc, binEntropy_one_sub]
  constructor
  · exact binEntropy_lower_0037.trans_le
      (binEntropy_le_of_le (by norm_num) (by linarith) (by linarith))
  · exact (binEntropy_le_of_le (by linarith) (by linarith) (by norm_num)).trans_lt
      binEntropy_upper_0039

theorem div_log_two_mem {x a b : ℝ} (h : a * Real.log 2 < x ∧ x < b * Real.log 2) :
    a < x / Real.log 2 ∧ x / Real.log 2 < b := by
  have h2 := Real.log_pos one_lt_two
  exact ⟨(lt_div_iff₀ h2).2 h.1, (div_lt_iff₀ h2).2 h.2⟩

/-- **Controlled-`S`**: `0.59 < S(Choi) < 0.61`. -/
theorem choiEntropy_controlledS_mem :
    0.59 < choiEntropy (controlledPhase (π / 2)) ∧
      choiEntropy (controlledPhase (π / 2)) < 0.61 := by
  rw [choiEntropy_controlledPhase, show π / 2 / 4 = π / 8 by ring]
  exact div_log_two_mem binEntropy_cos_sq_pi_div_eight_mem

/-- **Controlled-`T`**: `0.22 < S(Choi) < 0.24`. -/
theorem choiEntropy_controlledT_mem :
    0.22 < choiEntropy (controlledPhase (π / 4)) ∧
      choiEntropy (controlledPhase (π / 4)) < 0.24 := by
  rw [choiEntropy_controlledPhase, show π / 4 / 4 = π / 16 by ring]
  exact div_log_two_mem binEntropy_cos_sq_pi_div_sixteen_mem

/-- **`U(π/8, π/8, 0)`** (√iSWAP up to local unitaries): `1.18 < S(Choi) < 1.22`. -/
theorem choiEntropy_cartanCore_eighth_eighth_mem :
    1.18 < choiEntropy (cartanCore (π / 8) (π / 8) 0) ∧
      choiEntropy (cartanCore (π / 8) (π / 8) 0) < 1.22 := by
  rw [choiEntropy_cartanCore_ab0]
  obtain ⟨h1, h2⟩ := binEntropy_cos_sq_pi_div_eight_mem
  exact div_log_two_mem ⟨by linarith, by linarith⟩

/-- **`U(π/4, π/8, 0)`** (the B gate up to local unitaries): `1.59 < S(Choi) < 1.61`. -/
theorem choiEntropy_cartanCore_quarter_eighth_mem :
    1.59 < choiEntropy (cartanCore (π / 4) (π / 8) 0) ∧
      choiEntropy (cartanCore (π / 4) (π / 8) 0) < 1.61 := by
  rw [choiEntropy_cartanCore_ab0]
  have hc : Real.cos (π / 4) ^ 2 = 2⁻¹ := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rw [hc, binEntropy_two_inv]
  obtain ⟨h1, h2⟩ := binEntropy_cos_sq_pi_div_eight_mem
  exact div_log_two_mem ⟨by linarith, by linarith⟩

end Bounds

end NLQC.Core
