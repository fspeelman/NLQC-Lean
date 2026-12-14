module

public import NLQC.Papers.PauwelsPauliOrbits.Localizability
public import NLQC.Math.PhasePolynomial

@[expose] public section

/-!
# Pauwels et al.: two-qubit tetrahedral bases and their localization levels
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math NLQC.Core NLQC Complex

/-! ### Bell basis and the two-qubit fiducial -/

theorem zmod_two_sum (f : ZMod 2 → ℂ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

theorem stdAddChar_neg_zmod_two (t : ZMod 2) :
    (ZMod.stdAddChar (-t) : ℂ) = ZMod.stdAddChar t := by
  rw [ZMod.neg_eq_self_mod_two]

/-- **The Bell basis** (`eq:Bellbasis`): `Φ_{z,x}(y) = [y₀ - y₁ = z] (-1)^{x y₁}/√2`. -/
theorem eigenvec_two (h y : Fin 2 → ZMod 2) :
    eigenvec 2 1 h y = (if y 0 - y 1 = h 0 then 1 else 0) *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(h 1 * y 1))) := by
  rw [eigenvec_apply, Fin.prod_univ_one]
  rfl

theorem card_two_qubits : (Fintype.card (Fin (1 + 1) → ZMod 2) : ℝ) = 4 := by
  rw [Fintype.card_fun, ZMod.card]
  norm_num

/-- `ψ_D(y) = (2√2)⁻¹ (d(y₀ - y₁, 0) + (-1)^{y₁} d(y₀ - y₁, 1))`. -/
theorem fiducial_two (dv : (Fin 2 → ZMod 2) → ℂ) (y : Fin 2 → ZMod 2) :
    fiducial 2 1 dv y = ((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ *
      (dv ![y 0 - y 1, 0] + ZMod.stdAddChar (y 1) * dv ![y 0 - y 1, 1]) := by
  rw [fiducial_eq_sum, card_two_qubits, show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, eigenvec_two]
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Finset.sum_eq_single (y 0 - y 1)]
  · rw [zmod_two_sum]
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, stdAddChar_neg_zmod_two]
    push_cast
    ring
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right (Ne.symm hb), zero_mul, mul_zero]
  · simp

/-! ### Two-qubit Clifford levels -/

/-- The criterion of `NLQC.Math.phaseGate_mem_cliffordLevel_iff` for two qubits. -/
theorem phaseGate_two_mem_iff (φ : (Fin 2 → ZMod 2) → ℝ) (k : ℕ) :
    phaseGate φ ∈ cliffordLevel 2 (Fin 2) k ↔
      (∃ n : ℤ, 2 ^ (k + 1) * (φ ![1, 0] - φ ![0, 0]) = n) ∧
      (∃ n : ℤ, 2 ^ (k + 1) * (φ ![0, 1] - φ ![0, 0]) = n) ∧
      (∃ n : ℤ, 2 ^ k * (φ ![1, 1] - φ ![1, 0] - φ ![0, 1] + φ ![0, 0]) = n) := by
  have hind0 : ind (∅ : Finset (Fin 2)) = ![0, 0] := by
    funext i; fin_cases i <;> rfl
  have hind1 : ind ({0} : Finset (Fin 2)) = ![1, 0] := by
    funext i; fin_cases i <;> rfl
  have hind2 : ind ({1} : Finset (Fin 2)) = ![0, 1] := by
    funext i; fin_cases i <;> rfl
  have hind3 : ind (insert 0 {1} : Finset (Fin 2)) = ![1, 1] := by
    funext i; fin_cases i <;> rfl
  have hm0 : moebius φ {0} = φ ![1, 0] - φ ![0, 0] := by
    have hp : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
    rw [moebius, hp, Finset.sum_insert (by decide), Finset.sum_singleton, hind0, hind1]
    simp only [Finset.card_empty, Finset.card_singleton]
    norm_num
    ring
  have hm1 : moebius φ {1} = φ ![0, 1] - φ ![0, 0] := by
    have hp : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    rw [moebius, hp, Finset.sum_insert (by decide), Finset.sum_singleton, hind0, hind2]
    simp only [Finset.card_empty, Finset.card_singleton]
    norm_num
    ring
  have hmu : moebius φ Finset.univ = φ ![1, 1] - φ ![1, 0] - φ ![0, 1] + φ ![0, 0] := by
    have hp : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, insert 0 {1}} := by
      decide
    have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    have hc3 : (insert 0 {1} : Finset (Fin 2)).card = 2 := by decide
    rw [moebius, hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hind0, hind1, hind2, hind3, hc, hc3]
    simp only [Finset.card_empty, Finset.card_singleton]
    norm_num
    ring
  rw [phaseGate_mem_cliffordLevel_iff]
  have hcases : ∀ T : Finset (Fin 2), T.Nonempty → T = {0} ∨ T = {1} ∨ T = Finset.univ := by
    decide
  constructor
  · intro h
    obtain ⟨n0, h0⟩ := h {0} (Finset.singleton_nonempty 0)
    obtain ⟨n1, h1⟩ := h {1} (Finset.singleton_nonempty 1)
    obtain ⟨n2, h2⟩ := h Finset.univ Finset.univ_nonempty
    rw [hm0, Finset.card_singleton, show k + 2 - 1 = k + 1 by omega] at h0
    rw [hm1, Finset.card_singleton, show k + 2 - 1 = k + 1 by omega] at h1
    rw [hmu, Finset.card_univ, Fintype.card_fin, show k + 2 - 2 = k by omega] at h2
    exact ⟨⟨n0, h0⟩, ⟨n1, h1⟩, ⟨n2, h2⟩⟩
  · rintro ⟨⟨n0, h0⟩, ⟨n1, h1⟩, ⟨n2, h2⟩⟩ T hT
    rcases hcases T hT with rfl | rfl | rfl
    · exact ⟨n0, by rw [hm0, Finset.card_singleton, show k + 2 - 1 = k + 1 by omega, h0]⟩
    · exact ⟨n1, by rw [hm1, Finset.card_singleton, show k + 2 - 1 = k + 1 by omega, h1]⟩
    · exact ⟨n2, by rw [hmu, Finset.card_univ, Fintype.card_fin, show k + 2 - 2 = k by omega,
        h2]⟩

theorem exists_int_two_pow_mul_odd_div_iff {j : ℤ} (hj : Odd j) (k p : ℕ) :
    (∃ n : ℤ, (2 : ℝ) ^ k * ((j : ℝ) / 2 ^ p) = n) ↔ p ≤ k := by
  rw [exists_int_iff_dvd]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ : ∃ r, p = k + (r + 1) := ⟨p - k - 1, by omega⟩
    rw [hr, pow_add] at h
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero k two_ne_zero)).mp h
    have : (2 : ℤ) ∣ j := (dvd_pow_self 2 (Nat.succ_ne_zero r)).trans h2
    obtain ⟨m, hm⟩ := hj
    omega
  · intro h
    exact (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)

/-! ### The EJM family `eq:cyril-family` -/

/-- `t = θ/(2π) + 1/4`, so that `α₁₁ = θ + π/2 = 2π t`. -/
noncomputable def tTheta (θ : ℝ) : ℝ := θ / (2 * Real.pi) + 1 / 4

/-- The phases `α/2π` of `eq:cyril-family-phases`: `φ(z, x) = -z/4 + x/4 + t z x`, i.e.
`α = (0, π/2, -π/2, θ + π/2)` at `(z, x) = (0,0), (0,1), (1,0), (1,1)`. -/
noncomputable def phiTheta (θ : ℝ) : (Fin 2 → ZMod 2) → ℝ :=
  fun y => -(1 / 4) * bit (y 0) + 1 / 4 * bit (y 1) + tTheta θ * (bit (y 0) * bit (y 1))

/-- The diagonal phase gate `D_α = diag(1, e^{iπ/2}, e^{-iπ/2}, e^{i(θ + π/2)})`. -/
noncomputable def dTheta (θ : ℝ) : (Fin 2 → ZMod 2) → ℂ := fun h => expPhase (phiTheta θ h)

theorem phaseGate_phiTheta (θ : ℝ) : phaseGate (phiTheta θ) = diagonal (dTheta θ) := rfl

theorem phiTheta_values (θ : ℝ) :
    phiTheta θ ![0, 0] = 0 ∧ phiTheta θ ![0, 1] = 1 / 4 ∧ phiTheta θ ![1, 0] = -(1 / 4) ∧
      phiTheta θ ![1, 1] = tTheta θ := by
  simp only [phiTheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    bit_zero, bit_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem expPhase_eq_exp (t : ℝ) : expPhase t = Complex.exp ((2 * Real.pi * t : ℝ) * I) := by
  rw [expPhase]
  congr 1
  push_cast
  ring

theorem expPhase_quarter : expPhase (1 / 4) = I := by
  rw [expPhase_eq_exp, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem expPhase_neg_quarter : expPhase (-(1 / 4)) = -I := by
  rw [← star_expPhase, expPhase_quarter, Complex.star_def, Complex.conj_I]

theorem expPhase_tTheta (θ : ℝ) : expPhase (tTheta θ) = I * Complex.exp (θ * I) := by
  rw [tTheta, expPhase_add, expPhase_quarter, expPhase_eq_exp]
  have : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by
    field_simp
  rw [this, mul_comm]

/-- `dTheta = (1, i, -i, i e^{iθ})` on `(0,0), (0,1), (1,0), (1,1)` (`eq:cyril-family-phases`). -/
theorem dTheta_values (θ : ℝ) :
    dTheta θ ![0, 0] = 1 ∧ dTheta θ ![0, 1] = I ∧ dTheta θ ![1, 0] = -I ∧
      dTheta θ ![1, 1] = I * Complex.exp (θ * I) := by
  obtain ⟨h0, h1, h2, h3⟩ := phiTheta_values θ
  simp only [dTheta, h0, h1, h2, h3, expPhase_zero, expPhase_quarter, expPhase_neg_quarter,
    expPhase_tTheta, and_self]

/-- **The paper's vector** `eq:cyril-family`:
`½ [e^{iπ/4}, -i(1 + e^{iθ})/√2, -i(1 - e^{iθ})/√2, e^{-iπ/4}]` on `00, 01, 10, 11`. -/
noncomputable def cyrilVec (θ : ℝ) : (Fin 2 → ZMod 2) → ℂ := fun y =>
  (1 / 2 : ℂ) * if y 0 = 0 then
    (if y 1 = 0 then Complex.exp (Real.pi / 4 * I)
      else -I * (1 + Complex.exp (θ * I)) / ((Real.sqrt 2 : ℝ) : ℂ))
  else
    (if y 1 = 0 then -I * (1 - Complex.exp (θ * I)) / ((Real.sqrt 2 : ℝ) : ℂ)
      else Complex.exp (-(Real.pi / 4) * I))

theorem sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

theorem exp_pi_div_four_mul_I :
    Complex.exp (Real.pi / 4 * I) = (1 + I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    eq_div_iff sqrt_two_ne_zero]
  push_cast
  linear_combination (1 + I) / 2 * sqrt_two_mul_self

theorem exp_neg_pi_div_four_mul_I :
    Complex.exp (-(Real.pi / 4) * I) = (1 - I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [show (-(Real.pi / 4) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, eq_div_iff sqrt_two_ne_zero]
  push_cast
  linear_combination (1 - I) / 2 * sqrt_two_mul_self

/-- **`eq:cyril-family` is the normal-form fiducial of `eq:cyril-family-phases`.** -/
theorem fiducial_dTheta (θ : ℝ) : fiducial 2 1 (dTheta θ) = cyrilVec θ := by
  obtain ⟨d0, d1, d2, d3⟩ := dTheta_values θ
  have h2 := sqrt_two_ne_zero
  have hchi1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    rw [stdAddChar_zmod_two]
    rfl
  funext y
  rw [fiducial_two, cyrilVec]
  rcases zmod_two_cases (y 0) with hy0 | hy0 <;> rcases zmod_two_cases (y 1) with hy1 | hy1 <;>
    simp only [hy0, hy1, sub_self, sub_zero, zero_sub, show (-1 : ZMod 2) = 1 from rfl,
      show (1 : ZMod 2) ≠ 0 from one_ne_zero, ↓reduceIte, AddChar.map_zero_eq_one, hchi1,
      d0, d1, d2, d3, exp_pi_div_four_mul_I, exp_neg_pi_div_four_mul_I] <;>
    field_simp <;> ring

/-- **The EJM family gives an orthonormal basis for every `θ`.** -/
theorem orbitU_cyrilVec_mem_unitaryGroup (θ : ℝ) :
    orbitU 2 1 (cyrilVec θ) ∈ unitaryGroup (Fin (1 + 1) → ZMod 2) ℂ := by
  rw [← fiducial_dTheta]
  exact (orbitU_mem_unitaryGroup_iff _).mpr ⟨dTheta θ, isUnimodular_expPhase _, rfl⟩

theorem phaseGate_phiTheta_mem_iff (θ : ℝ) (k : ℕ) :
    phaseGate (phiTheta θ) ∈ cliffordLevel 2 (Fin 2) k ↔
      1 ≤ k ∧ ∃ n : ℤ, 2 ^ k * tTheta θ = n := by
  obtain ⟨h0, h1, h2, h3⟩ := phiTheta_values θ
  rw [phaseGate_two_mem_iff, h0, h1, h2, h3]
  have hq : (∃ n : ℤ, (2 : ℝ) ^ (k + 1) * (1 / 4 - 0) = n) ↔ 1 ≤ k := by
    have := exists_int_two_pow_mul_odd_div_iff (j := 1) odd_one (k + 1) 2
    simp only [Int.cast_one] at this
    rw [show (1 / 4 - 0 : ℝ) = 1 / 2 ^ 2 by norm_num, this]
    omega
  have hq' : (∃ n : ℤ, (2 : ℝ) ^ (k + 1) * (-(1 / 4) - 0) = n) ↔ 1 ≤ k := by
    rw [← hq]
    constructor <;> rintro ⟨n, hn⟩ <;> exact ⟨-n, by push_cast; linarith⟩
  rw [hq, hq', show tTheta θ - -(1 / 4) - 1 / 4 + 0 = tTheta θ by ring]
  tauto

/-- **Exact Clifford level of the EJM family**: the orbit basis of `ψ^θ_EJM` is in `𝒞_{k+1}` iff
`k ≥ 1` and `2^k t ∈ ℤ`, `t = θ/2π + 1/4`. -/
theorem orbitU_cyrilVec_mem_iff (θ : ℝ) (k : ℕ) :
    orbitU 2 1 (cyrilVec θ) ∈ cliffordLevel 2 (Fin (1 + 1)) k ↔
      1 ≤ k ∧ ∃ n : ℤ, 2 ^ k * tTheta θ = n := by
  rw [← fiducial_dTheta, orbitU_fiducial]
  cases k with
  | succ k =>
    rw [fidPrep_mem_cliffordLevel_iff, ← phaseGate_phiTheta]
    exact phaseGate_phiTheta_mem_iff θ (k + 1)
  | zero =>
    simp only [nonpos_iff_eq_zero, one_ne_zero, false_and, iff_false]
    rintro ⟨c, _, a, b, hab⟩
    have hcol : ∀ x, fiducial 2 1 (dTheta θ) x = c * (if x = a then 1 else 0) := by
      intro x
      have := congrFun (congrFun hab x) 0
      rw [Matrix.smul_apply, piWeyl_apply, zero_add, dotProduct_zero, AddChar.map_zero_eq_one,
        smul_eq_mul] at this
      rw [fiducial, mulVec_single_one]
      simpa using this
    have hne : ∀ x, cyrilVec θ x ≠ 0 → x = a := by
      intro x hx
      by_contra hxa
      apply hx
      rw [← fiducial_dTheta, hcol x, ite_eq_right hxa, mul_zero]
    have hA : cyrilVec θ ![0, 0] ≠ 0 := by
      simp [cyrilVec, Complex.exp_ne_zero]
    have hB : cyrilVec θ ![1, 1] ≠ 0 := by
      simp [cyrilVec, Complex.exp_ne_zero]
    have := (hne _ hA).trans (hne _ hB).symm
    have := congrFun this 0
    simp at this

/-- **`eq:k_value_EJMtheta` for dyadic angles**: if `t = θ/2π + 1/4 = j/2^p` with `j` odd and
`p ≥ 1`, the orbit basis is in `𝒞_{k+1}` iff `k ≥ p`; its level is `p + 1 = 1 - ν₂(t)`. -/
theorem orbitU_cyrilVec_mem_iff_dyadic (θ : ℝ) {j : ℤ} (hj : Odd j) {p : ℕ} (hp : 1 ≤ p)
    (ht : tTheta θ = j / 2 ^ p) (k : ℕ) :
    orbitU 2 1 (cyrilVec θ) ∈ cliffordLevel 2 (Fin (1 + 1)) k ↔ p ≤ k := by
  rw [orbitU_cyrilVec_mem_iff, ht, exists_int_two_pow_mul_odd_div_iff hj]
  omega

/-- The EJM (`θ = 0`, `t = 1/4`): exactly level `3`. -/
theorem orbitU_ejm_mem_iff (k : ℕ) :
    orbitU 2 1 (cyrilVec 0) ∈ cliffordLevel 2 (Fin (1 + 1)) k ↔ 2 ≤ k :=
  orbitU_cyrilVec_mem_iff_dyadic 0 (j := 1) odd_one (p := 2) (by norm_num)
    (by norm_num [tTheta]) k

/-- The Bell basis (`θ = π/2`, `t = 1/2`): exactly level `2`. -/
theorem orbitU_bsm_mem_iff (k : ℕ) :
    orbitU 2 1 (cyrilVec (Real.pi / 2)) ∈ cliffordLevel 2 (Fin (1 + 1)) k ↔ 1 ≤ k :=
  orbitU_cyrilVec_mem_iff_dyadic (Real.pi / 2) (j := 1) odd_one (p := 1) le_rfl
    (by rw [tTheta]; field_simp; push_cast; ring) k

/-- `θ = π/4` (`t = 3/8`): exactly level `4` (Table 1, first line, up to local unitaries). -/
theorem orbitU_pi_div_four_mem_iff (k : ℕ) :
    orbitU 2 1 (cyrilVec (Real.pi / 4)) ∈ cliffordLevel 2 (Fin (1 + 1)) k ↔ 3 ≤ k :=
  orbitU_cyrilVec_mem_iff_dyadic (Real.pi / 4) (j := 3) ⟨1, by norm_num⟩ (p := 3)
    (by norm_num) (by rw [tTheta]; field_simp; push_cast; ring) k

/-- **Erratum to `eq:k_value_EJMtheta`**: for `θ = π/3` (`θ/π` rational, not dyadic) the formula
`k = 1 - ν₂(5/12) = 3` is wrong: the orbit basis is in no level of the Clifford hierarchy. -/
theorem orbitU_cyrilVec_pi_div_three_not_mem (k : ℕ) :
    orbitU 2 1 (cyrilVec (Real.pi / 3)) ∉ cliffordLevel 2 (Fin (1 + 1)) k := by
  rw [orbitU_cyrilVec_mem_iff]
  rintro ⟨_, n, hn⟩
  have ht : tTheta (Real.pi / 3) = 5 / 12 := by
    rw [tTheta]
    field_simp
    ring
  rw [ht] at hn
  have h1 : ((5 * 2 ^ k : ℤ) : ℝ) = ((12 * n : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : (5 * 2 ^ k : ℤ) = 12 * n := by exact_mod_cast h1
  have h3 : (3 : ℤ) ∣ 5 * 2 ^ k := ⟨4 * n, by rw [h2]; ring⟩
  rcases (Int.prime_three.dvd_mul).mp h3 with h | h
  · exact absurd h (by decide)
  · exact absurd (Int.prime_three.dvd_of_dvd_pow h) (by decide)

/-! ### Localization of the Bell basis and the EJM -/

/-- One qubit on each side. -/
def qubitSplit : Fin (1 + 1) ≃ Fin 1 ⊕ Fin 1 := finSumFinEquiv.symm

/-- **The Bell basis (`θ = π/2`) with one ebit** by the one-round protocol. -/
theorem bsm_isLocalizable :
    IsLocalizableWithMaxEnt
      (pvmProj (splitBasis qubitSplit (orbitU 2 1 (cyrilVec (Real.pi / 2))))) 2 := by
  have h := (orbitU_bsm_mem_iff 1).mpr le_rfl
  rw [← fiducial_dTheta, orbitU_fiducial, fidPrep_mem_cliffordLevel_iff] at h
  have := orbitBasis_isLocalizable_one qubitSplit (isUnimodular_expPhase (phiTheta _)) h
  rw [show (fun x => expPhase (phiTheta (Real.pi / 2) x)) = dTheta (Real.pi / 2) from rfl,
    fiducial_dTheta] at this
  simpa using this

/-- **The EJM (`θ = 0`) with three ebits** by the three-ebit protocol. -/
theorem ejm_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (orbitU 2 1 (cyrilVec 0)))) 8 := by
  have h := (orbitU_ejm_mem_iff 2).mpr le_rfl
  rw [← fiducial_dTheta, orbitU_fiducial, fidPrep_mem_cliffordLevel_iff] at h
  have := orbitBasis_isLocalizable_two qubitSplit (isUnimodular_expPhase (phiTheta _)) h
  rw [show (fun x => expPhase (phiTheta 0 x)) = dTheta 0 from rfl, fiducial_dTheta] at this
  simpa using this

/-! ### Phase-polynomial classification (`eq:refined-level`, Table 1) -/

/-- Two-qubit integer coefficients `a₁ z₁ + a₂ z₂ + a₁₂ z₁ z₂`. -/
def twoPoly (a1 a2 a12 : ℤ) : Finset (Fin 2) → ℤ := fun T =>
  if T = {0} then a1 else if T = {1} then a2 else if T = Finset.univ then a12 else 0

/-- The diagonal gate `D_{f_m}` of `f_m = a₁ z₁ + a₂ z₂ + a₁₂ z₁ z₂ mod 2^m`. -/
noncomputable def twoGate (m : ℕ) (a1 a2 a12 : ℤ) : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
  phaseGate (intPoly m (twoPoly a1 a2 a12))

/-- The orbit basis of the normal-form fiducial of `D_{f_m}`. -/
noncomputable def twoBasis (m : ℕ) (a1 a2 a12 : ℤ) :
    Matrix (Fin (1 + 1) → ZMod 2) (Fin (1 + 1) → ZMod 2) ℂ :=
  orbitU 2 1 (fiducial 2 1 fun h => expPhase (intPoly m (twoPoly a1 a2 a12) h))

theorem twoBasis_mem_iff (m : ℕ) (a1 a2 a12 : ℤ) (k : ℕ) :
    twoBasis m a1 a2 a12 ∈ cliffordLevel 2 (Fin (1 + 1)) (k + 1) ↔
      twoGate m a1 a2 a12 ∈ cliffordLevel 2 (Fin 2) (k + 1) := by
  rw [twoBasis, orbitU_fiducial, fidPrep_mem_cliffordLevel_iff]
  rfl

/-- The basis is exactly at paper level `K + 2` (`𝒞_{K+2} \ 𝒞_{K+1}`). -/
def ExactLevel (M : Matrix (Fin (1 + 1) → ZMod 2) (Fin (1 + 1) → ZMod 2) ℂ) (K : ℕ) : Prop :=
  M ∈ cliffordLevel 2 (Fin (1 + 1)) (K + 1) ∧ M ∉ cliffordLevel 2 (Fin (1 + 1)) K

/-- `D_{f_m}` exactly at paper level `K + 2`, by the divisibility criterion. -/
theorem twoBasis_exactLevel (m : ℕ) (a1 a2 a12 : ℤ) (K : ℕ)
    (h1 : ∀ T : Finset (Fin 2), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (K + 1 + 2 - T.card) *
      twoPoly a1 a2 a12 T)
    (h2 : ¬ ∀ T : Finset (Fin 2), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (K + 2 - T.card) *
      twoPoly a1 a2 a12 T)
    (hK : K = 0 → twoBasis m a1 a2 a12 ∉ cliffordLevel 2 (Fin (1 + 1)) 0) :
    ExactLevel (twoBasis m a1 a2 a12) K := by
  refine ⟨(twoBasis_mem_iff m a1 a2 a12 K).mpr ((phaseGate_intPoly_mem_iff _ _ _).mpr h1), ?_⟩
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    exact hK rfl
  · obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [twoBasis_mem_iff]
    exact fun h => h2 ((phaseGate_intPoly_mem_iff _ _ _).mp h)

/-- No two-qubit orbit basis is a Weyl phase (`𝒞₁`): its first column, the fiducial, has
nonzero entries in both classes `y₀ - y₁ = 0` and `y₀ - y₁ = 1`. -/
theorem orbitU_two_not_mem_zero {dv : (Fin 2 → ZMod 2) → ℂ} (hdv : IsUnimodular dv) :
    orbitU 2 1 (fiducial 2 1 dv) ∉ cliffordLevel 2 (Fin (1 + 1)) 0 := by
  rintro ⟨c, _, a, b, hab⟩
  have hcol : ∀ x, fiducial 2 1 dv x = c * (if x = a then 1 else 0) := by
    intro x
    have := congrFun (congrFun hab x) 0
    rw [orbitU, orbitMatrix_apply, tetraOp_zero, one_mulVec, Matrix.smul_apply, piWeyl_apply,
      zero_add, dotProduct_zero, AddChar.map_zero_eq_one, smul_eq_mul] at this
    rw [this]
  have hne : ∀ x, fiducial 2 1 dv x ≠ 0 → x = a := by
    intro x hx
    by_contra hxa
    exact hx (by rw [hcol x, ite_eq_right hxa, mul_zero])
  have hchi1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    rw [stdAddChar_zmod_two]
    rfl
  have hk : ((2 : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero sqrt_two_ne_zero)
  have hv : ∀ u v : ℂ, ‖u‖ = 1 → u + v ≠ 0 ∨ u - v ≠ 0 := by
    intro u v hu
    by_contra h
    push Not at h
    have : u = 0 := by linear_combination (h.1 + h.2) / 2
    rw [this, norm_zero] at hu
    exact zero_ne_one hu
  have hval : ∀ y0 y1 : ZMod 2, fiducial 2 1 dv ![y0, y1] = ((2 : ℂ) *
      ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (dv ![y0 - y1, 0] + ZMod.stdAddChar y1 * dv ![y0 - y1, 1]) :=
    fun y0 y1 => fiducial_two dv ![y0, y1]
  have h0 : ∃ x : Fin 2 → ZMod 2, x 0 - x 1 = 0 ∧ fiducial 2 1 dv x ≠ 0 := by
    rcases hv (dv ![0, 0]) (dv ![0, 1]) (hdv _) with h | h
    · refine ⟨![0, 0], rfl, ?_⟩
      rw [hval]
      simpa [hk] using h
    · refine ⟨![1, 1], rfl, ?_⟩
      rw [hval, hchi1]
      simpa [hk, sub_eq_add_neg] using h
  have h1 : ∃ x : Fin 2 → ZMod 2, x 0 - x 1 = 1 ∧ fiducial 2 1 dv x ≠ 0 := by
    rcases hv (dv ![1, 0]) (dv ![1, 1]) (hdv _) with h | h
    · refine ⟨![1, 0], rfl, ?_⟩
      rw [hval]
      simpa [hk] using h
    · refine ⟨![0, 1], rfl, ?_⟩
      rw [hval, hchi1]
      simpa [hk, sub_eq_add_neg, show (0 : ZMod 2) - 1 = 1 from rfl] using h
  obtain ⟨x, hx0, hx⟩ := h0
  obtain ⟨x', hx1, hx'⟩ := h1
  have := (hne x hx).trans (hne x' hx').symm
  rw [this, hx1] at hx0
  exact one_ne_zero hx0

/-- Level 2 (`f = z₁ + z₂ mod 4`, a Bell basis): exactly `𝒞₂`. -/
theorem bellPoly_exactLevel : ExactLevel (twoBasis 2 1 1 0) 0 :=
  twoBasis_exactLevel 2 1 1 0 0 (by decide) (by decide)
    fun _ => orbitU_two_not_mem_zero (isUnimodular_expPhase _)

/-- Level 3, the EJM geometry (`f = z₁ z₂ mod 4`): exactly `𝒞₃`. -/
theorem ejmPoly_exactLevel : ExactLevel (twoBasis 2 0 0 1) 1 :=
  twoBasis_exactLevel 2 0 0 1 1 (by decide) (by decide) fun h => absurd h one_ne_zero

/-- Level 3, the rectangular configuration (`f = z₁ + z₂ mod 8`, `E₂`-like): exactly `𝒞₃`. -/
theorem rectPoly_exactLevel : ExactLevel (twoBasis 3 1 1 0) 1 :=
  twoBasis_exactLevel 3 1 1 0 1 (by decide) (by decide) fun h => absurd h one_ne_zero

/-- Level 3, the linear configuration (`f = z₁ + 2z₂ mod 8`, twisted-Bell-like): exactly `𝒞₃`. -/
theorem linePoly_exactLevel : ExactLevel (twoBasis 3 1 2 0) 1 :=
  twoBasis_exactLevel 3 1 2 0 1 (by decide) (by decide) fun h => absurd h one_ne_zero

/-- **Localization**: a two-qubit polynomial orbit basis of level `≤ 3` is localized by the
three-ebit protocol (one qubit on each side). -/
theorem twoBasis_isLocalizable_three {m : ℕ} {a1 a2 a12 : ℤ}
    (h : ∀ T : Finset (Fin 2), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (2 + 2 - T.card) *
      twoPoly a1 a2 a12 T) :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (twoBasis m a1 a2 a12))) 8 := by
  have := orbitBasis_isLocalizable_two qubitSplit (isUnimodular_expPhase _)
    ((phaseGate_intPoly_mem_iff 2 m _).mpr h)
  rw [twoBasis]
  simpa using this

/-- A two-qubit polynomial orbit basis of level `2` is localized by the one-round protocol. -/
theorem twoBasis_isLocalizable_one {m : ℕ} {a1 a2 a12 : ℤ}
    (h : ∀ T : Finset (Fin 2), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (1 + 2 - T.card) *
      twoPoly a1 a2 a12 T) :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (twoBasis m a1 a2 a12))) 2 := by
  have := orbitBasis_isLocalizable_one qubitSplit (isUnimodular_expPhase _)
    ((phaseGate_intPoly_mem_iff 1 m _).mpr h)
  rw [twoBasis]
  simpa using this

theorem bellPoly_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (twoBasis 2 1 1 0))) 2 :=
  twoBasis_isLocalizable_one (by decide)

theorem ejmPoly_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (twoBasis 2 0 0 1))) 8 :=
  twoBasis_isLocalizable_three (by decide)

theorem rectPoly_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (twoBasis 3 1 1 0))) 8 :=
  twoBasis_isLocalizable_three (by decide)

theorem linePoly_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis qubitSplit (twoBasis 3 1 2 0))) 8 :=
  twoBasis_isLocalizable_three (by decide)

/-- **Table 1**: `(m, a₁, a₂, a₁₂)` for the twelve phase polynomials
`f_m = a₁ z₁ + a₂ z₂ + a₁₂ z₁ z₂ mod 2^m` listed at level `k = 4`. -/
def tableOne : List (ℕ × ℤ × ℤ × ℤ) :=
  [(3, 1, 1, 1), (3, 0, 0, 1), (4, 1, 1, 2), (4, 1, 1, 4), (4, 1, 1, 0), (4, 3, 3, 0),
    (4, 1, 4, 0), (4, 3, 4, 0), (4, 1, 0, 2), (4, 1, 2, 0), (4, 3, 2, 0), (4, 1, 3, 0)]

/-- **Table 1 is exactly at level 4**: every listed orbit basis is in `𝒞₄ \ 𝒞₃`. -/
theorem tableOne_exact :
    ∀ r ∈ tableOne, ExactLevel (twoBasis r.1 r.2.1 r.2.2.1 r.2.2.2) 2 := by
  intro r hr
  refine twoBasis_exactLevel _ _ _ _ 2 ?_ ?_ fun h => absurd h two_ne_zero
  · revert r
    decide
  · revert r
    decide

end NLQC.Papers.PauwelsPauliOrbits
