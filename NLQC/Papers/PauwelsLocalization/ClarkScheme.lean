module

public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.LOSCCDefs
public import NLQC.Core.Unitaries.TwoQubitCore

@[expose] public section

/-!
# Pauwels et al.: the Clark et al. ping-pong scheme (`app:clark`)
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix NLQC NLQC.Core Complex
open scoped Kronecker

section Rotations

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **[PPDG, `app:clark`], case (i)**: a commuting distortion passes through the rotation. -/
theorem clark_rot_commute {P σ : Matrix n n ℂ} (h : Commute σ P) (θ : ℝ) :
    involutionRotation P θ * σ = σ * involutionRotation P θ :=
  (commute_involutionRotation_of_commute h θ).eq.symm

/-- **[PPDG, `app:clark`], case (ii)**: an anticommuting distortion reverses the rotation,
`R(θ) σ = σ R(-θ)`. -/
theorem clark_rot_anticommute {P σ : Matrix n n ℂ} (h : P * σ = -(σ * P)) (θ : ℝ) :
    involutionRotation P θ * σ = σ * involutionRotation P (-θ) := by
  have h' : P * σ = ((-1 : ℝ) : ℂ) • (σ * P) := by rw [h]; simp
  have := involutionRotation_mul_of_sign (Or.inr rfl) h' (-θ)
  rwa [neg_one_mul, neg_neg] at this

omit [Fintype n] in
/-- `R(x + π) = -R(x)`. -/
theorem involutionRotation_add_pi (P : Matrix n n ℂ) (x : ℝ) :
    involutionRotation P (x + Real.pi) = -involutionRotation P x := by
  rw [involutionRotation_eq_cos_sin, involutionRotation_eq_cos_sin, Real.cos_add_pi,
    Real.sin_add_pi]
  push_cast
  rw [neg_add, ← neg_smul, mul_neg, ← neg_smul]

/-- **Ping-pong failures**: if attempt `k` aims at `2^k θ` and fails (realizing `-2^k θ`), then
after `f` failures the state carries `R(-(2^f - 1) θ)`. -/
theorem clark_failures {P : Matrix n n ℂ} (hP : P * P = 1) (θ : ℝ) (f : ℕ) :
    ((List.range f).map fun k => involutionRotation P (-(2 ^ k * θ))).prod =
      involutionRotation P (-((2 ^ f - 1) * θ)) := by
  induction f with
  | zero => simp [involutionRotation_zero]
  | succ f ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [involutionRotation_mul hP]
    congr 1
    ring

/-- **Ping-pong success**: the correction `R(2^f θ)` after `f` failures yields `R(θ)`. -/
theorem clark_success {P : Matrix n n ℂ} (hP : P * P = 1) (θ : ℝ) (f : ℕ) :
    involutionRotation P (2 ^ f * θ) *
        ((List.range f).map fun k => involutionRotation P (-(2 ^ k * θ))).prod =
      involutionRotation P θ := by
  rw [clark_failures hP, involutionRotation_mul hP]
  congr 1
  ring

/-- The binary angle `θ = (2m - 1)π / 2^D`. -/
noncomputable def binaryAngle (m : ℤ) (D : ℕ) : ℝ := (2 * m - 1) * Real.pi / 2 ^ D

theorem two_pow_mul_binaryAngle (m : ℤ) (D : ℕ) :
    2 ^ D * binaryAngle m D = (2 * m - 1) * Real.pi := by
  rw [binaryAngle]
  field_simp

omit [Fintype n] in
/-- **Termination ([PPDG, `app:clark`, finite consumption])**: for `θ = (2m - 1)π/2^D`, `D + 1`
failures already implement `R(θ)`. -/
theorem clark_terminates (P : Matrix n n ℂ) (m : ℤ) (D : ℕ) :
    involutionRotation P (-((2 ^ (D + 1) - 1) * binaryAngle m D)) =
      involutionRotation P (binaryAngle m D) := by
  have h : -((2 ^ (D + 1) - 1) * binaryAngle m D) =
      binaryAngle m D + ((-(2 * m - 1) : ℤ) : ℝ) * (2 * Real.pi) := by
    have := two_pow_mul_binaryAngle m D
    push_cast
    rw [pow_succ]
    linear_combination (-2 : ℝ) * this
  rw [h, involutionRotation_add_int_mul_two_pi]

omit [Fintype n] in
/-- The paper's printed identity `R(-Σ_{n=0}^{D+1} 2^n θ) = R(θ)` (true; it sums `D + 2`
terms, i.e. `D + 2` failures). -/
theorem clark_printed_identity (P : Matrix n n ℂ) (m : ℤ) (D : ℕ) :
    involutionRotation P (-(∑ k ∈ Finset.range (D + 2), (2 : ℝ) ^ k) * binaryAngle m D) =
      involutionRotation P (binaryAngle m D) := by
  have hs : ∑ k ∈ Finset.range (D + 2), (2 : ℝ) ^ k = 2 ^ (D + 2) - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have h : -(∑ k ∈ Finset.range (D + 2), (2 : ℝ) ^ k) * binaryAngle m D =
      binaryAngle m D + ((-(2 * (2 * m - 1)) : ℤ) : ℝ) * (2 * Real.pi) := by
    have := two_pow_mul_binaryAngle m D
    rw [hs]
    push_cast
    rw [pow_add]
    linear_combination (-4 : ℝ) * this
  rw [h, involutionRotation_add_int_mul_two_pi]

omit [Fintype n] in
/-- **Refinement**: already `D` failures give `R(-(2^D - 1)θ) = -R(θ)`, the target rotation up
to a global phase (irrelevant for the measurement statistics). -/
theorem clark_terminates_phase (P : Matrix n n ℂ) (m : ℤ) (D : ℕ) :
    involutionRotation P (-((2 ^ D - 1) * binaryAngle m D)) =
      -involutionRotation P (binaryAngle m D) := by
  have h : -((2 ^ D - 1) * binaryAngle m D) =
      (binaryAngle m D + Real.pi) + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    have := two_pow_mul_binaryAngle m D
    push_cast
    linear_combination (-1 : ℝ) * this
  rw [h, involutionRotation_add_int_mul_two_pi, involutionRotation_add_pi]

end Rotations

/-! ### Pauli strings and teleportation distortions -/

/-- The single-qubit Paulis `σ₀ = 1, σ₁ = X, σ₂ = Y, σ₃ = Z`. -/
noncomputable def sigma4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, pauliX, pauliY, pauliZ]

theorem sigma4_mul_pauliW (k : Fin 4) (t : Fin 2 × Fin 2) :
    sigma4 k * pauliW t = pauliW t * sigma4 k ∨ sigma4 k * pauliW t = -(pauliW t * sigma4 k) := by
  obtain ⟨a, b⟩ := t
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    first
    | (left; ext i j; (fin_cases i <;> fin_cases j <;>
        simp [sigma4, pauliW, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]); done)
    | (right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [sigma4, pauliW, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two])

/-- **[PPDG, `app:clark`]: the dichotomy.** For a Pauli string `P = σ_{k₁} ⊗ σ_{k₂}` and a
teleportation distortion `σ = X^{x₁}Z^{z₁} ⊗ X^{x₂}Z^{z₂}`, either `R(θ)σ = σR(θ)` or
`R(θ)σ = σR(-θ)` for all `θ`. -/
theorem clark_dichotomy (k₁ k₂ : Fin 4) (t₁ t₂ : Fin 2 × Fin 2) :
    (∀ θ : ℝ, involutionRotation (sigma4 k₁ ⊗ₖ sigma4 k₂) θ * (pauliW t₁ ⊗ₖ pauliW t₂) =
        (pauliW t₁ ⊗ₖ pauliW t₂) * involutionRotation (sigma4 k₁ ⊗ₖ sigma4 k₂) θ) ∨
      ∀ θ : ℝ, involutionRotation (sigma4 k₁ ⊗ₖ sigma4 k₂) θ * (pauliW t₁ ⊗ₖ pauliW t₂) =
        (pauliW t₁ ⊗ₖ pauliW t₂) * involutionRotation (sigma4 k₁ ⊗ₖ sigma4 k₂) (-θ) := by
  have key : (sigma4 k₁ ⊗ₖ sigma4 k₂) * (pauliW t₁ ⊗ₖ pauliW t₂) =
        (pauliW t₁ ⊗ₖ pauliW t₂) * (sigma4 k₁ ⊗ₖ sigma4 k₂) ∨
      (sigma4 k₁ ⊗ₖ sigma4 k₂) * (pauliW t₁ ⊗ₖ pauliW t₂) =
        -((pauliW t₁ ⊗ₖ pauliW t₂) * (sigma4 k₁ ⊗ₖ sigma4 k₂)) := by
    have hn₁ : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B => by
      ext i j; simp
    have hn₂ : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B => by
      ext i j; simp
    simp only [← mul_kronecker_mul]
    rcases sigma4_mul_pauliW k₁ t₁ with h₁ | h₁ <;> rcases sigma4_mul_pauliW k₂ t₂ with h₂ | h₂ <;>
      rw [h₁, h₂]
    · left; rfl
    · right; rw [hn₁]
    · right; rw [hn₂]
    · left; rw [hn₂, hn₁, neg_neg]
  rcases key with h | h
  · exact Or.inl fun θ => clark_rot_commute h.symm θ
  · exact Or.inr fun θ => clark_rot_anticommute h θ

/-! ### Conventions: the Bell measurement -/

/-- In the convention `exp(iθ X ⊗ X)` the angle `π/2` is the local Pauli `i X ⊗ X`. -/
theorem clark_rotXX_half_pi : involutionRotation pauliXX (Real.pi / 2) = I • pauliXX := by
  rw [involutionRotation_eq_cos_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- In the convention `exp(-(i/2) φ X ⊗ X)` of the displayed product formula, `φ = π/2` is
`(1 - i X ⊗ X)/√2`. -/
theorem clark_rotXX_neg_quarter :
    involutionRotation pauliXX (-(Real.pi / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 - I • pauliXX) := by
  rw [involutionRotation_eq_cos_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four, smul_sub, smul_smul]
  push_cast
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Each basis vector `(1 - i X ⊗ X)|j⟩/√2` is maximally entangled: its reduced state on the first
qubit is `1/2`. -/
theorem clark_rotXX_neg_quarter_reduced (j : Fin 2 × Fin 2) (a a' : Fin 2) :
    ∑ b : Fin 2, involutionRotation pauliXX (-(Real.pi / 4)) (a, b) j *
        star (involutionRotation pauliXX (-(Real.pi / 4)) (a', b) j) =
      if a = a' then 1 / 2 else 0 := by
  rw [clark_rotXX_neg_quarter]
  obtain ⟨j₁, j₂⟩ := j
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_two, pauliXX, pauliX, Matrix.sub_apply, Matrix.one_apply] <;>
    ring_nf <;> simp <;> ring_nf <;> simp [Complex.ext_iff, ← Complex.ofReal_pow] <;> norm_num

/-! ### Ebit accounting -/

/-- Ebits of attempt `k`: the first teleportation uses one ebit, each later round two. -/
def clarkAttemptCost (k : ℕ) : ℕ := if k = 0 then 1 else 2

/-- `D + 1` attempts cost `2D + 1` ebits. -/
theorem clark_attempt_cost (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), clarkAttemptCost k = 2 * D + 1 := by
  induction D with
  | zero => simp [clarkAttemptCost]
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [clarkAttemptCost, Nat.add_one_ne_zero, ↓reduceIte]
    ring

/-- The displayed chain cost `Σ_r Π_{s<r} (2D_s + 1)`. -/
def printedChainCost (Ds : List ℕ) : ℕ :=
  ∑ r ∈ Finset.range Ds.length, ∏ s ∈ Finset.range r, (2 * Ds.getD s 0 + 1)

/-- The variant `Σ_r Π_{s≤r} (2D_s + 1)` (the appendix's later formula, `Σ_i Π_{k≥i}`, in
application order). -/
def chainCost (Ds : List ℕ) : ℕ :=
  ∑ r ∈ Finset.range Ds.length, ∏ s ∈ Finset.range (r + 1), (2 * Ds.getD s 0 + 1)

/-- **Erratum**: the displayed formula assigns one ebit to a single rotation, for every `D`. -/
theorem printedChainCost_single (D : ℕ) : printedChainCost [D] = 1 := by
  simp [printedChainCost]

theorem chainCost_single (D : ℕ) : chainCost [D] = 2 * D + 1 := by
  simp [chainCost]

end NLQC.Papers.PauwelsLocalization
