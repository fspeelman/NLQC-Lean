module

public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.LocalComposition
public import NLQC.Core.Protocols.FiniteGroupDiagonal
public import NLQC.Core.Protocols.HermitianInvolution
public import NLQC.Core.Protocols.LOSCCDefs

@[expose] public section

/-!
# The two-qubit Cartan core on a three-dimensional torus

The core `exp(i(a XX + b YY + c ZZ))` is written as the product of three
commuting involution rotations (`cartanCore`). Conjugating Alice's qubit by a
Pauli operator changes only the signs of the angles (`pauliConj_cartanCore`),
so every block of the controlled dilation lies in the torus representation
`(ℤ/L)³ → U(4)`. The torus table then gives an LOSCC protocol of Schmidt rank
`2L³` and normalized error at most `3π²/L²` (`hasApproxLOSCCEnv_cartanCore`).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

section Pauli

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `XX`, `YY`, `ZZ` on `A × B` with one qubit at each party. -/
def pauliXX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX ⊗ₖ pauliX
/-- `YY`. -/
def pauliYY : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliY ⊗ₖ pauliY
/-- `ZZ`. -/
def pauliZZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ ⊗ₖ pauliZ

theorem pauliX_isHermitianInvolution : IsHermitianInvolution pauliX :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem pauliY_isHermitianInvolution : IsHermitianInvolution pauliY :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem pauliZ_isHermitianInvolution : IsHermitianInvolution pauliZ :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem pauliXX_isHermitianInvolution : IsHermitianInvolution pauliXX :=
  pauliX_isHermitianInvolution.kronecker pauliX_isHermitianInvolution
theorem pauliYY_isHermitianInvolution : IsHermitianInvolution pauliYY :=
  pauliY_isHermitianInvolution.kronecker pauliY_isHermitianInvolution
theorem pauliZZ_isHermitianInvolution : IsHermitianInvolution pauliZZ :=
  pauliZ_isHermitianInvolution.kronecker pauliZ_isHermitianInvolution

theorem pauliX_mul_pauliY : pauliX * pauliY = I • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]
theorem pauliY_mul_pauliX : pauliY * pauliX = (-I) • pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]
theorem pauliY_mul_pauliZ : pauliY * pauliZ = I • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-I) • pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-I) • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]
theorem pauliZ_mul_pauliX : pauliZ * pauliX = I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply]

theorem commute_pauliXX_pauliYY : Commute pauliXX pauliYY := by
  rw [Commute, SemiconjBy, pauliXX, pauliYY, ← mul_kronecker_mul, ← mul_kronecker_mul,
    pauliX_mul_pauliY, pauliY_mul_pauliX, smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul,
    smul_smul, smul_smul]
  congr 1; ring

theorem commute_pauliXX_pauliZZ : Commute pauliXX pauliZZ := by
  rw [Commute, SemiconjBy, pauliXX, pauliZZ, ← mul_kronecker_mul, ← mul_kronecker_mul,
    pauliX_mul_pauliZ, pauliZ_mul_pauliX, smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul,
    smul_smul, smul_smul]
  congr 1; ring

theorem commute_pauliYY_pauliZZ : Commute pauliYY pauliZZ := by
  rw [Commute, SemiconjBy, pauliYY, pauliZZ, ← mul_kronecker_mul, ← mul_kronecker_mul,
    pauliY_mul_pauliZ, pauliZ_mul_pauliY, smul_kronecker, kronecker_smul, smul_kronecker, kronecker_smul,
    smul_smul, smul_smul]
  congr 1; ring

/-- The Pauli error basis `W_(a,b) = X^a Z^b` of a qubit. -/
def pauliW (s : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j + s.1 then (if s.2 = 1 ∧ j = 1 then -1 else 1) else 0

/-- The Pauli unitary error basis. -/
def pauliBasis : UnitaryErrorBasis (Fin 2) (Fin 2 × Fin 2) where
  W := pauliW
  mem s := by
    rw [mem_unitaryGroup_iff']
    obtain ⟨a, b⟩ := s
    ext i j
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [pauliW, Matrix.mul_apply]
  trace_orth s t := by
    obtain ⟨a, b⟩ := s
    obtain ⟨c, d⟩ := t
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [pauliW, Fin.sum_univ_two] <;> norm_num
  complete i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [pauliW, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

/-- Signs of Pauli conjugation: `W_s X W_s† = σX X`, and so on. -/
def sgnX (s : Fin 2 × Fin 2) : ℝ := if s.2 = 1 then -1 else 1
/-- . -/
def sgnZ (s : Fin 2 × Fin 2) : ℝ := if s.1 = 1 then -1 else 1
/-- . -/
def sgnY (s : Fin 2 × Fin 2) : ℝ := sgnX s * sgnZ s

theorem pauliW_conj_pauliX (s : Fin 2 × Fin 2) :
    pauliW s * pauliX * star (pauliW s) = ((sgnX s : ℝ) : ℂ) • pauliX := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliW, pauliX, sgnX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliW_conj_pauliY (s : Fin 2 × Fin 2) :
    pauliW s * pauliY * star (pauliW s) = ((sgnY s : ℝ) : ℂ) • pauliY := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliW, pauliY, sgnY, sgnX, sgnZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliW_conj_pauliZ (s : Fin 2 × Fin 2) :
    pauliW s * pauliZ * star (pauliW s) = ((sgnZ s : ℝ) : ℂ) • pauliZ := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliW, pauliZ, sgnZ, Matrix.mul_apply, Fin.sum_univ_two]

end Pauli

section Core

/-- The Cartan core `exp(i(a XX + b YY + c ZZ))`, as a product of commuting
involution rotations. -/
noncomputable def cartanCore (a b c : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  involutionRotation pauliXX a * (involutionRotation pauliYY b * involutionRotation pauliZZ c)

theorem cartanCore_mem_unitaryGroup (a b c : ℝ) :
    cartanCore a b c ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem (cosSinRotation_mem_unitaryGroup_of pauliXX_isHermitianInvolution a)
    (mul_mem (cosSinRotation_mem_unitaryGroup_of pauliYY_isHermitianInvolution b)
      (cosSinRotation_mem_unitaryGroup_of pauliZZ_isHermitianInvolution c))

theorem conj_involutionRotation {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ}
    (hV : V * star V = 1) (T : Matrix n n ℂ) (a : ℝ) :
    V * involutionRotation T a * star V = involutionRotation (V * T * star V) a := by
  rw [involutionRotation_eq_cos_sin, involutionRotation_eq_cos_sin, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, Matrix.mul_smul, Matrix.smul_mul]

theorem involutionRotation_sign_smul {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    involutionRotation (((σ : ℝ) : ℂ) • T) a = involutionRotation T (σ * a) := by
  rcases hσ with rfl | rfl
  · simp
  · simp only [involutionRotation_eq_cos_sin, neg_mul, one_mul, Real.cos_neg, Real.sin_neg,
      smul_smul]
    push_cast
    congr 2
    ring

theorem conj_mul_conj {n : Type*} [Fintype n] [DecidableEq n] {V : Matrix n n ℂ}
    (hV : star V * V = 1) (A B : Matrix n n ℂ) :
    V * (A * B) * star V = (V * A * star V) * (V * B * star V) := by
  calc V * (A * B) * star V = V * A * (star V * V) * B * star V := by
        rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem kronecker_one_conj_kronecker (W P : Matrix (Fin 2) (Fin 2) ℂ) :
    (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (P ⊗ₖ P) * (star W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (W * P * star W) ⊗ₖ P := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem sgnX_cases (s : Fin 2 × Fin 2) : sgnX s = 1 ∨ sgnX s = -1 := by
  unfold sgnX; split_ifs <;> simp
theorem sgnZ_cases (s : Fin 2 × Fin 2) : sgnZ s = 1 ∨ sgnZ s = -1 := by
  unfold sgnZ; split_ifs <;> simp
theorem sgnY_cases (s : Fin 2 × Fin 2) : sgnY s = 1 ∨ sgnY s = -1 := by
  unfold sgnY
  rcases sgnX_cases s with h | h <;> rcases sgnZ_cases s with h' | h' <;> simp [h, h']

/-- Conjugating Alice's qubit by a Pauli operator flips signs of the Cartan
angles (`sec:twoqubits`). -/
theorem pauliConj_cartanCore (s : Fin 2 × Fin 2) (a b c : ℝ) :
    (pauliW s ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cartanCore a b c *
        (star (pauliW s) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      cartanCore (sgnX s * a) (sgnY s * b) (sgnZ s * c) := by
  set V := pauliW s ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) with hVdef
  have hW := pauliBasis.mem s
  have hstar : star V = star (pauliW s) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hVdef, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← star_eq_conjTranspose]
  have hV : V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := kronecker_mem_unitaryGroup hW (one_mem _)
  have h1 : V * star V = 1 := mem_unitaryGroup_iff.mp hV
  have h2 : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
  rw [← hstar, cartanCore, conj_mul_conj h2, conj_mul_conj h2, conj_involutionRotation h1,
    conj_involutionRotation h1, conj_involutionRotation h1, hstar, hVdef, pauliXX, pauliYY, pauliZZ,
    kronecker_one_conj_kronecker, kronecker_one_conj_kronecker, kronecker_one_conj_kronecker]
  change involutionRotation ((pauliBasis.W s * pauliX * star (pauliW s)) ⊗ₖ pauliX) a * _ = _
  rw [show pauliBasis.W s = pauliW s from rfl, pauliW_conj_pauliX, pauliW_conj_pauliY,
    pauliW_conj_pauliZ, smul_kronecker, smul_kronecker, smul_kronecker,
    involutionRotation_sign_smul _ (sgnX_cases s), involutionRotation_sign_smul _ (sgnY_cases s),
    involutionRotation_sign_smul _ (sgnZ_cases s), cartanCore]
  rfl

end Core

theorem HasApproxLOSCCEnv.mono {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R R' : ℕ} {ε ε' : ℝ}
    (h : HasApproxLOSCCEnv U R ε) (hR : R ≤ R') (hε : ε ≤ ε') : HasApproxLOSCCEnv U R' ε' := by
  obtain ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, κA, κB, σA, σB, εA, εB, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
    i13, i14, P, hP.trans hε, ?_⟩
  rw [ClassicalCommunication.FiniteClassicalProtocol.HasQuantumFootprint, hasFootprint_iff] at hK ⊢
  simp only [Fintype.card_unit, mul_one] at hK ⊢
  exact hK.trans hR

end NLQC.Core
