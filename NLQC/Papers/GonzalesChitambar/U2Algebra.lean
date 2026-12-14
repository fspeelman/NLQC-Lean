module

public import NLQC.Core.Unitaries.TwoQubitCore
public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.LOSCCDefs

@[expose] public section

/-!
# Gonzales–Chitambar, protocol U2: Pauli-frame algebra
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-- `R_z(θ) = diag(e^{iθ/2}, e^{-iθ/2}) = exp(i (θ/2) Z)` [GC]. -/
noncomputable def gcRz (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := involutionRotation pauliZ (θ / 2)

/-- `T_z(θ) = exp(-i θ Z⊗Z / 2)` [GC]. -/
noncomputable def gcTz (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  involutionRotation pauliZZ (-(θ / 2))

theorem gcRz_mem_unitaryGroup (θ : ℝ) : gcRz θ ∈ unitaryGroup (Fin 2) ℂ :=
  cosSinRotation_mem_unitaryGroup_of pauliZ_isHermitianInvolution _

theorem gcTz_mem_unitaryGroup (θ : ℝ) : gcTz θ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  cosSinRotation_mem_unitaryGroup_of pauliZZ_isHermitianInvolution _

theorem gcRz_zero : gcRz 0 = 1 := by simp [gcRz, involutionRotation_zero]

theorem gcTz_zero : gcTz 0 = 1 := by simp [gcTz, involutionRotation_zero]

theorem gcRz_mul (θ φ : ℝ) : gcRz θ * gcRz φ = gcRz (θ + φ) := by
  rw [gcRz, gcRz, gcRz, involutionRotation_mul pauliZ_isHermitianInvolution.mul_self]
  ring_nf

theorem gcTz_mul (θ φ : ℝ) : gcTz θ * gcTz φ = gcTz (θ + φ) := by
  rw [gcTz, gcTz, gcTz, involutionRotation_mul pauliZZ_isHermitianInvolution.mul_self]
  ring_nf

/-- `R_z(θ + 2πk) = (-1)^k R_z(θ)`. -/
theorem gcRz_add_two_pi_mul (θ : ℝ) (k : ℤ) :
    gcRz (θ + 2 * Real.pi * k) = ((-1 : ℂ) ^ k) • gcRz θ := by
  rw [gcRz, gcRz, ← involutionRotation_add_int_mul_pi]
  ring_nf

/-- `T_z(θ + 2πk) = (-1)^k T_z(θ)`. -/
theorem gcTz_add_two_pi_mul (θ : ℝ) (k : ℤ) :
    gcTz (θ + 2 * Real.pi * k) = ((-1 : ℂ) ^ (-k)) • gcTz θ := by
  rw [gcTz, gcTz, ← involutionRotation_add_int_mul_pi]
  push_cast
  ring_nf

/-! ### Paulis -/

theorem pauliW_mem_unitaryGroup (s : Fin 2 × Fin 2) : pauliW s ∈ unitaryGroup (Fin 2) ℂ :=
  pauliBasis.mem s

/-- The Pauli error basis as unitaries. -/
def gcPauliU (s : Fin 2 × Fin 2) : unitaryGroup (Fin 2) ℂ := ⟨pauliW s, pauliW_mem_unitaryGroup s⟩

/-- `σ_s σ_t = ± σ_{s+t}`. -/
theorem pauliW_mul_pauliW (s t : Fin 2 × Fin 2) :
    pauliW s * pauliW t = (if s.2 = 1 ∧ t.1 = 1 then (-1 : ℂ) else 1) • pauliW (s + t) := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;>
    fin_cases j <;> simp [pauliW, Matrix.mul_apply]

theorem pauliW_zero : pauliW 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliW]

/-- `σ_s† = ± σ_s`. -/
theorem star_pauliW (s : Fin 2 × Fin 2) :
    star (pauliW s) = (if s.1 = 1 ∧ s.2 = 1 then (-1 : ℂ) else 1) • pauliW s := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliW]

theorem pauliZ_mul_pauliW (s : Fin 2 × Fin 2) :
    pauliZ * pauliW s = ((sgnZ s : ℝ) : ℂ) • (pauliW s * pauliZ) := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliW, pauliZ, sgnZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem sgnZ_cases (s : Fin 2 × Fin 2) : sgnZ s = 1 ∨ sgnZ s = -1 := by
  unfold sgnZ
  split_ifs <;> simp

/-- [GC, (commute1)–(commute2)]: `σ_s R_z(θ) = R_z(±θ) σ_s`, with `-` iff `σ_s` has an
`X` component. -/
theorem pauliW_mul_gcRz (s : Fin 2 × Fin 2) (θ : ℝ) :
    pauliW s * gcRz θ = gcRz (sgnZ s * θ) * pauliW s := by
  rw [gcRz, gcRz, mul_div_assoc]
  exact (involutionRotation_mul_of_sign (sgnZ_cases s) (pauliZ_mul_pauliW s) _).symm

theorem sgnZ_add (s t : Fin 2 × Fin 2) : sgnZ (s + t) = sgnZ s * sgnZ t := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  fin_cases a <;> fin_cases c <;> simp [sgnZ]

theorem sgnZ_mul_self (s : Fin 2 × Fin 2) : sgnZ s * sgnZ s = 1 := by
  rcases sgnZ_cases s with h | h <;> rw [h] <;> norm_num

/-! ### Canonical form `c σ_u R_z(θ) X` -/

section Canon

variable {I : Type}

/-- `σ_v (c σ_u R_z(θ) X) = c' σ_{v+u} R_z(θ) X`. -/
theorem pauliW_mul_canon (v u : Fin 2 × Fin 2) (θ : ℝ) (X : Matrix (Fin 2) I ℂ) :
    ∃ c : ℂ, pauliW v * (pauliW u * gcRz θ * X) = c • (pauliW (v + u) * gcRz θ * X) :=
  ⟨_, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliW_mul_pauliW, Matrix.smul_mul,
    Matrix.smul_mul]⟩

/-- `R_z(φ) σ_u R_z(θ) X = σ_u R_z(±φ + θ) X`. -/
theorem gcRz_mul_canon (φ : ℝ) (u : Fin 2 × Fin 2) (θ : ℝ) (X : Matrix (Fin 2) I ℂ) :
    gcRz φ * (pauliW u * gcRz θ * X) = pauliW u * gcRz (sgnZ u * φ + θ) * X := by
  have h : gcRz φ * pauliW u = pauliW u * gcRz (sgnZ u * φ) := by
    rw [pauliW_mul_gcRz, ← mul_assoc, sgnZ_mul_self, one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (pauliW u), gcRz_mul]

/-- `σ_v† (σ_u R_z(θ) X) = c σ_{v+u} R_z(θ) X`. -/
theorem star_pauliW_mul_canon (v u : Fin 2 × Fin 2) (θ : ℝ) (X : Matrix (Fin 2) I ℂ) :
    ∃ c : ℂ, star (pauliW v) * (pauliW u * gcRz θ * X) = c • (pauliW (v + u) * gcRz θ * X) := by
  obtain ⟨c, hc⟩ := pauliW_mul_canon v u θ X
  exact ⟨_, by rw [star_pauliW, Matrix.smul_mul, hc, smul_smul]⟩

end Canon

/-! ### Two-qubit Paulis and `T_z` -/

/-- `σ_s ⊗ σ_t`. -/
def gcP2 (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pauliW g.1 ⊗ₖ pauliW g.2

/-- The sign of `σ_s ⊗ σ_t` against `Z ⊗ Z`. -/
def gcSgn2 (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ℝ := sgnZ g.1 * sgnZ g.2

theorem gcP2_mem_unitaryGroup (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    gcP2 g ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  kronecker_mem_unitaryGroup (pauliW_mem_unitaryGroup _) (pauliW_mem_unitaryGroup _)

theorem gcP2_mul_gcP2 (v w : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    ∃ c : ℂ, gcP2 v * gcP2 w = c • gcP2 (v + w) :=
  ⟨_, by rw [gcP2, gcP2, ← mul_kronecker_mul, pauliW_mul_pauliW, pauliW_mul_pauliW,
    smul_kronecker, kronecker_smul, smul_smul]; rfl⟩

theorem star_gcP2 (v : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : ∃ c : ℂ, star (gcP2 v) = c • gcP2 v :=
  ⟨_, by rw [gcP2, star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
    ← star_eq_conjTranspose, star_pauliW, star_pauliW, smul_kronecker, kronecker_smul,
    smul_smul]⟩

theorem gcSgn2_cases (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : gcSgn2 g = 1 ∨ gcSgn2 g = -1 := by
  unfold gcSgn2
  rcases sgnZ_cases g.1 with h | h <;> rcases sgnZ_cases g.2 with h' | h' <;> rw [h, h'] <;>
    norm_num

theorem gcSgn2_add (v w : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    gcSgn2 (v + w) = gcSgn2 v * gcSgn2 w := by
  simp only [gcSgn2, Prod.fst_add, Prod.snd_add, sgnZ_add]
  ring

theorem gcSgn2_mul_self (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : gcSgn2 g * gcSgn2 g = 1 := by
  rcases gcSgn2_cases g with h | h <;> rw [h] <;> norm_num

theorem pauliZZ_mul_gcP2 (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    pauliZZ * gcP2 g = ((gcSgn2 g : ℝ) : ℂ) • (gcP2 g * pauliZZ) := by
  rw [pauliZZ, gcP2, ← mul_kronecker_mul, pauliZ_mul_pauliW, pauliZ_mul_pauliW, smul_kronecker,
    kronecker_smul, smul_smul, mul_kronecker_mul, gcSgn2]
  push_cast
  ring_nf

/-- [GC, (commute1)–(commute4)]: `(σ_s ⊗ σ_t) T_z(θ) = T_z(±θ) (σ_s ⊗ σ_t)`, with `-` iff
exactly one of `σ_s`, `σ_t` has an `X` component. -/
theorem gcP2_mul_gcTz (g : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (θ : ℝ) :
    gcP2 g * gcTz θ = gcTz (gcSgn2 g * θ) * gcP2 g := by
  rw [gcTz, gcTz, show -(gcSgn2 g * θ / 2) = gcSgn2 g * -(θ / 2) by ring]
  exact (involutionRotation_mul_of_sign (gcSgn2_cases g) (pauliZZ_mul_gcP2 g) _).symm

section Canon2

variable {I : Type}

theorem gcP2_mul_canon (v u : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (θ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) I ℂ) :
    ∃ c : ℂ, gcP2 v * (gcP2 u * gcTz θ * X) = c • (gcP2 (v + u) * gcTz θ * X) := by
  obtain ⟨c, hc⟩ := gcP2_mul_gcP2 v u
  exact ⟨c, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.smul_mul,
    Matrix.smul_mul]⟩

theorem gcTz_mul_canon (φ : ℝ) (u : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (θ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) I ℂ) :
    gcTz φ * (gcP2 u * gcTz θ * X) = gcP2 u * gcTz (gcSgn2 u * φ + θ) * X := by
  have h : gcTz φ * gcP2 u = gcP2 u * gcTz (gcSgn2 u * φ) := by
    rw [gcP2_mul_gcTz, ← mul_assoc, gcSgn2_mul_self, one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (gcP2 u), gcTz_mul]

theorem star_gcP2_mul_canon (v u : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (θ : ℝ)
    (X : Matrix (Fin 2 × Fin 2) I ℂ) :
    ∃ c : ℂ, star (gcP2 v) * (gcP2 u * gcTz θ * X) = c • (gcP2 (v + u) * gcTz θ * X) := by
  obtain ⟨c₁, h₁⟩ := star_gcP2 v
  obtain ⟨c₂, h₂⟩ := gcP2_mul_canon v u θ X
  exact ⟨c₁ * c₂, by rw [h₁, Matrix.smul_mul, h₂, smul_smul]⟩

end Canon2

end NLQC.Papers.GonzalesChitambar
