module

public import NLQC.Core.Protocols.GateTeleportation
public import NLQC.Core.Unitaries.Cartan
public import NLQC.Core.Channels.ChoiTwoQubit

@[expose] public section

/-!
# Gonzales–Chitambar, class `L` and Proposition 1
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC NLQC.Core
open scoped Kronecker

/-- [GC]'s Pauli matrices `σ₁, σ₂, σ₃`. -/
def sigma (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliY, pauliZ] j

/-- **[GC]'s class `L`.** -/
def ClassL (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ R ∈ unitaryGroup (Fin 2) ℂ, ∀ j : Fin 3, ∃ T V : Matrix (Fin 2) (Fin 2) ℂ,
    T ∈ unitaryGroup (Fin 2) ℂ ∧ V ∈ unitaryGroup (Fin 2) ℂ ∧
      U * ((R * sigma j * star R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star U = T ⊗ₖ V

theorem pauliW_eq (s : Fin 2 × Fin 2) :
    pauliW s = (if s.1 = 1 then pauliX else 1) * (if s.2 = 1 then pauliZ else 1) := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliW, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

section Covariance

variable {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {R : Matrix (Fin 2) (Fin 2) ℂ}

/-- Conjugation of Alice's operator `M` through `U (R ⊗ I)` is local. -/
def LocalConj (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (R M : Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  ∃ T V : Matrix (Fin 2) (Fin 2) ℂ, T ∈ unitaryGroup (Fin 2) ℂ ∧ V ∈ unitaryGroup (Fin 2) ℂ ∧
    U * ((R * M * star R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star U = T ⊗ₖ V

theorem localConj_one (hU : U ∈ unitaryGroup _ ℂ) (hR : R ∈ unitaryGroup (Fin 2) ℂ) :
    LocalConj U R 1 :=
  ⟨1, 1, one_mem _, one_mem _, by
    rw [Matrix.mul_one, mem_unitaryGroup_iff.mp hR, one_kronecker_one, Matrix.mul_one,
      mem_unitaryGroup_iff.mp hU]⟩

theorem localConj_mul (hU : U ∈ unitaryGroup _ ℂ) (hR : R ∈ unitaryGroup (Fin 2) ℂ)
    {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : LocalConj U R M) (hN : LocalConj U R N) :
    LocalConj U R (M * N) := by
  obtain ⟨T, V, hT, hV, h⟩ := hM
  obtain ⟨T', V', hT', hV', h'⟩ := hN
  refine ⟨T * T', V * V', mul_mem hT hT', mul_mem hV hV', ?_⟩
  have hRR : star R * R = 1 := mem_unitaryGroup_iff'.mp hR
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hsplit : (R * (M * N) * star R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((R * M * star R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        ((R * N * star R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star R) R, hRR, Matrix.one_mul]
  rw [hsplit, mul_kronecker_mul, ← h, ← h']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]

/-- `U (R ⊗ I)` is Alice-covariant for the Pauli basis when the conjugates of
`X` and `Z` are local. -/
theorem isAliceCovariant_of_localConj (hU : U ∈ unitaryGroup _ ℂ) (hR : R ∈ unitaryGroup (Fin 2) ℂ)
    (hX : LocalConj U R pauliX) (hZ : LocalConj U R pauliZ) :
    IsAliceCovariant pauliBasis (U * (R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  intro s
  have hs : LocalConj U R (pauliW s) := by
    rw [pauliW_eq]
    refine localConj_mul hU hR ?_ ?_
    · split_ifs
      · exact hX
      · exact localConj_one hU hR
    · split_ifs
      · exact hZ
      · exact localConj_one hU hR
  obtain ⟨T, V, hT, hV, h⟩ := hs
  refine ⟨1, T, V, hT, hV, ?_⟩
  have hRR : star R * R = 1 := mem_unitaryGroup_iff'.mp hR
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [one_smul, ← h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.mul_assoc, hRR, Matrix.mul_one]
  rfl

end Covariance

/-- **[GC] Proposition 1** (`Prop:2ebitsExact`): every `U ∈ L` has an exact
LOSCC protocol with two ebits (Schmidt rank `4`, resource entropy `2`). -/
theorem classL_hasApproxLOSCCS {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hL : ClassL U) : HasApproxLOSCCS U 4 0 2 := by
  obtain ⟨R, hR, h⟩ := hL
  have hcov := isAliceCovariant_of_localConj hU hR (h 0) (h 2)
  have hU' : U * (R ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup _ ℂ :=
    mul_mem hU (kronecker_mem_unitaryGroup hR (one_mem _))
  have h2 := (hasApproxLOSCCS_u2e pauliBasis hU' hcov).local_mul (one_mem _) (one_mem _)
    (Unitary.star_mem hR) (one_mem (unitaryGroup (Fin 2) ℂ))
  have hRR : R * star R = 1 := mem_unitaryGroup_iff.mp hR
  rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, ← mul_kronecker_mul, hRR,
    Matrix.one_mul, one_kronecker_one, Matrix.mul_one] at h2
  have h4 : Real.logb 2 (Fintype.card (Fin 2) : ℝ) = 1 := by simp
  simpa [h4] using h2

section Clifford

/-- The two-qubit Clifford condition: conjugation maps Paulis `σₖ ⊗ σₗ`
(`σ = (I, X, Y, Z)`) to multiples of Paulis. -/
def IsTwoQubitClifford (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ k l : Fin 4, ∃ (c : ℂ) (k' l' : Fin 4),
    U * (pauliFam k ⊗ₖ pauliFam l) * star U = c • (pauliFam k' ⊗ₖ pauliFam l')

theorem pauliFam_mem_unitaryGroup (k : Fin 4) : pauliFam k ∈ unitaryGroup (Fin 2) ℂ := by
  fin_cases k
  · exact one_mem _
  · exact pauliX_isHermitianInvolution.mem_unitaryGroup
  · exact pauliY_isHermitianInvolution.mem_unitaryGroup
  · exact pauliZ_isHermitianInvolution.mem_unitaryGroup

/-- A unitary multiple of a unitary has a unit-modulus coefficient. -/
theorem smul_unitary_coeff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℂ} (hX : X ∈ unitaryGroup n ℂ) {c : ℂ} (hcX : c • X ∈ unitaryGroup n ℂ) :
    star c * c = 1 := by
  have h := mem_unitaryGroup_iff'.mp hcX
  rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff'.mp hX] at h
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  have := congrFun (congrFun h i) i
  simpa using this

/-- **[GC, Lemma 1], easy direction**: a gate locally equivalent to a two-qubit
Clifford gate lies in `L`. The converse is `clifford_of_classL`
(`NLQC.Papers.GonzalesChitambar.LemmaOne`). -/
theorem classL_of_clifford {C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hC : C ∈ unitaryGroup _ ℂ) (hCl : IsTwoQubitClifford C)
    {L₁ M₁ L₂ M₂ : Matrix (Fin 2) (Fin 2) ℂ} (hL₁ : L₁ ∈ unitaryGroup (Fin 2) ℂ)
    (hM₁ : M₁ ∈ unitaryGroup (Fin 2) ℂ) (hL₂ : L₂ ∈ unitaryGroup (Fin 2) ℂ)
    (hM₂ : M₂ ∈ unitaryGroup (Fin 2) ℂ) :
    ClassL ((L₁ ⊗ₖ M₁) * C * (L₂ ⊗ₖ M₂)) := by
  refine ⟨star L₂, Unitary.star_mem hL₂, fun j => ?_⟩
  have hσ : sigma j = pauliFam (j.succ) := by fin_cases j <;> rfl
  obtain ⟨c, k', l', h⟩ := hCl j.succ 0
  have hcU : c • (pauliFam k' ⊗ₖ pauliFam l') ∈ unitaryGroup _ ℂ := by
    rw [← h]
    refine mul_mem (mul_mem hC (kronecker_mem_unitaryGroup (pauliFam_mem_unitaryGroup _)
      (pauliFam_mem_unitaryGroup _))) (Unitary.star_mem hC)
  have hc := smul_unitary_coeff (kronecker_mem_unitaryGroup (pauliFam_mem_unitaryGroup k')
    (pauliFam_mem_unitaryGroup l')) hcU
  refine ⟨L₁ * (c • pauliFam k') * star L₁, M₁ * pauliFam l' * star M₁, ?_, ?_, ?_⟩
  · refine mul_mem (mul_mem hL₁ ?_) (Unitary.star_mem hL₁)
    rw [mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm,
      mem_unitaryGroup_iff'.mp (pauliFam_mem_unitaryGroup k'), hc, one_smul]
  · exact mul_mem (mul_mem hM₁ (pauliFam_mem_unitaryGroup l')) (Unitary.star_mem hM₁)
  · have hLa : L₂ * L₂ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hL₂
    have hMa : M₂ * M₂ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hM₂
    have e : (L₂ ⊗ₖ M₂) * ((star L₂ * sigma j * star (star L₂)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        star (L₂ ⊗ₖ M₂) = pauliFam j.succ ⊗ₖ pauliFam 0 := by
      simp only [star_eq_conjTranspose, conjTranspose_conjTranspose, conjTranspose_kronecker]
      rw [hσ, show pauliFam 0 = 1 from rfl, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one, hMa]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [hLa, Matrix.one_mul, Matrix.mul_assoc, hLa, Matrix.mul_one]
    calc (L₁ ⊗ₖ M₁) * C * (L₂ ⊗ₖ M₂) *
          ((star L₂ * sigma j * star (star L₂)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          star ((L₁ ⊗ₖ M₁) * C * (L₂ ⊗ₖ M₂))
        = (L₁ ⊗ₖ M₁) * (C * ((L₂ ⊗ₖ M₂) *
          ((star L₂ * sigma j * star (star L₂)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            star (L₂ ⊗ₖ M₂)) * star C) * star (L₁ ⊗ₖ M₁) := by
          simp only [star_mul, Matrix.mul_assoc]
      _ = (L₁ ⊗ₖ M₁) * (c • (pauliFam k' ⊗ₖ pauliFam l')) * star (L₁ ⊗ₖ M₁) := by
          rw [e, h]
      _ = _ := by
          simp only [star_eq_conjTranspose, conjTranspose_kronecker]
          rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
            ← smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

/-- **[GC, Prop. 1] for locally Clifford gates**: two Bell pairs suffice. -/
theorem hasApproxLOSCCS_of_clifford {C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hC : C ∈ unitaryGroup _ ℂ) (hCl : IsTwoQubitClifford C)
    {L₁ M₁ L₂ M₂ : Matrix (Fin 2) (Fin 2) ℂ} (hL₁ : L₁ ∈ unitaryGroup (Fin 2) ℂ)
    (hM₁ : M₁ ∈ unitaryGroup (Fin 2) ℂ) (hL₂ : L₂ ∈ unitaryGroup (Fin 2) ℂ)
    (hM₂ : M₂ ∈ unitaryGroup (Fin 2) ℂ) :
    HasApproxLOSCCS ((L₁ ⊗ₖ M₁) * C * (L₂ ⊗ₖ M₂)) 4 0 2 :=
  classL_hasApproxLOSCCS (mul_mem (mul_mem (kronecker_mem_unitaryGroup hL₁ hM₁) hC)
    (kronecker_mem_unitaryGroup hL₂ hM₂)) (classL_of_clifford hC hCl hL₁ hM₁ hL₂ hM₂)

end Clifford

end NLQC.Papers.GonzalesChitambar
