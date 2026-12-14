module

public import NLQC.Core.Unitaries.Cartan

@[expose] public section

/-!
# Two-qubit unitaries via Cartan decomposition

By the Cartan decomposition (`cartan_decomposition`), every two-qubit unitary is a
global phase times local unitaries around a Cartan core `cartanCore a b c`.
Local unitaries and global phases are free for LOSCC protocols
(`HasApproxLOSCCS.local_mul`, `HasApproxLOSCCS.smul'`), reducing any two-qubit
unitary to its Cartan core or the product of its three commuting Pauli rotations.
-/

namespace NLQC.Core

open Matrix Complex
open scoped Kronecker

section Conditional

/-- Local unitaries are free, also when the resource entropy is tracked. -/
theorem HasApproxLOSCCS.local_mul {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCS U R ε E) {LA MA : Matrix ιA ιA ℂ} {LB MB : Matrix ιB ιB ℂ}
    (hLA : LA ∈ unitaryGroup ιA ℂ) (hLB : LB ∈ unitaryGroup ιB ℂ)
    (hMA : MA ∈ unitaryGroup ιA ℂ) (hMB : MB ∈ unitaryGroup ιB ℂ) :
    HasApproxLOSCCS ((LA ⊗ₖ LB) * U * (MA ⊗ₖ MB)) R ε E := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK, hE⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, localConj P hLA hLB hMA hMB, ?_, hK, hE⟩
  rw [operationalChannel_localConj, NLQC.ClassicalCommunication.adConj_mul_eq_comp,
    NLQC.ClassicalCommunication.adConj_mul_eq_comp, LinearMap.comp_assoc]
  exact (diamondError_adConj_sandwich_le _ _ (kronecker_mem_unitaryGroup hLA hLB)
    (kronecker_mem_unitaryGroup hMA hMB)).trans hP

/-- A global phase is free, also when the resource entropy is tracked. -/
theorem HasApproxLOSCCS.smul' {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε E : ℝ}
    (h : HasApproxLOSCCS U R ε E) {c : ℂ} (hc : star c * c = 1) :
    HasApproxLOSCCS (c • U) R ε E := by
  have hcU : c • (1 : Matrix ιA ιA ℂ) ∈ unitaryGroup ιA ℂ := by
    rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul, hc,
      one_smul]
  have := h.local_mul hcU (one_mem _) (one_mem _) (one_mem _)
  rwa [smul_kronecker, one_kronecker_one, Matrix.mul_one, smul_mul, Matrix.one_mul] at this

theorem pauliAxis_isHermitianInvolution (k : Fin 3) :
    IsHermitianInvolution (![pauliX, pauliY, pauliZ] k) := by
  fin_cases k
  · exact pauliX_isHermitianInvolution
  · exact pauliY_isHermitianInvolution
  · exact pauliZ_isHermitianInvolution

theorem commute_pauliAxis (k l : Fin 3) :
    Commute (![pauliX, pauliY, pauliZ] k ⊗ₖ ![pauliX, pauliY, pauliZ] k)
      (![pauliX, pauliY, pauliZ] l ⊗ₖ ![pauliX, pauliY, pauliZ] l) := by
  fin_cases k <;> fin_cases l
  all_goals first
    | exact Commute.refl _
    | exact commute_pauliXX_pauliYY | exact commute_pauliXX_pauliZZ
    | exact commute_pauliYY_pauliZZ | exact commute_pauliXX_pauliYY.symm
    | exact commute_pauliXX_pauliZZ.symm | exact commute_pauliYY_pauliZZ.symm

theorem cartanCore_eq_noncommProd (a b c : ℝ) :
    (Finset.univ : Finset (Fin 3)).noncommProd
      (fun x => involutionRotation (![pauliX, pauliY, pauliZ] x ⊗ₖ ![pauliX, pauliY, pauliZ] x)
        (![a, b, c] x)) (fun x _ y _ _ => commute_involutionRotation (commute_pauliAxis x y) _ _) =
      cartanCore a b c := by
  simp [Finset.noncommProd, Fin.univ_val_map, cartanCore, pauliXX, pauliYY, pauliZZ]

/-- **Two-qubit gates from Cartan cores** (`cartan_decomposition`). Local unitaries and a global
phase are free, so if every Cartan core `cartanCore a b c` has an LOSCC protocol with Schmidt
rank `≤ R`, error `≤ ε` and entropy `≤ E`, so has every two-qubit unitary. -/
theorem hasApproxLOSCCS_twoQubit_of_cartanCore {R : ℕ} {ε E : ℝ}
    (h : ∀ a b c : ℝ, HasApproxLOSCCS (cartanCore a b c) R ε E)
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) :
    HasApproxLOSCCS U R ε E := by
  obtain ⟨A₁, B₁, A₂, B₂, φ, a, b, c, hA₁, hB₁, hA₂, hB₂, rfl⟩ := cartan_decomposition hU
  exact ((h a b c).local_mul hA₁ hB₁ hA₂ hB₂).smul' (exp_mul_I_star_mul φ)

/-- **Two-qubit gates from the three Cartan rotations.** If every product of the three commuting
rotations `exp(iαₓ σₓ ⊗ σₓ)`, `σ ∈ {X, Y, Z}`, has an LOSCC protocol with per-rotation cost
`(r, δ, E)` (Schmidt rank `r^m`, error `m δ`, entropy `m E`, `m = 3`), every two-qubit unitary has
Schmidt rank `≤ r³`, error `≤ 3δ` and entropy `≤ 3E`. -/
theorem hasApproxLOSCCS_twoQubit_of_noncommProd {r : ℕ} {δ E : ℝ}
    (h : ∀ α : Fin 3 → ℝ, HasApproxLOSCCS ((Finset.univ : Finset (Fin 3)).noncommProd
        (fun x => involutionRotation (![pauliX, pauliY, pauliZ] x ⊗ₖ ![pauliX, pauliY, pauliZ] x)
          (α x)) (fun x _ y _ _ => commute_involutionRotation (commute_pauliAxis x y) _ _))
      (r ^ (Finset.univ : Finset (Fin 3)).card) ((Finset.univ : Finset (Fin 3)).card * δ)
      ((Finset.univ : Finset (Fin 3)).card * E))
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) :
    HasApproxLOSCCS U (r ^ 3) (3 * δ) (3 * E) := by
  refine hasApproxLOSCCS_twoQubit_of_cartanCore (fun a b c => ?_) hU
  have h' := h ![a, b, c]
  rw [cartanCore_eq_noncommProd, Finset.card_univ, Fintype.card_fin] at h'
  push_cast at h'
  exact h'

/-- `diag(1, 1, 1, e^{4iα})` equals `e^{iα} (e^{-iα Z} ⊗ e^{-iα Z}) e^{iα Z⊗Z}`. -/
theorem controlledPhase_eq (α : ℝ) :
    controlledPhase (4 * α) = exp ((α : ℂ) * I) •
      ((involutionRotation pauliZ (-α) ⊗ₖ involutionRotation pauliZ (-α)) *
        involutionRotation pauliZZ α * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1)) := by
  have hz : exp ((α : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have h4 : exp (4 * (α : ℂ) * I) = exp ((α : ℂ) * I) ^ 4 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have hn' : exp (-((α : ℂ) * I)) = (exp ((α : ℂ) * I))⁻¹ := Complex.exp_neg _
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [controlledPhase, qubitCornerPhase, involutionRotation, pauliZ, pauliZZ, Matrix.mul_apply,
      Fintype.sum_prod_type, h4, hn', neg_mul] <;>
    field_simp <;> ring

end Conditional

end NLQC.Core
