module

public import NLQC.Core.Protocols.ControlledTasks

@[expose] public section

/-!
# Qubit bases and CNOT

* `compVec`, `hadVec`: the computational and Hadamard bases of a qubit; `compVec₂`, `bellVec`:
  the computational and Bell bases of two qubits, with the labelling
  `Ψ_{ij} = (X^i Z^j ⊗ 1) Ψ_{00}` of arXiv:2606.26354v2 (`lem:fBB84tofBell`).
* `qubitBasis b`: the computational (`false`) or Hadamard (`true`) basis.
* `cnot`: `|a, b⟩ ↦ |a, a + b⟩`; a self-adjoint permutation matrix.
* `*_complete`: each family is an orthonormal basis (`Σ_i v_i v_i† = 1`).
* `measureIH QB b`: the `f`-measure`(I, H)` targets (`def:qubitfbb84` of arXiv:2505.23893v3,
  `def:f-measure` of arXiv:2606.26354v2): measure-and-copy in the computational (`false`) or
  Hadamard (`true`) basis, Bob's quantum input `QB` discarded.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

/-- The computational basis `|i⟩` of a qubit. -/
def compVec (i : Fin 2) : Fin 2 → ℂ := fun q => if q = i then 1 else 0

/-- The Hadamard basis `|+⟩, |-⟩`: `H|i⟩ = (|0⟩ + (-1)^i |1⟩)/√2`. -/
noncomputable def hadVec (i : Fin 2) : Fin 2 → ℂ :=
  fun q => ((Real.sqrt 2)⁻¹ : ℂ) * (if q = 1 ∧ i = 1 then -1 else 1)

/-- The computational basis of two qubits. -/
def compVec₂ (ij : Fin 2 × Fin 2) : Fin 2 × Fin 2 → ℂ :=
  fun q => compVec ij.1 q.1 * compVec ij.2 q.2

/-- The Bell basis `Ψ_{ij} = (X^i Z^j ⊗ 1)(|00⟩ + |11⟩)/√2`: amplitude `(-1)^{j b}/√2` on
`|a, b⟩` with `a + i = b`. -/
noncomputable def bellVec (ij : Fin 2 × Fin 2) : Fin 2 × Fin 2 → ℂ :=
  fun q => if q.1 + ij.1 = q.2 then ((Real.sqrt 2)⁻¹ : ℂ) * (if ij.2 = 1 ∧ q.2 = 1 then -1 else 1)
    else 0

/-- `CNOT|a, b⟩ = |a, a + b⟩`. -/
def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0

theorem sqrt_two_inv_mul_self : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem star_sqrt_two_inv : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

theorem compVec_complete (q q' : Fin 2) :
    ∑ i, compVec i q * star (compVec i q') = if q = q' then 1 else 0 := by
  fin_cases q <;> fin_cases q' <;> simp [compVec]

theorem hadVec_complete (q q' : Fin 2) :
    ∑ i, hadVec i q * star (hadVec i q') = if q = q' then 1 else 0 := by
  have h := sqrt_two_inv_mul_self
  fin_cases q <;> fin_cases q' <;>
    simp [hadVec, Fin.sum_univ_two] <;> linear_combination 2 * h

theorem compVec₂_complete (q q' : Fin 2 × Fin 2) :
    ∑ i, compVec₂ i q * star (compVec₂ i q') = if q = q' then 1 else 0 := by
  obtain ⟨a, b⟩ := q
  obtain ⟨a', b'⟩ := q'
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [compVec₂, compVec, Fintype.sum_prod_type]

theorem bellVec_complete (q q' : Fin 2 × Fin 2) :
    ∑ i, bellVec i q * star (bellVec i q') = if q = q' then 1 else 0 := by
  have h := sqrt_two_inv_mul_self
  obtain ⟨a, b⟩ := q
  obtain ⟨a', b'⟩ := q'
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [bellVec, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    linear_combination 2 * h

theorem cnot_conjTranspose : cnotᴴ = cnot := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [cnot]

theorem isIsometry_cnot : IsIsometry cnot := by
  unfold IsIsometry
  rw [cnot_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The single-qubit measurement basis: computational (`false`) or Hadamard (`true`). -/
noncomputable def qubitBasis (b : Bool) : Fin 2 → Fin 2 → ℂ := if b then hadVec else compVec

theorem qubitBasis_complete (b : Bool) (q q' : Fin 2) :
    ∑ i, qubitBasis b i q * star (qubitBasis b i q') = if q = q' then 1 else 0 := by
  cases b
  · exact compVec_complete q q'
  · exact hadVec_complete q q'

/-- The `f`-measure`(I, H)` targets: measure-and-copy in the computational (`false`) or
Hadamard (`true`) basis. Bob's quantum input `QB` is discarded. -/
noncomputable def measureIH (QB : Type) [Fintype QB] (b : Bool) :
    Matrix (Fin 2 × QB) (Fin 2 × QB) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (measureCopy (if b then hadVec else compVec)).comp (ptraceB (Fin 2) QB)

end NLQC.Core
