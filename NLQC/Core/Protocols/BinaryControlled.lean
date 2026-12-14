module

public import NLQC.Core.Models.ClassicalCommunication.FiniteProtocol
public import NLQC.Math.LinearAlgebra.SchmidtOverlap
public import NLQC.Core.Protocols.SchmidtMassBounds

@[expose] public section

/-!
# Binary controlled diagonal gates: definitions and the tail statement

* `ctrlPhase z a j`: the phase of `C(W)` on control `a` and target `j`.
* `binaryControlledDiag z = C(W) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ diag(z)`, with eigenvalues `z : ι → ℂ`.
* `phaseInverse z = T(W)`, `T_{jk} = (1 − z̄_j z_k)⁻¹` off the diagonal and `0`
  on it; `phaseKappa z = κ(W) = ‖T(W)‖_∞`;
  `tailConstant z = c(W) = 2 √((1 + κ)² + κ²)`.
* `choiInfidelity U Φ = 1 − scoreU U Φ`: one minus the Choi fidelity of `Φ`
  with the unitary channel of `U`.
* `SchmidtTailBound`: the Schmidt-tail inequality for pure-resource LOSCC protocols in
  the full finite model (Kraus labels and decoder environments), proved in
  `NLQC.Core.SchmidtTail` (`schmidtTailBound`).
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication

variable {ι : Type*}

/-- The phase `z_j^a` of `C(W)` on control `a` and target `j`. -/
def ctrlPhase (z : ι → ℂ) (a : Fin 2) (j : ι) : ℂ := if a = 0 then 1 else z j

@[simp] theorem ctrlPhase_zero (z : ι → ℂ) (j : ι) : ctrlPhase z 0 j = 1 := rfl

@[simp] theorem ctrlPhase_one (z : ι → ℂ) (j : ι) : ctrlPhase z 1 j = z j := rfl

theorem norm_ctrlPhase {z : ι → ℂ} (hz : ∀ j, ‖z j‖ = 1) (a : Fin 2) (j : ι) :
    ‖ctrlPhase z a j‖ = 1 := by
  unfold ctrlPhase; split_ifs <;> simp [hz]

variable [Fintype ι] [DecidableEq ι]

/-- `C(W) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ diag(z)` [note, `eq:cw`]. -/
def binaryControlledDiag (z : ι → ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  diagonal fun p => ctrlPhase z p.1 p.2

theorem isIsometry_binaryControlledDiag {z : ι → ℂ} (hz : ∀ j, ‖z j‖ = 1) :
    IsIsometry (binaryControlledDiag z) := by
  unfold IsIsometry binaryControlledDiag
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', norm_ctrlPhase hz]
  simp

/-- `T(W)`: `(1 − z̄_j z_k)⁻¹` off the diagonal, `0` on it [note, `eq:T`]. -/
noncomputable def phaseInverse (z : ι → ℂ) : Matrix ι ι ℂ :=
  of fun j k => if j = k then 0 else (1 - star (z j) * z k)⁻¹

/-- `κ(W) = ‖T(W)‖_∞` [note, `eq:T`]. -/
noncomputable def phaseKappa (z : ι → ℂ) : ℝ := opNorm (phaseInverse z)

/-- `c(W) = 2 √((1 + κ)² + κ²)` [note, `eq:cconst`]. -/
noncomputable def tailConstant (z : ι → ℂ) : ℝ :=
  2 * Real.sqrt ((1 + phaseKappa z) ^ 2 + phaseKappa z ^ 2)

theorem phaseKappa_nonneg (z : ι → ℂ) : 0 ≤ phaseKappa z := opNorm_nonneg _

theorem two_le_tailConstant (z : ι → ℂ) : 2 ≤ tailConstant z := by
  have hk := phaseKappa_nonneg z
  have h : 1 ≤ Real.sqrt ((1 + phaseKappa z) ^ 2 + phaseKappa z ^ 2) :=
    Real.one_le_sqrt.mpr (by nlinarith)
  unfold tailConstant; linarith

/-- Choi infidelity `1 − ⟨u|J(Φ)|u⟩` [note, `eq:conventions`]. -/
noncomputable def choiInfidelity {κ : Type*} [Fintype κ] (U : Matrix κ ι ℂ)
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : ℝ :=
  1 - scoreU U Φ

/-- **[note, `lem:tail`]** for pure-resource LOSCC protocols in the full
finite model: if the eigenvalues `z` are distinct and of unit modulus, the
top-`ℓ` mass of the squared Schmidt coefficients of the resource is at most
`ℓ/s + c(W) √δ`, with `δ` the Choi infidelity. -/
def SchmidtTailBound : Prop :=
  ∀ (s : ℕ) (z : Fin s → ℂ), (∀ j, ‖z j‖ = 1) → Function.Injective z →
    ∀ (ρA ρB κA κB σA σB ηA ηB εA εB : Type) [Fintype ρA] [Fintype ρB] [Fintype κA]
      [Fintype κB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA]
      [Fintype εB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
      (P : FiniteClassicalProtocol (Fin 2) (Fin s) ρA ρB κA κB Unit Unit σA σB ηA ηB
        (Fin 2) (Fin s) εA εB) (ℓ : ℕ),
      schmidtMass ℓ (resourceMatrix P.resource) ≤
        ℓ / s + tailConstant z *
          Real.sqrt (choiInfidelity (binaryControlledDiag z) P.operationalChannel)

end NLQC.Core
