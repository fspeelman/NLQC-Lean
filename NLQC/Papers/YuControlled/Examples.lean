module

public import NLQC.Papers.YuControlled.ControlledGroup
public import NLQC.Math.PauliString

@[expose] public section

/-!
# Yu, Examples 1 and 2, and a non-Abelian test
-/

namespace NLQC.Papers.YuControlled

open Matrix Complex NLQC NLQC.Core NLQC.Math
open scoped Kronecker

/-- The Klein four-group `C₂ × C₂`, written multiplicatively. -/
abbrev Klein := Multiplicative (Fin 2 × Fin 2)

/-- The Pauli index of `(a, b) ∈ C₂ × C₂`: `(0,0) ↦ I`, `(1,0) ↦ X`, `(1,1) ↦ Y`, `(0,1) ↦ Z`
(indices of `NLQC.Math.pauliMat`). -/
def kleinIdx (g : Klein) : Fin 4 := ![![0, 3], ![1, 2]] (Multiplicative.toAdd g).1
  (Multiplicative.toAdd g).2

/-- The group element labelling the Pauli `pauliMat k`. -/
def kleinOfIdx : Fin 4 → Klein :=
  ![Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1),
    Multiplicative.ofAdd (0, 1)]

theorem kleinIdx_kleinOfIdx (k : Fin 4) : kleinIdx (kleinOfIdx k) = k := by
  revert k
  decide

theorem kleinIdx_mul (g h : Klein) : kleinIdx (g * h) = pauliMulIdx (kleinIdx g) (kleinIdx h) := by
  revert g h
  decide

theorem norm_pauliMulPhase (a b : Fin 4) : ‖pauliMulPhase a b‖ = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliMulPhase]

theorem pauliMat_mem_unitaryGroup (a : Fin 4) : pauliMat a ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_pauliMat, pauliMat_mul_self]

/-- **The Paulis as a projective representation of `C₂ × C₂`**, with factor system the Pauli
multiplication phases. -/
noncomputable def kleinPauli : UnitaryProjectiveRep Klein (Fin 2) where
  toFun g := pauliMat (kleinIdx g)
  factor g h := pauliMulPhase (kleinIdx g) (kleinIdx h)
  mem_unitaryGroup g := pauliMat_mem_unitaryGroup _
  map_one := rfl
  map_mul g h := by rw [pauliMat_mul_eq, kleinIdx_mul]
  norm_factor g h := norm_pauliMulPhase _ _

theorem kleinPauli_kleinOfIdx (k : Fin 4) : kleinPauli (kleinOfIdx k) = pauliMat k := by
  change pauliMat (kleinIdx (kleinOfIdx k)) = _
  rw [kleinIdx_kleinOfIdx]

theorem card_klein : Fintype.card Klein = 4 := rfl

/-- **The Pauli representation is genuinely projective**: no rephasing `c(g) V(g)` with
nonzero `c` is a linear representation, since `X Z = -Z X` in the Abelian group `C₂ × C₂`. -/
theorem kleinPauli_not_linear :
    ¬ ∃ c : Klein → ℂ, (∀ g, c g ≠ 0) ∧
      ∀ g h, (c g • kleinPauli g) * (c h • kleinPauli h) = c (g * h) • kleinPauli (g * h) := by
  rintro ⟨c, hc, hmul⟩
  set x := kleinOfIdx 1
  set z := kleinOfIdx 3
  have hxz := hmul x z
  have hzx := hmul z x
  rw [mul_comm z x, ← hxz, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (c z)] at hzx
  have hne : c x * c z ≠ 0 := mul_ne_zero (hc x) (hc z)
  have h := smul_right_injective _ hne hzx
  rw [kleinPauli_kleinOfIdx, kleinPauli_kleinOfIdx] at h
  have := congrFun (congrFun h 0) 1
  simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

variable {ιA : Type} [Fintype ιA] [DecidableEq ιA]

/-- **[Yu, Example 1]** For orthogonal projectors `P₀, …, P₃` of any rank on Alice's space,
`∑ₖ Pₖ ⊗ σₖ` (`σ = I, X, Y, Z`) has an exact LOSCC protocol with a maximally entangled
resource of Schmidt rank `4`. -/
theorem exampleOne_hasExactLOSCC (P : ProjectiveResolution (Fin 4) ιA) :
    HasExactLOSCC (∑ k, P.proj k ⊗ₖ pauliMat k) 4 := by
  have h := hasExactLOSCC_controlledProjectiveRep kleinPauli P kleinOfIdx
  simpa only [controlledGate, kleinPauli_kleinOfIdx, card_klein] using h

/-- **[Yu, Example 2]** For orthogonal projectors `P₀, P₁, P₂` of any rank on Alice's space,
`P₀ ⊗ I + P₁ ⊗ X + P₂ ⊗ Z` has an exact LOSCC protocol with a maximally entangled resource of
Schmidt rank `4` (2 ebits): the controlled operators are a subset of the Pauli
representation of `C₂ × C₂`. -/
theorem exampleTwo_hasExactLOSCC (P : ProjectiveResolution (Fin 3) ιA) :
    HasExactLOSCC (P.proj 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + P.proj 1 ⊗ₖ pauliMat 1 +
      P.proj 2 ⊗ₖ pauliMat 3) 4 := by
  have h := hasExactLOSCC_controlledProjectiveRep kleinPauli P
    (fun i => kleinOfIdx (![0, 1, 3] i))
  simp only [controlledGate, kleinPauli_kleinOfIdx, card_klein, Fin.sum_univ_three] at h
  simpa [pauliMat_zero] using h

/-- **A non-Abelian test**: the controlled permutation representation of `S₃`,
`∑_{σ ∈ S₃} |σ⟩⟨σ| ⊗ Π_σ` with `Π_σ = ∑ⱼ |σ j⟩⟨j|` on `ℂ³`, has an exact LOSCC protocol with
a maximally entangled resource of Schmidt rank `|S₃| = 6`. -/
theorem permThree_hasExactLOSCC :
    HasExactLOSCC (controlledUnitary (UnitaryProjectiveRep.permRep (Fin 3))) 6 :=
  controlledProjectiveGroup_hasExactLOSCC (UnitaryProjectiveRep.permRep (Fin 3))

end NLQC.Papers.YuControlled
