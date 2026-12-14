module

public import NLQC.Core.Protocols.LocalDiscrimination
public import NLQC.Papers.GeorgeOrthogonalityBroadcasting.QutritSeparation

@[expose] public section

/-!
# A product ensemble distinguishable by LOSQC but not by LOSCC
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

/-- The basis vector `|θ⟩` of `ℂ³`. -/
def ket3 (θ : Fin 3) : Fin 3 → ℂ := Pi.single θ 1

/-- Alice's states of `cor:LOSQC-LOSCC-separation`. -/
def corAlice (k : Fin 3 × Fin 2) : Fin 3 → ℂ := ket3 k.1

/-- Bob's states of `cor:LOSQC-LOSCC-separation`. -/
noncomputable def corBob (k : Fin 3 × Fin 2) : Fin 3 → ℂ := qutritState k.1 k.2

theorem star_ket3_dot (θ : Fin 3) : star (ket3 θ) ⬝ᵥ ket3 θ = 1 := by
  fin_cases θ <;> simp [ket3, dotProduct, Fin.sum_univ_three]

/-! ### LOSQC -/

/-- Alice copies her classical input: `U|θ⟩ = |θ⟩_{A₀}|θ⟩_{B₁}`. -/
def copyIso : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  of fun p θ => if p.1 = θ ∧ p.2 = θ then 1 else 0

theorem copyIso_isometry : IsIsometry copyIso := by
  unfold IsIsometry
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [copyIso, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three]

theorem copyIso_mulVec (θ : Fin 3) : copyIso *ᵥ ket3 θ = prod2 (ket3 θ) (ket3 θ) := by
  funext ⟨a, b⟩
  fin_cases θ <;> fin_cases a <;> fin_cases b <;>
    simp [copyIso, ket3, prod2, mulVec, dotProduct, Fin.sum_univ_three]

/-- Bob's broadcasting isometry `ℂ³ → ℂ²_{B₀} ⊗ ℂ²_{A₁}` (`qutritIso`). -/
noncomputable def bobIso : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  of fun p k => qutritIso (p, ()) k

theorem bobIso_isometry : IsIsometry bobIso := by
  have h := qutritIso_isometry
  unfold IsIsometry at h ⊢
  ext k l
  have := congrFun (congrFun h k) l
  simpa [bobIso, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type] using this

theorem bobIso_mulVec (θ : Fin 3) (i : Fin 2) :
    bobIso *ᵥ qutritState θ i = prod2 (qubitVec θ i) (qubitVec θ i) := by
  funext p
  have := congrFun (qutritIso_mulVec θ i) (p, ())
  simpa [bobIso, prod2, prodVec, mulVec, dotProduct] using this

/-- `Σ_θ |θ⟩⟨θ| = 1`. -/
theorem sum_pureState_ket3 : ∑ θ, pureState (ket3 θ) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [ket3, pureState_apply, Fin.sum_univ_three, Matrix.sum_apply]

/-- Alice's readout `|θ⟩⟨θ| ⊗ (qubit basis θ)` on `A₀ ⊗ A₁`. -/
noncomputable def corAlicePOVM : FinitePOVM (Fin 3 × Fin 2) (Fin 3 × Fin 2) where
  effect k := pureState (ket3 k.1) ⊗ₖ (qubitPOVM k.1).effect k.2
  positive k := (posSemidef_vecMulVec_self_star _).kronecker ((qubitPOVM k.1).positive k.2)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← kron_sum, (qubitPOVM _).normalized, ← sum_kron, sum_pureState_ket3,
      one_kronecker_one]

/-- Bob's readout `(qubit basis θ) ⊗ |θ⟩⟨θ|` on `B₀ ⊗ B₁`. -/
noncomputable def corBobPOVM : FinitePOVM (Fin 2 × Fin 3) (Fin 3 × Fin 2) where
  effect k := (qubitPOVM k.1).effect k.2 ⊗ₖ pureState (ket3 k.1)
  positive k := ((qubitPOVM k.1).positive k.2).kronecker (posSemidef_vecMulVec_self_star _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_kron, (qubitPOVM _).normalized]
    rw [← kron_sum, sum_pureState_ket3, one_kronecker_one]

/-- The LOSQC strategy: copy `θ`, broadcast the qutrit, read out locally. -/
noncomputable def corStrategy :
    LOSQCStrategy (Fin 3) (Fin 3) (Fin 3) (Fin 3) (Fin 2) (Fin 2) (Fin 3 × Fin 2) where
  U := copyIso
  U_isometry := copyIso_isometry
  V := bobIso
  V_isometry := bobIso_isometry
  alice := corAlicePOVM
  bob := corBobPOVM

theorem corStrategy_out (k : Fin 3 × Fin 2) :
    corStrategy.out (corAlice k) (corBob k) =
      prod2 (prod2 (ket3 k.1) (qubitVec k.1 k.2)) (prod2 (qubitVec k.1 k.2) (ket3 k.1)) := by
  funext p
  simp only [LOSQCStrategy.out, corStrategy, corAlice, corBob, copyIso_mulVec, bobIso_mulVec,
    prod2]
  ring

/-- **`cor:LOSQC-LOSCC-separation`, LOSQC part.** -/
theorem qutritProduct_LOSQC : LOSQCDistinguishable corAlice corBob := by
  refine ⟨Fin 3, Fin 3, Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, corStrategy, fun k => ?_⟩
  have he : star (ket3 k.1) ⬝ᵥ (pureState (ket3 k.1) *ᵥ ket3 k.1) = 1 := by
    rw [pureState_mulVec, star_ket3_dot, one_smul, star_ket3_dot]
  have hq : star (qubitVec k.1 k.2) ⬝ᵥ
      ((qubitPOVM k.1).effect k.2 *ᵥ qubitVec k.1 k.2) = 1 := by
    show star (qubitVec k.1 k.2) ⬝ᵥ (pureState (qubitVec k.1 k.2) *ᵥ qubitVec k.1 k.2) = 1
    rw [pureState_mulVec, star_qubitVec_dot, one_smul, star_qubitVec_dot]
  simp only [LOSQCStrategy.prob, corStrategy_out]
  show (star _ ⬝ᵥ ((corAlicePOVM.effect k ⊗ₖ corBobPOVM.effect k) *ᵥ _)).re = 1
  simp only [corAlicePOVM, corBobPOVM, kron_mulVec_prod2, star_prod2_dot, he, hq]
  norm_num

/-! ### LOSCC -/

/-- **`cor:LOSQC-LOSCC-separation`, LOSCC part.** -/
theorem qutritProduct_not_LOSCC : ¬ LOSCCDistinguishable corAlice corBob := fun h =>
  not_hasSeparatingPOVM
    (hasSeparatingPOVM_of_LOSCC (α := ket3) (β := qutritState) star_ket3_dot
      star_qutritState_dot h)

/-- **`cor:LOSQC-LOSCC-separation`**: the six product states `|θ⟩|ψ_{i|θ}⟩` are perfectly
distinguishable by LOSQC but not by LOSCC. -/
theorem losqc_loscc_separation :
    LOSQCDistinguishable corAlice corBob ∧ ¬ LOSCCDistinguishable corAlice corBob :=
  ⟨qutritProduct_LOSQC, qutritProduct_not_LOSCC⟩

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
