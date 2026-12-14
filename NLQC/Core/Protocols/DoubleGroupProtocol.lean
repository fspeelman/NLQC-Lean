module

public import NLQC.Core.Protocols.FiniteGroupProtocol
public import NLQC.Core.Protocols.Composition

@[expose] public section

/-!
# The double-group fast protocol

Source: Yu–Griffiths–Cohen, arXiv:1109.5013v2, Sec. III (`sbct3.1`, Fig. 4, `eqn13`,
`eqn14`).

Let `G` be a finite Abelian group and `W_f = U_f ⊗ V_f` (`f ∈ G`) local unitaries with
`W_g W_f = λ(g, f) W_{g+f}`. The target is `𝒰 = ∑_f c(f) W_f`. The parties share
`|G|^{-1/2} ∑_f |f⟩|f⟩`; Alice applies the controlled `U_f` and measures her register in
the rows of a matrix `T` (`Tᴴ T = 1`), Bob applies the controlled `V_f` and measures in the
rows of `C` (`Cᴴ C = 1`). The branch `(l, m)` is `|G|^{-1/2} ∑_f T_{lf} C_{mf} W_f`
(`branch_doubleMeasurement`).

The **fast condition** asks that each entrywise product of a row of `T` and a row of `C` is a
multiple of a twisted shift of the coefficients:
`T_{lh} C_{mh} = κ(l, m) λ(g, h - g) c(h - g)` with `g = g(l, m)`. Then the branch is
`|G|^{-1/2} κ(l, m) W_g 𝒰` (`branch_doubleMeasurement_eq`), so correcting by `W_g†` implements
`𝒰` exactly with a maximally entangled resource of Schmidt rank `|G|`
(`hasExactLOSCC_doubleGroup`). In the paper this condition is `C Z_l = P̃_l C` (`eqn14`) for
the slow protocol's matrices; here it is stated directly for the two measurement bases.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

variable {G ιA ιB L M : Type} [Fintype G] [DecidableEq G] [Nonempty G]
variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
variable [Fintype L] [Fintype M]

section Kraus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Fintype K]

/-- The controlled family `∑_f Γ_f ⊗ |f⟩⟨f|` followed by the readout of row `l` of `T` on
the register: `K_l = ∑_f T_{lf} Γ_f ⊗ ⟨f|`. -/
def controlledRowKraus (Γ : G → Matrix ι ι ℂ) (T : Matrix K G ℂ) (l : K) :
    Matrix ι (ι × G) ℂ :=
  of fun i p => T l p.2 * Γ p.2 i p.1

omit [Fintype G] [Nonempty G] in
theorem sum_controlledRowKraus (Γ : G → Matrix ι ι ℂ) (hΓ : ∀ f, (Γ f)ᴴ * Γ f = 1)
    (T : Matrix K G ℂ) (hT : Tᴴ * T = 1) :
    ∑ l, (controlledRowKraus Γ T l)ᴴ * controlledRowKraus Γ T l = 1 := by
  ext ⟨j, f⟩ ⟨j', f'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, controlledRowKraus,
    of_apply, star_mul']
  have h : ∀ l i, star (T l f) * star (Γ f i j) * (T l f' * Γ f' i j') =
      (star (T l f) * T l f') * (star (Γ f i j) * Γ f' i j') := fun _ _ => by ring
  simp only [h, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hT' : ∑ l, star (T l f) * T l f' = if f = f' then 1 else 0 := by
    have := congrFun (congrFun hT f) f'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [hT']
  by_cases hf : f = f'
  · subst hf
    have := congrFun (congrFun (hΓ f) j) j'
    simp only [Matrix.mul_apply, conjTranspose_apply] at this
    simp only [↓reduceIte, one_mul]
    rw [this]
    by_cases hj : j = j' <;> simp [Matrix.one_apply, hj]
  · simp [hf]

omit [Fintype G] [DecidableEq G] [Nonempty G] [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem controlledRowKraus_slice (Γ : G → Matrix ι ι ℂ) (T : Matrix K G ℂ) (l : K) (f : G) :
    (controlledRowKraus Γ T l).submatrix id (fun a => (a, f)) = T l f • Γ f := by
  ext i j
  simp [controlledRowKraus]

end Kraus

variable (ΓA : G → Matrix ιA ιA ℂ) (ΓB : G → Matrix ιB ιB ℂ)
variable (hΓA : ∀ f, ΓA f ∈ unitaryGroup ιA ℂ) (hΓB : ∀ f, ΓB f ∈ unitaryGroup ιB ℂ)
variable (T : Matrix L G ℂ) (C : Matrix M G ℂ) (hT : Tᴴ * T = 1) (hC : Cᴴ * C = 1)

include hΓA hΓB hT hC in
/-- The double-group shared measurement: maximally entangled resource on `G × G`, controlled
`U_f` and `V_f`, readouts in the rows of `T` and `C`. -/
noncomputable def doubleMeasurement : SharedMeasurement ιA ιB G G L M where
  resource := maxEntangled G
  resource_unit := isUnitVector_maxEntangled
  krausA := controlledRowKraus ΓA T
  krausB := controlledRowKraus ΓB C
  normalizedA := sum_controlledRowKraus ΓA (fun f => by
    have := hΓA f; rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this) T hT
  normalizedB := sum_controlledRowKraus ΓB (fun f => by
    have := hΓB f; rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at this) C hC

theorem branch_doubleMeasurement (l : L) (m : M) :
    (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC).branch l m =
      ∑ f, ((invSqrtCard G : ℂ) * (T l f * C m f)) • (ΓA f ⊗ₖ ΓB f) := by
  rw [SharedMeasurement.branch, kronecker_mul_insertResource]
  simp only [doubleMeasurement, controlledRowKraus_slice, maxEntangled, smul_kronecker,
    kronecker_smul, smul_smul, ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  ring

section Abelian

variable [AddCommGroup G]

/-- **Branch identity under the fast condition.** If
`T_{lh} C_{mh} = κ λ(g, h - g) c(h - g)` for all `h`, the branch `(l, m)` is
`|G|^{-1/2} κ W_g 𝒰`. -/
theorem branch_doubleMeasurement_eq (lam : G → G → ℂ) (c : G → ℂ)
    (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g + f) ⊗ₖ ΓB (g + f)))
    (l : L) (m : M) (g : G) (κ : ℂ)
    (hfast : ∀ h, T l h * C m h = κ * (lam g (h - g) * c (h - g))) :
    (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC).branch l m =
      ((invSqrtCard G : ℂ) * κ) • ((ΓA g ⊗ₖ ΓB g) * ∑ f, c f • (ΓA f ⊗ₖ ΓB f)) := by
  rw [branch_doubleMeasurement, Matrix.mul_sum, Finset.smul_sum]
  simp only [Matrix.mul_smul, hmul, smul_smul]
  rw [← Equiv.sum_comp (Equiv.addLeft g)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.coe_addLeft, hfast, add_sub_cancel_left]
  congr 1
  ring

variable (lam : G → G → ℂ) (c : G → ℂ)
variable (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g + f) ⊗ₖ ΓB (g + f)))
variable (g : L → M → G) (κ : L → M → ℂ)
variable (hfast : ∀ l m h, T l h * C m h = κ l m * (lam (g l m) (h - g l m) * c (h - g l m)))

include hmul hfast in
/-- The byproduct form of the double-group protocol: byproduct `W_{g(l, m)}`. -/
noncomputable def doubleByproductForm :
    ByproductForm (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC) (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) where
  coeff l m := (invSqrtCard G : ℂ) * κ l m
  byproductA l m := ΓA (g l m)
  byproductB l m := ΓB (g l m)
  byproductA_mem _ _ := hΓA _
  byproductB_mem _ _ := hΓB _
  branch_eq l m := branch_doubleMeasurement_eq ΓA ΓB hΓA hΓB T C hT hC lam c hmul l m _ _
    (hfast l m)

include hΓA hΓB hT hC hmul hfast in
/-- **Double-group fast protocol** [YGC, Sec. III, Fig. 4]: under the fast condition, the
unitary `𝒰 = ∑_f c(f) U_f ⊗ V_f` has an exact LOSCC protocol with a maximally entangled
resource of Schmidt rank `|G|`. -/
theorem hasExactLOSCC_doubleGroup
    (hU : ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ) :
    HasExactLOSCC (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) (Fintype.card G) := by
  set F := doubleByproductForm ΓA ΓB hΓA hΓB T C hT hC lam c hmul g κ hfast
  exact ⟨G, G, L, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, F.protocol, F.operationalChannel_protocol hU,
    (F.hasQuantumFootprint_protocol _).mpr (schmidtRank_le_card_left _)⟩

end Abelian

end NLQC.Core
