module

public import NLQC.Papers.BluhmBeyondClifford.SingleQubitTasks

@[expose] public section

/-!
# Adding measurement angles
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core

variable {X Y : Type}

/-- Three qubits as a triple. -/
def fin3Equiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun x := (x 0, x 1, x 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv x := by
    funext k
    fin_cases k <;> rfl
  right_inv p := rfl

theorem sum_fin3 (F : (Fin 3 → Fin 2) → ℂ) :
    ∑ x, F x = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  rw [← fin3Equiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The `|±⟩`-basis copy `|±⟩ ↦ |±±±⟩`: entry `½` when the parity of `x` is `q`. -/
noncomputable def pmCopy3 : Matrix (Fin 3 → Fin 2) (Fin 2) ℂ :=
  fun x q => if x 0 + x 1 + x 2 = q then 1 / 2 else 0

theorem isIsometry_pmCopy3 : IsIsometry pmCopy3 := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pmCopy3, sum_fin3]
  fin_cases q <;> fin_cases q' <;> simp [Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- The oracles of the construction: Alice's computational measurement and the two rotation
measurements. -/
noncomputable def addOracles (R₁ R₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    Fin 3 → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  ![compOracle, R₁, R₂]

/-- **The construction of `lemma:addingangles`.** -/
noncomputable def addAngles (R₁ R₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  combine (addOracles R₁ R₂) pmCopy3 isIsometry_pmCopy3 (fun _ l => l 0 + l 1 + l 2) f

/-- The measurement vectors of the ideal construction: `½ R_X(θ₁ + θ₂)|a₀ ⊕ a₁ ⊕ a₂⟩`. -/
theorem addVec_eq (θ₁ θ₂ : ℝ) (b : Bool) (a₀ a₁ a₂ : Fin 2) :
    combineVec (![fun _ => compVec, rxPair θ₁, rxPair θ₂] : Fin 3 → Bool → Fin 2 → Fin 2 → ℂ)
      pmCopy3 b ![a₀, a₁, a₂] = (1 / 2 : ℂ) • rxPair (θ₁ + θ₂) b (a₀ + a₁ + a₂) := by
  have hc : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  funext q
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, pmCopy3,
    sum_fin3, Fin.prod_univ_three, Pi.smul_apply, smul_eq_mul]
  cases b <;> fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases q <;>
    simp [rxPair, rxVecs, compVec, Fin.sum_univ_two, hc, Real.cos_add, Real.sin_add, map_ofNat,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> qring

/-- **`lemma:addingangles`**: `f`-measure`(I, R_X(θ₁))` and `f`-measure`(I, R_X(θ₂))` protocols
with errors `δ₁`, `δ₂` give `f`-measure`(I, R_X(θ₁ + θ₂))` with error `δ₁ + δ₂` (one use of
each, plus a local measurement). -/
theorem addAngles_implements {R₁ R₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {θ₁ θ₂ δ₁ δ₂ : ℝ} (h₁ : ImplementsControlled R₁ f (rxTask θ₁) δ₁)
    (h₂ : ImplementsControlled R₂ f (rxTask θ₂) δ₂) :
    ImplementsControlled (addAngles R₁ R₂ f) f (rxTask (θ₁ + θ₂)) (δ₁ + δ₂) := by
  have hv : ∀ j b, IsONB ((![fun _ => compVec, rxPair θ₁, rxPair θ₂] :
      Fin 3 → Bool → Fin 2 → Fin 2 → ℂ) j b) := fun j b => by
    fin_cases j
    · exact isONB_compVec
    · exact isONB_rxPair θ₁ b
    · exact isONB_rxPair θ₂ b
  have hP : ∀ j, ImplementsControlled (addOracles R₁ R₂ j) f
      (measTask ((![fun _ => compVec, rxPair θ₁, rxPair θ₂] :
        Fin 3 → Bool → Fin 2 → Fin 2 → ℂ) j)) ((![0, δ₁, δ₂] : Fin 3 → ℝ) j) := fun j => by
    fin_cases j
    · exact compOracle_implements f
    · exact h₁
    · exact h₂
  have h := combine_implements_of_orth isIsometry_pmCopy3 hv hP (isONB_rxPair (θ₁ + θ₂))
    (out := fun _ l => l 0 + l 1 + l 2)
    (fun _ i => ⟨![i, 0, 0], by simp⟩) ?_
  · unfold addAngles
    simpa [Fin.sum_univ_three] using h
  intro b l j hj
  obtain ⟨a₀, a₁, a₂, rfl⟩ : ∃ a₀ a₁ a₂, l = ![a₀, a₁, a₂] :=
    ⟨l 0, l 1, l 2, (fin3Equiv.left_inv l).symm⟩
  rw [addVec_eq]
  have ho := (isONB_rxPair (θ₁ + θ₂) b).2 j (a₀ + a₁ + a₂)
  have hj' : j ≠ a₀ + a₁ + a₂ := fun h => hj (by simp [h])
  simp only [hj', ↓reduceIte] at ho
  calc ∑ q, star (rxPair (θ₁ + θ₂) b j q) * ((1 / 2 : ℂ) • rxPair (θ₁ + θ₂) b (a₀ + a₁ + a₂)) q
      = (1 / 2 : ℂ) * ∑ q, star (rxPair (θ₁ + θ₂) b j q) * rxPair (θ₁ + θ₂) b (a₀ + a₁ + a₂) q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = 0 := by rw [ho, mul_zero]

end NLQC.Papers.BluhmBeyondClifford
