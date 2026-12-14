module

public import NLQC.Core.Unitaries.UnitaryMixing

@[expose] public section

/-!
# Private randomness and branchwise-unitary protocols
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

variable {ιA ιB ρA ρB σA σB S : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [Fintype S] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

namespace SharedMeasurement

/-- Replace Alice's Kraus family, keeping the resource and Bob's instrument. -/
def withKrausA {σA' : Type*} [Fintype σA'] (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (KA : σA' → Matrix ιA (ιA × ρA) ℂ) (h : ∑ x, (KA x)ᴴ * KA x = 1) :
    SharedMeasurement ιA ιB ρA ρB σA' σB where
  resource := M.resource
  resource_unit := M.resource_unit
  krausA := KA
  krausB := M.krausB
  normalizedA := h
  normalizedB := M.normalizedB

/-- Alice first samples `s` with probability `p s`, then uses the Kraus family
`KA s`. The sampled label is part of her outcome. -/
noncomputable def mixA (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (KA : S → σA → Matrix ιA (ιA × ρA) ℂ) (hKA : ∀ s, ∑ x, (KA s x)ᴴ * KA s x = 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) :
    SharedMeasurement ιA ιB ρA ρB (S × σA) σB :=
  M.withKrausA (fun q => ((√(p q.1) : ℝ) : ℂ) • KA q.1 q.2) (by
    have h : ∀ s x, (((√(p s) : ℝ) : ℂ) • KA s x)ᴴ * (((√(p s) : ℝ) : ℂ) • KA s x) =
        (p s : ℂ) • ((KA s x)ᴴ * KA s x) := by
      intro s x
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp s)]
    rw [Fintype.sum_prod_type]
    simp only [h, ← Finset.smul_sum, hKA, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul])

theorem branch_mixA (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (KA : S → σA → Matrix ιA (ιA × ρA) ℂ) (hKA : ∀ s, ∑ x, (KA s x)ᴴ * KA s x = 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1) (s : S) (x : σA) (y : σB) :
    (M.mixA KA hKA p hp hsum).branch (s, x) y =
      ((√(p s) : ℝ) : ℂ) • (M.withKrausA (KA s) (hKA s)).branch x y := by
  simp only [branch, mixA, withKrausA, smul_kronecker, Matrix.smul_mul]

variable {M : SharedMeasurement ιA ιB ρA ρB σA σB}
variable {corrA : σA → σB → Matrix ιA ιA ℂ} {corrB : σA → σB → Matrix ιB ιB ℂ}
variable {hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ} {hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ}

/-- **Branchwise-unitary protocols.** If every corrected branch is `a • V`
with `V` unitary, the protocol is within `2 ‖∑ |a|² V - C‖` of `Ad_C`. -/
theorem diamondError_toProtocol_le (a : σA → σB → ℂ) (V : σA → σB → Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hV : ∀ x y, V x y ∈ unitaryGroup (ιA × ιB) ℂ)
    (hbr : ∀ x y, (corrA x y ⊗ₖ corrB x y) * M.branch x y = a x y • V x y)
    {C : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hC : C ∈ unitaryGroup (ιA × ιB) ℂ) :
    diamondError (M.toProtocol corrA corrB hA hB).operationalChannel (adConj C) ≤
      2 * opNorm (∑ x, ∑ y, (Complex.normSq (a x y) : ℂ) • V x y - C) := by
  classical
  by_cases he : IsEmpty (ιA × ιB)
  · have : (M.toProtocol corrA corrB hA hB).operationalChannel = adConj C := by
      ext X i
      exact (he.false i).elim
    rw [this, (diamondError_eq_zero_iff _ _).mpr rfl]
    exact mul_nonneg zero_le_two (opNorm_nonneg _)
  obtain ⟨i⟩ := not_isEmpty_iff.mp he
  have hsum : ∑ x, ∑ y, ((corrA x y ⊗ₖ corrB x y) * M.branch x y)ᴴ *
      ((corrA x y ⊗ₖ corrB x y) * M.branch x y) = 1 := by
    have hcorr : ∀ x y, (corrA x y ⊗ₖ corrB x y)ᴴ * (corrA x y ⊗ₖ corrB x y) = 1 := fun x y =>
      (isIsometry_of_mem_unitaryGroup (hA x y)).kronecker (isIsometry_of_mem_unitaryGroup (hB x y))
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (corrA _ _ ⊗ₖ corrB _ _)ᴴ, hcorr, Matrix.one_mul]
    exact M.sum_conjTranspose_branch_mul_branch
  have hVV : ∀ x y, (V x y)ᴴ * V x y = 1 := fun x y => isIsometry_of_mem_unitaryGroup (hV x y)
  simp only [hbr, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVV] at hsum
  have hw : ∑ q : σA × σB, Complex.normSq (a q.1 q.2) = 1 := by
    have := congrFun (congrFun hsum i) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.star_def, Complex.mul_conj] at this
    rw [Fintype.sum_prod_type]
    exact_mod_cast this
  have hch : (M.toProtocol corrA corrB hA hB).operationalChannel =
      mixChannel (fun q : σA × σB => Complex.normSq (a q.1 q.2)) (fun q => V q.1 q.2) := by
    rw [operationalChannel_toProtocol, mixChannel, Fintype.sum_prod_type]
    simp only [hbr, adConj_smul]
  rw [hch]
  refine (diamondError_mixChannel_le _ (fun _ => Complex.normSq_nonneg _) hw _
    (fun q => hV q.1 q.2) hC).trans_eq ?_
  rw [Fintype.sum_prod_type]

end SharedMeasurement

end NLQC.Core
