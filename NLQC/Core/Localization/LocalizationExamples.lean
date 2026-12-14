module

public import NLQC.Core.Localization.BlindTeleportationExact

@[expose] public section

/-!
# Test cases of the measurement-localization interface
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### The computational basis -/

/-- The standard basis vector `|k⟩`. -/
def stdVec {ι : Type*} [DecidableEq ι] (k : ι) : ι → ℂ := fun i => if i = k then 1 else 0

theorem sum_pureState_stdVec {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ k : ι, pureState (stdVec k) = 1 := by
  ext i j
  simp [pureState, stdVec, vecMulVec_apply, Matrix.one_apply, Matrix.sum_apply]

theorem orthonormal_stdVec {ι : Type*} [Fintype ι] [DecidableEq ι] (k k' : ι) :
    ∑ i, star (stdVec k i) * stdVec k' i = if k = k' then 1 else 0 := by
  simp [stdVec, apply_ite star, eq_comm]

/-- **The computational basis needs no entanglement.** -/
theorem computational_isLocalizable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA]
    [DecidableEq ιB] :
    IsLocalizableWithSchmidtRank (fun kl : ιA × ιB => pureState (stdVec kl)) 1 := by
  have h := productBasis_localizes (sum_pureState_stdVec (ι := ιA))
    (sum_pureState_stdVec (ι := ιB)) orthonormal_stdVec orthonormal_stdVec
  have hvec : ∀ kl : ιA × ιB, (fun p : ιA × ιB => stdVec kl.1 p.1 * stdVec kl.2 p.2) =
      stdVec kl := fun kl => by
    funext p
    simp only [stdVec, Prod.ext_iff]
    split_ifs <;> simp_all
  simp only [hvec] at h
  refine ⟨Unit, Unit, _, _, _, _, fun _ => 1, by simp [IsUnitVector], ?_, ιA, ιB, _, _, _, h⟩
  exact (schmidtRank_le_card_left _).trans (by simp)

/-! ### The twisted product basis (BB84) -/

/-- `√2 ∈ ℤ[√2, i]`. -/
def sqrtTwoZ : ZsqrtI 2 := ⟨0, 1, 0, 0⟩

/-- `√2 M` for the twisted basis `M = (|00⟩, |01⟩, |1+⟩, |1−⟩)` (columns). -/
def bb84Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZsqrtI 2) := Matrix.of fun p k =>
  match k with
  | (0, 0) => if p = (0, 0) then sqrtTwoZ else 0
  | (0, 1) => if p = (0, 1) then sqrtTwoZ else 0
  | (1, 0) => if p.1 = 1 then 1 else 0
  | (1, 1) => if p = (1, 0) then 1 else if p = (1, 1) then -1 else 0

/-- The exact twisted basis. -/
def bb84 : ExactBasis (ZsqrtI 2) := ⟨2, bb84Z⟩

/-- The twisted basis matrix (columns `|00⟩, |01⟩, |1+⟩, |1−⟩`). -/
noncomputable def bb84M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := bb84.M (ZsqrtI.embedding 2)

theorem toComplex_sqrtTwoZ : ZsqrtI.toComplex sqrtTwoZ = ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp [ZsqrtI.toComplex_apply, sqrtTwoZ, ZsqrtI.sqrtC]

/-- The columns of `bb84M`: `|00⟩`, `|01⟩`, `|1+⟩`, `|1−⟩`. -/
theorem bb84_columns (p : Fin 2 × Fin 2) :
    bb84M p (0, 0) = (if p = (0, 0) then 1 else 0) ∧
    bb84M p (0, 1) = (if p = (0, 1) then 1 else 0) ∧
    bb84M p (1, 0) = (if p.1 = 1 then ((Real.sqrt 2)⁻¹ : ℝ) else 0) ∧
    bb84M p (1, 1) = (if p = (1, 0) then ((Real.sqrt 2)⁻¹ : ℝ) else
      if p = (1, 1) then -((Real.sqrt 2)⁻¹ : ℝ) else 0) := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    rw [inv_mul_cancel₀]
    exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [bb84M, ExactBasis.M, bb84, bb84Z, Matrix.smul_apply, map_apply, of_apply,
      smul_eq_mul, ZsqrtI.embedding] <;>
    split_ifs <;> simp [toComplex_sqrtTwoZ]

set_option maxRecDepth 10000 in
theorem bb84_unitaryR : bb84.UnitaryR ZsqrtI.conj := by decide +kernel

set_option maxRecDepth 10000 in
theorem bb84_levelOneR : bb84.LevelOneR ZsqrtI.conj := by decide +kernel

/-- The twisted basis is in the first level of the finite Vaidman hierarchy. -/
theorem bb84_mem_vaidman : bb84M ∈ vaidman pauliBasis 1 :=
  bb84.vaidmanOne (ZsqrtI.embedding 2) bb84_unitaryR bb84_levelOneR

/-- **The twisted product basis is localizable with one Bell pair.** -/
theorem bb84_isLocalizableWithMaxEnt : IsLocalizableWithMaxEnt (pvmProj bb84M) 2 :=
  vaidmanOne_isLocalizableWithMaxEnt pauliBasis bb84_mem_vaidman

/-- **The other orientation** `{|00⟩, |10⟩, |+1⟩, |−1⟩}` by party swap. -/
theorem bb84Swap_localizes : ∃ (σA σB : Type) (_ : Fintype σA) (_ : Fintype σB)
    (L : FiniteLocalizationScheme (Fin 2) (Fin 2) (Fin 2) (Fin 2) σA σB (Fin 2 × Fin 2)),
    LocalizesPOVM L (maxEntangled (Fin 2))
      fun k => pureState fun p : Fin 2 × Fin 2 => bb84M (p.2, p.1) k := by
  obtain ⟨f, hf⟩ := vaidmanOne_localizes pauliBasis bb84_mem_vaidman
  have hγ : (fun q : Fin 2 × Fin 2 => maxEntangled (Fin 2) (q.2, q.1)) = maxEntangled (Fin 2) := by
    funext q
    simp only [maxEntangled, eq_comm]
  have h := hf.swap
  rw [hγ] at h
  exact ⟨Fin 2 × Fin 2, Fin 2 × Fin 2, inferInstance, inferInstance, _, h⟩

end NLQC.Core
