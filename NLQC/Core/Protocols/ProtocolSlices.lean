module

public import NLQC.Core.Models.ClassicalCommunication.CoherentConversion
public import NLQC.Math.LinearAlgebra.IsometryExtension
public import NLQC.Math.LinearAlgebra.IsometricCompletion

@[expose] public section

/-!
# Slices of a protocol in Gonzales–Chitambar's shape
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication

section Slices

variable {ιA ιB ρA ρB σA σB : Type*} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype σA] [Fintype σB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  (P : FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit ιA ιB Unit Unit)

/-- Alice's Kraus operator for outcome `x`, restricted to input `a`. -/
def krausSliceA (x : σA) (a : ιA) : Matrix ιA ρA ℂ :=
  of fun k r => P.instrumentA.operator x () (k, ()) (a, r)

/-- Bob's Kraus operator for outcome `y`, restricted to input `b`. -/
def krausSliceB (y : σB) (b : ιB) : Matrix ιB ρB ℂ :=
  of fun l r => P.instrumentB.operator y () (l, ()) (b, r)

/-- Alice's correction after outcomes `x`, `y`. -/
def correctionA (x : σA) (y : σB) : Matrix ιA ιA ℂ :=
  of fun k k' => P.decA x y (k, ()) (k', ())

/-- Bob's correction after outcomes `x`, `y`. -/
def correctionB (x : σA) (y : σB) : Matrix ιB ιB ℂ :=
  of fun l l' => P.decB x y (l, ()) (l', ())

/-- Completeness of Alice's instrument, block by block. -/
theorem sum_krausSliceA_mul (a a' : ιA) :
    ∑ x, (krausSliceA P x a)ᴴ * krausSliceA P x a' = if a = a' then 1 else 0 := by
  ext r r'
  have h := congrFun (congrFun P.instrumentA.normalized (a, r)) (a', r')
  by_cases haa : a = a'
  · subst haa
    simpa [krausSliceA, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h
  · simpa [krausSliceA, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, haa]
      using h

/-- Completeness of Bob's instrument, block by block. -/
theorem sum_krausSliceB_mul (b b' : ιB) :
    ∑ y, (krausSliceB P y b)ᴴ * krausSliceB P y b' = if b = b' then 1 else 0 := by
  ext r r'
  have h := congrFun (congrFun P.instrumentB.normalized (b, r)) (b', r')
  by_cases hbb : b = b'
  · subst hbb
    simpa [krausSliceB, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h
  · simpa [krausSliceB, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hbb]
      using h

theorem sum_krausSliceA_self (a : ιA) :
    ∑ x, (krausSliceA P x a)ᴴ * krausSliceA P x a = 1 := by
  simpa using sum_krausSliceA_mul P a a

theorem sum_krausSliceB_self (b : ιB) :
    ∑ y, (krausSliceB P y b)ᴴ * krausSliceB P y b = 1 := by
  simpa using sum_krausSliceB_mul P b b

theorem correctionA_isometry (x : σA) (y : σB) :
    (correctionA P x y)ᴴ * correctionA P x y = 1 := by
  ext k k'
  have h := congrFun (congrFun (P.decA_isometry x y) (k, ())) (k', ())
  simpa [correctionA, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h

theorem correctionB_isometry (x : σA) (y : σB) :
    (correctionB P x y)ᴴ * correctionB P x y = 1 := by
  ext l l'
  have h := congrFun (congrFun (P.decB_isometry x y) (l, ())) (l', ())
  simpa [correctionB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h

/-- A branch amplitude in terms of the slices: `W (α R βᵀ) Vᵀ`. -/
theorem branchAmplitude_eq_slices (x : σA) (y : σB) (k : ιA) (l : ιB) (a : ιA) (b : ιB) :
    P.branchAmplitude x y () () ((k, ()), (l, ())) (a, b) =
      (correctionA P x y * (krausSliceA P x a * resourceMatrix P.resource *
        (krausSliceB P y b)ᵀ) * (correctionB P x y)ᵀ) k l := by
  rw [FiniteClassicalProtocol.branchAmplitude, globalIsometry_entry]
  simp only [Matrix.mul_apply, transpose_apply, correctionA, correctionB, krausSliceA, krausSliceB,
    resourceMatrix_apply, of_apply, Fintype.sum_unique, Finset.sum_mul, Finset.mul_sum,
    PUnit.default_eq_unit]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  ring

end Slices

section General

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB ιA' ιB' εA εB : Type*}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype ιA'] [Fintype ιB']
  [Fintype εA] [Fintype εB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [DecidableEq κA] [DecidableEq κB]
  (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA' ιB' εA εB)

/-- Alice's Kraus operator for outcome `x` and label `e`, restricted to input `a`. -/
def instrSliceA (x : σA) (e : ηA) (a : ιA) : Matrix (κA × Unit) ρA ℂ :=
  of fun k r => P.instrumentA.operator x e k (a, r)

/-- Bob's Kraus operator for outcome `y` and label `f`, restricted to input `b`. -/
def instrSliceB (y : σB) (f : ηB) (b : ιB) : Matrix (κB × Unit) ρB ℂ :=
  of fun l r => P.instrumentB.operator y f l (b, r)

theorem sum_instrSliceA_mul (a a' : ιA) :
    ∑ x, ∑ e, (instrSliceA P x e a)ᴴ * instrSliceA P x e a' = if a = a' then 1 else 0 := by
  ext r r'
  have h := congrFun (congrFun P.instrumentA.normalized (a, r)) (a', r')
  by_cases haa : a = a'
  · subst haa
    simpa [instrSliceA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply] using h
  · simpa [instrSliceA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, haa] using h

theorem sum_instrSliceB_mul (b b' : ιB) :
    ∑ y, ∑ f, (instrSliceB P y f b)ᴴ * instrSliceB P y f b' = if b = b' then 1 else 0 := by
  ext r r'
  have h := congrFun (congrFun P.instrumentB.normalized (b, r)) (b', r')
  by_cases hbb : b = b'
  · subst hbb
    simpa [instrSliceB, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply] using h
  · simpa [instrSliceB, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, hbb] using h

/-- A branch amplitude in terms of the slices: `D_A (α R βᵀ) D_Bᵀ`. -/
theorem branchAmplitude_eq_instrSlices (x : σA) (y : σB) (e : ηA) (f : ηB) (p : ιA' × εA)
    (q : ιB' × εB) (a : ιA) (b : ιB) :
    P.branchAmplitude x y e f (p, q) (a, b) =
      (P.decA x y * (instrSliceA P x e a * resourceMatrix P.resource *
        (instrSliceB P y f b)ᵀ) * (P.decB x y)ᵀ) p q := by
  rw [FiniteClassicalProtocol.branchAmplitude, globalIsometry_entry]
  simp only [Matrix.mul_apply, transpose_apply, instrSliceA, instrSliceB, resourceMatrix_apply,
    of_apply, Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_mul, Finset.mul_sum,
    PUnit.default_eq_unit]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  ring

end General

section Extension

variable {O K : Type*} [Fintype O] [Fintype K] [DecidableEq O] [DecidableEq K]

omit [DecidableEq O] in
/-- An isometry `K → O` needs `|K| ≤ |O|`. -/
theorem card_le_of_isIsometry {D : Matrix O K ℂ} (hD : IsIsometry D) :
    Fintype.card K ≤ Fintype.card O := by
  have h1 : (Dᴴ * D).rank = Fintype.card K := by
    rw [show Dᴴ * D = 1 from hD, Matrix.rank_one]
  rw [← h1]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height D)

/-- The canonical embedding `K ↪ O` through `Fin`. -/
noncomputable def canonEmb (h : Fintype.card K ≤ Fintype.card O) : K ↪ O where
  toFun k := (Fintype.equivFin O).symm (Fin.castLE h (Fintype.equivFin K k))
  inj' := fun k k' hk => by simpa using hk

/-- The canonical isometric inclusion `K → O`. -/
noncomputable def canonicalInclusion (h : Fintype.card K ≤ Fintype.card O) : Matrix O K ℂ :=
  coordinateInclusion (canonEmb h)

theorem isIsometry_canonicalInclusion (h : Fintype.card K ≤ Fintype.card O) :
    IsIsometry (canonicalInclusion h) :=
  isIsometry_coordinateInclusion _

/-- **Square-unitary convention.** Every isometry `D : K → O` factors as `U J`
with `U` unitary and `J` the canonical inclusion. -/
theorem exists_unitary_mul_eq (h : Fintype.card K ≤ Fintype.card O) {D : Matrix O K ℂ}
    (hD : IsIsometry D) :
    ∃ U : Matrix O O ℂ, Uᴴ * U = 1 ∧ U * canonicalInclusion h = D := by
  set eK := Fintype.equivFin K
  set eO := Fintype.equivFin O
  have hD₀ : IsIsometry (D.submatrix id eK.symm) :=
    hD.submatrix_equiv (Equiv.refl O) eK.symm
  obtain ⟨J, hJ, hext⟩ := exists_isometry_extension h le_rfl hD₀
  refine ⟨J.submatrix id eO, hJ.submatrix_equiv (Equiv.refl O) eO, ?_⟩
  ext a k
  simp only [canonicalInclusion, coordinateInclusion, Matrix.mul_apply, submatrix_apply, id, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change J a (eO (eO.symm (Fin.castLE h (eK k)))) = D a k
  rw [Equiv.apply_symm_apply, hext]
  simp

end Extension

end NLQC.Core
