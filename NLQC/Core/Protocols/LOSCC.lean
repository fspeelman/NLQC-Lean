module

public import NLQC.Core.Models.ClassicalCommunication.FiniteProtocol
public import NLQC.Core.Models.ForwardReindex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import NLQC.Core.Protocols.KroneckerSum

@[expose] public section

/-!
# Shared measurements and LOSCC protocols

A `SharedMeasurement` is the data of one round of local operations and one
simultaneous classical exchange, before any correction: a shared pure
resource and, in each laboratory, a finite Kraus measurement of the local data
together with the local half of the resource. Adding local unitary corrections
that depend on both outcomes gives an actual
`NLQC.ClassicalCommunication.FiniteClassicalProtocol` with
one-dimensional (`Unit`) quantum messages.

The main results are

* `operationalChannel_toProtocol`: the operational channel is the sum of the
  corrected branch conjugations `Ad_{(C_A ⊗ C_B) K_{xy}}`;
* `operationalChannel_toProtocol_eq_adConj`: if every corrected branch is a
  scalar multiple of one unitary `U`, the protocol implements `Ad_U` exactly;
  the scalar weights are automatically normalized;
* `ByproductForm`: branches equal to a local byproduct times `U`; inverting
  the byproducts after the exchange implements `U` exactly
  (`operationalChannel_correctByproducts`);
* `hasQuantumFootprint_toProtocol`: only the resource Schmidt rank is charged.
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker

variable {ιA ιB ρA ρB σA σB : Type*}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- One round of local Kraus measurements on a shared pure resource, before
the classical exchange. Each party's Kraus operators act on its data and its
half of the resource and return the data register. -/
structure SharedMeasurement (ιA ιB ρA ρB σA σB : Type*)
    [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] where
  resource : ρA × ρB → ℂ
  resource_unit : IsUnitVector resource
  krausA : σA → Matrix ιA (ιA × ρA) ℂ
  krausB : σB → Matrix ιB (ιB × ρB) ℂ
  normalizedA : ∑ x, (krausA x)ᴴ * krausA x = 1
  normalizedB : ∑ y, (krausB y)ᴴ * krausB y = 1

namespace SharedMeasurement

variable (M : SharedMeasurement ιA ιB ρA ρB σA σB)

/-- The joint branch operator `K_{xy} = (K^A_x ⊗ K^B_y) J_η` on the data. -/
def branch (x : σA) (y : σB) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  (M.krausA x ⊗ₖ M.krausB y) * insertResource ιA ιB M.resource

/-- The branches form a complete Kraus family on the data. -/
theorem sum_conjTranspose_branch_mul_branch :
    ∑ x, ∑ y, (M.branch x y)ᴴ * M.branch x y = 1 := by
  have h : ∀ x y, (M.branch x y)ᴴ * M.branch x y =
      (insertResource ιA ιB M.resource)ᴴ *
        (((M.krausA x)ᴴ * M.krausA x) ⊗ₖ ((M.krausB y)ᴴ * M.krausB y)) *
          insertResource ιA ιB M.resource := by
    intro x y
    rw [branch, conjTranspose_mul, conjTranspose_kronecker, mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  have h1 : (insertResource ιA ιB M.resource)ᴴ *
      ((∑ x, (M.krausA x)ᴴ * M.krausA x) ⊗ₖ (∑ y, (M.krausB y)ᴴ * M.krausB y)) *
        insertResource ιA ιB M.resource = 1 := by
    rw [M.normalizedA, M.normalizedB, one_kronecker_one, Matrix.mul_one]
    exact isIsometry_insertResource M.resource M.resource_unit
  rw [← h1, sum_kronecker, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kronecker_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun y _ => h x y

/-- Rows `ι × Unit` relabelled as `ι`. -/
abbrev unitRow (ι : Type*) : ι × Unit ≃ ι := Equiv.prodUnique ι Unit

/-- Alice's actual finite Kraus instrument, with a one-dimensional message. -/
def instrumentA : FiniteKrausInstrument (ιA × ρA) (ιA × Unit) σA Unit where
  operator x _ := (M.krausA x).submatrix (unitRow ιA) id
  normalized := by
    simp only [Fintype.sum_unique, conjTranspose_submatrix, submatrix_mul_equiv,
      submatrix_id_id]
    exact M.normalizedA

/-- Bob's actual finite Kraus instrument, with a one-dimensional message. -/
def instrumentB : FiniteKrausInstrument (ιB × ρB) (ιB × Unit) σB Unit where
  operator y _ := (M.krausB y).submatrix (unitRow ιB) id
  normalized := by
    simp only [Fintype.sum_unique, conjTranspose_submatrix, submatrix_mul_equiv,
      submatrix_id_id]
    exact M.normalizedB

theorem isIsometry_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : IsIsometry U := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  exact hU

/-- Complete the shared measurement with local unitary corrections that may
depend on both exchanged outcomes. Both quantum messages are `Unit`. -/
def toProtocol (corrA : σA → σB → Matrix ιA ιA ℂ) (corrB : σA → σB → Matrix ιB ιB ℂ)
    (hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ) (hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ) :
    FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit ιA ιB Unit Unit where
  resource := M.resource
  resource_unit := M.resource_unit
  instrumentA := M.instrumentA
  instrumentB := M.instrumentB
  decA x y := (corrA x y).submatrix (unitRow ιA) (unitRow ιA)
  decB x y := (corrB x y).submatrix (unitRow ιB) (unitRow ιB)
  decA_isometry x y :=
    (isIsometry_of_mem_unitaryGroup (hA x y)).submatrix_equiv (unitRow ιA) (unitRow ιA)
  decB_isometry x y :=
    (isIsometry_of_mem_unitaryGroup (hB x y)).submatrix_equiv (unitRow ιB) (unitRow ιB)

/-- A purified channel with a one-point environment is a conjugation. -/
theorem channelOf_unique_env {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε] [Unique ε]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] (F : Matrix (κ × ε) ι ℂ) :
    channelOf F = adConj (F.submatrix (fun k => (k, default)) id) := by
  ext X i j
  simp [channelOf_apply, adConj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

variable {M}
variable {corrA : σA → σB → Matrix ιA ιA ℂ} {corrB : σA → σB → Matrix ιB ιB ℂ}
variable {hA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ} {hB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ}

theorem branchAmplitude_toProtocol (x : σA) (y : σB) :
    (((M.toProtocol corrA corrB hA hB).branchAmplitude x y () ()).submatrix
        (outputRegroup ιA ιB Unit Unit) id).submatrix (fun k => (k, default)) id =
      (corrA x y ⊗ₖ corrB x y) * M.branch x y := by
  ext ⟨a, b⟩ ⟨a₀, b₀⟩
  simp [FiniteClassicalProtocol.branchAmplitude, globalIsometry_eq, exchangeMatrix_mul,
    toProtocol, instrumentA, instrumentB, branch, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The operational channel of the corrected protocol is the sum of the
corrected branch conjugations. -/
theorem operationalChannel_toProtocol :
    (M.toProtocol corrA corrB hA hB).operationalChannel =
      ∑ x, ∑ y, adConj ((corrA x y ⊗ₖ corrB x y) * M.branch x y) := by
  simp only [FiniteClassicalProtocol.operationalChannel, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  let _ : Unique (Unit × Unit) := { default := ((), ()), uniq := fun _ => rfl }
  rw [channelOf_unique_env]
  exact congrArg adConj (branchAmplitude_toProtocol x y)

theorem adConj_smul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : ℂ) (U : Matrix κ ι ℂ) :
    adConj (c • U) = (Complex.normSq c : ℂ) • adConj U := by
  ext X i j
  simp only [adConj_apply, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- **Exact implementation.** If every corrected branch is a scalar multiple
of one unitary `U`, the protocol implements `Ad_U` exactly. -/
theorem operationalChannel_toProtocol_eq_adConj {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) (c : σA → σB → ℂ)
    (hc : ∀ x y, (corrA x y ⊗ₖ corrB x y) * M.branch x y = c x y • U) :
    (M.toProtocol corrA corrB hA hB).operationalChannel = adConj U := by
  rw [operationalChannel_toProtocol]
  simp only [hc, adConj_smul, ← Finset.sum_smul]
  -- The weights are normalized because the corrected branches form a complete
  -- Kraus family and the corrections are unitary.
  have hsum : ∑ x, ∑ y, ((corrA x y ⊗ₖ corrB x y) * M.branch x y)ᴴ *
      ((corrA x y ⊗ₖ corrB x y) * M.branch x y) = 1 := by
    have hcorr : ∀ x y, (corrA x y ⊗ₖ corrB x y)ᴴ * (corrA x y ⊗ₖ corrB x y) = 1 := by
      intro x y
      have := (isIsometry_of_mem_unitaryGroup (hA x y)).kronecker
        (isIsometry_of_mem_unitaryGroup (hB x y))
      exact this
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (corrA _ _ ⊗ₖ corrB _ _)ᴴ, hcorr, Matrix.one_mul]
    exact M.sum_conjTranspose_branch_mul_branch
  simp only [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hsum
  have hUU : Uᴴ * U = 1 := isIsometry_of_mem_unitaryGroup hU
  simp only [hUU, ← Finset.sum_smul] at hsum
  have hn : (∑ x, ∑ y, star (c x y) * c x y) • (adConj U) = adConj U := by
    by_cases he : IsEmpty (ιA × ιB)
    · ext X i
      exact (he.false i).elim
    · obtain ⟨i⟩ := not_isEmpty_iff.mp he
      have := congrFun (congrFun hsum i) i
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
      rw [show (∑ x, ∑ y, star (c x y) * c x y) = 1 by simpa [mul_comm] using this,
        one_smul]
  have hw : ∀ x y, ((Complex.normSq (c x y) : ℝ) : ℂ) = star (c x y) * c x y := fun x y => by
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  simp only [hw]
  exact hn

/-- The quantum footprint of the protocol charges only the resource. -/
theorem hasQuantumFootprint_toProtocol (K : ℕ) :
    (M.toProtocol corrA corrB hA hB).HasQuantumFootprint K ↔ schmidtRank M.resource ≤ K := by
  simp [FiniteClassicalProtocol.HasQuantumFootprint, hasFootprint_iff, toProtocol]

end SharedMeasurement

/-- The branches of a shared measurement are scalar multiples of `U`, up to
a local byproduct unitary `B^A_{xy} ⊗ B^B_{xy}` known after the exchange. -/
structure ByproductForm (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) where
  coeff : σA → σB → ℂ
  byproductA : σA → σB → Matrix ιA ιA ℂ
  byproductB : σA → σB → Matrix ιB ιB ℂ
  byproductA_mem : ∀ x y, byproductA x y ∈ unitaryGroup ιA ℂ
  byproductB_mem : ∀ x y, byproductB x y ∈ unitaryGroup ιB ℂ
  branch_eq : ∀ x y, M.branch x y = coeff x y • ((byproductA x y ⊗ₖ byproductB x y) * U)

namespace ByproductForm

variable {M : SharedMeasurement ιA ιB ρA ρB σA σB} {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
variable (F : ByproductForm M U)

/-- The protocol that inverts the byproducts after the exchange. -/
def protocol :
    FiniteClassicalProtocol ιA ιB ρA ρB ιA ιB Unit Unit σA σB Unit Unit ιA ιB Unit Unit :=
  M.toProtocol (fun x y => star (F.byproductA x y)) (fun x y => star (F.byproductB x y))
    (fun x y => Unitary.star_mem (F.byproductA_mem x y))
    (fun x y => Unitary.star_mem (F.byproductB_mem x y))

/-- **Exact implementation with deferred byproduct correction.** -/
theorem operationalChannel_protocol (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) :
    F.protocol.operationalChannel = adConj U := by
  refine SharedMeasurement.operationalChannel_toProtocol_eq_adConj hU F.coeff fun x y => ?_
  rw [F.branch_eq, Matrix.mul_smul, ← Matrix.mul_assoc, ← mul_kronecker_mul]
  rw [mem_unitaryGroup_iff'.mp (F.byproductA_mem x y),
    mem_unitaryGroup_iff'.mp (F.byproductB_mem x y), one_kronecker_one, Matrix.one_mul]

theorem hasQuantumFootprint_protocol (K : ℕ) :
    F.protocol.HasQuantumFootprint K ↔ schmidtRank M.resource ≤ K :=
  SharedMeasurement.hasQuantumFootprint_toProtocol K

end ByproductForm

end NLQC.Core
