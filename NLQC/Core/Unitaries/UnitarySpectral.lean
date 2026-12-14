module

public import NLQC.Core.Protocols.DiagonalPhase
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

@[expose] public section

/-!
# Spectral resolutions of normal and unitary matrices

A normal matrix `U` is `∑ z, z • E_z`, the sum running over its distinct
eigenvalues `z` and `E_z` the orthogonal projector onto the `z`-eigenspace.
The projectors are `E_z = 1_{z}(U)`, the continuous functional calculus of the
indicator of `{z}` (continuous on the finite spectrum). For a unitary `U` every
eigenvalue has modulus one, so `U = ∑ z, exp(i arg z) E_z`.

* `eigenvalueSet U`: the distinct eigenvalues of `U` as a finite set, with
  `mem_eigenvalueSet_iff_hasEigenvalue`, `card_eigenvalueSet`
  (`= (spectrum ℂ U).ncard`) and `eigenvalueSet_eq_roots_charpoly` (the
  distinct roots of the characteristic polynomial);
* `eigenResolution U hU`: the projective resolution `(E_z)` indexed by the
  eigenvalues, with `eigenResolution_spectral_id` (`U = ∑ z • E_z`);
* `eigenResolution_spectral_exp_arg`: `U = ∑ exp(i arg z) E_z` for unitary `U`.
-/

namespace NLQC.Core

open Matrix Complex

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The distinct eigenvalues of a square complex matrix, as a finite set. -/
noncomputable def eigenvalueSet (U : Matrix β β ℂ) : Finset ℂ :=
  (Matrix.finite_spectrum U).toFinset

theorem mem_eigenvalueSet {U : Matrix β β ℂ} {z : ℂ} :
    z ∈ eigenvalueSet U ↔ z ∈ spectrum ℂ U :=
  Set.Finite.mem_toFinset _

/-- The elements of `eigenvalueSet U` are exactly the eigenvalues of `U`
acting on column vectors. -/
theorem mem_eigenvalueSet_iff_hasEigenvalue {U : Matrix β β ℂ} {z : ℂ} :
    z ∈ eigenvalueSet U ↔ Module.End.HasEigenvalue (Matrix.toLin' U) z := by
  rw [mem_eigenvalueSet, Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']

/-- The number of distinct eigenvalues is the cardinality of the spectrum. -/
theorem card_eigenvalueSet (U : Matrix β β ℂ) :
    (eigenvalueSet U).card = (spectrum ℂ U).ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

/-- The eigenvalues are the distinct roots of the characteristic polynomial. -/
theorem eigenvalueSet_eq_roots_charpoly (U : Matrix β β ℂ) :
    eigenvalueSet U = U.charpoly.roots.toFinset := by
  ext z
  rw [mem_eigenvalueSet, Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic U).ne_zero,
    mem_spectrum_iff_isRoot_charpoly]

section FunctionalCalculus

open scoped Matrix.Norms.L2Operator

/-- The spectral projector of `U` for the value `z`: the functional calculus
`1_{z}(U)` of the indicator of `{z}`. For a normal `U` and an eigenvalue `z`
it is the orthogonal projector onto the `z`-eigenspace. -/
noncomputable def eigenProjector (U : Matrix β β ℂ) (z : ℂ) : Matrix β β ℂ :=
  cfc (fun w : ℂ => if w = z then (1 : ℂ) else 0) U

theorem continuousOn_spectrum (U : Matrix β β ℂ) (f : ℂ → ℂ) :
    ContinuousOn f (spectrum ℂ U) :=
  (Matrix.finite_spectrum U).continuousOn f

theorem isHermitian_eigenProjector (U : Matrix β β ℂ) (z : ℂ) :
    (eigenProjector U z).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose, eigenProjector, ← cfc_star]
  congr 1
  funext w
  split_ifs <;> simp

theorem eigenProjector_mul_eigenProjector (U : Matrix β β ℂ) (z z' : ℂ) :
    eigenProjector U z * eigenProjector U z' =
      if z = z' then eigenProjector U z else 0 := by
  rw [eigenProjector, eigenProjector,
    ← cfc_mul _ _ U (continuousOn_spectrum U _) (continuousOn_spectrum U _)]
  split_ifs with h
  · subst h
    congr 1
    funext w
    split_ifs <;> simp
  · rw [← cfc_zero ℂ U]
    congr 1
    funext w
    split_ifs with h1 h2 <;> simp_all

theorem sum_eigenProjector {U : Matrix β β ℂ} (hU : IsStarNormal U) :
    ∑ z ∈ eigenvalueSet U, eigenProjector U z = 1 := by
  simp only [eigenProjector]
  rw [← cfc_sum _ U _ (fun _ _ => continuousOn_spectrum U _), ← cfc_one ℂ U hU]
  refine cfc_congr fun w hw => ?_
  rw [Finset.sum_apply, Pi.one_apply]
  simp [Finset.sum_ite_eq, mem_eigenvalueSet.mpr hw]

/-- `U = ∑ z • E_z` over the eigenvalues of a normal `U`. -/
theorem sum_smul_eigenProjector {U : Matrix β β ℂ} (hU : IsStarNormal U) :
    ∑ z ∈ eigenvalueSet U, z • eigenProjector U z = U := by
  simp only [eigenProjector]
  simp_rw [← cfc_const_mul _ _ U (continuousOn_spectrum U _)]
  rw [← cfc_sum _ U _ (fun _ _ => continuousOn_spectrum U _)]
  conv_rhs => rw [← cfc_id ℂ U hU]
  refine cfc_congr fun w hw => ?_
  rw [Finset.sum_apply]
  simp [Finset.sum_ite_eq, mem_eigenvalueSet.mpr hw]

/-- Eigenvalues of a unitary matrix have modulus one. -/
theorem norm_eq_one_of_mem_eigenvalueSet {U : Matrix β β ℂ} (hU : U ∈ unitaryGroup β ℂ)
    {z : ℂ} (hz : z ∈ eigenvalueSet U) : ‖z‖ = 1 :=
  spectrum.norm_eq_one_of_unitary hU (mem_eigenvalueSet.mp hz)

end FunctionalCalculus

/-- The spectral resolution `(E_z)` of a normal matrix, indexed by its distinct
eigenvalues. -/
noncomputable def eigenResolution (U : Matrix β β ℂ) (hU : IsStarNormal U) :
    ProjectiveResolution (eigenvalueSet U) β where
  proj z := eigenProjector U z
  isHermitian_proj z := isHermitian_eigenProjector U z
  proj_mul_proj z z' := by
    rw [eigenProjector_mul_eigenProjector]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  sum_proj := by
    rw [Finset.sum_coe_sort (eigenvalueSet U) (eigenProjector U), sum_eigenProjector hU]

theorem eigenResolution_proj (U : Matrix β β ℂ) (hU : IsStarNormal U) (z : eigenvalueSet U) :
    (eigenResolution U hU).proj z = eigenProjector U z :=
  rfl

/-- The number of sectors of `eigenResolution U` is the number of distinct
eigenvalues of `U`. -/
theorem card_eigenResolution_index (U : Matrix β β ℂ) :
    Fintype.card (eigenvalueSet U) = (spectrum ℂ U).ncard := by
  rw [Fintype.card_coe, card_eigenvalueSet]

/-- **Spectral theorem for normal matrices**: `U = ∑ z • E_z`. -/
theorem eigenResolution_spectral_id (U : Matrix β β ℂ) (hU : IsStarNormal U) :
    (eigenResolution U hU).spectral (fun z => (z : ℂ)) = U := by
  rw [ProjectiveResolution.spectral]
  exact (Finset.sum_coe_sort (eigenvalueSet U) (fun z => z • eigenProjector U z)).trans
    (sum_smul_eigenProjector hU)

/-- **Spectral theorem for unitary matrices**: `U = ∑ exp(i arg z) E_z` over
the distinct eigenvalues `z` of `U`. -/
theorem eigenResolution_spectral_exp_arg {U : Matrix β β ℂ} (hU : U ∈ unitaryGroup β ℂ) :
    (eigenResolution U (isStarNormal_of_mem_unitary hU)).spectral
      (fun z => exp (arg (z : ℂ) * I)) = U := by
  conv_rhs => rw [← eigenResolution_spectral_id U (isStarNormal_of_mem_unitary hU)]
  congr 1
  funext z
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rwa [norm_eq_one_of_mem_eigenvalueSet hU z.2, Complex.ofReal_one, one_mul] at h

/-- **Spectral resolution of a unitary.** A unitary `U` is
`∑ k, exp(i φ_k) Q_k` for a projective resolution `(Q_k)` whose sectors are
the distinct eigenvalues of `U`. -/
theorem exists_spectralResolution_of_mem_unitaryGroup {U : Matrix β β ℂ}
    (hU : U ∈ unitaryGroup β ℂ) :
    ∃ (Q : ProjectiveResolution (eigenvalueSet U) β) (φ : eigenvalueSet U → ℝ),
      U = Q.spectral (fun k => exp (φ k * I)) :=
  ⟨_, _, (eigenResolution_spectral_exp_arg hU).symm⟩

end NLQC.Core
