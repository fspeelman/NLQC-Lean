module

public import NLQC.Core.Unitaries.UnitarySpectral
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Unitary diagonalization of unitary matrices

`exists_unitary_diagonal_exp`: every unitary `U` is `Q diag(e^{iθ}) Q†` with `Q` unitary and
`θ` real. The eigenbasis is that of the Hermitian matrix `H = ∑_z arg z · E_z` built from the
spectral resolution `U = ∑_z e^{i arg z} E_z` (`eigenResolution_spectral_exp_arg`): every
eigenvector of `H` with eigenvalue `h` lies in the sum of the `E_z` with `arg z = h`.

`spectrum_unitary_diagonal`: the spectrum of `Q diag(d) Q†` is the range of `d`.
-/

namespace NLQC.Core

open Matrix Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unitary diagonalization**: `U = Q diag(e^{iθ}) Q†` with `Q` unitary. -/
theorem exists_unitary_diagonal_exp {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ∃ (Q : Matrix ι ι ℂ) (θ : ι → ℝ), Q ∈ unitaryGroup ι ℂ ∧
      U = Q * diagonal (fun k => exp (θ k * I)) * star Q := by
  set P := eigenResolution U (isStarNormal_of_mem_unitary hU)
  have hUP : P.spectral (fun z => exp (arg (z : ℂ) * I)) = U :=
    eigenResolution_spectral_exp_arg hU
  set H := P.spectral (fun z => ((arg (z : ℂ) : ℝ) : ℂ))
  have hH : H.IsHermitian := by
    rw [IsHermitian, ProjectiveResolution.conjTranspose_spectral]
    congr 1
    funext z
    simp [Complex.conj_ofReal]
  set b := hH.eigenvectorBasis
  set h := hH.eigenvalues
  -- every projector maps an eigenvector of `H` to zero or keeps the eigenvalue
  have hPH : ∀ z, P.proj z * H = ((arg (z : ℂ) : ℝ) : ℂ) • P.proj z := by
    intro z
    simp only [H, ProjectiveResolution.spectral, Matrix.mul_sum, Matrix.mul_smul, P.proj_mul_proj,
      smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hkey : ∀ z k, P.proj z *ᵥ (b k : ι → ℂ) =
      if arg (z : ℂ) = h k then P.proj z *ᵥ (b k : ι → ℂ) else 0 := by
    intro z k
    split_ifs with hz
    · rfl
    have h1 : P.proj z *ᵥ (H *ᵥ (b k : ι → ℂ)) = ((arg (z : ℂ) : ℝ) : ℂ) •
        (P.proj z *ᵥ (b k : ι → ℂ)) := by
      rw [mulVec_mulVec, hPH, smul_mulVec]
    rw [hH.mulVec_eigenvectorBasis k, mulVec_smul] at h1
    have h2 : ((h k : ℝ) : ℂ) • (P.proj z *ᵥ (b k : ι → ℂ)) =
        ((arg (z : ℂ) : ℝ) : ℂ) • (P.proj z *ᵥ (b k : ι → ℂ)) := by
      rw [← h1, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have h3 : (((h k : ℝ) : ℂ) - ((arg (z : ℂ) : ℝ) : ℂ)) • (P.proj z *ᵥ (b k : ι → ℂ)) = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exact absurd (by exact_mod_cast (sub_eq_zero.mp h4).symm) hz
    · exact h4
  have hUb : ∀ k, U *ᵥ (b k : ι → ℂ) = exp ((h k : ℂ) * I) • (b k : ι → ℂ) := by
    intro k
    rw [← hUP]
    simp only [ProjectiveResolution.spectral, Matrix.sum_mulVec, smul_mulVec]
    have : ∀ z : eigenvalueSet U, exp ((arg (z : ℂ) : ℂ) * I) • (P.proj z *ᵥ (b k : ι → ℂ)) =
        exp ((h k : ℂ) * I) • (P.proj z *ᵥ (b k : ι → ℂ)) := by
      intro z
      rw [hkey z k]
      split_ifs with hz
      · rw [hz]
      · simp
    rw [Finset.sum_congr rfl fun z _ => this z, ← Finset.smul_sum, ← Matrix.sum_mulVec,
      P.sum_proj, one_mulVec]
  refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℂ), h, (hH.eigenvectorUnitary).2, ?_⟩
  set Q := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hQQ : Q * star Q = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUQ : U * Q = Q * diagonal (fun k => exp ((h k : ℂ) * I)) := by
    ext m k
    rw [mul_diagonal]
    have := congrFun (hUb k) m
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, Q, IsHermitian.eigenvectorUnitary_apply]
    rw [this, mul_comm]
  calc U = U * (Q * star Q) := by rw [hQQ, Matrix.mul_one]
    _ = Q * diagonal (fun k => exp ((h k : ℂ) * I)) * star Q := by
        rw [← Matrix.mul_assoc, hUQ]

/-- The spectrum of `Q diag(d) Q†` (`Q` unitary) is the range of `d`. -/
theorem spectrum_unitary_diagonal {Q : Matrix ι ι ℂ} (hQ : Q ∈ unitaryGroup ι ℂ) (d : ι → ℂ) :
    spectrum ℂ (Q * diagonal d * star Q) = Set.range d := by
  set u : (Matrix ι ι ℂ)ˣ := ⟨Q, star Q, mem_unitaryGroup_iff.mp hQ,
    mem_unitaryGroup_iff'.mp hQ⟩
  have : Q * diagonal d * star Q = (u : Matrix ι ι ℂ) * diagonal d * ((u⁻¹ : (Matrix ι ι ℂ)ˣ) :
      Matrix ι ι ℂ) := rfl
  rw [this, spectrum.units_conjugate, spectrum_diagonal]

end NLQC.Core
