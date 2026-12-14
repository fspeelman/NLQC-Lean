module

public import NLQC.Core.Protocols.ControlledDilation
public import NLQC.Core.Protocols.FiniteGroupProtocol

@[expose] public section

/-!
# Schmidt rank of a maximally entangled resource
-/

namespace NLQC.Core

open Matrix NLQC

section MaxEntangled

/-! ### The maximally entangled resource -/

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

theorem resourceMatrix_maxEntangled :
    resourceMatrix (maxEntangled ρ) = ((invSqrtCard ρ : ℝ) : ℂ) • (1 : Matrix ρ ρ ℂ) := by
  ext r l
  simp [maxEntangled, Matrix.one_apply]

omit [DecidableEq ρ] in
theorem invSqrtCard_ne_zero [Nonempty ρ] : invSqrtCard ρ ≠ 0 := by
  have h := invSqrtCard_sq' (A := ρ)
  intro h0
  rw [h0] at h
  norm_num at h

/-- The maximally entangled resource on `ρ × ρ` has Schmidt rank `|ρ|`. -/
theorem schmidtRank_maxEntangled [Nonempty ρ] :
    schmidtRank (maxEntangled ρ) = Fintype.card ρ := by
  rw [schmidtRank, resourceMatrix_maxEntangled]
  set c : ℂ := ((invSqrtCard ρ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr invSqrtCard_ne_zero
  have hinv : (c • (1 : Matrix ρ ρ ℂ)) * (c⁻¹ • 1) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ hc, one_smul]
  have hu : IsUnit (c • (1 : Matrix ρ ρ ℂ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hinv)
  exact Matrix.rank_of_isUnit _ hu

end MaxEntangled

end NLQC.Core
