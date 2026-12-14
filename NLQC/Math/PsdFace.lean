module

public import NLQC.Math.PsdCertificate

@[expose] public section

/-!
# Positive semidefiniteness on a face, and perturbations controlled by row sums

Two tools for exact certificates of singular positive semidefinite matrices whose entries are
irrational (e.g. in `ℚ(√2)`):

* **Facial reduction** (`posSemidef_of_mul_eq_zero`): if `N` is Hermitian, `N K = 0` for a
  matrix `K` whose rows at the indices `q c` form the identity, and the matrix obtained from `N`
  by zeroing the rows and columns `q c` is positive semidefinite, then `N` is positive
  semidefinite. (Every vector is `u + K w` with `u` vanishing at the indices `q c`.)
* **Row-sum perturbation** (`posSemidef_add_of_rowSum_le`): if `A - diag(e)` is positive
  semidefinite and the Hermitian matrix `E` satisfies `Σ_j ‖E i j‖ ≤ e i` for every row, then
  `A + E` is positive semidefinite (Gershgorin). This replaces an irrational coefficient by a
  rational approximation: `A` is the rational matrix and `E` the approximation error.
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

/-- The matrix `N` with the rows and columns in the range of `q` set to zero. -/
def maskRange (q : k → n) (N : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j => if (∃ c, q c = i) ∨ (∃ c, q c = j) then 0 else N i j

/-- **Facial reduction.** A Hermitian matrix `N` with `N K = 0`, where the rows `q c` of `K` are
the rows of the identity, is positive semidefinite as soon as `N` with the rows and columns `q c`
removed is. -/
theorem posSemidef_of_mul_eq_zero {N : Matrix n n 𝕜} (hN : N.IsHermitian) (K : Matrix n k 𝕜)
    (q : k → n) (hK : ∀ c c', K (q c) c' = if c = c' then 1 else 0) (hNK : N * K = 0)
    (hM : (maskRange q N).PosSemidef) : N.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hN fun x => ?_
  set w : k → 𝕜 := fun c => x (q c)
  set u : n → 𝕜 := x - K *ᵥ w
  have hu : ∀ c, u (q c) = 0 := by
    intro c
    simp only [u, w, Pi.sub_apply, mulVec, dotProduct, hK, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  have hx : x = u + K *ᵥ w := by simp [u]
  have hNKw : N *ᵥ (K *ᵥ w) = 0 := by rw [mulVec_mulVec, hNK, zero_mulVec]
  have hcross : star (K *ᵥ w) ⬝ᵥ (N *ᵥ u) = 0 := by
    have h := star_mulVec N (K *ᵥ w)
    rw [hN.eq] at h
    rw [dotProduct_mulVec, ← h, hNKw, star_zero, zero_dotProduct]
  have hval : star x ⬝ᵥ (N *ᵥ x) = star u ⬝ᵥ (N *ᵥ u) := by
    rw [hx, mulVec_add, hNKw, add_zero, star_add, add_dotProduct, hcross, add_zero]
  have hmask : star u ⬝ᵥ (N *ᵥ u) = star u ⬝ᵥ (maskRange q N *ᵥ u) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [maskRange, of_apply, Pi.star_apply]
    split_ifs with h
    · rcases h with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · simp [hu c]
      · simp [hu c]
    · rfl
  rw [hval, hmask]
  exact hM.dotProduct_mulVec_nonneg u

/-- **Row-sum perturbation (Gershgorin).** If `A - diag(e)` is positive semidefinite and the
Hermitian matrix `E` has `Σ_j ‖E i j‖ ≤ e i` in every row, then `A + E` is positive
semidefinite. -/
theorem posSemidef_add_of_rowSum_le {A E : Matrix n n 𝕜} {e : n → ℝ}
    (hA : (A - diagonal fun i => (e i : 𝕜)).PosSemidef) (hE : E.IsHermitian)
    (hrow : ∀ i, ∑ j, ‖E i j‖ ≤ e i) : (A + E).PosSemidef := by
  have hD : (diagonal (fun i => (e i : 𝕜)) + E).PosSemidef := by
    refine posSemidef_of_diagDominant ((isHermitian_diagonal_of_self_adjoint _ ?_).add hE)
      fun i => ?_
    · ext i
      simp
    · have h1 := hrow i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have h2 : ∑ j, (if j = i then 0 else ‖(diagonal (fun i => (e i : 𝕜)) + E) i j‖) =
          ∑ j ∈ Finset.univ.erase i, ‖E i j‖ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji, diagonal_apply_ne _ (Ne.symm hji)]
      rw [h2]
      have h3 : -‖E i i‖ ≤ RCLike.re (E i i) := by
        have := RCLike.abs_re_le_norm (E i i)
        have := neg_abs_le (RCLike.re (E i i))
        linarith
      simp only [Matrix.add_apply, diagonal_apply_eq, map_add, RCLike.ofReal_re]
      linarith
  have e : A + E = (A - diagonal fun i => (e i : 𝕜)) + (diagonal (fun i => (e i : 𝕜)) + E) := by
    abel
  rw [e]
  exact hA.add hD

end NLQC.Math
