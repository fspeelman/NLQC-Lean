module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Partial isometries onto column spaces, and their Kraus completion

A matrix `W : ℂ^Q → ℂ^ρ` is a *partial isometry* if `W W† W = W`; then `W W†` and `W† W` are
the orthogonal projectors onto its range and its initial space.

* `exists_partialIsometry_range`: every `G : Matrix ρ κ ℂ` with `rank G ≤ |Q|` has its column
  space inside the range of a partial isometry `W : ℂ^Q → ℂ^ρ`, i.e. `W W† G = G`. The range of
  `W` is spanned by the eigenvectors of `G G†` with nonzero eigenvalue, placed on `rank G`
  coordinates of `Q`.
* `complKraus W r₀`: a partial isometry `W` together with a point `r₀ : ρ` completes to a
  Kraus family `{W} ∪ {|r₀⟩⟨j| (1 - W† W)}_{j ∈ Q}` with `Σ_t K_t† K_t = 1`
  (`sum_complKraus`), whose extra operators vanish on the initial space of `W`
  (`complKraus_some_mul_conjTranspose`). It is the Heisenberg picture of the channel that applies
  `W` on its initial space and replaces the complement by `|r₀⟩`.
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

section Range

variable {ρ κ Q : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype Q] [DecidableEq Q]

/-- **A partial isometry onto the column space.** If `rank G ≤ |Q|`, some partial isometry
`W : ℂ^Q → ℂ^ρ` (`W W† W = W`) satisfies `W W† G = G`. -/
theorem exists_partialIsometry_range (G : Matrix ρ κ ℂ) (hG : G.rank ≤ Fintype.card Q) :
    ∃ W : Matrix ρ Q ℂ, W * Wᴴ * W = W ∧ W * Wᴴ * G = G := by
  have hH : (G * Gᴴ).IsHermitian := isHermitian_mul_conjTranspose_self G
  set U : Matrix ρ ρ ℂ := (hH.eigenvectorUnitary : Matrix ρ ρ ℂ) with hUdef
  set ev := hH.eigenvalues with hev
  have hcard : Fintype.card {i // ev i ≠ 0} ≤ Fintype.card Q := by
    rw [← hH.rank_eq_card_non_zero_eigs, rank_self_mul_conjTranspose]
    exact hG
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let T : Matrix ρ Q ℂ := Matrix.of fun i q =>
    if h : ev i ≠ 0 then (if e ⟨i, h⟩ = q then 1 else 0) else 0
  let D : Matrix ρ ρ ℂ := diagonal fun i => if ev i ≠ 0 then 1 else 0
  have hTT : T * Tᴴ = D := by
    ext i i'
    simp only [T, D, Matrix.mul_apply, conjTranspose_apply, of_apply, diagonal_apply]
    by_cases hii : i = i'
    · subst hii
      by_cases hi : ev i ≠ 0 <;> simp [hi, Finset.sum_ite_eq]
    · simp only [hii, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hi : ev i ≠ 0
      · by_cases hi' : ev i' ≠ 0
        · by_cases hq : e ⟨i, hi⟩ = q
          · subst hq
            simp [hi, hi', Ne.symm hii]
          · simp [hi, hq]
        · simp [hi']
      · simp [hi]
  have hDT : D * T = T := by
    ext i q
    simp only [D, T, diagonal_mul, of_apply]
    by_cases hi : ev i ≠ 0 <;> simp [hi]
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hspec : G * Gᴴ = U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  refine ⟨U * T, ?_, ?_⟩
  · have h : U * T * (U * T)ᴴ * (U * T) = U * (T * Tᴴ) * (Uᴴ * U) * T := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [h, hUU, Matrix.mul_one, hTT, Matrix.mul_assoc, hDT]
  · -- The complement projector `U (1 - D) U†` annihilates `G G†`, hence `G`.
    have hC : (U * (1 - D) * Uᴴ) * (G * Gᴴ) = 0 := by
      have hz : (1 - D) * diagonal (RCLike.ofReal ∘ ev) = 0 := by
        ext i j
        simp only [D, sub_mul, Matrix.one_mul, diagonal_mul_diagonal, Matrix.sub_apply,
          diagonal_apply, Function.comp_apply, Matrix.zero_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hi : ev i ≠ 0
          · simp [hi]
          · push Not at hi
            simp [hi]
        · simp [hij]
      rw [hspec]
      calc U * (1 - D) * Uᴴ * (U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ)
          = U * ((1 - D) * (Uᴴ * U) * diagonal (RCLike.ofReal ∘ ev)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUU, Matrix.mul_one, hz, Matrix.mul_zero, Matrix.zero_mul]
    have hCG : (U * (1 - D) * Uᴴ) * G = 0 := (mul_self_mul_conjTranspose_eq_zero G _).mp hC
    have hP : U * T * (U * T)ᴴ = 1 - U * (1 - D) * Uᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc U T, ← Matrix.mul_assoc T, hTT, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, hUU', ← Matrix.mul_assoc, sub_sub_cancel]
    rw [hP, Matrix.sub_mul, Matrix.one_mul, hCG, sub_zero]

end Range

section Completion

variable {ρ Q : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype Q] [DecidableEq Q]

/-- The Kraus completion of a partial isometry `W : ℂ^Q → ℂ^ρ` at a point `r₀ : ρ`:
`W` together with `|r₀⟩⟨j| (1 - W† W)` for `j ∈ Q`. -/
def complKraus (W : Matrix ρ Q ℂ) (r₀ : ρ) : Option Q → Matrix ρ Q ℂ
  | none => W
  | some j => single r₀ j (1 : ℂ) * (1 - Wᴴ * W)

@[simp] theorem complKraus_none (W : Matrix ρ Q ℂ) (r₀ : ρ) : complKraus W r₀ none = W := rfl

theorem complKraus_some (W : Matrix ρ Q ℂ) (r₀ : ρ) (j : Q) :
    complKraus W r₀ (some j) = single r₀ j (1 : ℂ) * (1 - Wᴴ * W) := rfl

omit [DecidableEq ρ] [DecidableEq Q] in
/-- For a partial isometry, `W† W` is idempotent. -/
theorem conjTranspose_mul_self_idem {W : Matrix ρ Q ℂ} (hW : W * Wᴴ * W = W) :
    Wᴴ * W * (Wᴴ * W) = Wᴴ * W := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W Wᴴ W, hW]

/-- **The Kraus completion is trace preserving**: `Σ_t K_t† K_t = 1`. -/
theorem sum_complKraus {W : Matrix ρ Q ℂ} (hW : W * Wᴴ * W = W) (r₀ : ρ) :
    ∑ t, (complKraus W r₀ t)ᴴ * complKraus W r₀ t = 1 := by
  classical
  set P : Matrix Q Q ℂ := 1 - Wᴴ * W with hPdef
  have hPh : Pᴴ = P := by
    simp [hPdef, conjTranspose_sub, conjTranspose_mul]
  have hPP : P * P = P := by
    rw [hPdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      conjTranspose_mul_self_idem hW, sub_self, sub_zero]
  have hterm : ∀ j, (complKraus W r₀ (some j))ᴴ * complKraus W r₀ (some j) =
      Pᴴ * single j j 1 * P := by
    intro j
    rw [complKraus_some, ← hPdef, conjTranspose_mul, transpose_single_conj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (single j r₀ 1) (single r₀ j 1), single_mul_single_same, mul_one]
  rw [Fintype.sum_option, complKraus_none]
  simp only [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_one, Matrix.mul_one, hPh, hPP, hPdef,
    add_sub_cancel]
where
  transpose_single_conj {j : Q} : (single r₀ j (1 : ℂ))ᴴ = single j r₀ 1 := by
    ext a b
    simp only [conjTranspose_apply, single_apply]
    by_cases h1 : r₀ = b <;> by_cases h2 : j = a <;> simp [h1, h2]

/-- The completing operators vanish on the initial space of `W`: `K_j W† = 0`. -/
theorem complKraus_some_mul_conjTranspose {W : Matrix ρ Q ℂ} (hW : W * Wᴴ * W = W) (r₀ : ρ)
    (j : Q) : complKraus W r₀ (some j) * Wᴴ = 0 := by
  have h : Wᴴ * W * Wᴴ = Wᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg conjTranspose hW
  rw [complKraus_some, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h, sub_self,
    Matrix.mul_zero]

end Completion

end NLQC.Math
