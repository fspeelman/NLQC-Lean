module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import NLQC.Math.ComplexPermutation

@[expose] public section

/-!
# Character tables of finite abelian groups as matrices

A matrix `K` with rows `R` and columns `G` is a **character table** (`IsCharTable K`) if there
are a finite abelian group `H`, a labelling `β : G ≃ H` of the columns by group elements and a
labelling `σ : R ≃ Ĥ` of the rows by **all** characters, with `K r f = σ r (β f)`. Row and
column orders are arbitrary, as in Yu–Griffiths–Cohen, arXiv:1109.5013v2, Sec. III.

* entries have modulus one and are `|G|`-th roots of unity;
* rows are closed under entrywise products and conjugation (`exists_row_mul_equiv`,
  `exists_row_star_equiv`), and rows and columns are orthogonal
  (`mul_conjTranspose_self`, `conjTranspose_mul_self`);
* the transpose of a character table is a character table (`IsCharTable.transpose`, by
  Pontryagin double duality).
-/

namespace NLQC.Math

open Matrix

section AddChar

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- A character of a finite abelian group takes values `|H|`-th roots of unity. -/
theorem addChar_pow_card_eq_one (ψ : AddChar H ℂ) (h : H) : ψ h ^ Fintype.card H = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

/-- A character of a finite abelian group takes values of modulus one. -/
theorem norm_addChar_apply (ψ : AddChar H ℂ) (h : H) : ‖ψ h‖ = 1 := by
  have h1 := congrArg norm (addChar_pow_card_eq_one ψ h)
  rw [norm_pow, norm_one] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1

theorem star_addChar_apply (ψ : AddChar H ℂ) (h : H) : star (ψ h) = (-ψ) h := by
  rw [AddChar.neg_apply']
  have h1 := star_mul_self_of_norm_eq_one (norm_addChar_apply ψ h)
  have h0 : ψ h ≠ 0 := by
    intro h0; have := norm_addChar_apply ψ h; rw [h0, norm_zero] at this; exact zero_ne_one this
  exact eq_inv_of_mul_eq_one_left h1

end AddChar

/-- `K` is a character table of a finite abelian group: `K r f = σ r (β f)` for a group `H`,
a column labelling `β : G ≃ H` and a row labelling `σ : R ≃ Ĥ` by all characters. -/
def IsCharTable {R G : Type*} (K : Matrix R G ℂ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H) (β : G ≃ H) (σ : R ≃ AddChar H ℂ),
    ∀ r f, K r f = σ r (β f)

namespace IsCharTable

variable {R G : Type*} {K : Matrix R G ℂ}

theorem norm_eq_one (hK : IsCharTable K) (r : R) (f : G) : ‖K r f‖ = 1 := by
  obtain ⟨H, _, _, β, σ, hK⟩ := hK
  rw [hK]; exact norm_addChar_apply _ _

theorem ne_zero (hK : IsCharTable K) (r : R) (f : G) : K r f ≠ 0 := fun h => by
  have := hK.norm_eq_one r f; rw [h, norm_zero] at this; exact zero_ne_one this

theorem pow_card_eq_one [Fintype G] (hK : IsCharTable K) (r : R) (f : G) :
    K r f ^ Fintype.card G = 1 := by
  obtain ⟨H, _, _, β, σ, hK⟩ := hK
  rw [hK, Fintype.card_congr β]; exact addChar_pow_card_eq_one _ _

/-- Multiplying the rows by a fixed row permutes the rows. -/
theorem exists_row_mul_equiv (hK : IsCharTable K) (r : R) :
    ∃ e : R ≃ R, ∀ r' f, K r f * K r' f = K (e r') f := by
  obtain ⟨H, _, _, β, σ, hK⟩ := hK
  refine ⟨σ.trans ((Equiv.addLeft (σ r)).trans σ.symm), fun r' f => ?_⟩
  simp only [hK, Equiv.trans_apply, Equiv.coe_addLeft, Equiv.apply_symm_apply,
    AddChar.add_apply]

/-- Conjugating the rows permutes the rows. -/
theorem exists_row_star_equiv (hK : IsCharTable K) :
    ∃ e : R ≃ R, ∀ r f, star (K r f) = K (e r) f := by
  obtain ⟨H, _, _, β, σ, hK⟩ := hK
  refine ⟨σ.trans ((Equiv.neg _).trans σ.symm), fun r f => ?_⟩
  simp only [hK, Equiv.trans_apply, Equiv.neg_apply, Equiv.apply_symm_apply]
  exact star_addChar_apply _ _

theorem card_eq [Fintype R] [Fintype G] (hK : IsCharTable K) :
    Fintype.card R = Fintype.card G := by
  obtain ⟨H, _, _, β, σ, -⟩ := hK
  classical
  rw [Fintype.card_congr σ, AddChar.card_eq, Fintype.card_congr β]

/-- Columns of a character table are orthogonal: `Kᴴ K = |G| 1`. -/
theorem conjTranspose_mul_self [Fintype R] [Fintype G] [DecidableEq G] (hK : IsCharTable K) :
    Kᴴ * K = (Fintype.card G : ℂ) • 1 := by
  obtain ⟨H, _, _, β, σ, hK'⟩ := hK
  classical
  ext f f'
  simp only [Matrix.mul_apply, conjTranspose_apply, hK', Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply, star_addChar_apply]
  simp only [AddChar.neg_apply]
  have key : ∀ ψ : AddChar H ℂ, ψ (-β f) * ψ (β f') = ψ (β f' - β f) := fun ψ => by
    rw [← AddChar.map_add_eq_mul, sub_eq_add_neg, add_comm]
  simp only [key, AddChar.sum_apply_eq_ite, sub_eq_zero, EmbeddingLike.apply_eq_iff_eq]
  rw [Fintype.card_congr β]
  by_cases hff : f = f'
  · simp [hff]
  · simp [hff, Ne.symm hff]

/-- Rows of a character table are orthogonal: `K Kᴴ = |G| 1`. -/
theorem mul_conjTranspose_self [Fintype R] [DecidableEq R] [Fintype G] (hK : IsCharTable K) :
    K * Kᴴ = (Fintype.card G : ℂ) • 1 := by
  obtain ⟨H, _, _, β, σ, hK'⟩ := hK
  classical
  ext r r'
  simp only [Matrix.mul_apply, conjTranspose_apply, hK', Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Equiv.sum_comp β.symm]
  simp only [Equiv.apply_symm_apply, star_addChar_apply, ← AddChar.add_apply]
  rw [AddChar.sum_eq_ite, Fintype.card_congr β]
  by_cases hrr : r = r'
  · subst hrr; simp
  · have : σ r + -σ r' ≠ 0 := fun h => hrr (σ.injective (by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h))
    simp [hrr, this]

/-- **The transpose of a character table is a character table** (Pontryagin double duality). -/
theorem transpose (hK : IsCharTable K) : IsCharTable Kᵀ := by
  obtain ⟨H, _, _, β, σ, hK'⟩ := hK
  classical
  refine ⟨AddChar H ℂ, inferInstance, inferInstance, σ,
    β.trans (AddChar.doubleDualEquiv (α := H)).toEquiv, fun f r => ?_⟩
  simp [hK']

end IsCharTable

end NLQC.Math
