module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Operator-valued Gram matrices and POVM compression

Two Loewner inequalities that turn a positive semidefinite block matrix `Y` on `L × R` (a dual
certificate of a first-level moment relaxation) into an operator inequality. Write
`blockOf Y s t : Matrix R R ℂ` for the `(s, t)` block, `(blockOf Y s t) r r' = Y (s, r) (t, r')`.

* **Operator Gram** (`posSemidef_sum_kron_blockOf`): for any matrices `S_s` on `H`,
  `Σ_{s,t} S_s† S_t ⊗ Y_{st} ≥ 0`. With `Y = C† C` this is `G† G` for
  `G = Σ_t S_t ⊗ C_t`.
* **POVM compression** (`posSemidef_sum_kron_blockOf_sub_mul`): for a sub-POVM
  (`P_o ≥ 0`, `Σ_o P_o ≤ 1`), `Σ_{o,o'} P_o P_{o'} ⊗ Y_{o o'} ≤ Σ_o P_o ⊗ Y_{o o}`. The
  difference is `Σ_o (Ĉ_o - X)† (P_o ⊗ 1) (Ĉ_o - X) + X† ((1 - Σ_o P_o) ⊗ 1) X` with
  `X = Σ_o P_o ⊗ C_o` and `Ĉ_o = 1 ⊗ C_o`. For projective measurements this is the identity
  `P_o P_{o'} = δ_{o o'} P_o` used by the moment relaxation; for POVMs it is the correct
  inequality, so a first-level certificate stays sound without a Naimark dilation.
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-- **The `(s, t)` block** of a matrix on `L × R`. -/
def blockOf {L R : Type*} (Y : Matrix (L × R) (L × R) ℂ) (s t : L) : Matrix R R ℂ :=
  Matrix.of fun r r' => Y (s, r) (t, r')

/-- The column slice `C_t = C (·, (t, ·))` of a factor. -/
def colSlice {K L R : Type*} (C : Matrix K (L × R) ℂ) (t : L) : Matrix K R ℂ :=
  Matrix.of fun k r' => C k (t, r')

theorem blockOf_conjTranspose_mul {K L R : Type*} [Fintype K] (C : Matrix K (L × R) ℂ)
    (s t : L) : blockOf (Cᴴ * C) s t = (colSlice C s)ᴴ * colSlice C t := by
  ext r r'
  simp [blockOf, colSlice, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem opGram_sub_kronecker {α β γ δ : Type*} (A B : Matrix α β ℂ) (C : Matrix γ δ ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [sub_mul]

theorem opGram_sum_kronecker {ι α β γ δ : Type*} (s : Finset ι) (A : ι → Matrix α β ℂ)
    (C : Matrix γ δ ℂ) : (∑ i ∈ s, A i) ⊗ₖ C = ∑ i ∈ s, A i ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem exists_eq_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℂ} (hY : Y.PosSemidef) : ∃ C : Matrix n n ℂ, Y = Cᴴ * C := by
  obtain ⟨C, hC, -, hCC⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hY.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hY.nonneg)
  refine ⟨C, ?_⟩
  have h : Cᴴ = C := hC.star_eq
  rw [h]
  exact hCC.symm

variable {H L R O : Type*} [Fintype H] [DecidableEq H] [Fintype L] [DecidableEq L] [Fintype R]
  [DecidableEq R]

omit [DecidableEq H] in
/-- **Operator-valued Gram matrices**: for `Y ≥ 0` on `L × R` and any matrices `S_s` on `H`,
`Σ_{s,t} S_s† S_t ⊗ Y_{st} ≥ 0`. -/
theorem posSemidef_sum_kron_blockOf {Y : Matrix (L × R) (L × R) ℂ} (hY : Y.PosSemidef)
    (S : L → Matrix H H ℂ) :
    (∑ s, ∑ t, ((S s)ᴴ * S t) ⊗ₖ blockOf Y s t).PosSemidef := by
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul_self hY
  set G : Matrix (H × (L × R)) (H × R) ℂ := ∑ t, S t ⊗ₖ colSlice C t
  have h : ∑ s, ∑ t, ((S s)ᴴ * S t) ⊗ₖ blockOf (Cᴴ * C) s t = Gᴴ * G := by
    simp only [G, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, conjTranspose_kronecker,
      ← mul_kronecker_mul, blockOf_conjTranspose_mul]
    exact Finset.sum_comm
  rw [h]
  exact posSemidef_conjTranspose_mul_self G

omit [Fintype L] [DecidableEq L] in
/-- **POVM compression**: for `P_o ≥ 0` with `Σ_o P_o ≤ 1` and `Y ≥ 0` on `O × R`,
`Σ_{o,o'} P_o P_{o'} ⊗ Y_{o o'} ≤ Σ_o P_o ⊗ Y_{o o}`. -/
theorem posSemidef_sum_kron_blockOf_sub_mul [Fintype O] [DecidableEq O]
    {Y : Matrix (O × R) (O × R) ℂ} (hY : Y.PosSemidef) (P : O → Matrix H H ℂ)
    (hP : ∀ o, (P o).PosSemidef) (hsum : (1 - ∑ o, P o).PosSemidef) :
    (∑ o, P o ⊗ₖ blockOf Y o o - ∑ o, ∑ o', (P o * P o') ⊗ₖ blockOf Y o o').PosSemidef := by
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul_self hY
  set c : O → Matrix (O × R) R ℂ := colSlice C
  set X : Matrix (H × (O × R)) (H × R) ℂ := ∑ o, P o ⊗ₖ c o
  set Ch : O → Matrix (H × (O × R)) (H × R) ℂ := fun o => (1 : Matrix H H ℂ) ⊗ₖ c o
  set Ph : O → Matrix (H × (O × R)) (H × (O × R)) ℂ :=
    fun o => P o ⊗ₖ (1 : Matrix (O × R) (O × R) ℂ)
  have hPH : ∀ o, (P o)ᴴ = P o := fun o => (hP o).isHermitian.eq
  have hXH : Xᴴ = ∑ o, P o ⊗ₖ (c o)ᴴ := by
    simp only [X, conjTranspose_sum, conjTranspose_kronecker, hPH]
  have hChP : ∀ o, (Ch o)ᴴ * Ph o = P o ⊗ₖ (c o)ᴴ := fun o => by
    simp only [Ch, Ph, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hPCh : ∀ o, Ph o * Ch o = P o ⊗ₖ c o := fun o => by
    simp only [Ch, Ph, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hXX : Xᴴ * X = ∑ o, ∑ o', (P o * P o') ⊗ₖ blockOf (Cᴴ * C) o o' := by
    rw [hXH]
    simp only [X, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul,
      blockOf_conjTranspose_mul, c]
    exact Finset.sum_comm
  have hdiag : ∀ o, (Ch o)ᴴ * Ph o * Ch o = P o ⊗ₖ blockOf (Cᴴ * C) o o := fun o => by
    rw [hChP, ← mul_kronecker_mul, Matrix.mul_one, blockOf_conjTranspose_mul]
  have hsumPh : ∑ o, Ph o = (∑ o, P o) ⊗ₖ (1 : Matrix (O × R) (O × R) ℂ) := by
    simp only [Ph, opGram_sum_kronecker]
  have e1 : ∀ o, (Ch o - X)ᴴ * Ph o * (Ch o - X) =
      (Ch o)ᴴ * Ph o * Ch o - (Ch o)ᴴ * Ph o * X - Xᴴ * (Ph o * Ch o) + Xᴴ * Ph o * X :=
    fun o => by
      simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
  have e2 : ∑ o, (Ch o)ᴴ * Ph o * X = Xᴴ * X := by
    rw [← Matrix.sum_mul, hXH]
    simp only [hChP]
  have e3 : ∑ o, Xᴴ * (Ph o * Ch o) = Xᴴ * X := by
    rw [← Matrix.mul_sum]
    simp only [hPCh, X]
  have e4 : ∑ o, Xᴴ * Ph o * X = Xᴴ * ((∑ o, P o) ⊗ₖ (1 : Matrix (O × R) (O × R) ℂ)) * X := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsumPh]
  have key : ∑ o, P o ⊗ₖ blockOf (Cᴴ * C) o o - Xᴴ * X =
      ∑ o, (Ch o - X)ᴴ * Ph o * (Ch o - X) +
        Xᴴ * ((1 - ∑ o, P o) ⊗ₖ (1 : Matrix (O × R) (O × R) ℂ)) * X := by
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, e3, e4, hdiag]
    rw [opGram_sub_kronecker, Matrix.mul_sub, Matrix.sub_mul, one_kronecker_one, Matrix.mul_one]
    abel
  rw [← hXX, key]
  refine (posSemidef_sum _ fun o _ => ?_).add ?_
  · exact ((hP o).kronecker PosSemidef.one).conjTranspose_mul_mul_same _
  · exact (hsum.kronecker PosSemidef.one).conjTranspose_mul_mul_same _

end NLQC.Math
