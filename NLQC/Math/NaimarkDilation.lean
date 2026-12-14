module

public import NLQC.Math.PsdFunctions
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Naimark dilation of a finite family of measurements
-/

namespace NLQC.Math.Naimark

open Matrix
open scoped ComplexOrder

variable {A O : Type} [Fintype A] [DecidableEq A] [Fintype O] [DecidableEq O]

/-! ### Partial isometries and their unitary dilation -/

section Unitary

variable {m : Type} [Fintype m] [DecidableEq m]

/-- **Halmos' unitary dilation of a partial isometry**:
`U = [[T, 1 - T T†], [1 - T† T, -T†]]`. -/
def dilationUnitary (T : Matrix m m ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  fromBlocks T (1 - T * Tᴴ) (1 - Tᴴ * T) (-Tᴴ)

theorem conjTranspose_mul_dilationUnitary {T : Matrix m m ℂ} (hT : T * Tᴴ * T = T) :
    (dilationUnitary T)ᴴ * dilationUnitary T = 1 := by
  have hT' : Tᴴ * T * Tᴴ = Tᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg conjTranspose hT
  have h1 : Tᴴ * T * (Tᴴ * T) = Tᴴ * T := by rw [← Matrix.mul_assoc, hT']
  have h2 : T * Tᴴ * (T * Tᴴ) = T * Tᴴ := by rw [← Matrix.mul_assoc, hT]
  have h3 : Tᴴ * (T * Tᴴ) = Tᴴ := by rw [← Matrix.mul_assoc, hT']
  have h4 : T * (Tᴴ * T) = T := by rw [← Matrix.mul_assoc, hT]
  have h5 : Tᴴ * T * Tᴴ = Tᴴ := hT'
  have h6 : T * Tᴴ * T = T := hT
  rw [dilationUnitary, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_neg]
  congr 1
  · simp only [mul_sub, sub_mul, mul_one, one_mul, h1]
    abel
  · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_neg, h3, h5]
    abel
  · simp only [mul_sub, sub_mul, mul_one, one_mul, neg_mul, h4, h6]
    abel
  · simp only [mul_sub, sub_mul, mul_one, one_mul, neg_mul, mul_neg, neg_neg, h2]
    abel

theorem dilationUnitary_mul_conjTranspose {T : Matrix m m ℂ} (hT : T * Tᴴ * T = T) :
    dilationUnitary T * (dilationUnitary T)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_dilationUnitary hT)

omit [DecidableEq m] in
/-- `T = S J†` is a partial isometry when `S` and `J` are isometries. -/
theorem partialIsometry_of_isometries {n : Type} [Fintype n] [DecidableEq n] {S J : Matrix m n ℂ}
    (hS : Sᴴ * S = 1) (hJ : Jᴴ * J = 1) : S * Jᴴ * (S * Jᴴ)ᴴ * (S * Jᴴ) = S * Jᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  calc S * Jᴴ * (J * Sᴴ) * (S * Jᴴ) = S * (Jᴴ * J) * (Sᴴ * S) * Jᴴ := by
        simp only [Matrix.mul_assoc]
    _ = S * Jᴴ := by rw [hS, hJ, Matrix.mul_one, Matrix.mul_one]

end Unitary

/-! ### The embedding, the stacked square roots and the coordinate projectors -/

/-- The embedding `a ↦ a ⊗ |o₀⟩`. -/
def embed (o₀ : O) : Matrix (A × O) A ℂ :=
  of fun p a => if p.1 = a ∧ p.2 = o₀ then 1 else 0

theorem conjTranspose_embed_mul (o₀ : O) : (embed (A := A) o₀)ᴴ * embed (A := A) o₀ = 1 := by
  ext a b
  simp only [embed, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [ha']) (by simp),
    Finset.sum_eq_single o₀ (fun o _ ho => by simp [ho]) (by simp)]
  by_cases h : a = b <;> simp [h]

/-- The stacked square roots `a ↦ Σ_o √E_o a ⊗ |o⟩`. -/
noncomputable def stack (E : O → Matrix A A ℂ) : Matrix (A × O) A ℂ :=
  of fun p a => msqrt (E p.2) p.1 a

omit [DecidableEq O] in
theorem conjTranspose_stack_mul {E : O → Matrix A A ℂ} (hE : ∀ o, (E o).PosSemidef)
    (hsum : ∑ o, E o = 1) : (stack E)ᴴ * stack E = 1 := by
  rw [← hsum]
  ext a b
  simp only [stack, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  conv_rhs => rw [← msqrt_mul_self (hE o)]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← (msqrt_psd (σ := E o)).isHermitian.apply a a']

/-- The projector `Π_o = (1 ⊗ |o⟩⟨o|) ⊕ δ_{o o₀} 1`. -/
def coordProj (o₀ o : O) : Matrix ((A × O) ⊕ (A × O)) ((A × O) ⊕ (A × O)) ℂ :=
  diagonal (Sum.elim (fun p => if p.2 = o then 1 else 0) (fun _ => if o = o₀ then 1 else 0))

theorem coordProj_mul (o₀ o o' : O) :
    coordProj (A := A) o₀ o * coordProj o₀ o' = if o = o' then coordProj o₀ o else 0 := by
  by_cases h : o = o'
  · subst h
    simp only [coordProj, diagonal_mul_diagonal, ite_true]
    congr 1
    ext d
    rcases d with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp
  · simp only [coordProj, diagonal_mul_diagonal, h, ite_false, ← diagonal_zero]
    congr 1
    ext d
    rcases d with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs with h1 h2 <;> simp_all

omit [Fintype A] in
theorem sum_coordProj (o₀ : O) : ∑ o, coordProj (A := A) o₀ o = 1 := by
  ext d d'
  simp only [coordProj, Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : d = d'
  · subst h
    rcases d with p | p <;> simp
  · simp [h]

omit [Fintype A] [Fintype O] in
theorem posSemidef_coordProj (o₀ o : O) : (coordProj (A := A) o₀ o).PosSemidef := by
  refine PosSemidef.diagonal fun d => ?_
  rcases d with p | p <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;>
    split_ifs <;> norm_num

/-! ### The dilation -/

/-- The partial isometry `T_E = S_E J†`. -/
noncomputable def partialIso (o₀ : O) (E : O → Matrix A A ℂ) : Matrix (A × O) (A × O) ℂ :=
  stack E * (embed o₀)ᴴ

/-- **The dilated projective measurement** `F_o = U† Π_o U`. -/
noncomputable def dilatedEffect (o₀ : O) (E : O → Matrix A A ℂ) (o : O) :
    Matrix ((A × O) ⊕ (A × O)) ((A × O) ⊕ (A × O)) ℂ :=
  (dilationUnitary (partialIso o₀ E))ᴴ * coordProj o₀ o * dilationUnitary (partialIso o₀ E)

/-- **The common isometry** `V = J ⊕ 0`. -/
def dilationIsometry (o₀ : O) : Matrix ((A × O) ⊕ (A × O)) A ℂ :=
  fromRows (embed (A := A) o₀) 0

theorem conjTranspose_dilationIsometry_mul (o₀ : O) :
    (dilationIsometry (A := A) o₀)ᴴ * dilationIsometry (A := A) o₀ = 1 := by
  rw [dilationIsometry, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_embed_mul, conjTranspose_zero, Matrix.zero_mul, add_zero]

variable {E : O → Matrix A A ℂ}

theorem partialIso_spec (o₀ : O) (hE : ∀ o, (E o).PosSemidef) (hsum : ∑ o, E o = 1) :
    partialIso o₀ E * (partialIso o₀ E)ᴴ * partialIso o₀ E = partialIso o₀ E :=
  partialIsometry_of_isometries (conjTranspose_stack_mul hE hsum) (conjTranspose_embed_mul o₀)

theorem dilationUnitary_mul_dilationIsometry (o₀ : O) (hE : ∀ o, (E o).PosSemidef)
    (hsum : ∑ o, E o = 1) :
    dilationUnitary (partialIso o₀ E) * dilationIsometry o₀ = fromRows (stack E) 0 := by
  have hJ := conjTranspose_embed_mul (A := A) o₀
  have hS := conjTranspose_stack_mul hE hsum
  rw [dilationUnitary, dilationIsometry, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, partialIso, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  · rw [Matrix.mul_assoc, hJ, Matrix.mul_one]
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hJ,
      Matrix.mul_one, hS, Matrix.mul_one, sub_self]

theorem conjTranspose_fromRows_mul_coordProj_mul (o₀ o : O) (S : Matrix (A × O) A ℂ) :
    (fromRows S 0)ᴴ * coordProj o₀ o * fromRows S 0 =
      Sᴴ * diagonal (fun p : A × O => if p.2 = o then (1 : ℂ) else 0) * S := by
  have hP : coordProj (A := A) o₀ o =
      fromBlocks (diagonal (fun p : A × O => if p.2 = o then (1 : ℂ) else 0)) 0 0
      (diagonal fun _ => if o = o₀ then 1 else 0) := by
    ext (p | p) (q | q) <;> simp [coordProj, fromBlocks, diagonal_apply]
  rw [hP, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [conjTranspose_zero, Matrix.zero_mul, add_zero, Matrix.mul_zero]

theorem compress_dilatedEffect (o₀ : O) (hE : ∀ o, (E o).PosSemidef) (hsum : ∑ o, E o = 1)
    (o : O) :
    (dilationIsometry (A := A) o₀)ᴴ * dilatedEffect o₀ E o * dilationIsometry (A := A) o₀ =
      E o := by
  have hU := dilationUnitary_mul_dilationIsometry (A := A) o₀ hE hsum
  have hassoc :
      (dilationIsometry (A := A) o₀)ᴴ * dilatedEffect o₀ E o * dilationIsometry (A := A) o₀ =
      (dilationUnitary (partialIso o₀ E) * dilationIsometry (A := A) o₀)ᴴ * coordProj o₀ o *
        (dilationUnitary (partialIso o₀ E) * dilationIsometry (A := A) o₀) := by
    simp only [dilatedEffect, conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, hU, conjTranspose_fromRows_mul_coordProj_mul]
  conv_rhs => rw [← msqrt_mul_self (hE o)]
  ext a b
  simp only [Matrix.mul_apply, diagonal_apply, stack, conjTranspose_apply, of_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← (msqrt_psd (σ := E o)).isHermitian.apply a a']

theorem dilatedEffect_mul (o₀ : O) (hE : ∀ o, (E o).PosSemidef) (hsum : ∑ o, E o = 1)
    (o o' : O) : dilatedEffect o₀ E o * dilatedEffect o₀ E o' =
      if o = o' then dilatedEffect o₀ E o else 0 := by
  have hU := dilationUnitary_mul_conjTranspose (partialIso_spec o₀ hE hsum)
  calc dilatedEffect o₀ E o * dilatedEffect o₀ E o'
      = (dilationUnitary (partialIso o₀ E))ᴴ * (coordProj o₀ o *
          (dilationUnitary (partialIso o₀ E) * (dilationUnitary (partialIso o₀ E))ᴴ) *
          coordProj o₀ o') * dilationUnitary (partialIso o₀ E) := by
        simp only [dilatedEffect, Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, coordProj_mul]
        split_ifs
        · rfl
        · rw [Matrix.mul_zero, Matrix.zero_mul]

theorem sum_dilatedEffect (o₀ : O) (hE : ∀ o, (E o).PosSemidef) (hsum : ∑ o, E o = 1) :
    ∑ o, dilatedEffect o₀ E o = 1 := by
  simp only [dilatedEffect, ← Finset.sum_mul, ← Finset.mul_sum, sum_coordProj, Matrix.mul_one]
  exact conjTranspose_mul_dilationUnitary (partialIso_spec o₀ hE hsum)

theorem posSemidef_dilatedEffect (o₀ : O) (o : O) : (dilatedEffect o₀ E o).PosSemidef :=
  (posSemidef_coordProj o₀ o).conjTranspose_mul_mul_same _

/-- **Naimark dilation of a finite family of POVMs**: one isometry `V` and projective
measurements `F^θ` on `(A × O) ⊕ (A × O)` with `V† F^θ_o V = E^θ_o`. -/
theorem exists_projective_dilation {Θ : Type} [Nonempty O] (E : Θ → O → Matrix A A ℂ)
    (hE : ∀ θ o, (E θ o).PosSemidef) (hsum : ∀ θ, ∑ o, E θ o = 1) :
    ∃ (V : Matrix ((A × O) ⊕ (A × O)) A ℂ)
      (F : Θ → O → Matrix ((A × O) ⊕ (A × O)) ((A × O) ⊕ (A × O)) ℂ),
      Vᴴ * V = 1 ∧ (∀ θ o, (F θ o).PosSemidef) ∧ (∀ θ, ∑ o, F θ o = 1) ∧
      (∀ θ o o', F θ o * F θ o' = if o = o' then F θ o else 0) ∧
      (∀ θ o, Vᴴ * F θ o * V = E θ o) := by
  obtain ⟨o₀⟩ := ‹Nonempty O›
  exact ⟨dilationIsometry o₀, fun θ => dilatedEffect o₀ (E θ),
    conjTranspose_dilationIsometry_mul o₀, fun θ o => posSemidef_dilatedEffect o₀ o,
    fun θ => sum_dilatedEffect o₀ (hE θ) (hsum θ),
    fun θ o o' => dilatedEffect_mul o₀ (hE θ) (hsum θ) o o',
    fun θ o => compress_dilatedEffect o₀ (hE θ) (hsum θ) o⟩

end NLQC.Math.Naimark
