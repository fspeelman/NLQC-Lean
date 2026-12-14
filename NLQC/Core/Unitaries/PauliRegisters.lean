module

public import NLQC.Core.Unitaries.PauliStrings

@[expose] public section

/-!
# Pauli strings on composite registers

* `sumSplit α β`: a register on `α ⊕ β` is a pair of registers; `pauli_sum`: a Pauli string on
  `α ⊕ β` is the tensor product of its restrictions.
* `IsCliffordPair U`: a unitary on `(α → Fin 2) × (β → Fin 2)` mapping tensor products of
  Pauli strings to multiples of such products under conjugation by `U` and by `U†`;
  `IsCliffordPair.toSum`: then `U` is Clifford on the register `α ⊕ β`.
* `IsClifford.kron_one`: `V ⊗ 1` for a Clifford `V`.
* `bellU`: the Bell-basis unitary `|a, b⟩ ↦ (X^a Z^b ⊗ 1)|Φ⟩`; `bellU_conj`:
  `bellU† (X^{x₁}Z^{z₁} ⊗ X^{x₂}Z^{z₂}) bellU ∝ X^{x₁+x₂}Z^{z₁} ⊗ X^{z₁+z₂}Z^{x₂}`;
  `isCliffordPair_bellU`.
* `qubitPerm π`: permuting qubits is Clifford.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

/-- `(α ⊕ β → Fin 2) ≃ (α → Fin 2) × (β → Fin 2)`. -/
abbrev sumSplit (α β : Type) : (α ⊕ β → Fin 2) ≃ (α → Fin 2) × (β → Fin 2) :=
  Equiv.sumArrowEquivProdArrow α β (Fin 2)

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
@[simp] theorem sumSplit_apply (p : α ⊕ β → Fin 2) :
    sumSplit α β p = (fun i => p (Sum.inl i), fun i => p (Sum.inr i)) := rfl

omit [DecidableEq α] [DecidableEq β] in
theorem dot_sum (z c : α ⊕ β → Fin 2) :
    dot z c = dot (fun i => z (Sum.inl i)) (fun i => c (Sum.inl i)) +
      dot (fun i => z (Sum.inr i)) (fun i => c (Sum.inr i)) := by
  simp [dot, Fintype.sum_sum_type]

omit [DecidableEq α] [DecidableEq β] in
/-- **Pauli strings on a sum of registers** are tensor products. -/
theorem pauli_sum (X Z : α ⊕ β → Fin 2) :
    pauli X Z = (pauli (fun i => X (Sum.inl i)) (fun i => Z (Sum.inl i)) ⊗ₖ
      pauli (fun i => X (Sum.inr i)) (fun i => Z (Sum.inr i))).submatrix
        (sumSplit α β) (sumSplit α β) := by
  ext p p'
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, pauli_apply, dot_sum, zsign_add,
    sumSplit_apply]
  have e : p = p' + X ↔ ((fun i => p (Sum.inl i)) = (fun i => p' (Sum.inl i)) +
      (fun i => X (Sum.inl i)) ∧ (fun i => p (Sum.inr i)) = (fun i => p' (Sum.inr i)) +
      (fun i => X (Sum.inr i))) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      cases i with
      | inl i => exact congrFun h1 i
      | inr i => exact congrFun h2 i
  by_cases h : p = p' + X
  · subst h
    simp [Pi.add_def]
  · have : ¬ ((fun i => p (Sum.inl i)) = (fun i => p' (Sum.inl i)) + (fun i => X (Sum.inl i)) ∧
        (fun i => p (Sum.inr i)) = (fun i => p' (Sum.inr i)) + (fun i => X (Sum.inr i))) :=
      fun h' => h (e.mpr h')
    rw [not_and_or] at this
    rcases this with h1 | h1 <;> simp only [h, h1, ↓reduceIte, zero_mul, mul_zero]

/-- **A two-register Clifford unitary.** -/
def IsCliffordPair (U : Matrix ((α → Fin 2) × (β → Fin 2)) ((α → Fin 2) × (β → Fin 2)) ℂ) :
    Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    (∀ (x₁ z₁ : α → Fin 2) (x₂ z₂ : β → Fin 2), ∃ (c : ℂ) (x₁' z₁' : α → Fin 2)
      (x₂' z₂' : β → Fin 2),
      U * (pauli x₁ z₁ ⊗ₖ pauli x₂ z₂) * Uᴴ = c • (pauli x₁' z₁' ⊗ₖ pauli x₂' z₂')) ∧
    (∀ (x₁ z₁ : α → Fin 2) (x₂ z₂ : β → Fin 2), ∃ (c : ℂ) (x₁' z₁' : α → Fin 2)
      (x₂' z₂' : β → Fin 2),
      Uᴴ * (pauli x₁ z₁ ⊗ₖ pauli x₂ z₂) * U = c • (pauli x₁' z₁' ⊗ₖ pauli x₂' z₂'))

theorem submatrix_mul_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m m ℂ)
    (e : n ≃ m) : A.submatrix e e * B.submatrix e e = (A * B).submatrix e e :=
  Matrix.submatrix_mul_equiv A B e e e

/-- **Transport to the register `α ⊕ β`.** -/
theorem IsCliffordPair.toSum
    {U : Matrix ((α → Fin 2) × (β → Fin 2)) ((α → Fin 2) × (β → Fin 2)) ℂ}
    (hU : IsCliffordPair U) : IsClifford (U.submatrix (sumSplit α β) (sumSplit α β)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hU
  have hct : (U.submatrix (sumSplit α β) (sumSplit α β))ᴴ =
      Uᴴ.submatrix (sumSplit α β) (sumSplit α β) := Matrix.conjTranspose_submatrix _ _ _
  have hP : ∀ (x₁ z₁ : α → Fin 2) (x₂ z₂ : β → Fin 2),
      (pauli x₁ z₁ ⊗ₖ pauli x₂ z₂).submatrix (sumSplit α β) (sumSplit α β) =
        pauli ((sumSplit α β).symm (x₁, x₂)) ((sumSplit α β).symm (z₁, z₂)) := by
    intro x₁ z₁ x₂ z₂
    rw [pauli_sum]
    rfl
  refine ⟨?_, ?_, fun X Z => ?_, fun X Z => ?_⟩
  · rw [hct, submatrix_mul_submatrix_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [hct, submatrix_mul_submatrix_equiv, h2, Matrix.submatrix_one_equiv]
  · obtain ⟨c, x₁', z₁', x₂', z₂', h⟩ := h3 (fun i => X (Sum.inl i)) (fun i => Z (Sum.inl i))
      (fun i => X (Sum.inr i)) (fun i => Z (Sum.inr i))
    refine ⟨c, (sumSplit α β).symm (x₁', x₂'), (sumSplit α β).symm (z₁', z₂'), ?_⟩
    rw [pauli_sum X Z, hct, submatrix_mul_submatrix_equiv, submatrix_mul_submatrix_equiv, h,
      ← hP]
    ext
    simp
  · obtain ⟨c, x₁', z₁', x₂', z₂', h⟩ := h4 (fun i => X (Sum.inl i)) (fun i => Z (Sum.inl i))
      (fun i => X (Sum.inr i)) (fun i => Z (Sum.inr i))
    refine ⟨c, (sumSplit α β).symm (x₁', x₂'), (sumSplit α β).symm (z₁', z₂'), ?_⟩
    rw [pauli_sum X Z, hct, submatrix_mul_submatrix_equiv, submatrix_mul_submatrix_equiv, h,
      ← hP]
    ext
    simp

/-- **`V ⊗ 1` is a two-register Clifford.** -/
theorem IsClifford.kron_one {V : Matrix (α → Fin 2) (α → Fin 2) ℂ} (hV : IsClifford V) :
    IsCliffordPair (V ⊗ₖ (1 : Matrix (β → Fin 2) (β → Fin 2) ℂ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hV
  refine ⟨?_, ?_, fun x₁ z₁ x₂ z₂ => ?_, fun x₁ z₁ x₂ z₂ => ?_⟩
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h1, Matrix.one_mul,
      one_kronecker_one]
  · rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h2, Matrix.one_mul,
      one_kronecker_one]
  · obtain ⟨c, x', z', h⟩ := h3 x₁ z₁
    refine ⟨c, x', z', x₂, z₂, ?_⟩
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, h,
      Matrix.one_mul, Matrix.mul_one, smul_kronecker]
  · obtain ⟨c, x', z', h⟩ := h4 x₁ z₁
    refine ⟨c, x', z', x₂, z₂, ?_⟩
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, h,
      Matrix.one_mul, Matrix.mul_one, smul_kronecker]

/-! ### The Bell-basis unitary -/

theorem trace_pauli (x z : ι → Fin 2) :
    (pauli x z).trace = if x = 0 ∧ z = 0 then (Fintype.card (ι → Fin 2) : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauli_apply]
  by_cases hx : x = 0
  · subst hx
    simp only [add_zero, ↓reduceIte, true_and]
    simp_rw [dot_comm z]
    rw [sum_zsign_dot]
  · have : ∀ c : ι → Fin 2, ¬ c = c + x := fun c h => hx (by
      rw [eq_add_iff_eq_add.mp h, add_self_eq_zero'])
    simp only [this, ↓reduceIte, Finset.sum_const_zero, hx, false_and]

theorem trace_conjTranspose_pauli_mul (a b x z : ι → Fin 2) :
    ((pauli a b)ᴴ * pauli x z).trace =
      if a = x ∧ b = z then (Fintype.card (ι → Fin 2) : ℂ) else 0 := by
  rw [pauli_conjTranspose, Matrix.smul_mul, pauli_mul, smul_smul, Matrix.trace_smul,
    trace_pauli]
  by_cases h : a = x ∧ b = z
  · obtain ⟨rfl, rfl⟩ := h
    simp [add_self_eq_zero', zsign_mul_self]
  · have : ¬ (a + x = 0 ∧ b + z = 0) := by
      rintro ⟨h1, h2⟩
      exact h ⟨by rw [← add_zero a, ← h1, ← add_assoc, add_self_eq_zero', zero_add],
        by rw [← add_zero b, ← h2, ← add_assoc, add_self_eq_zero', zero_add]⟩
    simp [this, h]

/-- **The Bell-basis unitary**: column `(a, b)` is the Bell state `bellN a b`. -/
noncomputable def bellU (ι : Type) [Fintype ι] [DecidableEq ι] :
    Matrix ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2)) ℂ :=
  fun p ab => bellN ab.1 ab.2 p

theorem bellU_mul_conjTranspose : bellU ι * (bellU ι)ᴴ = 1 := by
  ext p p'
  simpa [Matrix.mul_apply, bellU, Matrix.conjTranspose_apply, Matrix.one_apply] using
    bellN_complete p p'

theorem bellU_conjTranspose_mul : (bellU ι)ᴴ * bellU ι = 1 :=
  mul_eq_one_comm.mp bellU_mul_conjTranspose

/-- A matrix on two registers as a vector. -/
def vecOf {m n : Type} (M : Matrix m n ℂ) : m × n → ℂ := fun p => M p.1 p.2

theorem kron_mulVec_vecOf (A B M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    (A ⊗ₖ B) *ᵥ vecOf M = vecOf (A * M * Bᵀ) := by
  funext ⟨p₁, p₂⟩
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, vecOf, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem star_vecOf_dotProduct (M N : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    star (vecOf M) ⬝ᵥ vecOf N = (Mᴴ * N).trace := by
  simp only [dotProduct, vecOf, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem conj_apply_eq_dotProduct {m : Type} [Fintype m] (U K : Matrix m m ℂ) (i j : m) :
    (Uᴴ * K * U) i j = star (fun p => U p i) ⬝ᵥ (K *ᵥ fun p => U p j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem bellU_col (ab : (ι → Fin 2) × (ι → Fin 2)) :
    (fun p => bellU ι p ab) = bellScale ι • vecOf (pauli ab.1 ab.2) := by
  funext p
  simp [bellU, bellN, vecOf, mul_comm]

theorem bellU_conj_apply (A B : Matrix (ι → Fin 2) (ι → Fin 2) ℂ)
    (ab ab' : (ι → Fin 2) × (ι → Fin 2)) :
    ((bellU ι)ᴴ * (A ⊗ₖ B) * bellU ι) ab ab' =
      bellScale ι * bellScale ι * ((pauli ab.1 ab.2)ᴴ * (A * pauli ab'.1 ab'.2 * Bᵀ)).trace := by
  rw [conj_apply_eq_dotProduct, bellU_col, bellU_col, Matrix.mulVec_smul, kron_mulVec_vecOf,
    star_smul, smul_dotProduct, dotProduct_smul, star_vecOf_dotProduct, star_bellScale,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Conjugating Pauli strings by the Bell-basis unitary.** -/
theorem bellU_conj (x₁ z₁ x₂ z₂ : ι → Fin 2) :
    (bellU ι)ᴴ * (pauli x₁ z₁ ⊗ₖ pauli x₂ z₂) * bellU ι =
      zsign (dot z₂ x₂ + dot z₁ x₂) • (pauli (x₁ + x₂) z₁ ⊗ₖ pauli (z₁ + z₂) x₂) := by
  have hs := bellScale_mul_self (ι := ι)
  have hN : (Fintype.card (ι → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [bellU_conj_apply, pauli_transpose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, pauli_mul, smul_smul, Matrix.trace_smul,
    trace_conjTranspose_pauli_mul, hs, Matrix.smul_apply, kroneckerMap_apply, pauli_apply,
    smul_eq_mul]
  have e1 : a = x₁ + a' + x₂ ↔ a = a' + (x₁ + x₂) := by
    rw [add_comm x₁ a', add_assoc]
  have e2 : b = z₁ + b' + z₂ ↔ b = b' + (z₁ + z₂) := by
    rw [add_comm z₁ b', add_assoc]
  by_cases h1 : a = a' + (x₁ + x₂) <;> by_cases h2 : b = b' + (z₁ + z₂)
  · have c1 : x₁ + a' + x₂ = a' + (x₁ + x₂) := by abel
    have c2 : z₁ + b' + z₂ = b' + (z₁ + z₂) := by abel
    simp only [e1.mpr h1, e2.mpr h2, and_self, ↓reduceIte, c1, c2]
    field_simp
    rw [dot_add_left, zsign_add, zsign_add, dot_comm b' x₂]
    ring
  · simp [e2, h2]
  · simp [e1, h1]
  · simp [e1, h1]

/-- **The Bell-basis unitary is Clifford.** -/
theorem isCliffordPair_bellU : IsCliffordPair (bellU ι) := by
  refine ⟨bellU_conjTranspose_mul, bellU_mul_conjTranspose, fun x₁ z₁ x₂ z₂ => ?_,
    fun x₁ z₁ x₂ z₂ => ⟨_, _, _, _, _, bellU_conj x₁ z₁ x₂ z₂⟩⟩
  set c := zsign (dot (x₂ + z₁) z₂ + dot z₁ z₂)
  have h := bellU_conj (x₁ + z₂) z₁ z₂ (x₂ + z₁)
  rw [add_add_cancel', show z₁ + (x₂ + z₁) = x₂ by rw [add_comm x₂ z₁, ← add_assoc,
    add_self_eq_zero', zero_add]] at h
  refine ⟨c, x₁ + z₂, z₁, z₂, x₂ + z₁, ?_⟩
  have hc : c * c = 1 := zsign_mul_self _
  calc bellU ι * (pauli x₁ z₁ ⊗ₖ pauli x₂ z₂) * (bellU ι)ᴴ
      = c • (bellU ι * (c • (pauli x₁ z₁ ⊗ₖ pauli x₂ z₂)) * (bellU ι)ᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc, one_smul]
    _ = c • (bellU ι * ((bellU ι)ᴴ * (pauli (x₁ + z₂) z₁ ⊗ₖ pauli z₂ (x₂ + z₁)) * bellU ι) *
          (bellU ι)ᴴ) := by rw [h]
    _ = c • (pauli (x₁ + z₂) z₁ ⊗ₖ pauli z₂ (x₂ + z₁)) := by
        simp only [← Matrix.mul_assoc, bellU_mul_conjTranspose, Matrix.one_mul]
        rw [Matrix.mul_assoc, bellU_mul_conjTranspose, Matrix.mul_one]

/-! ### Permuting qubits -/

/-- The relabelling of a register along a permutation of its qubits. -/
abbrev qubitRelabel (π : ι ≃ ι) : (ι → Fin 2) ≃ (ι → Fin 2) :=
  Equiv.arrowCongr π (Equiv.refl (Fin 2))

/-- The unitary permuting qubits: `|q⟩ ↦ |q ∘ π⁻¹⟩`. -/
def qubitPerm (π : ι ≃ ι) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  (1 : Matrix (ι → Fin 2) (ι → Fin 2) ℂ).submatrix (qubitRelabel π).symm id

theorem qubitPerm_conj (π : ι ≃ ι) (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    qubitPerm π * M * (qubitPerm π)ᴴ = M.submatrix (qubitRelabel π).symm (qubitRelabel π).symm := by
  ext p p'
  simp [qubitPerm, Matrix.mul_apply, Matrix.one_apply]

theorem qubitPerm_conj' (π : ι ≃ ι) (M : Matrix (ι → Fin 2) (ι → Fin 2) ℂ) :
    (qubitPerm π)ᴴ * M * qubitPerm π = M.submatrix (qubitRelabel π) (qubitRelabel π) := by
  ext p p'
  have h : ∀ x : ι → Fin 2, ((qubitRelabel π).symm x = p') ↔ x = qubitRelabel π p' :=
    fun x => Equiv.symm_apply_eq _
  have h' : ∀ x : ι → Fin 2, ((qubitRelabel π).symm x = p) ↔ x = qubitRelabel π p :=
    fun x => Equiv.symm_apply_eq _
  have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 :=
    fun c _ => by split_ifs <;> simp
  simp only [qubitPerm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq, hs, ite_mul, one_mul, zero_mul, h, h', Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]

omit [DecidableEq ι] in
theorem pauli_submatrix_qubitRelabel (π : ι ≃ ι) (e : (ι → Fin 2) ≃ (ι → Fin 2))
    (he : e = qubitRelabel π ∨ e = (qubitRelabel π).symm) (X Z : ι → Fin 2) :
    (pauli X Z).submatrix e e = pauli (e.symm X) (e.symm Z) := by
  ext p p'
  simp only [Matrix.submatrix_apply, pauli_apply]
  have hadd : ∀ a b : ι → Fin 2, e (a + b) = e a + e b := by
    intro a b
    rcases he with rfl | rfl <;> rfl
  have hdot : ∀ a b : ι → Fin 2, dot (e a) (e b) = dot a b := by
    intro a b
    rcases he with rfl | rfl
    · exact Fintype.sum_equiv π.symm _ _ fun i => by simp
    · exact Fintype.sum_equiv π _ _ fun i => by simp
  have h1 : e p = e p' + X ↔ p = p' + e.symm X := by
    rw [← e.apply_symm_apply X, ← hadd, e.apply_eq_iff_eq, e.apply_symm_apply]
  have h2 : dot Z (e p') = dot (e.symm Z) p' := by
    have := hdot (e.symm Z) p'
    rwa [e.apply_symm_apply] at this
  simp only [h1, h2]

theorem isClifford_qubitPerm (π : ι ≃ ι) : IsClifford (qubitPerm π) := by
  refine ⟨?_, ?_, fun X Z => ⟨1, qubitRelabel π X, qubitRelabel π Z, ?_⟩,
    fun X Z => ⟨1, (qubitRelabel π).symm X, (qubitRelabel π).symm Z, ?_⟩⟩
  · have := qubitPerm_conj' π 1
    rwa [Matrix.mul_one, Matrix.submatrix_one_equiv] at this
  · have := qubitPerm_conj π 1
    rwa [Matrix.mul_one, Matrix.submatrix_one_equiv] at this
  · rw [qubitPerm_conj, pauli_submatrix_qubitRelabel π _ (Or.inr rfl), one_smul,
      Equiv.symm_symm]
  · rw [qubitPerm_conj', pauli_submatrix_qubitRelabel π _ (Or.inl rfl), one_smul]

end NLQC.Core