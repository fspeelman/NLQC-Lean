module

public import NLQC.Core.Protocols.DiagonalProtocol

@[expose] public section

/-!
# The finite-Abelian controlled-representation protocol

Let `G` be a finite Abelian group with a complete orthogonal family of unitary
characters, `ρ` a unitary representation of `G` on Bob's space, `(Pᵢ)` a
projective resolution on Alice's space, and `gᵢ ∈ G`. With the maximally
entangled resource on `G × G`, Alice applies `∑ Pᵢ ⊗ shift(-gᵢ)` and measures
her resource label `ℓ`; Bob applies `∑ ρ(h) ⊗ |h⟩⟨h|` and measures his
resource in the character basis, obtaining `χ`. The branch is
`(χ̄(ℓ)/|G|) [(∑ χ̄(gᵢ) Pᵢ) ⊗ ρ(ℓ)] V` with `V = ∑ Pᵢ ⊗ ρ(gᵢ)`
(`branch_eq`). Inverting the local byproduct after the exchange implements
`V` exactly with Schmidt rank `|G|` (`hasExactLOSCC_controlledRep`).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

/-- A complete orthogonal family of unitary characters of a finite group. -/
structure CharacterTable (G K : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype K] where
  χ : K → G → ℂ
  map_add : ∀ k g h, χ k (g + h) = χ k g * χ k h
  norm_eq_one : ∀ k g, ‖χ k g‖ = 1
  orthogonal : ∀ g h, ∑ k, χ k g * star (χ k h) = if g = h then (Fintype.card G : ℂ) else 0

/-- A unitary representation of an additive group on matrices. -/
structure UnitaryRep (G ι : Type*) [AddCommGroup G] [Fintype ι] [DecidableEq ι] where
  ρ : G → Matrix ι ι ℂ
  map_add : ∀ g h, ρ (g + h) = ρ g * ρ h
  mem : ∀ g, ρ g ∈ unitaryGroup ι ℂ

section Shift

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The permutation matrix `|h + c⟩⟨h|`. -/
def shiftMatrix (c : G) : Matrix G G ℂ := Matrix.of fun h' h => if h' = h + c then 1 else 0

theorem shiftMatrix_conjTranspose_mul_self (c : G) :
    (shiftMatrix c)ᴴ * shiftMatrix c = 1 := by
  ext h h'
  simp only [Matrix.mul_apply, conjTranspose_apply, shiftMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : h = h'
  · subst h1
    simp
  · simp only [h1, ite_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases ha : x = h + c
    · have hb : x ≠ h' + c := fun hb => h1 (add_right_cancel (ha.symm.trans hb))
      simp [ha, h1]
    · simp [ha]

end Shift

theorem sum_conjTranspose_rowSlice' {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (W : Matrix (n × m) p ℂ) :
    ∑ i, (W.submatrix (fun a => (a, i)) id)ᴴ * W.submatrix (fun a => (a, i)) id = Wᴴ * W := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

section Protocol

variable {ι ιA ιB G K : Type*} [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA]
variable [Fintype ιB] [DecidableEq ιB]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K]

/-- `1/√|G|`. -/
noncomputable def invSqrtCard (G : Type*) [Fintype G] : ℝ := (√(Fintype.card G : ℝ))⁻¹

omit [AddCommGroup G] [DecidableEq G] in
theorem invSqrtCard_sq [Nonempty G] : invSqrtCard G ^ 2 * Fintype.card G = 1 := by
  have h : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [invSqrtCard, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- The maximally entangled resource `|G|^{-1/2} ∑ |h⟩|h⟩`. -/
noncomputable def maxEntangled (G : Type*) [Fintype G] [DecidableEq G] : G × G → ℂ :=
  fun q => if q.1 = q.2 then (invSqrtCard G : ℂ) else 0

omit [AddCommGroup G] in
theorem isUnitVector_maxEntangled [Nonempty G] : IsUnitVector (maxEntangled G) := by
  unfold IsUnitVector
  rw [Fintype.sum_prod_type]
  simp only [maxEntangled, apply_ite Complex.normSq, Complex.normSq_ofReal, map_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← sq, mul_comm, invSqrtCard_sq]

variable (P : ProjectiveResolution ι ιA) (g : ι → G) (R : UnitaryRep G ιB)
variable (X : CharacterTable G K)

/-- Alice's controlled shift `∑ Pᵢ ⊗ shift(-gᵢ)`. -/
def controlledShift : Matrix (ιA × G) (ιA × G) ℂ := ∑ i, P.proj i ⊗ₖ shiftMatrix (-g i)

theorem controlledShift_conjTranspose_mul_self :
    (controlledShift P g)ᴴ * controlledShift P g = 1 := by
  rw [controlledShift, conjTranspose_sum, Matrix.sum_mul]
  have h : ∀ i, (P.proj i ⊗ₖ shiftMatrix (-g i))ᴴ * ∑ j, P.proj j ⊗ₖ shiftMatrix (-g j) =
      P.proj i ⊗ₖ (1 : Matrix G G ℂ) := by
    intro i
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj, shiftMatrix_conjTranspose_mul_self]
      simp
    · intro j _ hj
      rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj]
      simp [Ne.symm hj]
    · simp
  simp only [h]
  rw [← sum_kronecker, P.sum_proj, one_kronecker_one]

/-- The Fourier matrix `F_{kh} = χ̄_k(h)/√|G|`. -/
noncomputable def fourier : Matrix K G ℂ :=
  Matrix.of fun k h => star (X.χ k h) * (invSqrtCard G : ℂ)

theorem fourier_conjTranspose_mul_self : (fourier X)ᴴ * fourier X = 1 := by
  ext h h'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k, (fourier X)ᴴ h k * fourier X k h' =
      (X.χ k h * star (X.χ k h')) * ((invSqrtCard G ^ 2 : ℝ) : ℂ) := fun k => by
    simp only [fourier, conjTranspose_apply, Matrix.of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_mul, X.orthogonal h h']
  split_ifs
  · rw [mul_comm]
    exact_mod_cast invSqrtCard_sq
  · simp

/-- Bob's controlled representation `∑ ρ(h) ⊗ |h⟩⟨h|`. -/
def controlledRep : Matrix (ιB × G) (ιB × G) ℂ := ∑ h, R.ρ h ⊗ₖ single h h (1 : ℂ)

theorem controlledRep_conjTranspose_mul_self :
    (controlledRep R)ᴴ * controlledRep R = 1 := by
  rw [controlledRep, conjTranspose_sum, Matrix.sum_mul]
  have h : ∀ h, (R.ρ h ⊗ₖ single h h (1 : ℂ))ᴴ * ∑ h', R.ρ h' ⊗ₖ single h' h' (1 : ℂ) =
      (1 : Matrix ιB ιB ℂ) ⊗ₖ single h h (1 : ℂ) := by
    intro h
    rw [Matrix.mul_sum, Finset.sum_eq_single h]
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_single, star_one,
        single_mul_single_same, one_mul]
      have := R.mem h
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at this
      rw [this]
    · intro h' _ hh'
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_single]
      simp [Ne.symm hh']
    · simp
  simp only [h]
  rw [← kronecker_sum, sum_single_one, one_kronecker_one]

/-- Bob's instrument before slicing: controlled representation, then the
Fourier transform of the resource register. -/
noncomputable def bobUnitary : Matrix (ιB × K) (ιB × G) ℂ :=
  ((1 : Matrix ιB ιB ℂ) ⊗ₖ fourier X) * controlledRep R

theorem bobUnitary_conjTranspose_mul_self : (bobUnitary R X)ᴴ * bobUnitary R X = 1 := by
  rw [bobUnitary, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (1 ⊗ₖ _),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    fourier_conjTranspose_mul_self, one_kronecker_one, Matrix.one_mul,
    controlledRep_conjTranspose_mul_self]

/-- The finite-group shared measurement: Alice measures her shifted label `ℓ`,
Bob measures a character `k`. -/
noncomputable def groupMeasurement : SharedMeasurement ιA ιB G G G K where
  resource := maxEntangled G
  resource_unit := isUnitVector_maxEntangled
  krausA ℓ := (controlledShift P g).submatrix (fun a => (a, ℓ)) id
  krausB k := (bobUnitary R X).submatrix (fun b => (b, k)) id
  normalizedA := by
    rw [sum_conjTranspose_rowSlice']
    exact controlledShift_conjTranspose_mul_self P g
  normalizedB := by
    rw [sum_conjTranspose_rowSlice']
    exact bobUnitary_conjTranspose_mul_self R X

omit [Fintype G] in
theorem sliceA (ℓ h : G) :
    ((controlledShift P g).submatrix (fun a => (a, ℓ)) id).submatrix id (fun a => (a, h)) =
      ∑ i, (if ℓ = h + -g i then (1 : ℂ) else 0) • P.proj i := by
  rw [submatrix_submatrix, controlledShift, submatrix_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_id, Function.id_comp, kronecker_submatrix_snd]
  rfl

theorem sliceB (k : K) (h' : G) :
    ((bobUnitary R X).submatrix (fun b => (b, k)) id).submatrix id (fun b => (b, h')) =
      fourier X k h' • R.ρ h' := by
  rw [submatrix_submatrix, bobUnitary, controlledRep, Matrix.mul_sum, submatrix_sum]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Function.comp_id, Function.id_comp,
    kronecker_submatrix_snd]
  rw [Finset.sum_eq_single h']
  · rw [mul_single_apply_same, mul_one]
  · intro h _ hh
    simp [Ne.symm hh]
  · simp

theorem ProjectiveResolution.spectral_mul_proj {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (P : ProjectiveResolution ι α) (a : ι → ℂ) (i : ι) :
    P.spectral a * P.proj i = a i • P.proj i := by
  rw [P.proj_eq_spectral i, P.spectral_mul, P.smul_spectral]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- The controlled target `V = ∑ Pᵢ ⊗ ρ(gᵢ)`. -/
def controlledTarget : Matrix (ιA × ιB) (ιA × ιB) ℂ := ∑ i, P.proj i ⊗ₖ R.ρ (g i)

omit [Fintype G] [DecidableEq G] in
theorem controlledTarget_mem_unitaryGroup :
    controlledTarget P g R ∈ unitaryGroup (ιA × ιB) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, controlledTarget, conjTranspose_sum,
    Matrix.sum_mul]
  have h : ∀ i, (P.proj i ⊗ₖ R.ρ (g i))ᴴ * ∑ j, P.proj j ⊗ₖ R.ρ (g j) =
      P.proj i ⊗ₖ (1 : Matrix ιB ιB ℂ) := by
    intro i
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · have := R.mem (g i)
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at this
      rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj, this]
      simp
    · intro j _ hj
      rw [conjTranspose_kronecker, (P.isHermitian_proj i).eq, ← mul_kronecker_mul,
        P.proj_mul_proj]
      simp [Ne.symm hj]
    · simp
  simp only [h]
  rw [← sum_kronecker, P.sum_proj, one_kronecker_one]

theorem branch_groupMeasurement (ℓ : G) (k : K) :
    (groupMeasurement P g R X).branch ℓ k =
      ∑ i, ((invSqrtCard G : ℂ) * fourier X k (ℓ + g i)) • (P.proj i ⊗ₖ R.ρ (ℓ + g i)) := by
  rw [SharedMeasurement.branch, kronecker_mul_insertResource]
  simp only [groupMeasurement, sliceA, sliceB, maxEntangled, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [sum_kronecker, kronecker_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (ℓ + g i)]
  · simp only [add_neg_cancel_right, ite_true, one_smul]
  · intro h _ hh
    have : ℓ ≠ h + -g i := fun h' => hh (by rw [h', neg_add_cancel_right])
    simp [this]
  · simp

/-- The branch is `(χ̄(ℓ)/|G|) [(∑ χ̄(gᵢ) Pᵢ) ⊗ ρ(ℓ)] V`. -/
noncomputable def groupByproductForm :
    ByproductForm (groupMeasurement P g R X) (controlledTarget P g R) where
  coeff ℓ k := star (X.χ k ℓ) * (invSqrtCard G : ℂ) ^ 2
  byproductA _ k := P.spectral fun i => star (X.χ k (g i))
  byproductB ℓ _ := R.ρ ℓ
  byproductA_mem _ k := P.spectral_mem_unitaryGroup fun i => by
    rw [norm_star, X.norm_eq_one]
  byproductB_mem ℓ _ := R.mem ℓ
  branch_eq ℓ k := by
    rw [branch_groupMeasurement, controlledTarget, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, ProjectiveResolution.spectral_mul_proj, ← R.map_add,
      smul_kronecker, smul_smul]
    congr 1
    simp only [fourier, Matrix.of_apply, X.map_add, star_mul']
    ring

/-- **Exact finite-group protocol.** The corrected protocol implements
`V = ∑ Pᵢ ⊗ ρ(gᵢ)` exactly, using a maximally entangled resource of Schmidt
rank at most `|G|`. -/
theorem operationalChannel_groupProtocol :
    (groupByproductForm P g R X).protocol.operationalChannel = adConj (controlledTarget P g R) :=
  (groupByproductForm P g R X).operationalChannel_protocol (controlledTarget_mem_unitaryGroup P g R)

theorem hasQuantumFootprint_groupProtocol :
    (groupByproductForm P g R X).protocol.HasQuantumFootprint (Fintype.card G) := by
  rw [ByproductForm.hasQuantumFootprint_protocol]
  exact schmidtRank_le_card_left _

end Protocol

end NLQC.Core
