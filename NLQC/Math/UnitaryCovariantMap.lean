module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Unitarily covariant maps on matrices

A linear map `Φ` on `n × n` complex matrices that commutes with every unitary conjugation,
`Φ(U X U†) = U Φ(X) U†`, is a combination of the identity and the trace:
`Φ X = p X + r Tr(X) 𝟙` (`exists_eq_smul_add_trace_smul_one`, for `|n| ≥ 2`; this is Schur's lemma
for `U ↦ U ⊗ Ū`, proved here with three kinds of unitaries only).

Proof: conjugating the matrix units `|a⟩⟨b|` with the diagonal unitaries `diag(i at c, 1)` shows
that `Φ |a⟩⟨b| = p_{ab} |a⟩⟨b|` for `a ≠ b` and that `Φ |a⟩⟨a|` is diagonal
(`apply_single_apply_eq_zero`, `apply_single_self_apply_eq_zero`); permutation matrices make the
coefficients independent of the indices; the rotation by `π/4` in the plane of two basis vectors
gives `p = q - r` for `Φ |a⟩⟨a| = q |a⟩⟨a| + r (𝟙 - |a⟩⟨a|)`.
-/

namespace NLQC.Math

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Φ` commutes with every unitary conjugation. -/
def IsUnitarilyCovariant (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ U ∈ unitaryGroup n ℂ, ∀ X, Φ (U * X * Uᴴ) = U * Φ X * Uᴴ

/-- `diag(i at c, 1 elsewhere)`. -/
noncomputable def phaseAt (c : n) : Matrix n n ℂ :=
  diagonal fun z => if z = c then Complex.I else 1

theorem phaseAt_mem_unitaryGroup (c : n) : phaseAt c ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, phaseAt, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext z
  by_cases h : z = c <;> simp [h]

theorem phaseAt_conj_apply (c : n) (M : Matrix n n ℂ) (x y : n) :
    (phaseAt c * M * (phaseAt c)ᴴ) x y =
      (if x = c then Complex.I else 1) * star (if y = c then Complex.I else 1) * M x y := by
  simp only [phaseAt, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
  ring

/-- The permutation matrix `|σ y⟩⟨y|`. -/
def permMat (σ : Equiv.Perm n) : Matrix n n ℂ := Matrix.of fun x y => if σ.symm x = y then 1 else 0

theorem permMat_conj_apply (σ : Equiv.Perm n) (M : Matrix n n ℂ) (x y : n) :
    (permMat σ * M * (permMat σ)ᴴ) x y = M (σ.symm x) (σ.symm y) := by
  simp only [permMat, Matrix.mul_apply, conjTranspose_apply, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, apply_ite (star : ℂ → ℂ), star_one, star_zero,
    mul_ite, mul_one, mul_zero]

theorem permMat_mem_unitaryGroup (σ : Equiv.Perm n) : permMat σ ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext x y
  have h := permMat_conj_apply σ 1 x y
  rw [Matrix.mul_one] at h
  rw [h]
  simp [Matrix.one_apply, (Equiv.injective σ.symm).eq_iff]

theorem permMat_conj_single (σ : Equiv.Perm n) (a b : n) :
    permMat σ * single a b (1 : ℂ) * (permMat σ)ᴴ = single (σ a) (σ b) 1 := by
  ext x y
  rw [permMat_conj_apply]
  simp only [single_apply, Equiv.eq_symm_apply]

section Covariant

variable {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsUnitarilyCovariant Φ)
include hΦ

/-- Diagonal phases: `Φ |a⟩⟨b|` has entries only where the phases of `|a⟩⟨b|` match. -/
theorem apply_single_phase (a b c x y : n) :
    (if a = c then Complex.I else 1) * star (if b = c then Complex.I else 1) *
        Φ (single a b 1) x y =
      (if x = c then Complex.I else 1) * star (if y = c then Complex.I else 1) *
        Φ (single a b 1) x y := by
  have hX : phaseAt c * single a b (1 : ℂ) * (phaseAt c)ᴴ =
      ((if a = c then Complex.I else 1) * star (if b = c then Complex.I else 1)) •
        single a b 1 := by
    ext x' y'
    rw [phaseAt_conj_apply, Matrix.smul_apply, smul_eq_mul, single_apply]
    by_cases hx : a = x' <;> by_cases hy : b = y' <;> simp [hx, hy]
  have h := hΦ _ (phaseAt_mem_unitaryGroup c) (single a b 1)
  rw [hX, map_smul] at h
  have h2 := congrFun (congrFun h x) y
  rw [Matrix.smul_apply, smul_eq_mul, phaseAt_conj_apply] at h2
  exact h2

/-- Off-diagonal units are eigenvectors: `(Φ |a⟩⟨b|)_{xy} = 0` unless `(x, y) = (a, b)`. -/
theorem apply_single_apply_eq_zero {a b : n} (hab : a ≠ b) {x y : n} (hxy : ¬(x = a ∧ y = b)) :
    Φ (single a b 1) x y = 0 := by
  by_contra h0
  have e1 := mul_right_cancel₀ h0 (apply_single_phase hΦ a b a x y)
  have e2 := mul_right_cancel₀ h0 (apply_single_phase hΦ a b b x y)
  have hI1 : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  have hIn : Complex.I ≠ -Complex.I := fun h => by
    have := congrArg Complex.im h; norm_num at this
  have hn1 : -Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  have hstar : star Complex.I = -Complex.I := by simp
  have hba : ¬b = a := fun h => hab h.symm
  by_cases hx : x = a
  · by_cases hya : y = a
    · simp only [hx, hya, hba, ↓reduceIte, hstar, star_one, mul_one, Complex.I_mul_I,
        mul_neg] at e1
      exact hI1 (by simpa using e1)
    · have hyb : ¬y = b := fun h => hxy ⟨hx, h⟩
      have hxb : ¬x = b := fun h => hab (hx.symm.trans h)
      simp only [hab, hxb, hyb, ↓reduceIte, hstar, one_mul, star_one] at e2
      exact hn1 e2
  · by_cases hya : y = a
    · simp only [hx, hya, hba, ↓reduceIte, hstar, star_one, mul_one, one_mul] at e1
      exact hIn e1
    · simp only [hx, hya, hba, ↓reduceIte, star_one, mul_one] at e1
      exact hI1 e1

/-- Diagonal units go to diagonal matrices. -/
theorem apply_single_self_apply_eq_zero (a : n) {x y : n} (hxy : x ≠ y) :
    Φ (single a a 1) x y = 0 := by
  by_contra h0
  have e := mul_right_cancel₀ h0 (apply_single_phase hΦ a a x x y)
  have hI1 : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
  have hstar : star Complex.I = -Complex.I := by simp
  have hyx : ¬y = x := fun h => hxy h.symm
  by_cases hax : a = x
  · simp only [hax, hyx, ↓reduceIte, hstar, star_one, mul_one, Complex.I_mul_I, mul_neg] at e
    exact hI1 (by simpa using e.symm)
  · simp only [hax, hyx, ↓reduceIte, star_one, mul_one] at e
    exact hI1 e.symm

/-- Permutations: `(Φ |σa⟩⟨σb|)_{σx,σy} = (Φ |a⟩⟨b|)_{xy}`. -/
theorem apply_single_perm (σ : Equiv.Perm n) (a b x y : n) :
    Φ (single (σ a) (σ b) 1) (σ x) (σ y) = Φ (single a b 1) x y := by
  have h := hΦ _ (permMat_mem_unitaryGroup σ) (single a b 1)
  rw [permMat_conj_single] at h
  rw [h, permMat_conj_apply]
  simp

/-- The off-diagonal eigenvalue does not depend on the pair. -/
theorem apply_single_offDiag_eq {a b a' b' : n} (hab : a ≠ b) (hab' : a' ≠ b') :
    Φ (single a b 1) a b = Φ (single a' b' 1) a' b' := by
  set σ₁ := Equiv.swap a a'
  set σ₂ := Equiv.swap (σ₁ b) b'
  have h1 : σ₁ a = a' := Equiv.swap_apply_left a a'
  have hb1 : σ₁ b ≠ a' := by rw [← h1]; exact fun h => hab (σ₁.injective h).symm
  have h2 : σ₂ a' = a' := Equiv.swap_apply_of_ne_of_ne (Ne.symm hb1) hab'
  have h3 : σ₂ (σ₁ b) = b' := Equiv.swap_apply_left _ _
  have := apply_single_perm hΦ (σ₁.trans σ₂) a b a b
  simp only [Equiv.trans_apply, h1, h2, h3] at this
  exact this.symm

/-- The diagonal values do not depend on the indices. -/
theorem apply_single_diag_eq (a a' : n) :
    Φ (single a a 1) a a = Φ (single a' a' 1) a' a' := by
  have := apply_single_perm hΦ (Equiv.swap a a') a a a a
  simp only [Equiv.swap_apply_left] at this
  exact this.symm

theorem apply_single_diag_off_eq {a x a' x' : n} (hax : a ≠ x) (hax' : a' ≠ x') :
    Φ (single a a 1) x x = Φ (single a' a' 1) x' x' := by
  set σ₁ := Equiv.swap a a'
  set σ₂ := Equiv.swap (σ₁ x) x'
  have h1 : σ₁ a = a' := Equiv.swap_apply_left a a'
  have hb1 : σ₁ x ≠ a' := by rw [← h1]; exact fun h => hax (σ₁.injective h).symm
  have h2 : σ₂ a' = a' := Equiv.swap_apply_of_ne_of_ne (Ne.symm hb1) hax'
  have h3 : σ₂ (σ₁ x) = x' := Equiv.swap_apply_left _ _
  have := apply_single_perm hΦ (σ₁.trans σ₂) a a x x
  simp only [Equiv.trans_apply, h1, h2, h3] at this
  exact this.symm

/-- Any unitary `W` relates the three coefficients through `Φ(W|a⟩⟨a|W†)_{ab}`. -/
theorem apply_single_unitary_relation {a b : n} (hab : a ≠ b) {W : Matrix n n ℂ}
    (hW : W ∈ unitaryGroup n ℂ) (hWa : ∀ z, z ≠ a → z ≠ b → W a z = 0) :
    W a a * star (W b a) * Φ (single a b 1) a b =
      W a a * star (W b a) * Φ (single a a 1) a a +
        W a b * star (W b b) * Φ (single a a 1) b b := by
  have h := congrFun (congrFun (hΦ W hW (single a a 1)) a) b
  -- left side: expand `W |a⟩⟨a| W†` in matrix units
  have hL : W * single a a (1 : ℂ) * Wᴴ = ∑ x, ∑ y, (W x a * star (W y a)) • single x y 1 := by
    ext x' y'
    simp only [Matrix.mul_apply, single_apply, conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [hL, map_sum, Matrix.sum_apply] at h
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have hzero : ∀ x y, ¬(x = a ∧ y = b) → (W x a * star (W y a)) * Φ (single x y 1) a b = 0 := by
    intro x y hxy
    by_cases hxy' : x = y
    · rw [hxy', apply_single_self_apply_eq_zero hΦ y hab, mul_zero]
    · rw [apply_single_apply_eq_zero hΦ hxy' (fun h => hxy ⟨h.1.symm, h.2.symm⟩), mul_zero]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at h
  · rw [h]
    simp only [Matrix.mul_apply, conjTranspose_apply]
    have hdiag : ∀ j, ∑ z, W a z * Φ (single a a 1) z j = W a j * Φ (single a a 1) j j :=
      fun j => by
        rw [Finset.sum_eq_single j]
        · intro z _ hz
          rw [apply_single_self_apply_eq_zero hΦ a hz, mul_zero]
        · simp
    simp only [hdiag]
    rw [Fintype.sum_eq_add a b hab]
    · ring
    · rintro z ⟨hza, hzb⟩
      rw [hWa z hza hzb, zero_mul, zero_mul]
  · intro y _ hy; exact hzero a y (fun h => hy h.2)
  · simp
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => hzero x y (fun h => hx h.1)
  · simp

end Covariant

/-- The Householder reflection `𝟙 - 2|v⟩⟨v|` for `v = (3|a⟩ + 4|b⟩)/5`. -/
noncomputable def householder (a b : n) : Matrix n n ℂ :=
  1 - (2 : ℂ) • vecMulVec (fun z => if z = a then (3 / 5 : ℂ) else if z = b then 4 / 5 else 0)
    (star fun z => if z = a then (3 / 5 : ℂ) else if z = b then 4 / 5 else 0)

theorem householder_mem_unitaryGroup {a b : n} (hab : a ≠ b) :
    householder a b ∈ unitaryGroup n ℂ := by
  set v : n → ℂ := fun z => if z = a then (3 / 5 : ℂ) else if z = b then 4 / 5 else 0
  have hv : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply, v]
    rw [Fintype.sum_eq_add a b hab]
    · simp [Ne.symm hab]; norm_num
    · rintro z ⟨hza, hzb⟩; simp [hza, hzb]
  have hH : (householder a b)ᴴ = householder a b := by
    simp [householder, conjTranspose_vecMulVec]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hH]
  change (1 - (2 : ℂ) • vecMulVec v (star v)) * (1 - (2 : ℂ) • vecMulVec v (star v)) = 1
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hv, one_smul,
    smul_smul]
  module

omit [Fintype n] in
theorem householder_apply_a_a (a b : n) : householder a b a a = 7 / 25 := by
  simp [householder, vecMulVec_apply]; norm_num

omit [Fintype n] in
theorem householder_apply_b_a {a b : n} (hab : a ≠ b) : householder a b b a = -24 / 25 := by
  simp [householder, vecMulVec_apply, Ne.symm hab]; norm_num

omit [Fintype n] in
theorem householder_apply_a_b {a b : n} (hab : a ≠ b) : householder a b a b = -24 / 25 := by
  simp [householder, vecMulVec_apply, hab, Ne.symm hab]; norm_num

omit [Fintype n] in
theorem householder_apply_b_b {a b : n} (hab : a ≠ b) : householder a b b b = -7 / 25 := by
  simp [householder, vecMulVec_apply, Ne.symm hab]; norm_num

omit [Fintype n] in
theorem householder_apply_a_of_ne {a b z : n} (hza : z ≠ a) (hzb : z ≠ b) :
    householder a b a z = 0 := by
  simp [householder, vecMulVec_apply, hza, hzb, Ne.symm hza]

section Structure

variable {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : IsUnitarilyCovariant Φ)
include hΦ

/-- `p = q - r`: the off-diagonal eigenvalue is the difference of the diagonal values. -/
theorem apply_single_offDiag_eq_sub {a b : n} (hab : a ≠ b) :
    Φ (single a b 1) a b = Φ (single a a 1) a a - Φ (single a a 1) b b := by
  have h := apply_single_unitary_relation hΦ hab (householder_mem_unitaryGroup hab)
    (fun z hza hzb => householder_apply_a_of_ne hza hzb)
  rw [householder_apply_a_a, householder_apply_b_a hab, householder_apply_a_b hab,
    householder_apply_b_b hab] at h
  have h' : (-(168 / 625) : ℂ) * Φ (single a b 1) a b =
      -(168 / 625) * (Φ (single a a 1) a a - Φ (single a a 1) b b) := by
    have e1 : (7 / 25 : ℂ) * star (-24 / 25 : ℂ) = -(168 / 625) := by
      rw [show star (-24 / 25 : ℂ) = -24 / 25 by simp]; norm_num
    have e2 : (-24 / 25 : ℂ) * star (-7 / 25 : ℂ) = 168 / 625 := by
      rw [show star (-7 / 25 : ℂ) = -7 / 25 by simp]; norm_num
    rw [e1, e2] at h
    rw [h]; ring
  exact mul_left_cancel₀ (by norm_num) h'

/-- **Unitarily covariant maps are `p · id + r · Tr(·) 𝟙`** (for `|n| ≥ 2`). -/
theorem exists_eq_smul_add_trace_smul_one {a₀ b₀ : n} (h₀ : a₀ ≠ b₀) :
    ∃ p r : ℂ, ∀ X, Φ X = p • X + (r * trace X) • (1 : Matrix n n ℂ) := by
  refine ⟨Φ (single a₀ b₀ 1) a₀ b₀, Φ (single a₀ a₀ 1) b₀ b₀, fun X => ?_⟩
  set p := Φ (single a₀ b₀ 1) a₀ b₀
  set r := Φ (single a₀ a₀ 1) b₀ b₀
  have hunit : ∀ a b x y, Φ (single a b 1) x y =
      (if x = a ∧ y = b then p else 0) + (if a = b ∧ x = y then r else 0) := by
    intro a b x y
    by_cases hab : a = b
    · subst hab
      by_cases hxy : x = y
      · subst hxy
        by_cases hxa : x = a
        · subst hxa
          have hq := apply_single_diag_eq hΦ x a₀
          have hpq := apply_single_offDiag_eq_sub hΦ h₀
          simp only [and_self, ↓reduceIte]
          rw [hq, show p = _ from hpq]; ring
        · have := apply_single_diag_off_eq hΦ (Ne.symm hxa) h₀
          simp [hxa, this, r]
      · rw [apply_single_self_apply_eq_zero hΦ a hxy]
        simp only [hxy, and_false, ↓reduceIte, add_zero]
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hxy
        · rfl
    · by_cases hxy : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := hxy
        rw [apply_single_offDiag_eq hΦ hab h₀]
        simp [hab, p]
      · rw [apply_single_apply_eq_zero hΦ hab hxy]
        simp [hxy, hab]
  ext x y
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply]
  have hs : ∀ a b, Φ (single a b (X a b)) x y = X a b * Φ (single a b 1) x y := fun a b => by
    rw [show single a b (X a b) = X a b • single a b (1 : ℂ) by simp, map_smul]
    rfl
  simp only [hs, hunit, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, trace,
    diag, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ite_and]
  have e : (∑ x₁, ∑ x₂, if x = x₁ then if y = x₂ then X x₁ x₂ * p else 0 else 0) =
      X x y * p := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [e]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs with h
  · rw [Finset.mul_sum, mul_one]; simp only [mul_comm]
  · simp [mul_comm]

end Structure

end NLQC.Math
