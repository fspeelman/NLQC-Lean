module

public import NLQC.Math.UnitaryFreedom
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Two reflections in a plane and the square identity
-/

namespace NLQC.Math

open Matrix Complex
open scoped Kronecker

namespace FourRegister

variable {H₁ H₂ H₃ H₄ : Type*} [Fintype H₁] [Fintype H₂] [Fintype H₃] [Fintype H₄]
  [DecidableEq H₁] [DecidableEq H₂] [DecidableEq H₃] [DecidableEq H₄]

/-- The regrouping `(12)(34) → (13)(24)`. -/
abbrev regroup1324 (H₁ H₂ H₃ H₄ : Type*) : (H₁ × H₂) × (H₃ × H₄) ≃ (H₁ × H₃) × (H₂ × H₄) :=
  Equiv.prodProdProdComm H₁ H₂ H₃ H₄

/-- `A` acting on registers `1, 2`. -/
def on12 (H₃ H₄ : Type*) [Fintype H₃] [Fintype H₄] [DecidableEq H₃] [DecidableEq H₄]
    (A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    Matrix ((H₁ × H₂) × (H₃ × H₄)) ((H₁ × H₂) × (H₃ × H₄)) ℂ :=
  A ⊗ₖ (1 : Matrix (H₃ × H₄) (H₃ × H₄) ℂ)

/-- `B` acting on registers `3, 4`. -/
def on34 (H₁ H₂ : Type*) [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂]
    (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) :
    Matrix ((H₁ × H₂) × (H₃ × H₄)) ((H₁ × H₂) × (H₃ × H₄)) ℂ :=
  (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) ⊗ₖ B

/-- `u` acting on registers `1, 3`. -/
def on13 (H₂ H₄ : Type*) [Fintype H₂] [Fintype H₄] [DecidableEq H₂] [DecidableEq H₄]
    (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) :
    Matrix ((H₁ × H₂) × (H₃ × H₄)) ((H₁ × H₂) × (H₃ × H₄)) ℂ :=
  (u ⊗ₖ (1 : Matrix (H₂ × H₄) (H₂ × H₄) ℂ)).submatrix (regroup1324 H₁ H₂ H₃ H₄)
    (regroup1324 H₁ H₂ H₃ H₄)

/-- `v` acting on registers `2, 4`. -/
def on24 (H₁ H₃ : Type*) [Fintype H₁] [Fintype H₃] [DecidableEq H₁] [DecidableEq H₃]
    (v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) :
    Matrix ((H₁ × H₂) × (H₃ × H₄)) ((H₁ × H₂) × (H₃ × H₄)) ℂ :=
  ((1 : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) ⊗ₖ v).submatrix (regroup1324 H₁ H₂ H₃ H₄)
    (regroup1324 H₁ H₂ H₃ H₄)

variable (H₁ H₂ H₃ H₄)

omit [DecidableEq H₁] [DecidableEq H₂] in
theorem on12_mul (A A' : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    on12 H₃ H₄ (A * A') = on12 H₃ H₄ A * on12 H₃ H₄ A' := by
  rw [on12, on12, on12, ← mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq H₃] [DecidableEq H₄] in
theorem on34_mul (B B' : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) :
    on34 H₁ H₂ (B * B') = on34 H₁ H₂ B * on34 H₁ H₂ B' := by
  rw [on34, on34, on34, ← mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq H₁] [DecidableEq H₃] in
theorem on13_mul (u u' : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) :
    on13 H₂ H₄ (u * u') = on13 H₂ H₄ u * on13 H₂ H₄ u' := by
  rw [on13, on13, on13, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq H₂] [DecidableEq H₄] in
theorem on24_mul (v v' : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) :
    on24 H₁ H₃ (v * v') = on24 H₁ H₃ v * on24 H₁ H₃ v' := by
  rw [on24, on24, on24, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

omit [Fintype H₁] [Fintype H₂] in
theorem on12_one : on12 H₃ H₄ (1 : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) = 1 := by
  rw [on12, one_kronecker_one]

omit [Fintype H₃] [Fintype H₄] in
theorem on34_one : on34 H₁ H₂ (1 : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) = 1 := by
  rw [on34, one_kronecker_one]

omit [Fintype H₁] [Fintype H₃] in
theorem on13_one : on13 H₂ H₄ (1 : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) = 1 := by
  rw [on13, one_kronecker_one, submatrix_one_equiv]

omit [Fintype H₂] [Fintype H₄] in
theorem on24_one : on24 H₁ H₃ (1 : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) = 1 := by
  rw [on24, one_kronecker_one, submatrix_one_equiv]

omit [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂] in
theorem on12_conjTranspose (A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    (on12 H₃ H₄ A)ᴴ = on12 H₃ H₄ Aᴴ := by
  rw [on12, on12, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype H₃] [Fintype H₄] [DecidableEq H₃] [DecidableEq H₄] in
theorem on34_conjTranspose (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) :
    (on34 H₁ H₂ B)ᴴ = on34 H₁ H₂ Bᴴ := by
  rw [on34, on34, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype H₁] [Fintype H₃] [DecidableEq H₁] [DecidableEq H₃] in
theorem on13_conjTranspose (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) :
    (on13 H₂ H₄ u)ᴴ = on13 H₂ H₄ uᴴ := by
  rw [on13, on13, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype H₂] [Fintype H₄] [DecidableEq H₂] [DecidableEq H₄] in
theorem on24_conjTranspose (v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) :
    (on24 H₁ H₃ v)ᴴ = on24 H₁ H₃ vᴴ := by
  rw [on24, on24, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

/-- Operators on `13` and on `24` commute. -/
theorem on13_mul_on24_comm (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ)
    (v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) :
    on13 H₂ H₄ u * on24 H₁ H₃ v = on24 H₁ H₃ v * on13 H₂ H₄ u := by
  rw [on13, on24, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- Operators on `12` and on `34` commute. -/
theorem on12_mul_on34_comm (A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ)
    (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) :
    on12 H₃ H₄ A * on34 H₁ H₂ B = on34 H₁ H₂ B * on12 H₃ H₄ A := by
  rw [on12, on34, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

variable {H₁ H₂ H₃ H₄}

omit [DecidableEq H₁] [DecidableEq H₂] in
theorem on12_mulVec_apply (A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) (y : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (i : (H₁ × H₂) × (H₃ × H₄)) :
    (on12 H₃ H₄ A *ᵥ y) i = ∑ j : H₁ × H₂, A i.1 j * y (j, i.2) := by
  simp only [on12, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq H₃] [DecidableEq H₄] in
theorem on34_mulVec_apply (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) (y : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (i : (H₁ × H₂) × (H₃ × H₄)) :
    (on34 H₁ H₂ B *ᵥ y) i = ∑ j : H₃ × H₄, B i.2 j * y (i.1, j) := by
  simp only [on34, mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1 (fun j _ hj => by
    simp [kroneckerMap_apply, Ne.symm hj]) (by simp)]
  simp [kroneckerMap_apply]

omit [DecidableEq H₁] [DecidableEq H₃] in
theorem on13_mulVec_apply (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) (y : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (a : H₁) (b : H₂) (c : H₃) (d : H₄) :
    (on13 H₂ H₄ u *ᵥ y) ((a, b), (c, d)) =
      ∑ j : H₁ × H₃, u (a, c) j * y ((j.1, b), (j.2, d)) := by
  simp only [on13, mulVec, dotProduct, submatrix_apply]
  rw [← Equiv.sum_comp (regroup1324 H₁ H₂ H₃ H₄).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (b, d) (fun k _ hk => by
    simp [kroneckerMap_apply, Ne.symm hk]) (by simp)]
  simp [kroneckerMap_apply]

omit [DecidableEq H₂] [DecidableEq H₄] in
theorem on24_mulVec_apply (v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) (y : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (a : H₁) (b : H₂) (c : H₃) (d : H₄) :
    (on24 H₁ H₃ v *ᵥ y) ((a, b), (c, d)) =
      ∑ j : H₂ × H₄, v (b, d) j * y ((a, j.1), (c, j.2)) := by
  simp only [on24, mulVec, dotProduct, submatrix_apply]
  rw [← Equiv.sum_comp (regroup1324 H₁ H₂ H₃ H₄).symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (a, c) (fun k _ hk => by
      simp [kroneckerMap_apply, Ne.symm hk]) (by simp)]
  simp [kroneckerMap_apply]

variable (H₁ H₂ H₃ H₄) in
omit [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂] in
theorem on12_sub (A A' : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    on12 H₃ H₄ (A - A') = on12 H₃ H₄ A - on12 H₃ H₄ A' := by
  ext i j
  simp [on12, kroneckerMap_apply, sub_mul]

variable (H₁ H₂ H₃ H₄) in
omit [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂] in
theorem on12_smul (r : ℂ) (A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) :
    on12 H₃ H₄ (r • A) = r • on12 H₃ H₄ A := by
  ext i j
  simp [on12, kroneckerMap_apply, mul_assoc]

variable (H₁ H₂ H₃ H₄) in
omit [Fintype H₂] [Fintype H₄] [DecidableEq H₂] [DecidableEq H₄] in
theorem on24_sub (v v' : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) :
    on24 H₁ H₃ (v - v') = on24 H₁ H₃ v - on24 H₁ H₃ v' := by
  ext i j
  simp [on24, kroneckerMap_apply, mul_sub]

variable (H₁ H₂ H₃ H₄) in
omit [Fintype H₂] [Fintype H₄] [DecidableEq H₂] [DecidableEq H₄] in
theorem on24_smul (r : ℂ) (v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) :
    on24 H₁ H₃ (r • v) = r • on24 H₁ H₃ v := by
  ext i j
  simp [on24, kroneckerMap_apply, mul_left_comm]

/-- Equal reduced states on `24` give a unitary on the purifying registers `13`. -/
theorem exists_unitary_on13_mulVec_eq (x y : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (h : ∀ m : Matrix (H₂ × H₄) (H₂ × H₄) ℂ,
      star x ⬝ᵥ (on24 H₁ H₃ m *ᵥ x) = star y ⬝ᵥ (on24 H₁ H₃ m *ᵥ y)) :
    ∃ u ∈ unitaryGroup (H₁ × H₃) ℂ, on13 H₂ H₄ u *ᵥ x = y := by
  set e := regroup1324 H₁ H₂ H₃ H₄
  have hx : x = (x ∘ e.symm) ∘ e := by funext i; simp
  have hy : y = (y ∘ e.symm) ∘ e := by funext i; simp
  have hdot : ∀ a b : (H₁ × H₃) × (H₂ × H₄) → ℂ, star (a ∘ e) ⬝ᵥ (b ∘ e) = star a ⬝ᵥ b :=
    fun a b => Fintype.sum_equiv e _ _ fun _ => rfl
  have hon : ∀ (M : Matrix ((H₁ × H₃) × (H₂ × H₄)) ((H₁ × H₃) × (H₂ × H₄)) ℂ)
      (a : (H₁ × H₃) × (H₂ × H₄) → ℂ), M.submatrix e e *ᵥ (a ∘ e) = (M *ᵥ a) ∘ e :=
    fun M a => by
      rw [submatrix_mulVec_equiv]
      congr 2
  obtain ⟨u, hu, hux⟩ := exists_unitary_kron_one_mulVec_eq (x ∘ e.symm) (y ∘ e.symm) fun N => by
    have h1 := h N
    rw [hx, hy, on24, hon, hon, ← hx, ← hy] at h1
    rw [← hdot, ← hdot (y ∘ e.symm)]
    exact h1
  refine ⟨u, hu, ?_⟩
  rw [hx, on13, hon, hux, ← hy]

/-- Equal reduced states on `12` give a unitary on the purifying registers `34`. -/
theorem exists_unitary_on34_mulVec_eq (x y : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (h : ∀ m : Matrix (H₁ × H₂) (H₁ × H₂) ℂ,
      star x ⬝ᵥ (on12 H₃ H₄ m *ᵥ x) = star y ⬝ᵥ (on12 H₃ H₄ m *ᵥ y)) :
    ∃ B ∈ unitaryGroup (H₃ × H₄) ℂ, on34 H₁ H₂ B *ᵥ x = y :=
  exists_unitary_one_kron_mulVec_eq x y h

end FourRegister

open FourRegister

section Square

variable {H₁ H₂ H₃ H₄ : Type*} [Fintype H₁] [Fintype H₂] [Fintype H₃] [Fintype H₄]
  [DecidableEq H₁] [DecidableEq H₂] [DecidableEq H₃] [DecidableEq H₄]

/-- **Data of the square identity** (`lem:square`, `eq:square`): a unit vector `x` on four
registers and unitaries `A`, `B`, `u`, `v` on `12`, `34`, `13`, `24` with `u x = A x`,
`v x = B x` and `u v x = z̄ A B x`. -/
structure IsReflectionSquare (z : ℂ) (x : (H₁ × H₂) × (H₃ × H₄) → ℂ)
    (A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ) (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ)
    (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ) (v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ) : Prop where
  unit : star x ⬝ᵥ x = 1
  A_mem : A ∈ unitaryGroup (H₁ × H₂) ℂ
  B_mem : B ∈ unitaryGroup (H₃ × H₄) ℂ
  u_mem : u ∈ unitaryGroup (H₁ × H₃) ℂ
  v_mem : v ∈ unitaryGroup (H₂ × H₄) ℂ
  u_eq : on13 H₂ H₄ u *ᵥ x = on12 H₃ H₄ A *ᵥ x
  v_eq : on24 H₁ H₃ v *ᵥ x = on34 H₁ H₂ B *ᵥ x
  uv_eq : on13 H₂ H₄ u *ᵥ (on24 H₁ H₃ v *ᵥ x) = star z • (on12 H₃ H₄ A *ᵥ (on34 H₁ H₂ B *ᵥ x))

/-- `M^a` for a bit `a`. -/
def bitPow {n : Type*} [DecidableEq n] (a : Fin 2) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  if a = 1 then M else 1

theorem unitaryGroup_conjTranspose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : Uᴴ * U = 1 := by
  rw [← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff'.mp hU)

omit [Fintype H₁] [Fintype H₂] [Fintype H₃] [Fintype H₄] in
theorem dotProduct_mulVec_self_of_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ}
    (hM : Mᴴ * M = 1) (y : ι → ℂ) : star (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = star y ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

/-- The phase of square data has modulus one: `z̄ z = 1` follows from `u v x = z̄ A B x`. -/
theorem IsReflectionSquare.star_mul_self_phase {z : ℂ} {x : (H₁ × H₂) × (H₃ × H₄) → ℂ}
    {A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ} {B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ}
    {u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ} {v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ}
    (h : IsReflectionSquare z x A B u v) : star z * z = 1 := by
  have h13 : (on13 H₂ H₄ u)ᴴ * on13 H₂ H₄ u = 1 := by
    rw [on13_conjTranspose, ← on13_mul, unitaryGroup_conjTranspose_mul_self h.u_mem, on13_one]
  have h24 : (on24 H₁ H₃ v)ᴴ * on24 H₁ H₃ v = 1 := by
    rw [on24_conjTranspose, ← on24_mul, unitaryGroup_conjTranspose_mul_self h.v_mem, on24_one]
  have h12 : (on12 H₃ H₄ A)ᴴ * on12 H₃ H₄ A = 1 := by
    rw [on12_conjTranspose, ← on12_mul, unitaryGroup_conjTranspose_mul_self h.A_mem, on12_one]
  have h34 : (on34 H₁ H₂ B)ᴴ * on34 H₁ H₂ B = 1 := by
    rw [on34_conjTranspose, ← on34_mul, unitaryGroup_conjTranspose_mul_self h.B_mem, on34_one]
  have e := congrArg (fun y => star y ⬝ᵥ y) h.uv_eq
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at e
  rw [dotProduct_mulVec_self_of_isometry h13, dotProduct_mulVec_self_of_isometry h24,
    dotProduct_mulVec_self_of_isometry h12, dotProduct_mulVec_self_of_isometry h34, h.unit,
    star_star, mul_one] at e
  exact e.symm

/-- **The branches of the square protocol** (`lem:square`): `u^{*a} v^{*b} A^a B^b x = z^{ab} x`. -/
theorem IsReflectionSquare.branch_mulVec {z : ℂ} {x : (H₁ × H₂) × (H₃ × H₄) → ℂ}
    {A : Matrix (H₁ × H₂) (H₁ × H₂) ℂ} {B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ}
    {u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ} {v : Matrix (H₂ × H₄) (H₂ × H₄) ℂ}
    (h : IsReflectionSquare z x A B u v) (hz : star z * z = 1) (a b : Fin 2) :
    on13 H₂ H₄ (bitPow a uᴴ) *ᵥ (on24 H₁ H₃ (bitPow b vᴴ) *ᵥ
        (on12 H₃ H₄ (bitPow a A) *ᵥ (on34 H₁ H₂ (bitPow b B) *ᵥ x))) =
      (if a = 1 ∧ b = 1 then z else 1) • x := by
  have hu := unitaryGroup_conjTranspose_mul_self h.u_mem
  have hv := unitaryGroup_conjTranspose_mul_self h.v_mem
  fin_cases a <;> fin_cases b
  · simp [bitPow, on12_one, on34_one, on13_one, on24_one]
  · simp only [bitPow, Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, Fin.mk_one, on12_one,
      on13_one, one_mulVec, false_and, one_smul]
    rw [← h.v_eq, mulVec_mulVec, ← on24_mul, hv, on24_one, one_mulVec]
  · simp only [bitPow, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.zero_eta, zero_ne_one, on24_one,
      on34_one, one_mulVec, and_false, one_smul]
    rw [← h.u_eq, mulVec_mulVec, ← on13_mul, hu, on13_one, one_mulVec]
  · simp only [bitPow, Fin.mk_one, Fin.isValue, ↓reduceIte, and_self]
    have e : on12 H₃ H₄ A *ᵥ (on34 H₁ H₂ B *ᵥ x) =
        z • (on13 H₂ H₄ u *ᵥ (on24 H₁ H₃ v *ᵥ x)) := by
      rw [h.uv_eq, smul_smul, mul_comm, hz, one_smul]
    rw [e, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (on13 H₂ H₄ uᴴ), ← on13_mul_on24_comm, ← Matrix.mul_assoc, ← on13_mul, hu,
      on13_one, Matrix.one_mul, ← on24_mul, hv, on24_one, one_mulVec]

end Square

section Plane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unit vector `P' = (Q - c P)/s` orthogonal to `P` in the plane of `P` and `Q`. -/
noncomputable def planeOrth (P Q : ι → ℂ) (c s : ℝ) : ι → ℂ :=
  ((s : ℂ))⁻¹ • (Q - (c : ℂ) • P)

/-- The resource vector `(P + ω P')/√2` of the reflection plane (`eq:resource`). -/
noncomputable def planeVector (P Q : ι → ℂ) (c s : ℝ) (ω : ℂ) : ι → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (P + ω • planeOrth P Q c s)

omit [Fintype ι] [DecidableEq ι] in
theorem eq_planeOrth {P Q : ι → ℂ} {c s : ℝ} (hs : s ≠ 0) :
    Q = (c : ℂ) • P + (s : ℂ) • planeOrth P Q c s := by
  rw [planeOrth, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_smul]
  abel

omit [DecidableEq ι] in
/-- **Equality of marginals in the plane.** If `⟨P, M Q⟩ = ⟨Q, M P⟩` and `ω̄ = -ω`, then the
vectors `(P ± ω P')/√2` have the same expectation of `M`. -/
theorem dotProduct_planeVector_neg {P Q : ι → ℂ} {c s : ℝ} {ω : ℂ}
    (hω : (starRingEnd ℂ) ω = -ω) (M : Matrix ι ι ℂ)
    (h : star P ⬝ᵥ (M *ᵥ Q) = star Q ⬝ᵥ (M *ᵥ P)) :
    star (planeVector P Q c s ω) ⬝ᵥ (M *ᵥ planeVector P Q c s ω) =
      star (planeVector P Q c s (-ω)) ⬝ᵥ (M *ᵥ planeVector P Q c s (-ω)) := by
  simp only [planeVector, planeOrth, star_add, star_sub, star_smul, star_neg, add_dotProduct,
    sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, mulVec_add,
    mulVec_sub, mulVec_smul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    hω, neg_smul, mulVec_neg, dotProduct_neg, neg_dotProduct]
  linear_combination (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω *
    ((s : ℂ))⁻¹) * h

/-- The first reflection: if `G P = P` and `G Q = c P`, then `(1 - 2G)(P ± ω P')/√2 =
-(P ∓ ω P')/√2`. -/
theorem reflection_mulVec_planeVector {P Q : ι → ℂ} {c s : ℝ} (ω : ℂ) {G : Matrix ι ι ℂ}
    (hGP : G *ᵥ P = P) (hGQ : G *ᵥ Q = (c : ℂ) • P) :
    (1 - (2 : ℂ) • G) *ᵥ planeVector P Q c s ω = -planeVector P Q c s (-ω) := by
  have hGP' : G *ᵥ planeOrth P Q c s = 0 := by
    rw [planeOrth, mulVec_smul, mulVec_sub, mulVec_smul, hGP, hGQ, sub_self, smul_zero]
  rw [sub_mulVec, one_mulVec, smul_mulVec, planeVector, mulVec_smul, mulVec_add, mulVec_smul,
    hGP, hGP', planeVector]
  module

/-- The second reflection: if `E P = c Q`, `E Q = Q`, `c² + s² = 1`, `s ≠ 0` and `ω² = -1`, then
`(1 - 2E)(P + ω P')/√2 = -(c + ω s)² (P - ω P')/√2`. -/
theorem reflection_mulVec_planeVector' {P Q : ι → ℂ} {c s : ℝ} {ω : ℂ} {E : Matrix ι ι ℂ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) (hω : ω ^ 2 = -1) (hEP : E *ᵥ P = (c : ℂ) • Q)
    (hEQ : E *ᵥ Q = Q) :
    (1 - (2 : ℂ) • E) *ᵥ planeVector P Q c s ω =
      -(((c : ℂ) + ω * s) ^ 2) • planeVector P Q c s (-ω) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hEP' : E *ᵥ planeOrth P Q c s = (s : ℂ) • Q := by
    simp only [planeOrth, mulVec_smul, mulVec_sub, hEP, hEQ, smul_smul]
    rw [show Q - ((c : ℂ) * c) • Q = (1 - (c : ℂ) * c) • Q by module]
    rw [smul_smul]
    congr 1
    have : (1 : ℂ) - c * c = (s : ℂ) ^ 2 := by
      rw [← Complex.ofReal_one, ← hcs]; push_cast; ring
    rw [this]
    field_simp
  have hQ := eq_planeOrth (P := P) (Q := Q) (c := c) hs
  simp only [planeVector]
  rw [sub_mulVec, one_mulVec, smul_mulVec, mulVec_smul, mulVec_add, mulVec_smul, hEP, hEP']
  generalize planeOrth P Q c s = P' at hQ ⊢
  subst hQ
  have key : ∀ α β α' β' : ℂ, α = α' → β = β' →
      α • P + β • P' = α' • P + β' • P' := by
    intro α β α' β' h1 h2; rw [h1, h2]
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc2 : ((c : ℂ)) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  calc _ = (r - 2 * r * (c * c + ω * s * c)) • P + (r * ω - 2 * r * (c * s + ω * s * s)) • P' := by
        module
    _ = (-(c + ω * s) ^ 2 * r) • P + ((c + ω * s) ^ 2 * r * ω) • P' := key _ _ _ _
        (by linear_combination (-r) * hc2 + (r * s ^ 2) * hω)
        (by linear_combination (-r * ω) * hc2 + (-2 * r * c * s - r * ω * s ^ 2) * hω)
    _ = _ := by module

omit [DecidableEq ι] in
/-- The vectors `(P + ω P')/√2` are unit vectors when `P`, `Q` are unit vectors with real
overlap `c`, `c² + s² = 1` and `|ω| = 1`. -/
theorem dotProduct_planeVector_self {P Q : ι → ℂ} {c s : ℝ} {ω : ℂ}
    (hω : (starRingEnd ℂ) ω * ω = 1) (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0)
    (hPP : star P ⬝ᵥ P = 1) (hPQ : star P ⬝ᵥ Q = c) (hQQ : star Q ⬝ᵥ Q = 1) :
    star (planeVector P Q c s ω) ⬝ᵥ planeVector P Q c s ω = 1 := by
  have hQP : star Q ⬝ᵥ P = c := by
    rw [star_dotProduct, hPQ, Complex.star_def, Complex.conj_ofReal]
  simp only [planeVector, planeOrth, star_add, star_sub, star_smul, add_dotProduct,
    sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal, hPP, hPQ, hQP, hQQ]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have h2' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  have hc2 : ((c : ℂ)) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  field_simp
  linear_combination (-(starRingEnd ℂ) ω * ω) * hc2 + (s ^ 2 : ℂ) * hω - (s ^ 2 : ℂ) * h2

omit [DecidableEq ι] in
/-- `P' = (Q - c P)/s` is a unit vector when `⟨P, P⟩ = ⟨Q, Q⟩ = 1`, `⟨P, Q⟩ = c` real,
`c² + s² = 1`, `s ≠ 0`. -/
theorem dotProduct_planeOrth_self {P Q : ι → ℂ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hs : s ≠ 0) (hPP : star P ⬝ᵥ P = 1) (hPQ : star P ⬝ᵥ Q = c) (hQQ : star Q ⬝ᵥ Q = 1) :
    star (planeOrth P Q c s) ⬝ᵥ planeOrth P Q c s = 1 := by
  have hQP : star Q ⬝ᵥ P = c := by
    rw [star_dotProduct, hPQ, Complex.star_def, Complex.conj_ofReal]
  simp only [planeOrth, star_sub, star_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal, hPP, hPQ,
    hQP, hQQ]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hc2 : ((c : ℂ)) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  field_simp
  linear_combination -hc2

end Plane

section Reflection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The reflection `1 - 2E` in a Hermitian idempotent `E` is unitary. -/
theorem one_sub_two_smul_mem_unitaryGroup {E : Matrix n n ℂ} (hEh : Eᴴ = E) (hE2 : E * E = E) :
    1 - (2 : ℂ) • E ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, hEh, star_ofNat]
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hE2]
  module

omit [DecidableEq n] in
/-- `|p⟩⟨p|` is a Hermitian idempotent for a unit vector `p`. -/
theorem vecMulVec_star_idem {p : n → ℂ} (hp : star p ⬝ᵥ p = 1) :
    vecMulVec p (star p) * vecMulVec p (star p) = vecMulVec p (star p) := by
  rw [vecMulVec_mul_vecMulVec, hp, one_smul]

omit [Fintype n] [DecidableEq n] in
theorem conjTranspose_vecMulVec_star (p : n → ℂ) :
    (vecMulVec p (star p))ᴴ = vecMulVec p (star p) := by
  rw [conjTranspose_vecMulVec, star_star]

end Reflection


section PlaneSquare

variable {H₁ H₂ H₃ H₄ : Type*} [Fintype H₁] [Fintype H₂] [Fintype H₃] [Fintype H₄]
  [DecidableEq H₁] [DecidableEq H₂] [DecidableEq H₃] [DecidableEq H₄]

theorem conj_I_or_neg_I {ω : ℂ} (hω : ω = I ∨ ω = -I) :
    (starRingEnd ℂ) ω = -ω ∧ ω ^ 2 = -1 ∧ (starRingEnd ℂ) ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp [Complex.conj_I, sq]

/-- **Two reflections in a plane give square data** (`thm:plane`, abstract form). Let
`G = |p⟩⟨p| ⊗ I` on `12` and `E` a projection on `24`, acting on unit vectors `P`, `Q` with
`⟨P, Q⟩ = c`, `c² + s² = 1`, `s ≠ 0`, by `G P = P`, `G Q = c P`, `E P = c Q`, `E Q = Q`. If
`⟨P, m Q⟩ = ⟨Q, m P⟩` for every operator `m` on `24` and for every `m` on `12`, then for
`ω = ±i` the vector `x = (P + ω P')/√2` and `A = 1 - 2|p⟩⟨p|`, `v = 1 - 2E` extend to square
data with `z = (c + ω s)⁴`; the unitaries `u` on `13` and `B` on `34` come from equality of
marginals and unitary completion. -/
theorem exists_reflectionSquare_of_plane_data {P Q : (H₁ × H₂) × (H₃ × H₄) → ℂ} {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) {p : H₁ × H₂ → ℂ} (hp : star p ⬝ᵥ p = 1)
    {E : Matrix (H₂ × H₄) (H₂ × H₄) ℂ} (hEh : Eᴴ = E) (hE2 : E * E = E)
    (hGP : on12 H₃ H₄ (vecMulVec p (star p)) *ᵥ P = P)
    (hGQ : on12 H₃ H₄ (vecMulVec p (star p)) *ᵥ Q = (c : ℂ) • P)
    (hEP : on24 H₁ H₃ E *ᵥ P = (c : ℂ) • Q) (hEQ : on24 H₁ H₃ E *ᵥ Q = Q)
    (hPP : star P ⬝ᵥ P = 1) (hPQ : star P ⬝ᵥ Q = c) (hQQ : star Q ⬝ᵥ Q = 1)
    (h24 : ∀ m : Matrix (H₂ × H₄) (H₂ × H₄) ℂ,
      star P ⬝ᵥ (on24 H₁ H₃ m *ᵥ Q) = star Q ⬝ᵥ (on24 H₁ H₃ m *ᵥ P))
    (h12 : ∀ m : Matrix (H₁ × H₂) (H₁ × H₂) ℂ,
      star P ⬝ᵥ (on12 H₃ H₄ m *ᵥ Q) = star Q ⬝ᵥ (on12 H₃ H₄ m *ᵥ P))
    {ω : ℂ} (hω : ω = I ∨ ω = -I) :
    ∃ (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ),
      IsReflectionSquare (((c : ℂ) + ω * s) ^ 4) (planeVector P Q c s ω)
        (1 - (2 : ℂ) • vecMulVec p (star p)) B u (1 - (2 : ℂ) • E) := by
  obtain ⟨hωc, hω2, hωn⟩ := conj_I_or_neg_I hω
  have hω' : -ω = I ∨ -ω = -I := by rcases hω with rfl | rfl <;> simp
  obtain ⟨hωc', hω2', -⟩ := conj_I_or_neg_I hω'
  set x := planeVector P Q c s ω
  set x' := planeVector P Q c s (-ω)
  have hxx : planeVector P Q c s (-(-ω)) = x := by rw [neg_neg]
  have hA : on12 H₃ H₄ (1 - (2 : ℂ) • vecMulVec p (star p)) =
      1 - (2 : ℂ) • on12 H₃ H₄ (vecMulVec p (star p)) := by
    rw [on12_sub, on12_one, on12_smul]
  have hv : on24 H₁ H₃ (1 - (2 : ℂ) • E) = 1 - (2 : ℂ) • on24 H₁ H₃ E := by
    rw [on24_sub, on24_one, on24_smul]
  have hAx : on12 H₃ H₄ (1 - (2 : ℂ) • vecMulVec p (star p)) *ᵥ x = -x' := by
    rw [hA]; exact reflection_mulVec_planeVector ω hGP hGQ
  have hAx' : on12 H₃ H₄ (1 - (2 : ℂ) • vecMulVec p (star p)) *ᵥ x' = -x := by
    rw [hA, reflection_mulVec_planeVector (-ω) hGP hGQ, hxx]
  have hvx : on24 H₁ H₃ (1 - (2 : ℂ) • E) *ᵥ x = -(((c : ℂ) + ω * s) ^ 2) • x' := by
    rw [hv]; exact reflection_mulVec_planeVector' hcs hs hω2 hEP hEQ
  have hvx' : on24 H₁ H₃ (1 - (2 : ℂ) • E) *ᵥ x' = -(((c : ℂ) + -ω * s) ^ 2) • x := by
    rw [hv, reflection_mulVec_planeVector' hcs hs hω2' hEP hEQ, hxx]
  have hlam : ((c : ℂ) - ω * s) * ((c : ℂ) + ω * s) = 1 := by
    have hc2 : ((c : ℂ)) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    linear_combination hc2 - (s : ℂ) ^ 2 * hω2
  -- the unitary `u` on `13`
  obtain ⟨u, hu, hux⟩ := exists_unitary_on13_mulVec_eq x
    (on12 H₃ H₄ (1 - (2 : ℂ) • vecMulVec p (star p)) *ᵥ x) fun m => by
      rw [hAx, star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      exact dotProduct_planeVector_neg hωc _ (h24 m)
  -- the unitary `B` on `34`
  obtain ⟨B, hB, hBx⟩ := exists_unitary_on34_mulVec_eq x
    (on24 H₁ H₃ (1 - (2 : ℂ) • E) *ᵥ x) fun m => by
      rw [hvx, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Complex.star_def, map_neg, map_pow, map_add, Complex.conj_ofReal, map_mul,
        hωc, Complex.conj_ofReal]
      rw [show (-((c : ℂ) + -ω * s) ^ 2) * (-((c : ℂ) + ω * s) ^ 2) = 1 by
        linear_combination (((c : ℂ) - ω * s) * ((c : ℂ) + ω * s) + 1) * hlam, one_mul]
      exact dotProduct_planeVector_neg hωc _ (h12 m)
  refine ⟨B, u, ⟨dotProduct_planeVector_self hωn hcs hs hPP hPQ hQQ,
    one_sub_two_smul_mem_unitaryGroup (conjTranspose_vecMulVec_star p) (vecMulVec_star_idem hp),
    hB, hu, one_sub_two_smul_mem_unitaryGroup hEh hE2, hux, hBx.symm, ?_⟩⟩
  rw [mulVec_mulVec, on13_mul_on24_comm, ← mulVec_mulVec, hux, hAx, mulVec_neg, hvx', hBx, hvx,
    mulVec_smul, hAx', Complex.star_def, map_pow, map_add, Complex.conj_ofReal, map_mul, hωc,
    Complex.conj_ofReal, neg_smul, neg_neg, smul_smul]
  rw [smul_neg, ← neg_smul]
  congr 1
  linear_combination (-((c : ℂ) - ω * s) ^ 2 * (((c : ℂ) - ω * s) * ((c : ℂ) + ω * s) + 1)) * hlam

/-- The product vector `p ⊗ s`. -/
def tensorVec {α β : Type*} (p : α → ℂ) (s : β → ℂ) : α × β → ℂ := fun i => p i.1 * s i.2

theorem dotProduct_tensorVec {α β : Type*} [Fintype α] [Fintype β] (p p' : α → ℂ)
    (s s' : β → ℂ) :
    star (tensorVec p s) ⬝ᵥ tensorVec p' s' = (star p ⬝ᵥ p') * (star s ⬝ᵥ s') := by
  simp only [dotProduct, tensorVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Moving a Hermitian matrix across the pairing. -/
theorem star_mulVec_dotProduct_of_hermitian {ι : Type*} [Fintype ι] {F : Matrix ι ι ℂ}
    (hF : Fᴴ = F) (a b : ι → ℂ) : star (F *ᵥ a) ⬝ᵥ b = star a ⬝ᵥ (F *ᵥ b) := by
  rw [star_mulVec, hF, ← dotProduct_mulVec]

/-- **Equality of marginals from a commuting projection**: if a Hermitian `F` commutes with
`M`, `F P = c Q` (`c` real) and `F Q = Q`, then `⟨P, M Q⟩ = ⟨Q, M P⟩`. -/
theorem dotProduct_mulVec_swap_of_commute {ι : Type*} [Fintype ι] {F M : Matrix ι ι ℂ}
    (hF : Fᴴ = F) (hFM : F * M = M * F) {P Q : ι → ℂ} {c : ℝ} (hFP : F *ᵥ P = (c : ℂ) • Q)
    (hFQ : F *ᵥ Q = Q) : star P ⬝ᵥ (M *ᵥ Q) = star Q ⬝ᵥ (M *ᵥ P) := by
  have h1 : star P ⬝ᵥ (M *ᵥ Q) = (c : ℂ) * (star Q ⬝ᵥ (M *ᵥ Q)) := by
    conv_lhs => rw [← hFQ, mulVec_mulVec, ← hFM, ← mulVec_mulVec,
      ← star_mulVec_dotProduct_of_hermitian hF, hFP]
    rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  have h2 : star Q ⬝ᵥ (M *ᵥ P) = (c : ℂ) * (star Q ⬝ᵥ (M *ᵥ Q)) := by
    conv_lhs => rw [← hFQ, star_mulVec_dotProduct_of_hermitian hF, mulVec_mulVec, hFM,
      ← mulVec_mulVec, hFP]
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [h1, h2]

omit [DecidableEq H₁] [DecidableEq H₂] in
theorem on12_vecMulVec_mulVec_tensorVec {p : H₁ × H₂ → ℂ} (hp : star p ⬝ᵥ p = 1)
    (s : H₃ × H₄ → ℂ) :
    on12 H₃ H₄ (vecMulVec p (star p)) *ᵥ tensorVec p s = tensorVec p s := by
  funext i
  rw [on12_mulVec_apply]
  simp only [vecMulVec_apply, tensorVec, Pi.star_apply]
  rw [show ∑ j, p i.1 * star (p j) * (p j * s i.2) = p i.1 * s i.2 * ∑ j, star (p j) * p j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [show ∑ j, star (p j) * p j = star p ⬝ᵥ p from rfl, hp, mul_one]

omit [DecidableEq H₃] [DecidableEq H₄] in
theorem on34_vecMulVec_mulVec_tensorVec (p : H₁ × H₂ → ℂ) {s : H₃ × H₄ → ℂ}
    (hs : star s ⬝ᵥ s = 1) :
    on34 H₁ H₂ (vecMulVec s (star s)) *ᵥ tensorVec p s = tensorVec p s := by
  funext i
  rw [on34_mulVec_apply]
  simp only [vecMulVec_apply, tensorVec, Pi.star_apply]
  rw [show ∑ j, s i.2 * star (s j) * (p i.1 * s j) = p i.1 * s i.2 * ∑ j, star (s j) * s j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [show ∑ j, star (s j) * s j = star s ⬝ᵥ s from rfl, hs, mul_one]

/-- `c + i √(1 - c²) = e^{i arccos c}`, hence the phase `(c + i √(1 - c²))⁴ = e^{4i arccos c}`. -/
theorem add_I_mul_sqrt_pow_four {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    ((c : ℂ) + Complex.I * (Real.sqrt (1 - c ^ 2) : ℝ)) ^ 4 =
      Complex.exp (4 * Real.arccos c * Complex.I) := by
  have e : (c : ℂ) + Complex.I * (Real.sqrt (1 - c ^ 2) : ℝ) =
      Complex.exp (Real.arccos c * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arccos h1 h2,
      Real.sin_arccos]
    ring
  rw [e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `c - i √(1 - c²) = e^{-i arccos c}`, hence the conjugate phase `e^{-4i arccos c}`. -/
theorem add_neg_I_mul_sqrt_pow_four {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    ((c : ℂ) + -Complex.I * (Real.sqrt (1 - c ^ 2) : ℝ)) ^ 4 =
      Complex.exp (-(4 * Real.arccos c * Complex.I)) := by
  have e : (c : ℂ) + -Complex.I * (Real.sqrt (1 - c ^ 2) : ℝ) =
      Complex.exp (-(Real.arccos c * Complex.I)) := by
    rw [show -((Real.arccos c : ℂ) * Complex.I) = ((-Real.arccos c : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arccos h1 h2, Real.sin_arccos]
    push_cast
    ring
  rw [e, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The reflection plane** (`thm:plane`, source form). Let `P = p ⊗ s` with unit vectors `p`
on `12` and `s` on `34`, let `E` be a projection on `24` and `F` a projection on `13` with
`E P = F P`, `‖E P‖ = c ∈ (0, 1)`, `Q = E P / c`, and the marginal conditions
`(|p⟩⟨p| ⊗ I) Q = c P`, `(I ⊗ |s⟩⟨s|) Q = c P` (`eq:marginalconditions`). Then for `ω = ±i`
square data exist for `z = (c + ω √(1 - c²))⁴ = e^{±4iθ}`, `θ = arccos c`
(`add_I_mul_sqrt_pow_four`, `add_neg_I_mul_sqrt_pow_four`), with the resource
`(P + ω P')/√2 ∈ span{P, Q}`. -/
theorem exists_reflectionSquare_of_marginals {p : H₁ × H₂ → ℂ} {s : H₃ × H₄ → ℂ}
    (hp : star p ⬝ᵥ p = 1) (hs : star s ⬝ᵥ s = 1) {E : Matrix (H₂ × H₄) (H₂ × H₄) ℂ}
    {F : Matrix (H₁ × H₃) (H₁ × H₃) ℂ} (hEh : Eᴴ = E) (hE2 : E * E = E) (hFh : Fᴴ = F)
    (hF2 : F * F = F)
    (hEF : on24 H₁ H₃ E *ᵥ tensorVec p s = on13 H₂ H₄ F *ᵥ tensorVec p s) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1)
    (hnorm : star (on24 H₁ H₃ E *ᵥ tensorVec p s) ⬝ᵥ (on24 H₁ H₃ E *ᵥ tensorVec p s) = (c : ℂ) ^ 2)
    (hm1 : on12 H₃ H₄ (vecMulVec p (star p)) *ᵥ ((c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ tensorVec p s)) =
      (c : ℂ) • tensorVec p s)
    (hm2 : on34 H₁ H₂ (vecMulVec s (star s)) *ᵥ ((c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ tensorVec p s)) =
      (c : ℂ) • tensorVec p s)
    {ω : ℂ} (hω : ω = Complex.I ∨ ω = -Complex.I) :
    ∃ (B : Matrix (H₃ × H₄) (H₃ × H₄) ℂ) (u : Matrix (H₁ × H₃) (H₁ × H₃) ℂ),
      IsReflectionSquare (((c : ℂ) + ω * (Real.sqrt (1 - c ^ 2) : ℝ)) ^ 4)
        (planeVector (tensorVec p s) ((c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ tensorVec p s)) c
          (Real.sqrt (1 - c ^ 2)) ω)
        (1 - (2 : ℂ) • vecMulVec p (star p)) B u (1 - (2 : ℂ) • E) := by
  set P := tensorVec p s
  set Q := (c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ P)
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hcs : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt h1c.le]; ring
  have hs0 : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1c).ne'
  have hEP : on24 H₁ H₃ E *ᵥ P = (c : ℂ) • Q := by
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hEE : on24 H₁ H₃ E * on24 H₁ H₃ E = on24 H₁ H₃ E := by rw [← on24_mul, hE2]
  have hFF : on13 H₂ H₄ F * on13 H₂ H₄ F = on13 H₂ H₄ F := by rw [← on13_mul, hF2]
  have hEQ : on24 H₁ H₃ E *ᵥ Q = Q := by rw [mulVec_smul, mulVec_mulVec, hEE]
  have hEh' : (on24 H₁ H₃ E)ᴴ = on24 H₁ H₃ E := by rw [on24_conjTranspose, hEh]
  have hFh' : (on13 H₂ H₄ F)ᴴ = on13 H₂ H₄ F := by rw [on13_conjTranspose, hFh]
  have hPP : star P ⬝ᵥ P = 1 := by rw [dotProduct_tensorVec, hp, hs, one_mul]
  have hPEP : star P ⬝ᵥ (on24 H₁ H₃ E *ᵥ P) = (c : ℂ) ^ 2 := by
    rw [← hEE, ← mulVec_mulVec, ← star_mulVec_dotProduct_of_hermitian hEh', hnorm]
  have hPQ : star P ⬝ᵥ Q = c := by
    rw [dotProduct_smul, hPEP, smul_eq_mul]; field_simp
  have hQQ : star Q ⬝ᵥ Q = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul,
      Complex.star_def, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hFP : on13 H₂ H₄ F *ᵥ P = (c : ℂ) • Q := by rw [← hEF, hEP]
  have hFQ : on13 H₂ H₄ F *ᵥ Q = Q := by
    rw [mulVec_smul, hEF, mulVec_mulVec, hFF, ← hEF]
  have h24 : ∀ m : Matrix (H₂ × H₄) (H₂ × H₄) ℂ,
      star P ⬝ᵥ (on24 H₁ H₃ m *ᵥ Q) = star Q ⬝ᵥ (on24 H₁ H₃ m *ᵥ P) := fun m =>
    dotProduct_mulVec_swap_of_commute hFh' (on13_mul_on24_comm _ _ _ _ F m) hFP hFQ
  have hG'h : (on34 H₁ H₂ (vecMulVec s (star s)))ᴴ = on34 H₁ H₂ (vecMulVec s (star s)) := by
    rw [on34_conjTranspose, conjTranspose_vecMulVec_star]
  have h12 : ∀ m : Matrix (H₁ × H₂) (H₁ × H₂) ℂ,
      star P ⬝ᵥ (on12 H₃ H₄ m *ᵥ Q) = star Q ⬝ᵥ (on12 H₃ H₄ m *ᵥ P) := fun m =>
    (dotProduct_mulVec_swap_of_commute hG'h (on12_mul_on34_comm _ _ _ _ m _).symm hm2
      (on34_vecMulVec_mulVec_tensorVec p hs)).symm
  exact exists_reflectionSquare_of_plane_data hcs hs0 hp hEh hE2
    (on12_vecMulVec_mulVec_tensorVec hp s) hm1 hEP hEQ hPP hPQ hQQ h24 h12 hω

/-- **The orthogonal plane vector under the marginal conditions** (used for `prop:entropy`):
with the hypotheses of `exists_reflectionSquare_of_marginals`, `P' = (Q - c P)/√(1 - c²)` is a
unit vector with `(|p⟩⟨p| ⊗ I) P' = 0` and `(I ⊗ |s⟩⟨s|) P' = 0`. -/
theorem planeOrth_of_marginals {p : H₁ × H₂ → ℂ} {s : H₃ × H₄ → ℂ}
    (hp : star p ⬝ᵥ p = 1) (hs : star s ⬝ᵥ s = 1) {E : Matrix (H₂ × H₄) (H₂ × H₄) ℂ}
    (hEh : Eᴴ = E) (hE2 : E * E = E) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hnorm : star (on24 H₁ H₃ E *ᵥ tensorVec p s) ⬝ᵥ (on24 H₁ H₃ E *ᵥ tensorVec p s) = (c : ℂ) ^ 2)
    (hm1 : on12 H₃ H₄ (vecMulVec p (star p)) *ᵥ ((c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ tensorVec p s)) =
      (c : ℂ) • tensorVec p s)
    (hm2 : on34 H₁ H₂ (vecMulVec s (star s)) *ᵥ ((c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ tensorVec p s)) =
      (c : ℂ) • tensorVec p s) :
    let P' := planeOrth (tensorVec p s) ((c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ tensorVec p s)) c
      (Real.sqrt (1 - c ^ 2))
    star P' ⬝ᵥ P' = 1 ∧ on12 H₃ H₄ (vecMulVec p (star p)) *ᵥ P' = 0 ∧
      on34 H₁ H₂ (vecMulVec s (star s)) *ᵥ P' = 0 := by
  intro P'
  set P := tensorVec p s
  set Q := (c : ℂ)⁻¹ • (on24 H₁ H₃ E *ᵥ P)
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hcs : c ^ 2 + Real.sqrt (1 - c ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt h1c.le]; ring
  have hs0 : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1c).ne'
  have hEE : on24 H₁ H₃ E * on24 H₁ H₃ E = on24 H₁ H₃ E := by rw [← on24_mul, hE2]
  have hEh' : (on24 H₁ H₃ E)ᴴ = on24 H₁ H₃ E := by rw [on24_conjTranspose, hEh]
  have hPP : star P ⬝ᵥ P = 1 := by rw [dotProduct_tensorVec, hp, hs, one_mul]
  have hPEP : star P ⬝ᵥ (on24 H₁ H₃ E *ᵥ P) = (c : ℂ) ^ 2 := by
    rw [← hEE, ← mulVec_mulVec, ← star_mulVec_dotProduct_of_hermitian hEh', hnorm]
  have hPQ : star P ⬝ᵥ Q = c := by
    rw [dotProduct_smul, hPEP, smul_eq_mul]; field_simp
  have hQQ : star Q ⬝ᵥ Q = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, hnorm, smul_eq_mul, smul_eq_mul,
      Complex.star_def, map_inv₀, Complex.conj_ofReal]
    field_simp
  refine ⟨dotProduct_planeOrth_self hcs hs0 hPP hPQ hQQ, ?_, ?_⟩
  · simp only [P', planeOrth]
    rw [mulVec_smul, mulVec_sub, hm1, mulVec_smul, on12_vecMulVec_mulVec_tensorVec hp s, sub_self,
      smul_zero]
  · simp only [P', planeOrth]
    rw [mulVec_smul, mulVec_sub, hm2, mulVec_smul, on34_vecMulVec_mulVec_tensorVec p hs, sub_self,
      smul_zero]

end PlaneSquare

end NLQC.Math
