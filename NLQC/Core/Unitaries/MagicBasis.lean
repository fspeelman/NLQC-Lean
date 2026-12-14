module

public import NLQC.Core.Unitaries.TwoQubitCore

@[expose] public section

/-!
# The magic basis and local two-qubit gates

`magic` is the magic basis `(|00⟩+|11⟩, i(|00⟩-|11⟩), i(|01⟩+|10⟩), |01⟩-|10⟩)/√2`.
Rotations in the coordinate planes `(0,1)`, `(1,2)`, `(2,3)` of the magic basis
are local gates (`magicLocal_givens01` and its siblings), parametrized by a half
angle `(α, β)` with `α² + β² = 1`.
-/

namespace NLQC.Core

open Matrix Complex
open scoped Kronecker

/-- `1/√2`. -/
noncomputable def invSqrtTwo : ℂ := ((√2 : ℝ) : ℂ)⁻¹

theorem invSqrtTwo_sq : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  rw [invSqrtTwo, star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem conj_invSqrtTwo : (starRingEnd ℂ) invSqrtTwo = invSqrtTwo := star_invSqrtTwo

theorem invSqrtTwo_pow_two : invSqrtTwo ^ 2 = 1 / 2 := by rw [sq, invSqrtTwo_sq]

/-- The magic basis, as the columns of a unitary. -/
noncomputable def magic : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := fun p =>
  ![![![invSqrtTwo, I * invSqrtTwo, 0, 0], ![0, 0, I * invSqrtTwo, invSqrtTwo]],
    ![![0, 0, I * invSqrtTwo, -invSqrtTwo], ![invSqrtTwo, -(I * invSqrtTwo), 0, 0]]] p.1 p.2

/-- Givens rotation in the plane `(0, 1)` with half angle `(α, β)`. -/
def givens01 (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![α ^ 2 - β ^ 2, -(2 * α * β), 0, 0; 2 * α * β, α ^ 2 - β ^ 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Givens rotation in the plane `(1, 2)`. -/
def givens12 (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, α ^ 2 - β ^ 2, -(2 * α * β), 0; 0, 2 * α * β, α ^ 2 - β ^ 2, 0; 0, 0, 0, 1]

/-- Givens rotation in the plane `(2, 3)`. -/
def givens23 (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, α ^ 2 - β ^ 2, -(2 * α * β); 0, 0, 2 * α * β, α ^ 2 - β ^ 2]

/-- `diag(α + iβ, α - iβ)`. -/
def zRot (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![α + β * I, 0; 0, α - β * I]

/-- The real rotation `[[α, -β], [β, α]]`. -/
def yRot (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![α, -β; β, α]

theorem magic_givens01 {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) :
    magic * (givens01 α β).map (↑) * magicᴴ = zRot α β ⊗ₖ zRot α β := by
  have hc : ((α : ℂ)) ^ 2 = 1 - (β : ℂ) ^ 2 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [magic, givens01, zRot, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two, hc] <;> ring_nf

theorem magic_givens12 {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) :
    magic * (givens12 α β).map (↑) * magicᴴ = yRot α β ⊗ₖ yRot α β := by
  have hc : ((α : ℂ)) ^ 2 = 1 - (β : ℂ) ^ 2 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [magic, givens12, yRot, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two, hc] <;> ring_nf

theorem magic_givens23 {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) :
    magic * (givens23 α β).map (↑) * magicᴴ = zRot α (-β) ⊗ₖ zRot α β := by
  have hc : ((α : ℂ)) ^ 2 = 1 - (β : ℂ) ^ 2 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [magic, givens23, zRot, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two, hc] <;> ring_nf

theorem magic_conjTranspose_mul_self : magicᴴ * magic = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [magic, Matrix.mul_apply, Fintype.sum_prod_type, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

theorem magic_mul_conjTranspose_self : magic * magicᴴ = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [magic, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

section SO4

/-- A real `4 × 4` matrix that is a local unitary `A ⊗ B` in the magic basis. -/
def MagicLocal (R : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A ∈ unitaryGroup (Fin 2) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ ∧
    magic * R.map (↑) * magicᴴ = A ⊗ₖ B

theorem magicLocal_one : MagicLocal 1 :=
  ⟨1, 1, one_mem _, one_mem _, by
    rw [Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one,
      magic_mul_conjTranspose_self, one_kronecker_one]⟩

theorem MagicLocal.mul {R₁ R₂ : Matrix (Fin 4) (Fin 4) ℝ} (h₁ : MagicLocal R₁)
    (h₂ : MagicLocal R₂) : MagicLocal (R₁ * R₂) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, e₁⟩ := h₁
  obtain ⟨A₂, B₂, hA₂, hB₂, e₂⟩ := h₂
  refine ⟨A₁ * A₂, B₁ * B₂, mul_mem hA₁ hA₂, mul_mem hB₁ hB₂, ?_⟩
  have hmap : (R₁ * R₂).map ((↑) : ℝ → ℂ) = R₁.map (↑) * R₂.map (↑) := by
    ext i j; simp [Matrix.mul_apply]
  rw [mul_kronecker_mul, ← e₁, ← e₂, hmap]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magicᴴ magic, magic_conjTranspose_mul_self, Matrix.one_mul]

theorem map_ofReal_conjTranspose (R : Matrix (Fin 4) (Fin 4) ℝ) :
    (R.map ((↑) : ℝ → ℂ))ᴴ = Rᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]

theorem MagicLocal.transpose {R : Matrix (Fin 4) (Fin 4) ℝ} (h : MagicLocal R) :
    MagicLocal Rᵀ := by
  obtain ⟨A, B, hA, hB, e⟩ := h
  refine ⟨star A, star B, Unitary.star_mem hA, Unitary.star_mem hB, ?_⟩
  rw [star_eq_conjTranspose, star_eq_conjTranspose, ← conjTranspose_kronecker, ← e,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, map_ofReal_conjTranspose,
    Matrix.mul_assoc]

theorem zRot_mem {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : zRot α β ∈ unitaryGroup (Fin 2) ℂ := by
  have hc : ((α : ℂ)) ^ 2 = 1 - (β : ℂ) ^ 2 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zRot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [I_sq, hc] <;> ring_nf

theorem yRot_mem {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : yRot α β ∈ unitaryGroup (Fin 2) ℂ := by
  have hc : ((α : ℂ)) ^ 2 = 1 - (β : ℂ) ^ 2 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yRot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [hc] <;> ring_nf

theorem magicLocal_givens01 {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : MagicLocal (givens01 α β) :=
  ⟨_, _, zRot_mem h, zRot_mem h, magic_givens01 h⟩

theorem magicLocal_givens12 {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : MagicLocal (givens12 α β) :=
  ⟨_, _, yRot_mem h, yRot_mem h, magic_givens12 h⟩

theorem magicLocal_givens23 {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : MagicLocal (givens23 α β) :=
  ⟨_, _, zRot_mem (by rw [neg_sq]; exact h), zRot_mem h, magic_givens23 h⟩

theorem givens01_orth {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : (givens01 α β)ᵀ * givens01 α β = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givens01, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (α ^ 2 + β ^ 2 + 1) * h

theorem givens12_orth {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : (givens12 α β)ᵀ * givens12 α β = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givens12, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (α ^ 2 + β ^ 2 + 1) * h

theorem givens23_orth {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : (givens23 α β)ᵀ * givens23 α β = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givens23, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (α ^ 2 + β ^ 2 + 1) * h

theorem givens01_det {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : (givens01 α β).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [givens01, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.submatrix]
  linear_combination (α ^ 2 + β ^ 2 + 1) * h

theorem givens12_det {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : (givens12 α β).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [givens12, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.submatrix]
  linear_combination (α ^ 2 + β ^ 2 + 1) * h

theorem givens23_det {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1) : (givens23 α β).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [givens23, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.submatrix]
  linear_combination (α ^ 2 + β ^ 2 + 1) * h

/-- Half angles of a point on the unit circle. -/
theorem exists_halfAngle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ α ^ 2 - β ^ 2 = c ∧ 2 * α * β = s := by
  by_cases hc : 1 + c = 0
  · have hs : s = 0 := by nlinarith
    exact ⟨0, 1, by norm_num, by linarith, by rw [hs]; ring⟩
  · have hc' : 0 < 1 + c := by
      rcases lt_or_gt_of_ne hc with h' | h'
      · nlinarith
      · exact h'
    set α := √((1 + c) / 2)
    have hα : α ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
    have hα0 : α ≠ 0 := by
      intro h0; rw [h0] at hα; linarith
    refine ⟨α, s / (2 * α), ?_, ?_, ?_⟩
    · field_simp; rw [hα]; nlinarith
    · field_simp; rw [hα]; nlinarith
    · field_simp

/-- A plane rotation moving `(x, y)` to `(√(x² + y²), 0)`. -/
theorem exists_rot (x y : ℝ) : ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧
    (α ^ 2 - β ^ 2) * x - 2 * α * β * y = √(x ^ 2 + y ^ 2) ∧
    2 * α * β * x + (α ^ 2 - β ^ 2) * y = 0 := by
  set r := √(x ^ 2 + y ^ 2)
  have hr : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases h0 : r = 0
  · have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    exact ⟨1, 0, by norm_num, by rw [h0, hx, hy]; ring, by rw [hx, hy]; ring⟩
  · obtain ⟨α, β, h1, h2, h3⟩ := exists_halfAngle (c := x / r) (s := -(y / r)) (by
      field_simp; linarith)
    refine ⟨α, β, h1, ?_, ?_⟩
    · rw [h2, h3]; field_simp; linarith
    · rw [h2, h3]; field_simp; ring

/-- The `k`-th standard basis vector of `ℝ⁴`. -/
def e4 (k : Fin 4) : Fin 4 → ℝ := Pi.single k 1

theorem orth_dotProduct {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQ : Qᵀ * Q = 1) (u w : Fin 4 → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ w) = u ⬝ᵥ w := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, mulVec_mulVec, hQ,
    one_mulVec, dotProduct_comm]

theorem dotProduct_e4 (v : Fin 4 → ℝ) (k : Fin 4) : v ⬝ᵥ e4 k = v k := by
  simp [e4, dotProduct, Pi.single_apply]

theorem dotProduct_self_four (v : Fin 4 → ℝ) : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_four, sq]

theorem e4_dotProduct_e4 (j k : Fin 4) : e4 j ⬝ᵥ e4 k = if j = k then 1 else 0 := by
  rw [dotProduct_e4]; simp [e4, Pi.single_apply, eq_comm]

theorem mulVec_e4_apply (Q : Matrix (Fin 4) (Fin 4) ℝ) (j i : Fin 4) : (Q *ᵥ e4 j) i = Q i j := by
  rw [e4, mulVec_single_one]; rfl

theorem givens01_mulVec (α β : ℝ) (v : Fin 4 → ℝ) : givens01 α β *ᵥ v =
    ![(α ^ 2 - β ^ 2) * v 0 - 2 * α * β * v 1, 2 * α * β * v 0 + (α ^ 2 - β ^ 2) * v 1, v 2, v 3] := by
  ext i; (fin_cases i <;> simp [givens01, mulVec, dotProduct, Fin.sum_univ_four]); ring

theorem givens12_mulVec (α β : ℝ) (v : Fin 4 → ℝ) : givens12 α β *ᵥ v =
    ![v 0, (α ^ 2 - β ^ 2) * v 1 - 2 * α * β * v 2, 2 * α * β * v 1 + (α ^ 2 - β ^ 2) * v 2, v 3] := by
  ext i; (fin_cases i <;> simp [givens12, mulVec, dotProduct, Fin.sum_univ_four]); ring

theorem givens23_mulVec (α β : ℝ) (v : Fin 4 → ℝ) : givens23 α β *ᵥ v =
    ![v 0, v 1, (α ^ 2 - β ^ 2) * v 2 - 2 * α * β * v 3, 2 * α * β * v 2 + (α ^ 2 - β ^ 2) * v 3] := by
  ext i; (fin_cases i <;> simp [givens23, mulVec, dotProduct, Fin.sum_univ_four]); ring

theorem e4_eq_vec0 : e4 0 = ![1, 0, 0, 0] := by ext i; fin_cases i <;> simp [e4]
theorem e4_eq_vec1 : e4 1 = ![0, 1, 0, 0] := by ext i; fin_cases i <;> simp [e4]
theorem e4_eq_vec2 : e4 2 = ![0, 0, 1, 0] := by ext i; fin_cases i <;> simp [e4]
theorem e4_eq_vec3 : e4 3 = ![0, 0, 0, 1] := by ext i; fin_cases i <;> simp [e4]

theorem vec_four_eq (v : Fin 4 → ℝ) : v = ![v 0, v 1, v 2, v 3] := by
  ext i; fin_cases i <;> rfl

theorem orth_mul {G R : Matrix (Fin 4) (Fin 4) ℝ} (hG : Gᵀ * G = 1) (hR : Rᵀ * R = 1) :
    (G * R)ᵀ * (G * R) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ, hG, Matrix.one_mul, hR]

/-- Rotate a unit vector to `e₀` by local Givens rotations. -/
theorem exists_e0 (v : Fin 4 → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∃ G, MagicLocal G ∧ Gᵀ * G = 1 ∧ G.det = 1 ∧ G *ᵥ v = e4 0 := by
  rw [dotProduct_self_four] at hv
  obtain ⟨a3, b3, h3, e3, f3⟩ := exists_rot (v 2) (v 3)
  set r23 := √(v 2 ^ 2 + v 3 ^ 2) with hr23
  obtain ⟨a2, b2, h2, e2, f2⟩ := exists_rot (v 1) r23
  set r123 := √(v 1 ^ 2 + r23 ^ 2) with hr123
  obtain ⟨a1, b1, h1, e1, f1⟩ := exists_rot (v 0) r123
  have q23 : r23 ^ 2 = v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt (by positivity)
  have q123 : r123 ^ 2 = v 1 ^ 2 + r23 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : √(v 0 ^ 2 + r123 ^ 2) = 1 := by
    rw [q123, q23, show v 0 ^ 2 + (v 1 ^ 2 + (v 2 ^ 2 + v 3 ^ 2)) = 1 by linarith, Real.sqrt_one]
  refine ⟨givens01 a1 b1 * givens12 a2 b2 * givens23 a3 b3,
    ((magicLocal_givens01 h1).mul (magicLocal_givens12 h2)).mul (magicLocal_givens23 h3),
    orth_mul (orth_mul (givens01_orth h1) (givens12_orth h2)) (givens23_orth h3), ?_, ?_⟩
  · rw [det_mul, det_mul, givens01_det h1, givens12_det h2, givens23_det h3]; ring
  rw [← mulVec_mulVec, ← mulVec_mulVec, givens23_mulVec, e3, f3, givens12_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e2, f2, givens01_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e1, f1, hr, e4_eq_vec0]

/-- Rotate a unit vector orthogonal to `e₀` to `e₁`, fixing `e₀`. -/
theorem exists_e1 (v : Fin 4 → ℝ) (hv0 : v 0 = 0) (hv : v ⬝ᵥ v = 1) :
    ∃ G, MagicLocal G ∧ Gᵀ * G = 1 ∧ G.det = 1 ∧ G *ᵥ e4 0 = e4 0 ∧ G *ᵥ v = e4 1 := by
  rw [dotProduct_self_four, hv0] at hv
  obtain ⟨a3, b3, h3, e3, f3⟩ := exists_rot (v 2) (v 3)
  set r23 := √(v 2 ^ 2 + v 3 ^ 2) with hr23
  obtain ⟨a2, b2, h2, e2, f2⟩ := exists_rot (v 1) r23
  have q23 : r23 ^ 2 = v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt (by positivity)
  have hr : √(v 1 ^ 2 + r23 ^ 2) = 1 := by
    rw [q23, show v 1 ^ 2 + (v 2 ^ 2 + v 3 ^ 2) = 1 by linarith, Real.sqrt_one]
  refine ⟨givens12 a2 b2 * givens23 a3 b3,
    (magicLocal_givens12 h2).mul (magicLocal_givens23 h3),
    orth_mul (givens12_orth h2) (givens23_orth h3), ?_, ?_, ?_⟩
  · rw [det_mul, givens12_det h2, givens23_det h3]; ring
  · rw [← mulVec_mulVec, e4_eq_vec0, givens23_mulVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [givens12_mulVec]
    simp
  rw [← mulVec_mulVec, givens23_mulVec, e3, f3, givens12_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e2, f2, hr, hv0, e4_eq_vec1]

/-- Rotate a unit vector orthogonal to `e₀, e₁` to `e₂`, fixing `e₀, e₁`. -/
theorem exists_e2 (v : Fin 4 → ℝ) (hv0 : v 0 = 0) (hv1 : v 1 = 0) (hv : v ⬝ᵥ v = 1) :
    ∃ G, MagicLocal G ∧ Gᵀ * G = 1 ∧ G.det = 1 ∧ G *ᵥ e4 0 = e4 0 ∧ G *ᵥ e4 1 = e4 1 ∧
      G *ᵥ v = e4 2 := by
  rw [dotProduct_self_four, hv0, hv1] at hv
  obtain ⟨a3, b3, h3, e3, f3⟩ := exists_rot (v 2) (v 3)
  have hr : √(v 2 ^ 2 + v 3 ^ 2) = 1 := by
    rw [show v 2 ^ 2 + v 3 ^ 2 = 1 by linarith, Real.sqrt_one]
  refine ⟨givens23 a3 b3, magicLocal_givens23 h3, givens23_orth h3, givens23_det h3, ?_, ?_, ?_⟩
  · rw [e4_eq_vec0, givens23_mulVec]; simp
  · rw [e4_eq_vec1, givens23_mulVec]; simp
  rw [givens23_mulVec, e3, f3, hr, hv0, hv1, e4_eq_vec2]

theorem det_diag_last (x : ℝ) : (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, x] :
    Matrix (Fin 4) (Fin 4) ℝ).det = x := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.submatrix]

/-- **`SO(4)` is local in the magic basis.** Every real orthogonal `4 × 4` matrix
of determinant one is `M† (A ⊗ B) M` for single-qubit unitaries `A, B`. -/
theorem magicLocal_of_orth {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) (hdet : R.det = 1) :
    MagicLocal R := by
  have unit : ∀ {Q : Matrix (Fin 4) (Fin 4) ℝ}, Qᵀ * Q = 1 → ∀ k, (Q *ᵥ e4 k) ⬝ᵥ (Q *ᵥ e4 k) = 1 :=
    fun hQ k => by rw [orth_dotProduct hQ, e4_dotProduct_e4]; simp
  have perp : ∀ {Q : Matrix (Fin 4) (Fin 4) ℝ}, Qᵀ * Q = 1 → ∀ j k, Q *ᵥ e4 j = e4 j → j ≠ k →
      (Q *ᵥ e4 k) j = 0 := fun {Q} hQ j k hj hjk => by
    rw [← dotProduct_e4 (Q *ᵥ e4 k) j, ← hj, orth_dotProduct hQ, e4_dotProduct_e4, ite_eq_right_iff.mpr (fun h => absurd h.symm hjk)]
  obtain ⟨G1, hL1, hO1, hD1, hG1⟩ := exists_e0 (R *ᵥ e4 0) (unit hR 0)
  have hO1' := orth_mul hO1 hR
  have c10 : (G1 * R) *ᵥ e4 0 = e4 0 := by rw [← mulVec_mulVec, hG1]
  obtain ⟨G2, hL2, hO2, hD2, hG2a, hG2⟩ :=
    exists_e1 ((G1 * R) *ᵥ e4 1) (perp hO1' 0 1 c10 (by decide)) (unit hO1' 1)
  have hO2' := orth_mul hO2 hO1'
  have c20 : (G2 * (G1 * R)) *ᵥ e4 0 = e4 0 := by rw [← mulVec_mulVec, c10, hG2a]
  have c21 : (G2 * (G1 * R)) *ᵥ e4 1 = e4 1 := by rw [← mulVec_mulVec, hG2]
  obtain ⟨G3, hL3, hO3, hD3, hG3a, hG3b, hG3⟩ := exists_e2 ((G2 * (G1 * R)) *ᵥ e4 2)
    (perp hO2' 0 2 c20 (by decide)) (perp hO2' 1 2 c21 (by decide)) (unit hO2' 2)
  set R3 := G3 * (G2 * (G1 * R)) with hR3def
  have hO3' : R3ᵀ * R3 = 1 := orth_mul hO3 hO2'
  have c30 : R3 *ᵥ e4 0 = e4 0 := by rw [hR3def, ← mulVec_mulVec, c20, hG3a]
  have c31 : R3 *ᵥ e4 1 = e4 1 := by rw [hR3def, ← mulVec_mulVec, c21, hG3b]
  have c32 : R3 *ᵥ e4 2 = e4 2 := by rw [hR3def, ← mulVec_mulVec, hG3]
  have z0 := perp hO3' 0 3 c30 (by decide)
  have z1 := perp hO3' 1 3 c31 (by decide)
  have z2 := perp hO3' 2 3 c32 (by decide)
  have h0 : ∀ i, R3 i 0 = e4 0 i := fun i => by rw [← mulVec_e4_apply R3 0 i, c30]
  have h1 : ∀ i, R3 i 1 = e4 1 i := fun i => by rw [← mulVec_e4_apply R3 1 i, c31]
  have h2 : ∀ i, R3 i 2 = e4 2 i := fun i => by rw [← mulVec_e4_apply R3 2 i, c32]
  have z0' : R3 0 3 = 0 := by rw [← mulVec_e4_apply R3 3 0]; exact z0
  have z1' : R3 1 3 = 0 := by rw [← mulVec_e4_apply R3 3 1]; exact z1
  have z2' : R3 2 3 = 0 := by rw [← mulVec_e4_apply R3 3 2]; exact z2
  have hform : R3 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, R3 3 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, z0', z1', z2', e4]
  have hdet3 : R3.det = 1 := by
    rw [hR3def, det_mul, det_mul, det_mul, hD3, hD2, hD1, hdet]; ring
  have h33 : R3 3 3 = 1 := by rw [← hdet3, hform, det_diag_last]; simp
  have hR3 : R3 = 1 := by
    rw [hform, h33]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hRe : R = G1ᵀ * (G2ᵀ * G3ᵀ) := by
    calc R = G1ᵀ * (G2ᵀ * (G3ᵀ * R3)) := by
          rw [hR3def, ← Matrix.mul_assoc G3ᵀ, hO3, Matrix.one_mul, ← Matrix.mul_assoc G2ᵀ, hO2,
            Matrix.one_mul, ← Matrix.mul_assoc, hO1, Matrix.one_mul]
      _ = _ := by rw [hR3, Matrix.mul_one]
  rw [hRe]
  exact hL1.transpose.mul (hL2.transpose.mul hL3.transpose)

end SO4

end NLQC.Core
