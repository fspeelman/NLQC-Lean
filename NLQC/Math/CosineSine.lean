module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# The real cosine–sine decomposition and reflections
-/

namespace NLQC.Math

open Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A real symmetric matrix has an orthonormal eigenbasis: `H O = O diag(μ)` with `Oᵀ O = 1`. -/
theorem exists_orthogonal_mul_eq_mul_diagonal {H : Matrix n n ℝ} (hH : Hᵀ = H) :
    ∃ (O : Matrix n n ℝ) (μ : n → ℝ), Oᵀ * O = 1 ∧ H * O = O * diagonal μ := by
  have hH' : H.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hH]
  refine ⟨(hH'.eigenvectorUnitary : Matrix n n ℝ), hH'.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hH'.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · ext i j
    have h := congrFun (hH'.mulVec_eigenvectorBasis j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [IsHermitian.eigenvectorUnitary_apply]
    rw [h, mul_comm]

/-- **Completing orthogonal columns.** If `Nᵀ N = diag(μ)` (so the columns of `N` are
orthogonal with squared norms `μ ≥ 0`) and `e` is injective, there is an orthogonal `L` with
`N = L E`, where `E` has the single entry `√μⱼ` in row `e j` of column `j`. -/
theorem exists_orthogonal_mul_eq_of_transpose_mul_eq_diagonal (N : Matrix m n ℝ) {e : n → m}
    (he : Function.Injective e) {μ : n → ℝ} (hN : Nᵀ * N = diagonal μ) :
    ∃ L : Matrix m m ℝ, Lᵀ * L = 1 ∧
      N = L * of fun i j => if i = e j then √(μ j) else 0 := by
  have hcol : ∀ j j', ∑ i, N i j * N i j' = if j = j' then μ j else 0 := fun j j' => by
    have := congrFun (congrFun hN j) j'
    simpa [Matrix.mul_apply, diagonal_apply] using this
  have hμ : ∀ j, 0 ≤ μ j := fun j => by
    have := hcol j j
    rw [ite_eq_left rfl] at this
    rw [← this]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set col : n → EuclideanSpace ℝ m := fun j => WithLp.toLp 2 fun i => N i j
  have hinner : ∀ j j', inner ℝ (col j) (col j') = if j = j' then μ j else 0 := fun j j' => by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
    simp only [star_trivial]
    rw [← hcol j j']
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  set v : m → EuclideanSpace ℝ m :=
    fun i => ∑ j, if e j = i then (√(μ j))⁻¹ • col j else 0
  have hv : ∀ j, v (e j) = (√(μ j))⁻¹ • col j := fun j => by
    simp only [v]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro j' _ hj'
      rw [ite_eq_right (fun h => hj' (he h))]
    · simp
  set s : Set m := {i | ∃ j, e j = i ∧ μ j ≠ 0}
  have hon : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, j, rfl, hj⟩ ⟨_, j', rfl, hj'⟩
    simp only [Set.domRestrict, hv, inner_smul_left, inner_smul_right, hinner, Subtype.mk.injEq,
      he.eq_iff]
    split_ifs with h
    · subst h
      have hs : 0 < √(μ j) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hμ j) (Ne.symm hj))
      have h2 : √(μ j) ^ 2 = μ j := Real.sq_sqrt (hμ j)
      simp only [conj_trivial]
      field_simp
      exact h2.symm
    · simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := m))
  refine ⟨of fun i k => b k i, ?_, ?_⟩
  · ext k k'
    have := (orthonormal_iff_ite.mp b.orthonormal) k k'
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at this
    simp only [star_trivial] at this
    simp only [Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · ext i j
    simp only [Matrix.mul_apply, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    by_cases hj : μ j = 0
    · rw [hj, Real.sqrt_zero, mul_zero]
      have h0 := hcol j j
      rw [ite_eq_left rfl, hj] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (N i j))).mp h0 i
        (Finset.mem_univ i) |> mul_self_eq_zero.mp
    · rw [hb (e j) ⟨j, rfl, hj⟩, hv]
      have hs : √(μ j) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hμ j) (Ne.symm hj))
      simp only [PiLp.smul_apply, smul_eq_mul, col]
      field_simp

/-- Summing over `k : Fin r` the terms with `k = j` (as natural numbers). -/
theorem sum_fin_ite_val_eq {r : ℕ} {M : Type*} [AddCommMonoid M] (j : ℕ) (f : Fin r → M) :
    ∑ k : Fin r, (if (k : ℕ) = j then f k else 0) = if h : j < r then f ⟨j, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      exact fun h' => (hk (Fin.ext h')).elim
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    intro h'
    exact (h (h' ▸ k.isLt)).elim

variable (p r : ℕ)

/-- **The cosine–sine matrix** on `ℝ^p ⊕ ℝ^r`: for `j < min(p, r)` it rotates the plane
`(e_{inl j}, e_{inr j})` by `θ j` (`e_{inl j} ↦ cos θⱼ e_{inl j} + sin θⱼ e_{inr j}`,
`e_{inr j} ↦ -sin θⱼ e_{inl j} + cos θⱼ e_{inr j}`) and fixes the other basis vectors. -/
noncomputable def csMatrix (θ : ℕ → ℝ) : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ :=
  fromBlocks (diagonal fun i : Fin p => if (i : ℕ) < r then Real.cos (θ i) else 1)
    (of fun (i : Fin p) (k : Fin r) => if (i : ℕ) = k then -Real.sin (θ i) else 0)
    (of fun (k : Fin r) (i : Fin p) => if (k : ℕ) = i then Real.sin (θ i) else 0)
    (diagonal fun k : Fin r => if (k : ℕ) < p then Real.cos (θ k) else 1)

variable {p r}

/-- The cosine–sine matrix is orthogonal. -/
theorem csMatrix_transpose_mul_self (θ : ℕ → ℝ) : (csMatrix p r θ)ᵀ * csMatrix p r θ = 1 := by
  rw [csMatrix, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · ext i i'
    simp only [diagonal_transpose, Matrix.add_apply, diagonal_mul_diagonal, diagonal_apply,
      Matrix.mul_apply, transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_fin_ite_val_eq, Matrix.one_apply]
    have hcs : ∀ x : ℝ, Real.cos x * Real.cos x + Real.sin x * Real.sin x = 1 := fun x => by
      nlinarith [Real.cos_sq_add_sin_sq x]
    split_ifs <;> simp_all [Fin.ext_iff]
  · ext i k
    simp only [diagonal_transpose, Matrix.add_apply, diagonal_mul, mul_diagonal,
      transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.zero_apply]
    by_cases h : (i : ℕ) = k
    · have hkp : (k : ℕ) < p := h ▸ i.isLt
      simp only [h, k.isLt, hkp, ite_true]
      ring
    · simp [h, Ne.symm h]
  · ext k i
    simp only [diagonal_transpose, Matrix.add_apply, diagonal_mul, mul_diagonal,
      transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Matrix.zero_apply]
    by_cases h : (i : ℕ) = k
    · have hkp : (k : ℕ) < p := h ▸ i.isLt
      simp only [h, k.isLt, hkp, ite_true]
      ring
    · simp [h, Ne.symm h]
  · ext k k'
    simp only [diagonal_transpose, Matrix.add_apply, diagonal_mul_diagonal, diagonal_apply,
      Matrix.mul_apply, transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero, neg_mul,
      mul_neg]
    rw [sum_fin_ite_val_eq, Matrix.one_apply]
    have hcs : ∀ x : ℝ, Real.sin x * Real.sin x + Real.cos x * Real.cos x = 1 := fun x => by
      nlinarith [Real.cos_sq_add_sin_sq x]
    split_ifs <;> simp_all [Fin.ext_iff]
    omega

omit [DecidableEq m] [Fintype n] in
/-- The diagonal of a Gram matrix `Nᵀ N` is nonnegative. -/
theorem transpose_mul_self_diag_nonneg {N : Matrix m n ℝ} {μ : n → ℝ} (hN : Nᵀ * N = diagonal μ)
    (j : n) : 0 ≤ μ j := by
  have := congrFun (congrFun hN j) j
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq] at this
  rw [← this]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- An orthogonal matrix of the form `[[1, B], [0, D]]` is block diagonal. -/
theorem eq_zero_of_fromBlocks_one_transpose_mul {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (h : (fromBlocks (1 : Matrix m m ℝ) B 0 D)ᵀ * fromBlocks (1 : Matrix m m ℝ) B 0 D = 1) :
    B = 0 ∧ Dᵀ * D = 1 := by
  rw [fromBlocks_transpose, fromBlocks_multiply,
    show (1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm] at h
  simp only [transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
    Matrix.mul_zero, fromBlocks_inj] at h
  obtain ⟨-, hB, -, hD⟩ := h
  refine ⟨hB, ?_⟩
  rw [hB, Matrix.mul_zero, zero_add] at hD
  exact hD

theorem fromBlocks_diag_transpose_mul {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) : (fromBlocks A 0 0 B)ᵀ * fromBlocks A 0 0 B = 1 := by
  rw [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
  simp [hA, hB]

theorem fromBlocks_diag_mul_transpose {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) : fromBlocks A 0 0 B * (fromBlocks A 0 0 B)ᵀ = 1 :=
  mul_eq_one_comm.mp (fromBlocks_diag_transpose_mul hA hB)

/-- The cosine–sine decomposition when `p ≤ r`. -/
theorem exists_cosineSine_of_le {p r : ℕ} (hpr : p ≤ r)
    (R : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ) (hR : Rᵀ * R = 1) :
    ∃ (LA MA : Matrix (Fin p) (Fin p) ℝ) (LB MB : Matrix (Fin r) (Fin r) ℝ) (θ : ℕ → ℝ),
      LAᵀ * LA = 1 ∧ MAᵀ * MA = 1 ∧ LBᵀ * LB = 1 ∧ MBᵀ * MB = 1 ∧
      R = fromBlocks LA 0 0 LB * csMatrix p r θ * fromBlocks MA 0 0 MB := by
  set X := R.toBlocks₁₁
  set Z := R.toBlocks₁₂
  set Y := R.toBlocks₂₁
  set W := R.toBlocks₂₂
  have hRb : R = fromBlocks X Z Y W := (fromBlocks_toBlocks R).symm
  have hXY : Xᵀ * X + Yᵀ * Y = 1 := by
    have h := hR
    rw [hRb, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
    exact h.1
  have hH : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  obtain ⟨O, μ, hO, hHO⟩ := exists_orthogonal_mul_eq_mul_diagonal hH
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hN1 : (X * O)ᵀ * (X * O) = diagonal μ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hHO, ← Matrix.mul_assoc, hO,
      Matrix.one_mul]
  have hN2 : (Y * O)ᵀ * (Y * O) = diagonal (1 - μ) := by
    have hYY : Yᵀ * Y = 1 - Xᵀ * X := by rw [← hXY]; abel
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hYY, Matrix.sub_mul, hHO,
      Matrix.one_mul, Matrix.mul_sub, hO, ← Matrix.mul_assoc, hO, Matrix.one_mul]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hμ0 : ∀ j, 0 ≤ μ j := transpose_mul_self_diag_nonneg hN1
  have hμ1 : ∀ j, μ j ≤ 1 := fun j => by
    have := transpose_mul_self_diag_nonneg hN2 j
    simp only [Pi.sub_apply, Pi.one_apply] at this
    linarith
  obtain ⟨LA, hLA, hXO⟩ :=
    exists_orthogonal_mul_eq_of_transpose_mul_eq_diagonal (X * O) Function.injective_id hN1
  obtain ⟨LB, hLB, hYO⟩ := exists_orthogonal_mul_eq_of_transpose_mul_eq_diagonal (Y * O)
    (Fin.castLE_injective hpr) hN2
  set θ : ℕ → ℝ := fun k => if h : k < p then Real.arccos √(μ ⟨k, h⟩) else 0 with hθ
  have hcos : ∀ j : Fin p, Real.cos (θ j) = √(μ j) := fun j => by
    simp only [hθ, dite_eq_left j.isLt, Fin.eta]
    exact Real.cos_arccos (by linarith [Real.sqrt_nonneg (μ j)])
      (Real.sqrt_le_one.mpr (hμ1 j))
  have hsin : ∀ j : Fin p, Real.sin (θ j) = √((1 - μ) j) := fun j => by
    simp only [hθ, dite_eq_left j.isLt, Fin.eta, Real.sin_arccos, Real.sq_sqrt (hμ0 j),
      Pi.sub_apply, Pi.one_apply]
  set L := fromBlocks LA 0 0 LB with hLdef
  set M := fromBlocks O 0 0 (1 : Matrix (Fin r) (Fin r) ℝ) with hMdef
  set C := csMatrix p r θ with hCdef
  have hL : Lᵀ * L = 1 := fromBlocks_diag_transpose_mul hLA hLB
  have hL' : L * Lᵀ = 1 := mul_eq_one_comm.mp hL
  have hM : Mᵀ * M = 1 := fromBlocks_diag_transpose_mul hO (by simp)
  have hM' : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  have hC : Cᵀ * C = 1 := csMatrix_transpose_mul_self θ
  have hC' : C * Cᵀ = 1 := mul_eq_one_comm.mp hC
  have hEA : LAᵀ * (X * O) = C.toBlocks₁₁ := by
    rw [hXO, ← Matrix.mul_assoc, hLA, Matrix.one_mul, hCdef, csMatrix, toBlocks_fromBlocks₁₁]
    ext i j
    simp only [of_apply, id, diagonal_apply]
    split_ifs with h h'
    · subst h; rw [hcos]
    · exact absurd (h ▸ i.isLt.trans_le hpr) h'
    · rfl
  have hEB : LBᵀ * (Y * O) = C.toBlocks₂₁ := by
    rw [hYO, ← Matrix.mul_assoc, hLB, Matrix.one_mul, hCdef, csMatrix, toBlocks_fromBlocks₂₁]
    ext k j
    simp only [of_apply, Fin.ext_iff, Fin.val_castLE]
    split_ifs with h
    · rw [hsin]
    · rfl
  set Rh := Lᵀ * R * M with hRhdef
  have hRh : Rh = fromBlocks C.toBlocks₁₁ (LAᵀ * Z) C.toBlocks₂₁ (LBᵀ * W) := by
    rw [← hEA, ← hEB, hRhdef, hLdef, hMdef, hRb, fromBlocks_transpose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  set Q := Cᵀ * Rh with hQdef
  set C11 := C.toBlocks₁₁
  set C12 := C.toBlocks₁₂
  set C21 := C.toBlocks₂₁
  set C22 := C.toBlocks₂₂
  have hCeq : C = fromBlocks C11 C12 C21 C22 := (fromBlocks_toBlocks C).symm
  have hQb : Q = fromBlocks 1 (C11ᵀ * (LAᵀ * Z) + C21ᵀ * (LBᵀ * W)) 0
      (C12ᵀ * (LAᵀ * Z) + C22ᵀ * (LBᵀ * W)) := by
    have hCb := hC
    rw [hCeq, fromBlocks_transpose, fromBlocks_multiply,
      show (1 : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ) = fromBlocks 1 0 0 1 from
        fromBlocks_one.symm, fromBlocks_inj] at hCb
    rw [hQdef, hRh, hCeq, fromBlocks_transpose, fromBlocks_multiply, hCb.1, hCb.2.2.1]
  have hQQ : Qᵀ * Q = 1 := by
    rw [hQdef, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc C,
      hC', Matrix.one_mul, hRhdef, transpose_mul, transpose_mul, transpose_transpose]
    calc Mᵀ * (Rᵀ * L) * (Lᵀ * R * M) = Mᵀ * (Rᵀ * (L * Lᵀ) * R) * M := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hL', Matrix.mul_one, hR, Matrix.mul_one, hM]
  rw [hQb] at hQQ
  obtain ⟨hQ12, hQ22⟩ := eq_zero_of_fromBlocks_one_transpose_mul hQQ
  refine ⟨LA, Oᵀ, LB, _, θ, hLA, by rw [transpose_transpose, hO'], hLB, hQ22, ?_⟩
  have hCQ : C * Q = Rh := by rw [hQdef, ← Matrix.mul_assoc, hC', Matrix.one_mul]
  have hR' : R = L * Rh * Mᵀ := by
    rw [hRhdef]
    calc R = (L * Lᵀ) * R * (M * Mᵀ) := by rw [hL', hM', Matrix.one_mul, Matrix.mul_one]
      _ = L * (Lᵀ * R * M) * Mᵀ := by simp only [Matrix.mul_assoc]
  rw [hR', ← hCQ, hQb, hQ12, hMdef, fromBlocks_transpose, Matrix.mul_assoc L C,
    Matrix.mul_assoc L, Matrix.mul_assoc C, fromBlocks_multiply]
  simp

/-- Exchanging the two blocks turns `csMatrix r p θ` into `csMatrix p r (-θ)`. -/
theorem csMatrix_submatrix_swap (θ : ℕ → ℝ) :
    (csMatrix r p θ).submatrix Sum.swap Sum.swap = csMatrix p r fun k => -θ k := by
  rw [csMatrix, csMatrix, fromBlocks_submatrix_sum_swap_sum_swap]
  congr 1
  · ext i j
    simp [diagonal_apply]
  · ext i k
    simp only [of_apply, Real.sin_neg, neg_neg]
    split_ifs with h
    · rw [h]
    · rfl
  · ext k i
    simp only [of_apply, Real.sin_neg]
    split_ifs with h
    · rw [h]
    · rfl
  · ext i j
    simp [diagonal_apply]

theorem transpose_mul_self_submatrix_swap {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {R : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hR : Rᵀ * R = 1) :
    (R.submatrix Sum.swap Sum.swap)ᵀ * R.submatrix Sum.swap Sum.swap = 1 := by
  rw [transpose_submatrix]
  have := submatrix_mul_equiv Rᵀ R Sum.swap (Equiv.sumComm n m) Sum.swap
  simp only [Equiv.sumComm_apply] at this
  rw [this, hR]
  exact submatrix_one_equiv (Equiv.sumComm n m)

/-- **Real cosine–sine decomposition.** Every orthogonal `R` on `ℝ^p ⊕ ℝ^r` factors as
`(L_A ⊕ L_B) · CS(θ) · (M_A ⊕ M_B)` with orthogonal blocks and the cosine–sine matrix
`csMatrix p r θ`, which rotates the planes `(e_{A,j}, e_{B,j})`, `j < min(p, r)`. -/
theorem exists_cosineSine {p r : ℕ} (R : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ)
    (hR : Rᵀ * R = 1) :
    ∃ (LA MA : Matrix (Fin p) (Fin p) ℝ) (LB MB : Matrix (Fin r) (Fin r) ℝ) (θ : ℕ → ℝ),
      LAᵀ * LA = 1 ∧ MAᵀ * MA = 1 ∧ LBᵀ * LB = 1 ∧ MBᵀ * MB = 1 ∧
      R = fromBlocks LA 0 0 LB * csMatrix p r θ * fromBlocks MA 0 0 MB := by
  rcases le_total p r with hpr | hrp
  · exact exists_cosineSine_of_le hpr R hR
  · obtain ⟨LB, MB, LA, MA, θ, hLB, hMB, hLA, hMA, h⟩ :=
      exists_cosineSine_of_le hrp _ (transpose_mul_self_submatrix_swap hR)
    refine ⟨LA, MA, LB, MB, fun k => -θ k, hLA, hMA, hLB, hMB, ?_⟩
    have hR' : R = (R.submatrix Sum.swap Sum.swap).submatrix Sum.swap Sum.swap := by
      ext (i | i) (j | j) <;> rfl
    rw [hR', h, ← csMatrix_submatrix_swap]
    rw [← submatrix_mul_equiv _ _ _ (Equiv.sumComm (Fin p) (Fin r)) _,
      ← submatrix_mul_equiv _ _ _ (Equiv.sumComm (Fin p) (Fin r)) _]
    simp

section Reflection

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The reflection `x ↦ x - 2 (v ⬝ x)/(v ⬝ v) v` in the hyperplane orthogonal to `v`
(the identity for `v = 0`). -/
noncomputable def reflMatrix (v : k → ℝ) : Matrix k k ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

/-- `reflMatrix` is the matrix of Mathlib's reflection in the hyperplane `(ℝ v)ᗮ`. -/
theorem toEuclideanCLM_reflMatrix (v : EuclideanSpace ℝ k) (y : EuclideanSpace ℝ k) :
    toEuclideanCLM (𝕜 := ℝ) (reflMatrix (WithLp.ofLp v)) y =
      (Submodule.span ℝ {v})ᗮ.reflection y := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hn : (‖v‖ : ℝ) ^ 2 = WithLp.ofLp v ⬝ᵥ WithLp.ofLp v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hi : inner ℝ v y = WithLp.ofLp v ⬝ᵥ WithLp.ofLp y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [RCLike.ofReal_real_eq_id, id, hn, hi]
  rw [← WithLp.toLp_ofLp (p := 2) y, toEuclideanCLM_toLp]
  ext i
  simp only [reflMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  simp
  ring

/-- **Cartan–Dieudonné, matrix form.** Every orthogonal matrix is a product of reflection
matrices. -/
theorem mem_closure_range_reflMatrix {O : Matrix k k ℝ} (hO : Oᵀ * O = 1) :
    O ∈ Submonoid.closure (Set.range (reflMatrix (k := k))) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hst : star O = Oᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hu : toEuclideanCLM (𝕜 := ℝ) O ∈ unitary (EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ k) := by
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, hst, hO, hO', map_one]
    exact ⟨rfl, rfl⟩
  set φ := Unitary.linearIsometryEquiv ⟨_, hu⟩
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  have key : ∀ (l : List (EuclideanSpace ℝ k)) (x : EuclideanSpace ℝ k),
      (l.map fun v => (Submodule.span ℝ {v})ᗮ.reflection).prod x =
        toEuclideanCLM (𝕜 := ℝ) (l.map fun v => reflMatrix (WithLp.ofLp v)).prod x := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons v l ih =>
      intro x
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul,
        LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, ← toEuclideanCLM_reflMatrix]
      rfl
  have hφ : ∀ x, φ x = toEuclideanCLM (𝕜 := ℝ) O x := fun x => rfl
  have hOeq : O = (l.map fun v => reflMatrix (WithLp.ofLp v)).prod := by
    apply (toEuclideanCLM (n := k) (𝕜 := ℝ)).injective
    ext1 x
    exact (hφ x).symm.trans ((congrArg (fun f => f x) hl).trans (key l x))
  rw [hOeq]
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hM
  exact Submonoid.subset_closure ⟨_, rfl⟩

end Reflection

end NLQC.Math
