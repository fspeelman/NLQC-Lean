module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Adjacent two-level (Givens) decomposition of `SU(d)`
-/

namespace NLQC.Math

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ## Two-level unitaries on adjacent coordinates -/

/-- The isometry `ℂ² → ℂ^d`, `e_k ↦ e_{i+k}` (for `i + 2 ≤ d`). -/
def givensEmb (d i : ℕ) : Matrix (Fin d) (Fin 2) ℂ :=
  of fun a k => if a.val = i + k.val then 1 else 0

/-- The two-level unitary `1 + E (U − 1) Eᴴ`: the block `U` on the coordinates `i, i + 1`. -/
def adjTwoLevel (d i : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  1 + givensEmb d i * (U - 1) * (givensEmb d i)ᴴ

theorem givensEmb_conjTranspose_mul_self {d i : ℕ} (h : i + 2 ≤ d) :
    (givensEmb d i)ᴴ * givensEmb d i = 1 := by
  ext k l
  have hk := k.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + k.val, by omega⟩]
  · simp only [conjTranspose_apply, givensEmb, of_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · have : ¬ (k.val = l.val) := fun h' => hkl (Fin.ext h')
      simp [hkl, this]
  · intro a _ ha
    have : ¬ (a.val = i + k.val) := fun h' => ha (Fin.ext h')
    simp [conjTranspose_apply, givensEmb, this]
  · simp

theorem adjTwoLevel_one (d i : ℕ) : adjTwoLevel d i 1 = 1 := by
  simp [adjTwoLevel]

theorem adjTwoLevel_mul {d i : ℕ} (h : i + 2 ≤ d) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    adjTwoLevel d i (U * V) = adjTwoLevel d i U * adjTwoLevel d i V := by
  have hE := givensEmb_conjTranspose_mul_self h
  have key : givensEmb d i * (U - 1) * (givensEmb d i)ᴴ * (givensEmb d i * (V - 1) *
      (givensEmb d i)ᴴ) = givensEmb d i * ((U - 1) * (V - 1)) * (givensEmb d i)ᴴ := by
    calc _ = givensEmb d i * (U - 1) * ((givensEmb d i)ᴴ * givensEmb d i) * (V - 1) *
          (givensEmb d i)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e : U * V - 1 = (U - 1) + (V - 1) + (U - 1) * (V - 1) := by noncomm_ring
  simp only [adjTwoLevel]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, key, e, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  abel

theorem adjTwoLevel_conjTranspose (d i : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjTwoLevel d i U)ᴴ = adjTwoLevel d i Uᴴ := by
  simp only [adjTwoLevel, conjTranspose_add, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_sub, Matrix.mul_assoc]

theorem adjTwoLevel_mem_unitaryGroup {d i : ℕ} (h : i + 2 ≤ d) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) : adjTwoLevel d i U ∈ unitaryGroup (Fin d) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, adjTwoLevel_conjTranspose,
    ← adjTwoLevel_mul h, ← star_eq_conjTranspose, (mem_unitaryGroup_iff').mp hU,
    adjTwoLevel_one]

theorem det_adjTwoLevel {d i : ℕ} (h : i + 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjTwoLevel d i U).det = U.det := by
  rw [adjTwoLevel, det_one_add_mul_comm, ← Matrix.mul_assoc, givensEmb_conjTranspose_mul_self h,
    Matrix.one_mul, add_sub_cancel]

theorem adjTwoLevel_mem_specialUnitaryGroup {d i : ℕ} (h : i + 2 ≤ d)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    adjTwoLevel d i U ∈ specialUnitaryGroup (Fin d) ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hU ⊢
  exact ⟨adjTwoLevel_mem_unitaryGroup h hU.1, by rw [det_adjTwoLevel h, hU.2]⟩

theorem adjTwoLevel_sub (d i : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    adjTwoLevel d i U - adjTwoLevel d i V =
      givensEmb d i * (U - V) * (givensEmb d i)ᴴ := by
  simp only [adjTwoLevel, add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
    sub_sub_sub_cancel_right]

/-- `adjTwoLevel d i U * E = E * U`. -/
theorem adjTwoLevel_mul_givensEmb {d i : ℕ} (h : i + 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    adjTwoLevel d i U * givensEmb d i = givensEmb d i * U := by
  rw [adjTwoLevel, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    givensEmb_conjTranspose_mul_self h, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
    add_sub_cancel]

/-! ## Operator norms -/

section Norm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A matrix with `Aᴴ A = 1` (an isometry) has operator norm at most one. -/
theorem norm_le_one_of_conjTranspose_mul_self_eq_one {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) :
    ‖A‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have := l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at this
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  have := l2_opNorm_conjTranspose_mul_self A
  rw [hA] at this
  nlinarith [norm_nonneg A]

theorem norm_le_one_of_mem_unitaryGroup' {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    ‖U‖ ≤ 1 :=
  norm_le_one_of_conjTranspose_mul_self_eq_one (by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hU)

theorem norm_list_prod_le_one {α : Type*} (l : List α) (U : α → Matrix n n ℂ)
    (hU : ∀ a ∈ l, ‖U a‖ ≤ 1) : ‖(l.map U).prod‖ ≤ 1 := by
  induction l with
  | nil =>
    have := l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at this
    simp only [List.map_nil, List.prod_nil]
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    refine (l2_opNorm_mul _ _).trans ?_
    have h1 := hU a List.mem_cons_self
    have h2 := ih fun b hb => hU b (List.mem_cons_of_mem a hb)
    nlinarith [norm_nonneg (U a), norm_nonneg (l.map U).prod]

/-- **Hybrid argument** ([Bernstein–Vazirani], [HRC, Lemma 4]): for contractions, the
products of two lists differ by at most the sum of the differences of their factors. -/
theorem norm_list_prod_sub_le {α : Type*} (l : List α) (U V : α → Matrix n n ℂ)
    (hU : ∀ a ∈ l, ‖U a‖ ≤ 1) (hV : ∀ a ∈ l, ‖V a‖ ≤ 1) :
    ‖(l.map U).prod - (l.map V).prod‖ ≤ (l.map fun a => ‖U a - V a‖).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hPU := norm_list_prod_le_one l U fun b hb => hU b (List.mem_cons_of_mem a hb)
    have hVa := hV a List.mem_cons_self
    have ih' := ih (fun b hb => hU b (List.mem_cons_of_mem a hb))
      (fun b hb => hV b (List.mem_cons_of_mem a hb))
    have e : U a * (l.map U).prod - V a * (l.map V).prod =
        (U a - V a) * (l.map U).prod + V a * ((l.map U).prod - (l.map V).prod) := by
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := l2_opNorm_mul (U a - V a) (l.map U).prod
    have h2 := l2_opNorm_mul (V a) ((l.map U).prod - (l.map V).prod)
    nlinarith [norm_nonneg (U a - V a), norm_nonneg ((l.map U).prod - (l.map V).prod),
      norm_nonneg (V a), norm_nonneg (l.map U).prod]

end Norm

theorem norm_adjTwoLevel_sub_le {d i : ℕ} (h : i + 2 ≤ d) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖adjTwoLevel d i U - adjTwoLevel d i V‖ ≤ ‖U - V‖ := by
  have hE := norm_le_one_of_conjTranspose_mul_self_eq_one (givensEmb_conjTranspose_mul_self h)
  have hEs : ‖(givensEmb d i)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hE
  rw [adjTwoLevel_sub]
  refine (l2_opNorm_mul _ _).trans ?_
  have h1 := l2_opNorm_mul (givensEmb d i) (U - V)
  nlinarith [norm_nonneg (givensEmb d i), norm_nonneg (U - V),
    norm_nonneg (givensEmb d i * (U - V)), norm_nonneg (givensEmb d i)ᴴ]

/-! ## Action on basis vectors -/

theorem givensEmb_mulVec_single {d i : ℕ} (h : i + 2 ≤ d) (k : Fin 2) :
    givensEmb d i *ᵥ Pi.single k 1 = Pi.single ⟨i + k.val, by have := k.isLt; omega⟩ 1 := by
  ext a
  rw [mulVec_single_one]
  simp only [col_apply, givensEmb, of_apply, Pi.single_apply, Fin.ext_iff]

theorem conjTranspose_givensEmb_mulVec_single {d i : ℕ} {a : Fin d}
    (ha : a.val < i ∨ i + 2 ≤ a.val) : (givensEmb d i)ᴴ *ᵥ Pi.single a 1 = 0 := by
  ext k
  have hk := k.isLt
  have : ¬ (a.val = i + k.val) := by omega
  rw [mulVec_single_one]
  simp [col_apply, conjTranspose_apply, givensEmb, this]

/-- A two-level unitary fixes the basis vectors outside its block. -/
theorem adjTwoLevel_mulVec_single_of_notMem {d i : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    {a : Fin d} (ha : a.val < i ∨ i + 2 ≤ a.val) :
    adjTwoLevel d i U *ᵥ Pi.single a 1 = Pi.single a 1 := by
  rw [adjTwoLevel, add_mulVec, one_mulVec, ← mulVec_mulVec,
    conjTranspose_givensEmb_mulVec_single ha, mulVec_zero, add_zero]

theorem adjTwoLevel_mulVec_givensEmb_mulVec {d i : ℕ} (h : i + 2 ≤ d)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ) :
    adjTwoLevel d i U *ᵥ (givensEmb d i *ᵥ y) = givensEmb d i *ᵥ (U *ᵥ y) := by
  rw [mulVec_mulVec, mulVec_mulVec, adjTwoLevel_mul_givensEmb h]

theorem mulVec_single_zero_fin_two (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U *ᵥ Pi.single 0 1 = U 0 0 • Pi.single 0 1 + U 1 0 • Pi.single 1 1 := by
  ext k
  fin_cases k <;> simp

theorem mulVec_single_one_fin_two (U : Matrix (Fin 2) (Fin 2) ℂ) :
    U *ᵥ Pi.single 1 1 = U 0 1 • Pi.single 0 1 + U 1 1 • Pi.single 1 1 := by
  ext k
  fin_cases k <;> simp

/-- `adjTwoLevel d i U e_i = U₀₀ e_i + U₁₀ e_{i+1}`. -/
theorem adjTwoLevel_mulVec_single_left {d i : ℕ} (h : i + 2 ≤ d)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    adjTwoLevel d i U *ᵥ Pi.single ⟨i, by omega⟩ 1 =
      U 0 0 • Pi.single ⟨i, by omega⟩ 1 + U 1 0 • Pi.single ⟨i + 1, by omega⟩ 1 := by
  have e0 := givensEmb_mulVec_single h 0
  have e1 := givensEmb_mulVec_single h 1
  simp only [Fin.val_zero, add_zero, Fin.val_one] at e0 e1
  rw [← e0, adjTwoLevel_mulVec_givensEmb_mulVec h, mulVec_single_zero_fin_two, mulVec_add,
    mulVec_smul, mulVec_smul, e0, e1]

/-- `adjTwoLevel d i U e_{i+1} = U₀₁ e_i + U₁₁ e_{i+1}`. -/
theorem adjTwoLevel_mulVec_single_right {d i : ℕ} (h : i + 2 ≤ d)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    adjTwoLevel d i U *ᵥ Pi.single ⟨i + 1, by omega⟩ 1 =
      U 0 1 • Pi.single ⟨i, by omega⟩ 1 + U 1 1 • Pi.single ⟨i + 1, by omega⟩ 1 := by
  have e0 := givensEmb_mulVec_single h 0
  have e1 := givensEmb_mulVec_single h 1
  simp only [Fin.val_zero, add_zero, Fin.val_one] at e0 e1
  rw [← e1, adjTwoLevel_mulVec_givensEmb_mulVec h, mulVec_single_one_fin_two, mulVec_add,
    mulVec_smul, mulVec_smul, e0, e1]

theorem givensEmb_conjTranspose_eq_transpose (d i : ℕ) :
    (givensEmb d i)ᴴ = (givensEmb d i)ᵀ := by
  ext k a
  simp only [conjTranspose_apply, transpose_apply, givensEmb, of_apply]
  split_ifs <;> simp

theorem adjTwoLevel_transpose (d i : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjTwoLevel d i U)ᵀ = adjTwoLevel d i Uᵀ := by
  simp only [adjTwoLevel, transpose_add, transpose_one, transpose_mul, transpose_sub,
    Matrix.mul_assoc, givensEmb_conjTranspose_eq_transpose, transpose_transpose]

theorem single_vecMul_adjTwoLevel_of_notMem {d i : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    {a : Fin d} (ha : a.val < i ∨ i + 2 ≤ a.val) :
    Pi.single a 1 ᵥ* adjTwoLevel d i U = Pi.single a 1 := by
  rw [← mulVec_transpose, adjTwoLevel_transpose, adjTwoLevel_mulVec_single_of_notMem _ ha]

/-- Row form: `e_iᵀ adjTwoLevel d i U = U₀₀ e_iᵀ + U₀₁ e_{i+1}ᵀ`. -/
theorem single_vecMul_adjTwoLevel_left {d i : ℕ} (h : i + 2 ≤ d)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Pi.single ⟨i, by omega⟩ 1 ᵥ* adjTwoLevel d i U =
      U 0 0 • Pi.single ⟨i, by omega⟩ 1 + U 0 1 • Pi.single ⟨i + 1, by omega⟩ 1 := by
  rw [← mulVec_transpose, adjTwoLevel_transpose, adjTwoLevel_mulVec_single_left h]
  rfl

/-- Row form: `e_{i+1}ᵀ adjTwoLevel d i U = U₁₀ e_iᵀ + U₁₁ e_{i+1}ᵀ`. -/
theorem single_vecMul_adjTwoLevel_right {d i : ℕ} (h : i + 2 ≤ d)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Pi.single ⟨i + 1, by omega⟩ 1 ᵥ* adjTwoLevel d i U =
      U 1 0 • Pi.single ⟨i, by omega⟩ 1 + U 1 1 • Pi.single ⟨i + 1, by omega⟩ 1 := by
  rw [← mulVec_transpose, adjTwoLevel_transpose, adjTwoLevel_mulVec_single_right h]
  rfl

theorem list_prod_mulVec_eq_of_forall {n : Type*} [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℂ)) (x : n → ℂ) (h : ∀ M ∈ l, M *ᵥ x = x) : l.prod *ᵥ x = x := by
  induction l with
  | nil => simp
  | cons M l ih =>
    rw [List.prod_cons, ← mulVec_mulVec, ih fun N hN => h N (List.mem_cons_of_mem M hN),
      h M List.mem_cons_self]

theorem vecMul_list_prod_eq_of_forall {n : Type*} [Fintype n] [DecidableEq n]
    (l : List (Matrix n n ℂ)) (x : n → ℂ) (h : ∀ M ∈ l, x ᵥ* M = x) : x ᵥ* l.prod = x := by
  induction l with
  | nil => simp
  | cons M l ih =>
    rw [List.prod_cons, ← vecMul_vecMul, h M List.mem_cons_self,
      ih fun N hN => h N (List.mem_cons_of_mem M hN)]

/-! ## Chains and the decomposition -/

/-- The chain `∏_{j=d-2}^{i} adjTwoLevel d j (g j)` (inner product of [Yu, `eqn62`] in the
corrected, decreasing order), read left to right. -/
def givensChain (d : ℕ) (g : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (i : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((List.range' i (d - 1 - i)).reverse.map fun j => adjTwoLevel d j (g j)).prod

/-- The corrected-order Givens product `∏_{i=0}^{d-2} ∏_{j=d-2}^{i} adjTwoLevel d j (G i j)`. -/
def givensProduct (d : ℕ) (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((List.range (d - 1)).map fun i => givensChain d (G i) i).prod

theorem givensChain_succ {d i : ℕ} (h : i + 2 ≤ d) (g : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    givensChain d g i = givensChain d g (i + 1) * adjTwoLevel d i (g i) := by
  rw [givensChain, givensChain, show d - 1 - i = (d - 1 - (i + 1)) + 1 by omega,
    List.range'_succ, List.reverse_cons, List.map_append, List.prod_append]
  simp

theorem givensChain_congr {d i : ℕ} {g g' : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ j, i ≤ j → g j = g' j) : givensChain d g i = givensChain d g' i := by
  rw [givensChain, givensChain]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_reverse, List.mem_range'_1] at hj
  rw [h j hj.1]

theorem givensChain_mem_specialUnitaryGroup {d i : ℕ} {g : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hg : ∀ j, g j ∈ specialUnitaryGroup (Fin 2) ℂ) :
    givensChain d g i ∈ specialUnitaryGroup (Fin d) ℂ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
  rw [List.mem_reverse, List.mem_range'_1] at hj
  exact adjTwoLevel_mem_specialUnitaryGroup (by omega) (hg j)

theorem givensProduct_mem_specialUnitaryGroup {d : ℕ} {G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ i j, G i j ∈ specialUnitaryGroup (Fin 2) ℂ) :
    givensProduct d G ∈ specialUnitaryGroup (Fin d) ℂ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hM
  exact givensChain_mem_specialUnitaryGroup (hG i)

theorem givensChain_mulVec_single_of_lt {d i : ℕ} (g : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    {a : Fin d} (ha : a.val < i) : givensChain d g i *ᵥ Pi.single a 1 = Pi.single a 1 := by
  refine list_prod_mulVec_eq_of_forall _ _ fun M hM => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
  rw [List.mem_reverse, List.mem_range'_1] at hj
  exact adjTwoLevel_mulVec_single_of_notMem _ (Or.inl (by omega))

theorem single_vecMul_givensChain_of_lt {d i : ℕ} (g : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    {a : Fin d} (ha : a.val < i) : Pi.single a 1 ᵥ* givensChain d g i = Pi.single a 1 := by
  refine vecMul_list_prod_eq_of_forall _ _ fun M hM => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
  rw [List.mem_reverse, List.mem_range'_1] at hj
  exact single_vecMul_adjTwoLevel_of_notMem _ (Or.inl (by omega))

/-- The `SU(2)` matrix with first column `(x, y)`. -/
def su2OfColumn (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x, -star y; y, star x]

theorem su2OfColumn_mem_specialUnitaryGroup {x y : ℂ}
    (h : Complex.normSq x + Complex.normSq y = 1) :
    su2OfColumn x y ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hc : (starRingEnd ℂ) x * x + (starRingEnd ℂ) y * y = 1 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h
    simpa only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
      using this
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [su2OfColumn, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] <;>
      first | linear_combination hc | ring
  · rw [su2OfColumn, det_fin_two_of]
    simp only [Complex.star_def]
    linear_combination hc

theorem sum_normSq_single {d : ℕ} (b : Fin d) :
    ∑ a, Complex.normSq ((Pi.single b (1 : ℂ) : Fin d → ℂ) a) = 1 := by
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [hab]
  · simp

/-- **Column step**: the chain `∏_{j=d-2}^{i} adjTwoLevel d j (g j)` maps `e_i` to any unit
vector supported on the coordinates `≥ i`, with all blocks in `SU(2)`. -/
theorem exists_givensChain_mulVec_single {d : ℕ} :
    ∀ (n i : ℕ) (hi : i + n + 2 = d) (v : Fin d → ℂ), ∑ a, Complex.normSq (v a) = 1 →
      (∀ a : Fin d, a.val < i → v a = 0) →
      ∃ g : ℕ → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, g j ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
        givensChain d g i *ᵥ Pi.single ⟨i, by omega⟩ 1 = v := by
  intro n
  induction n with
  | zero =>
    intro i hi v hv hv0
    have hi0 : i < d := by omega
    have hi1 : i + 1 < d := by omega
    have hsum : Complex.normSq (v ⟨i, hi0⟩) + Complex.normSq (v ⟨i + 1, hi1⟩) = 1 := by
      have hsub : ∑ a, Complex.normSq (v a) = ∑ a ∈ ({⟨i, hi0⟩, ⟨i + 1, hi1⟩} :
          Finset (Fin d)), Complex.normSq (v a) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
        have : a.val < i := by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at ha
          omega
        simp [hv0 a this]
      rw [hsub, Finset.sum_pair (by simp [Fin.ext_iff])] at hv
      exact hv
    refine ⟨fun _ => su2OfColumn (v ⟨i, hi0⟩) (v ⟨i + 1, hi1⟩),
      fun _ => su2OfColumn_mem_specialUnitaryGroup hsum, ?_⟩
    have hc : givensChain d (fun _ => su2OfColumn (v ⟨i, hi0⟩) (v ⟨i + 1, hi1⟩)) i =
        adjTwoLevel d i (su2OfColumn (v ⟨i, hi0⟩) (v ⟨i + 1, hi1⟩)) := by
      rw [givensChain, show d - 1 - i = 1 by omega]
      simp
    rw [hc, adjTwoLevel_mulVec_single_left (by omega)]
    ext a
    by_cases h1 : a.val = i
    · have ha : a = ⟨i, hi0⟩ := Fin.ext h1
      subst ha
      simp [Fin.ext_iff, su2OfColumn]
    · by_cases h2 : a.val = i + 1
      · have ha : a = ⟨i + 1, hi1⟩ := Fin.ext h2
        subst ha
        simp [Fin.ext_iff, su2OfColumn]
      · simp [Fin.ext_iff, h1, h2, hv0 a (by omega)]
  | succ n ih =>
    intro i hi v hv hv0
    have hi0 : i < d := by omega
    have hi1 : i + 1 < d := by omega
    set vi := v ⟨i, hi0⟩ with hvi
    set u : Fin d → ℂ := fun a => if a.val = i then 0 else v a with hu
    have hsplit : ∀ a, Complex.normSq (v a) =
        (if a = (⟨i, hi0⟩ : Fin d) then Complex.normSq vi else 0) + Complex.normSq (u a) := by
      intro a
      by_cases ha : a.val = i
      · have ha' : a = ⟨i, hi0⟩ := Fin.ext ha
        subst ha'
        simp [hu, vi]
      · have : a ≠ ⟨i, hi0⟩ := fun h => ha (by rw [h])
        simp [hu, ha, this]
    have hsumu : Complex.normSq vi + ∑ a, Complex.normSq (u a) = 1 := by
      rw [← hv, Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib,
        Finset.sum_ite_eq']
      simp
    have hu0 : 0 ≤ ∑ a, Complex.normSq (u a) :=
      Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
    set r := Real.sqrt (∑ a, Complex.normSq (u a)) with hr
    have hr2 : r ^ 2 = ∑ a, Complex.normSq (u a) := Real.sq_sqrt hu0
    set w : Fin d → ℂ := if r = 0 then Pi.single ⟨i + 1, hi1⟩ 1 else ((r : ℂ)⁻¹) • u
      with hw
    have hwn : ∑ a, Complex.normSq (w a) = 1 := by
      by_cases hr0 : r = 0
      · simp only [hw, hr0, ↓reduceIte]
        exact sum_normSq_single _
      · simp only [hw, hr0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
          ← Finset.mul_sum, Complex.normSq_inv, Complex.normSq_ofReal, ← hr2]
        field_simp
    have hw0 : ∀ a : Fin d, a.val < i + 1 → w a = 0 := by
      intro a ha
      by_cases hr0 : r = 0
      · have hne : a ≠ ⟨i + 1, hi1⟩ := fun h => by rw [h] at ha; simp at ha
        simp [hw, hr0, hne]
      · simp only [hw, hr0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hu]
        by_cases hai : a.val = i
        · simp [hai]
        · simp [hai, hv0 a (by omega)]
    obtain ⟨g', hg', hg'w⟩ := ih (i + 1) (by omega) w hwn hw0
    have hnorm : Complex.normSq vi + Complex.normSq (r : ℂ) = 1 := by
      rw [Complex.normSq_ofReal, ← pow_two, hr2, hsumu]
    refine ⟨Function.update g' i (su2OfColumn vi r), fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        exact su2OfColumn_mem_specialUnitaryGroup hnorm
      · simp only [Function.update_of_ne hj]
        exact hg' j
    · rw [givensChain_succ (by omega), Function.update_self,
        givensChain_congr (g' := g') fun j hj => Function.update_of_ne (by omega) _ _,
        ← mulVec_mulVec, adjTwoLevel_mulVec_single_left (by omega), mulVec_add, mulVec_smul,
        mulVec_smul, givensChain_mulVec_single_of_lt _ (by simp), hg'w]
      ext a
      by_cases ha : a.val = i
      · have ha' : a = ⟨i, hi0⟩ := Fin.ext ha
        subst ha'
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hw0 _ (by simp)]
        simp [vi, su2OfColumn]
      · have hsa : (Pi.single (⟨i, hi0⟩ : Fin d) (1 : ℂ) : Fin d → ℂ) a = 0 := by
          have : a ≠ ⟨i, hi0⟩ := fun h => ha (by rw [h])
          simp [this]
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hsa, smul_zero, zero_add]
        simp only [su2OfColumn, of_apply, cons_val', cons_val_zero, empty_val',
          cons_val_fin_one, cons_val_one, smul_eq_mul]
        by_cases hr0 : r = 0
        · have hu' : u a = 0 := by
            have h0 : ∑ b, Complex.normSq (u b) = 0 := by rw [← hr2, hr0]; ring
            have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg (u b)).mp
              h0 a (Finset.mem_univ a)
            exact Complex.normSq_eq_zero.mp this
          simp only [hu, ha, ↓reduceIte] at hu'
          rw [hu', hr0]
          simp
        · have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
          simp only [hw, hr0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hu, ha]
          field_simp

/-- If a unitary fixes `e_a`, its row `a` is `e_aᵀ`. -/
theorem apply_eq_of_mulVec_single_eq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) {a : Fin d} (ha : U *ᵥ Pi.single a 1 = Pi.single a 1)
    (b : Fin d) : U a b = if a = b then 1 else 0 := by
  have hcol : ∀ x, U x a = (Pi.single a (1 : ℂ) : Fin d → ℂ) x := fun x => by
    have := congrFun ha x
    rwa [mulVec_single_one, col_apply] at this
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').mp hU) a) b
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at h
  · rw [star_apply, hcol a, Pi.single_eq_same, star_one, one_mul] at h
    rw [h, Matrix.one_apply]
  · intro x _ hx
    rw [star_apply, hcol x, Pi.single_eq_of_ne hx, star_zero, zero_mul]
  · simp

theorem sum_normSq_apply_of_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (i : Fin d) : ∑ a, Complex.normSq (U a i) = 1 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').mp hU) i) i
  rw [Matrix.mul_apply, one_apply_eq] at h
  have : ((∑ a, Complex.normSq (U a i) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, star_apply]
    rfl
  exact_mod_cast this

/-- The elimination induction: a matrix in `SU(d)` fixing `e_a` for `a < i` is the product of
the chains `i, …, d − 2`. -/
theorem exists_givensChains_eq {d : ℕ} :
    ∀ (k i : ℕ), i + k + 1 = d → ∀ U ∈ specialUnitaryGroup (Fin d) ℂ,
      (∀ a : Fin d, a.val < i → U *ᵥ Pi.single a 1 = Pi.single a 1) →
      ∃ G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, G i j ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
        ((List.range' i k).map fun i' => givensChain d (G i') i').prod = U := by
  intro k
  induction k with
  | zero =>
    intro i hi U hU hfix
    refine ⟨fun _ _ => 1, fun _ _ => one_mem _, ?_⟩
    simp only [List.range'_zero, List.map_nil, List.prod_nil]
    rw [mem_specialUnitaryGroup_iff] at hU
    have hi0 : i < d := by omega
    set c := U ⟨i, hi0⟩ ⟨i, hi0⟩ with hcdef
    have hdiag : U = diagonal fun x => if x = ⟨i, hi0⟩ then c else 1 := by
      ext b a
      by_cases ha : a.val < i
      · have := congrFun (hfix a ha) b
        rw [mulVec_single_one, col_apply] at this
        have hai : a ≠ ⟨i, hi0⟩ := fun h => by rw [h] at ha; simp at ha
        rw [this, diagonal_apply]
        by_cases hab : b = a
        · subst hab; simp [hai]
        · simp [hab]
      · have ha' : a = ⟨i, hi0⟩ := Fin.ext (show a.val = i by have := a.isLt; omega)
        subst ha'
        by_cases hb : b.val < i
        · have hbne : b ≠ ⟨i, hi0⟩ := fun h => by rw [h] at hb; simp at hb
          rw [apply_eq_of_mulVec_single_eq hU.1 (hfix b hb), diagonal_apply]
          simp [hbne]
        · have hb' : b = ⟨i, hi0⟩ := Fin.ext (show b.val = i by have := b.isLt; omega)
          subst hb'
          simp [c]
    have hc : c = 1 := by
      have h2 := hU.2
      rw [hdiag, det_diagonal, Finset.prod_ite_eq'] at h2
      simpa using h2
    rw [hdiag, hc]
    ext b a
    simp [diagonal_apply, Matrix.one_apply]
  | succ k ih =>
    intro i hi U hU hfix
    have hi0 : i < d := by omega
    have hUu := (mem_specialUnitaryGroup_iff.mp hU).1
    obtain ⟨g, hg, hgv⟩ := exists_givensChain_mulVec_single k i (by omega)
      (fun a => U a ⟨i, hi0⟩) (sum_normSq_apply_of_mem_unitaryGroup hUu _) (fun a ha => by
        rw [apply_eq_of_mulVec_single_eq hUu (hfix a ha)]
        have : a ≠ ⟨i, hi0⟩ := fun h => by rw [h] at ha; simp at ha
        simp [this])
    have hc := givensChain_mem_specialUnitaryGroup (d := d) (i := i) hg
    have hcu := (mem_specialUnitaryGroup_iff.mp hc).1
    have hsc : star (givensChain d g i) * givensChain d g i = 1 := (mem_unitaryGroup_iff').mp hcu
    have hcv : givensChain d g i *ᵥ Pi.single ⟨i, hi0⟩ 1 = U *ᵥ Pi.single ⟨i, hi0⟩ 1 := by
      rw [hgv, mulVec_single_one]
      rfl
    have hstar : star (givensChain d g i) ∈ specialUnitaryGroup (Fin d) ℂ :=
      (star (⟨_, hc⟩ : specialUnitaryGroup (Fin d) ℂ)).2
    have hfix' : ∀ a : Fin d, a.val < i + 1 →
        (star (givensChain d g i) * U) *ᵥ Pi.single a 1 = Pi.single a 1 := by
      intro a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | ha
      · rw [← mulVec_mulVec, hfix a ha]
        conv_lhs => rw [← givensChain_mulVec_single_of_lt g ha]
        rw [mulVec_mulVec, hsc, one_mulVec]
      · have : a = ⟨i, hi0⟩ := Fin.ext ha
        subst this
        rw [← mulVec_mulVec, ← hcv, mulVec_mulVec, hsc, one_mulVec]
    obtain ⟨G', hG', hprod⟩ := ih (i + 1) (by omega) _ (mul_mem hstar hU) hfix'
    refine ⟨Function.update G' i g, fun i' j => ?_, ?_⟩
    · by_cases h : i' = i
      · subst h
        simp [hg]
      · simp [Function.update_of_ne h, hG']
    · rw [List.range'_succ, List.map_cons, List.prod_cons, Function.update_self,
        List.map_congr_left (g := fun i' => givensChain d (G' i') i') ?_, hprod,
        ← Matrix.mul_assoc, (mem_unitaryGroup_iff).mp hcu, Matrix.one_mul]
      intro i' hi'
      rw [List.mem_range'_1] at hi'
      rw [Function.update_of_ne (by omega)]

/-- **Givens decomposition of `SU(d)` in the corrected order.** Every `U ∈ SU(d)` is
`∏_{i=0}^{d-2} ∏_{j=d-2}^{i} adjTwoLevel d j (G i j)` with all `G i j ∈ SU(2)`. -/
theorem exists_givensProduct_eq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin d) ℂ) :
    ∃ G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, G i j ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      givensProduct d G = U := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun _ _ => 1, fun _ _ => one_mem _, Subsingleton.elim _ _⟩
  · obtain ⟨G, hG, h⟩ := exists_givensChains_eq (d - 1) 0 (by omega) U hU
      (fun a ha => absurd ha (by omega))
    exact ⟨G, hG, by rw [givensProduct, List.range_eq_range']; exact h⟩

/-- The Givens products with `SU(2)` blocks are exactly `SU(d)`. -/
theorem range_givensProduct (d : ℕ) :
    {U | ∃ G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, G i j ∈ specialUnitaryGroup (Fin 2) ℂ) ∧ givensProduct d G = U} =
      specialUnitaryGroup (Fin d) ℂ := by
  ext U
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact givensProduct_mem_specialUnitaryGroup hG
  · exact exists_givensProduct_eq

/-! ## The index list and the hybrid bound -/

/-- The factor indices `(i, j)` of `givensProduct d`, in product order. -/
def givensIndex (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d - 1)).flatMap fun i => (List.range' i (d - 1 - i)).reverse.map fun j => (i, j)

theorem prod_map_chains_eq_flatMap {d : ℕ} (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (L : List ℕ) :
    (L.map fun i => givensChain d (G i) i).prod =
      ((L.flatMap fun i => (List.range' i (d - 1 - i)).reverse.map fun j => (i, j)).map
        fun p => adjTwoLevel d p.2 (G p.1 p.2)).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append,
      givensChain, List.map_map]
    rfl

theorem givensProduct_eq_prod_givensIndex (d : ℕ) (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    givensProduct d G = ((givensIndex d).map fun p => adjTwoLevel d p.2 (G p.1 p.2)).prod :=
  prod_map_chains_eq_flatMap G _

theorem mem_givensIndex {d : ℕ} {p : ℕ × ℕ} (hp : p ∈ givensIndex d) :
    p.1 ≤ p.2 ∧ p.2 + 2 ≤ d := by
  rw [givensIndex, List.mem_flatMap] at hp
  obtain ⟨i, hi, hp⟩ := hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_reverse, List.mem_range'_1] at hj
  rw [List.mem_range] at hi
  exact ⟨hj.1, by omega⟩

/-- `givensIndex d` has `d(d − 1)/2` entries. -/
theorem length_givensIndex (d : ℕ) : (givensIndex d).length = d * (d - 1) / 2 := by
  have key : ∀ n, 2 * ((List.range n).map fun i => n - i).sum = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have : (List.range n).map ((fun i => n + 1 - i) ∘ Nat.succ) =
          (List.range n).map fun i => n - i :=
        List.map_congr_left fun i _ => by simp only [Function.comp_apply]; omega
      rw [this, Nat.sub_zero]
      nlinarith [ih]
  rw [givensIndex, List.length_flatMap]
  simp only [List.length_map, List.length_reverse, List.length_range']
  rcases d with _ | d
  · simp
  · have h := key d
    simp only [Nat.add_sub_cancel]
    refine (Nat.div_eq_of_eq_mul_left two_pos ?_).symm
    nlinarith [h]

theorem sum_map_lt_length_mul {α : Type*} {l : List α} (hl : l ≠ []) (f : α → ℝ) {δ : ℝ}
    (h : ∀ a ∈ l, f a < δ) : (l.map f).sum < l.length * δ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm _ δ]
    have ha := h a List.mem_cons_self
    rcases eq_or_ne l [] with rfl | hl'
    · simpa using ha
    · have := ih hl' fun b hb => h b (List.mem_cons_of_mem a hb)
      linarith

/-- **Hybrid bound for Givens products** (sum form). -/
theorem norm_givensProduct_sub_le_sum {d : ℕ} {G H : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ i j, G i j ∈ unitaryGroup (Fin 2) ℂ) (hH : ∀ i j, H i j ∈ unitaryGroup (Fin 2) ℂ) :
    ‖givensProduct d G - givensProduct d H‖ ≤
      ((givensIndex d).map fun p => ‖G p.1 p.2 - H p.1 p.2‖).sum := by
  rw [givensProduct_eq_prod_givensIndex, givensProduct_eq_prod_givensIndex]
  refine (norm_list_prod_sub_le _ _ _ (fun p hp => ?_) (fun p hp => ?_)).trans
    (List.sum_le_sum fun p hp => norm_adjTwoLevel_sub_le (mem_givensIndex hp).2 _ _)
  · exact norm_le_one_of_mem_unitaryGroup'
      (adjTwoLevel_mem_unitaryGroup (mem_givensIndex hp).2 (hG _ _))
  · exact norm_le_one_of_mem_unitaryGroup'
      (adjTwoLevel_mem_unitaryGroup (mem_givensIndex hp).2 (hH _ _))

/-- **Hybrid bound for Givens products**: blocks within `δ` give products within
`d(d − 1)/2 · δ` ([Yu, App. C], [HRC, Lemma 4]). -/
theorem norm_givensProduct_sub_le {d : ℕ} {G H : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ i j, G i j ∈ unitaryGroup (Fin 2) ℂ) (hH : ∀ i j, H i j ∈ unitaryGroup (Fin 2) ℂ)
    {δ : ℝ} (hδ : ∀ i j, ‖G i j - H i j‖ ≤ δ) :
    ‖givensProduct d G - givensProduct d H‖ ≤ ((d * (d - 1) / 2 : ℕ) : ℝ) * δ := by
  refine (norm_givensProduct_sub_le_sum hG hH).trans ?_
  have h := List.sum_le_length_nsmul ((givensIndex d).map fun p => ‖G p.1 p.2 - H p.1 p.2‖) δ
    fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact hδ _ _
  rwa [List.length_map, length_givensIndex, nsmul_eq_mul] at h

/-- Strict form of `norm_givensProduct_sub_le` (for `d ≥ 2`, so that there is a factor). -/
theorem norm_givensProduct_sub_lt {d : ℕ} (hd : 2 ≤ d) {G H : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ i j, G i j ∈ unitaryGroup (Fin 2) ℂ) (hH : ∀ i j, H i j ∈ unitaryGroup (Fin 2) ℂ)
    {δ : ℝ} (hδ : ∀ i j, ‖G i j - H i j‖ < δ) :
    ‖givensProduct d G - givensProduct d H‖ < ((d * (d - 1) / 2 : ℕ) : ℝ) * δ := by
  have hne : givensIndex d ≠ [] := by
    intro h
    have := length_givensIndex d
    rw [h, List.length_nil] at this
    have h2 : 2 * 1 ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
    omega
  refine (norm_givensProduct_sub_le_sum hG hH).trans_lt ?_
  rw [← length_givensIndex]
  exact sum_map_lt_length_mul hne _ fun p _ => hδ _ _

/-- **Nets of Givens products**: if every `V ∈ SU(2)` is within `δ` of a unitary in `S`, every
`U ∈ SU(d)` (`d ≥ 2`) is within `d(d − 1)/2 · δ` of a Givens product with all blocks in `S`. -/
theorem exists_givensProduct_near {d : ℕ} (hd : 2 ≤ d) {S : Set (Matrix (Fin 2) (Fin 2) ℂ)}
    (hS : S ⊆ unitaryGroup (Fin 2) ℂ) {δ : ℝ}
    (hnet : ∀ V ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ W ∈ S, ‖V - W‖ < δ)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ specialUnitaryGroup (Fin d) ℂ) :
    ∃ H : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, H i j ∈ S) ∧
      ‖U - givensProduct d H‖ < ((d * (d - 1) / 2 : ℕ) : ℝ) * δ := by
  obtain ⟨G, hG, rfl⟩ := exists_givensProduct_eq hU
  choose H hHS hH using fun i j => hnet (G i j) (hG i j)
  exact ⟨H, hHS, norm_givensProduct_sub_lt hd
    (fun i j => (mem_specialUnitaryGroup_iff.mp (hG i j)).1) (fun i j => hS (hHS i j)) hH⟩

/-- The `(0, 0)` entry of a Givens product is that of the block `G 0 0`, for `d ≥ 2`. -/
theorem givensProduct_apply_zero_zero {d : ℕ} (hd : 2 ≤ d)
    (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    givensProduct d G ⟨0, by omega⟩ ⟨0, by omega⟩ = G 0 0 0 0 := by
  have hl : List.range (d - 1) = 0 :: List.range' 1 (d - 2) := by
    rw [List.range_eq_range', show d - 1 = (d - 2) + 1 by omega, List.range'_succ]
  have hrest : ((List.range' 1 (d - 2)).map fun i => givensChain d (G i) i).prod *ᵥ
      Pi.single (⟨0, by omega⟩ : Fin d) 1 = Pi.single ⟨0, by omega⟩ 1 := by
    refine list_prod_mulVec_eq_of_forall _ _ fun M hM => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
    rw [List.mem_range'_1] at hi
    exact givensChain_mulVec_single_of_lt _ (by simp; omega)
  have hrow : Pi.single (⟨0, by omega⟩ : Fin d) 1 ᵥ* givensChain d (G 0) 1 =
      Pi.single ⟨0, by omega⟩ 1 := single_vecMul_givensChain_of_lt _ (by simp)
  have hentry : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      M ⟨0, by omega⟩ ⟨0, by omega⟩ =
        Pi.single (⟨0, by omega⟩ : Fin d) 1 ⬝ᵥ (M *ᵥ Pi.single ⟨0, by omega⟩ 1) := by
    intro M
    rw [single_one_dotProduct, mulVec_single_one, col_apply]
  rw [hentry (givensProduct d G), givensProduct, hl, List.map_cons, List.prod_cons,
    givensChain_succ (by omega), ← mulVec_mulVec, hrest, ← mulVec_mulVec, dotProduct_mulVec, hrow,
    adjTwoLevel_mulVec_single_left (by omega)]
  simp [dotProduct_add, dotProduct_smul]

end NLQC.Math
