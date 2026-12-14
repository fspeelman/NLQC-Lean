module

public import NLQC.Papers.AsadiCulfMay.RankBound

@[expose] public section

/-!
# Asadi–Culf–May: equality, greater-than and set disjointness
-/

namespace NLQC.Papers.AsadiCulfMay

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC

/-! ### Rank of support patterns -/

section Patterns

/-- Equality. -/
def eqFn (X : Type) [DecidableEq X] (x y : X) : Bool := decide (x = y)

/-- Greater-than-or-equal on `Fin N` (the paper's `GT`). -/
def gtFn (N : ℕ) (x y : Fin N) : Bool := decide (y ≤ x)

/-- Set disjointness of `x, y ⊆ [n]` (indicator vectors). -/
def disjFn (n : ℕ) (x y : Fin n → Fin 2) : Bool := decide (∀ i, x i = 0 ∨ y i = 0)

theorem rank_eqPattern {X : Type} [Fintype X] [DecidableEq X] {G : Matrix X X ℝ}
    (h0 : ∀ x y, eqFn X x y = false → G x y = 0) (h1 : ∀ x y, eqFn X x y = true → 0 < G x y) :
    G.rank = Fintype.card X := by
  have hG : G = diagonal fun x => G x x := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [h0 x y (by simp [eqFn, hxy]), diagonal_apply_ne _ hxy]
  rw [hG, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun x =>
    (h1 x x (by simp [eqFn])).ne')

theorem rank_gtPattern {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (h0 : ∀ x y, gtFn N x y = false → G x y = 0) (h1 : ∀ x y, gtFn N x y = true → 0 < G x y) :
    G.rank = N := by
  rw [← rank_transpose, NLQC.Math.rank_eq_card_of_upperTriangular (G := Gᵀ), Fintype.card_fin]
  · intro i j hji
    exact h0 j i (by simp [gtFn, hji])
  · intro i
    exact (h1 i i (by simp [gtFn])).ne'

/-- The pattern of `¬GT` (`x < y`) has rank at least `N - 1`. -/
theorem rank_notGtPattern_ge {M : ℕ} {G : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (h0 : ∀ x y, gtFn (M + 1) x y = true → G x y = 0)
    (h1 : ∀ x y, gtFn (M + 1) x y = false → 0 < G x y) : M ≤ G.rank := by
  have hsub : (G.submatrix Fin.castSucc Fin.succ).rank = M := by
    rw [NLQC.Math.rank_eq_card_of_upperTriangular, Fintype.card_fin]
    · intro i j hji
      refine h0 _ _ ?_
      simp only [gtFn, decide_eq_true_eq, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_le_of_lt hji
    · intro i
      refine (h1 _ _ ?_).ne'
      simp [gtFn, Fin.le_def]
  calc M = _ := hsub.symm
    _ ≤ G.rank := rank_submatrix_le _ _ _

/-- **Erratum**: the pattern of `¬GT` is never full rank (column `y = 0` vanishes). -/
theorem rank_notGt_le {M : ℕ} {G : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ}
    (h0 : ∀ x y, gtFn (M + 1) x y = true → G x y = 0) : G.rank ≤ M := by
  classical
  have hG : G = G * diagonal fun j : Fin (M + 1) => if j = 0 then (0 : ℝ) else 1 := by
    ext x y
    rw [mul_diagonal]
    by_cases hy : y = 0
    · subst hy
      rw [h0 x 0 (by simp [gtFn])]
      simp
    · simp [hy]
  rw [hG]
  refine (rank_mul_le_right _ _).trans (le_of_eq ?_)
  rw [rank_diagonal]
  have : Fintype.card {j : Fin (M + 1) // (if j = 0 then (0 : ℝ) else 1) ≠ 0} =
      Fintype.card {j : Fin (M + 1) // j ≠ 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun j => by by_cases hj : j = 0 <;> simp [hj])
  rw [this, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp

/-- Complement of a subset of `[n]`. -/
def complFin2 (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun z i := 1 - z i
  invFun z i := 1 - z i
  left_inv z := by funext i; exact sub_sub_cancel 1 (z i)
  right_inv z := by funext i; exact sub_sub_cancel 1 (z i)

theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem rank_disjPattern {n : ℕ} {G : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℝ}
    (h0 : ∀ x y, disjFn n x y = false → G x y = 0) (h1 : ∀ x y, disjFn n x y = true → 0 < G x y) :
    G.rank = 2 ^ n := by
  let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) := finFunctionFinEquiv
  set H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ := G.submatrix e.symm (e.symm.trans (complFin2 n))
    with hH
  -- `G x (z^c) ≠ 0` exactly when `x ⊆ z`, and `⊆` is monotone in the binary encoding
  have hmono : ∀ x z : Fin n → Fin 2, (∀ i, x i ≤ z i) → (e x : ℕ) ≤ e z := by
    intro x z hxz
    simp only [e, finFunctionFinEquiv_apply]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Fin.le_def.mp (hxz i))
  have hdisj : ∀ x z : Fin n → Fin 2, disjFn n x (complFin2 n z) = true ↔ ∀ i, x i ≤ z i := by
    intro x z
    unfold disjFn
    rw [decide_eq_true_iff]
    simp only [complFin2, Equiv.coe_fn_mk]
    refine forall_congr' fun i => ?_
    rcases fin2_cases (x i) with hx | hx <;> rcases fin2_cases (z i) with hz | hz <;>
      simp [hx, hz]
  have hrank : H.rank = 2 ^ n := by
    rw [NLQC.Math.rank_eq_card_of_upperTriangular, Fintype.card_fin]
    · intro a b hba
      simp only [hH, submatrix_apply, Equiv.trans_apply]
      refine h0 _ _ (Bool.eq_false_iff.mpr ?_)
      intro hc
      rw [hdisj] at hc
      have := hmono _ _ hc
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hba (not_lt.mpr this)
    · intro a
      simp only [hH, submatrix_apply, Equiv.trans_apply]
      exact (h1 _ _ ((hdisj (e.symm a) (e.symm a)).mpr fun i => le_rfl)).ne'
  rw [← hrank, hH, rank_submatrix]

end Patterns

/-! ### Lower bounds -/

section Bounds

theorem logb_div_four_mono {R R' : ℕ} {L : ℝ} (hR : 0 < R) (hle : R ≤ R')
    (h : Real.logb 2 R' / 4 ≤ L) : Real.logb 2 R / 4 ≤ L := by
  have := Real.logb_le_logb_of_le (b := 2) one_lt_two (by exact_mod_cast hR)
    (show (R : ℝ) ≤ R' by exact_mod_cast hle)
  linarith

theorem card_bits (n : ℕ) : (Fintype.card (Fin n → Fin 2) : ℝ) = 2 ^ n := by
  simp

theorem logb_card_bits (n : ℕ) : Real.logb 2 (Fintype.card (Fin n → Fin 2)) = n := by
  rw [card_bits, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **`FR₀(EQ) ≥ ¼ log₂ |X|`** (Section 5; `n/4` on `n`-bit strings, `FR0_eq_bits`). -/
theorem FR0_eq {P : ControlledNLQC X X (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (eqFn X) 0 (1 / 20)) :
    Real.logb 2 (Fintype.card X) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := rankBound hP
  rwa [rank_eqPattern (G := P.routeStructureMatrix) (fun x y hf => (h1 x y).mpr hf)
    (fun x y hf => lt_of_le_of_ne (P.routeStructure_nonneg x y)
      (fun h => by rw [((h1 x y).mp h.symm)] at hf; exact Bool.false_ne_true hf))] at h2

theorem FR0_eq_bits {n : ℕ} {P : ControlledNLQC (Fin n → Fin 2) (Fin n → Fin 2) (Fin 2) Unit
    (Fin 2) (Fin 2)} (hP : IsRouteRootFidelity P (eqFn _) 0 (1 / 20)) :
    (n : ℝ) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have := FR0_eq hP
  rwa [logb_card_bits] at this

/-- **`FR₁(NEQ) ≥ ¼ log₂ |X|`** (from `eq:rankboundnegation`). -/
theorem FR1_neq {P : ControlledNLQC X X (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (fun x y => !eqFn X x y) (1 / 20) 0) :
    Real.logb 2 (Fintype.card X) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := rankBoundNegation hP
  rwa [rank_eqPattern (G := P.swapRoles.routeStructureMatrix)
    (fun x y hf => (h1 x y).mpr (by simpa using hf))
    (fun x y hf => lt_of_le_of_ne (P.swapRoles.routeStructure_nonneg x y)
      (fun h => by have := (h1 x y).mp h.symm; simp_all))] at h2

/-- **`pFBB84(EQ) ≥ ¼ (log₂ |X| - 1)`** (from `eq:fBB84bound`). -/
theorem pFBB84_eq {P : ControlledNLQC X X (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsBB84Correct P (eqFn X) 0 0) :
    (Real.logb 2 (Fintype.card X) - 1) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := fBB84Bound hP (by norm_num)
  rwa [rank_eqPattern (G := P.bb84StructureMatrix) (fun x y hf => (h1 x y).mpr hf)
    (fun x y hf => lt_of_le_of_ne (P.bb84Structure_nonneg x y)
      (fun h => by rw [((h1 x y).mp h.symm)] at hf; exact Bool.false_ne_true hf))] at h2

/-- **`FR₀(GT) ≥ ¼ log₂ N`** (Section 5, `GT(x, y) = [x ≥ y]` on `Fin N`). -/
theorem FR0_gt {N : ℕ} {P : ControlledNLQC (Fin N) (Fin N) (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (gtFn N) 0 (1 / 20)) :
    Real.logb 2 N / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := rankBound hP
  rwa [rank_gtPattern (G := P.routeStructureMatrix) (fun x y hf => (h1 x y).mpr hf)
    (fun x y hf => lt_of_le_of_ne (P.routeStructure_nonneg x y)
      (fun h => by rw [((h1 x y).mp h.symm)] at hf; exact Bool.false_ne_true hf))] at h2

/-- **`pFBB84(GT) ≥ ¼ (log₂ N - 1)`**. -/
theorem pFBB84_gt {N : ℕ} {P : ControlledNLQC (Fin N) (Fin N) (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsBB84Correct P (gtFn N) 0 0) :
    (Real.logb 2 N - 1) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := fBB84Bound hP (by norm_num)
  rwa [rank_gtPattern (G := P.bb84StructureMatrix) (fun x y hf => (h1 x y).mpr hf)
    (fun x y hf => lt_of_le_of_ne (P.bb84Structure_nonneg x y)
      (fun h => by rw [((h1 x y).mp h.symm)] at hf; exact Bool.false_ne_true hf))] at h2

/-- **`FR₁(GT)`, corrected**: `FR₁(GT) ≥ ¼ log₂ (N - 1)` on `Fin N`, `N = M + 1` (the printed
`n/4` relies on the false claim that `¬GT` is full rank, `rank_notGt_le`). -/
theorem FRone_gt {M : ℕ} {P : ControlledNLQC (Fin (M + 1)) (Fin (M + 1)) (Fin 2) Unit (Fin 2)
    (Fin 2)} (hP : IsRouteRootFidelity P (gtFn (M + 1)) (1 / 20) 0) :
    Real.logb 2 M / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := rankBoundNegation hP
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · have hM : (M : ℝ) = 0 := by exact_mod_cast h0
    rw [hM, Real.logb_zero, zero_div]
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast P.one_le_schmidtRank_resource)
  refine logb_div_four_mono hpos (rank_notGtPattern_ge (G := P.swapRoles.routeStructureMatrix)
    (fun x y hf => (h1 x y).mpr hf) fun x y hf => lt_of_le_of_ne
      (P.swapRoles.routeStructure_nonneg x y) fun h => ?_) h2
  have := (h1 x y).mp h.symm
  rw [hf] at this
  exact Bool.false_ne_true this

/-- **`FR₀(DISJ) ≥ n/4`** (Section 5, set disjointness on `{0,1}ⁿ`). -/
theorem FR0_disj {n : ℕ} {P : ControlledNLQC (Fin n → Fin 2) (Fin n → Fin 2) (Fin 2) Unit
    (Fin 2) (Fin 2)} (hP : IsRouteRootFidelity P (disjFn n) 0 (1 / 20)) :
    (n : ℝ) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := rankBound hP
  rw [rank_disjPattern (G := P.routeStructureMatrix) (fun x y hf => (h1 x y).mpr hf)
    (fun x y hf => lt_of_le_of_ne (P.routeStructure_nonneg x y)
      (fun h => by rw [((h1 x y).mp h.symm)] at hf; exact Bool.false_ne_true hf))] at h2
  push_cast at h2
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2

/-- **`pFBB84(DISJ) ≥ (n - 1)/4`**. -/
theorem pFBB84_disj {n : ℕ} {P : ControlledNLQC (Fin n → Fin 2) (Fin n → Fin 2) (Fin 2) Unit
    (Fin 2) (Fin 2)} (hP : IsBB84Correct P (disjFn n) 0 0) :
    ((n : ℝ) - 1) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := fBB84Bound hP (by norm_num)
  rw [rank_disjPattern (G := P.bb84StructureMatrix) (fun x y hf => (h1 x y).mpr hf)
    (fun x y hf => lt_of_le_of_ne (P.bb84Structure_nonneg x y)
      (fun h => by rw [((h1 x y).mp h.symm)] at hf; exact Bool.false_ne_true hf))] at h2
  push_cast at h2
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2

/-- **`FR₁(INT) ≥ n/4`** for set intersection `INT = ¬DISJ`. -/
theorem FR1_int {n : ℕ} {P : ControlledNLQC (Fin n → Fin 2) (Fin n → Fin 2) (Fin 2) Unit
    (Fin 2) (Fin 2)} (hP : IsRouteRootFidelity P (fun x y => !disjFn n x y) (1 / 20) 0) :
    (n : ℝ) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := rankBoundNegation hP
  rw [rank_disjPattern (G := P.swapRoles.routeStructureMatrix)
    (fun x y hf => (h1 x y).mpr (by simpa using hf))
    (fun x y hf => lt_of_le_of_ne (P.swapRoles.routeStructure_nonneg x y)
      (fun h => by have := (h1 x y).mp h.symm; simp_all))] at h2
  push_cast at h2
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2

end Bounds

end NLQC.Papers.AsadiCulfMay
