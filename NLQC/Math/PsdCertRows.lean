module

public import NLQC.Math.PsdCertificate

@[expose] public section

/-!
# The integer positive-semidefiniteness checker on row lists

A variant of `NLQC.Math.PsdCert.check` for a matrix given by its rows (a list of integer lists):
the residual rows are computed by walking the matrix row and the factor rows together
(`PsdCert.rowER`), so no entry is looked up by index, and symmetry is checked against a structural
transpose (`PsdCert.transposeR`). Soundness (`PsdCert.posSemidef_of_checkRows`) reduces to
`PsdCert.posSemidef_of_check` for `N i j = (rows.getD i []).getD j 0`. The row checks can be split
into chunks (`PsdCert.rowsOkR_append`), so that large matrices are checked by several kernel
declarations.
-/

namespace NLQC.Math.PsdCert

open Matrix
open scoped ComplexOrder

/-- The residual row `j ↦ t x_j - ⟨u, w_j⟩` along the matrix row `x` and the factor rows `w`. -/
def rowER (t : ℤ) (u : List ℤ) : List ℤ → List (List ℤ) → List ℤ
  | x :: xs, w :: ws => (t * x - dot u w) :: rowER t u xs ws
  | _, _ => []

/-- Diagonal dominance of the residual rows `i, i + 1, …` (matrix rows and factor rows in step). -/
def rowsOkR (t : ℤ) (d : List ℤ) (all : List (List ℤ)) :
    ℕ → List (List ℤ) → List (List ℤ) → Bool
  | i, x :: xs, w :: ws =>
    (let e := rowER t (wmul d w) x all
     decide (offAbs i e ≤ e.getD i 0)) && rowsOkR t d all (i + 1) xs ws
  | _, _, _ => true

/-- The first entries of the rows (zero for an empty row). -/
def headsR (rows : List (List ℤ)) : List ℤ := rows.map fun r => r.headD 0

/-- The rows without their first entries. -/
def tailsR (rows : List (List ℤ)) : List (List ℤ) := rows.map List.tail

/-- The first `k` columns of a row list. -/
def transposeR : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | k + 1, rows => headsR rows :: transposeR k (tailsR rows)

/-- **The row-list certificate check**: `n` rows of length `n`, symmetric, scale `t > 0`, weights
`d ≥ 0`, `n` factor rows, and diagonally dominant residual rows. -/
def checkRows (n : ℕ) (rows : List (List ℤ)) (t : ℕ) (d : List ℤ) (ws : List (List ℤ)) : Bool :=
  decide (0 < t) && d.all (fun x => decide (0 ≤ x)) && decide (ws.length = n) &&
    decide (rows.length = n) && rows.all (fun r => decide (r.length = n)) &&
    decide (transposeR n rows = rows) && rowsOkR t d ws 0 rows ws

/-! ### Soundness -/

theorem getD_headsR (rows : List (List ℤ)) (i : ℕ) :
    (headsR rows).getD i 0 = (rows.getD i []).getD 0 0 := by
  induction rows generalizing i with
  | nil => simp [headsR]
  | cons r rs ih =>
    cases i with
    | zero => cases r <;> simp [headsR]
    | succ i => simpa [headsR] using ih i

theorem getD_tailsR (rows : List (List ℤ)) (i j : ℕ) :
    ((tailsR rows).getD i []).getD j 0 = (rows.getD i []).getD (j + 1) 0 := by
  induction rows generalizing i with
  | nil => simp [tailsR]
  | cons r rs ih =>
    cases i with
    | zero => cases r <;> simp [tailsR]
    | succ i => simpa [tailsR] using ih i

theorem getD_transposeR : ∀ (k : ℕ) (rows : List (List ℤ)) (i j : ℕ), j < k →
    ((transposeR k rows).getD j []).getD i 0 = (rows.getD i []).getD j 0
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, rows, i, j, h => by
    cases j with
    | zero =>
      simp only [transposeR, List.getD_cons_zero]
      exact getD_headsR rows i
    | succ j =>
      simp only [transposeR, List.getD_cons_succ]
      rw [getD_transposeR k (tailsR rows) i j (by omega), getD_tailsR]

/-- The matrix of a row list. -/
def ofRows (rows : List (List ℤ)) (i j : ℕ) : ℤ := (rows.getD i []).getD j 0

theorem rowER_drop (t : ℤ) (u row : List ℤ) (i : ℕ) :
    ∀ (ws : List (List ℤ)) (j₀ : ℕ), (row.drop j₀).length = ws.length →
      rowER t u (row.drop j₀) ws = rowE (fun _ j => row.getD j 0) t i u j₀ ws
  | [], j₀, h => by
    have : row.drop j₀ = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    rw [this]
    rfl
  | w :: ws, j₀, h => by
    have hlt : j₀ < row.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at h
      simp at h
    rw [List.drop_eq_getElem_cons hlt, rowER, rowE, List.getD_eq_getElem _ _ hlt]
    congr 1
    refine rowER_drop t u row i ws (j₀ + 1) ?_
    simp only [List.length_drop, List.length_cons] at h ⊢
    omega

theorem rowER_eq (t : ℤ) (u row : List ℤ) (i : ℕ) (ws : List (List ℤ))
    (h : row.length = ws.length) :
    rowER t u row ws = rowE (fun _ j => row.getD j 0) t i u 0 ws := by
  simpa using rowER_drop t u row i ws 0 (by simpa using h)

theorem rowE_congr_row (N N' : ℕ → ℕ → ℤ) (t : ℤ) (i : ℕ) (u : List ℤ)
    (h : ∀ j, N i j = N' i j) : ∀ (j₀ : ℕ) (ws : List (List ℤ)),
      rowE N t i u j₀ ws = rowE N' t i u j₀ ws
  | _, [] => rfl
  | j₀, w :: ws => by rw [rowE, rowE, h, rowE_congr_row N N' t i u h (j₀ + 1) ws]

theorem rowsOk_of_rowsOkR (t : ℤ) (d : List ℤ) (all : List (List ℤ)) (n : ℕ)
    (hall : all.length = n) :
    ∀ (i₀ : ℕ) (rows ws : List (List ℤ)), rows.length = ws.length →
      (∀ r ∈ rows, r.length = n) → rowsOkR t d all i₀ rows ws = true →
      ∀ (N : ℕ → ℕ → ℤ), (∀ k j, k < rows.length → N (i₀ + k) j = (rows.getD k []).getD j 0) →
        rowsOk N t d all i₀ ws = true
  | _, [], [], _, _, _, _, _ => rfl
  | i₀, x :: xs, w :: ws, hl, hrl, h, N, hN => by
    rw [rowsOkR, Bool.and_eq_true] at h
    rw [rowsOk, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have hx : x.length = all.length := by rw [hall]; exact hrl x (by simp)
      have e1 := rowER_eq t (wmul d w) x i₀ all hx
      have e2 := rowE_congr_row (fun _ j => x.getD j 0) N t i₀ (wmul d w)
        (fun j => by simpa using (hN 0 j (by simp)).symm) 0 all
      rw [← e2, ← e1]
      exact h.1
    · refine rowsOk_of_rowsOkR t d all n hall (i₀ + 1) xs ws (by simpa using hl)
        (fun r hr => hrl r (by simp [hr])) h.2 N fun k j hk => ?_
      rw [show i₀ + 1 + k = i₀ + (k + 1) by omega, hN (k + 1) j (by simp; omega)]
      rfl
  | _, [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _, _, _ => by simp at hl

/-- **Soundness of the row-list checker**: the matrix of the rows, cast to any `RCLike` field,
is positive semidefinite. -/
theorem posSemidef_of_checkRows {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {rows : List (List ℤ)} {t : ℕ}
    {d : List ℤ} {ws : List (List ℤ)} (h : checkRows n rows t d ws = true) :
    (Matrix.of fun i j : Fin n => (ofRows rows i j : 𝕜)).PosSemidef := by
  simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ht, hd⟩, hws⟩, hrl⟩, hrow⟩, htr⟩, hok⟩ := h
  refine posSemidef_of_check (N := ofRows rows) (t := t) (d := d) (ws := ws) ?_
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨ht, hd⟩, hws⟩, ?_⟩, ?_⟩
  · simp only [symmOk, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i hi j hj
    have := getD_transposeR n rows j i hi
    rw [htr] at this
    simp only [ofRows]
    exact this
  · exact rowsOk_of_rowsOkR t d ws n hws 0 rows ws (by rw [hrl, hws]) hrow hok (ofRows rows)
      fun k j _ => by simp [ofRows]

/-- **Splitting the row checks**: the rows `i, …` of `xs ++ xs'` (with factor rows `ws ++ ws'`,
`|xs| = |ws|`). -/
theorem rowsOkR_append (t : ℤ) (d : List ℤ) (all : List (List ℤ)) :
    ∀ (i : ℕ) (xs xs' ws ws' : List (List ℤ)), xs.length = ws.length →
      rowsOkR t d all i (xs ++ xs') (ws ++ ws') =
        (rowsOkR t d all i xs ws && rowsOkR t d all (i + xs.length) xs' ws')
  | i, [], xs', [], ws', _ => by simp [rowsOkR]
  | i, x :: xs, xs', w :: ws, ws', h => by
    simp only [List.cons_append, rowsOkR, List.length_cons]
    rw [rowsOkR_append t d all (i + 1) xs xs' ws ws' (by simpa using h), Bool.and_assoc,
      show i + 1 + xs.length = i + (xs.length + 1) by omega]
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h

/-- **The row checks in chunks of `c` rows.** -/
theorem rowsOkR_of_chunks (t : ℤ) (d : List ℤ) (all : List (List ℤ)) (c : ℕ) :
    ∀ (m i : ℕ) (xs ws : List (List ℤ)), xs.length = ws.length → xs.length ≤ c * m →
      (∀ k < m, rowsOkR t d all (i + c * k) ((xs.drop (c * k)).take c)
        ((ws.drop (c * k)).take c) = true) →
      rowsOkR t d all i xs ws = true := by
  intro m
  induction m with
  | zero =>
    intro i xs ws _ hl _
    have h0 : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst h0
    rfl
  | succ m ih =>
    intro i xs ws hxw hl h
    rw [← List.take_append_drop c xs, ← List.take_append_drop c ws,
      rowsOkR_append t d all i _ _ _ _ (by simp [hxw]), Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    by_cases hc : c ≤ xs.length
    · rw [List.length_take_of_le hc]
      refine ih (i + c) (xs.drop c) (ws.drop c) (by simp [hxw])
        (by simp; rw [Nat.mul_succ] at hl; omega) fun k hk => ?_
      have := h (k + 1) (by omega)
      have e1 : ∀ l : List (List ℤ), List.drop (c * k) (List.drop c l) =
          List.drop (c * (k + 1)) l := by
        intro l
        rw [List.drop_drop]
        congr 1
        ring
      rwa [e1, e1, show i + c + c * k = i + c * (k + 1) by ring]
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
      rfl

/-- **The checker from its head and its row chunks.** -/
theorem checkRows_of_chunks (n : ℕ) (rows : List (List ℤ)) (t : ℕ) (d : List ℤ)
    (ws : List (List ℤ)) (c m : ℕ)
    (hhead : (decide (0 < t) && d.all (fun x => decide (0 ≤ x)) && decide (ws.length = n) &&
      decide (rows.length = n) && rows.all (fun r => decide (r.length = n)) &&
      decide (transposeR n rows = rows)) = true)
    (hlen : n ≤ c * m)
    (hrows : ∀ k < m, rowsOkR t d ws (c * k) ((rows.drop (c * k)).take c)
      ((ws.drop (c * k)).take c) = true) :
    checkRows n rows t d ws = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨⟨⟨⟨_, _⟩, hws⟩, hrl⟩, _⟩, _⟩ := hhead
  have h := rowsOkR_of_chunks t d ws c m 0 rows ws (by rw [hrl, hws]) (by omega)
    fun k hk => by rw [zero_add]; exact hrows k hk
  unfold checkRows
  rw [h]
  simp_all

end NLQC.Math.PsdCert
