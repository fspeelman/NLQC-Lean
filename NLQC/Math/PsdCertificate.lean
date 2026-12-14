module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Data.List.GetD
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Exact certificates for positive semidefiniteness
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

section DiagDominant

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

theorem re_star_mul_mul_ge (x y a : 𝕜) :
    -(‖a‖ * ((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2)) ≤ RCLike.re (star x * a * y) := by
  have h1 : |RCLike.re (star x * a * y)| ≤ ‖a‖ * (‖x‖ * ‖y‖) := by
    refine (RCLike.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_star]
    ring
  have h2 : ‖x‖ * ‖y‖ ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
  have := neg_abs_le (RCLike.re (star x * a * y))
  linarith

/-- **Diagonal dominance (Gershgorin)**: a Hermitian matrix whose diagonal dominates the sum of the
norms of the other entries of its row is positive semidefinite. -/
theorem posSemidef_of_diagDominant {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (h : ∀ i, ∑ j, (if j = i then 0 else ‖A i j‖) ≤ RCLike.re (A i i)) : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [RCLike.nonneg_iff]
  refine ⟨?_, hA.im_star_dotProduct_mulVec_self x⟩
  -- the lower bound for each term
  set g : n → n → ℝ := fun i j => if i = j then RCLike.re (A i i) * ‖x i‖ ^ 2 else
    -(‖A i j‖ * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2)) with hg
  have hterm : ∀ i j, g i j ≤ RCLike.re (star (x i) * A i j * x j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hr : star (x i) * A i i * x i = A i i * ((‖x i‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_pow, ← RCLike.conj_mul, RCLike.star_def]
        ring
      simp only [hg, ↓reduceIte, hr, RCLike.re_mul_ofReal, le_refl]
    · simp only [hg, hij, ↓reduceIte]
      exact re_star_mul_mul_ge _ _ _
  have hsum : RCLike.re (star x ⬝ᵥ (A *ᵥ x)) = ∑ i, ∑ j, RCLike.re (star (x i) * A i j * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  rw [hsum]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
  -- `Σ g ≥ 0`
  have hnorm : ∀ i j, ‖A j i‖ = ‖A i j‖ := fun i j => by
    rw [← hA.apply i j, norm_star]
  have hsplit : ∑ i, ∑ j, g i j = ∑ i, (RCLike.re (A i i) * ‖x i‖ ^ 2 -
      (∑ j, (if j = i then 0 else ‖A i j‖)) * ‖x i‖ ^ 2 / 2) -
      (∑ i, ∑ j, (if i = j then 0 else ‖A i j‖ * ‖x j‖ ^ 2)) / 2 := by
    have hg' : ∀ i j, g i j = (if i = j then RCLike.re (A i i) * ‖x i‖ ^ 2 else 0) -
        (if j = i then 0 else ‖A i j‖) * ‖x i‖ ^ 2 / 2 -
        (if i = j then 0 else ‖A i j‖ * ‖x j‖ ^ 2) / 2 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hg]
      · simp only [hg, hij, ↓reduceIte, Ne.symm hij]; ring
    simp only [hg', Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_div, Finset.sum_mul]
  have hswap : ∑ i, ∑ j, (if i = j then 0 else ‖A i j‖ * ‖x j‖ ^ 2) =
      ∑ i, (∑ j, (if j = i then 0 else ‖A i j‖)) * ‖x i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [hij]
    · simp only [hij, ↓reduceIte, hnorm]
  rw [hsplit, hswap, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  have := mul_le_mul_of_nonneg_right (h i) (sq_nonneg ‖x i‖)
  linarith

end DiagDominant

section Gram

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]

omit [Fintype n] in
/-- **Gram form**: `Σ_k d_k v_k v_kᴴ` with nonnegative weights is positive semidefinite. -/
theorem posSemidef_sum_smul_vecMulVec {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ k ∈ s, 0 ≤ d k) (v : ι → n → 𝕜) :
    (∑ k ∈ s, d k • vecMulVec (v k) (star (v k))).PosSemidef :=
  posSemidef_sum s fun k hk => (posSemidef_vecMulVec_self_star (v k)).smul (hd k hk)

/-- **Gram plus diagonally dominant residual**: if `t • M = G + E` with `t > 0`, `G` positive
semidefinite and `E` Hermitian and diagonally dominant, then `M` is positive semidefinite. -/
theorem posSemidef_of_smul_eq_add [DecidableEq n] {M G E : Matrix n n 𝕜} {t : ℝ} (ht : 0 < t)
    (hG : G.PosSemidef) (hE : E.IsHermitian)
    (hdom : ∀ i, ∑ j, (if j = i then 0 else ‖E i j‖) ≤ RCLike.re (E i i))
    (hM : t • M = G + E) : M.PosSemidef := by
  have h := hG.add (posSemidef_of_diagDominant hE hdom)
  rw [← hM] at h
  have := h.smul (inv_nonneg.mpr ht.le)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

end Gram

/-! ### The integer checker -/

namespace PsdCert

/-- `Σ_k a_k b_k` over the common length. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Entrywise product over the common length. -/
def wmul : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => a * b :: wmul as bs
  | _, _ => []

/-- The row `j ↦ t N i j - ⟨u, w_j⟩` over the rows `w_j`, `j = j₀, j₀ + 1, …`. -/
def rowE (N : ℕ → ℕ → ℤ) (t : ℤ) (i : ℕ) (u : List ℤ) : ℕ → List (List ℤ) → List ℤ
  | j, w :: ws => (t * N i j - dot u w) :: rowE N t i u (j + 1) ws
  | _, [] => []

/-- `Σ_j |e_j|`. -/
def absSum : List ℤ → ℤ
  | [] => 0
  | e :: es => (e.natAbs : ℤ) + absSum es

/-- `Σ_{j ≠ i} |e_j|` for a list `e` (indices from `0`). -/
def offAbs : ℕ → List ℤ → ℤ
  | _, [] => 0
  | 0, _ :: es => absSum es
  | k + 1, e :: es => (e.natAbs : ℤ) + offAbs k es

/-- Diagonal dominance of each row `i, i + 1, …` (the rows `w` drive the recursion). -/
def rowsOk (N : ℕ → ℕ → ℤ) (t : ℤ) (d : List ℤ) (all : List (List ℤ)) :
    ℕ → List (List ℤ) → Bool
  | i, w :: ws =>
    (let e := rowE N t i (wmul d w) 0 all
     decide (offAbs i e ≤ e.getD i 0)) && rowsOk N t d all (i + 1) ws
  | _, [] => true

/-- `N` is symmetric on `{0, …, n-1}`. -/
def symmOk (N : ℕ → ℕ → ℤ) (n : ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => decide (N i j = N j i)

/-- **The certificate check** for `N` on `{0, …, n-1}` with scale `t`, weights `d` and rows `ws`. -/
def check (n : ℕ) (N : ℕ → ℕ → ℤ) (t : ℕ) (d : List ℤ) (ws : List (List ℤ)) : Bool :=
  decide (0 < t) && d.all (fun x => decide (0 ≤ x)) && decide (ws.length = n) && symmOk N n &&
    rowsOk N t d ws 0 ws


/-! #### Soundness -/

theorem dot_eq_sum (a b : List ℤ) :
    dot a b = ∑ k ∈ Finset.range a.length, a.getD k 0 * b.getD k 0 := by
  induction a generalizing b with
  | nil => simp [dot]
  | cons x as ih =>
    cases b with
    | nil => simp [dot]
    | cons y bs =>
      rw [dot, ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem wmul_getD (a b : List ℤ) (k : ℕ) : (wmul a b).getD k 0 = a.getD k 0 * b.getD k 0 := by
  induction a generalizing b k with
  | nil => simp [wmul]
  | cons x as ih =>
    cases b with
    | nil => simp [wmul]
    | cons y bs =>
      cases k with
      | zero => simp [wmul]
      | succ k => simp only [wmul, List.getD_cons_succ, ih]

theorem length_wmul_le (a b : List ℤ) : (wmul a b).length ≤ a.length := by
  induction a generalizing b with
  | nil => simp [wmul]
  | cons x as ih =>
    cases b with
    | nil => simp [wmul]
    | cons y bs => simpa [wmul] using ih bs

/-- `⟨d ∘ w, v⟩ = Σ_{k < |d|} d_k w_k v_k`. -/
theorem dot_wmul (d w v : List ℤ) :
    dot (wmul d w) v = ∑ k ∈ Finset.range d.length, d.getD k 0 * w.getD k 0 * v.getD k 0 := by
  rw [dot_eq_sum]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (length_wmul_le d w)) ?_ |>.trans ?_
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [List.getD_eq_default _ _ hk, zero_mul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [wmul_getD]

theorem length_rowE (N : ℕ → ℕ → ℤ) (t : ℤ) (i : ℕ) (u : List ℤ) (j₀ : ℕ)
    (ws : List (List ℤ)) : (rowE N t i u j₀ ws).length = ws.length := by
  induction ws generalizing j₀ with
  | nil => simp [rowE]
  | cons w ws ih => simp [rowE, ih]

theorem rowE_getD (N : ℕ → ℕ → ℤ) (t : ℤ) (i : ℕ) (u : List ℤ) (j₀ : ℕ)
    (ws : List (List ℤ)) {j : ℕ} (hj : j < ws.length) :
    (rowE N t i u j₀ ws).getD j 0 = t * N i (j₀ + j) - dot u (ws.getD j []) := by
  induction ws generalizing j₀ j with
  | nil => simp at hj
  | cons w ws ih =>
    cases j with
    | zero => simp [rowE]
    | succ j =>
      rw [rowE, List.getD_cons_succ, ih (j₀ + 1) (by simpa using hj), List.getD_cons_succ,
        show j₀ + 1 + j = j₀ + (j + 1) by omega]

theorem absSum_eq_sum (e : List ℤ) :
    absSum e = ∑ j ∈ Finset.range e.length, ((e.getD j 0).natAbs : ℤ) := by
  induction e with
  | nil => simp [absSum]
  | cons x es ih =>
    rw [absSum, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem offAbs_eq_sum (i : ℕ) (e : List ℤ) :
    offAbs i e = ∑ j ∈ Finset.range e.length,
      (if j = i then 0 else ((e.getD j 0).natAbs : ℤ)) := by
  induction e generalizing i with
  | nil => simp [offAbs]
  | cons x es ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases i with
    | zero =>
      rw [offAbs, absSum_eq_sum]
      simp only [List.getD_cons_succ, ↓reduceIte, add_zero, Nat.succ_ne_zero]
    | succ i =>
      rw [offAbs, ih]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_right_cancel_iff,
        show (0 = i + 1) = False from propext ⟨fun h => by omega, False.elim⟩, ↓reduceIte]
      ring

theorem rowsOk_spec (N : ℕ → ℕ → ℤ) (t : ℤ) (d : List ℤ) (all : List (List ℤ)) (i₀ : ℕ)
    (ws : List (List ℤ)) (h : rowsOk N t d all i₀ ws = true) {i : ℕ} (hi : i < ws.length) :
    offAbs (i₀ + i) (rowE N t (i₀ + i) (wmul d (ws.getD i [])) 0 all) ≤
      (rowE N t (i₀ + i) (wmul d (ws.getD i [])) 0 all).getD (i₀ + i) 0 := by
  induction ws generalizing i₀ i with
  | nil => simp at hi
  | cons w ws ih =>
    rw [rowsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (i₀ + 1) h.2 (i := i) (by simpa using hi)
      rwa [show i₀ + 1 + i = i₀ + (i + 1) by omega] at this

theorem symmOk_spec {N : ℕ → ℕ → ℤ} {n : ℕ} (h : symmOk N n = true) {i j : ℕ} (hi : i < n)
    (hj : j < n) : N i j = N j i := by
  simp only [symmOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi j hj

variable {𝕜 : Type*} [RCLike 𝕜]

theorem norm_intCast_eq (z : ℤ) : ‖(z : 𝕜)‖ = ((z.natAbs : ℤ) : ℝ) := by
  rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal, Int.natCast_natAbs, Int.cast_abs]

/-- **Soundness of the checker**: if `check n N t d ws`, then the matrix `(N i j)_{i,j < n}`, cast
to any `RCLike` field, is positive semidefinite. -/
theorem posSemidef_of_check {n : ℕ} {N : ℕ → ℕ → ℤ} {t : ℕ} {d : List ℤ}
    {ws : List (List ℤ)} (h : check n N t d ws = true) :
    (Matrix.of fun i j : Fin n => (N i j : 𝕜)).PosSemidef := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ht, hd⟩, hlen⟩, hsym⟩, hrows⟩ := h
  set K := d.length
  -- the Gram part
  let w : ℕ → List ℤ := fun i => ws.getD i []
  let col : ℕ → Fin n → 𝕜 := fun k i => ((w i).getD k 0 : 𝕜)
  let G : Matrix (Fin n) (Fin n) 𝕜 :=
    ∑ k ∈ Finset.range K, ((d.getD k 0 : ℤ) : ℝ) • vecMulVec (col k) (star (col k))
  have hdk : ∀ k ∈ Finset.range K, (0 : ℝ) ≤ ((d.getD k 0 : ℤ) : ℝ) := by
    intro k hk
    have : d.getD k 0 ∈ d := by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hk)]
      exact List.getElem_mem _
    exact_mod_cast hd _ this
  have hG : G.PosSemidef := posSemidef_sum_smul_vecMulVec _ _ hdk col
  -- the integer residual
  let e : ℕ → ℕ → ℤ := fun i j =>
    t * N i j - ∑ k ∈ Finset.range K, d.getD k 0 * (w i).getD k 0 * (w j).getD k 0
  have hGe : ∀ i j : Fin n, G i j = ((∑ k ∈ Finset.range K,
      d.getD k 0 * (w i).getD k 0 * (w j).getD k 0 : ℤ) : 𝕜) := by
    intro i j
    simp only [G, col, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      RCLike.star_def, map_intCast, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← RCLike.ofReal_intCast, RCLike.real_smul_eq_coe_mul]
    simp only [RCLike.ofReal_intCast]
    ring
  let E : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => (e i j : 𝕜)
  have hM : (t : ℝ) • (Matrix.of fun i j : Fin n => (N i j : 𝕜)) = G + E := by
    ext i j
    rw [Matrix.add_apply, hGe]
    simp only [Matrix.smul_apply, Matrix.of_apply, E, e, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_natCast]
    ring
  have he_symm : ∀ i j : Fin n, e i j = e j i := by
    intro i j
    simp only [e, symmOk_spec hsym i.2 j.2]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hE : E.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, E, Matrix.of_apply, RCLike.star_def, map_intCast, he_symm]
  -- the row checks
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (if j = i then 0 else ((e i j).natAbs : ℤ)) ≤ e i i := by
    intro i
    have hi : (i : ℕ) < ws.length := hlen ▸ i.2
    have h1 := rowsOk_spec N t d ws 0 ws hrows hi
    simp only [zero_add] at h1
    have hentry : ∀ j : ℕ, j < n →
        (rowE N t i (wmul d (ws.getD i [])) 0 ws).getD j 0 = e i j := by
      intro j hj
      rw [rowE_getD _ _ _ _ _ _ (hlen ▸ hj), zero_add, dot_wmul]
    rw [offAbs_eq_sum, length_rowE, hlen, hentry i i.2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [show (∑ j : Fin n, if j = i then 0 else ((e i j).natAbs : ℤ)) =
        ∑ j : Fin n, (fun j : ℕ => if j = (i : ℕ) then 0 else ((e i j).natAbs : ℤ)) j from
      Finset.sum_congr rfl fun j _ => by simp only [Fin.val_inj]]
    refine (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if j = (i : ℕ) then 0 else ((e i j).natAbs : ℤ)) n).trans ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hentry j (Finset.mem_range.mp hj)]
  have hdom : ∀ i : Fin n, ∑ j, (if j = i then 0 else ‖E i j‖) ≤ RCLike.re (E i i) := by
    intro i
    have := hrow i
    have hcast : ((∑ j : Fin n, (if j = i then 0 else ((e i j).natAbs : ℤ)) : ℤ) : ℝ) ≤
        ((e i i : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    simp only [E, Matrix.of_apply, norm_intCast_eq, RCLike.intCast_re]
    refine le_trans (le_of_eq ?_) hcast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  exact posSemidef_of_smul_eq_add (by exact_mod_cast ht) hG hE hdom hM

/-! #### Certificate data -/

/-- Zigzag decoding `2k ↦ k`, `2k + 1 ↦ -(k + 1)`: integer data is written as natural literals,
which elaborate quickly. -/
def zz (k : ℕ) : ℤ := if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -(((k + 1) / 2 : ℕ) : ℤ)

/-- **Certificate data**: the scale `t`, the weights `d` and the rows `w` (zigzag-encoded). -/
structure Data where
  /-- The scale `t > 0`. -/
  t : ℕ
  /-- The weights `d_k ≥ 0`, zigzag-encoded. -/
  d : List ℕ
  /-- The rows `w_i`, zigzag-encoded. -/
  w : List (List ℕ)

/-- The check of certificate data. -/
def Data.check (D : Data) (n : ℕ) (N : ℕ → ℕ → ℤ) : Bool :=
  PsdCert.check n N D.t (D.d.map zz) (D.w.map (List.map zz))

/-- **Soundness of checked certificate data.** -/
theorem Data.posSemidef_of_check {𝕜 : Type*} [RCLike 𝕜] {D : Data} {n : ℕ} {N : ℕ → ℕ → ℤ}
    (h : D.check n N = true) : (Matrix.of fun i j : Fin n => (N i j : 𝕜)).PosSemidef :=
  PsdCert.posSemidef_of_check h

end PsdCert

end NLQC.Math
