module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# The one-box incidence matrix of Young diagrams
-/

namespace NLQC.Math

open Finset Matrix

/-- Row vectors of Young diagrams with `m` boxes and at most `d` rows. -/
def youngRowsFinset (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.Nat.antidiagonalTuple d m).filter fun l => Antitone l

theorem mem_youngRowsFinset {d m : ℕ} {l : Fin d → ℕ} :
    l ∈ youngRowsFinset d m ↔ ∑ i, l i = m ∧ Antitone l := by
  rw [youngRowsFinset, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]

/-- Young diagrams with `m` boxes and at most `d` rows (`𝕐^d_m`). -/
abbrev YoungRows (d m : ℕ) := {l : Fin d → ℕ // l ∈ youngRowsFinset d m}

theorem YoungRows.sum_eq {d m : ℕ} (l : YoungRows d m) : ∑ i, l.1 i = m :=
  (mem_youngRowsFinset.mp l.2).1

theorem YoungRows.antitone {d m : ℕ} (l : YoungRows d m) : Antitone l.1 :=
  (mem_youngRowsFinset.mp l.2).2

/-- The incidence matrix `R(m, d)`: `R_{λμ} = 1` iff `μ = λ + eᵢ` for some row `i`. -/
noncomputable def youngIncidence (d m : ℕ) : Matrix (YoungRows d m) (YoungRows d (m + 1)) ℝ :=
  Matrix.of fun l μ => if ∃ i, μ.1 = l.1 + Pi.single i 1 then 1 else 0

/-- The rows of `λ` to which a box can be added. -/
def addableRows {d : ℕ} (l : Fin d → ℕ) : Finset (Fin d) :=
  univ.filter fun a => Antitone (l + Pi.single a 1)

/-- An indicator of `∃ i, P i` is a sum of indicators when `P` holds for at most one `i`. -/
theorem ite_exists_eq_sum_ite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    [Decidable (∃ i, P i)] (h : ∀ i j, P i → P j → i = j) :
    (if ∃ i, P i then (1 : ℝ) else 0) = ∑ i, if P i then 1 else 0 := by
  by_cases hP : ∃ i, P i
  · obtain ⟨i, hi⟩ := hP
    have hj : ∀ j ∈ univ, j ≠ i → (if P j then (1 : ℝ) else 0) = 0 := fun j _ hj => by
      simp only [show ¬P j from fun hPj => hj (h j i hPj hi), ↓reduceIte]
    rw [Finset.sum_eq_single i hj (by simp)]
    simp only [hi, ↓reduceIte, show ∃ i, P i from ⟨i, hi⟩]
  · simp only [hP, ↓reduceIte]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    simp only [show ¬P i from fun hi => hP ⟨i, hi⟩, ↓reduceIte]

theorem add_single_injective {d : ℕ} (l : Fin d → ℕ) {a b : Fin d}
    (h : l + Pi.single a 1 = l + Pi.single b 1) : a = b := by
  have := congrFun h a
  simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte] at this
  by_contra hab
  simp only [hab, ↓reduceIte] at this
  omega

theorem ite_ite_one_zero_eq_ite_and (A E : Prop) [Decidable A] [Decidable E] :
    (if A then (if E then (1 : ℝ) else 0) else 0) = if E ∧ A then 1 else 0 := by
  by_cases hA : A <;> by_cases hE : E <;> simp [hA, hE]

theorem sum_youngRows_ite_eq {d m : ℕ} (v : Fin d → ℕ) (c : ℝ) :
    ∑ μ : YoungRows d m, (if μ.1 = v then c else 0) =
      if v ∈ youngRowsFinset d m then c else 0 := by
  rw [Finset.sum_coe_sort (youngRowsFinset d m) (fun x => if x = v then c else 0)]
  exact Finset.sum_ite_eq' _ _ _

theorem youngIncidence_apply_eq_sum {d m : ℕ} (l : YoungRows d m) (μ : YoungRows d (m + 1)) :
    youngIncidence d m l μ = ∑ a, if μ.1 = l.1 + Pi.single a 1 then 1 else 0 := by
  rw [youngIncidence, of_apply]
  exact ite_exists_eq_sum_ite (fun a => μ.1 = l.1 + Pi.single a 1) (by
    intro a b ha hb
    exact add_single_injective l.1 (ha.symm.trans hb))

theorem sum_add_single {d : ℕ} (l : Fin d → ℕ) (a : Fin d) :
    ∑ i, (l + Pi.single a 1 : Fin d → ℕ) i = ∑ i, l i + 1 := by
  simp [Finset.sum_add_distrib, Pi.single_apply]

theorem mem_youngRowsFinset_add_single_iff {d m : ℕ} (l : YoungRows d m) (a : Fin d) :
    l.1 + Pi.single a 1 ∈ youngRowsFinset d (m + 1) ↔ Antitone (l.1 + Pi.single a 1) := by
  rw [mem_youngRowsFinset, sum_add_single, l.sum_eq]
  simp

/-- **Gram matrix `RRᵀ`**: `(RRᵀ)_{λλ'} = #{(a, b) | λ + e_a = λ' + e_b, λ + e_a antitone}`. -/
theorem youngIncidence_mul_transpose_apply {d m : ℕ} (l l' : YoungRows d m) :
    (youngIncidence d m * (youngIncidence d m)ᵀ) l l' =
      ∑ a, ∑ b, if l.1 + Pi.single a 1 = l'.1 + Pi.single b 1 ∧
        Antitone (l.1 + Pi.single a 1) then 1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, youngIncidence_apply_eq_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ μ : YoungRows d (m + 1),
      ((if μ.1 = l.1 + Pi.single a 1 then (1 : ℝ) else 0) *
        if μ.1 = l'.1 + Pi.single b 1 then 1 else 0) =
      if μ.1 = l.1 + Pi.single a 1 then
        (if l.1 + Pi.single a 1 = l'.1 + Pi.single b 1 then 1 else 0) else 0 := by
    intro μ
    by_cases h : μ.1 = l.1 + Pi.single a 1
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun μ _ => e μ, sum_youngRows_ite_eq]
  simp only [mem_youngRowsFinset_add_single_iff l a]
  exact ite_ite_one_zero_eq_ite_and _ _

/-- **Diagonal of `RRᵀ`**: the number of addable rows. -/
theorem youngIncidence_mul_transpose_apply_self {d m : ℕ} (l : YoungRows d m) :
    (youngIncidence d m * (youngIncidence d m)ᵀ) l l = (addableRows l.1).card := by
  rw [youngIncidence_mul_transpose_apply, addableRows, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have : ¬(l.1 + Pi.single a 1 = l.1 + Pi.single b 1 ∧ Antitone (l.1 + Pi.single a 1)) :=
      fun h => hb (add_single_injective l.1 h.1).symm
    simp only [this, ↓reduceIte]
  · simp

theorem youngIncidence_mul_transpose_apply_self_le {d m : ℕ} (l : YoungRows d m) :
    (youngIncidence d m * (youngIncidence d m)ᵀ) l l ≤ d := by
  rw [youngIncidence_mul_transpose_apply_self]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- A row vector is strictly decreasing iff a box can be added to every row. -/
theorem strictAnti_iff_forall_antitone_add_single {d : ℕ} (l : Fin d → ℕ) :
    StrictAnti l ↔ ∀ a, Antitone (l + Pi.single a 1) := by
  constructor
  · intro h a x y hxy
    rcases hxy.lt_or_eq with hlt | rfl
    · have := h hlt
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    · exact le_rfl
  · intro h x y hxy
    have := h y hxy.le
    simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hxy.ne] at this
    omega

theorem youngIncidence_mul_transpose_apply_self_eq_iff {d m : ℕ} (l : YoungRows d m) :
    (youngIncidence d m * (youngIncidence d m)ᵀ) l l = d ↔ StrictAnti l.1 := by
  rw [youngIncidence_mul_transpose_apply_self, strictAnti_iff_forall_antitone_add_single,
    Nat.cast_inj, addableRows]
  constructor
  · intro h a
    have h' : (univ.filter fun a => Antitone (l.1 + Pi.single a 1)).card =
        (univ : Finset (Fin d)).card := by
      simpa using h
    exact Finset.card_filter_eq_iff.mp h' a (Finset.mem_univ a)
  · intro h
    simp [Finset.filter_true_of_mem fun a _ => h a]

/-- If `λ + e_a = λ' + e_b` with `a ≠ b` and `λ, λ'` antitone, then `λ + e_a` is antitone: the
common one-box extension of two Young diagrams at Young distance `2` is a Young diagram. -/
theorem antitone_add_single_of_add_single_eq {d : ℕ} {l l' : Fin d → ℕ} (hl : Antitone l)
    (hl' : Antitone l') {a b : Fin d} (hab : a ≠ b)
    (h : l + Pi.single a 1 = l' + Pi.single b 1) : Antitone (l + Pi.single a 1) := by
  intro x y hxy
  have hy := congrFun h y
  have hx := congrFun h x
  have h1 := hl hxy
  have h2 := hl' hxy
  simp only [Pi.add_apply, Pi.single_apply] at hx hy ⊢
  by_cases hya : y = a
  · subst hya
    have hyb : y ≠ b := hab
    simp only [hyb, ↓reduceIte] at hy
    split_ifs at hx ⊢ <;> omega
  · split_ifs at hx hy ⊢ <;> omega

/-- The pair `(a, b)` with `λ + e_a = λ' + e_b` is unique when `λ ≠ λ'`. -/
theorem add_single_eq_unique {d : ℕ} {l l' : Fin d → ℕ} (hne : l ≠ l') {a b c e : Fin d}
    (h₁ : l + Pi.single a 1 = l' + Pi.single b 1)
    (h₂ : l + Pi.single c 1 = l' + Pi.single e 1) : a = c ∧ b = e := by
  have hab : a ≠ b := by
    rintro rfl
    exact hne (add_right_cancel h₁)
  have ha1 := congrFun h₁ a
  have ha2 := congrFun h₂ a
  have hb1 := congrFun h₁ b
  have hb2 := congrFun h₂ b
  simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hab, hab.symm] at ha1 ha2 hb1 hb2
  constructor
  · by_contra hac
    simp only [hac, ↓reduceIte] at ha2
    split_ifs at ha2 <;> omega
  · by_contra hbe
    simp only [hbe, ↓reduceIte] at hb2
    split_ifs at hb2 <;> omega

/-- **Off-diagonal entries of `RRᵀ`**: `1` iff `λ + e_a = λ' + e_b` for some rows `a, b`. -/
theorem youngIncidence_mul_transpose_apply_of_ne {d m : ℕ} {l l' : YoungRows d m}
    (hne : l ≠ l') :
    (youngIncidence d m * (youngIncidence d m)ᵀ) l l' =
      if ∃ a b, l.1 + Pi.single a 1 = l'.1 + Pi.single b 1 then 1 else 0 := by
  have hne' : l.1 ≠ l'.1 := fun h => hne (Subtype.ext h)
  have hex : (∃ a b, l.1 + Pi.single a 1 = l'.1 + Pi.single b 1) ↔
      ∃ p : Fin d × Fin d, l.1 + Pi.single p.1 1 = l'.1 + Pi.single p.2 1 :=
    ⟨fun ⟨a, b, h⟩ => ⟨(a, b), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
  rw [youngIncidence_mul_transpose_apply, ← Finset.sum_product', Finset.univ_product_univ]
  simp only [hex]
  rw [ite_exists_eq_sum_ite
    (fun p : Fin d × Fin d => l.1 + Pi.single p.1 1 = l'.1 + Pi.single p.2 1)
    fun p q hp hq => Prod.ext (add_single_eq_unique hne' hp hq).1
      (add_single_eq_unique hne' hp hq).2]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : l.1 + Pi.single p.1 1 = l'.1 + Pi.single p.2 1
  · have hab : p.1 ≠ p.2 := by
      intro e
      rw [e] at h
      exact hne' (add_right_cancel h)
    have hA := antitone_add_single_of_add_single_eq l.antitone l'.antitone hab h
    simp only [iff_true_intro h, iff_true_intro hA, and_self, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte]

/-- The Young distance `d_Young(λ, λ') = Σᵢ |λᵢ - λ'ᵢ|`. -/
def youngDist {d : ℕ} (l l' : Fin d → ℕ) : ℤ := ∑ i, |(l i : ℤ) - l' i|

/-- For distinct diagrams with the same number of boxes, `λ + e_a = λ' + e_b` for some `a, b`
iff `d_Young(λ, λ') = 2`. -/
theorem exists_add_single_eq_iff_youngDist_eq_two {d : ℕ} {l l' : Fin d → ℕ} (hne : l ≠ l')
    (hsum : ∑ i, l i = ∑ i, l' i) :
    (∃ a b, l + Pi.single a 1 = l' + Pi.single b 1) ↔ youngDist l l' = 2 := by
  constructor
  · rintro ⟨a, b, h⟩
    have hab : a ≠ b := by
      rintro rfl
      exact hne (add_right_cancel h)
    have e : ∀ i, |(l i : ℤ) - l' i| = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
      intro i
      have := congrFun h i
      simp only [Pi.add_apply, Pi.single_apply] at this
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte, hab] at this ⊢
        rw [show (l i : ℤ) - l' i = -1 by omega]
        norm_num
      · by_cases hib : i = b
        · subst hib
          simp only [↓reduceIte, hia] at this ⊢
          rw [show (l i : ℤ) - l' i = 1 by omega]
          norm_num
        · simp only [hia, hib, ↓reduceIte] at this ⊢
          rw [show (l i : ℤ) - l' i = 0 by omega]
          norm_num
    simp only [youngDist, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    norm_num
  · intro h2
    set D : Fin d → ℤ := fun i => (l i : ℤ) - l' i with hD
    have hDsum : ∑ i, D i = 0 := by
      have : (∑ i, (l i : ℤ)) = ∑ i, (l' i : ℤ) := by exact_mod_cast hsum
      simp only [hD, Finset.sum_sub_distrib, this, sub_self]
    have hAbs : ∑ i, |D i| = 2 := h2
    have hDne : ∃ i, D i ≠ 0 := by
      by_contra hc
      simp only [not_exists, ne_eq, not_not] at hc
      exact hne (funext fun i => by have := hc i; simp only [hD] at this; omega)
    -- a coordinate with `D > 0` and one with `D < 0`
    have hpos : ∃ i, 0 < D i := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      obtain ⟨i, hi⟩ := hDne
      have := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hc j).mp hDsum i (Finset.mem_univ _)
      exact hi this
    have hneg : ∃ i, D i < 0 := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      obtain ⟨i, hi⟩ := hDne
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc j).mp hDsum i (Finset.mem_univ _)
      exact hi this
    obtain ⟨b, hb⟩ := hpos
    obtain ⟨a, ha⟩ := hneg
    have hab : a ≠ b := by rintro rfl; omega
    have hle : ∀ i, i ≠ a → i ≠ b → |D a| + |D b| + |D i| ≤ 2 := by
      intro i hia hib
      rw [← hAbs]
      have hsub : ({a, b, i} : Finset (Fin d)) ⊆ univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => abs_nonneg (D j)
      rw [Finset.sum_insert (by simp [hab, Ne.symm hia]),
        Finset.sum_pair (Ne.symm hib)] at this
      linarith
    have hab2 : |D a| + |D b| ≤ 2 := by
      rw [← hAbs]
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
        fun j _ _ => abs_nonneg (D j)
      rwa [Finset.sum_pair hab] at this
    refine ⟨a, b, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, hab]
      have : D i = -1 := by
        rw [abs_of_neg ha, abs_of_pos hb] at hab2; omega
      simp only [hD] at this; omega
    · by_cases hib : i = b
      · subst hib
        simp only [↓reduceIte, hia]
        have : D i = 1 := by
          rw [abs_of_neg ha, abs_of_pos hb] at hab2; omega
        simp only [hD] at this; omega
      · simp only [hia, hib, ↓reduceIte]
        have := hle i hia hib
        rw [abs_of_neg ha, abs_of_pos hb] at this
        have : D i = 0 := by
          have h0 := abs_nonneg (D i)
          have : |D i| = 0 := by omega
          exact abs_eq_zero.mp this
        simp only [hD] at this; omega

/-- YRC's score matrix: `d` on the diagonal, `1` at Young distance `2`, `0` elsewhere. -/
noncomputable def yrcScoreMatrix (d m : ℕ) : Matrix (YoungRows d m) (YoungRows d m) ℝ :=
  Matrix.of fun l l' => if l = l' then (d : ℝ) else if youngDist l.1 l'.1 = 2 then 1 else 0

theorem yrcScoreMatrix_apply_of_ne {d m : ℕ} {l l' : YoungRows d m} (hne : l ≠ l') :
    yrcScoreMatrix d m l l' = (youngIncidence d m * (youngIncidence d m)ᵀ) l l' := by
  have hne' : l.1 ≠ l'.1 := fun h => hne (Subtype.ext h)
  rw [youngIncidence_mul_transpose_apply_of_ne hne]
  simp only [exists_add_single_eq_iff_youngDist_eq_two hne' (l.sum_eq.trans l'.sum_eq.symm),
    yrcScoreMatrix, of_apply, hne, ↓reduceIte]

/-- **`S = RRᵀ + diag(d - #addable)`**. -/
theorem yrcScoreMatrix_eq (d m : ℕ) :
    yrcScoreMatrix d m = youngIncidence d m * (youngIncidence d m)ᵀ +
      diagonal fun l => (d : ℝ) - (addableRows l.1).card := by
  ext l l'
  rw [Matrix.add_apply]
  by_cases h : l = l'
  · subst h
    rw [diagonal_apply_eq, youngIncidence_mul_transpose_apply_self, yrcScoreMatrix, of_apply]
    simp only [↓reduceIte]
    ring
  · rw [diagonal_apply_ne _ h, yrcScoreMatrix_apply_of_ne h, add_zero]

theorem yrcScoreMatrix_apply_eq_of_strictAnti {d m : ℕ} {l : YoungRows d m}
    (hl : StrictAnti l.1) (l' : YoungRows d m) :
    yrcScoreMatrix d m l l' = (youngIncidence d m * (youngIncidence d m)ᵀ) l l' := by
  by_cases h : l = l'
  · subst h
    rw [(youngIncidence_mul_transpose_apply_self_eq_iff l).mpr hl, yrcScoreMatrix, of_apply]
    simp only [↓reduceIte]
  · exact yrcScoreMatrix_apply_of_ne h

/-- **YRC's fidelity formula on strictly decreasing support**: `vᵀ S v = vᵀ RRᵀ v`. -/
theorem dotProduct_yrcScoreMatrix_mulVec_eq {d m : ℕ} (v : YoungRows d m → ℝ)
    (hv : ∀ l, v l ≠ 0 → StrictAnti l.1) :
    v ⬝ᵥ (yrcScoreMatrix d m *ᵥ v) =
      v ⬝ᵥ ((youngIncidence d m * (youngIncidence d m)ᵀ) *ᵥ v) := by
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : v l = 0
  · simp [h]
  · rw [yrcScoreMatrix_eq]
    congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Matrix.add_apply]
    by_cases hll : l = l'
    · subst hll
      rw [diagonal_apply_eq, show (d : ℝ) - (addableRows l.1).card = 0 by
        rw [← youngIncidence_mul_transpose_apply_self,
          (youngIncidence_mul_transpose_apply_self_eq_iff l).mpr (hv l h)]; ring]
      ring
    · rw [diagonal_apply_ne _ hll, add_zero]

/-- `vᵀ RRᵀ v ≤ vᵀ S v` for every `v`: off the strictly decreasing diagrams `S` overestimates. -/
theorem dotProduct_mulVec_le_yrcScoreMatrix {d m : ℕ} (v : YoungRows d m → ℝ) :
    v ⬝ᵥ ((youngIncidence d m * (youngIncidence d m)ᵀ) *ᵥ v) ≤
      v ⬝ᵥ (yrcScoreMatrix d m *ᵥ v) := by
  rw [yrcScoreMatrix_eq, add_mulVec, dotProduct_add, le_add_iff_nonneg_right]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_nonneg fun l _ => ?_
  have h := youngIncidence_mul_transpose_apply_self_le l
  rw [youngIncidence_mul_transpose_apply_self] at h
  have : 0 ≤ (d : ℝ) - (addableRows l.1).card := by linarith
  nlinarith [mul_self_nonneg (v l)]

end NLQC.Math
