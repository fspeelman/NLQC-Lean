module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import NLQC.Math.YoungIncidence
public import NLQC.Math.GramRayleighTransfer

@[expose] public section

/-!
# Row vectors of Young diagrams and partitions

`NLQC.Math.YoungRows d n` encodes the Young diagrams with `n` boxes and at most `d` rows as
antitone row vectors `Fin d → ℕ`; Mathlib (and Tau Ceti) index the same objects by partitions
`λ : n.Partition` through `YoungDiagram.ofPartition`. This file identifies the two:

* `youngRowVec d D`: the first `d` row lengths of a Young diagram;
* `youngRowsEquiv d n : {λ : n.Partition // (ofPartition λ).colLen 0 ≤ d} ≃ YoungRows d n`;
* `ofPartition_le_ofPartition_iff`: for diagrams with at most `d` rows, `ν ≤ λ` (one box less)
  iff the row vector of `λ` is that of `ν` plus a unit vector, i.e. the incidence relation of
  `youngIncidence d m`;
* the transfer of weights `liftYoungWeight` and of the quadratic forms:
  `sum_liftYoungWeight_mul_self` (`∑_λ w̃_λ² = wᵀw`) and `sum_sq_sum_liftYoungWeight`
  (`∑_{ν ⊢ m} (∑_{λ ⊢ m+1, ν ≤ λ} w̃_λ)² = wᵀ(RᵀR)w`).
-/

namespace NLQC.Math

open Finset Matrix

/-! ### Row lengths -/

/-- The first `d` row lengths of a Young diagram. -/
def youngRowVec (d : ℕ) (D : YoungDiagram) : Fin d → ℕ := fun i => D.rowLen i

theorem antitone_youngRowVec (d : ℕ) (D : YoungDiagram) : Antitone (youngRowVec d D) :=
  fun i j hij => D.rowLen_anti i j hij

theorem rowLen_eq_zero_of_colLen_le {D : YoungDiagram} {i : ℕ} (h : D.colLen 0 ≤ i) :
    D.rowLen i = 0 := by
  by_contra hne
  have h1 : (i, 0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have h2 := YoungDiagram.mem_iff_lt_colLen.mp h1
  omega

theorem sum_range_rowLen (D : YoungDiagram) :
    ∑ i ∈ range (D.colLen 0), D.rowLen i = D.card := by
  rw [← D.sum_rowLens_eq_card, YoungDiagram.rowLens, Finset.sum_eq_multiset_sum,
    Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

theorem sum_youngRowVec {d : ℕ} {D : YoungDiagram} (h : D.colLen 0 ≤ d) :
    ∑ i, youngRowVec d D i = D.card := by
  change ∑ i : Fin d, D.rowLen i = D.card
  rw [← sum_range_rowLen, Fin.sum_univ_eq_sum_range (fun i => D.rowLen i) d]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr h) fun i _ hi => ?_).symm
  exact rowLen_eq_zero_of_colLen_le (by simpa using hi)

/-- Young diagrams are determined by their row lengths. -/
theorem youngDiagram_eq_of_rowLen {D D' : YoungDiagram} (h : ∀ i, D.rowLen i = D'.rowLen i) :
    D = D' := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h]

/-- `D ≤ D'` iff every row of `D` is at most the corresponding row of `D'`. -/
theorem youngDiagram_le_iff_rowLen {D D' : YoungDiagram} :
    D ≤ D' ↔ ∀ i, D.rowLen i ≤ D'.rowLen i := by
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    have h1 : (i, D'.rowLen i) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp (h h1)
    omega
  · intro h c hc
    obtain ⟨i, j⟩ := c
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le h1 (h i))

theorem colLen_zero_le_of_le {D D' : YoungDiagram} (h : D ≤ D') : D.colLen 0 ≤ D'.colLen 0 := by
  by_contra hlt
  push Not at hlt
  have h1 : (D'.colLen 0, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  have h2 := YoungDiagram.mem_iff_lt_colLen.mp (h h1)
  omega

/-! ### The Young diagram of a row vector -/

/-- The Young diagram with rows `l 0 ≥ l 1 ≥ ⋯ ≥ l (d-1)`. -/
def youngDiagramOfRows {d : ℕ} (l : Fin d → ℕ) (hl : Antitone l) : YoungDiagram where
  cells := (univ : Finset (Fin d)).biUnion fun i => ({(i : ℕ)} : Finset ℕ) ×ˢ range (l i)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_product, Finset.coe_singleton, Set.mem_prod,
      Set.mem_singleton_iff, Finset.coe_range, Set.mem_Iio] at ha ⊢
    obtain ⟨i, hi1, hi2⟩ := ha
    have hb1 : b.1 ≤ a.1 := hba.1
    have hb2 : b.2 ≤ a.2 := hba.2
    refine ⟨⟨b.1, by omega⟩, rfl, ?_⟩
    have : l i ≤ l ⟨b.1, by omega⟩ := hl (show (⟨b.1, by omega⟩ : Fin d) ≤ i from by
      change b.1 ≤ (i : ℕ); omega)
    omega

theorem mem_youngDiagramOfRows {d : ℕ} {l : Fin d → ℕ} {hl : Antitone l} {i j : ℕ} :
    (i, j) ∈ youngDiagramOfRows l hl ↔ ∃ h : i < d, j < l ⟨i, h⟩ := by
  change (i, j) ∈ (univ : Finset (Fin d)).biUnion _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hj⟩
    subst hk
    exact ⟨k.2, hj⟩
  · rintro ⟨h, hj⟩
    exact ⟨⟨i, h⟩, rfl, hj⟩

theorem rowLen_youngDiagramOfRows {d : ℕ} {l : Fin d → ℕ} {hl : Antitone l} (i : Fin d) :
    (youngDiagramOfRows l hl).rowLen i = l i := by
  have h (j : ℕ) : j < (youngDiagramOfRows l hl).rowLen i ↔ j < l i := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_youngDiagramOfRows]
    exact ⟨fun ⟨_, hj⟩ => hj, fun hj => ⟨i.2, hj⟩⟩
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    exact lt_irrefl _ ((h (l i)).mp hlt)
  · by_contra hlt
    push Not at hlt
    exact lt_irrefl _ ((h _).mpr hlt)

theorem colLen_youngDiagramOfRows_le {d : ℕ} {l : Fin d → ℕ} {hl : Antitone l} :
    (youngDiagramOfRows l hl).colLen 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have h1 : (d, 0) ∈ youngDiagramOfRows l hl := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  obtain ⟨h, _⟩ := mem_youngDiagramOfRows.mp h1
  omega

theorem youngRowVec_youngDiagramOfRows {d : ℕ} {l : Fin d → ℕ} {hl : Antitone l} :
    youngRowVec d (youngDiagramOfRows l hl) = l :=
  funext fun i => rowLen_youngDiagramOfRows i

theorem card_youngDiagramOfRows {d : ℕ} {l : Fin d → ℕ} {hl : Antitone l} :
    (youngDiagramOfRows l hl).card = ∑ i, l i := by
  rw [← sum_youngRowVec colLen_youngDiagramOfRows_le, youngRowVec_youngDiagramOfRows]

theorem youngDiagramOfRows_youngRowVec {d : ℕ} {D : YoungDiagram} (h : D.colLen 0 ≤ d) :
    youngDiagramOfRows (youngRowVec d D) (antitone_youngRowVec d D) = D := by
  refine youngDiagram_eq_of_rowLen fun i => ?_
  by_cases hi : i < d
  · exact rowLen_youngDiagramOfRows (l := youngRowVec d D) ⟨i, hi⟩
  · rw [rowLen_eq_zero_of_colLen_le (colLen_youngDiagramOfRows_le.trans (by omega)),
      rowLen_eq_zero_of_colLen_le (h.trans (by omega))]

/-! ### Partitions with at most `d` parts -/

theorem ofPartition_injective' {n : ℕ} :
    Function.Injective (YoungDiagram.ofPartition (n := n)) := by
  intro a b h
  rw [← YoungDiagram.toPartition_ofPartition (p := a),
    ← YoungDiagram.toPartition_ofPartition (p := b)]
  congr 1

theorem youngRowVec_mem {d n : ℕ} {lam : n.Partition}
    (h : (YoungDiagram.ofPartition lam).colLen 0 ≤ d) :
    youngRowVec d (YoungDiagram.ofPartition lam) ∈ youngRowsFinset d n := by
  rw [mem_youngRowsFinset, sum_youngRowVec h, YoungDiagram.card_ofPartition]
  exact ⟨rfl, antitone_youngRowVec d _⟩

/-- The partition of a row vector. -/
def partitionOfYoungRows {d n : ℕ} (l : YoungRows d n) : n.Partition :=
  (youngDiagramOfRows l.1 l.antitone).toPartition (by rw [card_youngDiagramOfRows, l.sum_eq])

theorem ofPartition_partitionOfYoungRows {d n : ℕ} (l : YoungRows d n) :
    YoungDiagram.ofPartition (partitionOfYoungRows l) = youngDiagramOfRows l.1 l.antitone :=
  YoungDiagram.ofPartition_toPartition _

/-- **Partitions with at most `d` parts are the row vectors `YoungRows d n`.** -/
def youngRowsEquiv (d n : ℕ) :
    {lam : n.Partition // (YoungDiagram.ofPartition lam).colLen 0 ≤ d} ≃ YoungRows d n where
  toFun lam := ⟨youngRowVec d (YoungDiagram.ofPartition lam.1), youngRowVec_mem lam.2⟩
  invFun l := ⟨partitionOfYoungRows l, by
    rw [ofPartition_partitionOfYoungRows]; exact colLen_youngDiagramOfRows_le⟩
  left_inv lam := by
    refine Subtype.ext (ofPartition_injective' ?_)
    simp only [ofPartition_partitionOfYoungRows]
    exact youngDiagramOfRows_youngRowVec lam.2
  right_inv l := by
    refine Subtype.ext ?_
    simp only [ofPartition_partitionOfYoungRows]
    exact youngRowVec_youngDiagramOfRows

theorem youngRowsEquiv_apply_coe {d n : ℕ}
    (lam : {lam : n.Partition // (YoungDiagram.ofPartition lam).colLen 0 ≤ d}) :
    (youngRowsEquiv d n lam).1 = youngRowVec d (YoungDiagram.ofPartition lam.1) := rfl

/-- If `λ ⊢ n + 1` has at most `d` rows, `ν ⊢ n` lies below it iff the row vector of `λ` is that
of `ν` plus a unit vector. -/
theorem le_iff_youngRowVec_eq_add_single {d : ℕ} {D D' : YoungDiagram}
    (hD : D.colLen 0 ≤ d) (hD' : D'.colLen 0 ≤ d) (hcard : D'.card = D.card + 1) :
    D ≤ D' ↔ ∃ a : Fin d, youngRowVec d D' = youngRowVec d D + Pi.single a 1 := by
  constructor
  · intro hle
    have hrow := youngDiagram_le_iff_rowLen.mp hle
    set f := youngRowVec d D
    set g := youngRowVec d D'
    have hfg : ∀ i, f i ≤ g i := fun i => hrow i
    have hsum : ∑ i, g i = ∑ i, f i + 1 := by
      rw [sum_youngRowVec hD, sum_youngRowVec hD', hcard]
    have hdiff : ∑ i, (g i - f i) = 1 := by
      have : ∑ i, (g i - f i) + ∑ i, f i = ∑ i, g i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hfg i)
      omega
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
      (f := fun i => g i - f i) (by rw [hdiff]; exact one_ne_zero)
    have hrest : ∑ i ∈ univ.erase a, (g i - f i) = 1 - (g a - f a) := by
      rw [← hdiff, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      omega
    have hrest0 : ∀ i ∈ univ.erase a, g i - f i = 0 := by
      have hle1 : g a - f a ≤ 1 := by
        rw [← hdiff]
        exact Finset.single_le_sum (f := fun i => g i - f i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      have : ∑ i ∈ univ.erase a, (g i - f i) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp this)
    refine ⟨a, funext fun i => ?_⟩
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hia : i = a
    · subst hia
      have hle1 : g i - f i ≤ 1 := by
        rw [← hdiff]
        exact Finset.single_le_sum (f := fun i => g i - f i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [↓reduceIte]
      have := hfg i
      omega
    · have h0 := hrest0 i (Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩)
      simp only [hia, ↓reduceIte, add_zero]
      have := hfg i
      omega
  · rintro ⟨a, ha⟩
    refine youngDiagram_le_iff_rowLen.mpr fun i => ?_
    by_cases hi : i < d
    · have := congrFun ha ⟨i, hi⟩
      simp only [youngRowVec, Pi.add_apply] at this
      omega
    · rw [rowLen_eq_zero_of_colLen_le (hD.trans (by omega))]
      exact Nat.zero_le _

/-! ### Transfer of weights and quadratic forms -/

open scoped Classical in
/-- A weight on `YoungRows d n` as a function of partitions, zero on partitions with more than
`d` parts. -/
noncomputable def liftYoungWeight {d n : ℕ} (w : YoungRows d n → ℝ) (lam : n.Partition) : ℝ :=
  if h : (YoungDiagram.ofPartition lam).colLen 0 ≤ d then w (youngRowsEquiv d n ⟨lam, h⟩) else 0

theorem liftYoungWeight_of_lt {d n : ℕ} (w : YoungRows d n → ℝ) {lam : n.Partition}
    (h : d < (YoungDiagram.ofPartition lam).colLen 0) : liftYoungWeight w lam = 0 := by
  have h' : ¬(YoungDiagram.ofPartition lam).colLen 0 ≤ d := by omega
  simp [liftYoungWeight, h']

theorem liftYoungWeight_nonneg {d n : ℕ} {w : YoungRows d n → ℝ} (hw : ∀ l, 0 ≤ w l)
    (lam : n.Partition) : 0 ≤ liftYoungWeight w lam := by
  unfold liftYoungWeight
  split_ifs
  · exact hw _
  · exact le_rfl

open scoped Classical in
/-- Sums over partitions of a function vanishing above `d` rows are sums over `YoungRows d n`. -/
theorem sum_partition_eq_sum_youngRows {d n : ℕ} (F : n.Partition → ℝ)
    (hF : ∀ lam, d < (YoungDiagram.ofPartition lam).colLen 0 → F lam = 0) :
    ∑ lam, F lam = ∑ l : YoungRows d n, F (partitionOfYoungRows l) := by
  rw [← Finset.sum_filter_of_ne (p := fun lam => (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (fun lam _ hne => by
      by_contra hle
      exact hne (hF lam (by omega)))]
  rw [Finset.sum_subtype (univ.filter fun lam : n.Partition =>
      (YoungDiagram.ofPartition lam).colLen 0 ≤ d)
    (p := fun lam => (YoungDiagram.ofPartition lam).colLen 0 ≤ d) (by simp)]
  exact Fintype.sum_equiv (youngRowsEquiv d n) _ _ fun lam =>
    congrArg F (congrArg Subtype.val ((youngRowsEquiv d n).symm_apply_apply lam).symm)

theorem liftYoungWeight_partitionOfYoungRows {d n : ℕ} (w : YoungRows d n → ℝ)
    (l : YoungRows d n) : liftYoungWeight w (partitionOfYoungRows l) = w l := by
  have h : (YoungDiagram.ofPartition (partitionOfYoungRows l)).colLen 0 ≤ d := by
    rw [ofPartition_partitionOfYoungRows]; exact colLen_youngDiagramOfRows_le
  simp only [liftYoungWeight, h, ↓reduceDIte]
  exact congrArg w ((youngRowsEquiv d n).apply_symm_apply l)

/-- `∑_λ w̃_λ² = wᵀ w`. -/
theorem sum_liftYoungWeight_mul_self {d n : ℕ} (w : YoungRows d n → ℝ) :
    ∑ lam, liftYoungWeight w lam * liftYoungWeight w lam = w ⬝ᵥ w := by
  rw [sum_partition_eq_sum_youngRows (d := d) _ fun lam h => by
    rw [liftYoungWeight_of_lt w h, mul_zero]]
  simp only [liftYoungWeight_partitionOfYoungRows]
  rfl

open scoped Classical in
/-- **The PBT quadratic form on partitions**:
`∑_{ν ⊢ m} (∑_{λ ⊢ m+1, ν ≤ λ} w̃_λ)² = wᵀ (RᵀR) w` with `R = youngIncidence d m`. -/
theorem sum_sq_sum_liftYoungWeight {d m : ℕ} (w : YoungRows d (m + 1) → ℝ) :
    ∑ nu : m.Partition, (∑ lam : (m + 1).Partition,
        if YoungDiagram.ofPartition nu ≤ YoungDiagram.ofPartition lam then
          liftYoungWeight w lam else 0) ^ 2 =
      w ⬝ᵥ (((youngIncidence d m)ᵀ * youngIncidence d m) *ᵥ w) := by
  rw [dotProduct_transpose_mul_mulVec]
  have hinner (nu : m.Partition) : (∑ lam : (m + 1).Partition,
      if YoungDiagram.ofPartition nu ≤ YoungDiagram.ofPartition lam then
        liftYoungWeight w lam else 0) =
      ∑ mu : YoungRows d (m + 1),
        if YoungDiagram.ofPartition nu ≤ youngDiagramOfRows mu.1 mu.antitone then w mu
          else 0 := by
    rw [sum_partition_eq_sum_youngRows (d := d) _ fun lam h => by
      rw [liftYoungWeight_of_lt w h]; simp]
    refine Finset.sum_congr rfl fun mu _ => ?_
    rw [liftYoungWeight_partitionOfYoungRows, ofPartition_partitionOfYoungRows]
  simp_rw [hinner]
  rw [sum_partition_eq_sum_youngRows (d := d) _ fun nu h => by
    rw [Finset.sum_eq_zero fun mu _ => ?_, zero_pow two_ne_zero]
    have : ¬ YoungDiagram.ofPartition nu ≤ youngDiagramOfRows mu.1 mu.antitone := fun hle =>
      absurd ((colLen_zero_le_of_le hle).trans colLen_youngDiagramOfRows_le) (by omega)
    simp [this]]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sq]
  simp only [mulVec, dotProduct]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun mu _ => ?_
    rw [ofPartition_partitionOfYoungRows, youngIncidence_apply_eq_sum,
      ← ite_exists_eq_sum_ite _ (fun a b ha hb => add_single_injective l.1 (ha.symm.trans hb))]
    have hiff : youngDiagramOfRows l.1 l.antitone ≤ youngDiagramOfRows mu.1 mu.antitone ↔
        ∃ a, mu.1 = l.1 + Pi.single a 1 := by
      rw [le_iff_youngRowVec_eq_add_single colLen_youngDiagramOfRows_le
        colLen_youngDiagramOfRows_le (by rw [card_youngDiagramOfRows, card_youngDiagramOfRows,
          l.sum_eq, mu.sum_eq]), youngRowVec_youngDiagramOfRows,
        youngRowVec_youngDiagramOfRows]
    by_cases h : ∃ a, mu.1 = l.1 + Pi.single a 1
    · simp [hiff.mpr h, h]
    · simp [show ¬ youngDiagramOfRows l.1 l.antitone ≤ youngDiagramOfRows mu.1 mu.antitone
        from fun h' => h (hiff.mp h'), h]

end NLQC.Math
