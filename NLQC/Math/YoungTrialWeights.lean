module

public import NLQC.Math.YoungIncidence
public import NLQC.Math.SineTrialWeights
public import NLQC.Math.GramRayleighTransfer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Product-sine trial vectors on Young diagrams
-/

namespace NLQC.Math

open Finset Matrix Real

/-! ### One-dimensional amplitudes -/

/-- `√g_k` on `k < L`, `0` beyond. -/
noncomputable def sineTrialAmp (L k : ℕ) : ℝ := if k < L then √(sineTrialWeight L k) else 0

theorem sineTrialAmp_nonneg (L k : ℕ) : 0 ≤ sineTrialAmp L k := by
  unfold sineTrialAmp; split_ifs <;> simp [Real.sqrt_nonneg]

theorem sineTrialAmp_of_le {L k : ℕ} (h : L ≤ k) : sineTrialAmp L k = 0 := by
  simp [sineTrialAmp, Nat.not_lt.mpr h]

theorem sineTrialAmp_mul_self {L k : ℕ} (h : k < L) :
    sineTrialAmp L k * sineTrialAmp L k = sineTrialWeight L k := by
  simp [sineTrialAmp, h, Real.mul_self_sqrt (sineTrialWeight_nonneg L k)]

theorem sum_sineTrialAmp_mul_self {L : ℕ} (hL : 2 ≤ L) :
    ∑ k ∈ range L, sineTrialAmp L k * sineTrialAmp L k = 1 := by
  rw [← sum_sineTrialWeight hL]
  exact sum_congr rfl fun k hk => sineTrialAmp_mul_self (mem_range.mp hk)

theorem sum_sineTrialAmp_mul_succ {L : ℕ} (hL : 2 ≤ L) :
    ∑ k ∈ range L, sineTrialAmp L k * sineTrialAmp L (k + 1) = sineTrialOverlap L := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [sum_range_succ, sineTrialAmp_of_le (le_refl (n + 1)), mul_zero, add_zero,
    sineTrialOverlap, Nat.add_sub_cancel]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [Real.sqrt_mul (sineTrialWeight_nonneg _ _)]
  simp [sineTrialAmp, show k < n + 1 by omega, show k + 1 < n + 1 by omega]

/-- The one-dimensional kernel `K(u, u') = Σ_{a,b<L} √g_a √g_b [a + u = b + u']`. -/
noncomputable def sineTrialKernel (L u u' : ℕ) : ℝ :=
  ∑ a ∈ range L, ∑ b ∈ range L,
    sineTrialAmp L a * sineTrialAmp L b * if a + u = b + u' then 1 else 0

theorem sineTrialKernel_self {L : ℕ} (hL : 2 ≤ L) (u : ℕ) : sineTrialKernel L u u = 1 := by
  rw [← sum_sineTrialAmp_mul_self hL]
  refine sum_congr rfl fun a ha => ?_
  simp only [add_left_inj, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  simp [ha]

theorem sineTrialKernel_one_zero {L : ℕ} (hL : 2 ≤ L) :
    sineTrialKernel L 1 0 = sineTrialOverlap L := by
  rw [← sum_sineTrialAmp_mul_succ hL]
  refine sum_congr rfl fun a _ => ?_
  simp only [add_zero, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [sineTrialAmp_of_le (k := a + 1) (by simpa using h), mul_zero]

theorem sineTrialKernel_zero_one {L : ℕ} (hL : 2 ≤ L) :
    sineTrialKernel L 0 1 = sineTrialOverlap L := by
  rw [← sineTrialKernel_one_zero hL, sineTrialKernel, sineTrialKernel, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm (sineTrialAmp L b)]
  congr 1
  simp only [add_zero, eq_comm]

/-! ### Product kernels on the grid -/

/-- The grid `{0, …, L-1}^ι`. -/
def youngGrid (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range L

theorem mem_youngGrid {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} {p : ι → ℕ} :
    p ∈ youngGrid ι L ↔ ∀ i, p i < L := by
  simp [youngGrid]

/-- **Product kernels factorize**: for product weights `Q(p) = Π_k h(p_k)`,
`Σ_{p,p'} Q(p) Q(p') [p + u = p' + u'] = Π_k Σ_{a,b} h(a) h(b) [a + u_k = b + u'_k]`. -/
theorem sum_youngGrid_prod_mul_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ)
    (h : ℕ → ℝ) (u u' : ι → ℕ) :
    ∑ p ∈ youngGrid ι L, ∑ p' ∈ youngGrid ι L,
        (∏ k, h (p k)) * (∏ k, h (p' k)) * (if p + u = p' + u' then 1 else 0) =
      ∏ k, ∑ a ∈ range L, ∑ b ∈ range L, h a * h b * if a + u k = b + u' k then 1 else 0 := by
  have e1 : ∀ p p' : ι → ℕ, (if p + u = p' + u' then (1 : ℝ) else 0) =
      ∏ k, (if p k + u k = p' k + u' k then 1 else 0) := by
    intro p p'
    by_cases hpp : p + u = p' + u'
    · simp only [hpp, ↓reduceIte]
      refine (prod_eq_one fun k _ => ?_).symm
      have := congrFun hpp k
      simp only [Pi.add_apply] at this
      simp [this]
    · simp only [hpp, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, p k + u k ≠ p' k + u' k := by
        by_contra hc
        simp only [not_exists, ne_eq, not_not] at hc
        exact hpp (funext fun k => by simpa using hc k)
      exact (prod_eq_zero (mem_univ k) (by simp [hk])).symm
  rw [youngGrid, Finset.prod_univ_sum (fun _ => range L)
    (fun k a => ∑ b ∈ range L, h a * h b * if a + u k = b + u' k then 1 else 0)]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.prod_univ_sum (fun _ => range L)
    (fun k b => h (p k) * h b * if p k + u k = b + u' k then 1 else 0)]
  refine sum_congr rfl fun p' _ => ?_
  rw [e1, ← prod_mul_distrib, ← prod_mul_distrib]

/-! ### The embedding of the grid into Young diagrams -/

/-- Row offsets `c_i = [i = 0]·extra + (L-1) r + 1 + L(r - 1 - i)`. -/
def youngGridOffset (r L extra : ℕ) (i : ℕ) : ℕ :=
  (if i = 0 then extra else 0) + ((L - 1) * r + 1 + L * (r - 1 - i))

/-- The embedding `λ̃ ↦ (c_i + λ̃_i)_{i<r} ⧺ (r(L-1) - Σ λ̃)`. -/
def youngGridEmbed (r L extra : ℕ) (p : Fin r → ℕ) : Fin (r + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun i => youngGridOffset r L extra i + p i) (r * (L - 1) - ∑ i, p i)

/-- The number of boxes of the embedded diagrams without surplus. -/
def youngGridBoxes (r L : ℕ) : ℕ :=
  r * ((L - 1) * r + 1) + L * ∑ i ∈ range r, i + r * (L - 1)

theorem two_mul_youngGridBoxes {r L : ℕ} (hL : 1 ≤ L) :
    2 * youngGridBoxes r L + 2 * r * r = r * L * (3 * r + 1) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hg := Finset.sum_range_id_mul_two r
  unfold youngGridBoxes
  simp only [Nat.add_sub_cancel]
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel] at hg
    nlinarith [hg]

theorem sum_le_of_mem_youngGrid {r L : ℕ} {p : Fin r → ℕ} (hp : ∀ i, p i < L) :
    ∑ i, p i ≤ r * (L - 1) := by
  calc ∑ i, p i ≤ ∑ _i : Fin r, (L - 1) := sum_le_sum fun i _ => by have := hp i; omega
    _ = r * (L - 1) := by simp

theorem youngGridEmbed_castSucc (r L extra : ℕ) (p : Fin r → ℕ) (i : Fin r) :
    youngGridEmbed r L extra p i.castSucc = youngGridOffset r L extra i + p i := by
  simp [youngGridEmbed]

theorem youngGridEmbed_last (r L extra : ℕ) (p : Fin r → ℕ) :
    youngGridEmbed r L extra p (Fin.last r) = r * (L - 1) - ∑ i, p i := by
  simp [youngGridEmbed]

theorem youngGridEmbed_strictAnti {r L extra : ℕ} {p : Fin r → ℕ} (hp : ∀ i, p i < L) :
    StrictAnti (youngGridEmbed r L extra p) := by
  have hs := sum_le_of_mem_youngGrid hp
  intro a b hab
  induction b using Fin.lastCases with
  | last =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (lt_irrefl _)
    | cast i =>
      rw [youngGridEmbed_castSucc, youngGridEmbed_last, youngGridOffset]
      have : r * (L - 1) = (L - 1) * r := Nat.mul_comm _ _
      omega
  | cast j =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
    | cast i =>
      rw [Fin.castSucc_lt_castSucc_iff] at hab
      rw [youngGridEmbed_castSucc, youngGridEmbed_castSucc, youngGridOffset, youngGridOffset]
      have hij : (i : ℕ) < j := hab
      have hj : (j : ℕ) < r := j.2
      have hpj := hp j
      have key : L * (r - 1 - j) + L ≤ L * (r - 1 - i) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have hj0 : (j : ℕ) ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      split_ifs <;> omega

theorem sum_youngGridEmbed {r L extra : ℕ} (hr : 1 ≤ r) {p : Fin r → ℕ} (hp : ∀ i, p i < L) :
    ∑ k, youngGridEmbed r L extra p k = extra + youngGridBoxes r L := by
  have hs := sum_le_of_mem_youngGrid hp
  rw [Fin.sum_univ_castSucc]
  simp only [youngGridEmbed_castSucc, youngGridEmbed_last, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => youngGridOffset r L extra i) r]
  simp only [youngGridOffset, sum_add_distrib, sum_ite_eq', mem_range,
    show 0 < r by omega, ↓reduceIte, sum_const, card_range, smul_eq_mul, ← mul_sum]
  rw [show ∑ i ∈ range r, (r - 1 - i) = ∑ i ∈ range r, i from Finset.sum_range_reflect id r]
  unfold youngGridBoxes
  have : r * ((L - 1) * r + 1) = r * ((L - 1) * r) + r := by ring
  omega

theorem youngGridEmbed_mem {r L extra m : ℕ} (hr : 1 ≤ r) (hm : extra + youngGridBoxes r L = m)
    {p : Fin r → ℕ} (hp : ∀ i, p i < L) :
    youngGridEmbed r L extra p ∈ youngRowsFinset (r + 1) m :=
  mem_youngRowsFinset.mpr ⟨(sum_youngGridEmbed hr hp).trans hm,
    (youngGridEmbed_strictAnti hp).antitone⟩

/-- Comparing two `Fin.snoc` vectors whose last entries are fixed by the box count. -/
theorem snoc_add_eq_snoc_add_iff {r K : ℕ} {c p p' u u' : Fin r → ℕ} {t t' : ℕ}
    (hp : ∑ i, p i ≤ K) (hp' : ∑ i, p' i ≤ K) (h : ∑ i, u i + t = ∑ i, u' i + t') :
    (Fin.snoc (α := fun _ => ℕ) (fun k => c k + p k + u k) (K - ∑ i, p i + t) : Fin (r + 1) → ℕ)
      = Fin.snoc (α := fun _ => ℕ) (fun k => c k + p' k + u' k) (K - ∑ i, p' i + t') ↔
      p + u = p' + u' := by
  constructor
  · intro he
    funext k
    have := congrFun he k.castSucc
    simp only [Fin.snoc_castSucc] at this
    simp only [Pi.add_apply]
    omega
  · intro he
    have hs : ∑ i, p i + ∑ i, u i = ∑ i, p' i + ∑ i, u' i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by simpa using congrFun he k
    funext k
    induction k using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; omega
    | cast k =>
      simp only [Fin.snoc_castSucc]
      have := congrFun he k
      simp only [Pi.add_apply] at this
      omega

theorem youngGridEmbed_eq_snoc (r L extra : ℕ) (p : Fin r → ℕ) :
    youngGridEmbed r L extra p =
      Fin.snoc (α := fun _ => ℕ) (fun k => youngGridOffset r L extra k + p k + (0 : Fin r → ℕ) k)
        (r * (L - 1) - ∑ i, p i + 0) := by
  simp [youngGridEmbed]

theorem youngGridEmbed_add_single_castSucc (r L extra : ℕ) (p : Fin r → ℕ) (i : Fin r) :
    youngGridEmbed r L extra p + Pi.single i.castSucc 1 =
      Fin.snoc (α := fun _ => ℕ)
        (fun k => youngGridOffset r L extra k + p k + (Pi.single i 1 : Fin r → ℕ) k)
        (r * (L - 1) - ∑ i, p i + 0) := by
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp [youngGridEmbed, Pi.single_apply, (Fin.castSucc_ne_last i).symm]
  | cast k =>
    simp [youngGridEmbed, Pi.single_apply, Fin.castSucc_inj]

theorem youngGridEmbed_add_single_last (r L extra : ℕ) (p : Fin r → ℕ) :
    youngGridEmbed r L extra p + Pi.single (Fin.last r) 1 =
      Fin.snoc (α := fun _ => ℕ) (fun k => youngGridOffset r L extra k + p k + (0 : Fin r → ℕ) k)
        (r * (L - 1) - ∑ i, p i + 1) := by
  funext k
  induction k using Fin.lastCases with
  | last => simp [youngGridEmbed]
  | cast k => simp [youngGridEmbed, Fin.castSucc_ne_last k]

/-! ### Moves between embedded diagrams -/

section Moves

variable {r L extra : ℕ} {p p' : Fin r → ℕ}

theorem youngGridEmbed_add_single_eq_iff_cc (hp : ∀ i, p i < L) (hp' : ∀ i, p' i < L)
    (i j : Fin r) :
    youngGridEmbed r L extra p + Pi.single i.castSucc 1 =
        youngGridEmbed r L extra p' + Pi.single j.castSucc 1 ↔
      p + Pi.single i 1 = p' + Pi.single j 1 := by
  rw [youngGridEmbed_add_single_castSucc, youngGridEmbed_add_single_castSucc]
  exact snoc_add_eq_snoc_add_iff (sum_le_of_mem_youngGrid hp) (sum_le_of_mem_youngGrid hp')
    (by simp)

theorem youngGridEmbed_add_single_eq_iff_cl (hp : ∀ i, p i < L) (hp' : ∀ i, p' i < L)
    (i : Fin r) :
    youngGridEmbed r L extra p + Pi.single i.castSucc 1 =
        youngGridEmbed r L extra p' + Pi.single (Fin.last r) 1 ↔
      p + Pi.single i 1 = p' + 0 := by
  rw [youngGridEmbed_add_single_castSucc, youngGridEmbed_add_single_last]
  exact snoc_add_eq_snoc_add_iff (sum_le_of_mem_youngGrid hp) (sum_le_of_mem_youngGrid hp')
    (by simp)

theorem youngGridEmbed_add_single_eq_iff_lc (hp : ∀ i, p i < L) (hp' : ∀ i, p' i < L)
    (j : Fin r) :
    youngGridEmbed r L extra p + Pi.single (Fin.last r) 1 =
        youngGridEmbed r L extra p' + Pi.single j.castSucc 1 ↔
      p + 0 = p' + Pi.single j 1 := by
  rw [youngGridEmbed_add_single_last, youngGridEmbed_add_single_castSucc]
  exact snoc_add_eq_snoc_add_iff (sum_le_of_mem_youngGrid hp) (sum_le_of_mem_youngGrid hp')
    (by simp)

theorem youngGridEmbed_add_single_eq_iff_ll (hp : ∀ i, p i < L) (hp' : ∀ i, p' i < L) :
    youngGridEmbed r L extra p + Pi.single (Fin.last r) 1 =
        youngGridEmbed r L extra p' + Pi.single (Fin.last r) 1 ↔ p + 0 = p' + 0 := by
  rw [youngGridEmbed_add_single_last, youngGridEmbed_add_single_last]
  exact snoc_add_eq_snoc_add_iff (sum_le_of_mem_youngGrid hp) (sum_le_of_mem_youngGrid hp')
    (by simp)

theorem youngGridEmbed_eq_iff (hp : ∀ i, p i < L) (hp' : ∀ i, p' i < L) :
    youngGridEmbed r L extra p = youngGridEmbed r L extra p' ↔ p + 0 = p' + 0 := by
  rw [youngGridEmbed_eq_snoc, youngGridEmbed_eq_snoc]
  exact snoc_add_eq_snoc_add_iff (sum_le_of_mem_youngGrid hp) (sum_le_of_mem_youngGrid hp')
    (by simp)

/-- **The `RRᵀ` entry between embedded diagrams** counts the grid moves `e_i - e_j`, `e_i`,
`-e_j` and `0`. -/
theorem youngIncidenceCount_youngGridEmbed (hp : ∀ i, p i < L) (hp' : ∀ i, p' i < L) :
    (∑ a, ∑ b, if youngGridEmbed r L extra p + Pi.single a 1 =
        youngGridEmbed r L extra p' + Pi.single b 1 ∧
        Antitone (youngGridEmbed r L extra p + Pi.single a 1) then (1 : ℝ) else 0) =
      (∑ i, ∑ j, if p + Pi.single i 1 = p' + Pi.single j 1 then 1 else 0) +
        (∑ i, if p + Pi.single i 1 = p' + 0 then 1 else 0) +
        (∑ j, if p + 0 = p' + Pi.single j 1 then 1 else 0) +
        (if p + 0 = p' + 0 then 1 else 0) := by
  have hA : ∀ a, Antitone (youngGridEmbed r L extra p + Pi.single a 1) :=
    (strictAnti_iff_forall_antitone_add_single _).mp (youngGridEmbed_strictAnti hp)
  simp only [hA, and_true]
  simp only [Fin.sum_univ_castSucc, youngGridEmbed_add_single_eq_iff_cc hp hp',
    youngGridEmbed_add_single_eq_iff_cl hp hp', youngGridEmbed_add_single_eq_iff_lc hp hp',
    youngGridEmbed_add_single_eq_iff_ll hp hp', sum_add_distrib]
  ring

end Moves

/-! ### The trial vector -/

/-- Product amplitudes `√q*(λ̃) = Π_i √g_{λ̃_i}`. -/
noncomputable def youngGridAmp {r : ℕ} (L : ℕ) (p : Fin r → ℕ) : ℝ := ∏ k, sineTrialAmp L (p k)

theorem youngGridAmp_nonneg {r : ℕ} (L : ℕ) (p : Fin r → ℕ) : 0 ≤ youngGridAmp L p :=
  prod_nonneg fun k _ => sineTrialAmp_nonneg L (p k)

/-- The estimation trial vector `v_λ = √q*(λ̃)` on embedded diagrams, `0` elsewhere. -/
noncomputable def youngTrialVec (r L extra m : ℕ) : YoungRows (r + 1) m → ℝ := fun l =>
  ∑ p ∈ youngGrid (Fin r) L, if youngGridEmbed r L extra p = l.1 then youngGridAmp L p else 0

/-- Pushing a finitely supported family forward into a subtype. -/
theorem sum_subtype_pushforward_mul {α β : Type*} [DecidableEq α] (S : Finset α)
    (s : Finset β) (E : β → α) (hE : ∀ p ∈ s, E p ∈ S) (Q : β → ℝ) (F : α → ℝ) :
    ∑ x : S, (∑ p ∈ s, if E p = x.1 then Q p else 0) * F x.1 = ∑ p ∈ s, Q p * F (E p) := by
  rw [Finset.sum_coe_sort S (fun x => (∑ p ∈ s, if E p = x then Q p else 0) * F x)]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq]
  simp [hE p hp]

section TrialVec

variable {r L extra m : ℕ}

theorem sum_youngTrialVec_mul (hr : 1 ≤ r) (hm : extra + youngGridBoxes r L = m)
    (F : (Fin (r + 1) → ℕ) → ℝ) :
    ∑ l, youngTrialVec r L extra m l * F l.1 =
      ∑ p ∈ youngGrid (Fin r) L, youngGridAmp L p * F (youngGridEmbed r L extra p) :=
  sum_subtype_pushforward_mul _ _ _
    (fun _ hp => youngGridEmbed_mem hr hm (mem_youngGrid.mp hp)) _ F

theorem sum_mul_youngTrialVec (hr : 1 ≤ r) (hm : extra + youngGridBoxes r L = m)
    (F : (Fin (r + 1) → ℕ) → ℝ) :
    ∑ l, F l.1 * youngTrialVec r L extra m l =
      ∑ p ∈ youngGrid (Fin r) L, youngGridAmp L p * F (youngGridEmbed r L extra p) := by
  rw [← sum_youngTrialVec_mul hr hm F]
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- Quadratic forms of matrices given by a formula on row vectors, pulled back to the grid. -/
theorem youngTrialVec_dotProduct_mulVec (hr : 1 ≤ r) (hm : extra + youngGridBoxes r L = m)
    (M : Matrix (YoungRows (r + 1) m) (YoungRows (r + 1) m) ℝ)
    (G : (Fin (r + 1) → ℕ) → (Fin (r + 1) → ℕ) → ℝ) (hM : ∀ l l', M l l' = G l.1 l'.1) :
    youngTrialVec r L extra m ⬝ᵥ (M *ᵥ youngTrialVec r L extra m) =
      ∑ p ∈ youngGrid (Fin r) L, ∑ p' ∈ youngGrid (Fin r) L,
        youngGridAmp L p * youngGridAmp L p' *
          G (youngGridEmbed r L extra p) (youngGridEmbed r L extra p') := by
  simp only [dotProduct, mulVec, hM]
  simp only [sum_mul_youngTrialVec hr hm]
  rw [sum_youngTrialVec_mul hr hm (fun x => ∑ p' ∈ youngGrid (Fin r) L,
    youngGridAmp L p' * G x (youngGridEmbed r L extra p'))]
  simp only [mul_sum, mul_assoc]

/-- `T(u, u') = Σ_{p,p'} √q*(p) √q*(p') [p + u = p' + u'] = Π_k K(u_k, u'_k)`. -/
theorem sum_youngGridAmp_mul_ite (u u' : Fin r → ℕ) :
    ∑ p ∈ youngGrid (Fin r) L, ∑ p' ∈ youngGrid (Fin r) L,
        youngGridAmp L p * youngGridAmp L p' * (if p + u = p' + u' then 1 else 0) =
      ∏ k, sineTrialKernel L (u k) (u' k) :=
  sum_youngGrid_prod_mul_ite_eq L (sineTrialAmp L) u u'

theorem prod_sineTrialKernel_single_single (hL : 2 ≤ L) (i j : Fin r) :
    ∏ k, sineTrialKernel L ((Pi.single i 1 : Fin r → ℕ) k) ((Pi.single j 1 : Fin r → ℕ) k) =
      if i = j then 1 else sineTrialOverlap L ^ 2 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact prod_eq_one fun k _ => sineTrialKernel_self hL _
  · have e : ∀ k, sineTrialKernel L ((Pi.single i 1 : Fin r → ℕ) k)
        ((Pi.single j 1 : Fin r → ℕ) k) =
        (if k = i then sineTrialOverlap L else 1) * (if k = j then sineTrialOverlap L else 1) := by
      intro k
      by_cases hki : k = i
      · subst hki
        simp [hij, sineTrialKernel_one_zero hL]
      · by_cases hkj : k = j
        · subst hkj
          simp [hki, sineTrialKernel_zero_one hL]
        · simp [hki, hkj, sineTrialKernel_self hL]
    rw [prod_congr rfl fun k _ => e k, prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp [hij, sq]

theorem prod_sineTrialKernel_single_zero (hL : 2 ≤ L) (i : Fin r) :
    ∏ k, sineTrialKernel L ((Pi.single i 1 : Fin r → ℕ) k) ((0 : Fin r → ℕ) k) =
      sineTrialOverlap L := by
  have e : ∀ k, sineTrialKernel L ((Pi.single i 1 : Fin r → ℕ) k) ((0 : Fin r → ℕ) k) =
      if k = i then sineTrialOverlap L else 1 := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [sineTrialKernel_one_zero hL]
    · simp [hki, sineTrialKernel_self hL]
  rw [prod_congr rfl fun k _ => e k, prod_ite_eq']
  simp

theorem prod_sineTrialKernel_zero_single (hL : 2 ≤ L) (j : Fin r) :
    ∏ k, sineTrialKernel L ((0 : Fin r → ℕ) k) ((Pi.single j 1 : Fin r → ℕ) k) =
      sineTrialOverlap L := by
  have e : ∀ k, sineTrialKernel L ((0 : Fin r → ℕ) k) ((Pi.single j 1 : Fin r → ℕ) k) =
      if k = j then sineTrialOverlap L else 1 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [sineTrialKernel_zero_one hL]
    · simp [hkj, sineTrialKernel_self hL]
  rw [prod_congr rfl fun k _ => e k, prod_ite_eq']
  simp

theorem prod_sineTrialKernel_zero_zero (hL : 2 ≤ L) :
    ∏ k, sineTrialKernel L ((0 : Fin r → ℕ) k) ((0 : Fin r → ℕ) k) = 1 :=
  prod_eq_one fun _ _ => sineTrialKernel_self hL _

theorem sum_sum_ite_eq_one (r : ℕ) (x : ℝ) :
    ∑ i : Fin r, ∑ j : Fin r, (if i = j then (1 : ℝ) else x) = r * (r * x + (1 - x)) := by
  have e : ∀ i j : Fin r, (if i = j then (1 : ℝ) else x) = x + if i = j then 1 - x else 0 := by
    intro i j; split_ifs <;> ring
  simp only [e, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem sum_comm_four_finset {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (v : Finset δ) (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ e ∈ v, f a b c e =
      ∑ c ∈ u, ∑ e ∈ v, ∑ a ∈ s, ∑ b ∈ t, f a b c e := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ e ∈ v, f a b c e
      = ∑ a ∈ s, ∑ c ∈ u, ∑ e ∈ v, ∑ b ∈ t, f a b c e := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm

theorem sum_comm_three_finset {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, f a b c :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

/-- **The trial vector**: nonnegative, unit, supported on strictly decreasing diagrams, and
`vᵀ (RRᵀ) v = d + (d-1)(d-2)(1-ε_g)² + 2(d-1)(1-ε_g)` with `d = r + 1`
[YRC, Lemma `lemma-opt-tomography`, proof]. -/
theorem youngTrialVec_spec (hr : 1 ≤ r) (hL : 2 ≤ L) (hm : extra + youngGridBoxes r L = m) :
    (∀ l, 0 ≤ youngTrialVec r L extra m l) ∧
      youngTrialVec r L extra m ⬝ᵥ youngTrialVec r L extra m = 1 ∧
      (∀ l, youngTrialVec r L extra m l ≠ 0 → StrictAnti l.1) ∧
      youngTrialVec r L extra m ⬝ᵥ
          ((youngIncidence (r + 1) m * (youngIncidence (r + 1) m)ᵀ) *ᵥ youngTrialVec r L extra m)
        = (r + 1 : ℝ) + r * (r - 1) * (1 - sineTrialDefect L) ^ 2 +
          2 * r * (1 - sineTrialDefect L) := by
  refine ⟨fun l => sum_nonneg fun p _ => ?_, ?_, ?_, ?_⟩
  · split_ifs
    · exact youngGridAmp_nonneg L p
    · exact le_rfl
  · -- unit norm
    have h1 := youngTrialVec_dotProduct_mulVec (L := L) (extra := extra) hr hm 1
      (fun x y => if x = y then 1 else 0) (fun l l' => by
        simp only [Matrix.one_apply, Subtype.ext_iff])
    rw [one_mulVec] at h1
    rw [h1]
    refine Eq.trans (sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => ?_)
      ((sum_youngGridAmp_mul_ite 0 0).trans (prod_sineTrialKernel_zero_zero hL))
    simp only [youngGridEmbed_eq_iff (mem_youngGrid.mp hp) (mem_youngGrid.mp hp')]
  · intro l hl
    obtain ⟨p, hp, hpl⟩ : ∃ p ∈ youngGrid (Fin r) L, youngGridEmbed r L extra p = l.1 := by
      by_contra hc
      simp only [not_exists, not_and] at hc
      exact hl (sum_eq_zero fun p hp => by simp [hc p hp])
    rw [← hpl]
    exact youngGridEmbed_strictAnti (mem_youngGrid.mp hp)
  · rw [youngTrialVec_dotProduct_mulVec hr hm _
      (fun x y => ∑ a, ∑ b, if x + Pi.single a 1 = y + Pi.single b 1 ∧
        Antitone (x + Pi.single a 1) then (1 : ℝ) else 0)
      fun l l' => by rw [youngIncidence_mul_transpose_apply]]
    have e : ∀ p ∈ youngGrid (Fin r) L, ∀ p' ∈ youngGrid (Fin r) L,
        youngGridAmp L p * youngGridAmp L p' *
          (∑ a, ∑ b, if youngGridEmbed r L extra p + Pi.single a 1 =
            youngGridEmbed r L extra p' + Pi.single b 1 ∧
            Antitone (youngGridEmbed r L extra p + Pi.single a 1) then (1 : ℝ) else 0) =
        (∑ i, ∑ j, youngGridAmp L p * youngGridAmp L p' *
            if p + Pi.single i 1 = p' + Pi.single j 1 then 1 else 0) +
          (∑ i, youngGridAmp L p * youngGridAmp L p' *
            if p + Pi.single i 1 = p' + 0 then 1 else 0) +
          (∑ j, youngGridAmp L p * youngGridAmp L p' *
            if p + 0 = p' + Pi.single j 1 then 1 else 0) +
          youngGridAmp L p * youngGridAmp L p' * (if p + 0 = p' + 0 then 1 else 0) := by
      intro p hp p' hp'
      rw [youngIncidenceCount_youngGridEmbed (mem_youngGrid.mp hp) (mem_youngGrid.mp hp')]
      simp only [mul_add, mul_sum]
    rw [sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => e p hp p' hp']
    simp only [sum_add_distrib]
    set G := youngGrid (Fin r) L
    set Q := youngGridAmp (r := r) L
    have h1 : (∑ p ∈ G, ∑ p' ∈ G, ∑ i, ∑ j, Q p * Q p' *
        if p + Pi.single i 1 = p' + Pi.single j 1 then (1 : ℝ) else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i = j then (1 : ℝ) else sineTrialOverlap L ^ 2 := by
      rw [sum_comm_four_finset]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        (sum_youngGridAmp_mul_ite _ _).trans (prod_sineTrialKernel_single_single hL i j)
    have h2 : (∑ p ∈ G, ∑ p' ∈ G, ∑ i, Q p * Q p' *
        if p + Pi.single i 1 = p' + 0 then (1 : ℝ) else 0) =
        ∑ _i : Fin r, sineTrialOverlap L := by
      rw [sum_comm_three_finset]
      exact sum_congr rfl fun i _ =>
        (sum_youngGridAmp_mul_ite _ _).trans (prod_sineTrialKernel_single_zero hL i)
    have h3 : (∑ p ∈ G, ∑ p' ∈ G, ∑ j, Q p * Q p' *
        if p + 0 = p' + Pi.single j 1 then (1 : ℝ) else 0) =
        ∑ _j : Fin r, sineTrialOverlap L := by
      rw [sum_comm_three_finset]
      exact sum_congr rfl fun j _ =>
        (sum_youngGridAmp_mul_ite _ _).trans (prod_sineTrialKernel_zero_single hL j)
    have h4 : (∑ p ∈ G, ∑ p' ∈ G, Q p * Q p' *
        if p + 0 = p' + 0 then (1 : ℝ) else 0) = 1 :=
      (sum_youngGridAmp_mul_ite _ _).trans (prod_sineTrialKernel_zero_zero hL)
    rw [h1, h2, h3, h4, sum_sum_ite_eq_one]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sineTrialDefect]
    ring

end TrialVec

/-! ### Existence statements and bounds -/

/-- `d + (d-1)(d-2)(1-ε)² + 2(d-1)(1-ε) = d² - 2(d-1)²ε + (d-1)(d-2)ε²` (`d = r + 1`). -/
theorem yrc_score_identity (r ε : ℝ) :
    (r + 1) + r * (r - 1) * (1 - ε) ^ 2 + 2 * r * (1 - ε) =
      (r + 1) ^ 2 - 2 * r ^ 2 * ε + r * (r - 1) * ε ^ 2 := by
  ring

/-- [YRC, Lemma `lemma-opt-tomography`, last step]: `… ≥ d² - 2(d-1)² ε`. -/
theorem yrc_score_ge {r : ℝ} (hr : 1 ≤ r) (ε : ℝ) :
    (r + 1) ^ 2 - 2 * r ^ 2 * ε ≤ (r + 1) + r * (r - 1) * (1 - ε) ^ 2 + 2 * r * (1 - ε) := by
  rw [yrc_score_identity]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r) (by linarith : (0 : ℝ) ≤ r - 1))
    (sq_nonneg ε)]

theorem youngIncidence_nonneg (d m : ℕ) (l : YoungRows d m) (μ : YoungRows d (m + 1)) :
    0 ≤ youngIncidence d m l μ := by
  unfold youngIncidence; rw [of_apply]; split_ifs <;> norm_num

theorem youngRows_nonempty (r n : ℕ) : Nonempty (YoungRows (r + 1) n) := by
  refine ⟨⟨Pi.single 0 n, mem_youngRowsFinset.mpr ⟨by simp, fun x y hxy => ?_⟩⟩⟩
  by_cases hy : y = 0
  · subst hy
    rw [le_antisymm hxy (Fin.zero_le _)]
  · simp [Pi.single_apply, hy]

/-- **Estimation trial vector** [YRC, Lemma `lemma-opt-tomography`]: for `d = r + 1 ≥ 2`, a grid
size `L ≥ 2` and `m` boxes with `r L (3r + 1) ≤ 2m + 2r²`, there is a unit nonnegative vector
on `𝕐^d_m`, supported on strictly decreasing diagrams, with
`vᵀ (RRᵀ) v = d + (d-1)(d-2)(1-ε_g)² + 2(d-1)(1-ε_g)`. -/
theorem exists_estimationTrialVec {r L m : ℕ} (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hm : r * L * (3 * r + 1) ≤ 2 * m + 2 * r * r) :
    ∃ v : YoungRows (r + 1) m → ℝ, (∀ l, 0 ≤ v l) ∧ v ⬝ᵥ v = 1 ∧
      (∀ l, v l ≠ 0 → StrictAnti l.1) ∧
      v ⬝ᵥ ((youngIncidence (r + 1) m * (youngIncidence (r + 1) m)ᵀ) *ᵥ v) =
        (r + 1 : ℝ) + r * (r - 1) * (1 - sineTrialDefect L) ^ 2 +
          2 * r * (1 - sineTrialDefect L) := by
  have hb := two_mul_youngGridBoxes (r := r) (show 1 ≤ L by omega)
  have hle : youngGridBoxes r L ≤ m := by nlinarith
  exact ⟨_, youngTrialVec_spec (extra := m - youngGridBoxes r L) hr hL (by omega)⟩

/-- **PBT trial vector**: transferring the estimation trial vector (`gramTransferVec`), a unit
nonnegative `w` on `𝕐^d_{m+1}` with `wᵀ (RᵀR) w ≥ d² - 2(d-1)² ε_g`. -/
theorem exists_pbtTrialVec {r L m : ℕ} (hr : 1 ≤ r) (hL : 2 ≤ L)
    (hm : r * L * (3 * r + 1) ≤ 2 * m + 2 * r * r) :
    ∃ w : YoungRows (r + 1) (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      ((r + 1 : ℕ) : ℝ) ^ 2 - 2 * r ^ 2 * sineTrialDefect L ≤
        w ⬝ᵥ (((youngIncidence (r + 1) m)ᵀ * youngIncidence (r + 1) m) *ᵥ w) := by
  obtain ⟨v, hv0, hv1, -, hvq⟩ := exists_estimationTrialVec hr hL hm
  have := youngRows_nonempty r (m + 1)
  obtain ⟨w, hw1, hwq, hw0⟩ :=
    exists_dotProduct_transpose_mul_mulVec_ge (youngIncidence (r + 1) m) hv1
  refine ⟨w, hw0 (youngIncidence_nonneg _ _) hv0, hw1, ?_⟩
  refine le_trans ?_ hwq
  rw [hvq]
  push_cast
  exact yrc_score_ge (by exact_mod_cast hr) _

/-- The constant `a_d = π (d-1)² (3d-2)/d` of the finite PBT bound. -/
noncomputable def pbtYrcConstant (d : ℕ) : ℝ := π * ((d : ℝ) - 1) ^ 2 * (3 * d - 2) / d

/-- **Finite optimized-PBT weights**: for `d ≥ 2` and `m ≥ 2d(d-1)` there is a unit nonnegative
weight vector `w` on Young diagrams with `m + 1` boxes and at most `d` rows with
`1 - wᵀ (RᵀR/d²) w ≤ (a_d/m)²`, `a_d = π(d-1)²(3d-2)/d`. -/
theorem exists_pbtTrialVec_le_sq {d m : ℕ} (hd : 2 ≤ d) (hm : 2 * d * (d - 1) ≤ m) :
    ∃ w : YoungRows d (m + 1) → ℝ, (∀ μ, 0 ≤ w μ) ∧ w ⬝ᵥ w = 1 ∧
      1 - w ⬝ᵥ (((youngIncidence d m)ᵀ * youngIncidence d m) *ᵥ w) / (d : ℝ) ^ 2 ≤
        (pbtYrcConstant d / m) ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  simp only [Nat.add_sub_cancel] at hm
  set k := r * (3 * r + 1) with hk_def
  have hk : 0 < k := by positivity
  set L := max 2 (m / k + 1) with hL_def
  have hL2 : 2 ≤ L := le_max_left _ _
  have hmL : m ≤ L * k := by
    have h1 := Nat.lt_div_mul_add (a := m) hk
    have h2 : (m / k + 1) * k ≤ L * k := Nat.mul_le_mul_right k (le_max_right _ _)
    rw [add_mul, one_mul] at h2
    omega
  have hcond : r * L * (3 * r + 1) ≤ 2 * m + 2 * r * r := by
    have e : r * L * (3 * r + 1) = L * k := by rw [hk_def]; ring
    rw [e]
    rcases le_total 2 (m / k + 1) with h | h
    · rw [hL_def, max_eq_right h, add_mul, one_mul]
      have := Nat.div_mul_le_self m k
      nlinarith
    · rw [hL_def, max_eq_left h]
      nlinarith
  obtain ⟨w, hw0, hw1, hwq⟩ := exists_pbtTrialVec hr hL2 hcond
  refine ⟨w, hw0, hw1, ?_⟩
  set F := w ⬝ᵥ (((youngIncidence (r + 1) m)ᵀ * youngIncidence (r + 1) m) *ᵥ w)
  set ε := sineTrialDefect L
  have hε := sineTrialDefect_le hL2
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hmR : (0 : ℝ) < m := by
    have : 0 < m := by nlinarith
    exact_mod_cast this
  have hmLR : (m : ℝ) ≤ L * (r * (3 * r + 1)) := by
    have : ((L * k : ℕ) : ℝ) = L * (r * (3 * r + 1)) := by rw [hk_def]; push_cast; ring
    rw [← this]; exact_mod_cast hmL
  have hD : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
  -- `1 - F/d² ≤ 2r²ε/d²`
  have h1 : 1 - F / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * r ^ 2 * ε / ((r + 1 : ℕ) : ℝ) ^ 2 := by
    rw [one_sub_div hD.ne']
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  -- `2r²ε ≤ π² r² / L²`
  have hL0 : (0 : ℝ) < L := by linarith
  have h2 : 2 * r ^ 2 * ε ≤ π ^ 2 * r ^ 2 / (L : ℝ) ^ 2 := by
    calc 2 * r ^ 2 * ε ≤ 2 * r ^ 2 * (π ^ 2 / (2 * L ^ 2)) :=
          mul_le_mul_of_nonneg_left hε (by positivity)
      _ = π ^ 2 * r ^ 2 / (L : ℝ) ^ 2 := by field_simp
  -- `π² r²/L² ≤ π² r² k²/m²`
  have h3 : π ^ 2 * r ^ 2 / (L : ℝ) ^ 2 ≤ π ^ 2 * r ^ 2 * (r * (3 * r + 1)) ^ 2 / (m : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (m : ℝ) ^ 2 ≤ (L * (r * (3 * r + 1))) ^ 2 := pow_le_pow_left₀ hmR.le hmLR 2
    have hc : 0 ≤ π ^ 2 * (r : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq hc]
  calc 1 - F / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * r ^ 2 * ε / ((r + 1 : ℕ) : ℝ) ^ 2 := h1
    _ ≤ (π ^ 2 * r ^ 2 * (r * (3 * r + 1)) ^ 2 / (m : ℝ) ^ 2) / ((r + 1 : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (h2.trans h3) hD.le
    _ = (pbtYrcConstant (r + 1) / m) ^ 2 := by
        unfold pbtYrcConstant
        push_cast
        field_simp
        ring

/-- YRC's grid size `N = ⌊(2n/(d-1) + d - 2)/(3d-2)⌋` [YRC, Eq. `N`], `n = m` queries. -/
def yrcGridSize (d m : ℕ) : ℕ := (2 * m + (d - 2) * (d - 1)) / ((3 * d - 2) * (d - 1))

/-- YRC's grid fits into `m` boxes with our offsets. -/
theorem yrcGridSize_fits {d m : ℕ} (hd : 2 ≤ d) :
    (d - 1) * yrcGridSize d m * (3 * (d - 1) + 1) ≤ 2 * m + 2 * (d - 1) * (d - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold yrcGridSize
  rw [show 3 * (r + 1) - 2 = 3 * r + 1 by omega, show r + 1 - 2 = r - 1 by omega,
    Nat.add_sub_cancel]
  have := Nat.div_mul_le_self (2 * m + (r - 1) * r) ((3 * r + 1) * r)
  have h2 : (r - 1) * r ≤ 2 * r * r := Nat.mul_le_mul_right r (by omega)
  calc r * ((2 * m + (r - 1) * r) / ((3 * r + 1) * r)) * (3 * r + 1)
      = (2 * m + (r - 1) * r) / ((3 * r + 1) * r) * ((3 * r + 1) * r) := by ring
    _ ≤ 2 * m + 2 * r * r := by omega

/-- `N ≥ c_{min,d} n` with `c_{min,d} = 2(1 - d(d-1)/n)/((3d-2)(d-1))` [YRC, Eq. `N-bound`]. -/
theorem yrcGridSize_ge {d m : ℕ} (hd : 2 ≤ d) :
    2 * ((m : ℝ) - d * (d - 1)) / ((3 * d - 2) * (d - 1)) ≤ yrcGridSize d m := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  unfold yrcGridSize
  rw [show 3 * (r + 1) - 2 = 3 * r + 1 by omega, show r + 1 - 2 = r - 1 by omega,
    Nat.add_sub_cancel]
  have hden : 0 < (3 * r + 1) * r := by positivity
  have h := Nat.lt_div_mul_add (a := 2 * m + (r - 1) * r) hden
  set q := (2 * m + (r - 1) * r) / ((3 * r + 1) * r)
  have hR : ((2 * m + (r - 1) * r : ℕ) : ℝ) < q * ((3 * r + 1) * r) + (3 * r + 1) * r := by
    exact_mod_cast h
  have hsub : (((r - 1 : ℕ)) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  push_cast at hR ⊢
  rw [hsub] at hR
  have hdenR : (0 : ℝ) < (3 * ((r : ℝ) + 1) - 2) * ((r : ℝ) + 1 - 1) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  rw [div_le_iff₀ hdenR]
  nlinarith

/-- **YRC's Lemma `lemma-opt-tomography`** with YRC's own grid size `L = yrcGridSize d m ≥ 2`:
a unit nonnegative `v` on `𝕐^d_m`, supported on strictly decreasing diagrams, with
`vᵀ S v = vᵀ RRᵀ v = d + (d-1)(d-2)(1-ε_g)² + 2(d-1)(1-ε_g)` and
`1 - vᵀ S v/d² ≤ 2(d-1)²ε_g/d² ≤ π²(d-1)²/(d²L²)` (half of the printed
`2π²(d-1)²/(d²L²)`). -/
theorem exists_yrcTrialVec {d m : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ yrcGridSize d m) :
    ∃ v : YoungRows d m → ℝ, (∀ l, 0 ≤ v l) ∧ v ⬝ᵥ v = 1 ∧
      v ⬝ᵥ (yrcScoreMatrix d m *ᵥ v) =
        v ⬝ᵥ ((youngIncidence d m * (youngIncidence d m)ᵀ) *ᵥ v) ∧
      v ⬝ᵥ (yrcScoreMatrix d m *ᵥ v) =
        (d : ℝ) + (d - 1) * (d - 2) * (1 - sineTrialDefect (yrcGridSize d m)) ^ 2 +
          2 * (d - 1) * (1 - sineTrialDefect (yrcGridSize d m)) ∧
      1 - v ⬝ᵥ (yrcScoreMatrix d m *ᵥ v) / (d : ℝ) ^ 2 ≤
        π ^ 2 * ((d : ℝ) - 1) ^ 2 / ((d : ℝ) ^ 2 * (yrcGridSize d m : ℝ) ^ 2) := by
  have hfit := yrcGridSize_fits (m := m) hd
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  simp only [Nat.add_sub_cancel] at hfit
  set L := yrcGridSize (r + 1) m
  obtain ⟨v, hv0, hv1, hvs, hvq⟩ := exists_estimationTrialVec hr hL (by linarith)
  have hS := dotProduct_yrcScoreMatrix_mulVec_eq v hvs
  refine ⟨v, hv0, hv1, hS, ?_, ?_⟩
  · rw [hS, hvq]; push_cast; ring
  · rw [hS, hvq]
    have hε := sineTrialDefect_le hL
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hge := yrc_score_ge hrR (sineTrialDefect L)
    push_cast
    simp only [add_sub_cancel_right]
    have hD : (0 : ℝ) < ((r : ℝ) + 1) ^ 2 := by positivity
    rw [one_sub_div hD.ne', div_le_div_iff₀ hD (by positivity)]
    have h2 : 2 * (r : ℝ) ^ 2 * sineTrialDefect L ≤ π ^ 2 * r ^ 2 / (L : ℝ) ^ 2 := by
      calc 2 * (r : ℝ) ^ 2 * sineTrialDefect L ≤ 2 * r ^ 2 * (π ^ 2 / (2 * L ^ 2)) :=
            mul_le_mul_of_nonneg_left hε (by positivity)
        _ = π ^ 2 * r ^ 2 / (L : ℝ) ^ 2 := by field_simp
    rw [le_div_iff₀ (by positivity)] at h2
    have hX : (r + 1 : ℝ) ^ 2 - ((r : ℝ) + 1 + r * (r - 1) * (1 - sineTrialDefect L) ^ 2 +
        2 * r * (1 - sineTrialDefect L)) ≤ 2 * r ^ 2 * sineTrialDefect L := by linarith
    have hDL : (0 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hX hDL, mul_le_mul_of_nonneg_right h2 hD.le]

end NLQC.Math
