module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Carathéodory reduction of nonnegative weights
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

section Sparse

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V]

/-- **Carathéodory reduction.** Let `τ` be positive on every nonzero `v_j` and `b_j ≤ 0` whenever
`v_j = 0`. Every nonnegative weight vector `w` has a nonnegative replacement `w'` with the same
weighted sum `Σ w'_j v_j = Σ w_j v_j`, at most `dim V` nonzero entries, and a linear objective
`Σ w'_j b_j ≥ Σ w_j b_j`. -/
theorem exists_sparse_weights (v : ι → V) (τ : V →ₗ[ℝ] ℝ) (hτ : ∀ j, v j ≠ 0 → 0 < τ (v j))
    (b : ι → ℝ) (hb : ∀ j, v j = 0 → b j ≤ 0) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ w' : ι → ℝ, (∀ j, 0 ≤ w' j) ∧ ∑ j, w' j • v j = ∑ j, w j • v j ∧
      (Finset.univ.filter fun j => w' j ≠ 0).card ≤ Module.finrank ℝ V ∧
      ∑ j, w j * b j ≤ ∑ j, w' j * b j := by
  classical
  induction hk : (Finset.univ.filter fun j => w j ≠ 0).card using Nat.strong_induction_on
    generalizing w with
  | _ k ih =>
  set T := Finset.univ.filter fun j => w j ≠ 0 with hT
  have hoff : ∀ j, j ∉ T → w j = 0 := fun j hj => by
    simpa [hT] using hj
  by_cases hsmall : T.card ≤ Module.finrank ℝ V
  · exact ⟨w, hw, rfl, hsmall, le_rfl⟩
  push Not at hsmall
  by_cases hzero : ∃ j ∈ T, v j = 0
  · -- drop an index with `v j = 0`
    obtain ⟨j₀, hj₀T, hj₀⟩ := hzero
    set w₁ := Function.update w j₀ 0
    have hw₁ : ∀ j, 0 ≤ w₁ j := fun j => by
      by_cases h : j = j₀
      · subst h; simp [w₁]
      · simp [w₁, h, hw j]
    have hsupp : (Finset.univ.filter fun j => w₁ j ≠ 0) ⊆ T.erase j₀ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases h : j = j₀
      · subst h; simp [w₁] at hj
      · simp only [w₁, Function.update_of_ne h] at hj
        exact Finset.mem_erase.mpr ⟨h, by simp [hT, hj]⟩
    have hlt : (Finset.univ.filter fun j => w₁ j ≠ 0).card < k := by
      have := Finset.card_le_card hsupp
      rw [Finset.card_erase_of_mem hj₀T] at this
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j₀, hj₀T⟩
      omega
    obtain ⟨w', hw', hsum, hcard, hobj⟩ := ih _ hlt w₁ hw₁ rfl
    refine ⟨w', hw', ?_, hcard, ?_⟩
    · rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = j₀
      · subst h; simp [w₁, hj₀]
      · simp [w₁, Function.update_of_ne h]
    · refine le_trans ?_ hobj
      have hsplit : ∀ u : ι → ℝ, ∑ j, u j * b j = u j₀ * b j₀ + ∑ j ∈ Finset.univ.erase j₀,
          u j * b j := fun u => (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
      rw [hsplit w, hsplit w₁]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, w₁ j * b j =
          ∑ j ∈ Finset.univ.erase j₀, w j * b j :=
        Finset.sum_congr rfl fun j hj => by
          simp only [w₁, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]
      simp only [w₁, Function.update_self, zero_mul, zero_add]
      nlinarith [hw j₀, hb j₀ hj₀]
  push Not at hzero
  -- a linear dependence on the support
  have hdep : ¬ LinearIndependent ℝ (fun t : T => v t) := fun hli => by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, t₀, ht₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  set α : ι → ℝ := fun j => if h : j ∈ T then g ⟨j, h⟩ else 0 with hα
  have hαv : ∑ j, α j • v j = 0 := by
    rw [← hg, ← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by simp [hα, hj]),
      ← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun t _ => by simp [hα, t.2]
  have hαoff : ∀ j, j ∉ T → α j = 0 := fun j hj => by simp [hα, hj]
  have hαne : ∃ j ∈ T, α j ≠ 0 := ⟨t₀, t₀.2, by simpa [hα, t₀.2] using ht₀⟩
  -- choose the sign with a nonnegative objective direction
  obtain ⟨β, hβv, hβoff, hβne, hβb⟩ : ∃ β : ι → ℝ, ∑ j, β j • v j = 0 ∧
      (∀ j, j ∉ T → β j = 0) ∧ (∃ j ∈ T, β j ≠ 0) ∧ 0 ≤ ∑ j, β j * b j := by
    by_cases hs : 0 ≤ ∑ j, α j * b j
    · exact ⟨α, hαv, hαoff, hαne, hs⟩
    · refine ⟨-α, ?_, fun j hj => by simp [hαoff j hj], ?_, ?_⟩
      · simp [neg_smul, Finset.sum_neg_distrib, hαv]
      · obtain ⟨j, hj, hne⟩ := hαne
        exact ⟨j, hj, by simpa using hne⟩
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        linarith
  -- a negative coefficient exists
  have hτsum : ∑ j, β j * τ (v j) = 0 := by
    have := congrArg τ hβv
    simpa [map_sum, map_smul, smul_eq_mul] using this
  have hneg : ∃ j ∈ T, β j < 0 := by
    by_contra hcon
    push Not at hcon
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ β j * τ (v j) := fun j _ => by
      by_cases hj : j ∈ T
      · exact mul_nonneg (hcon j hj) (hτ j (hzero j hj)).le
      · simp [hβoff j hj]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hτsum
    obtain ⟨j, hj, hne⟩ := hβne
    have h0 := hall j (Finset.mem_univ j)
    rcases mul_eq_zero.mp h0 with h | h
    · exact hne h
    · exact (hτ j (hzero j hj)).ne' h
  set N := T.filter fun j => β j < 0
  have hN : N.Nonempty := by
    obtain ⟨j, hj, hneg⟩ := hneg
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hneg⟩⟩
  obtain ⟨j₀, hj₀N, hmin⟩ := Finset.exists_min_image N (fun j => w j / (-β j)) hN
  have hj₀T : j₀ ∈ T := (Finset.mem_filter.mp hj₀N).1
  have hβj₀ : β j₀ < 0 := (Finset.mem_filter.mp hj₀N).2
  set t := w j₀ / (-β j₀) with ht
  have ht0 : 0 ≤ t := div_nonneg (hw j₀) (by linarith)
  set w₁ : ι → ℝ := fun j => w j + t * β j
  have hw₁ : ∀ j, 0 ≤ w₁ j := fun j => by
    by_cases hβj : β j < 0
    · have hjT : j ∈ T := by
        by_contra hjT
        rw [hβoff j hjT] at hβj
        exact lt_irrefl _ hβj
      have hle := hmin j (Finset.mem_filter.mpr ⟨hjT, hβj⟩)
      have hpos : 0 < -β j := by linarith
      rw [le_div_iff₀ hpos] at hle
      simp only [w₁]
      nlinarith
    · push Not at hβj
      exact add_nonneg (hw j) (mul_nonneg ht0 hβj)
  have hw₁j₀ : w₁ j₀ = 0 := by
    have hne : β j₀ ≠ 0 := hβj₀.ne
    have h1 : w j₀ / (-β j₀) * β j₀ = -w j₀ := by
      field_simp
    simp only [w₁, ht, h1, add_neg_cancel]
  have hsupp : (Finset.univ.filter fun j => w₁ j ≠ 0) ⊆ T.erase j₀ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hw₁j₀), ?_⟩
    by_contra hjT
    exact hj (by simp [w₁, hoff j hjT, hβoff j hjT])
  have hlt : (Finset.univ.filter fun j => w₁ j ≠ 0).card < k := by
    have := Finset.card_le_card hsupp
    rw [Finset.card_erase_of_mem hj₀T] at this
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j₀, hj₀T⟩
    omega
  obtain ⟨w', hw', hsum, hcard, hobj⟩ := ih _ hlt w₁ hw₁ rfl
  refine ⟨w', hw', ?_, hcard, ?_⟩
  · rw [hsum]
    simp only [w₁, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hβv,
      smul_zero, add_zero]
  · refine le_trans ?_ hobj
    simp only [w₁, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    nlinarith [mul_nonneg ht0 hβb]

end Sparse

section Reindex

/-- **Enumerating a small support.** If `w` has at most `m` nonzero entries (and `ι` is
nonempty), there are indices `g : Fin m → ι` and weights `w'` (each `0` or `w (g i)`) with the
same weighted sums `Σ_i w'_i F(g i) = Σ_j w_j F_j` of every family `F`. -/
theorem exists_fin_reweight {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : ι → ℝ)
    {m : ℕ} (hm : (Finset.univ.filter fun j => w j ≠ 0).card ≤ m) :
    ∃ g : Fin m → ι, ∃ w' : Fin m → ℝ, (∀ i, w' i = 0 ∨ w' i = w (g i)) ∧
      (∀ F : ι → ℝ, ∑ i, w' i * F (g i) = ∑ j, w j * F j) ∧
      ∀ {M : Type*} [AddCommMonoid M] [Module ℝ M] (F : ι → M),
        ∑ i, w' i • F (g i) = ∑ j, w j • F j := by
  classical
  set T := Finset.univ.filter fun j => w j ≠ 0
  let emb : T ↪ Fin m := T.equivFin.toEmbedding.trans (Fin.castLEEmb hm)
  let pick : Fin m → Option T := fun i => if h : ∃ t, emb t = i then some h.choose else none
  have hpick : ∀ t, pick (emb t) = some t := fun t => by
    have h : ∃ t', emb t' = emb t := ⟨t, rfl⟩
    simp only [pick, h, dite_true, Option.some.injEq]
    exact emb.injective h.choose_spec
  have hpick' : ∀ i, i ∉ Set.range emb → pick i = none := fun i hi => by
    have h : ¬ ∃ t, emb t = i := fun ⟨t, ht⟩ => hi ⟨t, ht⟩
    simp only [pick, h, dite_false]
  let g : Fin m → ι := fun i => ((pick i).map Subtype.val).getD (Classical.arbitrary ι)
  let w' : Fin m → ℝ := fun i => ((pick i).map fun t => w t).getD 0
  have hr : ∀ i, i ∉ Set.range emb → w' i = 0 := fun i hi => by simp [w', hpick' i hi]
  have hg : ∀ t : T, w' (emb t) = w t ∧ g (emb t) = t := fun t => by simp [w', g, hpick t]
  have hT0 : ∀ j ∈ Finset.univ, j ∉ T → w j = 0 := fun j _ hj => by
    simpa [T] using hj
  refine ⟨g, w', fun i => ?_, fun F => ?_, fun {M} _ _ F => ?_⟩
  rotate_left
  · rw [← Fintype.sum_of_injective emb emb.injective (fun t => w t * F t) _
      (fun i hi => by simp [hr i hi]) (fun t => by rw [(hg t).1, (hg t).2]),
      Finset.sum_coe_sort T (fun j => w j * F j)]
    exact Finset.sum_subset (Finset.subset_univ T) fun j h hj => by simp [hT0 j h hj]
  · rw [← Fintype.sum_of_injective emb emb.injective (fun t => w t • F t) _
      (fun i hi => by simp [hr i hi]) (fun t => by rw [(hg t).1, (hg t).2]),
      Finset.sum_coe_sort T (fun j => w j • F j)]
    exact Finset.sum_subset (Finset.subset_univ T) fun j h hj => by simp [hT0 j h hj]
  rcases h : pick i with _ | t
  · left; simp [w', h]
  · right; simp [w', g, h]

end Reindex

section Hermitian

variable {n : Type*}

variable (n) in
/-- **Real coordinates of Hermitian matrices**: `M ↦ (Re M_{ij} + Im M_{ij})_{ij}`, an
`ℝ`-linear map into `ℝ^{n × n}` that is injective on Hermitian matrices. -/
def hermCoords : Matrix n n ℂ →ₗ[ℝ] (n × n → ℝ) where
  toFun M p := (M p.1 p.2).re + (M p.1 p.2).im
  map_add' M N := by
    funext p
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, Pi.add_apply]
    ring
  map_smul' r M := by
    funext p
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

theorem hermCoords_apply (M : Matrix n n ℂ) (p : n × n) :
    hermCoords n M p = (M p.1 p.2).re + (M p.1 p.2).im := rfl

/-- `hermCoords` is injective on Hermitian matrices. -/
theorem hermCoords_eq_zero {M : Matrix n n ℂ} (hM : M.IsHermitian) (h : hermCoords n M = 0) :
    M = 0 := by
  ext i j
  have h1 := congrFun h (i, j)
  have h2 := congrFun h (j, i)
  have hji : M j i = star (M i j) := by
    rw [← hM.apply i j, star_star]
  simp only [hermCoords_apply, Pi.zero_apply] at h1 h2
  rw [hji, Complex.star_def, Complex.conj_re, Complex.conj_im] at h2
  apply Complex.ext <;> simp <;> linarith

/-- On Hermitian matrices, the diagonal coordinates sum to the real part of the trace. -/
theorem sum_hermCoords_diag [Fintype n] {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ∑ i, hermCoords n M (i, i) = (trace M).re := by
  simp only [hermCoords_apply, trace, diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (M i i).im = 0 := by
    have := hM.apply i i
    rw [Complex.star_def] at this
    exact Complex.conj_eq_iff_im.mp this
  rw [h, add_zero]

/-- The diagonal-sum functional on `ℝ^{n × n}`. -/
def hermDiagSum [Fintype n] : (n × n → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ i, g (i, i)
  map_add' g h := by simp [Finset.sum_add_distrib]
  map_smul' r g := by simp [Finset.mul_sum]

/-- **Outcome reduction for an instrument** (the Carathéodory step of `lem:strategy-form`). For
Kraus operators `K_j` on `ℂ^n` (any output spaces) and real numbers `b_j` with `b_j ≤ 0`
whenever `K_j = 0`, there are `g : Fin (n²) → J` and weights `w ≥ 0` with
`Σ_i w_i K_{g i}† K_{g i} = Σ_j K_j† K_j` and `Σ_j b_j ≤ Σ_i w_i b_{g i}`. -/
theorem exists_fin_reweight_kraus [Fintype n] [DecidableEq n] {J : Type*} [Fintype J]
    [DecidableEq J] [Nonempty J]
    {o : J → Type*} [∀ j, Fintype (o j)] (K : (j : J) → Matrix (o j) n ℂ) (b : J → ℝ)
    (hb : ∀ j, K j = 0 → b j ≤ 0) :
    ∃ g : Fin (Fintype.card n ^ 2) → J, ∃ w : Fin (Fintype.card n ^ 2) → ℝ, (∀ i, 0 ≤ w i) ∧
      ∑ i, (w i : ℂ) • ((K (g i))ᴴ * K (g i)) = ∑ j, (K j)ᴴ * K j ∧
      ∑ j, b j ≤ ∑ i, w i * b (g i) := by
  classical
  set M : J → Matrix n n ℂ := fun j => (K j)ᴴ * K j
  have hMh : ∀ j, (M j).IsHermitian := fun j => isHermitian_conjTranspose_mul_self _
  have hM0 : ∀ j, M j = 0 ↔ K j = 0 := fun j => conjTranspose_mul_self_eq_zero
  have hv0 : ∀ j, hermCoords n (M j) = 0 → K j = 0 := fun j h =>
    (hM0 j).mp (hermCoords_eq_zero (hMh j) h)
  have hτ : ∀ j, hermCoords n (M j) ≠ 0 → 0 < hermDiagSum (hermCoords n (M j)) := fun j hne => by
    have hK : K j ≠ 0 := fun hK => hne (by rw [(hM0 j).mpr hK, map_zero])
    have hpsd : (M j).PosSemidef := posSemidef_conjTranspose_mul_self _
    have htr : trace (M j) ≠ 0 := fun h => hK ((hM0 j).mp (hpsd.trace_eq_zero_iff.mp h))
    have hnn := hpsd.trace_nonneg
    change 0 < ∑ i, hermCoords n (M j) (i, i)
    rw [sum_hermCoords_diag (hMh j)]
    rcases (Complex.nonneg_iff.mp hnn) with ⟨hre, him⟩
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm him.symm) htr
  obtain ⟨w', hw', hsum, hcard, hobj⟩ := exists_sparse_weights (fun j => hermCoords n (M j))
    hermDiagSum hτ b (fun j h => hb j (hv0 j h)) (fun _ => 1) (fun _ => zero_le_one)
  have hdim : Module.finrank ℝ (n × n → ℝ) = Fintype.card n ^ 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, sq]
  rw [hdim] at hcard
  obtain ⟨g, w, hw, hFr, hF⟩ := exists_fin_reweight w' hcard
  refine ⟨g, w, fun i => ?_, ?_, ?_⟩
  · rcases hw i with h | h <;> rw [h]
    exact hw' _
  · -- equal weighted sums of `hermCoords`, hence of Hermitian matrices
    have h1 : ∑ i, (w i : ℂ) • M (g i) = ∑ j, (w' j : ℂ) • M j := by
      have := hF (M := Matrix n n ℂ) M
      simpa only [Complex.coe_smul] using this
    have h2 : ∑ j, (w' j : ℂ) • M j = ∑ j, M j := by
      have hdiff : (∑ j, (w' j : ℂ) • M j - ∑ j, M j).IsHermitian := by
        unfold IsHermitian
        simp only [conjTranspose_sub, conjTranspose_sum, conjTranspose_smul, (hMh _).eq,
          Complex.star_def, Complex.conj_ofReal]
      have hzero : hermCoords n (∑ j, (w' j : ℂ) • M j - ∑ j, M j) = 0 := by
        rw [map_sub, map_sum, map_sum]
        simp only [Complex.coe_smul, map_smul]
        rw [hsum]
        simp
      exact sub_eq_zero.mp (hermCoords_eq_zero hdiff hzero)
    rw [h1, h2]
  · rw [hFr b]
    simpa using hobj

end Hermitian

end NLQC.Math
