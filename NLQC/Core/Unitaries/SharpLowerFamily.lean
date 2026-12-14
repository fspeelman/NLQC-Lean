module

public import NLQC.Core.Channels.MixtureTraceForm
public import NLQC.Core.Protocols.UnitaryDiagonal
public import NLQC.Core.Unitaries.SharpUpperFamily
public import NLQC.Core.Protocols.QubitSupport
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Chebyshev
public import NLQC.Core.Protocols.LocalComposition
public import NLQC.Core.Localization.MeasurementLocalization

@[expose] public section

/-!
# The families that make the lower bound of unitary synthesis sharp
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker ComplexOrder

section Basic

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- **The set `𝐖_ε^{(d)}` of [AKT, Appendix C]**: unitaries whose spectrum has a point of its
convex hull within `√(1 - ε²)` of `0`. -/
def sharpLowerSet (ε : ℝ) : Set (Matrix ι ι ℂ) :=
  {W | W ∈ unitaryGroup ι ℂ ∧ ∃ z ∈ convexHull ℝ (spectrum ℂ W), ‖z‖ ≤ √(1 - ε ^ 2)}

variable {ι}

theorem exists_weights_of_mem_convexHull_range {d : ι → ℂ} {z : ℂ}
    (hz : z ∈ convexHull ℝ (Set.range d)) :
    ∃ r : ι → ℝ, (∀ k, 0 ≤ r k) ∧ ∑ k, r k = 1 ∧ z = ∑ k, (r k : ℂ) * d k := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hz
  refine ⟨fun k => if k ∈ s then w k else 0, fun k => ?_, ?_, ?_⟩
  · simp only
    split_ifs with h
    exacts [hw0 k h, le_rfl]
  · rw [← hw1, Finset.sum_ite_mem, Finset.univ_inter]
  · rw [Finset.affineCombination_eq_linear_combination s d w hw1]
    have : ∀ x, ((if x ∈ s then w x else 0 : ℝ) : ℂ) * d x = if x ∈ s then (w x : ℂ) * d x
        else 0 := fun x => by split_ifs <;> simp
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Complex.real_smul]

/-- **[AKT, `ineq:A_epsilon`]** Every `W ∈ 𝐖_ε` is at least `ε` from the identity. -/
theorem le_diamondError_of_mem_sharpLowerSet {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {W : Matrix ι ι ℂ} (hW : W ∈ sharpLowerSet ι ε) :
    ε ≤ diamondError (adConj (1 : Matrix ι ι ℂ)) (adConj W) := by
  obtain ⟨hWu, z, hz, hzC⟩ := hW
  obtain ⟨Q, θ, hQ, hWQ⟩ := exists_unitary_diagonal_exp hWu
  rw [hWQ, spectrum_unitary_diagonal hQ] at hz
  obtain ⟨r, hr0, hr1, hzr⟩ := exists_weights_of_mem_convexHull_range hz
  set χ : ι × ι → ℂ := fun q => ((√(r q.2 / 1) : ℝ) : ℂ) * Q q.1 q.2
  have hQi : IsIsometry Q := mem_unitaryGroup_iff'.mp hQ
  have hdiag : ∀ k, (Qᴴ * Q) k k = 1 := fun k => by rw [show Qᴴ * Q = 1 from hQi, one_apply_eq]
  have hχ : star χ ⬝ᵥ χ = 1 := by
    have h := purification_inner Q hr0 one_pos 1 1
    simp only [one_kronecker_one, one_mulVec, conjTranspose_one, hdiag, mul_one] at h
    rw [h, ← Complex.ofReal_sum, ← Finset.sum_div, hr1, div_one, Complex.ofReal_one]
  have hinner : star (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ χ) ⬝ᵥ
      ((W ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ χ) = z := by
    rw [purification_inner Q hr0 one_pos 1 W, hzr, hWQ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Qᴴ * 1ᴴ * (Q * diagonal (fun k => exp (θ k * I)) * star Q) * Q =
        diagonal (fun k => exp (θ k * I)) := by
      rw [conjTranspose_one, Matrix.mul_one, star_eq_conjTranspose]
      simp only [← Matrix.mul_assoc, show Qᴴ * Q = 1 from hQi, Matrix.one_mul]
      rw [Matrix.mul_assoc, show Qᴴ * Q = 1 from hQi, Matrix.mul_one]
    rw [this, diagonal_apply_eq, div_one]
  have hW1 : IsIsometry W := mem_unitaryGroup_iff'.mp hWu
  have h := one_sub_normSq_le_diamondError_sq isIsometry_one hW1 χ hχ
  rw [hinner] at h
  have hz2 : ‖z‖ ^ 2 ≤ 1 - ε ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hzC 2
    rwa [Real.sq_sqrt (by nlinarith)] at this
  have he0 := diamondError_nonneg (adConj (1 : Matrix ι ι ℂ)) (adConj W)
  nlinarith

end Basic

section PairDiag

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `ζ = √(1 - ε²) + iε`, a unit complex number with real part `√(1 - ε²)`. -/
noncomputable def pairPhase (ε : ℝ) : ℂ := (√(1 - ε ^ 2) : ℂ) + ε * I

theorem normSq_pairPhase {ε : ℝ} (hε1 : ε ^ 2 ≤ 1) : Complex.normSq (pairPhase ε) = 1 := by
  rw [pairPhase, Complex.normSq_add_mul_I, Real.sq_sqrt (by linarith)]
  ring

/-- The diagonal unitary with `ζ` at `i`, `ζ̄` at `j` and `1` elsewhere. -/
noncomputable def pairDiag (ε : ℝ) (i j : ι) : Matrix ι ι ℂ :=
  diagonal fun m => if m = i then pairPhase ε else if m = j then starRingEnd ℂ (pairPhase ε)
    else 1

theorem re_pairPhase (ε : ℝ) : (pairPhase ε).re = √(1 - ε ^ 2) := by simp [pairPhase]

theorem pairDiag_mem {ε : ℝ} (hε1 : ε ^ 2 ≤ 1) (i j : ι) :
    pairDiag ε i j ∈ unitaryGroup ι ℂ := by
  have hn : star (pairPhase ε) * pairPhase ε = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, normSq_pairPhase hε1,
      Complex.ofReal_one]
  rw [mem_unitaryGroup_iff', pairDiag, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext m
  simp only [Pi.star_apply]
  split_ifs
  · exact hn
  · rw [star_def, Complex.conj_conj, mul_comm, ← Complex.star_def]; exact hn
  · simp

theorem pairDiag_mem_sharpLowerSet {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {i j : ι} (hij : i ≠ j) :
    pairDiag ε i j ∈ sharpLowerSet ι ε := by
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  refine ⟨pairDiag_mem hε2 i j, (1 / 2 : ℝ) • pairPhase ε + (1 / 2 : ℝ) • starRingEnd ℂ
    (pairPhase ε), ?_, ?_⟩
  · rw [pairDiag, spectrum_diagonal]
    have h1 : pairPhase ε ∈ Set.range fun m => if m = i then pairPhase ε else
        if m = j then starRingEnd ℂ (pairPhase ε) else 1 := ⟨i, by simp⟩
    have h2 : starRingEnd ℂ (pairPhase ε) ∈ Set.range fun m => if m = i then pairPhase ε else
        if m = j then starRingEnd ℂ (pairPhase ε) else 1 := ⟨j, by simp [Ne.symm hij]⟩
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ h2)
      (by norm_num) (by norm_num) (by norm_num)
  · have : (1 / 2 : ℝ) • pairPhase ε + (1 / 2 : ℝ) • starRingEnd ℂ (pairPhase ε) =
        ((√(1 - ε ^ 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [pairPhase]; ring
      · simp [pairPhase]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

end PairDiag

section Worst

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The trace form of a unitary diagonal in the eigenbasis of `V₀ = R S†`. -/
theorem traceForm_unitary_diagonal {R S Q : Matrix ι ι ℂ} (hS : IsIsometry S)
    (hQ : Q ∈ unitaryGroup ι ℂ) {lam : ι → ℂ} (hV : R * Sᴴ = Q * diagonal lam * star Q)
    (q : ι → ℝ) (e : ι → ℂ) :
    traceForm R S q (Q * diagonal e * star Q) =
      ∑ m, starRingEnd ℂ (lam m) * e m * ∑ k, (q k : ℂ) * Complex.normSq ((Qᴴ * S) m k) := by
  have hR : R = Q * diagonal lam * star Q * S := by
    rw [← hV, Matrix.mul_assoc, show Sᴴ * S = 1 from hS, Matrix.mul_one]
  have hQQ : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp hQ
  have hprod : Rᴴ * (Q * diagonal e * star Q) * S =
      (Qᴴ * S)ᴴ * diagonal (fun m => starRingEnd ℂ (lam m) * e m) * (Qᴴ * S) := by
    rw [hR]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, star_eq_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ Q, hQQ, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    rfl
  rw [traceForm, hprod]
  generalize Qᴴ * S = P
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- The weights `pₘ = ∑ₖ qₖ |(Q† S)ₘₖ|²` form a probability vector. -/
theorem weights_unitary {S Q : Matrix ι ι ℂ} (hS : IsIsometry S) (hQ : Q ∈ unitaryGroup ι ℂ)
    {q : ι → ℝ} (hq1 : ∑ k, q k = 1) :
    ∑ m, ∑ k, q k * Complex.normSq ((Qᴴ * S) m k) = 1 := by
  have hP : IsIsometry (Qᴴ * S) :=
    (isIsometry_conjTranspose_of_square (mem_unitaryGroup_iff'.mp hQ)).mul hS
  generalize Qᴴ * S = P at hP ⊢
  have hcol : ∀ k, ∑ m, Complex.normSq (P m k) = 1 := by
    intro k
    have h := congrFun (congrFun hP k) k
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at h
    have : ((∑ m, Complex.normSq (P m k) : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    exact_mod_cast this
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hcol, mul_one, hq1]

/-- Two smallest weights of a probability vector on `d ≥ 2` points sum to at most `2/d`. -/
theorem exists_pair_sum_le (hd : 2 ≤ Fintype.card ι) {p : ι → ℝ} (hp1 : ∑ m, p m = 1) :
    ∃ i j, i ≠ j ∧ p i + p j ≤ 2 / Fintype.card ι := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ p hne
  have hne' : (Finset.univ.erase i).Nonempty := by
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) i
    exact ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ p hne'
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  refine ⟨i, j, Ne.symm hji, ?_⟩
  have hd' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hsum : ∑ m, p m = p i + ∑ m ∈ Finset.univ.erase i, p m :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrest : (Fintype.card ι - 1 : ℝ) * p j ≤ ∑ m ∈ Finset.univ.erase i, p m := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase i) p (p j) hjmin
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (by omega)] at this
    simpa using this
  have hij : p i ≤ p j := hi j (Finset.mem_univ j)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The pair step of `ineq:A_supW`: for unit `x` with `Re x ≥ C` (`C = √(1-ε²)`) there is a
unit `z` with `Re z = C` and `Re(x̄ z) ≥ C`. -/
theorem exists_pair_rotation {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {x : ℂ}
    (hx : Complex.normSq x = 1) (hxC : √(1 - ε ^ 2) ≤ x.re) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ z.re = √(1 - ε ^ 2) ∧
      √(1 - ε ^ 2) ≤ (starRingEnd ℂ x * z).re := by
  set C := √(1 - ε ^ 2)
  have hC2 : C ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  set σ : ℝ := if 0 ≤ x.im then 1 else -1
  have hσ : σ * x.im = |x.im| := by
    simp only [σ]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hσ2 : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  refine ⟨C + σ * ε * I, ?_, by simp, ?_⟩
  · rw [show (C : ℂ) + σ * ε * I = (C : ℂ) + ((σ * ε : ℝ) : ℂ) * I by push_cast; ring,
      Complex.normSq_add_mul_I]
    nlinarith
  · have hre : (starRingEnd ℂ x * ((C : ℂ) + σ * ε * I)).re = x.re * C + |x.im| * ε := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.ofReal_re, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      rw [← hσ]; ring
    rw [hre]
    have hx2 : x.re ^ 2 + x.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hx; nlinarith
    have hxr1 : x.re ≤ 1 := by nlinarith [sq_nonneg x.im]
    -- `|Im x| ε ≥ C (1 - Re x)`, by squaring
    have hsq : (C * (1 - x.re)) ^ 2 ≤ (|x.im| * ε) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      have : x.im ^ 2 = 1 - x.re ^ 2 := by linarith
      rw [this, show ε ^ 2 = 1 - C ^ 2 by linarith]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x.re) (by nlinarith :
        (0 : ℝ) ≤ 1 + x.re - 2 * C ^ 2)]
    have hB : 0 ≤ |x.im| * ε := mul_nonneg (abs_nonneg _) hε0
    have h1 : C * (1 - x.re) ≤ |x.im| * ε := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith

theorem exists_pair_polar (θi θj : ℝ) :
    ∃ a x : ℂ, Complex.normSq a = 1 ∧ Complex.normSq x = 1 ∧ 0 ≤ x.re ∧
      exp (θi * I) = a * x ∧ exp (θj * I) = a * starRingEnd ℂ x := by
  set a₀ := exp (((θi + θj) / 2 : ℝ) * I)
  set x₀ := exp (((θi - θj) / 2 : ℝ) * I)
  have hn : ∀ t : ℝ, Complex.normSq (exp (t * I)) = 1 := fun t => by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hi : exp (θi * I) = a₀ * x₀ := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hj : exp (θj * I) = a₀ * starRingEnd ℂ x₀ := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  by_cases h0 : 0 ≤ x₀.re
  · exact ⟨a₀, x₀, hn _, hn _, h0, hi, hj⟩
  · refine ⟨-a₀, -x₀, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Complex.normSq_neg]; exact hn _
    · rw [Complex.normSq_neg]; exact hn _
    · simp only [Complex.neg_re]; linarith
    · rw [hi]; ring
    · rw [hj, map_neg]; ring

/-- **[AKT, `ineq:A_supW`]** For every trace form `g` (a state `ρ` and a unitary `V₀`) some
`W ∈ 𝐖_ε` has `|g(W)| = |Tr(ρ V₀† W)| ≥ 1 - 2δ/d`, `δ = 1 - √(1 - ε²)`. -/
theorem exists_mem_sharpLowerSet_traceForm (hd : 2 ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {R S : Matrix ι ι ℂ} (hR : IsIsometry R) (hS : IsIsometry S) {q : ι → ℝ}
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) :
    ∃ W ∈ sharpLowerSet ι ε,
      1 - 2 * (1 - √(1 - ε ^ 2)) / Fintype.card ι ≤ ‖traceForm R S q W‖ := by
  set C := √(1 - ε ^ 2)
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hC1 : C ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hd' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hV₀ : R * Sᴴ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (mem_unitaryGroup_iff'.mpr hR)
    (Unitary.star_mem (mem_unitaryGroup_iff'.mpr hS))
  obtain ⟨Q, θ, hQ, hVQ⟩ := exists_unitary_diagonal_exp hV₀
  set lam : ι → ℂ := fun k => exp (θ k * I)
  have hlam : ∀ k, Complex.normSq (lam k) = 1 := fun k => by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  set p : ι → ℝ := fun m => ∑ k, q k * Complex.normSq ((Qᴴ * S) m k)
  have hp0 : ∀ m, 0 ≤ p m := fun m =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hq0 k) (Complex.normSq_nonneg _)
  have hp1 : ∑ m, p m = 1 := weights_unitary hS hQ hq1
  have htf : ∀ e : ι → ℂ, traceForm R S q (Q * diagonal e * star Q) =
      ∑ m, ((p m : ℝ) : ℂ) * (starRingEnd ℂ (lam m) * e m) := by
    intro e
    rw [traceForm_unitary_diagonal hS hQ hVQ]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [p]; push_cast; ring
  obtain ⟨i, j, hij, hpij⟩ := exists_pair_sum_le hd hp1
  obtain ⟨a, x, ha, hx, hx0, hli, hlj⟩ := exists_pair_polar (θ i) (θ j)
  have hna : ‖a‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq a
    rw [ha] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).mp h.symm
  have hspec : ∀ e : ι → ℂ, spectrum ℂ (Q * diagonal e * star Q) = Set.range e :=
    spectrum_unitary_diagonal hQ
  have hδ : 0 ≤ 2 * (1 - C) / Fintype.card ι := div_nonneg (by linarith) (by linarith)
  by_cases hcase : x.re < C
  · -- `V₀` itself lies in `𝐖_ε`
    refine ⟨Q * diagonal lam * star Q, ⟨by rw [← hVQ]; exact hV₀, (1 / 2 : ℝ) • lam i +
      (1 / 2 : ℝ) • lam j, ?_, ?_⟩, ?_⟩
    · rw [hspec]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self i))
        (subset_convexHull ℝ _ (Set.mem_range_self j)) (by norm_num) (by norm_num) (by norm_num)
    · have e : (1 / 2 : ℝ) • lam i + (1 / 2 : ℝ) • lam j = a * (x.re : ℂ) := by
        simp only [lam]
        rw [hli, hlj, Complex.real_smul, Complex.real_smul]
        rw [show (x.re : ℂ) = (x + starRingEnd ℂ x) / 2 by
          rw [Complex.add_conj]; push_cast; ring]
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0,
        hna, one_mul]
      exact hcase.le
    · rw [htf]
      have : ∑ m, ((p m : ℝ) : ℂ) * (starRingEnd ℂ (lam m) * lam m) = 1 := by
        have h1 : ∀ m, starRingEnd ℂ (lam m) * lam m = 1 := fun m => by
          rw [← Complex.normSq_eq_conj_mul_self, hlam, Complex.ofReal_one]
        simp only [h1, mul_one]
        exact_mod_cast hp1
      rw [this, norm_one]
      linarith
  · push Not at hcase
    obtain ⟨z, hz, hzre, hzC⟩ := exists_pair_rotation hε0 hε1 hx hcase
    set lam' : ι → ℂ := fun m => if m = i then a * z else if m = j then a * starRingEnd ℂ z
      else lam m
    have hlam' : ∀ m, Complex.normSq (lam' m) = 1 := fun m => by
      simp only [lam']
      split_ifs
      · rw [map_mul, ha, hz, one_mul]
      · rw [map_mul, ha, Complex.normSq_conj, hz, one_mul]
      · exact hlam m
    have hW : Q * diagonal lam' * star Q ∈ unitaryGroup ι ℂ := by
      refine Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ ?_) (Unitary.star_mem hQ)
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext m
      simp only [Pi.star_apply, RCLike.star_def]
      rw [← Complex.normSq_eq_conj_mul_self, hlam', Complex.ofReal_one]
    refine ⟨Q * diagonal lam' * star Q, ⟨hW, (1 / 2 : ℝ) • lam' i + (1 / 2 : ℝ) • lam' j, ?_,
      ?_⟩, ?_⟩
    · rw [hspec]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Set.mem_range_self i))
        (subset_convexHull ℝ _ (Set.mem_range_self j)) (by norm_num) (by norm_num) (by norm_num)
    · have e : (1 / 2 : ℝ) • lam' i + (1 / 2 : ℝ) • lam' j = a * (C : ℂ) := by
        simp only [lam', ite_true, Ne.symm hij, ite_false, Complex.real_smul]
        have hzre' : z.re = C := hzre
        rw [← hzre', show (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 by
          rw [Complex.add_conj]; push_cast; ring]
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0,
        hna, one_mul]
    · rw [htf]
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.re_sum]
      have hf : ∀ m, 1 - (1 - C) * ((if m = i then 1 else 0) + (if m = j then 1 else 0)) ≤
          (starRingEnd ℂ (lam m) * lam' m).re := by
        intro m
        have haa : starRingEnd ℂ a * a = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, ha, Complex.ofReal_one]
        by_cases hmi : m = i
        · subst hmi
          simp only [lam', ite_true, lam, hli, map_mul]
          rw [show starRingEnd ℂ a * starRingEnd ℂ x * (a * z) =
            (starRingEnd ℂ a * a) * (starRingEnd ℂ x * z) by ring, haa, one_mul]
          have hzC' : C ≤ (starRingEnd ℂ x * z).re := hzC
          simp only [hij, ite_false, add_zero, mul_one]
          linarith
        by_cases hmj : m = j
        · subst hmj
          simp only [lam', hmi, ite_true, ite_false, lam, hlj, map_mul, Complex.conj_conj]
          rw [show starRingEnd ℂ a * x * (a * starRingEnd ℂ z) =
            (starRingEnd ℂ a * a) * (x * starRingEnd ℂ z) by ring, haa, one_mul]
          have : (x * starRingEnd ℂ z).re = (starRingEnd ℂ x * z).re := by
            simp [Complex.mul_re]
          rw [this]
          have hzC' : C ≤ (starRingEnd ℂ x * z).re := hzC
          simp only [zero_add, mul_one]
          linarith
        · simp only [lam', hmi, hmj, ite_false]
          rw [← Complex.normSq_eq_conj_mul_self, hlam, Complex.ofReal_one, Complex.one_re]
          simp
      calc 1 - 2 * (1 - C) / Fintype.card ι ≤ 1 - (1 - C) * (p i + p j) := by
            have : (1 - C) * (p i + p j) ≤ (1 - C) * (2 / Fintype.card ι) :=
              mul_le_mul_of_nonneg_left hpij (by linarith)
            have e : (1 - C) * (2 / (Fintype.card ι : ℝ)) = 2 * (1 - C) / Fintype.card ι := by
              ring
            linarith
        _ = ∑ m, p m * (1 - (1 - C) * ((if m = i then 1 else 0) +
              (if m = j then 1 else 0))) := by
            have hsi : ∑ m, p m * (if m = i then (1 : ℝ) else 0) = p i := by simp
            have hsj : ∑ m, p m * (if m = j then (1 : ℝ) else 0) = p j := by simp
            have e : ∀ m, p m * (1 - (1 - C) * ((if m = i then (1 : ℝ) else 0) +
                (if m = j then 1 else 0))) = p m - (1 - C) * (p m * (if m = i then 1 else 0) +
                p m * (if m = j then 1 else 0)) := fun m => by ring
            rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_add_distrib, hsi, hsj, hp1]
        _ ≤ ∑ m, (((p m : ℝ) : ℂ) * (starRingEnd ℂ (lam m) * lam' m)).re :=
            Finset.sum_le_sum fun m _ => by
              rw [Complex.re_ofReal_mul]
              exact mul_le_mul_of_nonneg_left (hf m) (hp0 m)

end Worst

section FiniteWorst

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator

theorem norm_entry_le_opNorm_sharp (G : Matrix ι ι ℂ) (i j : ι) : ‖G i j‖ ≤ opNorm G := by
  have h := norm_toCLM_le G (EuclideanSpace.single j 1)
  have h1 : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le (toCLM G (EuclideanSpace.single j 1)) i
  simpa [toCLM_apply, mulVec, dotProduct, Pi.single_apply] using this

theorem norm_traceForm_sub_le {R S : Matrix ι ι ℂ} (hR : IsIsometry R) (hS : IsIsometry S)
    {q : ι → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) (W W' : Matrix ι ι ℂ) :
    ‖traceForm R S q W - traceForm R S q W'‖ ≤ opNorm (W - W') := by
  have e : traceForm R S q W - traceForm R S q W' = ∑ k, (q k : ℂ) * (Rᴴ * (W - W') * S) k k := by
    rw [traceForm, traceForm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  have hop : opNorm (Rᴴ * (W - W') * S) ≤ opNorm (W - W') := by
    calc opNorm (Rᴴ * (W - W') * S) ≤ opNorm (Rᴴ * (W - W')) * opNorm S := opNorm_mul_le _ _
      _ ≤ opNorm (Rᴴ * (W - W')) * 1 :=
          mul_le_mul_of_nonneg_left hS.opNorm_le_one (opNorm_nonneg _)
      _ ≤ opNorm Rᴴ * opNorm (W - W') := by rw [mul_one]; exact opNorm_mul_le _ _
      _ ≤ 1 * opNorm (W - W') := by
          refine mul_le_mul_of_nonneg_right ?_ (opNorm_nonneg _)
          rw [opNorm_conjTranspose]; exact hR.opNorm_le_one
      _ = opNorm (W - W') := one_mul _
  rw [e]
  calc ‖∑ k, (q k : ℂ) * (Rᴴ * (W - W') * S) k k‖ ≤ ∑ k, q k * opNorm (W - W') :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 k)]
          exact mul_le_mul_of_nonneg_left ((norm_entry_le_opNorm_sharp _ k k).trans hop)
            (hq0 k))
    _ = opNorm (W - W') := by rw [← Finset.sum_mul, hq1, one_mul]

/-- **[AKT, Appendix C], sharpness of the lower bounds with a finite set.** For `d ≥ 2`,
`0 ≤ ε ≤ 1` and `η > 0` there is a finite nonempty `F ⊆ 𝐖_ε` with cover radius `≥ ε` (every
element is at least `ε` from the identity) and worst optimal mixture error
`≤ (4δ/d)(1 - δ/d) + η`. With `worstMixtureError_bounds` (`≥ (4δ'/d)(1 - δ'/d)` for the cover
radius `ε' ≥ ε`), the lower bound of `ineq:worstbound` is attained up to `η`. -/
theorem exists_finite_sharpLower (hd : 2 ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset (Matrix ι ι ℂ), F.Nonempty ∧ (∀ W ∈ F, W ∈ sharpLowerSet ι ε) ∧
      ε ≤ coverRadius (fun W : F => (W : Matrix ι ι ℂ)) ∧
      worstMixtureError (fun W : F => (W : Matrix ι ι ℂ)) ≤
        mixtureLowerBound (Fintype.card ι) ε + η := by
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨F, hFA, -, hnet⟩ := exists_finset_net_of_subset_closedBall
    (E := Matrix ι ι ℂ) (A := sharpLowerSet ι ε)
    (fun x hx => (CStarRing.norm_of_mem_unitary hx.1).le) (half_pos hη)
  have hne : F.Nonempty := by
    obtain ⟨y, hy, -⟩ := hnet _ (pairDiag_mem_sharpLowerSet hε0 hε1 hij₀)
    exact ⟨y, hy⟩
  have : Nonempty F := hne.coe_sort
  set V : F → Matrix ι ι ℂ := fun v => v
  have hVu : ∀ v, V v ∈ unitaryGroup ι ℂ := fun v => (hFA v v.2).1
  have hVi : ∀ v, IsIsometry (V v) := fun v => mem_unitaryGroup_iff'.mp (hVu v)
  refine ⟨F, hne, hFA, ?_, ?_⟩
  · refine le_trans ?_ (le_ciSup (bddAbove_deterministicError hVi) (1 : unitaryGroup ι ℂ))
    exact le_ciInf fun v => le_diamondError_of_mem_sharpLowerSet hε0 hε1 (hFA v v.2)
  · set C := √(1 - ε ^ 2)
    have hC0 : 0 ≤ C := Real.sqrt_nonneg _
    have hC1 : C ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    set d : ℝ := (Fintype.card ι : ℝ)
    have hd' : (2 : ℝ) ≤ d := by simp only [d]; exact_mod_cast hd
    set b := 1 - 2 * (1 - C) / d
    have hb0 : 0 ≤ b := by
      simp only [b]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hb1 : b ≤ 1 := by
      simp only [b]; have : 0 ≤ 2 * (1 - C) / d := div_nonneg (by linarith) (by linarith)
      linarith
    have hL : mixtureLowerBound d ε = 1 - b ^ 2 := by
      simp only [mixtureLowerBound, b, C]; field_simp; ring
    refine ciSup_le fun W => ?_
    have hWi : IsIsometry (W : Matrix ι ι ℂ) := mem_unitaryGroup_iff'.mp W.2
    obtain ⟨p, hp0, hp1, hp⟩ := exists_mixture_le_of_traceForm hWi hVi (c := 1 - b ^ 2 + η)
      (by nlinarith) fun R S q hR hS hq0 hq1 => by
        obtain ⟨W₁, hW₁, hgW₁⟩ := exists_mem_sharpLowerSet_traceForm hd hε0 hε1 hR hS hq0 hq1
        obtain ⟨y, hy, hyW₁⟩ := hnet W₁ hW₁
        refine ⟨⟨y, hy⟩, ?_⟩
        have hdiff := norm_traceForm_sub_le hR hS hq0 hq1 W₁ y
        rw [opNorm_eq_l2_opNorm] at hdiff
        have hgy : b - η / 2 ≤ ‖traceForm R S q y‖ := by
          have := norm_sub_norm_le (traceForm R S q W₁) (traceForm R S q y)
          linarith
        have hgW := norm_traceForm_le_one hR hS hWi hq0 hq1
        have hgy2 : b ^ 2 - η ≤ ‖traceForm R S q (V ⟨y, hy⟩)‖ ^ 2 := by
          change b ^ 2 - η ≤ ‖traceForm R S q y‖ ^ 2
          have hn := norm_nonneg (traceForm R S q y)
          rcases le_or_gt 0 (b - η / 2) with h | h
          · nlinarith
          · nlinarith
        have : ‖traceForm R S q (W : Matrix ι ι ℂ)‖ ^ 2 ≤ 1 := by
          have := norm_nonneg (traceForm R S q (W : Matrix ι ι ℂ)); nlinarith
        linarith
    rw [show mixtureLowerBound (Fintype.card ι) ε = 1 - b ^ 2 from hL]
    exact (mixtureError_le ⟨hp0, hp1⟩).trans hp

end FiniteWorst

end NLQC.Core
