module

public import NLQC.Math.CoherentEstimation

@[expose] public section

/-!
# Coherent random SWAP tests
-/

namespace NLQC.Math

open Matrix Equiv Finset
open scoped ComplexOrder

section SwapKraus

variable {r : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (ρ : Perm (Fin r) →* Matrix n n ℂ)

/-- **The Kraus operators of one random SWAP test**: `(r(r-1))^{-1/2} Π_x^{ab}` for the outcome
`x` and the ordered pair `(a, b)`, `a ≠ b` (zero for `a = b`). -/
noncomputable def swapTestKraus (q : Bool × (Fin r × Fin r)) : Matrix n n ℂ :=
  if q.2.1 ≠ q.2.2 then
    (((√((r * (r - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • swapTestProj ρ q.2.1 q.2.2 q.1
  else 0

variable {ρ}

theorem conjTranspose_swapTestProj (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (a b : Fin r) (x : Bool) :
    (swapTestProj ρ a b x)ᴴ = swapTestProj ρ a b x := by
  simp only [swapTestProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hρ,
    swap_inv, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_ofReal]

theorem swapTestProj_true_add_false (a b : Fin r) :
    swapTestProj ρ a b true + swapTestProj ρ a b false = 1 := by
  simp only [swapTestProj, boolSign, ite_true, Bool.false_eq_true, ite_false]
  rw [← smul_add]
  push_cast
  rw [neg_one_smul, one_smul, add_add_add_comm, add_neg_cancel, add_zero,
    ← two_smul ℂ (1 : Matrix n n ℂ), smul_smul]
  norm_num

/-- **The averaged random SWAP test in Kraus form.** -/
theorem randomSwapTestMap_eq_sum (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (x : Bool) (σ : Matrix n n ℂ) :
    randomSwapTestMap ρ x σ =
      ∑ j : Fin r × Fin r, swapTestKraus ρ (x, j) * σ * (swapTestKraus ρ (x, j))ᴴ := by
  rw [randomSwapTestMap, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a ≠ b
  · simp only [swapTestKraus, hab, ne_eq, not_false_eq_true, ite_true, conjTranspose_smul,
      conjTranspose_swapTestProj hρ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  · simp [swapTestKraus, hab]

/-- **Completeness**: `∑_{x,a,b} A†A = 1`. -/
theorem sum_swapTestKraus (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (hr : 2 ≤ r) :
    ∑ q, (swapTestKraus ρ q)ᴴ * swapTestKraus ρ q = 1 := by
  have hc : (((√((r * (r - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((√((r * (r - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = ((r * (r - 1) : ℕ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hB : ((r * (r - 1) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have hterm : ∀ a b : Fin r, ∑ x : Bool,
      (swapTestKraus ρ (x, (a, b)))ᴴ * swapTestKraus ρ (x, (a, b)) =
        if a ≠ b then ((r * (r - 1) : ℕ) : ℂ)⁻¹ • 1 else 0 := by
    intro a b
    by_cases hab : a ≠ b
    · simp only [swapTestKraus, hab, ne_eq, not_false_eq_true, ite_true, conjTranspose_smul,
        conjTranspose_swapTestProj hρ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, swapTestProj_mul_self, hc, Fintype.sum_bool,
        ← smul_add, swapTestProj_true_add_false]
    · simp [swapTestKraus, hab]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  simp only [hterm]
  have : ∑ a : Fin r, ∑ b : Fin r,
      (if a ≠ b then ((r * (r - 1) : ℕ) : ℂ)⁻¹ • (1 : Matrix n n ℂ) else 0) =
      (∑ a : Fin r, ∑ b : Fin r, (if a ≠ b then (1 : ℂ) else 0)) •
        (((r * (r - 1) : ℕ) : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
    simp only [Finset.sum_smul, ite_smul, one_smul, zero_smul]
  rw [this, sum_offDiag_one, smul_smul, mul_inv_cancel₀ hB, one_smul]

/-- The Kraus operators commute with everything commuting with all transpositions. -/
theorem commute_swapTestKraus {M : Matrix n n ℂ}
    (hM : ∀ a b : Fin r, Commute (ρ (swap a b)) M) (q : Bool × (Fin r × Fin r)) :
    Commute (swapTestKraus ρ q) M := by
  unfold swapTestKraus swapTestProj
  split_ifs
  · exact (((Commute.one_left M).add_left ((hM _ _).smul_left _)).smul_left _).smul_left _
  · exact Commute.zero_left M

end SwapKraus

section SwapLabels

variable {r : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ρ : Perm (Fin r) →* Matrix n n ℂ}

/-- **The failure bound** `2 exp(-L/(8B²))`, `B = r(r-1)/2`, of `L` random SWAP tests
([AN, Eq. (14)]). -/
noncomputable def swapFailBound (r L : ℕ) : ℝ :=
  2 * Real.exp (-(L / (8 * ((r : ℝ) * (r - 1) / 2) ^ 2)))

theorem swapFailBound_nonneg (r L : ℕ) : 0 ≤ swapFailBound r L := by
  unfold swapFailBound; positivity

/-- **Sample count**: `L ≥ 8B² log(2/δ)` gives `swapFailBound r L ≤ δ`. -/
theorem swapFailBound_le (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) {L : ℕ}
    (hL : 8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (2 / δ) ≤ L) : swapFailBound r L ≤ δ := by
  have hB : 0 < 8 * ((r : ℝ) * (r - 1) / 2) ^ 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have : 0 < (r : ℝ) * (r - 1) / 2 := by nlinarith
    positivity
  have h1 : Real.log (2 / δ) ≤ L / (8 * ((r : ℝ) * (r - 1) / 2) ^ 2) := by
    rw [le_div_iff₀ hB]; linarith
  calc swapFailBound r L ≤ 2 * Real.exp (-Real.log (2 / δ)) := by
        unfold swapFailBound; gcongr
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

/-- The integer labels `[-B, B]`, `B = (r choose 2)`. -/
abbrev SwapLabel (r : ℕ) : Type := ↥(Finset.Icc (-(r.choose 2 : ℤ)) (r.choose 2))

/-- **The coherent estimate** `k̂ = round((B/L) ∑ⱼ xⱼ)` of a record of `L` random SWAP tests,
as a label (an out-of-range value, which never occurs, is replaced by `0`). -/
noncomputable def swapLabelEstimate (r L : ℕ) (w : Fin L → Bool × (Fin r × Fin r)) :
    SwapLabel r :=
  if h : round (swapEstimate r L (recordList Prod.fst w)) ∈
      Finset.Icc (-(r.choose 2 : ℤ)) (r.choose 2) then
    ⟨round (swapEstimate r L (recordList Prod.fst w)), h⟩
  else ⟨0, by simp⟩

variable (ρ) in
/-- **The spectral projections of `K`** onto the integer labels. -/
noncomputable def swapSumProj (l : SwapLabel r) : Matrix n n ℂ :=
  eigenProj (transpositionSum ρ) ((l : ℤ) : ℝ)

theorem two_mul_choose_two (r : ℕ) : 2 * r.choose 2 = r * (r - 1) := by
  rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self r)]

/-- **The spectrum of `K` lies in the integers of `[-B, B]`.** -/
theorem spectrum_transpositionSum_subset (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (hr : 1 ≤ r) :
    ∀ x ∈ spectrum ℝ (transpositionSum ρ), ∃ l : SwapLabel r, ((l : ℤ) : ℝ) = x := by
  intro x hx
  have hK := transpositionSum_isHermitian ρ hρ
  rw [hK.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j, rfl⟩ := hx
  have hv := hK.mulVec_eigenvectorBasis j
  have hne : (⇑(hK.eigenvectorBasis j) : n → ℂ) ≠ 0 := by
    intro h
    apply (hK.eigenvectorBasis).orthonormal.ne_zero j
    ext a
    exact congrFun h a
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hv
  obtain ⟨z, hz, hzB⟩ := exists_int_of_transpositionSum_mulVec ρ hne hv
  have hc : ((r * (r - 1) : ℕ) : ℤ) = (r : ℤ) * (r - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hr]; simp
  have h2 : 2 * |z| ≤ 2 * (r.choose 2 : ℤ) := by
    rw [← hc, ← two_mul_choose_two] at hzB
    exact_mod_cast hzB
  have hmem : z ∈ Finset.Icc (-(r.choose 2 : ℤ)) (r.choose 2) := by
    rw [Finset.mem_Icc, ← abs_le]
    linarith
  exact ⟨⟨z, hmem⟩, by simpa using (congrArg Complex.re hz).symm⟩

/-- **The spectral projections of `K` form a PVM.** -/
theorem isPVM_swapSumProj (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (hr : 1 ≤ r) :
    IsPVM (swapSumProj (n := n) ρ) :=
  isPVM_eigenProj (transpositionSum_isHermitian ρ hρ)
    (fun l l' h => Subtype.ext (by exact_mod_cast h))
    (spectrum_transpositionSum_subset hρ hr)

/-- `K P_l = l P_l`. -/
theorem transpositionSum_mulVec_of_swapSumProj (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) {l : SwapLabel r}
    {y : n → ℂ} (hy : swapSumProj ρ l *ᵥ y = y) :
    transpositionSum ρ *ᵥ y = (((l : ℤ) : ℝ) : ℂ) • y := by
  rw [← hy, mulVec_mulVec, swapSumProj, mul_eigenProj (transpositionSum_isHermitian ρ hρ),
    ← swapSumProj, smul_mulVec, hy, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Projections commute with the coherent tests. -/
theorem commute_swapTestKraus_swapSumProj (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹)
    (q : Bool × (Fin r × Fin r)) (l : SwapLabel r) :
    Commute (swapTestKraus ρ q) (swapSumProj ρ l) :=
  commute_eigenProj (transpositionSum_isHermitian ρ hρ)
    (commute_swapTestKraus (fun _ _ => (commute_transpositionSum ρ _).symm) q) _

/-- **The coherent failure weight on an eigenspace** ([AN, Eq. (14)]): for `y` in the range of
the spectral projection with label `l`, the records whose estimate differs from `l` carry weight
`∑_{est w ≠ l} ‖K_w y‖² ≤ 2 exp(-L/(8B²)) ‖y‖²` (`swapFailBound`). -/
theorem sum_swapLabelEstimate_ne_le (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (hr : 2 ≤ r) (L : ℕ)
    (l : SwapLabel r) (y : n → ℂ) (hy : swapSumProj ρ l *ᵥ y = y) :
    ∑ w : Fin L → Bool × (Fin r × Fin r),
      (if swapLabelEstimate r L w ≠ l then
        vecNormSq (krausProd (swapTestKraus ρ) L w *ᵥ y) else 0) ≤
      swapFailBound r L * vecNormSq y := by
  set M := krausProd (swapTestKraus ρ) L
  set z : ℤ := (l : ℤ)
  have hKy := transpositionSum_mulVec_of_swapSumProj hρ hy
  have hmono : ∀ w, (if swapLabelEstimate r L w ≠ l then vecNormSq (M w *ᵥ y) else 0) ≤
      if round (swapEstimate r L (recordList Prod.fst w)) ≠ z then vecNormSq (M w *ᵥ y)
      else 0 := by
    intro w
    by_cases h : round (swapEstimate r L (recordList Prod.fst w)) = z
    · have : swapLabelEstimate r L w = l := by
        have hmem : round (swapEstimate r L (recordList Prod.fst w)) ∈
            Finset.Icc (-(r.choose 2 : ℤ)) (r.choose 2) := by rw [h]; exact l.2
        unfold swapLabelEstimate
        split
        · exact Subtype.ext h
        · contradiction
      simp [this, h]
    · simp only [h, ne_eq, not_false_eq_true, ite_true]
      split_ifs <;> first | exact le_rfl | exact vecNormSq_nonneg _
  refine (Finset.sum_le_sum fun w _ => hmono w).trans ?_
  rcases eq_or_ne y 0 with hy0 | hy0
  · subst hy0; simp
  set t := vecNormSq y
  have ht : 0 < t := by
    have h1 := vecNormSq_nonneg y
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hy0
      have : star y ⬝ᵥ y = 0 := by rw [star_dotProduct_self_eq_vecNormSq, ← h1]; simp
      exact dotProduct_star_self_eq_zero.mp this
  set c : ℝ := (√t)⁻¹
  set ψ : n → ℂ := (c : ℂ) • y
  have hc2 : c ^ 2 * t = 1 := by
    rw [inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  have hψ : star ψ ⬝ᵥ ψ = 1 := by
    rw [star_dotProduct_self_eq_vecNormSq, vecNormSq_real_smul, hc2]; simp
  have hKψ : transpositionSum ρ *ᵥ ψ = ((z : ℂ)) • ψ := by
    rw [mulVec_smul, hKy, smul_comm]; push_cast; rfl
  obtain ⟨z', hzz', -, hP⟩ := seqOutcomeProb_round_swapEstimate_ne_le hr hψ hKψ L
  have hz' : z' = z := by exact_mod_cast hzz'.symm
  subst hz'
  have hbridge : seqOutcomeProb (randomSwapTestMap ρ) L
      (fun l' => round (swapEstimate r L l') ≠ z) (vecMulVec ψ (star ψ)) [] =
      ∑ w : Fin L → Bool × (Fin r × Fin r),
        if round (swapEstimate r L (recordList Prod.fst w)) ≠ z then
          vecNormSq (M w *ᵥ ψ) else 0 := by
    unfold seqOutcomeProb
    rw [seqOutcomeExpect_eq_sum_krausProd (randomSwapTestMap_eq_sum hρ)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [List.append_nil, re_trace_mul_vecMulVec_mul_conjTranspose]
    split_ifs <;> simp [M]
  have hscale : ∀ w, vecNormSq (M w *ᵥ y) = t * vecNormSq (M w *ᵥ ψ) := by
    intro w
    rw [mulVec_smul, vecNormSq_real_smul, ← mul_assoc, mul_comm t, hc2, one_mul]
  have hsum : (∑ w : Fin L → Bool × (Fin r × Fin r),
      if round (swapEstimate r L (recordList Prod.fst w)) ≠ z then vecNormSq (M w *ᵥ y)
      else 0) = t * ∑ w : Fin L → Bool × (Fin r × Fin r),
        if round (swapEstimate r L (recordList Prod.fst w)) ≠ z then
          vecNormSq (M w *ᵥ ψ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp [hscale]
  rw [hsum, ← hbridge, mul_comm _ t, swapFailBound]
  exact mul_le_mul_of_nonneg_left hP ht.le

/-- **[AN, Claim `claim:estimate`], coherent form, with retained records**: the coherent
extraction `V = coherentExtract` of `L` random SWAP tests is within
`‖(V - V₀) x‖² ≤ 2 p ‖x‖²`, `p = 2 exp(-L/(8B²))`, of the ideal spectral-label isometry
`V₀ = labelExtract` with the same records. -/
theorem extractErr_swapTest_le (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (hr : 2 ≤ r) (L : ℕ) (x : n → ℂ) :
    extractErr (krausProd (swapTestKraus ρ) L) (swapLabelEstimate r L) (swapSumProj ρ) x ≤
      2 * swapFailBound r L * vecNormSq x :=
  extractErr_le_of_commute (isPVM_swapSumProj hρ (by omega))
    (fun w l => commute_krausProd (fun q => commute_swapTestKraus_swapSumProj hρ q l) L w)
    (fun l y hy => sum_swapLabelEstimate_ne_le hρ hr L l y hy) x

/-- **Sample count**: `L ≥ 8B² log(2/δ)` random SWAP tests give a coherent extraction with
`‖(V - V₀) x‖² ≤ 2δ ‖x‖²`. -/
theorem extractErr_swapTest_le_of_le (hρ : ∀ σ, (ρ σ)ᴴ = ρ σ⁻¹) (hr : 2 ≤ r) {δ : ℝ}
    (hδ : 0 < δ) {L : ℕ} (hL : 8 * ((r : ℝ) * (r - 1) / 2) ^ 2 * Real.log (2 / δ) ≤ L)
    (x : n → ℂ) :
    extractErr (krausProd (swapTestKraus ρ) L) (swapLabelEstimate r L) (swapSumProj ρ) x ≤
      2 * δ * vecNormSq x := by
  have h := extractErr_swapTest_le hρ hr L x
  have h2 := swapFailBound_le hr hδ hL
  have hx := vecNormSq_nonneg x
  nlinarith

end SwapLabels

end NLQC.Math
