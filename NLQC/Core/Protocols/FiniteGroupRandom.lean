module

public import NLQC.Core.Protocols.FiniteGroupMin
public import NLQC.Core.Protocols.Randomized

@[expose] public section

/-!
# Unbiased rounding for the finite-group protocol

Alice privately rounds every residual phase to one of its two neighbouring
grid angles, with probabilities that make the angle error have mean zero,
and runs the exact finite-group protocol for the sampled grid gate. The
mixture channel is controlled by the *mean* gate (`diamondError_mixChannel_le`),
and the mean phase error is second order: `|E e^{iθ'} - e^{iδ}| ≤ h²/4` for
grid step `h = 2π/N ≤ 1` (`norm_unbiasedRound_le`). This gives normalized
diamond error at most `2π²/N²`, i.e. full error at most `4π²/N²`, with the same
resource (`hasApproxLOSCC_blockPhase_unbiased`).
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

/-- The mean of unbiased rounding to the grid `hℤ` is within `h²/4` of the
target phase. -/
theorem norm_unbiasedRound_le {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (t : ℝ) :
    ‖((1 - Int.fract t : ℝ) : ℂ) * exp (((h * ⌊t⌋ : ℝ) : ℂ) * I) +
        ((Int.fract t : ℝ) : ℂ) * exp (((h * (⌊t⌋ + 1) : ℝ) : ℂ) * I) -
        exp (((h * t : ℝ) : ℂ) * I)‖ ≤ h ^ 2 / 4 := by
  set f := Int.fract t with hfdef
  have hf0 : 0 ≤ f := Int.fract_nonneg t
  have hf1 : f < 1 := Int.fract_lt_one t
  have ht : (⌊t⌋ : ℝ) = t - f := by rw [hfdef, Int.fract]; ring
  set X₀ : ℝ := -(h * f)
  set X₁ : ℝ := h * (1 - f)
  have e₀ : exp (((h * ⌊t⌋ : ℝ) : ℂ) * I) = exp (((h * t : ℝ) : ℂ) * I) * exp ((X₀ : ℂ) * I) := by
    rw [← Complex.exp_add, ht]; congr 1; simp only [X₀]; push_cast; ring
  have e₁ : exp (((h * (⌊t⌋ + 1) : ℝ) : ℂ) * I) =
      exp (((h * t : ℝ) : ℂ) * I) * exp ((X₁ : ℂ) * I) := by
    rw [← Complex.exp_add, ht]; congr 1; simp only [X₁]; push_cast; ring
  have key : ((1 - f : ℝ) : ℂ) * exp (((h * ⌊t⌋ : ℝ) : ℂ) * I) +
      ((f : ℝ) : ℂ) * exp (((h * (⌊t⌋ + 1) : ℝ) : ℂ) * I) - exp (((h * t : ℝ) : ℂ) * I) =
      exp (((h * t : ℝ) : ℂ) * I) *
        (((1 - f : ℝ) : ℂ) * (exp ((X₀ : ℂ) * I) - 1 - (X₀ : ℂ) * I) +
          ((f : ℝ) : ℂ) * (exp ((X₁ : ℂ) * I) - 1 - (X₁ : ℂ) * I)) := by
    rw [e₀, e₁]
    simp only [X₀, X₁]
    push_cast
    ring
  have hb : ∀ X : ℝ, |X| ≤ 1 → ‖exp ((X : ℂ) * I) - 1 - (X : ℂ) * I‖ ≤ X ^ 2 := fun X hX => by
    have h1 : ‖(X : ℂ) * I‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hX
    refine (Complex.norm_exp_sub_one_sub_id_le h1).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hX₀ : |X₀| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX₁ : |X₁| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  rw [key, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hf0]
  have b₀ := hb X₀ hX₀
  have b₁ := hb X₁ hX₁
  calc (1 - f) * ‖exp ((X₀ : ℂ) * I) - 1 - (X₀ : ℂ) * I‖ +
        f * ‖exp ((X₁ : ℂ) * I) - 1 - (X₁ : ℂ) * I‖
      ≤ (1 - f) * X₀ ^ 2 + f * X₁ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left b₀ (by linarith))
          (mul_le_mul_of_nonneg_left b₁ hf0)
    _ = h ^ 2 * (f * (1 - f)) := by simp only [X₀, X₁]; ring
    _ ≤ h ^ 2 / 4 := by nlinarith [sq_nonneg (f - 1 / 2), sq_nonneg h]

/-- Marginals of a product distribution on `X → Y`. -/
theorem sum_prod_mul_marginal {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (w : X → Y → ℝ) (hw : ∀ x, ∑ b, w x b = 1) (x₀ : X) (g : Y → ℂ) :
    ∑ s : X → Y, ((∏ x, w x (s x) : ℝ) : ℂ) * g (s x₀) = ∑ b, (w x₀ b : ℂ) * g b := by
  set r : X → Y → ℂ := fun x b => (w x b : ℂ) * (if x = x₀ then g b else 1)
  have hr : ∀ s : X → Y, ((∏ x, w x (s x) : ℝ) : ℂ) * g (s x₀) = ∏ x, r x (s x) := by
    intro s
    simp only [r, Finset.prod_mul_distrib, Complex.ofReal_prod, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [hr]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ r]
  rw [Finset.prod_eq_single x₀]
  · simp [r]
  · intro x _ hx
    simp only [r, hx, ite_false, mul_one]
    exact_mod_cast hw x
  · simp

theorem ProjectiveResolution.sum_smul_spectral {ι α S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype S] (P : ProjectiveResolution ι α) (c : S → ℂ)
    (v : S → ι → ℂ) : ∑ s, c s • P.spectral (v s) = P.spectral (∑ s, c s • v s) := by
  simp only [ProjectiveResolution.spectral, Finset.smul_sum, smul_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  exact Finset.sum_comm

section General

variable {ιA ιB ρA ρB σA σB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
variable [Fintype ρA] [Fintype ρB] [DecidableEq ρA] [DecidableEq ρB] [Fintype σA] [Fintype σB]

/-- **Branchwise-unitary certificate.** If every branch of a shared
measurement is `a • (B^A ⊗ B^B) V` with local unitary byproducts and a unitary
`V`, correcting by `L^A (B^A)† ⊗ L^B (B^B)†` gives an LOSCC protocol within
`2 ‖∑ |a|² (L^A ⊗ L^B) V - C‖` of `Ad_C`. -/
theorem hasApproxLOSCC_of_branch_eq (M : SharedMeasurement ιA ιB ρA ρB σA σB)
    (a : σA → σB → ℂ) (BA : σA → σB → Matrix ιA ιA ℂ) (BB : σA → σB → Matrix ιB ιB ℂ)
    (hBA : ∀ x y, BA x y ∈ unitaryGroup ιA ℂ) (hBB : ∀ x y, BB x y ∈ unitaryGroup ιB ℂ)
    (V : σA → σB → Matrix (ιA × ιB) (ιA × ιB) ℂ) (hV : ∀ x y, V x y ∈ unitaryGroup (ιA × ιB) ℂ)
    (hbr : ∀ x y, M.branch x y = a x y • ((BA x y ⊗ₖ BB x y) * V x y))
    {LA : Matrix ιA ιA ℂ} {LB : Matrix ιB ιB ℂ} (hLA : LA ∈ unitaryGroup ιA ℂ)
    (hLB : LB ∈ unitaryGroup ιB ℂ) {C : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hC : C ∈ unitaryGroup (ιA × ιB) ℂ) {R : ℕ} (hR : schmidtRank M.resource ≤ R) :
    HasApproxLOSCC C R
      (2 * opNorm (∑ x, ∑ y, (Complex.normSq (a x y) : ℂ) • ((LA ⊗ₖ LB) * V x y) - C)) := by
  have hcA : ∀ x y, LA * star (BA x y) ∈ unitaryGroup ιA ℂ :=
    fun x y => mul_mem hLA (Unitary.star_mem (hBA x y))
  have hcB : ∀ x y, LB * star (BB x y) ∈ unitaryGroup ιB ℂ :=
    fun x y => mul_mem hLB (Unitary.star_mem (hBB x y))
  refine ⟨ρA, ρB, σA, σB, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, M.toProtocol _ _ hcA hcB, ?_, ?_⟩
  · refine SharedMeasurement.diamondError_toProtocol_le a _
      (fun x y => mul_mem (kronecker_mem_unitaryGroup hLA hLB) (hV x y)) (fun x y => ?_) hC
    rw [hbr, Matrix.mul_smul, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_assoc LA,
      Matrix.mul_assoc LB, mem_unitaryGroup_iff'.mp (hBA x y),
      mem_unitaryGroup_iff'.mp (hBB x y), Matrix.mul_one, Matrix.mul_one]
  · rw [SharedMeasurement.hasQuantumFootprint_toProtocol]
    exact hR

/-- A global phase does not change the implemented channel. -/
theorem HasApproxLOSCC.smul {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} {R : ℕ} {ε : ℝ}
    (h : HasApproxLOSCC U R ε) {c : ℂ} (hc : ‖c‖ = 1) : HasApproxLOSCC (c • U) R ε := by
  obtain ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, hP, hK⟩ := h
  refine ⟨ρA, ρB, σA, σB, i1, i2, i3, i4, i5, i6, P, ?_, hK⟩
  rwa [SharedMeasurement.adConj_smul, Complex.normSq_eq_norm_sq, hc, one_pow,
    Complex.ofReal_one, one_smul]

end General

section Rounding

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The rounding weights: up with probability `fract t`, down otherwise. -/
noncomputable def roundWeight (t : Y → ℝ) (x : Y) (b : Fin 2) : ℝ :=
  if b = 1 then Int.fract (t x) else 1 - Int.fract (t x)

omit [Fintype Y] [DecidableEq Y] in
theorem roundWeight_nonneg (t : Y → ℝ) (x : Y) (b : Fin 2) : 0 ≤ roundWeight t x b := by
  unfold roundWeight
  split_ifs
  · exact Int.fract_nonneg _
  · linarith [Int.fract_lt_one (t x)]

omit [Fintype Y] [DecidableEq Y] in
theorem sum_roundWeight (t : Y → ℝ) (x : Y) : ∑ b, roundWeight t x b = 1 := by
  simp [roundWeight, Fin.sum_univ_two]

theorem sum_prod_roundWeight (t : Y → ℝ) : ∑ s : Y → Fin 2, ∏ x, roundWeight t x (s x) = 1 := by
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ (roundWeight t)]
  simp [sum_roundWeight t]

/-- Independent unbiased rounding of every `t y` to `⌊t y⌋` or `⌊t y⌋ + 1`: the
mean grid phase at `x` is within `π²/N²` of `exp(2π i t x / N)` when `2π ≤ N`. -/
theorem norm_sum_roundWeight_stdAddChar_le (N : ℕ) [NeZero N] (hN : 2 * Real.pi ≤ N)
    (t : Y → ℝ) (x : Y) :
    ‖∑ s : Y → Fin 2, ((∏ y, roundWeight t y (s y) : ℝ) : ℂ) *
        (ZMod.stdAddChar (((⌊t x⌋ + ((s x : ℕ) : ℤ) : ℤ) : ZMod N)) : ℂ) -
      exp (((2 * Real.pi / N * t x : ℝ) : ℂ) * I)‖ ≤ Real.pi ^ 2 / N ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set hs : ℝ := 2 * Real.pi / N with hsdef
  set g : Fin 2 → ℂ := fun b => exp (((hs * (⌊t x⌋ + ((b : ℕ) : ℝ)) : ℝ) : ℂ) * I)
  have hg : ∀ b : Fin 2,
      (ZMod.stdAddChar (((⌊t x⌋ + ((b : ℕ) : ℤ) : ℤ) : ZMod N)) : ℂ) = g b := by
    intro b
    rw [ZMod.stdAddChar_coe]
    simp only [g, hs]
    congr 1
    push_cast
    field_simp
  simp only [hg]
  rw [sum_prod_mul_marginal (roundWeight t) (sum_roundWeight t) x g, Fin.sum_univ_two]
  have hs1 : hs ≤ 1 := by rw [hsdef, div_le_one hNpos]; exact hN
  have hb := norm_unbiasedRound_le (by positivity) hs1 (t x)
  have hsq : hs ^ 2 / 4 = Real.pi ^ 2 / N ^ 2 := by rw [hsdef]; field_simp; ring
  rw [← hsq]
  convert hb using 3
  simp [roundWeight, g]

end Rounding

section Protocol

variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : ProjectiveResolution ι α) (Q : ProjectiveResolution κ β)

/-- Grid labels `⌊tᵢⱼ⌋ + sᵢⱼ` for a rounding sample `s`. -/
noncomputable def roundLabels (N : ℕ) (j₀ : κ) (t : ι × κ → ℝ) (s : ι × κ → Fin 2) :
    ι → {j // j ≠ j₀} → ZMod N :=
  fun i j => ((⌊t (i, j.1)⌋ + ((s (i, j.1) : ℕ) : ℤ) : ℤ) : ZMod N)

/-- Mixing the finite-group protocol over samples `s` with probability `p s`:
the branch weights `|√p · coeff|²` sum to `p s` over each sample. -/
theorem sum_normSq_groupCoeff {S G : Type} [Fintype S] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (n : S → ι → G) (R : UnitaryRep G β) (X : CharacterTable G G) (p : S → ℝ)
    (hp : ∀ s, 0 ≤ p s) {m : Type} (W : S → Matrix m m ℂ) :
    ∑ q : S × G, ∑ k, (Complex.normSq ((√(p q.1) : ℝ) *
        (groupByproductForm P (n q.1) R X).coeff q.2 k) : ℂ) • W q.1 =
      ∑ s, (p s : ℂ) • W s := by
  set c : ℝ := invSqrtCard G
  have hc2 := invSqrtCard_sq (G := G)
  have hns : ∀ s ℓ k, Complex.normSq ((√(p s) : ℝ) * (groupByproductForm P (n s) R X).coeff ℓ k) =
      p s * c ^ 4 := by
    intro s ℓ k
    simp only [groupByproductForm]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (hp s),
      Complex.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, X.norm_eq_one,
      ← Complex.ofReal_pow, Complex.normSq_ofReal]
    ring
  simp only [hns, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  have : (c : ℂ) ^ 2 * (Fintype.card G : ℂ) = 1 := by exact_mod_cast hc2
  push_cast
  linear_combination (p s : ℂ) * ((c : ℂ) ^ 2 * Fintype.card G + 1) * this

/-- **Randomized residual certificate.** A shared measurement whose branches
are `a • (B^A ⊗ B^B) W` with unitary `W`, and whose `|a|²`-average of `W` is
block diagonal with entries within `ε` of the residual phases, gives an LOSCC
implementation of the block-phase gate with normalized error at most `2ε`. -/
theorem hasApproxLOSCC_blockPhase_of_mix (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ)
    {ρA ρB σA σB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA] [DecidableEq ρB]
    [Fintype σA] [Fintype σB] (M : SharedMeasurement α β ρA ρB σA σB) (a : σA → σB → ℂ)
    (BA : σA → σB → Matrix α α ℂ) (BB : σA → σB → Matrix β β ℂ)
    (hBA : ∀ x y, BA x y ∈ unitaryGroup α ℂ) (hBB : ∀ x y, BB x y ∈ unitaryGroup β ℂ)
    (W : σA → σB → Matrix (α × β) (α × β) ℂ) (hW : ∀ x y, W x y ∈ unitaryGroup (α × β) ℂ)
    (hbr : ∀ x y, M.branch x y = a x y • ((BA x y ⊗ₖ BB x y) * W x y)) {R : ℕ}
    (hR : schmidtRank M.resource ≤ R) (v : ι × κ → ℂ)
    (hmix : ∑ x, ∑ y, (Complex.normSq (a x y) : ℂ) • W x y = (P.prod Q).spectral v) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hv : ∀ x, ‖v x - exp ((residualPhase θ i₀ j₀ x.1 x.2 : ℂ) * I)‖ ≤ ε) :
    HasApproxLOSCC (blockPhase P Q θ) R (2 * ε) := by
  set δ := residualPhase θ i₀ j₀
  set LA := P.spectral (fun i => exp ((θ i j₀ - θ i₀ j₀) * I))
  set LB := Q.spectral (fun j => exp ((θ i₀ j - θ i₀ j₀) * I))
  have hLA : LA ∈ unitaryGroup α ℂ := P.spectral_mem_unitaryGroup fun _ => by
    rw [← Complex.ofReal_sub]; exact norm_exp_ofReal_mul_I _
  have hLB : LB ∈ unitaryGroup β ℂ := Q.spectral_mem_unitaryGroup fun _ => by
    rw [← Complex.ofReal_sub]; exact norm_exp_ofReal_mul_I _
  have hC : (LA ⊗ₖ LB) * blockPhase P Q δ ∈ unitaryGroup (α × β) ℂ :=
    mul_mem (kronecker_mem_unitaryGroup hLA hLB) (blockPhase_mem_unitaryGroup P Q δ)
  have h := hasApproxLOSCC_of_branch_eq M a BA BB hBA hBB W hW hbr hLA hLB hC hR
  rw [blockPhase_eq_local_mul_residual P Q θ i₀ j₀]
  refine (h.smul (norm_exp_ofReal_mul_I _)).mono ?_
  have hsum : ∑ x, ∑ y, (Complex.normSq (a x y) : ℂ) • ((LA ⊗ₖ LB) * W x y) -
      (LA ⊗ₖ LB) * blockPhase P Q δ =
      (LA ⊗ₖ LB) * (∑ x, ∑ y, (Complex.normSq (a x y) : ℂ) • W x y - blockPhase P Q δ) := by
    simp only [Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul]
  rw [hsum, hmix]
  have hL : opNorm (LA ⊗ₖ LB) ≤ 1 :=
    (SharedMeasurement.isIsometry_of_mem_unitaryGroup
      (kronecker_mem_unitaryGroup hLA hLB)).opNorm_le_one
  have hres : opNorm ((P.prod Q).spectral v - blockPhase P Q δ) ≤ ε := by
    rw [blockPhase_eq_spectral, ProjectiveResolution.spectral_sub]
    exact (P.prod Q).opNorm_spectral_le hε0 hv
  have := (opNorm_mul_le (LA ⊗ₖ LB) ((P.prod Q).spectral v - blockPhase P Q δ)).trans
    (mul_le_mul hL hres (opNorm_nonneg _) zero_le_one)
  linarith

/-- **Unbiased rounding (diagonal step 4), Bob's side.** Alice privately rounds
each residual phase up or down with the probabilities that make the error
mean zero, then the finite-group protocol for `(ℤ/N)^(r-1)` runs on the sampled
grid gate. For `2π ≤ N` the normalized diamond error is at most `2π²/N²`
(full error `4π²/N²`), with resource Schmidt rank at most `N^(r-1)`. -/
theorem hasApproxLOSCC_blockPhase_unbiased (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (N : ℕ) [NeZero N]
    (hN : 2 * Real.pi ≤ N) :
    HasApproxLOSCC (blockPhase P Q θ) (N ^ (Fintype.card κ - 1)) (2 * Real.pi ^ 2 / N ^ 2) := by
  set δ := residualPhase θ i₀ j₀
  set t : ι × κ → ℝ := fun x => δ x.1 x.2 * N / (2 * Real.pi)
  set n := roundLabels N j₀ t with hn
  set ρ := zmodRep N Q j₀
  set X := zmodCharacters (S := {j // j ≠ j₀}) N
  set p : (ι × κ → Fin 2) → ℝ := fun s => ∏ x, roundWeight t x (s x)
  have hp : ∀ s, 0 ≤ p s := fun s => Finset.prod_nonneg fun x _ => roundWeight_nonneg t x (s x)
  set M := (groupMeasurement P (n 0) ρ X).mixA (fun s => (groupMeasurement P (n s) ρ X).krausA)
    (fun s => (groupMeasurement P (n s) ρ X).normalizedA) p hp (sum_prod_roundWeight t)
  set F := fun s => groupByproductForm P (n s) ρ X
  have hbr : ∀ q k, M.branch q k = ((√(p q.1) : ℝ) * (F q.1).coeff q.2 k) •
      (((F q.1).byproductA q.2 k ⊗ₖ (F q.1).byproductB q.2 k) *
        controlledTarget P (n q.1) ρ) := by
    intro q k
    rw [SharedMeasurement.branch_mixA, ← smul_smul]
    exact congrArg _ ((F q.1).branch_eq q.2 k)
  have hR : schmidtRank M.resource ≤ N ^ (Fintype.card κ - 1) := by
    rw [← card_zmodGroup N j₀]
    exact schmidtRank_le_card_left _
  set v : (ι × κ → Fin 2) → ι × κ → ℂ := fun s x =>
    if h : x.2 = j₀ then 1 else (ZMod.stdAddChar (n s x.1 ⟨x.2, h⟩) : ℂ)
  have hmix : ∑ q : (ι × κ → Fin 2) × ({j // j ≠ j₀} → ZMod N), ∑ k,
      (Complex.normSq ((√(p q.1) : ℝ) * (F q.1).coeff q.2 k) : ℂ) •
        controlledTarget P (n q.1) ρ = (P.prod Q).spectral (∑ s, (p s : ℂ) • v s) := by
    refine (sum_normSq_groupCoeff P n ρ X p hp (fun s => controlledTarget P (n s) ρ)).trans ?_
    rw [← ProjectiveResolution.sum_smul_spectral]
    exact Finset.sum_congr rfl fun s _ => by rw [controlledTarget_zmod]
  refine (hasApproxLOSCC_blockPhase_of_mix P Q θ i₀ j₀ M _ _ _ ?_ ?_ _ ?_ hbr hR _ hmix
    (by positivity) (ε := Real.pi ^ 2 / N ^ 2) ?_).mono (le_of_eq (by ring))
  · exact fun q k => (F q.1).byproductA_mem q.2 k
  · exact fun q k => (F q.1).byproductB_mem q.2 k
  · exact fun q _ => controlledTarget_mem_unitaryGroup _ _ _
  intro x
  have hpsum : ∑ s, (p s : ℂ) = 1 := by exact_mod_cast sum_prod_roundWeight t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
  by_cases hx : x.2 = j₀
  · have h0 : residualPhase θ i₀ j₀ x.1 j₀ = 0 := by simp only [residualPhase]; ring
    simp only [hx, dite_true, mul_one, hpsum, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, norm_zero]
    positivity
  · simp only [hx, dite_false, hn, roundLabels, Prod.mk.eta]
    have ht : 2 * Real.pi / N * t x = residualPhase θ i₀ j₀ x.1 x.2 := by
      have := Real.pi_pos
      have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      simp only [t, δ]
      field_simp
    have := norm_sum_roundWeight_stdAddChar_le N hN t x
    rwa [ht] at this

/-- **Unbiased rounding, Alice's side.** The same protocol with the
laboratories exchanged: Schmidt rank at most `N^(p-1)`. -/
theorem hasApproxLOSCC_blockPhase_unbiased_alice (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (N : ℕ)
    [NeZero N] (hN : 2 * Real.pi ≤ N) :
    HasApproxLOSCC (blockPhase P Q θ) (N ^ (Fintype.card ι - 1)) (2 * Real.pi ^ 2 / N ^ 2) := by
  set δ := residualPhase θ i₀ j₀
  set t : κ × ι → ℝ := fun y => δ y.2 y.1 * N / (2 * Real.pi)
  set n := roundLabels N i₀ t with hn
  set ρ := zmodRep N P i₀
  set X := zmodCharacters (S := {i // i ≠ i₀}) N
  set p : (κ × ι → Fin 2) → ℝ := fun s => ∏ y, roundWeight t y (s y)
  have hp : ∀ s, 0 ≤ p s := fun s => Finset.prod_nonneg fun y _ => roundWeight_nonneg t y (s y)
  set M := (groupMeasurement Q (n 0) ρ X).mixA (fun s => (groupMeasurement Q (n s) ρ X).krausA)
    (fun s => (groupMeasurement Q (n s) ρ X).normalizedA) p hp (sum_prod_roundWeight t)
  set F := fun s => groupByproductForm Q (n s) ρ X
  have hbr : ∀ k q, M.swap.branch k q = ((√(p q.1) : ℝ) * (F q.1).coeff q.2 k) •
      (((F q.1).byproductB q.2 k ⊗ₖ (F q.1).byproductA q.2 k) *
        swapFactors (controlledTarget Q (n q.1) ρ)) := by
    intro k q
    rw [SharedMeasurement.branch_swap, SharedMeasurement.branch_mixA]
    change swapFactors (_ • (groupMeasurement Q (n q.1) ρ X).branch q.2 k) = _
    rw [(F q.1).branch_eq q.2 k, smul_smul, swapFactors_smul, swapFactors_mul,
      swapFactors_kronecker]
  have hR : schmidtRank M.swap.resource ≤ N ^ (Fintype.card ι - 1) := by
    rw [← card_zmodGroup N i₀]
    exact schmidtRank_le_card_left _
  set v : (κ × ι → Fin 2) → κ × ι → ℂ := fun s y =>
    if h : y.2 = i₀ then 1 else (ZMod.stdAddChar (n s y.1 ⟨y.2, h⟩) : ℂ)
  have hmix : ∑ k, ∑ q : (κ × ι → Fin 2) × ({i // i ≠ i₀} → ZMod N),
      (Complex.normSq ((√(p q.1) : ℝ) * (F q.1).coeff q.2 k) : ℂ) •
        swapFactors (controlledTarget Q (n q.1) ρ) =
      (P.prod Q).spectral (fun x => (∑ s, (p s : ℂ) • v s) x.swap) := by
    have e : ∑ q : (κ × ι → Fin 2) × ({i // i ≠ i₀} → ZMod N), ∑ k,
        (Complex.normSq ((√(p q.1) : ℝ) * (F q.1).coeff q.2 k) : ℂ) •
          controlledTarget Q (n q.1) ρ = (Q.prod P).spectral (∑ s, (p s : ℂ) • v s) := by
      refine (sum_normSq_groupCoeff Q n ρ X p hp (fun s => controlledTarget Q (n s) ρ)).trans ?_
      rw [← ProjectiveResolution.sum_smul_spectral]
      exact Finset.sum_congr rfl fun s _ => by rw [controlledTarget_zmod]
    rw [← swapFactors_prod_spectral, Finset.sum_comm, ← e]
    simp only [swapFactors, submatrix_sum]
    rfl
  refine (hasApproxLOSCC_blockPhase_of_mix P Q θ i₀ j₀ M.swap _ _ _ ?_ ?_ _ ?_ hbr hR _ hmix
    (by positivity) (ε := Real.pi ^ 2 / N ^ 2) ?_).mono (le_of_eq (by ring))
  · exact fun k q => (F q.1).byproductB_mem q.2 k
  · exact fun k q => (F q.1).byproductA_mem q.2 k
  · exact fun _ q => swapFactors_mem_unitaryGroup (controlledTarget_mem_unitaryGroup _ _ _)
  intro x
  have hpsum : ∑ s, (p s : ℂ) = 1 := by exact_mod_cast sum_prod_roundWeight t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Prod.fst_swap, Prod.snd_swap]
  by_cases hx : x.1 = i₀
  · have h0 : residualPhase θ i₀ j₀ i₀ x.2 = 0 := by simp only [residualPhase]; ring
    simp only [hx, dite_true, mul_one, hpsum, h0, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, sub_self, norm_zero]
    positivity
  · simp only [hx, dite_false, hn, roundLabels]
    have ht : 2 * Real.pi / N * t (x.2, x.1) = residualPhase θ i₀ j₀ x.1 x.2 := by
      have := Real.pi_pos
      have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      simp only [t, δ]
      field_simp
    have := norm_sum_roundWeight_stdAddChar_le N hN t (x.2, x.1)
    rwa [ht] at this

/-- **Unbiased rounding, symmetric form.** Schmidt rank at most
`N^(min(p,r)-1)` with normalized diamond error at most `2π²/N²`. -/
theorem hasApproxLOSCC_blockPhase_unbiased_min (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) (N : ℕ)
    [NeZero N] (hN : 2 * Real.pi ≤ N) :
    HasApproxLOSCC (blockPhase P Q θ) (N ^ (min (Fintype.card ι) (Fintype.card κ) - 1))
      (2 * Real.pi ^ 2 / N ^ 2) := by
  rcases le_total (Fintype.card ι) (Fintype.card κ) with h | h
  · rw [min_eq_left h]
    exact hasApproxLOSCC_blockPhase_unbiased_alice P Q θ i₀ j₀ N hN
  · rw [min_eq_right h]
    exact hasApproxLOSCC_blockPhase_unbiased P Q θ i₀ j₀ N hN

/-- **Unbiased-rounding budget.** For full diamond error `0 < ε ≤ 1` and
`2π/√ε ≤ 2^m` (e.g. `m = ⌈log₂(2π/√ε)⌉`), every block-phase gate has an LOSCC
implementation with full diamond error at most `ε` and Schmidt rank at most
`2^(m(min(p,r)-1))`, i.e. `q ≤ 2(min(p,r)-1)m` resource qubits. -/
theorem hasApproxLOSCC_blockPhase_unbiased_pow_two (θ : ι → κ → ℝ) (i₀ : ι) (j₀ : κ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) (hm : 2 * Real.pi / √ε ≤ 2 ^ m) :
    HasApproxLOSCC (blockPhase P Q θ)
      (2 ^ (m * (min (Fintype.card ι) (Fintype.card κ) - 1))) (ε / 2) := by
  have hs : 0 < √ε := Real.sqrt_pos.mpr hε
  have hs1 : √ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hpi := Real.pi_pos
  rw [div_le_iff₀ hs] at hm
  have hN : 2 * Real.pi ≤ ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h := hasApproxLOSCC_blockPhase_unbiased_min P Q θ i₀ j₀ (2 ^ m) hN
  rw [← pow_mul] at h
  refine h.mono ?_
  push_cast
  rw [div_le_div_iff₀ (by positivity) two_pos]
  have hsq : (2 * Real.pi) ^ 2 ≤ ((2 : ℝ) ^ m * √ε) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hε.le] at hsq
  nlinarith

end Protocol

end NLQC.Core
