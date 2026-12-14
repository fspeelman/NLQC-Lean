module

public import NLQC.Core.Channels.PureStateDistance
public import NLQC.Math.FiniteMinimax
public import NLQC.Math.Spectrum

@[expose] public section

/-!
# Probabilistic mixtures of a unitary cover
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker ComplexOrder

section SVD

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Singular value decomposition** of a square matrix: `C = V diag(s) Rᴴ` with unitaries
`V`, `R` and `s ≥ 0`. -/
theorem exists_svd (C : Matrix ι ι ℂ) :
    ∃ (V R : Matrix ι ι ℂ) (s : ι → ℝ), IsIsometry V ∧ IsIsometry R ∧ (∀ k, 0 ≤ s k) ∧
      C = V * diagonal (fun k => (s k : ℂ)) * Rᴴ := by
  obtain ⟨V, hV, hV', hg⟩ := exists_schmidt_coordinates C
  set N := Vᴴ * C
  set w := schmidtWeights C
  have hrow : ∀ k l, ∑ j, N k j * star (N l j) = if k = l then (w k : ℂ) else 0 := by
    intro k l
    have := congrFun (congrFun hg k) l
    simpa [Matrix.mul_apply, conjTranspose_apply, diagonal_apply] using this
  have hzero : ∀ k, w k = 0 → ∀ j, N k j = 0 := by
    intro k hk j
    have h := hrow k k
    simp only [↓reduceIte, hk, Complex.ofReal_zero] at h
    have hre : ∑ j, Complex.normSq (N k j) = 0 := by
      have := congrArg Complex.re h
      simpa [Complex.mul_conj, Complex.re_sum] using this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hre j
      (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp this
  have hsq : ∀ k, w k ≠ 0 → ((√(w k) : ℝ) : ℂ) ≠ 0 := fun k hk => by
    have hpos : 0 < w k := lt_of_le_of_ne (schmidtWeights_nonneg C k) (Ne.symm hk)
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hsq2 : ∀ k, ((√(w k) : ℝ) : ℂ) * ((√(w k) : ℝ) : ℂ) = (w k : ℂ) := fun k => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (schmidtWeights_nonneg C k)]
  set v : ι → EuclideanSpace ℂ ι := fun k =>
    WithLp.toLp 2 (fun j => star (N k j) / ((√(w k) : ℝ) : ℂ))
  set S : Set ι := {k | w k ≠ 0}
  have hv : Orthonormal ℂ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    simp only [Set.domRestrict_apply, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
      Subtype.mk.injEq]
    have e : ∀ j, star (N l j) / ((√(w l) : ℝ) : ℂ) * (N k j / ((√(w k) : ℝ) : ℂ)) =
        (N k j * star (N l j)) / (((√(w k) : ℝ) : ℂ) * ((√(w l) : ℝ) : ℂ)) := fun j => by
      field_simp
    simp only [Complex.star_def] at e
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div]
    have h := hrow k l
    simp only [Complex.star_def] at h
    rw [h]
    split_ifs with hkl
    · subst hkl
      rw [hsq2, div_self (by exact_mod_cast hk)]
    · simp
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := by simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hfin
  set R : Matrix ι ι ℂ := Matrix.of fun i k => (b k : EuclideanSpace ℂ ι) i
  have hR : IsIsometry R := by
    unfold IsIsometry
    ext i j
    have h := b.inner_eq_ite i j
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply] at h
    simp only [R, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨V, R, fun k => √(w k), hV, hR, fun k => Real.sqrt_nonneg _, ?_⟩
  have hC : C = V * N := by
    rw [← Matrix.mul_assoc, show V * Vᴴ = 1 by simpa [IsIsometry] using hV', Matrix.one_mul]
  rw [hC, Matrix.mul_assoc]
  congr 1
  ext k j
  simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, R, of_apply]
  by_cases hk : w k = 0
  · simp [hk, hzero k hk j]
  · have hbk : b k = v k := hb k hk
    rw [hbk]
    simp only [v, star_div₀, Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.conj_conj]
    field_simp [hsq k hk]

end SVD

section PositivePart

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Positive-part projector**: a traceless Hermitian `Y` has a projector `P` with
`‖Y‖₁ = 2 Re Tr(P Y)`. -/
theorem exists_proj_traceNorm_eq {Y : Matrix n n ℂ} (hY : Y.IsHermitian) (htr : Y.trace = 0) :
    ∃ P : Matrix n n ℂ, P.IsHermitian ∧ P * P = P ∧ traceNorm Y = 2 * (P * Y).trace.re := by
  set U : Matrix n n ℂ := (hY.eigenvectorUnitary : Matrix n n ℂ)
  set ev := hY.eigenvalues
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hY.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose] using this
  have hYU : Y = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hY.spectral_theorem]
    simp [U, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  set χ : n → ℝ := fun i => if 0 < ev i then 1 else 0
  set P := U * diagonal (fun i => (χ i : ℂ)) * Uᴴ
  refine ⟨P, ?_, ?_, ?_⟩
  · simp only [IsHermitian, P, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp [diagonal_apply, Complex.conj_ofReal]
  · have hχ : diagonal (fun i => (χ i : ℂ)) * diagonal (fun i => (χ i : ℂ)) =
        diagonal (fun i => (χ i : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      ext i
      simp only [χ]
      split_ifs <;> simp
    calc P * P = U * (diagonal (fun i => (χ i : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => (χ i : ℂ))) * Uᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hUU, Matrix.mul_one, hχ]
  · have htrPY : (P * Y).trace = ∑ i, ((χ i * ev i : ℝ) : ℂ) := by
      rw [hYU]
      calc (P * (U * diagonal (fun i => (ev i : ℂ)) * Uᴴ)).trace
          = (U * (diagonal (fun i => (χ i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (ev i : ℂ)))
              * Uᴴ).trace := by simp only [P, Matrix.mul_assoc]
        _ = ((diagonal (fun i => (χ i : ℂ)) * diagonal (fun i => (ev i : ℂ))) * (Uᴴ * U)).trace
            := by rw [hUU, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, hUU,
              Matrix.one_mul, Matrix.mul_one]
        _ = ∑ i, ((χ i * ev i : ℝ) : ℂ) := by
            rw [hUU, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]
            push_cast; rfl
    have hsum : ∑ i, ev i = 0 := by
      have h := hY.trace_eq_sum_eigenvalues
      rw [htr] at h
      have := congrArg Complex.re h
      simpa [Complex.re_sum, ev] using this.symm
    rw [IsHermitian.traceNorm_eq Y hY, htrPY, ← Complex.ofReal_sum, Complex.ofReal_re]
    have habs : ∀ i, |ev i| = 2 * (χ i * ev i) - ev i := by
      intro i
      simp only [χ]
      split_ifs with h
      · rw [abs_of_pos h]; ring
      · rw [abs_of_nonpos (not_lt.mp h)]; ring
    rw [Finset.sum_congr rfl fun i _ => habs i, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      sub_zero]

end PositivePart

section Tests

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The payoff `‖P (W ⊗ 1) w‖²` of a test `(w, P)`, written `Re ⟨u, P u⟩`. -/
noncomputable def testPayoff {β : Type} [Fintype β] [DecidableEq β]
    (P : Matrix (ι × β) (ι × β) ℂ) (w : ι × β → ℂ) (W : Matrix ι ι ℂ) : ℝ :=
  (star ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) ⬝ᵥ (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))).re

/-- The payoff vectors `x ↦ ‖P (U ⊗ 1) w‖² - ‖P (Vₓ ⊗ 1) w‖²` of all tests: a pure input
`w` with `‖w‖ ≤ 1` on any finite ancilla and an orthogonal projector `P`. -/
def testSet {X : Type} (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) : Set (X → ℝ) :=
  {s | ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (w : ι × β → ℂ)
    (P : Matrix (ι × β) (ι × β) ℂ), (star w ⬝ᵥ w).re ≤ 1 ∧ P.IsHermitian ∧ P * P = P ∧
      s = fun x => testPayoff P w U - testPayoff P w (V x)}

variable {β₁ β₂ : Type} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]

/-- The weighted direct sum `√a w₁ ⊕ √b w₂` of two inputs. -/
noncomputable def sumVec (a b : ℝ) (w₁ : ι × β₁ → ℂ) (w₂ : ι × β₂ → ℂ) :
    ι × (β₁ ⊕ β₂) → ℂ :=
  fun q => Sum.elim (fun k => (√a : ℂ) * w₁ (q.1, k)) (fun k => (√b : ℂ) * w₂ (q.1, k)) q.2

/-- The block-diagonal sum `P₁ ⊕ P₂` of two operators. -/
def sumMat (P₁ : Matrix (ι × β₁) (ι × β₁) ℂ) (P₂ : Matrix (ι × β₂) (ι × β₂) ℂ) :
    Matrix (ι × (β₁ ⊕ β₂)) (ι × (β₁ ⊕ β₂)) ℂ :=
  of fun q r => Sum.elim (fun k => Sum.elim (fun l => P₁ (q.1, k) (r.1, l)) (fun _ => 0) r.2)
    (fun k => Sum.elim (fun _ => 0) (fun l => P₂ (q.1, k) (r.1, l)) r.2) q.2

omit [DecidableEq ι] in
theorem kronecker_one_mulVec_sumVec (W : Matrix ι ι ℂ) (a b : ℝ) (w₁ : ι × β₁ → ℂ)
    (w₂ : ι × β₂ → ℂ) :
    (W ⊗ₖ (1 : Matrix (β₁ ⊕ β₂) (β₁ ⊕ β₂) ℂ)) *ᵥ sumVec a b w₁ w₂ =
      sumVec a b ((W ⊗ₖ (1 : Matrix β₁ β₁ ℂ)) *ᵥ w₁) ((W ⊗ₖ (1 : Matrix β₂ β₂ ℂ)) *ᵥ w₂) := by
  funext ⟨i, k⟩
  rcases k with k | k <;>
    simp [sumVec, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] [DecidableEq β₁] [DecidableEq β₂] in
theorem sumMat_mulVec_sumVec (P₁ : Matrix (ι × β₁) (ι × β₁) ℂ)
    (P₂ : Matrix (ι × β₂) (ι × β₂) ℂ) (a b : ℝ) (u₁ : ι × β₁ → ℂ) (u₂ : ι × β₂ → ℂ) :
    sumMat P₁ P₂ *ᵥ sumVec a b u₁ u₂ = sumVec a b (P₁ *ᵥ u₁) (P₂ *ᵥ u₂) := by
  funext ⟨i, k⟩
  rcases k with k | k <;>
    simp [sumVec, sumMat, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] [DecidableEq β₁] [DecidableEq β₂] in
theorem dotProduct_sumVec {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u₁ v₁ : ι × β₁ → ℂ)
    (u₂ v₂ : ι × β₂ → ℂ) :
    star (sumVec a b u₁ u₂) ⬝ᵥ sumVec a b v₁ v₂ =
      (a : ℂ) * (star u₁ ⬝ᵥ v₁) + (b : ℂ) * (star u₂ ⬝ᵥ v₂) := by
  have hsa : star (√a : ℂ) * (√a : ℂ) = (a : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  have hsb : star (√b : ℂ) * (√b : ℂ) = (b : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  simp only [sumVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, star_mul', Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  · linear_combination (star (u₁ (i, k)) * v₁ (i, k)) * hsa
  · linear_combination (star (u₂ (i, k)) * v₂ (i, k)) * hsb

omit [DecidableEq ι] [DecidableEq β₁] [DecidableEq β₂] in
theorem sumMat_mul (A₁ B₁ : Matrix (ι × β₁) (ι × β₁) ℂ) (A₂ B₂ : Matrix (ι × β₂) (ι × β₂) ℂ) :
    sumMat A₁ A₂ * sumMat B₁ B₂ = sumMat (A₁ * B₁) (A₂ * B₂) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rcases k with k | k <;> rcases l with l | l <;>
    simp [sumMat, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

omit [Fintype ι] [DecidableEq ι] [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂] in
theorem sumMat_conjTranspose (P₁ : Matrix (ι × β₁) (ι × β₁) ℂ)
    (P₂ : Matrix (ι × β₂) (ι × β₂) ℂ) : (sumMat P₁ P₂)ᴴ = sumMat P₁ᴴ P₂ᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rcases k with k | k <;> rcases l with l | l <;> simp [sumMat]

omit [DecidableEq ι] in
theorem testPayoff_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (P₁ : Matrix (ι × β₁) (ι × β₁) ℂ) (P₂ : Matrix (ι × β₂) (ι × β₂) ℂ)
    (w₁ : ι × β₁ → ℂ) (w₂ : ι × β₂ → ℂ) (W : Matrix ι ι ℂ) :
    testPayoff (sumMat P₁ P₂) (sumVec a b w₁ w₂) W =
      a * testPayoff P₁ w₁ W + b * testPayoff P₂ w₂ W := by
  simp only [testPayoff, kronecker_one_mulVec_sumVec, sumMat_mulVec_sumVec,
    dotProduct_sumVec ha hb, Complex.add_re, Complex.re_ofReal_mul]

omit [DecidableEq ι] in
/-- The payoff set is convex: tests combine by direct sums of ancillas. -/
theorem convex_testSet {X : Type} (U : Matrix ι ι ℂ) (V : X → Matrix ι ι ℂ) :
    Convex ℝ (testSet U V) := by
  rintro s₁ ⟨β₁, _, _, w₁, P₁, hw₁, hP₁, hPP₁, rfl⟩ s₂ ⟨β₂, _, _, w₂, P₂, hw₂, hP₂, hPP₂, rfl⟩
    a b ha hb hab
  refine ⟨β₁ ⊕ β₂, inferInstance, inferInstance, sumVec a b w₁ w₂, sumMat P₁ P₂, ?_, ?_, ?_, ?_⟩
  · rw [dotProduct_sumVec ha hb, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    nlinarith
  · unfold IsHermitian
    rw [sumMat_conjTranspose, hP₁.eq, hP₂.eq]
  · rw [sumMat_mul, hPP₁, hPP₂]
  · funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, testPayoff_sum ha hb]
    ring

end Tests

section TestBound

variable {m : Type} [Fintype m]

theorem re_star_dotProduct_self (x : m → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz: `|⟨x, y⟩|² ≤ ‖x‖² ‖y‖²`. -/
theorem norm_star_dotProduct_sq_le (x y : m → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re := by
  rw [dotProduct_comm, re_star_dotProduct_self, re_star_dotProduct_self, mul_comm]
  exact NLQC.Math.norm_dotProduct_star_sq_le y x

theorem star_dotProduct_self_eq_re (x : m → ℂ) :
    star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.ofReal_im]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]

variable [DecidableEq m]

omit [DecidableEq m] in
theorem star_mulVec_dotProduct {P : Matrix m m ℂ} (hP : P.IsHermitian) (u v : m → ℂ) :
    star (P *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (P *ᵥ v) := by
  rw [star_mulVec, hP.eq, dotProduct_mulVec]

omit [DecidableEq m] in
theorem proj_quad {P : Matrix m m ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (u : m → ℂ) :
    star u ⬝ᵥ (P *ᵥ u) = star (P *ᵥ u) ⬝ᵥ (P *ᵥ u) := by
  rw [star_mulVec_dotProduct hP, mulVec_mulVec, hPP]

theorem norm_entry_le_one {M : Matrix m m ℂ} (hM : IsIsometry M) (k : m) : ‖M k k‖ ≤ 1 := by
  have h := congrFun (congrFun hM k) k
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h
  have hre : ∑ i, ‖M i k‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [Complex.one_re, Complex.re_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hk : ‖M k k‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (f := fun i => ‖M i k‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
  nlinarith [norm_nonneg (M k k)]

theorem isIsometry_conjTranspose_of_square {M : Matrix m m ℂ} (hM : IsIsometry M) :
    IsIsometry Mᴴ := by
  unfold IsIsometry at hM ⊢
  rw [conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp hM

end TestBound

section TestBound2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem dotProduct_kronecker_eq_trace {β : Type} [Fintype β] [DecidableEq β]
    (φ w : ι × β → ℂ) (W : Matrix ι ι ℂ) :
    star φ ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) =
      (W * of fun j i => ∑ k, w (j, k) * star (φ (i, k))).trace := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, trace, diag, Matrix.mul_apply, of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem purification_inner (Vs : Matrix ι ι ℂ) {s : ι → ℝ} (hs : ∀ k, 0 ≤ s k) {T : ℝ}
    (hT : 0 < T) (A B : Matrix ι ι ℂ) :
    star ((A ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ fun q => ((√(s q.2 / T) : ℝ) : ℂ) * Vs q.1 q.2) ⬝ᵥ
        ((B ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ fun q => ((√(s q.2 / T) : ℝ) : ℂ) * Vs q.1 q.2) =
      ∑ k, ((s k / T : ℝ) : ℂ) * (Vsᴴ * Aᴴ * B * Vs) k k := by
  have hsq : ∀ k, ((√(s k / T) : ℝ) : ℂ) * ((√(s k / T) : ℝ) : ℂ) = ((s k / T : ℝ) : ℂ) :=
    fun k => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hs k) hT.le)]
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.star_apply,
    star_sum, star_mul', Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => ?_
  linear_combination ((starRingEnd ℂ) (A i l) * (starRingEnd ℂ) (Vs l k) * B i j * Vs j k) *
    hsq k

/-- **Each test is won by some cover element** (the quadratic gain of [AKT, Lemma 4.2]):
if `Vₓ` is an `η`-cover of all unitaries, every test `(w, P)` has some `x` with payoff
`‖P (U ⊗ 1) w‖² - ‖P (Vₓ ⊗ 1) w‖² ≤ η²`. -/
theorem exists_test_le {X : Type} [Nonempty X] {U : Matrix ι ι ℂ} (hU : IsIsometry U)
    {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) {η : ℝ}
    (hcover : ∀ W : Matrix ι ι ℂ, IsIsometry W → ∃ x, diamondError (adConj W) (adConj (V x)) ≤ η)
    {β : Type} [Fintype β] [DecidableEq β] (w : ι × β → ℂ) (hw : (star w ⬝ᵥ w).re ≤ 1)
    {P : Matrix (ι × β) (ι × β) ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    ∃ x, testPayoff P w U - testPayoff P w (V x) ≤ η ^ 2 := by
  -- payoffs are squared norms of projections
  have hpay : ∀ W : Matrix ι ι ℂ, testPayoff P w W =
      (star (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)) ⬝ᵥ
        (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))).re :=
    fun W => by rw [testPayoff, proj_quad hP hPP]
  have hpay0 : ∀ W, 0 ≤ testPayoff P w W := fun W => by
    rw [hpay, re_star_dotProduct_self]; positivity
  set a := (U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w
  set pa := P *ᵥ a
  set r := (star pa ⬝ᵥ pa).re
  have hr0 : 0 ≤ r := by simp only [r, re_star_dotProduct_self]; positivity
  rcases hr0.eq_or_lt with hr | hr
  · refine ⟨Classical.arbitrary X, ?_⟩
    have : testPayoff P w U = 0 := by rw [hpay]; exact hr.symm
    rw [this]
    nlinarith [hpay0 (V (Classical.arbitrary X))]
  -- the unit vector `φ ∝ P (U ⊗ 1) w`
  have hsr : ((√r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have hsr2 : ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
  set φ : ι × β → ℂ := ((√r : ℝ) : ℂ)⁻¹ • pa
  have hpar : star pa ⬝ᵥ pa = (r : ℂ) := star_dotProduct_self_eq_re pa
  have hφ : star φ ⬝ᵥ φ = 1 := by
    simp only [φ, star_smul, smul_dotProduct, dotProduct_smul, hpar, smul_eq_mul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
    field_simp
    rw [sq]; exact hsr2.symm
  have hPφ : P *ᵥ φ = φ := by
    simp only [φ, mulVec_smul, pa, mulVec_mulVec, hPP]
  set F : Matrix ι ι ℂ → ℂ := fun W => star φ ⬝ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)
  have hFU : ‖F U‖ ^ 2 = testPayoff P w U := by
    have e : F U = ((√r : ℝ) : ℂ) := by
      simp only [F, φ, star_smul, smul_dotProduct, star_inv₀, Complex.star_def,
        Complex.conj_ofReal, smul_eq_mul]
      have hpa : star pa ⬝ᵥ a = (r : ℂ) := by
        simp only [pa]
        rw [star_mulVec_dotProduct hP, proj_quad hP hPP]
        exact hpar
      rw [hpa, ← hsr2]
      field_simp
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr.le,
      hpay]
  have hFV : ∀ W, ‖F W‖ ^ 2 ≤ testPayoff P w W := by
    intro W
    have e : F W = star φ ⬝ᵥ (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)) := by
      simp only [F]
      rw [← star_mulVec_dotProduct hP, hPφ]
    rw [e, hpay]
    have := norm_star_dotProduct_sq_le φ (P *ᵥ ((W ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w))
    rwa [hφ, Complex.one_re, one_mul] at this
  -- singular value decomposition of the reduced operator
  set Cm : Matrix ι ι ℂ := of fun j i => ∑ k, w (j, k) * star (φ (i, k))
  have hFC : ∀ W, F W = (W * Cm).trace := fun W => dotProduct_kronecker_eq_trace φ w W
  obtain ⟨Vs, R, sv, hVs, hR, hsv, hCm⟩ := exists_svd Cm
  have hRt := isIsometry_conjTranspose_of_square hR
  have hVst := isIsometry_conjTranspose_of_square hVs
  have hFsum : ∀ W, F W = ∑ k, (sv k : ℂ) * (Rᴴ * W * Vs) k k := by
    intro W
    rw [hFC, hCm]
    calc (W * (Vs * diagonal (fun k => (sv k : ℂ)) * Rᴴ)).trace
        = (Rᴴ * W * Vs * diagonal (fun k => (sv k : ℂ))).trace := by
          rw [show W * (Vs * diagonal (fun k => (sv k : ℂ)) * Rᴴ) =
            (W * Vs * diagonal (fun k => (sv k : ℂ))) * Rᴴ by simp only [Matrix.mul_assoc],
            trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ∑ k, (sv k : ℂ) * (Rᴴ * W * Vs) k k := by
          simp only [trace, diag, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  set T := ∑ k, sv k
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => hsv k
  have hFle : ∀ W, IsIsometry W → ‖F W‖ ≤ T := by
    intro W hW
    rw [hFsum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsv k)]
    exact mul_le_of_le_one_right (hsv k) (norm_entry_le_one ((hRt.mul hW).mul hVs) k)
  set V₀ := R * Vsᴴ
  have hV₀ : IsIsometry V₀ := hR.mul hVst
  have hFV₀ : F V₀ = (T : ℂ) := by
    rw [hFsum]
    have : Rᴴ * V₀ * Vs = 1 := by
      simp only [V₀, ← Matrix.mul_assoc]
      rw [show Rᴴ * R = 1 from hR, Matrix.one_mul]
      exact hVs
    simp [this, T]
  have hT1 : T ≤ 1 := by
    have h := norm_star_dotProduct_sq_le φ ((V₀ ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)
    rw [hφ, Complex.one_re, one_mul, dotProduct_isometry_mulVec (hV₀.kronecker isIsometry_one)]
      at h
    have h2 : ‖F V₀‖ ^ 2 ≤ 1 := h.trans hw
    rw [hFV₀, Complex.norm_real, Real.norm_of_nonneg hT0] at h2
    nlinarith
  rcases hT0.eq_or_lt with hT | hT
  · refine ⟨Classical.arbitrary X, ?_⟩
    have h1 := hFle U hU
    rw [← hT] at h1
    have h2 : ‖F U‖ = 0 := le_antisymm h1 (norm_nonneg _)
    have h3 := hFU
    rw [h2] at h3
    nlinarith [hpay0 (V (Classical.arbitrary X))]
  -- the purification `χ = ∑ₖ √(sₖ/T) uₖ ⊗ |k⟩` and the cover element near `V₀`
  set χ : ι × ι → ℂ := fun q => ((√(sv q.2 / T) : ℝ) : ℂ) * Vs q.1 q.2
  have hdiag : ∀ k, (Vsᴴ * Vs) k k = 1 := fun k => by
    rw [show Vsᴴ * Vs = 1 from hVs, Matrix.one_apply_eq]
  have hχ : star χ ⬝ᵥ χ = 1 := by
    have h := purification_inner Vs hsv hT 1 1
    simp only [one_kronecker_one, one_mulVec, conjTranspose_one, hdiag, mul_one] at h
    rw [h, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hT.ne', Complex.ofReal_one]
  have hinner : ∀ W, star ((V₀ ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ χ) ⬝ᵥ
      ((W ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ χ) = F W / T := by
    intro W
    rw [purification_inner Vs hsv hT V₀ W, hFsum, Finset.sum_div]
    have hV₀h : Vsᴴ * V₀ᴴ = Rᴴ := by
      simp only [V₀, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc]
      rw [show Vsᴴ * Vs = 1 from hVs, Matrix.one_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hV₀h]
    push_cast
    ring
  obtain ⟨x, hx⟩ := hcover V₀ hV₀
  refine ⟨x, ?_⟩
  have h1 := one_sub_normSq_le_diamondError_sq hV₀ (hV x) χ hχ
  rw [hinner, norm_div, Complex.norm_real, Real.norm_of_nonneg hT0] at h1
  have hε : diamondError (adConj V₀) (adConj (V x)) ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (diamondError_nonneg _ _) hx 2
  have h2 : T ^ 2 - T ^ 2 * η ^ 2 ≤ ‖F (V x)‖ ^ 2 := by
    have h3 : 1 - (‖F (V x)‖ / T) ^ 2 ≤ η ^ 2 := h1.trans hε
    rw [div_pow] at h3
    have hT2 : 0 < T ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h3 hT2.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hT2.ne'] at this
    linarith
  have h4 : ‖F U‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hFle U hU) 2
  have h5 := hFV (V x)
  have h6 : T ^ 2 * η ^ 2 ≤ η ^ 2 := by
    have : T ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg η]
  rw [← hFU]
  linarith

theorem trace_mul_vecMulVec_star {n : Type} [Fintype n] (P : Matrix n n ℂ) (u : n → ℂ) :
    (P * vecMulVec u (star u)).trace = star u ⬝ᵥ (P *ᵥ u) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- **[AKT, Lemma 4.2] (`lemma:upperbound`)**: if the unitaries `Vₓ` form a finite `η`-cover of
**all** unitaries in normalized diamond distance, then every unitary `U` is approximated by a
probabilistic mixture of the `Vₓ` with normalized diamond error at most `η²`. -/
theorem exists_mixture_diamondError_le_sq {X : Type} [Fintype X] [Nonempty X]
    {U : Matrix ι ι ℂ} (hU : IsIsometry U) {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x))
    {η : ℝ}
    (hcover : ∀ W : Matrix ι ι ℂ, IsIsometry W → ∃ x, diamondError (adConj W) (adConj (V x)) ≤ η) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) ≤ η ^ 2 := by
  classical
  obtain ⟨p, hp0, hp1, hpS⟩ := NLQC.Math.exists_simplex_le_of_convex (testSet U V)
    (convex_testSet U V) (η ^ 2) fun s hs => by
      obtain ⟨β, _, _, w, P, hw, hP, hPP, rfl⟩ := hs
      exact exists_test_le hU hV hcover w hw hP hPP
  refine ⟨p, hp0, hp1, ?_⟩
  set c : Option X → ℝ := fun o => o.elim 1 fun x => -p x
  set W' : Option X → Matrix ι ι ℂ := fun o => o.elim U V
  have hΔ : adConj U - ∑ x, (p x : ℂ) • adConj (V x) = ∑ o, (c o : ℂ) • adConj (W' o) := by
    rw [Fintype.sum_option]
    simp only [c, W', Option.elim_none, Option.elim_some, Complex.ofReal_one, one_smul,
      Complex.ofReal_neg, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => (neg_smul _ _).symm
  have hW' : ∀ o, IsIsometry (W' o) := fun o => by
    cases o with
    | none => exact hU
    | some x => exact hV x
  unfold diamondError
  rw [hΔ]
  suffices h : diamondNorm (∑ o, (c o : ℂ) • adConj (W' o)) ≤ 2 * η ^ 2 by linarith
  refine diamondNorm_le_of_pure c W' (by positivity) fun β _ _ w hw => ?_
  set Y := amplify (∑ o, (c o : ℂ) • adConj (W' o)) β (vecMulVec w (star w))
  have hYsum : Y = ∑ o, (c o : ℂ) • vecMulVec ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)
      (star ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w)) := by
    simp only [Y, amplify_sum_smul, amplify_adConj_vecMulVec]
  have hY : Y.IsHermitian := isHermitian_amplify_sum_adConj c W' (isHermitian_vecMulVec_star w)
  have hnorm : ∀ o, star ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) ⬝ᵥ
      ((W' o ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) = star w ⬝ᵥ w := fun o =>
    dotProduct_isometry_mulVec ((hW' o).kronecker isIsometry_one) w w
  have hcsum : ∑ o, (c o : ℂ) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, Option.elim_none, Option.elim_some, Complex.ofReal_one, Complex.ofReal_neg]
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
    ring
  have htr : Y.trace = 0 := by
    rw [hYsum, trace_sum]
    simp only [trace_smul, trace_vecMulVec, smul_eq_mul]
    simp only [dotProduct_comm _ (star _), hnorm, ← Finset.sum_mul, hcsum, zero_mul]
  obtain ⟨P, hP, hPP, hYP⟩ := exists_proj_traceNorm_eq hY htr
  rw [hYP]
  have hval : (P * Y).trace.re = ∑ x, p x * (testPayoff P w U - testPayoff P w (V x)) := by
    rw [hYsum, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec_star, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
    rw [Fintype.sum_option]
    simp only [c, W', Option.elim_none, Option.elim_some, one_mul, neg_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, Finset.sum_neg_distrib]
    simp only [testPayoff]
    ring
  have hmem : (fun x => testPayoff P w U - testPayoff P w (V x)) ∈ testSet U V :=
    ⟨β, inferInstance, inferInstance, w, P, hw, hP, hPP, rfl⟩
  have := hpS _ hmem
  rw [hval]
  linarith

end TestBound2

end NLQC.Core
