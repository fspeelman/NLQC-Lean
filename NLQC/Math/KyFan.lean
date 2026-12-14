module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Ky Fan sums of Hermitian matrices
-/

namespace NLQC.Math

open Matrix Finset

section Bathtub

/-- **Bathtub inequality.** For an antitone nonnegative `μ` and weights
`0 ≤ aᵢ ≤ 1` of total at most `m`, `∑ μᵢ aᵢ ≤ ∑_{i<m} μᵢ`. -/
theorem sum_mul_le_sum_lt_of_antitone {N : ℕ} {μ : Fin N → ℝ} (hμ : Antitone μ)
    (hμ0 : ∀ i, 0 ≤ μ i) {a : Fin N → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    {m : ℕ} (hm : ∑ i, a i ≤ m) :
    ∑ i, μ i * a i ≤ ∑ i with i.val < m, μ i := by
  by_cases hmN : N ≤ m
  · have h : (univ.filter fun i : Fin N => i.val < m) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [h]
    exact sum_le_sum fun i _ => by nlinarith [hμ0 i, ha1 i]
  · rw [not_le] at hmN
    set t := μ ⟨m, hmN⟩ with ht
    have ht0 : 0 ≤ t := hμ0 _
    have hlo : ∀ i : Fin N, i.val < m → t ≤ μ i := fun i hi =>
      hμ (show i ≤ ⟨m, hmN⟩ from Fin.mk_le_mk.2 hi.le)
    have hhi : ∀ i : Fin N, ¬ i.val < m → μ i ≤ t := fun i hi =>
      hμ (show (⟨m, hmN⟩ : Fin N) ≤ i from Fin.mk_le_mk.2 (not_lt.1 hi))
    have hcard : ((univ.filter fun i : Fin N => i.val < m).card : ℝ) = m := by
      rw [Fin.card_filter_val_lt, min_eq_right hmN.le]
    have hsplit := sum_filter_add_sum_filter_not univ (fun i : Fin N => i.val < m)
      (fun i => μ i * a i)
    have hsplit' := sum_filter_add_sum_filter_not univ (fun i : Fin N => i.val < m) a
    have h1 : ∑ i with i.val < m, t * (1 - a i) ≤ ∑ i with i.val < m, μ i * (1 - a i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hlo i (mem_filter.1 hi).2)
        (by linarith [ha1 i])
    have h2 : ∑ i with ¬ i.val < m, μ i * a i ≤ ∑ i with ¬ i.val < m, t * a i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hhi i (mem_filter.1 hi).2) (ha0 i)
    have e1 : ∑ i with i.val < m, t * (1 - a i) =
        t * m - t * ∑ i with i.val < m, a i := by
      rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard, mul_sub]
    have e2 : ∑ i with i.val < m, μ i * (1 - a i) =
        ∑ i with i.val < m, μ i - ∑ i with i.val < m, μ i * a i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have e3 : ∑ i with ¬ i.val < m, t * a i = t * ∑ i with ¬ i.val < m, a i := by
      rw [mul_sum]
    have hta : t * ∑ i, a i ≤ t * m := mul_le_mul_of_nonneg_left hm ht0
    rw [← hsplit'] at hta
    nlinarith

end Bathtub

section Vectors

variable {n : Type*} [Fintype n]

/-- `⟨v, v⟩ = ∑ₐ |vₐ|²`. -/
theorem re_star_dotProduct_self (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ a, Complex.normSq (v a) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  exact sum_congr rfl fun a _ => by ring

/-- `|⟨u, v⟩| = |⟨v, u⟩|`. -/
theorem normSq_star_dotProduct_comm (u v : n → ℂ) :
    Complex.normSq (star u ⬝ᵥ v) = Complex.normSq (star v ⬝ᵥ u) := by
  rw [star_dotProduct v u, Complex.star_def, Complex.normSq_conj]

theorem re_star_dotProduct_self_nonneg (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [re_star_dotProduct_self]
  exact sum_nonneg fun a _ => Complex.normSq_nonneg _

/-- `‖toLp v‖² = ⟨v, v⟩`. -/
theorem norm_toLp_sq (v : n → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [EuclideanSpace.norm_sq_eq, re_star_dotProduct_self]
  exact sum_congr rfl fun a _ => (Complex.normSq_eq_norm_sq _).symm

variable {ι : Type*} [DecidableEq ι]

/-- An orthonormal family of vectors `n → ℂ` for the inner product `star u ⬝ᵥ v`. -/
def OrthonormalVecs (x : ι → n → ℂ) : Prop :=
  ∀ i j, star (x i) ⬝ᵥ x j = if i = j then 1 else 0

theorem OrthonormalVecs.orthonormal {x : ι → n → ℂ} (hx : OrthonormalVecs x) :
    Orthonormal ℂ (fun i => (WithLp.toLp 2 (x i) : EuclideanSpace ℂ n)) :=
  orthonormal_iff_ite.2 fun i j => by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    exact hx i j

theorem OrthonormalVecs.self {x : ι → n → ℂ} (hx : OrthonormalVecs x) (i : ι) :
    star (x i) ⬝ᵥ x i = 1 := by
  rw [hx i i, ite_eq_left rfl]

/-- **Bessel's inequality**: `∑_{i ∈ s} |⟨xᵢ, v⟩|² ≤ ⟨v, v⟩`. -/
theorem OrthonormalVecs.sum_normSq_le {x : ι → n → ℂ} (hx : OrthonormalVecs x)
    (s : Finset ι) (v : n → ℂ) :
    ∑ i ∈ s, Complex.normSq (star (x i) ⬝ᵥ v) ≤ (star v ⬝ᵥ v).re := by
  have h := hx.orthonormal.sum_inner_products_le (WithLp.toLp 2 v) (s := s)
  simp only [EuclideanSpace.inner_toLp_toLp] at h
  rw [norm_toLp_sq] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq, dotProduct_comm]

end Vectors

section Eigenbasis

variable {n : Type*} [Fintype n]

/-- The vectors of an orthonormal basis of `EuclideanSpace ℂ n` are orthonormal. -/
theorem orthonormalVecs_orthonormalBasis [DecidableEq n]
    (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    OrthonormalVecs (fun j => ⇑(b j)) := fun i j => by
  have h := orthonormal_iff_ite.1 b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

/-- **Parseval** in an orthonormal basis: `∑ⱼ |⟨bⱼ, v⟩|² = ⟨v, v⟩`. -/
theorem sum_normSq_orthonormalBasis (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (v : n → ℂ) :
    ∑ j, Complex.normSq (star ⇑(b j) ⬝ᵥ v) = (star v ⬝ᵥ v).re := by
  have h := b.sum_sq_norm_inner_right (WithLp.toLp 2 v)
  rw [norm_toLp_sq] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, Complex.normSq_eq_norm_sq, dotProduct_comm]

/-- **Completeness** of an orthonormal basis: `∑ⱼ ⟨u, bⱼ⟩ ⟨bⱼ, v⟩ = ⟨u, v⟩`. -/
theorem sum_dotProduct_mul_orthonormalBasis (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (u v : n → ℂ) :
    ∑ j, (star u ⬝ᵥ ⇑(b j)) * (star ⇑(b j) ⬝ᵥ v) = star u ⬝ᵥ v := by
  have h := b.sum_inner_mul_inner (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm (WithLp.ofLp (b j)), dotProduct_comm (WithLp.ofLp (WithLp.toLp 2 v))]

variable {A : Matrix n n ℂ}

/-- `⟨w, A v⟩ = ⟨A w, v⟩` for a Hermitian `A`. -/
theorem IsHermitian.star_dotProduct_mulVec (hA : A.IsHermitian) (w v : n → ℂ) :
    star w ⬝ᵥ (A *ᵥ v) = star (A *ᵥ w) ⬝ᵥ v := by
  rw [star_mulVec, hA.eq, dotProduct_mulVec]

variable [DecidableEq n]

/-- **Rayleigh sums in the eigenbasis:** `⟨v, A v⟩ = ∑ⱼ λⱼ |⟨wⱼ, v⟩|²`. -/
theorem IsHermitian.re_star_dotProduct_mulVec (hA : A.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re =
      ∑ j, hA.eigenvalues j * Complex.normSq (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ v) := by
  rw [← sum_dotProduct_mul_orthonormalBasis hA.eigenvectorBasis v (A *ᵥ v), Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [IsHermitian.star_dotProduct_mulVec hA, hA.mulVec_eigenvectorBasis j, star_smul,
    smul_dotProduct]
  rw [star_dotProduct v, star_trivial (hA.eigenvalues j)]
  set z := star ⇑(hA.eigenvectorBasis j) ⬝ᵥ v
  rw [Complex.star_def, Complex.mul_re, Complex.smul_re, Complex.smul_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply, smul_eq_mul, smul_eq_mul]
  ring

end Eigenbasis

section KyFan

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- The eigenvalues are the sorted eigenvalues, reindexed. -/
theorem IsHermitian.eigenvalues_equivOfCardEq (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) k) = hA.eigenvalues₀ k := by
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- Spectral sums over the eigenvalues equal those over the sorted eigenvalues. -/
theorem IsHermitian.sum_eigenvalues_eq_sum_eigenvalues₀ (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ j, f (hA.eigenvalues j) = ∑ k, f (hA.eigenvalues₀ k) := by
  rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))]
  exact sum_congr rfl fun k _ => by rw [IsHermitian.eigenvalues_equivOfCardEq hA]

/-- The eigenvectors have unit norm. -/
theorem IsHermitian.re_star_dotProduct_eigenvectorBasis (hA : A.IsHermitian) (j : n) :
    (star ⇑(hA.eigenvectorBasis j) ⬝ᵥ ⇑(hA.eigenvectorBasis j)).re = 1 := by
  rw [(orthonormalVecs_orthonormalBasis hA.eigenvectorBasis).self j, Complex.one_re]

/-- **Ky Fan, lower bound.** For a Hermitian `A` with nonnegative eigenvalues and an
orthonormal family `xᵢ`, `i ∈ s`, the Rayleigh sum `∑_{i ∈ s} ⟨xᵢ, A xᵢ⟩` is at most the sum
of the `|s|` largest eigenvalues. -/
theorem IsHermitian.sum_re_dotProduct_mulVec_le (hA : A.IsHermitian)
    (hA0 : ∀ k, 0 ≤ hA.eigenvalues₀ k) {ι : Type*} [DecidableEq ι] {x : ι → n → ℂ}
    (hx : OrthonormalVecs x) (s : Finset ι) :
    ∑ i ∈ s, (star (x i) ⬝ᵥ (A *ᵥ x i)).re ≤ ∑ k with k.val < s.card, hA.eigenvalues₀ k := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  set w : n → n → ℂ := fun j => ⇑(hA.eigenvectorBasis j) with hw
  set a : Fin (Fintype.card n) → ℝ := fun k => ∑ i ∈ s, Complex.normSq (star (w (e k)) ⬝ᵥ x i)
    with ha
  have hLHS : ∑ i ∈ s, (star (x i) ⬝ᵥ (A *ᵥ x i)).re = ∑ k, hA.eigenvalues₀ k * a k := by
    simp_rw [IsHermitian.re_star_dotProduct_mulVec hA]
    rw [sum_comm, ← Equiv.sum_comp e]
    refine sum_congr rfl fun k _ => ?_
    rw [ha, mul_sum, IsHermitian.eigenvalues_equivOfCardEq hA]
  have ha0 : ∀ k, 0 ≤ a k := fun k => sum_nonneg fun i _ => Complex.normSq_nonneg _
  have ha1 : ∀ k, a k ≤ 1 := fun k => by
    have h := hx.sum_normSq_le s (w (e k))
    rw [IsHermitian.re_star_dotProduct_eigenvectorBasis hA] at h
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun i _ => normSq_star_dotProduct_comm _ _
  have hsum : ∑ k, a k = s.card := by
    rw [ha, sum_comm]
    have h : ∀ i ∈ s, ∑ k, Complex.normSq (star (w (e k)) ⬝ᵥ x i) = 1 := fun i _ => by
      rw [Equiv.sum_comp e (fun j => Complex.normSq (star (w j) ⬝ᵥ x i)),
        sum_normSq_orthonormalBasis hA.eigenvectorBasis, hx.self, Complex.one_re]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one]
  rw [hLHS]
  exact sum_mul_le_sum_lt_of_antitone hA.eigenvalues₀_antitone hA0 ha0 ha1 hsum.le

end KyFan

section ApproxSVD

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- `⟨∑ cᵢ yᵢ, z⟩ = ∑ c̄ᵢ ⟨yᵢ, z⟩`. -/
theorem star_sum_smul_dotProduct {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → κ → ℂ)
    (z : κ → ℂ) :
    star (∑ i ∈ s, c i • y i) ⬝ᵥ z = ∑ i ∈ s, star (c i) * (star (y i) ⬝ᵥ z) := by
  rw [star_sum, sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [star_smul, smul_dotProduct, smul_eq_mul]

/-- `‖∑ cᵢ yᵢ‖² = ∑ |cᵢ|²` for an orthonormal family `yᵢ`. -/
theorem OrthonormalVecs.re_star_sum_smul_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : ι → κ → ℂ} (hy : OrthonormalVecs y) (c : ι → ℂ) :
    (star (∑ i, c i • y i) ⬝ᵥ (∑ i, c i • y i)).re = ∑ i, Complex.normSq (c i) := by
  rw [star_sum_smul_dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  simp_rw [dotProduct_smul, hy i, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ i c, ite_eq_left (mem_univ i), Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.ofReal_re]

/-- `⟨w, F F† w⟩ = ‖F† w‖²`. -/
theorem re_star_dotProduct_mul_conjTranspose_mulVec (F : Matrix n κ ℂ) (w : n → ℂ) :
    (star w ⬝ᵥ ((F * Fᴴ) *ᵥ w)).re = (star (Fᴴ *ᵥ w) ⬝ᵥ (Fᴴ *ᵥ w)).re := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

/-- `⟨y, F† w⟩ = ⟨F y, w⟩`. -/
theorem star_dotProduct_conjTranspose_mulVec (F : Matrix n κ ℂ) (y : κ → ℂ) (w : n → ℂ) :
    star y ⬝ᵥ (Fᴴ *ᵥ w) = star (F *ᵥ y) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

/-- `‖u - v‖² = ‖u‖² - 2 Re ⟨v, u⟩ + ‖v‖²`. -/
theorem re_star_sub_dotProduct_sub (u v : κ → ℂ) :
    (star (u - v) ⬝ᵥ (u - v)).re =
      (star u ⬝ᵥ u).re - 2 * (star v ⬝ᵥ u).re + (star v ⬝ᵥ v).re := by
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, star_dotProduct u v]
  simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]
  ring

/-- The triangle inequality for `‖v‖ = √⟨v, v⟩`. -/
theorem re_star_add_dotProduct_add_le (u v : κ → ℂ) :
    (star (u + v) ⬝ᵥ (u + v)).re ≤ (√(star u ⬝ᵥ u).re + √(star v ⬝ᵥ v).re) ^ 2 := by
  have h := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ κ) (WithLp.toLp 2 v)
  rw [← WithLp.toLp_add] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ)‖ = √(star u ⬝ᵥ u).re := by
    rw [← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ = √(star v ⬝ᵥ v).re := by
    rw [← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← norm_toLp_sq, ← hu, ← hv]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable [DecidableEq n]

/-- **Ky Fan, upper bound from an approximate singular value decomposition.** Let `xᵢ` and
`yᵢ` be orthonormal families and `sᵢ = ⟨xᵢ, F yᵢ⟩`. Then the sum of the `m` largest
eigenvalues of `F F†` is at most `T + 2 √(T Q) + Q`, where `T = ∑ |sᵢ|² aᵢ` for some weights
`0 ≤ aᵢ ≤ 1` of total at most `m`, and `Q = ‖F‖₂² - ∑ |sᵢ|²` is the squared Frobenius distance
from `F` to `∑ sᵢ xᵢ yᵢ†`. -/
theorem sum_eigenvalues₀_le_of_approxSVD (F : Matrix n κ ℂ) (hρ : (F * Fᴴ).IsHermitian)
    {M : ℕ} {x : Fin M → n → ℂ} {y : Fin M → κ → ℂ} (hx : OrthonormalVecs x)
    (hy : OrthonormalVecs y) (m : ℕ) :
    ∃ a : Fin M → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ 1) ∧ ∑ i, a i ≤ m ∧
      ∑ k with k.val < m, hρ.eigenvalues₀ k ≤
        (∑ i, Complex.normSq (star (x i) ⬝ᵥ (F *ᵥ y i)) * a i) +
        2 * √((∑ i, Complex.normSq (star (x i) ⬝ᵥ (F *ᵥ y i)) * a i) *
          (∑ p, ∑ l, Complex.normSq (F p l) -
            ∑ i, Complex.normSq (star (x i) ⬝ᵥ (F *ᵥ y i)))) +
        (∑ p, ∑ l, Complex.normSq (F p l) - ∑ i, Complex.normSq (star (x i) ⬝ᵥ (F *ᵥ y i))) := by
  set s : Fin M → ℂ := fun i => star (x i) ⬝ᵥ (F *ᵥ y i) with hs
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  set w : n → n → ℂ := fun j => ⇑(hρ.eigenvectorBasis j) with hw
  set S := univ.filter (fun k : Fin (Fintype.card n) => k.val < m) with hS
  set z : n → κ → ℂ := fun j => Fᴴ *ᵥ w j with hz
  set g : n → κ → ℂ := fun j => ∑ i, (star (s i) * (star (x i) ⬝ᵥ w j)) • y i with hg
  set nrm : (κ → ℂ) → ℝ := fun v => (star v ⬝ᵥ v).re with hnrm
  set a : Fin M → ℝ := fun i => ∑ k ∈ S, Complex.normSq (star (x i) ⬝ᵥ w (e k)) with ha
  set T := ∑ i, Complex.normSq (s i) * a i with hT
  set Q := ∑ p, ∑ l, Complex.normSq (F p l) - ∑ i, Complex.normSq (s i) with hQ
  have hwo : OrthonormalVecs w := orthonormalVecs_orthonormalBasis hρ.eigenvectorBasis
  have hpars : ∀ v : n → ℂ, ∑ j, Complex.normSq (star (w j) ⬝ᵥ v) = (star v ⬝ᵥ v).re :=
    sum_normSq_orthonormalBasis hρ.eigenvectorBasis
  -- the weights
  have ha0 : ∀ i, 0 ≤ a i := fun i => sum_nonneg fun k _ => Complex.normSq_nonneg _
  have ha1 : ∀ i, a i ≤ 1 := fun i => by
    have h1 : a i ≤ ∑ k, Complex.normSq (star (x i) ⬝ᵥ w (e k)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => Complex.normSq_nonneg _
    have h2 : ∑ k, Complex.normSq (star (x i) ⬝ᵥ w (e k)) = 1 := by
      rw [Equiv.sum_comp e (fun j => Complex.normSq (star (x i) ⬝ᵥ w j))]
      simp_rw [normSq_star_dotProduct_comm (x i)]
      rw [hpars, hx.self, Complex.one_re]
    linarith
  have hasum : ∑ i, a i ≤ m := by
    rw [ha, sum_comm]
    calc ∑ k ∈ S, ∑ i, Complex.normSq (star (x i) ⬝ᵥ w (e k))
        ≤ ∑ _k ∈ S, (1 : ℝ) := sum_le_sum fun k _ => by
          have h := hx.sum_normSq_le univ (w (e k))
          rwa [hwo.self, Complex.one_re] at h
      _ = S.card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          rw [hS, Fin.card_filter_val_lt]
          exact_mod_cast min_le_right _ _
  refine ⟨a, ha0, ha1, hasum, ?_⟩
  -- the eigenvalues as norms
  have hev : ∀ k, hρ.eigenvalues₀ k = nrm (z (e k)) := fun k => by
    rw [← IsHermitian.eigenvalues_equivOfCardEq hρ, hρ.eigenvalues_eq, RCLike.re_to_complex,
      re_star_dotProduct_mul_conjTranspose_mulVec]
  -- the regular part
  have hgnorm : ∀ j, nrm (g j) = ∑ i, Complex.normSq (s i) * Complex.normSq (star (x i) ⬝ᵥ w j) :=
    fun j => by
      rw [hnrm, hg]
      simp only
      rw [hy.re_star_sum_smul_dotProduct_self]
      simp_rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  -- the residual
  set R : n → ℝ := fun j => nrm (z j - g j) with hR
  have hR0 : ∀ j, 0 ≤ R j := fun j => re_star_dotProduct_self_nonneg _
  have hcross : ∑ j, (star (g j) ⬝ᵥ z j).re = ∑ i, Complex.normSq (s i) := by
    rw [← Complex.re_sum]
    have h : ∀ j, star (g j) ⬝ᵥ z j =
        ∑ i, s i * ((star (F *ᵥ y i) ⬝ᵥ w j) * (star (w j) ⬝ᵥ x i)) := fun j => by
      rw [hg]
      simp only
      rw [star_sum_smul_dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [hz]
      simp only
      rw [star_dotProduct_conjTranspose_mulVec, star_mul', star_star, star_dotProduct (w j) (x i)]
      ring
    simp_rw [h]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_dotProduct_mul_orthonormalBasis hρ.eigenvectorBasis, star_dotProduct (F *ᵥ y i) (x i),
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hznorm : ∑ j, nrm (z j) = ∑ p, ∑ l, Complex.normSq (F p l) := by
    have h : ∀ j, nrm (z j) = ∑ l, Complex.normSq (star (fun p => F p l) ⬝ᵥ w j) := fun j => by
      rw [hnrm, hz]
      simp only
      rw [re_star_dotProduct_self]
      exact sum_congr rfl fun l _ => rfl
    have h2 : ∀ l, ∑ j, Complex.normSq (star (fun p => F p l) ⬝ᵥ w j) =
        ∑ p, Complex.normSq (F p l) := fun l => by
      simp_rw [normSq_star_dotProduct_comm (fun p => F p l)]
      rw [hpars, re_star_dotProduct_self]
    simp_rw [h]
    rw [sum_comm]
    simp_rw [h2]
    exact sum_comm
  have hRsum : ∑ j, R j = Q := by
    have hRj : ∀ j, R j = nrm (z j) - 2 * (star (g j) ⬝ᵥ z j).re + nrm (g j) := fun j =>
      re_star_sub_dotProduct_sub (z j) (g j)
    rw [sum_congr rfl fun j _ => hRj j, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hcross, hznorm, hQ]
    have hg' : ∑ j, nrm (g j) = ∑ i, Complex.normSq (s i) := by
      simp_rw [hgnorm, mul_comm (Complex.normSq (s _))]
      rw [sum_comm]
      simp_rw [← sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [normSq_star_dotProduct_comm (x i)]
      rw [hpars, hx.self, Complex.one_re, one_mul]
    rw [← hg']
    ring
  -- the main estimate
  have hstep : ∀ k, hρ.eigenvalues₀ k ≤ (√(nrm (g (e k))) + √(R (e k))) ^ 2 := fun k => by
    rw [hev k]
    have h := re_star_add_dotProduct_add_le (g (e k)) (z (e k) - g (e k))
    rw [add_sub_cancel] at h
    exact h
  have hGS : ∑ k ∈ S, nrm (g (e k)) = T := by
    simp_rw [hgnorm]
    rw [sum_comm, hT]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
  have hRS : ∑ k ∈ S, R (e k) ≤ Q := by
    rw [← hRsum, ← Equiv.sum_comp e R]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hR0 _
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (Complex.normSq_nonneg _) (ha0 i)
  have hg0 : ∀ j, 0 ≤ nrm (g j) := fun j => re_star_dotProduct_self_nonneg _
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt S (fun k => √(nrm (g (e k)))) (fun k => √(R (e k)))
  simp only [Real.sq_sqrt (hg0 _), Real.sq_sqrt (hR0 _)] at hCS
  rw [hGS] at hCS
  calc ∑ k ∈ S, hρ.eigenvalues₀ k
      ≤ ∑ k ∈ S, (√(nrm (g (e k))) + √(R (e k))) ^ 2 := sum_le_sum fun k _ => hstep k
    _ = ∑ k ∈ S, nrm (g (e k)) + 2 * ∑ k ∈ S, √(nrm (g (e k))) * √(R (e k)) +
          ∑ k ∈ S, R (e k) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [add_sq, Real.sq_sqrt (hg0 _), Real.sq_sqrt (hR0 _)]
        ring
    _ ≤ T + 2 * (√T * √Q) + Q := by
        rw [hGS]
        have h1 : √(∑ k ∈ S, R (e k)) ≤ √Q := Real.sqrt_le_sqrt hRS
        have h2 : 0 ≤ √T := Real.sqrt_nonneg _
        nlinarith
    _ = T + 2 * √(T * Q) + Q := by rw [Real.sqrt_mul hT0]

end ApproxSVD

end NLQC.Math
