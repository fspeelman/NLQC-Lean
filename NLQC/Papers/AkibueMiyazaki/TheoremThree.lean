module

public import NLQC.Papers.AkibueMiyazaki.ProductCore
public import NLQC.Papers.AkibueMiyazaki.SchmidtNumber
public import NLQC.Core.Unitaries.QubitMixedUnitary
public import NLQC.Core.Channels.PureStateDistance
public import NLQC.Core.Protocols.LOSCC

@[expose] public section

/-!
# Akibue–Miyazaki, Theorem 3
-/

namespace NLQC.Papers.AkibueMiyazaki

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core
open scoped Kronecker

/-! ### Covers and LU-equivalence -/

section Cover

/-- Every `M_c` is a multiple of some `uA N_{c'} uBᵀ`. -/
def MCover {Z Z' : Type*} (N : Z' → M2) (M : Z → M2) (uA uB : M2) : Prop :=
  ∀ c, ∃ c', ∃ t : ℂ, M c = t • (uA * N c' * uBᵀ)

variable {Z Z' Z'' : Type*}

theorem MCover.trans {N : Z' → M2} {N' : Z'' → M2} {M : Z → M2} {uA uB vA vB : M2}
    (h : MCover N M uA uB) (h' : MCover N' N vA vB) : MCover N' M (uA * vA) (uB * vB) := by
  intro c
  obtain ⟨c', t, ht⟩ := h c
  obtain ⟨c'', s, hs⟩ := h' c'
  refine ⟨c'', t * s, ?_⟩
  rw [ht, hs, transpose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

theorem MCover.transpose {N : Z' → M2} {M : Z → M2} {uA uB : M2} (h : MCover N M uA uB) :
    MCover (fun c => (N c)ᵀ) (fun c => (M c)ᵀ) uB uA := by
  intro c
  obtain ⟨c', t, ht⟩ := h c
  refine ⟨c', t, ?_⟩
  show (M c)ᵀ = _
  rw [ht, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem matOf_kronecker_mulVec (uA uB : M2) (v : Fin 2 × Fin 2 → ℂ) :
    matOf ((uA ⊗ₖ uB) *ᵥ v) = uA * matOf v * uBᵀ := by
  ext i j
  simp only [matOf, of_apply, mulVec, dotProduct, Matrix.mul_apply, kroneckerMap_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matOf_injective {v w : Fin 2 × Fin 2 → ℂ} (h : matOf v = matOf w) : v = w := by
  simpa using congrArg matVec h

/-- **From a cover to LU-equivalence**: if every `M_c` of an orthonormal basis is a multiple of
some `uA N_{c'} uBᵀ` for unit vectors `N_{c'}` and local unitaries, the two bases are
LU-equivalent. -/
theorem isLUEquivalent_of_mCover {W : Type} [Fintype W] [DecidableEq W]
    {b m : W → Fin 2 × Fin 2 → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (hb : ∀ c, ∑ p, star (b c p) * b c p = 1) {uA uB : M2}
    (huA : uA ∈ unitaryGroup (Fin 2) ℂ) (huB : uB ∈ unitaryGroup (Fin 2) ℂ)
    (h : MCover (fun c => matOf (b c)) (fun c => matOf (m c)) uA uB) : IsLUEquivalent b m := by
  choose g t ht using h
  have hvec : ∀ c, m c = t c • ((uA ⊗ₖ uB) *ᵥ b (g c)) := fun c => by
    apply matOf_injective
    rw [matOf_smul, matOf_kronecker_mulVec]
    exact ht c
  have hU : IsIsometry (uA ⊗ₖ uB) :=
    (SharedMeasurement.isIsometry_of_mem_unitaryGroup huA).kronecker
      (SharedMeasurement.isIsometry_of_mem_unitaryGroup huB)
  have hnorm : ∀ c, star (t c) * t c = 1 := fun c => by
    have h1 : star (m c) ⬝ᵥ m c = 1 := by simpa [dotProduct] using hm c c
    have h2 : star (b (g c)) ⬝ᵥ b (g c) = 1 := by simpa [dotProduct] using hb (g c)
    rw [hvec c, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_isometry_mulVec hU,
      h2] at h1
    simpa [mul_comm] using h1
  have hps : ∀ c, pureState (m c) = (uA ⊗ₖ uB) * pureState (b (g c)) * (uA ⊗ₖ uB)ᴴ := by
    intro c
    rw [hvec c, pureState_smul, hnorm, one_smul, pureState_mulVec_eq]
  have hinj : Function.Injective g := by
    intro c c' hcc
    by_contra hne
    have h1 : pureState (m c) = pureState (m c') := by rw [hps, hps, hcc]
    have h2 := congrArg (fun P => P *ᵥ m c') h1
    simp only [pureState_mulVec_of_orthonormal hm, hne, ↓reduceIte] at h2
    have h3 : star (m c') ⬝ᵥ m c' = 1 := by simpa [dotProduct] using hm c' c'
    rw [← h2] at h3
    simp at h3
  exact ⟨uA, huA, uB, huB, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), hps⟩

end Cover

/-! ### Qubit vectors -/

section Qubit

/-- The vector orthogonal to `a`: `(-ā₁, ā₀)`. -/
def perpV (a : Fin 2 → ℂ) : Fin 2 → ℂ := ![-star (a 1), star (a 0)]

/-- `v` is a multiple of `w`. -/
def Par (v w : Fin 2 → ℂ) : Prop := ∃ s : ℂ, v = s • w

/-- A unit vector. -/
def IsUnit2 (a : Fin 2 → ℂ) : Prop := star (a 0) * a 0 + star (a 1) * a 1 = 1

theorem dot_two (u v : Fin 2 → ℂ) : star u ⬝ᵥ v = star (u 0) * v 0 + star (u 1) * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem star_dot_comm (u v : Fin 2 → ℂ) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  rw [dot_two, dot_two]; simp [star_add, star_mul', mul_comm]

theorem dot_perpV (a : Fin 2 → ℂ) : star a ⬝ᵥ perpV a = 0 := by
  rw [dot_two]; simp [perpV]; ring

theorem perpV_dot (a : Fin 2 → ℂ) : star (perpV a) ⬝ᵥ a = 0 := by
  rw [← star_dot_comm, dot_perpV, star_zero]

theorem isUnit2_perpV {a : Fin 2 → ℂ} (ha : IsUnit2 a) : IsUnit2 (perpV a) := by
  unfold IsUnit2 at *
  simp only [Complex.star_def] at ha
  simp [perpV]
  linear_combination ha

/-- Expansion in the basis `a, a⊥`. -/
theorem eq_expand {a : Fin 2 → ℂ} (ha : IsUnit2 a) (v : Fin 2 → ℂ) :
    v = (star a ⬝ᵥ v) • a + (star (perpV a) ⬝ᵥ v) • perpV a := by
  unfold IsUnit2 at ha
  simp only [Complex.star_def] at ha
  funext i
  rcases fin_two_cases i with rfl | rfl <;> simp [perpV]
  · linear_combination (-(v 0)) * ha
  · linear_combination (-(v 1)) * ha

theorem par_perpV_of_dot {a v : Fin 2 → ℂ} (ha : IsUnit2 a) (h : star a ⬝ᵥ v = 0) :
    Par v (perpV a) :=
  ⟨_, by conv_lhs => rw [eq_expand ha v, h, zero_smul, zero_add]⟩

theorem par_of_perpV_dot {a v : Fin 2 → ℂ} (ha : IsUnit2 a) (h : star (perpV a) ⬝ᵥ v = 0) :
    Par v a :=
  ⟨_, by conv_lhs => rw [eq_expand ha v, h, zero_smul, add_zero]⟩

/-- A nonzero vector is a multiple of a unit vector (and conversely). -/
theorem exists_unit {a : Fin 2 → ℂ} (ha : a ≠ 0) :
    ∃ b, IsUnit2 b ∧ ∃ s : ℂ, s ≠ 0 ∧ a = s • b := by
  set r : ℝ := Complex.normSq (a 0) + Complex.normSq (a 1)
  have hr : 0 < r := by
    obtain ⟨i, hi⟩ := exists_ne_zero ha
    have h0 := Complex.normSq_nonneg (a 0)
    have h1 := Complex.normSq_nonneg (a 1)
    rcases fin_two_cases i with rfl | rfl
    · have := Complex.normSq_pos.mpr hi; simp only [r]; linarith
    · have := Complex.normSq_pos.mpr hi; simp only [r]; linarith
  have hs : ((√r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  refine ⟨((√r : ℝ) : ℂ)⁻¹ • a, ?_, (√r : ℝ), hs, ?_⟩
  · unfold IsUnit2
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    have hsq : ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    have hr' : (r : ℂ) = (starRingEnd ℂ) (a 0) * a 0 + (starRingEnd ℂ) (a 1) * a 1 := by
      simp only [r, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
    have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
    rw [sq, hsq, hr']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem dot_ne_zero_of_par {v w x : Fin 2 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (hvx : Par v x)
    (hwx : Par w x) : star v ⬝ᵥ w ≠ 0 := by
  obtain ⟨s, rfl⟩ := hvx
  obtain ⟨s', rfl⟩ := hwx
  have hs : s ≠ 0 := by rintro rfl; exact hv (zero_smul _ _)
  have hs' : s' ≠ 0 := by rintro rfl; exact hw (zero_smul _ _)
  have hx : x ≠ 0 := by rintro rfl; exact hv (smul_zero _)
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  refine mul_ne_zero (star_ne_zero.mpr hs) (mul_ne_zero hs' ?_)
  intro h0
  obtain ⟨i, hi⟩ := exists_ne_zero hx
  rw [dot_two] at h0
  have h0' : Complex.normSq (x 0) + Complex.normSq (x 1) = 0 := by
    have : ((Complex.normSq (x 0) + Complex.normSq (x 1) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      exact h0
    exact_mod_cast this
  have a0 := Complex.normSq_nonneg (x 0)
  have a1 := Complex.normSq_nonneg (x 1)
  have := Complex.normSq_pos.mpr hi
  rcases fin_two_cases i with rfl | rfl <;> linarith

theorem dot_smul_left {v w : Fin 2 → ℂ} (s : ℂ) : star (s • v) ⬝ᵥ w = star s * (star v ⬝ᵥ w) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

end Qubit

/-! ### Orthonormal product bases -/

section Classification

variable {Z : Type*}

/-- The product family `{a_k ⊗ b_k}` has the shape `{ah ⊗ bh, ah⊥ ⊗ bh, ah' ⊗ bh⊥, ah'⊥ ⊗ bh⊥}`
(up to multiples, and not necessarily exhausting it). -/
def QPattern (a b : Z → Fin 2 → ℂ) : Prop :=
  ∃ ah bh ah' : Fin 2 → ℂ, IsUnit2 ah ∧ IsUnit2 bh ∧ IsUnit2 ah' ∧ ∀ k,
    (Par (b k) bh ∧ (Par (a k) ah ∨ Par (a k) (perpV ah))) ∨
      (Par (b k) (perpV bh) ∧ (Par (a k) ah' ∨ Par (a k) (perpV ah')))

variable {a b : Z → Fin 2 → ℂ}

theorem dot_eq_zero_of_smul {u v w : Fin 2 → ℂ} {s : ℂ} (hs : s ≠ 0) (hu : u = s • v)
    (h : star u ⬝ᵥ w = 0) : star v ⬝ᵥ w = 0 := by
  rw [hu, dot_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (star_ne_zero.mpr hs)

/-- Two members with parallel `b` have orthogonal `a`. -/
theorem par_group (hb : ∀ k, b k ≠ 0)
    (horth : ∀ k l, k ≠ l → star (a k) ⬝ᵥ a l = 0 ∨ star (b k) ⬝ᵥ b l = 0)
    {k₀ : Z} {ah : Fin 2 → ℂ} (hah : IsUnit2 ah) {s : ℂ} (hs : s ≠ 0) (hk₀ : a k₀ = s • ah)
    {x : Fin 2 → ℂ} (hx₀ : Par (b k₀) x) {k : Z} (hx : Par (b k) x) :
    Par (a k) ah ∨ Par (a k) (perpV ah) := by
  by_cases hk : k = k₀
  · subst hk; exact Or.inl ⟨s, hk₀⟩
  right
  apply par_perpV_of_dot hah
  rcases horth k₀ k (Ne.symm hk) with h | h
  · exact dot_eq_zero_of_smul hs hk₀ h
  · exact absurd h (dot_ne_zero_of_par (hb k₀) (hb k) hx₀ hx)

/-- If all `b_k` lie on the lines `bh`, `bh⊥`, the family has the shape `QPattern`. -/
theorem qPattern_of_lines (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (horth : ∀ k l, k ≠ l → star (a k) ⬝ᵥ a l = 0 ∨ star (b k) ⬝ᵥ b l = 0)
    {bh : Fin 2 → ℂ} (hbh : IsUnit2 bh) {k₀ : Z} (hk₀b : Par (b k₀) bh)
    (hlines : ∀ k, Par (b k) bh ∨ Par (b k) (perpV bh)) : QPattern a b := by
  obtain ⟨ah, hah, s, hs, hk₀⟩ := exists_unit (ha k₀)
  by_cases hex : ∃ k₁, Par (b k₁) (perpV bh)
  · obtain ⟨k₁, hk₁⟩ := hex
    obtain ⟨ah', hah', s', hs', hk₁'⟩ := exists_unit (ha k₁)
    refine ⟨ah, bh, ah', hah, hbh, hah', fun k => ?_⟩
    rcases hlines k with h | h
    · exact Or.inl ⟨h, par_group hb horth hah hs hk₀ hk₀b h⟩
    · exact Or.inr ⟨h, par_group hb horth hah' hs' hk₁' hk₁ h⟩
  · push Not at hex
    refine ⟨ah, bh, ah, hah, hbh, hah, fun k => ?_⟩
    rcases hlines k with h | h
    · exact Or.inl ⟨h, par_group hb horth hah hs hk₀ hk₀b h⟩
    · exact absurd h (hex k)

/-- The lines of `a` or the lines of `b` are only `x̂`, `x̂⊥` for the first member. -/
theorem lines_or (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (horth : ∀ k l, k ≠ l → star (a k) ⬝ᵥ a l = 0 ∨ star (b k) ⬝ᵥ b l = 0)
    {k₀ : Z} {ah bh : Fin 2 → ℂ} (hah : IsUnit2 ah) (hbh : IsUnit2 bh) {s s' : ℂ} (hs : s ≠ 0)
    (hs' : s' ≠ 0) (hsa : a k₀ = s • ah) (hsb : b k₀ = s' • bh) :
    (∀ k, Par (b k) bh ∨ Par (b k) (perpV bh)) ∨ ∀ k, Par (a k) ah ∨ Par (a k) (perpV ah) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨l, hl1, hl2⟩, ⟨k, hk1, hk2⟩⟩ := hcon
  have hka : star ah ⬝ᵥ a k ≠ 0 := fun h => hk2 (par_perpV_of_dot hah h)
  have hka' : star (perpV ah) ⬝ᵥ a k ≠ 0 := fun h => hk1 (par_of_perpV_dot hah h)
  have hlb : star bh ⬝ᵥ b l ≠ 0 := fun h => hl2 (par_perpV_of_dot hbh h)
  have hlb' : star (perpV bh) ⬝ᵥ b l ≠ 0 := fun h => hl1 (par_of_perpV_dot hbh h)
  have hk : k ≠ k₀ := by rintro rfl; exact hk1 ⟨s, hsa⟩
  have hl : l ≠ k₀ := by rintro rfl; exact hl1 ⟨s', hsb⟩
  have hbk : Par (b k) (perpV bh) := by
    apply par_perpV_of_dot hbh
    rcases horth k₀ k (Ne.symm hk) with h | h
    · exact absurd (dot_eq_zero_of_smul hs hsa h) hka
    · exact dot_eq_zero_of_smul hs' hsb h
  have hal : Par (a l) (perpV ah) := by
    apply par_perpV_of_dot hah
    rcases horth k₀ l (Ne.symm hl) with h | h
    · exact dot_eq_zero_of_smul hs hsa h
    · exact absurd (dot_eq_zero_of_smul hs' hsb h) hlb
  have hkl : k ≠ l := by rintro rfl; exact hl2 hbk
  rcases horth k l hkl with h | h
  · obtain ⟨t, ht⟩ := hal
    have ht0 : t ≠ 0 := by rintro rfl; exact ha l (by rw [ht, zero_smul])
    rw [ht, dotProduct_smul, smul_eq_mul, ← star_dot_comm] at h
    exact hka' (star_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht0))
  · obtain ⟨t, ht⟩ := hbk
    have ht0 : t ≠ 0 := by rintro rfl; exact hb k (by rw [ht, zero_smul])
    exact hlb' (dot_eq_zero_of_smul ht0 ht h)

/-- **Orthonormal product families of two qubits** have the shape `QPattern` in one of the two
orientations. -/
theorem qPattern_or [Nonempty Z] (ha : ∀ k, a k ≠ 0) (hb : ∀ k, b k ≠ 0)
    (horth : ∀ k l, k ≠ l → star (a k) ⬝ᵥ a l = 0 ∨ star (b k) ⬝ᵥ b l = 0) :
    QPattern a b ∨ QPattern b a := by
  obtain ⟨k₀⟩ := ‹Nonempty Z›
  obtain ⟨ah, hah, s, hs, hsa⟩ := exists_unit (ha k₀)
  obtain ⟨bh, hbh, s', hs', hsb⟩ := exists_unit (hb k₀)
  rcases lines_or ha hb horth hah hbh hs hs' hsa hsb with h | h
  · exact Or.inl (qPattern_of_lines ha hb horth hbh ⟨s', hsb⟩ h)
  · exact Or.inr (qPattern_of_lines hb ha (fun k l hkl => (horth k l hkl).symm) hah ⟨s, hsa⟩ h)

end Classification

/-! ### Product bases as covers of `qMat` -/

section ProductCover

theorem cols2_perpV_mem {a : Fin 2 → ℂ} (ha : IsUnit2 a) :
    cols2 a (perpV a) ∈ unitaryGroup (Fin 2) ℂ := by
  unfold IsUnit2 at ha
  simp only [Complex.star_def] at ha
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    simp [cols2, perpV, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination ha | ring1

theorem par_cover {uA uB : M2} {a b x y : Fin 2 → ℂ} (ha : Par a (uA *ᵥ x))
    (hb : Par b (uB *ᵥ y)) : ∃ t : ℂ, vecMulVec a b = t • (uA * vecMulVec x y * uBᵀ) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  refine ⟨s * t, ?_⟩
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  ext i j
  simp [vecMulVec_apply]
  ring

/-- **A `QPattern` family is covered by some `qMat f`** in a local frame. -/
theorem mCover_of_qPattern {Z : Type*} {a b : Z → Fin 2 → ℂ} (hQ : QPattern a b) :
    ∃ uA uB f : M2, uA ∈ unitaryGroup (Fin 2) ℂ ∧ uB ∈ unitaryGroup (Fin 2) ℂ ∧
      f ∈ unitaryGroup (Fin 2) ℂ ∧ MCover (qMat f) (fun k => vecMulVec (a k) (b k)) uA uB := by
  obtain ⟨ah, bh, ah', hah, hbh, hah', hk⟩ := hQ
  set uA := cols2 ah (perpV ah)
  set uB := cols2 bh (perpV bh)
  set C := cols2 ah' (perpV ah')
  have huA := cols2_perpV_mem hah
  have huB := cols2_perpV_mem hbh
  have hC := cols2_perpV_mem hah'
  refine ⟨uA, uB, uAᴴ * C, huA, huB, mul_mem (by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem huA) hC, fun k => ?_⟩
  have hAA : uA * uAᴴ = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp huA
  have he : ∀ i, uA *ᵥ ecol (uAᴴ * C) i = C *ᵥ std i := fun i => by
    have : ecol (uAᴴ * C) i = (uAᴴ * C) *ᵥ std i := by funext r; rw [mulVec_std_apply]; rfl
    rw [this, mulVec_mulVec, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have q00 : qMat (uAᴴ * C) (0, 0) = vecMulVec (std 0) (std 0) := rfl
  have q10 : qMat (uAᴴ * C) (1, 0) = vecMulVec (std 1) (std 0) := rfl
  have q01 : qMat (uAᴴ * C) (0, 1) = vecMulVec (ecol (uAᴴ * C) 0) (std 1) := rfl
  have q11 : qMat (uAᴴ * C) (1, 1) = vecMulVec (ecol (uAᴴ * C) 1) (std 1) := rfl
  have c0 := fun u v => (cols2_mulVec u v).1
  have c1 := fun u v => (cols2_mulVec u v).2
  rcases hk k with ⟨hb, ha | ha⟩ | ⟨hb, ha | ha⟩
  · rw [← c0 ah (perpV ah)] at ha; rw [← c0 bh (perpV bh)] at hb
    obtain ⟨t, ht⟩ := par_cover ha hb
    exact ⟨(0, 0), t, by rw [q00]; exact ht⟩
  · rw [← c1 ah (perpV ah)] at ha; rw [← c0 bh (perpV bh)] at hb
    obtain ⟨t, ht⟩ := par_cover ha hb
    exact ⟨(1, 0), t, by rw [q10]; exact ht⟩
  · rw [← c0 ah' (perpV ah'), ← he] at ha; rw [← c1 bh (perpV bh)] at hb
    obtain ⟨t, ht⟩ := par_cover ha hb
    exact ⟨(0, 1), t, by rw [q01]; exact ht⟩
  · rw [← c1 ah' (perpV ah'), ← he] at ha; rw [← c1 bh (perpV bh)] at hb
    obtain ⟨t, ht⟩ := par_cover ha hb
    exact ⟨(1, 1), t, by rw [q11]; exact ht⟩

end ProductCover

/-! ### The amplitude criterion in matrix form -/

section Criterion

/-- The matrix form of the amplitude criterion for a family `M`. -/
def Crit {Z : Type*} (M : Z → M2) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (A : X → M2) (B : Y → M2) (G : M2),
    Spans A ∧ Spans B ∧ G ≠ 0 ∧ ∀ x y, ∃ k, ∃ c : ℂ, A x * G * B y = c • M k

theorem Spans.mul_left {X : Type*} [Fintype X] {A : X → M2} (hA : Spans A) {P : M2}
    (hP : P.det ≠ 0) : Spans fun x => P * A x := by
  intro N
  obtain ⟨a, ha⟩ := hA (P⁻¹ * N)
  refine ⟨a, ?_⟩
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  calc N = P * (P⁻¹ * N) := by rw [mul_nonsing_inv_cancel_left _ _ hu]
    _ = _ := by rw [ha, Matrix.mul_sum]; simp

theorem Spans.transpose {X : Type*} [Fintype X] {A : X → M2} (hA : Spans A) :
    Spans fun x => (A x)ᵀ := by
  intro N
  obtain ⟨a, ha⟩ := hA Nᵀ
  refine ⟨a, ?_⟩
  rw [← transpose_transpose N, ha, transpose_sum]
  simp

theorem det_ne_zero_of_mem {u : M2} (hu : u ∈ unitaryGroup (Fin 2) ℂ) : u.det ≠ 0 := by
  intro h
  have := congrArg det (mem_unitaryGroup_iff.mp hu)
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

theorem Crit.transpose {Z : Type*} {M : Z → M2} (h : Crit M) : Crit fun k => (M k)ᵀ := by
  obtain ⟨X, Y, _, _, A, B, G, hA, hB, hG, hc⟩ := h
  refine ⟨Y, X, inferInstance, inferInstance, fun y => (B y)ᵀ, fun x => (A x)ᵀ, Gᵀ,
    hB.transpose, hA.transpose, fun h0 => hG (by rw [← transpose_transpose G, h0,
    transpose_zero]), fun y x => ?_⟩
  obtain ⟨k, c, hk⟩ := hc x y
  refine ⟨k, c, ?_⟩
  rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hk, transpose_smul]

/-- **The criterion in a local frame.** -/
theorem Crit.of_mCover {Z Z' : Type*} {M : Z → M2} {N : Z' → M2} {uA uB : M2} (h : Crit M)
    (hcov : MCover N M uA uB) (huA : uA ∈ unitaryGroup (Fin 2) ℂ)
    (huB : uB ∈ unitaryGroup (Fin 2) ℂ) : Crit N := by
  obtain ⟨X, Y, _, _, A, B, G, hA, hB, hG, hc⟩ := h
  have hAA : uAᴴ * uA = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp huA
  have hBB : uBᵀ * uBᴴᵀ = 1 := by
    rw [← transpose_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp huB, transpose_one]
  have hdA : uAᴴ.det ≠ 0 := by
    rw [← star_eq_conjTranspose]; exact det_ne_zero_of_mem (Unitary.star_mem huA)
  have hdB : uBᴴᵀ.det ≠ 0 := by
    rw [det_transpose, ← star_eq_conjTranspose]; exact det_ne_zero_of_mem (Unitary.star_mem huB)
  refine ⟨X, Y, inferInstance, inferInstance, fun x => uAᴴ * A x, fun y => B y * uBᴴᵀ, G,
    hA.mul_left hdA, hB.mul_right hdB, hG, fun x y => ?_⟩
  obtain ⟨k, c, hk⟩ := hc x y
  obtain ⟨k', t, ht⟩ := hcov k
  refine ⟨k', c * t, ?_⟩
  have : uAᴴ * A x * G * (B y * uBᴴᵀ) = uAᴴ * (A x * G * B y) * uBᴴᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, hk, ht, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [hBB, Matrix.mul_one, ← Matrix.mul_assoc, hAA, Matrix.one_mul]

/-- The product-basis core in the form used below. -/
theorem isMono_or_isFlat_of_crit {f : M2} (hf : f ∈ unitaryGroup (Fin 2) ℂ) (h : Crit (qMat f)) :
    IsMono f ∨ IsFlat f := by
  obtain ⟨X, Y, _, _, A, B, G, hA, hB, hG, hc⟩ := h
  exact isMono_or_isFlat_of_criterion hf hA hB hG fun x y => hc x y

end Criterion

/-! ### Monomial and flat `f` -/

section MonoFlat

theorem matOf_base_zero (i j : Fin 2) :
    matOf (theoremThreeBases 0 (i, j)) = vecMulVec (std i) (std j) := by
  ext r t
  simp only [theoremThreeBases, matOf, of_apply, stdVec, vecMulVec_apply, std, Prod.mk.injEq]
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp_all

theorem smul_vecMulVec' (s : ℂ) (x y : Fin 2 → ℂ) :
    vecMulVec (s • x) y = s • vecMulVec x y := by
  ext i j; simp [vecMulVec_apply, mul_assoc]

theorem ecol_of_isMono {f : M2} (hf : IsMono f) (i : Fin 2) :
    ∃ i', ∃ s : ℂ, ecol f i = s • std i' := by
  rcases hf with ⟨h10, h01⟩ | ⟨h00, h11⟩ <;> rcases fin_two_cases i with rfl | rfl
  · exact ⟨0, f 0 0, by funext r; rcases fin_two_cases r with rfl | rfl <;> simp [ecol, std, h10]⟩
  · exact ⟨1, f 1 1, by funext r; rcases fin_two_cases r with rfl | rfl <;> simp [ecol, std, h01]⟩
  · exact ⟨1, f 1 0, by funext r; rcases fin_two_cases r with rfl | rfl <;> simp [ecol, std, h00]⟩
  · exact ⟨0, f 0 1, by funext r; rcases fin_two_cases r with rfl | rfl <;> simp [ecol, std, h11]⟩

/-- A monomial `f` makes `qMat f` the computational basis up to multiples. -/
theorem mCover_of_isMono {f : M2} (hf : IsMono f) :
    MCover (fun c => matOf (theoremThreeBases 0 c)) (qMat f) 1 1 := by
  rintro ⟨i, j⟩
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one]
  rcases fin_two_cases j with rfl | rfl
  · exact ⟨(i, 0), 1, by rw [one_smul, matOf_base_zero]; rfl⟩
  · obtain ⟨i', s, hs⟩ := ecol_of_isMono hf i
    refine ⟨(i', 1), s, ?_⟩
    rw [matOf_base_zero, ← smul_vecMulVec', ← hs]
    rfl

theorem sqrt_two_facts : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 ∧ ((√2 : ℝ) : ℂ) ≠ 0 := by
  refine ⟨?_, by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'⟩
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
  norm_num

theorem matOf_base_three (c : Fin 2 × Fin 2) :
    matOf (theoremThreeBases 3 c) = of fun i j => bb84M (j, i) c := rfl

/-- The swapped BB84 basis `{|00⟩, |10⟩, |+1⟩, |−1⟩}` as matrices. -/
theorem matOf_base_three_eq :
    matOf (theoremThreeBases 3 (0, 0)) = vecMulVec (std 0) (std 0) ∧
    matOf (theoremThreeBases 3 (0, 1)) = vecMulVec (std 1) (std 0) ∧
    matOf (theoremThreeBases 3 (1, 0)) =
      vecMulVec ![((√2 : ℝ) : ℂ)⁻¹, ((√2 : ℝ) : ℂ)⁻¹] (std 1) ∧
    matOf (theoremThreeBases 3 (1, 1)) =
      vecMulVec ![((√2 : ℝ) : ℂ)⁻¹, -((√2 : ℝ) : ℂ)⁻¹] (std 1) := by
  have c00 := fun p => (bb84_columns p).1
  have c01 := fun p => (bb84_columns p).2.1
  have c10 := fun p => (bb84_columns p).2.2.1
  have c11 := fun p => (bb84_columns p).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext r t <;>
    rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
    simp [matOf_base_three, c00, c01, c10, c11, vecMulVec_apply, std]

/-- A flat unitary `f` makes `qMat f` the BB84 basis `{|00⟩, |10⟩, |+1⟩, |−1⟩}` in a frame
`diag(1, ω)`. -/
theorem mCover_of_isFlat {f : M2} (hU : f ∈ unitaryGroup (Fin 2) ℂ) (hf : IsFlat f) :
    ∃ D : M2, D ∈ unitaryGroup (Fin 2) ℂ ∧
      MCover (fun c => matOf (theoremThreeBases 3 c)) (qMat f) D 1 := by
  have hn : ∀ i j, star (f i j) * f i j = 1 / 2 := fun i j => by
    have := Complex.normSq_eq_conj_mul_self (z := f i j)
    rw [hf i j] at this
    rw [Complex.star_def, ← this]
    push_cast; ring
  obtain ⟨-, -, h01, -, -⟩ := unitary_entries hU
  set x := f 0 0
  set y := f 0 1
  set z := f 1 0
  set w := f 1 1
  have hx := hn 0 0
  have hz := hn 1 0
  set ω := 2 * z * star x
  have hω : star ω * ω = 1 := by
    simp only [ω, star_mul', star_star, star_ofNat]
    linear_combination (4 * star x * x) * hz + 2 * hx
  have hω' : (starRingEnd ℂ) ω * ω = 1 := hω
  have hx' : (starRingEnd ℂ) x * x = 1 / 2 := hx
  have hz' : (starRingEnd ℂ) z * z = 1 / 2 := hz
  have h01' : (starRingEnd ℂ) x * y + (starRingEnd ℂ) z * w = 0 := h01
  set D : M2 := !![1, 0; 0, ω]
  have hD : D ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, hω']
  obtain ⟨hq, hq0⟩ := sqrt_two_facts
  obtain ⟨n00, n01, n10, n11⟩ := matOf_base_three_eq
  refine ⟨D, hD, ?_⟩
  rintro ⟨i, j⟩
  simp only [transpose_one, Matrix.mul_one]
  rcases fin_two_cases j with rfl | rfl <;> rcases fin_two_cases i with rfl | rfl
  · refine ⟨(0, 0), 1, ?_⟩
    rw [n00, mul_vecMulVec]
    ext r t
    rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
      simp [qMat_apply, std, D, vecMulVec_apply]
  · refine ⟨(0, 1), star ω, ?_⟩
    rw [n01, mul_vecMulVec]
    ext r t
    rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
      simp [qMat_apply, std, D, vecMulVec_apply, hω']
  · refine ⟨(1, 0), ((√2 : ℝ) : ℂ) * x, ?_⟩
    rw [n10, mul_vecMulVec]
    ext r t
    rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
      simp [qMat_apply, std, D, vecMulVec_apply, x, z, ω] <;>
      first | (field_simp; done) | (field_simp; linear_combination (-(2 * z)) * hx')
  · refine ⟨(1, 1), ((√2 : ℝ) : ℂ) * y, ?_⟩
    rw [n11, mul_vecMulVec]
    ext r t
    rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
      simp [qMat_apply, std, D, vecMulVec_apply, y, ω] <;>
      first | (field_simp; done) | (field_simp; linear_combination (2 * z) * h01' - 2 * w * hz')

end MonoFlat

/-! ### The product case -/

section ProductCase

/-- `M` is covered by the basis `t` of Theorem 3 in a local unitary frame. -/
def Good {Z : Type*} (t : Fin 4) (M : Z → M2) : Prop :=
  ∃ uA uB : M2, uA ∈ unitaryGroup (Fin 2) ℂ ∧ uB ∈ unitaryGroup (Fin 2) ℂ ∧
    MCover (fun c => matOf (theoremThreeBases t c)) M uA uB

variable {Z : Type*}

theorem good_of_qPattern {a b : Z → Fin 2 → ℂ} (hQ : QPattern a b)
    (h : Crit fun k => vecMulVec (a k) (b k)) :
    Good 0 (fun k => vecMulVec (a k) (b k)) ∨ Good 3 (fun k => vecMulVec (a k) (b k)) := by
  obtain ⟨uA, uB, f, huA, huB, hf, hcov⟩ := mCover_of_qPattern hQ
  rcases isMono_or_isFlat_of_crit hf (h.of_mCover hcov huA huB) with hm | hm
  · left
    refine ⟨uA * 1, uB * 1, by simpa using huA, by simpa using huB, ?_⟩
    exact hcov.trans (mCover_of_isMono hm)
  · right
    obtain ⟨D, hD, hcD⟩ := mCover_of_isFlat hf hm
    exact ⟨uA * D, uB * 1, mul_mem huA hD, by simpa using huB, hcov.trans hcD⟩

theorem matOf_base_zero_transpose (c : Fin 2 × Fin 2) :
    (matOf (theoremThreeBases 0 c))ᵀ = matOf (theoremThreeBases 0 (c.2, c.1)) := by
  obtain ⟨i, j⟩ := c
  rw [matOf_base_zero, matOf_base_zero]
  ext r t
  simp [vecMulVec_apply, mul_comm]

theorem Good.of_transpose_zero {M : Z → M2} (h : Good 0 fun k => (M k)ᵀ) : Good 0 M := by
  obtain ⟨uA, uB, huA, huB, hc⟩ := h
  have h1 := hc.transpose
  simp only [transpose_transpose] at h1
  refine ⟨uB * 1, uA * 1, by simpa using huB, by simpa using huA, h1.trans fun c => ?_⟩
  refine ⟨(c.2, c.1), 1, ?_⟩
  show (matOf _)ᵀ = _
  rw [matOf_base_zero_transpose]; simp

theorem Good.of_transpose_three {M : Z → M2} (h : Good 3 fun k => (M k)ᵀ) : Good 2 M := by
  obtain ⟨uA, uB, huA, huB, hc⟩ := h
  have h1 := hc.transpose
  simp only [transpose_transpose] at h1
  exact ⟨uB, uA, huB, huA, h1⟩

theorem hsInner_vecMulVec (a b a' b' : Fin 2 → ℂ) :
    hsInner (vecMulVec a b) (vecMulVec a' b') = (star a ⬝ᵥ a') * (star b ⬝ᵥ b') := by
  simp only [hsInner, vecMulVec_apply, Fintype.sum_prod_type, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, star_mul']
  ring

/-- **The product case of Theorem 3**: an orthonormal family of rank-one `2 × 2` matrices
satisfying the criterion is covered by the computational basis or one of the BB84 bases. -/
theorem good_of_product [Nonempty Z] {M : Z → M2} (hcrit : Crit M)
    (hdet : ∀ k, (M k).det = 0) (hne : ∀ k, M k ≠ 0)
    (horth : ∀ k l, k ≠ l → hsInner (M k) (M l) = 0) : ∃ t, Good t M := by
  choose a b ha hb hab using fun k => exists_vecMulVec_of_det_eq_zero (hne k) (hdet k)
  have hM : M = fun k => vecMulVec (a k) (b k) := funext hab
  have horth' : ∀ k l, k ≠ l → star (a k) ⬝ᵥ a l = 0 ∨ star (b k) ⬝ᵥ b l = 0 := by
    intro k l hkl
    have := horth k l hkl
    rw [hab, hab, hsInner_vecMulVec] at this
    exact mul_eq_zero.mp this
  rcases qPattern_or ha hb horth' with hQ | hQ
  · rw [hM] at hcrit ⊢
    rcases good_of_qPattern hQ hcrit with h | h
    · exact ⟨0, h⟩
    · exact ⟨3, h⟩
  · have hT : (fun k => (M k)ᵀ) = fun k => vecMulVec (b k) (a k) := by
      funext k; rw [hab]; ext i j; simp [vecMulVec_apply, mul_comm]
    have hcrit' := hcrit.transpose
    rw [hT] at hcrit'
    rcases good_of_qPattern hQ hcrit' with h | h
    · rw [← hT] at h; exact ⟨0, h.of_transpose_zero⟩
    · rw [← hT] at h; exact ⟨2, h.of_transpose_three⟩

end ProductCase

/-! ### The maximally entangled case -/

section Entangled

theorem invSqrtCard_fin_two : ((invSqrtCard (Fin 2) : ℝ) : ℂ) = invSqrtTwo := by
  simp [invSqrtCard, invSqrtTwo]

/-- The magic basis vectors are Bell vectors up to phases: `Φ⁺, iΦ⁻, iΨ⁺, Ψ⁻`. -/
theorem magic_col_eq (j : Fin 4) :
    ∃ s, ∃ t : ℂ, star t * t = 1 ∧ magic *ᵥ Pi.single j 1 = t • bellBasisVec s := by
  fin_cases j
  · refine ⟨(0, 0), 1, by simp, ?_⟩
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [magic, bellBasisVec, matVec, errorBasisMat, pauliBasis, pauliW, invSqrtCard_fin_two,
        mulVec, dotProduct, Pi.single_apply]
  · refine ⟨(0, 1), Complex.I, by simp, ?_⟩
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [magic, bellBasisVec, matVec, errorBasisMat, pauliBasis, pauliW, invSqrtCard_fin_two,
        mulVec, dotProduct, Pi.single_apply]
  · refine ⟨(1, 0), Complex.I, by simp, ?_⟩
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [magic, bellBasisVec, matVec, errorBasisMat, pauliBasis, pauliW, invSqrtCard_fin_two,
        mulVec, dotProduct, Pi.single_apply]
  · refine ⟨(1, 1), -1, by simp, ?_⟩
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [magic, bellBasisVec, matVec, errorBasisMat, pauliBasis, pauliW, invSqrtCard_fin_two,
        mulVec, dotProduct, Pi.single_apply]

/-- **The maximally entangled case of Theorem 3**: an orthonormal basis of maximally entangled
two-qubit vectors (`M_k M_k† = I/2`) is LU-equivalent to the Bell basis. In the magic basis the
vectors are real up to phases (`exists_phase_magic_real`), so they form a real orthogonal
matrix, which is local (`magicLocal_of_orth`) after fixing its determinant by a sign. -/
theorem good_one_of_maxEnt {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (hmax : ∀ k, matOf (m k) * (matOf (m k))ᴴ = (2 : ℂ)⁻¹ • 1) :
    Good 1 fun k => matOf (m k) := by
  obtain ⟨hq, hq0⟩ := sqrt_two_facts
  set q : ℂ := ((√2 : ℝ) : ℂ)
  have hqs : star q = q := by simp [q]
  have hU : ∀ k, q • matOf (m k) ∈ unitaryGroup (Fin 2) ℂ := fun k => by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, hmax, smul_smul, smul_smul, hqs, hq]
    norm_num
  choose z hz u hu using fun k => exists_phase_magic_real (hU k)
  set v : Fin 2 × Fin 2 → Fin 4 → ℂ := fun k j => (u k j : ℂ)
  have hmag : IsIsometry magic := magic_conjTranspose_mul_self
  have hvec : ∀ k, m k = (z k / q) • (magic *ᵥ v k) := by
    intro k
    have h1 : magic *ᵥ (magicᴴ *ᵥ (q • m k)) = q • m k := by
      rw [mulVec_mulVec, magic_mul_conjTranspose_self, one_mulVec]
    have h2 : q • m k = matVec (q • matOf (m k)) := rfl
    rw [h2, hu k, h2.symm] at h1
    have h3 : (fun j => z k * (u k j : ℂ)) = z k • v k := rfl
    rw [h3, mulVec_smul] at h1
    rw [div_eq_inv_mul, ← smul_smul, h1, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have hdot : ∀ k l, ∑ j, u k j * u l j = if k = l then 2 else 0 := by
    intro k l
    have h : star (m k) ⬝ᵥ m l = if k = l then 1 else 0 := by simpa [dotProduct] using hm k l
    rw [hvec k, hvec l, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_isometry_mulVec hmag] at h
    have hS : star (v k) ⬝ᵥ v l = ((∑ j, u k j * u l j : ℝ) : ℂ) := by
      simp [v, dotProduct]
    rw [hS] at h
    have hzz : star (z k / q) * (z k / q) = 1 / 2 := by
      rw [star_div₀, hqs, div_mul_div_comm, hz k, hq]
    split_ifs at h ⊢ with hkl
    · subst hkl
      rw [← mul_assoc, hzz] at h
      have : ((∑ j, u k j * u k j : ℝ) : ℂ) = 2 := by linear_combination 2 * h
      exact_mod_cast this
    · have hne : star (z k / q) * (z l / q) ≠ 0 := by
        refine mul_ne_zero (star_ne_zero.mpr (div_ne_zero ?_ hq0)) (div_ne_zero ?_ hq0) <;>
        · intro h0; have := hz (by assumption); simp_all
      have h' : star (z k / q) * (z l / q) * ((∑ j, u k j * u l j : ℝ) : ℂ) = 0 := by
        rw [mul_assoc]; exact h
      exact_mod_cast (mul_eq_zero.mp h').resolve_left hne
  obtain ⟨e⟩ : Nonempty (Fin 4 ≃ Fin 2 × Fin 2) := ⟨Fintype.equivOfCardEq (by simp)⟩
  set r : ℝ := √2
  have hr : r * r = 2 := Real.mul_self_sqrt zero_le_two
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  set R0 : Matrix (Fin 4) (Fin 4) ℝ := of fun i j => u (e j) i / r
  have hR0 : R0ᵀ * R0 = 1 := by
    ext j j'
    simp only [R0, Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply]
    have h1 : ∑ i, u (e j) i / r * (u (e j') i / r) = (∑ i, u (e j) i * u (e j') i) / (r * r) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hdot, hr]
    simp only [e.injective.eq_iff]
    split_ifs <;> norm_num
  set d := R0.det
  have hd : d * d = 1 := by
    have := congrArg det hR0
    rwa [det_mul, det_transpose, det_one] at this
  set σ : Fin 4 → ℝ := fun j => if j = 0 then d else 1
  have hσ : ∀ j, σ j * σ j = 1 := fun j => by
    simp only [σ]; split_ifs
    · exact hd
    · norm_num
  set R := R0 * diagonal σ
  have hR : Rᵀ * R = 1 := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc R0ᵀ, hR0,
      Matrix.one_mul, diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hσ]
  have hRd : R.det = 1 := by
    rw [det_mul, det_diagonal, Fin.prod_univ_four]
    simp only [σ]
    simpa using hd
  obtain ⟨A, B, hA, hB, hAB⟩ := magicLocal_of_orth hR hRd
  refine ⟨A, B, hA, hB, fun k => ?_⟩
  set j := e.symm k
  obtain ⟨s, t, -, hcol⟩ := magic_col_eq j
  have hRcol : R.map (↑) *ᵥ Pi.single j 1 = ((σ j : ℂ) / q) • v k := by
    funext i
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_apply, Pi.smul_apply, smul_eq_mul, v]
    simp only [R, R0, Matrix.mul_diagonal, of_apply, j, e.apply_symm_apply, q, r]
    push_cast
    field_simp
  have hkey : (A ⊗ₖ B) * magic = magic * R.map (↑) := by
    rw [← hAB, Matrix.mul_assoc, magic_conjTranspose_mul_self, Matrix.mul_one]
  have hσq : (σ j : ℂ) * q * ((σ j : ℂ) / q) = 1 := by
    rw [mul_div_assoc', mul_right_comm, mul_div_assoc, div_self hq0, mul_one]
    exact_mod_cast hσ j
  have h1 : magic *ᵥ v k = ((σ j : ℂ) * q) • ((A ⊗ₖ B) *ᵥ (magic *ᵥ Pi.single j 1)) := by
    rw [mulVec_mulVec, hkey, ← mulVec_mulVec, hRcol, mulVec_smul, smul_smul, hσq, one_smul]
  have hm' : m k = (z k * σ j * t) • ((A ⊗ₖ B) *ᵥ bellBasisVec s) := by
    rw [hvec k, h1, hcol, mulVec_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨s, z k * σ j * t, ?_⟩
  show matOf (m k) = _
  rw [hm', matOf_smul, matOf_kronecker_mulVec]
  rfl

end Entangled

/-! ### Theorem 3 -/

section Main

/-- The bases of Theorem 3 consist of unit vectors. -/
theorem theoremThreeBases_unit (t : Fin 4) (c : Fin 2 × Fin 2) :
    ∑ p, star (theoremThreeBases t c p) * theoremThreeBases t c p = 1 := by
  have c00 := fun p => (bb84_columns p).1
  have c01 := fun p => (bb84_columns p).2.1
  have c10 := fun p => (bb84_columns p).2.2.1
  have c11 := fun p => (bb84_columns p).2.2.2
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, sqrt_two_facts.1]
  fin_cases t
  · show ∑ p, star (stdVec c p) * stdVec c p = 1
    simpa using orthonormal_stdVec c c
  · show ∑ p, star (bellBasisVec c p) * bellBasisVec c p = 1
    have := orthonormal_errorBasisMat pauliBasis c c
    simp only [↓reduceIte] at this
    exact this
  · fin_cases c <;>
      norm_num [theoremThreeBases, Fintype.sum_prod_type, Fin.sum_univ_two, c00, c01, c10, c11, h2]
  · fin_cases c <;>
      norm_num [theoremThreeBases, Fintype.sum_prod_type, Fin.sum_univ_two, c00, c01, c10, c11, h2]

/-- [AM] Lemma 4 in matrix form: `α_x γ̄ β_yᵀ ∝ M_{f(x, y)}`. -/
theorem crit_of_amplitude {γ : Fin 2 × Fin 2 → ℂ} (hγ : IsUnitVector γ)
    {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ} (h : AmplitudeCriterion γ m) :
    Crit fun k => matOf (m k) := by
  obtain ⟨X, Y, _, _, α, β, f, hα, hβ, hc⟩ := h
  refine ⟨X, Y, inferInstance, inferInstance, fun x => matOf (α x), fun y => (matOf (β y))ᵀ,
    resMat γ, fun N => ⟨_, span_matOf hα N⟩, fun N => ⟨_, span_matOf_transpose hβ N⟩, ?_,
    fun x y => ?_⟩
  · intro h0
    have hz : ∀ p, γ p = 0 := fun p => by
      have := congrFun (congrFun h0 p.1) p.2
      simpa [resMat] using this
    unfold IsUnitVector at hγ
    simp [hz] at hγ
  · obtain ⟨c, hc⟩ := hc x y
    exact ⟨f x y, c, by rw [← matOf_localAmplitude, hc, matOf_smul]⟩

/-- **Theorem 3, "only if"** (`thm:2Qlocalizable`): a two-qubit orthonormal basis that is
localizable with Schmidt number at most two is LU-equivalent to the computational, the Bell,
or one of the two BB84 bases. -/
theorem twoQubit_luEquivalent_of_localizable {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (h : IsLocalizableWithSchmidtNumber (fun k => pureState (m k)) 2) :
    ∃ t, IsLUEquivalent (theoremThreeBases t) m := by
  obtain ⟨γ, hγ, hloc⟩ := (twoQubit_schmidtNumber_iff hm).mp h
  have hcrit := crit_of_amplitude hγ (((localizable_tfae hγ hm).out 1 3).mp hloc)
  have hgood : ∃ t, Good t fun k => matOf (m k) := by
    by_cases hent : ∃ k, (matOf (m k)).det ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hent
      refine ⟨1, good_one_of_maxEnt hm fun k => ?_⟩
      have := maxEntangled_of_localizable (M := fun k => matOf (m k)) hm rfl hk₀ hγ hloc k
      simpa using this
    · push Not at hent
      exact good_of_product hcrit hent
        (fun k => hsInner_self_ne_zero (by
          have := hm k k; simp only [↓reduceIte] at this; exact this))
        (fun k l hkl => by have := hm k l; simp only [hkl, ↓reduceIte] at this; exact this)
  obtain ⟨t, uA, uB, huA, huB, hc⟩ := hgood
  exact ⟨t, isLUEquivalent_of_mCover hm (theoremThreeBases_unit t) huA huB hc⟩

/-- **Theorem 3** (`thm:2Qlocalizable`): a two-qubit orthonormal basis is localizable with
Schmidt number at most two iff it is LU-equivalent to the computational, the Bell, or one of the
two BB84 bases. -/
theorem theoremThree {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) :
    IsLocalizableWithSchmidtNumber (fun k => pureState (m k)) 2 ↔
      ∃ t, IsLUEquivalent (theoremThreeBases t) m := by
  refine ⟨twoQubit_luEquivalent_of_localizable hm, fun h => ?_⟩
  obtain ⟨ρA, ρB, _, _, _, _, γ, hγ, hr, hE⟩ := twoQubit_localizable_of_luEquivalent h
  exact hE.stochastic.isLocalizableWithSchmidtNumber hγ hr

/-- **Theorem 3 for pure resources**: Schmidt rank at most two. -/
theorem theoremThree_schmidtRank {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) :
    IsLocalizableWithSchmidtRank (fun k => pureState (m k)) 2 ↔
      ∃ t, IsLUEquivalent (theoremThreeBases t) m := by
  refine ⟨fun h => ?_, twoQubit_localizable_of_luEquivalent⟩
  obtain ⟨ρA, ρB, _, _, _, _, γ, hγ, hr, hE⟩ := h
  exact twoQubit_luEquivalent_of_localizable hm
    (hE.stochastic.isLocalizableWithSchmidtNumber hγ hr)

end Main

end NLQC.Papers.AkibueMiyazaki
