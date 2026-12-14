module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Akibue–Miyazaki, Theorem 3: the product-basis core
-/

namespace NLQC.Papers.AkibueMiyazaki

open Matrix

/-- `2 × 2` complex matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- The standard basis vector `|i⟩`. -/
def std (i : Fin 2) : Fin 2 → ℂ := Pi.single i 1

/-- The column `i` of `e`. -/
def ecol (e : M2) (i : Fin 2) : Fin 2 → ℂ := fun r => e r i

/-- The product basis `{|00⟩, |10⟩, |e₀1⟩, |e₁1⟩}` as matrices `a bᵀ`. -/
def qMat (e : M2) (k : Fin 2 × Fin 2) : M2 :=
  if k.2 = 0 then vecMulVec (std k.1) (std 0) else vecMulVec (ecol e k.1) (std 1)

/-- `N` is a multiple of a basis matrix. -/
def InQ (e N : M2) : Prop := ∃ k, ∃ c : ℂ, N = c • qMat e k

/-- A family of matrices spanning `M₂(ℂ)`. -/
def Spans {X : Type*} [Fintype X] (A : X → M2) : Prop :=
  ∀ N : M2, ∃ a : X → ℂ, N = ∑ x, a x • A x

/-- A family of vectors spanning `ℂ²`. -/
def VSpans {Y : Type*} [Fintype Y] (r : Y → Fin 2 → ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, ∃ a : Y → ℂ, v = ∑ y, a y • r y

/-- Diagonal or anti-diagonal. -/
def IsMono (N : M2) : Prop := (N 1 0 = 0 ∧ N 0 1 = 0) ∨ (N 0 0 = 0 ∧ N 1 1 = 0)

/-- All entries of modulus `1/√2`. -/
def IsFlat (e : M2) : Prop := ∀ i j, Complex.normSq (e i j) = 1 / 2

section Shape

theorem qMat_apply (e : M2) (i j : Fin 2) (m n : Fin 2) :
    qMat e (i, j) m n = if j = 0 then std i m * std 0 n else e m i * std 1 n := by
  unfold qMat; split_ifs <;> rfl

theorem exists_ne_zero {p : Fin 2 → ℂ} (hp : p ≠ 0) : ∃ m, p m ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (funext h)

theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

/-- If `p rᵀ` is a multiple of a basis matrix with `r₀ ≠ 0`, then `r₁ = 0` and `p ∥ |i⟩`. -/
theorem shape_zero {e : M2} {p r : Fin 2 → ℂ} (hp : p ≠ 0) (h : InQ e (vecMulVec p r))
    (hr : r 0 ≠ 0) : r 1 = 0 ∧ ∃ i, ∃ t : ℂ, p = t • std i := by
  obtain ⟨⟨i, j⟩, c, hc⟩ := h
  have he : ∀ m n, p m * r n = c * qMat e (i, j) m n := fun m n => by
    have := congrFun (congrFun hc m) n
    simpa [vecMulVec_apply] using this
  obtain ⟨m₀, hm₀⟩ := exists_ne_zero hp
  rcases fin_two_cases j with rfl | rfl
  · refine ⟨?_, i, c / r 0, ?_⟩
    · have := he m₀ 1
      simp [qMat_apply, std] at this
      exact this.resolve_left hm₀
    · funext m
      have := he m 0
      simp [qMat_apply, std] at this
      simp only [Pi.smul_apply, smul_eq_mul, std]
      field_simp
      rw [this]
  · exfalso
    have := he m₀ 0
    simp [qMat_apply, std] at this
    exact this.elim hm₀ hr

/-- If `p rᵀ` is a multiple of a basis matrix with `r₁ ≠ 0`, then `r₀ = 0` and `p ∥ eᵢ`. -/
theorem shape_one {e : M2} {p r : Fin 2 → ℂ} (hp : p ≠ 0) (h : InQ e (vecMulVec p r))
    (hr : r 1 ≠ 0) : r 0 = 0 ∧ ∃ i, ∃ t : ℂ, p = t • ecol e i := by
  obtain ⟨⟨i, j⟩, c, hc⟩ := h
  have he : ∀ m n, p m * r n = c * qMat e (i, j) m n := fun m n => by
    have := congrFun (congrFun hc m) n
    simpa [vecMulVec_apply] using this
  obtain ⟨m₀, hm₀⟩ := exists_ne_zero hp
  rcases fin_two_cases j with rfl | rfl
  · exfalso
    have := he m₀ 1
    simp [qMat_apply, std] at this
    exact this.elim hm₀ hr
  · refine ⟨?_, i, c / r 1, ?_⟩
    · have := he m₀ 0
      simp [qMat_apply, std] at this
      exact this.resolve_left hm₀
    · funext m
      have := he m 1
      simp [qMat_apply, std] at this
      simp only [Pi.smul_apply, smul_eq_mul, ecol]
      field_simp
      rw [this]

end Shape

section Unitary

variable {e : M2}

theorem unitary_entries (hU : e ∈ unitaryGroup (Fin 2) ℂ) :
    star (e 0 0) * e 0 0 + star (e 1 0) * e 1 0 = 1 ∧
      star (e 0 1) * e 0 1 + star (e 1 1) * e 1 1 = 1 ∧
      star (e 0 0) * e 0 1 + star (e 1 0) * e 1 1 = 0 ∧
      e 0 0 * star (e 0 0) + e 0 1 * star (e 0 1) = 1 ∧
      e 1 0 * star (e 1 0) + e 1 1 * star (e 1 1) = 1 := by
  have h1 := mem_unitaryGroup_iff'.mp hU
  have h2 := mem_unitaryGroup_iff.mp hU
  rw [star_eq_conjTranspose] at h1 h2
  have a := congrFun (congrFun h1 0) 0
  have b := congrFun (congrFun h1 1) 1
  have c := congrFun (congrFun h1 0) 1
  have d := congrFun (congrFun h2 0) 0
  have f := congrFun (congrFun h2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.one_apply] at a b c d f
  simp at a b c d f
  exact ⟨a, b, c, d, f⟩

theorem ne_zero_of_star_mul_add {x y : ℂ} (h : star x * x + star y * y = 1) (hy : y = 0) :
    x ≠ 0 := by
  rintro rfl; subst hy; simp at h

/-- A unitary `2 × 2` matrix with a zero entry is diagonal or anti-diagonal. -/
theorem isMono_of_zero (hU : e ∈ unitaryGroup (Fin 2) ℂ) {r i : Fin 2} (h : e r i = 0) :
    IsMono e := by
  obtain ⟨h00, h11, h01, -, -⟩ := unitary_entries hU
  rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases i with rfl | rfl
  · -- `e₀₀ = 0`
    have hx : e 1 0 ≠ 0 := by
      intro h'; rw [h, h'] at h00; simp at h00
    refine Or.inr ⟨h, ?_⟩
    rw [h, star_zero, zero_mul, zero_add] at h01
    exact (mul_eq_zero.mp h01).resolve_left (star_ne_zero.mpr hx)
  · -- `e₀₁ = 0`
    have hx : e 1 1 ≠ 0 := by
      intro h'; rw [h, h'] at h11; simp at h11
    refine Or.inl ⟨?_, h⟩
    rw [h, mul_zero, zero_add] at h01
    exact star_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right hx)
  · -- `e₁₀ = 0`
    have hx : e 0 0 ≠ 0 := by
      intro h'; rw [h, h'] at h00; simp at h00
    refine Or.inl ⟨h, ?_⟩
    rw [h, star_zero, zero_mul, add_zero] at h01
    exact (mul_eq_zero.mp h01).resolve_left (star_ne_zero.mpr hx)
  · -- `e₁₁ = 0`
    have hx : e 0 1 ≠ 0 := by
      intro h'; rw [h, h'] at h11; simp at h11
    refine Or.inr ⟨?_, h⟩
    rw [h, mul_zero, add_zero] at h01
    exact star_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right hx)

end Unitary

section Rows

theorem exists_component_ne_zero {Y : Type*} [Fintype Y] {r : Y → Fin 2 → ℂ} (hr : VSpans r)
    (m : Fin 2) : ∃ y, r y m ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hr (std m)
  have := congrFun ha m
  simp [std, Finset.sum_apply, h] at this

/-- **Lemma R**: a fixed column `p ≠ 0` against rows spanning `ℂ²` forces a column of `e` to be
parallel to `|0⟩` or `|1⟩`. -/
theorem isMono_of_rows {e : M2} (hU : e ∈ unitaryGroup (Fin 2) ℂ) {p : Fin 2 → ℂ} (hp : p ≠ 0)
    {Y : Type*} [Fintype Y] {r : Y → Fin 2 → ℂ} (hr : VSpans r)
    (h : ∀ y, InQ e (vecMulVec p (r y))) : IsMono e := by
  obtain ⟨y₁, hy₁⟩ := exists_component_ne_zero hr 1
  obtain ⟨y₀, hy₀⟩ := exists_component_ne_zero hr 0
  obtain ⟨-, i₁, t₁, ht₁⟩ := shape_one hp (h y₁) hy₁
  obtain ⟨-, i₀, t₀, ht₀⟩ := shape_zero hp (h y₀) hy₀
  have ht₁0 : t₁ ≠ 0 := by rintro rfl; exact hp (by rw [ht₁, zero_smul])
  set m : Fin 2 := if i₀ = 0 then 1 else 0
  have hm : std i₀ m = 0 := by
    simp only [m, std]; rcases fin_two_cases i₀ with rfl | rfl <;> simp
  have := congrFun (ht₁.symm.trans ht₀) m
  simp only [Pi.smul_apply, smul_eq_mul, hm, mul_zero, ecol] at this
  exact isMono_of_zero hU ((mul_eq_zero.mp this).resolve_left ht₁0)

end Rows

section Mono

theorem normSq_eq_half {z : ℂ} (h : star z * z = 1 / 2) : Complex.normSq z = 1 / 2 := by
  have e := Complex.normSq_eq_conj_mul_self (z := z)
  rw [← Complex.star_def, h] at e
  have := congrArg Complex.re e
  simpa using this

/-- **The final step of case three**: if every matrix of a spanning family is monomial both in
the computational basis and in the basis `e`, then `e` is monomial or flat. -/
theorem isMono_or_isFlat_of_mono {e : M2} (hU : e ∈ unitaryGroup (Fin 2) ℂ) {X : Type*}
    [Fintype X] {S : X → M2} (hS : Spans S) (hmono : ∀ x, IsMono (S x))
    (hmono' : ∀ x, IsMono (eᴴ * S x * e)) : IsMono e ∨ IsFlat e := by
  obtain ⟨x, hx⟩ : ∃ x, S x 0 0 ≠ S x 1 1 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := hS !![1, 0; 0, -1]
    have h0 := congrFun (congrFun ha 0) 0
    have h1 := congrFun (congrFun ha 1) 1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h0 h1
    simp only [h] at h0
    simp at h0 h1
    rw [← h0] at h1
    norm_num at h1
  have hdiag : S x 1 0 = 0 ∧ S x 0 1 = 0 := by
    rcases hmono x with h | h
    · exact h
    · exact absurd (h.1.trans h.2.symm) hx
  set d₀ := S x 0 0
  set d₁ := S x 1 1
  have hT : ∀ i j, (eᴴ * S x * e) i j =
      star (e 0 i) * d₀ * e 0 j + star (e 1 i) * d₁ * e 1 j := by
    intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hdiag.1, hdiag.2, d₀, d₁]
  obtain ⟨h00, h11, h01, r0, -⟩ := unitary_entries hU
  have hd : d₀ - d₁ ≠ 0 := sub_ne_zero.mpr hx
  rcases hmono' x with h | h
  · left
    have t01 := h.2
    rw [hT] at t01
    have : star (e 0 0) * e 0 1 * (d₀ - d₁) = 0 := by linear_combination t01 - d₁ * h01
    rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd) with h' | h'
    · exact isMono_of_zero hU (star_eq_zero.mp h')
    · exact isMono_of_zero hU h'
  · right
    have t00 := h.1
    have t11 := h.2
    rw [hT] at t00 t11
    have heq : (star (e 0 0) * e 0 0 - star (e 0 1) * e 0 1) * (d₀ - d₁) = 0 := by
      linear_combination t00 - t11 - d₁ * h00 + d₁ * h11
    have heq' := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hd)
    have r0' : star (e 0 0) * e 0 0 + star (e 0 1) * e 0 1 = 1 := by
      linear_combination r0
    have a00 : star (e 0 0) * e 0 0 = 1 / 2 := by linear_combination (r0' + heq') / 2
    have a01 : star (e 0 1) * e 0 1 = 1 / 2 := by linear_combination (r0' - heq') / 2
    have a10 : star (e 1 0) * e 1 0 = 1 / 2 := by linear_combination h00 - a00
    have a11 : star (e 1 1) * e 1 1 = 1 / 2 := by linear_combination h11 - a01
    intro i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact normSq_eq_half a00
    · exact normSq_eq_half a01
    · exact normSq_eq_half a10
    · exact normSq_eq_half a11

end Mono

section Helpers

/-- A nonzero singular `2 × 2` matrix is `p wᵀ` with `p, w ≠ 0`. -/
theorem exists_vecMulVec_of_det_eq_zero {N : M2} (hN : N ≠ 0) (hdet : N.det = 0) :
    ∃ p w : Fin 2 → ℂ, p ≠ 0 ∧ w ≠ 0 ∧ N = vecMulVec p w := by
  obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra h; push Not at h; exact hN (Matrix.ext h)
  rw [det_fin_two] at hdet
  refine ⟨fun r => N r j, fun s => N i s / N i j, fun h => hij (congrFun h i),
    fun h => by have := congrFun h j; simp [div_self hij] at this, ?_⟩
  ext r t
  simp only [vecMulVec_apply]
  rw [mul_div_assoc', eq_div_iff hij]
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
    rcases fin_two_cases r with rfl | rfl <;> rcases fin_two_cases t with rfl | rfl <;>
    first | ring1 | linear_combination hdet | linear_combination -hdet

theorem det_vecMulVec (p w : Fin 2 → ℂ) : (vecMulVec p w).det = 0 := by
  rw [det_fin_two]; simp [vecMulVec_apply]; ring

theorem det_of_inQ {e N : M2} (h : InQ e N) : N.det = 0 := by
  obtain ⟨⟨i, j⟩, c, rfl⟩ := h
  rw [det_smul]
  unfold qMat
  split_ifs <;> simp [det_vecMulVec]

theorem exists_mul_ne_zero {X : Type*} [Fintype X] {A : X → M2} (hA : Spans A) {G : M2}
    (hG : G ≠ 0) : ∃ x, A x * G ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hA 1
  apply hG
  rw [← Matrix.one_mul G, ha, Matrix.sum_mul]
  simp [h]

theorem vSpans_vecMul {Y : Type*} [Fintype Y] {B : Y → M2} (hB : Spans B) {w : Fin 2 → ℂ}
    (hw : w ≠ 0) : VSpans fun y => w ᵥ* B y := by
  intro v
  obtain ⟨i, hi⟩ := exists_ne_zero hw
  obtain ⟨b, hb⟩ := hB (vecMulVec (Pi.single i (w i)⁻¹) v)
  refine ⟨b, ?_⟩
  have h1 : w ᵥ* vecMulVec (Pi.single i (w i)⁻¹) v = v := by
    funext t
    simp [vecMul, dotProduct, vecMulVec_apply, Pi.single_apply, hi]
  rw [← h1, hb]
  funext t
  simp only [vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring

theorem vSpans_mulVec {Y : Type*} [Fintype Y] {B : Y → M2} (hB : Spans B) (m : Fin 2) :
    VSpans fun y => B y *ᵥ std m := by
  intro v
  obtain ⟨b, hb⟩ := hB (vecMulVec v (std m))
  refine ⟨b, ?_⟩
  have h1 : vecMulVec v (std m) *ᵥ std m = v := by
    funext t; simp [mulVec, dotProduct, vecMulVec_apply, std, Pi.single_apply]
  rw [← h1, hb]
  funext t
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The matrix with columns `u`, `v`. -/
def cols2 (u v : Fin 2 → ℂ) : M2 := of fun i j => if j = 0 then u i else v i

theorem det_cols2 (u v : Fin 2 → ℂ) : (cols2 u v).det = u 0 * v 1 - u 1 * v 0 := by
  rw [det_fin_two]; simp [cols2]; ring

/-- A spanning family contains two independent vectors. -/
theorem exists_det_ne_zero {Y : Type*} [Fintype Y] {r : Y → Fin 2 → ℂ} (hr : VSpans r) :
    ∃ y₁ y₂, (cols2 (r y₁) (r y₂)).det ≠ 0 := by
  obtain ⟨y₁, hy₁⟩ := exists_component_ne_zero hr 0
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hr (std 1)
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp only [std, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  simp at h0 h1
  have : r y₁ 0 * 1 - r y₁ 1 * 0 = ∑ y, a y * (r y₁ 0 * r y 1 - r y₁ 1 * r y 0) := by
    rw [h1, h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hz : ∀ y, r y₁ 0 * r y 1 - r y₁ 1 * r y 0 = 0 := fun y => by
    rw [← det_cols2]; exact h y₁ y
  simp only [hz, mul_zero, Finset.sum_const_zero, mul_one, mul_zero, sub_zero] at this
  exact hy₁ this

end Helpers

section Core

theorem mulVec_std_apply (N : M2) (j r : Fin 2) : (N *ᵥ std j) r = N r j := by
  simp [mulVec, dotProduct, std, Pi.single_apply]

/-- Column `0` of a basis multiple is a multiple of `|i⟩`; column `1` is a multiple of `eᵢ`. -/
theorem cols_of_inQ {e N : M2} (h : InQ e N) :
    (∃ i, ∃ t : ℂ, N *ᵥ std 0 = t • std i) ∧ ∃ i, ∃ t : ℂ, N *ᵥ std 1 = t • ecol e i := by
  obtain ⟨⟨i, j⟩, c, rfl⟩ := h
  rcases fin_two_cases j with rfl | rfl
  · refine ⟨⟨i, c, ?_⟩, ⟨0, 0, ?_⟩⟩ <;> funext r <;> simp [qMat_apply, std]
  · refine ⟨⟨0, 0, ?_⟩, ⟨i, c, ?_⟩⟩ <;> funext r <;>
      simp [qMat_apply, std, ecol]

theorem isMono_zero : IsMono (0 : M2) := Or.inl ⟨rfl, rfl⟩

theorem IsMono.mul {M N : M2} (hM : IsMono M) (hN : IsMono N) : IsMono (M * N) := by
  unfold IsMono at *
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rcases hM with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hN with ⟨c, d⟩ | ⟨c, d⟩ <;> simp [a, b, c, d]

theorem IsMono.inv {M : M2} (hM : IsMono M) : IsMono M⁻¹ := by
  rw [inv_def, adjugate_fin_two]
  unfold IsMono at *
  rcases hM with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

/-- An invertible matrix whose columns are multiples of `|i₀⟩`, `|i₁⟩` is monomial. -/
theorem isMono_of_cols {M : M2} {i₀ i₁ : Fin 2} {t₀ t₁ : ℂ} (h₀ : M *ᵥ std 0 = t₀ • std i₀)
    (h₁ : M *ᵥ std 1 = t₁ • std i₁) (hdet : M.det ≠ 0) : IsMono M := by
  have e : ∀ r, M r 0 = t₀ * std i₀ r := fun r => by
    have := congrFun h₀ r; rwa [mulVec_std_apply] at this
  have f : ∀ r, M r 1 = t₁ * std i₁ r := fun r => by
    have := congrFun h₁ r; rwa [mulVec_std_apply] at this
  rw [det_fin_two, e 0, e 1, f 0, f 1] at hdet
  unfold IsMono
  rw [e 1, e 0, f 0, f 1]
  rcases fin_two_cases i₀ with rfl | rfl <;> rcases fin_two_cases i₁ with rfl | rfl <;>
    simp [std] at hdet ⊢

theorem cols2_mulVec (u v : Fin 2 → ℂ) : cols2 u v *ᵥ std 0 = u ∧ cols2 u v *ᵥ std 1 = v := by
  constructor <;> funext r <;> simp [mulVec_std_apply, cols2]

theorem isMono_mul_cols2 {M : M2} {u v : Fin 2 → ℂ} (hdet : (M * cols2 u v).det ≠ 0)
    (hu : ∃ i, ∃ t : ℂ, M *ᵥ u = t • std i) (hv : ∃ i, ∃ t : ℂ, M *ᵥ v = t • std i) :
    IsMono (M * cols2 u v) := by
  obtain ⟨i₀, t₀, h₀⟩ := hu
  obtain ⟨i₁, t₁, h₁⟩ := hv
  refine isMono_of_cols (i₀ := i₀) (i₁ := i₁) (t₀ := t₀) (t₁ := t₁) ?_ ?_ hdet
  · rw [← mulVec_mulVec, (cols2_mulVec u v).1, h₀]
  · rw [← mulVec_mulVec, (cols2_mulVec u v).2, h₁]

theorem conjTranspose_mulVec_ecol {e : M2} (hU : e ∈ unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    eᴴ *ᵥ ecol e i = std i := by
  have : ecol e i = e *ᵥ std i := by funext r; rw [mulVec_std_apply]; rfl
  rw [this, mulVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, one_mulVec]

theorem Spans.mul_right {X : Type*} [Fintype X] {A : X → M2} (hA : Spans A) {Q : M2}
    (hQ : Q.det ≠ 0) : Spans fun x => A x * Q := by
  intro N
  obtain ⟨a, ha⟩ := hA (N * Q⁻¹)
  refine ⟨a, ?_⟩
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  calc N = N * Q⁻¹ * Q := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
    _ = _ := by rw [ha, Matrix.sum_mul]; simp

/-- **The product-basis core of [AM] Theorem 3**: if `A_x`, `B_y` span `M₂(ℂ)`, `G ≠ 0` and
every `A_x G B_y` is a multiple of a basis matrix `qMat e k`, then the unitary `e` is diagonal or
anti-diagonal, or all its entries have modulus `1/√2`. -/
theorem isMono_or_isFlat_of_criterion {e : M2} (hU : e ∈ unitaryGroup (Fin 2) ℂ)
    {X Y : Type*} [Fintype X] [Fintype Y] {A : X → M2} {B : Y → M2} {G : M2} (hA : Spans A)
    (hB : Spans B) (hG : G ≠ 0) (h : ∀ x y, InQ e (A x * G * B y)) : IsMono e ∨ IsFlat e := by
  by_cases hI : ∃ x, A x * G ≠ 0 ∧ (A x * G).det = 0
  · -- some `A_x G` has rank one
    obtain ⟨x, hx, hdet⟩ := hI
    obtain ⟨p, w, hp, hw, hpw⟩ := exists_vecMulVec_of_det_eq_zero hx hdet
    left
    refine isMono_of_rows hU hp (vSpans_vecMul hB hw) fun y => ?_
    have := h x y
    rwa [hpw, vecMulVec_mul] at this
  push Not at hI
  obtain ⟨x₀, hx₀⟩ := exists_mul_ne_zero hA hG
  have hN₀ : (A x₀ * G).det ≠ 0 := fun h' => hx₀ (by
    by_contra hne; exact absurd h' (hI x₀ hne))
  have hGdet : G.det ≠ 0 := by
    intro h'; apply hN₀; rw [det_mul, h', mul_zero]
  obtain ⟨y₁, y₂, hy₁₂⟩ := exists_det_ne_zero (vSpans_mulVec hB 0)
  obtain ⟨y₃, y₄, hy₃₄⟩ := exists_det_ne_zero (vSpans_mulVec hB 1)
  set C₀ := cols2 (B y₁ *ᵥ std 0) (B y₂ *ᵥ std 0)
  set C₁ := cols2 (B y₃ *ᵥ std 1) (B y₄ *ᵥ std 1)
  have heinv : (eᴴ)⁻¹ = e := inv_eq_left_inv (by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hU)
  have hedet : eᴴ.det ≠ 0 := by
    intro h'
    have := congrArg det (mem_unitaryGroup_iff.mp hU)
    rw [star_eq_conjTranspose, det_mul, h', mul_zero, det_one] at this
    exact zero_ne_one this
  have hcol : ∀ x, IsMono (A x * G * C₀) ∧ IsMono (eᴴ * (A x * G) * C₁) := by
    intro x
    by_cases hx : A x * G = 0
    · rw [hx, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
      exact ⟨isMono_zero, isMono_zero⟩
    have hdx := hI x hx
    have key : ∀ y m, (A x * G) *ᵥ (B y *ᵥ std m) = (A x * G * B y) *ᵥ std m := fun y m => by
      rw [mulVec_mulVec]
    constructor
    · refine isMono_mul_cols2 (by rw [det_mul]; exact mul_ne_zero hdx hy₁₂) ?_ ?_
      · rw [key]; exact (cols_of_inQ (h x y₁)).1
      · rw [key]; exact (cols_of_inQ (h x y₂)).1
    · refine isMono_mul_cols2
        (by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero hedet hdx) hy₃₄) ?_ ?_
      · obtain ⟨i, t, ht⟩ := (cols_of_inQ (h x y₃)).2
        refine ⟨i, t, ?_⟩
        rw [← mulVec_mulVec, key, ht, mulVec_smul, conjTranspose_mulVec_ecol hU]
      · obtain ⟨i, t, ht⟩ := (cols_of_inQ (h x y₄)).2
        refine ⟨i, t, ?_⟩
        rw [← mulVec_mulVec, key, ht, mulVec_smul, conjTranspose_mulVec_ecol hU]
  have hC₀ : IsUnit C₀.det := isUnit_iff_ne_zero.mpr hy₁₂
  have hC₁ : IsUnit C₁.det := isUnit_iff_ne_zero.mpr hy₃₄
  have hQ : (G * (A x₀ * G)⁻¹).det ≠ 0 := by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero hGdet (inv_ne_zero hN₀)
  refine isMono_or_isFlat_of_mono hU (hA.mul_right hQ) (fun x => ?_) (fun x => ?_)
  · have heq : A x * (G * (A x₀ * G)⁻¹) = A x * G * C₀ * (A x₀ * G * C₀)⁻¹ := by
      rw [Matrix.mul_inv_rev (A x₀ * G) C₀]
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left C₀ _ hC₀]
    rw [heq]
    exact (hcol x).1.mul (hcol x₀).1.inv
  · have heq : eᴴ * (A x * (G * (A x₀ * G)⁻¹)) * e =
        eᴴ * (A x * G) * C₁ * (eᴴ * (A x₀ * G) * C₁)⁻¹ := by
      rw [Matrix.mul_inv_rev _ C₁, Matrix.mul_inv_rev eᴴ (A x₀ * G), heinv]
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left C₁ _ hC₁]
    rw [heq]
    exact (hcol x).2.mul (hcol x₀).2.inv

end Core

end NLQC.Papers.AkibueMiyazaki
