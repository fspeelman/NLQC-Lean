module

public import NLQC.Core.Localization.NiceBellLocalization

@[expose] public section

/-!
# Localizable bases with a full-rank element are nice Bell bases
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

section Converse

variable {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

/-- A vector on `Q × Q` as a matrix. -/
def matOf (v : Q × Q → ℂ) : Matrix Q Q ℂ := Matrix.of fun i j => v (i, j)

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem matVec_matOf (v : Q × Q → ℂ) : matVec (matOf v) = v := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem matOf_matVec (A : Matrix Q Q ℂ) : matOf (matVec A) = A := rfl

/-- The Hilbert–Schmidt inner product `⟨M, N⟩ = Σ M̄ N`. -/
def hsInner (M N : Matrix Q Q ℂ) : ℂ := ∑ p : Q × Q, star (M p.1 p.2) * N p.1 p.2

omit [DecidableEq Q] in
theorem hsInner_add_right (M N N' : Matrix Q Q ℂ) :
    hsInner M (N + N') = hsInner M N + hsInner M N' := by
  simp [hsInner, mul_add, Finset.sum_add_distrib]

omit [DecidableEq Q] in
theorem hsInner_smul_right (M N : Matrix Q Q ℂ) (c : ℂ) :
    hsInner M (c • N) = c * hsInner M N := by
  simp [hsInner, Finset.mul_sum, mul_left_comm]

omit [DecidableEq Q] in
theorem hsInner_sum_right {ι : Type*} (M : Matrix Q Q ℂ) (s : Finset ι) (N : ι → Matrix Q Q ℂ) :
    hsInner M (∑ i ∈ s, N i) = ∑ i ∈ s, hsInner M (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hsInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hsInner_add_right, ih]

omit [DecidableEq Q] in
theorem hsInner_eq_trace (M N : Matrix Q Q ℂ) : hsInner M N = trace (Mᴴ * N) := by
  simp only [hsInner, trace, diag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Spanning by a rank-one POVM: `v = Σ_x ⟨α_x, v⟩ α_x`. -/
theorem eq_sum_of_sum_pureState {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    {α : X → ι → ℂ} (hα : ∑ x, pureState (α x) = 1) (v : ι → ℂ) :
    v = ∑ x, (star (α x) ⬝ᵥ v) • α x := by
  have h := congrArg (fun A => A *ᵥ v) hα
  simp only [Matrix.sum_mulVec, pureState_mulVec, Matrix.one_mulVec] at h
  exact h.symm

end Converse

/-! ### Spanning and orthogonality -/

section Data

variable {Q Z X Y : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype X]
  [Fintype Y]

/-- The resource matrix `γ̄`. -/
def resMat (γ : Q × Q → ℂ) : Matrix Q Q ℂ := Matrix.of fun r s => star (γ (r, s))

omit [DecidableEq Q] in
theorem matOf_localAmplitude (γ : Q × Q → ℂ) (α β : Q × Q → ℂ) :
    matOf (localAmplitude γ α β) = matOf α * resMat γ * (matOf β)ᵀ :=
  localAmplitude_matrix γ α β

omit [Fintype Q] [DecidableEq Q] in
theorem matOf_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℂ) (v : ι → Q × Q → ℂ) :
    matOf (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • matOf (v i) := by
  ext i j
  simp [matOf, Matrix.sum_apply, Finset.sum_apply]

omit [Fintype Q] [DecidableEq Q] in
theorem matOf_smul (a : ℂ) (v : Q × Q → ℂ) : matOf (a • v) = a • matOf v := by
  ext i j
  simp [matOf]

/-- The local matrices of a rank-one POVM span all matrices. -/
theorem span_matOf {α : X → Q × Q → ℂ} (hα : ∑ x, pureState (α x) = 1) (N : Matrix Q Q ℂ) :
    N = ∑ x, (star (α x) ⬝ᵥ matVec N) • matOf (α x) := by
  have h := congrArg matOf (eq_sum_of_sum_pureState hα (matVec N))
  rwa [matOf_matVec, matOf_sum_smul] at h

theorem span_matOf_transpose {β : Y → Q × Q → ℂ} (hβ : ∑ y, pureState (β y) = 1)
    (N : Matrix Q Q ℂ) : N = ∑ y, (star (β y) ⬝ᵥ matVec Nᵀ) • (matOf (β y))ᵀ := by
  have h := congrArg transpose (span_matOf hβ Nᵀ)
  rw [transpose_transpose] at h
  conv_lhs => rw [h]
  rw [transpose_sum]
  simp only [transpose_smul]

omit [DecidableEq Q] [DecidableEq Z] in
theorem hsInner_self_ne_zero {M : Matrix Q Q ℂ} (h : hsInner M M = 1) : M ≠ 0 := by
  rintro rfl
  simp [hsInner] at h

/-- Determinants of a nonzero multiple of an invertible matrix. -/
theorem det_ne_zero_of_mul_eq {A G B N : Matrix Q Q ℂ} {c : ℂ} (h : A * G * B = c • N)
    (hc : c ≠ 0) (hN : N.det ≠ 0) : A.det ≠ 0 ∧ G.det ≠ 0 ∧ B.det ≠ 0 := by
  have hprod : A.det * G.det * B.det ≠ 0 := by
    rw [← det_mul, ← det_mul, h, det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hN
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hprod),
    right_ne_zero_of_mul (left_ne_zero_of_mul hprod), right_ne_zero_of_mul hprod⟩

/-- A matrix with vanishing trace pairing against every matrix is zero. -/
theorem eq_zero_of_trace_mul {P : Matrix Q Q ℂ} (h : ∀ N : Matrix Q Q ℂ, trace (P * N) = 0) :
    P = 0 := by
  ext i j
  have := h (single j i 1)
  rwa [trace_mul_single] at this

variable {α : X → Q × Q → ℂ} {β : Y → Q × Q → ℂ} {M : Z → Matrix Q Q ℂ}
  {f : X → Y → Z} {c : X → Y → ℂ} {G : Matrix Q Q ℂ}

omit [DecidableEq Q] [Fintype Z] [Fintype X] [Fintype Y] in
/-- The pairing of `M_k` with an amplitude. -/
theorem hsInner_amplitude
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hc : ∀ x y, matOf (α x) * G * (matOf (β y))ᵀ = c x y • M (f x y)) (k : Z) (x : X) (y : Y) :
    hsInner (M k) (matOf (α x) * G * (matOf (β y))ᵀ) = if f x y = k then c x y else 0 := by
  rw [hc, hsInner_smul_right, horth]
  split_ifs with h1 h2 h2 <;> simp_all

omit [Fintype Z] [Fintype X] in
/-- **A nonzero `A_x` is invertible.** -/
theorem det_matOf_ne_zero_left (hβ : ∑ y, pureState (β y) = 1)
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hc : ∀ x y, matOf (α x) * G * (matOf (β y))ᵀ = c x y • M (f x y)) (hG : G.det ≠ 0)
    {k₀ : Z} (hk₀ : (M k₀).det ≠ 0) {x : X} (hx : matOf (α x) ≠ 0) : (matOf (α x)).det ≠ 0 := by
  by_contra hdet
  -- `A_x G B_y` is orthogonal to `M_{k₀}` for every `y`.
  have hy : ∀ y, hsInner (M k₀) (matOf (α x) * G * (matOf (β y))ᵀ) = 0 := by
    intro y
    rw [hsInner_amplitude horth hc]
    split_ifs with h
    · by_contra hcy
      exact (det_ne_zero_of_mul_eq (hc x y) hcy (h ▸ hk₀)).1 hdet
    · rfl
  have hall : ∀ N, trace ((M k₀)ᴴ * (matOf (α x) * G) * N) = 0 := by
    intro N
    rw [span_matOf_transpose hβ N, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    have key : trace ((M k₀)ᴴ * (matOf (α x) * G) * (matOf (β y))ᵀ) = 0 := by
      rw [Matrix.mul_assoc, ← hsInner_eq_trace]
      exact hy y
    rw [Matrix.mul_smul, trace_smul, key, smul_zero]
  have h0 := eq_zero_of_trace_mul hall
  have hMd : ((M k₀)ᴴ).det ≠ 0 := by rw [det_conjTranspose]; exact star_ne_zero.mpr hk₀
  apply hx
  have := congrArg (fun P => ((M k₀)ᴴ)⁻¹ * P * G⁻¹) h0
  simp only [Matrix.mul_zero, Matrix.zero_mul] at this
  rw [← this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMd),
    Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),
    Matrix.mul_one]

omit [Fintype Z] [Fintype Y] in
/-- **A nonzero `B_y` is invertible.** -/
theorem det_matOf_ne_zero_right (hα : ∑ x, pureState (α x) = 1)
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hc : ∀ x y, matOf (α x) * G * (matOf (β y))ᵀ = c x y • M (f x y)) (hG : G.det ≠ 0)
    {k₀ : Z} (hk₀ : (M k₀).det ≠ 0) {y : Y} (hy : (matOf (β y))ᵀ ≠ 0) :
    ((matOf (β y))ᵀ).det ≠ 0 := by
  by_contra hdet
  have hx : ∀ x, hsInner (M k₀) (matOf (α x) * G * (matOf (β y))ᵀ) = 0 := by
    intro x
    rw [hsInner_amplitude horth hc]
    split_ifs with h
    · by_contra hcy
      exact (det_ne_zero_of_mul_eq (hc x y) hcy (h ▸ hk₀)).2.2 hdet
    · rfl
  have hall : ∀ N, trace (G * (matOf (β y))ᵀ * (M k₀)ᴴ * N) = 0 := by
    intro N
    rw [span_matOf hα N, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have key : trace (G * (matOf (β y))ᵀ * (M k₀)ᴴ * matOf (α x)) = 0 :=
      calc trace (G * (matOf (β y))ᵀ * (M k₀)ᴴ * matOf (α x))
          = trace (matOf (α x) * (G * (matOf (β y))ᵀ * (M k₀)ᴴ)) := trace_mul_comm _ _
        _ = trace ((matOf (α x) * G * (matOf (β y))ᵀ) * (M k₀)ᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = trace ((M k₀)ᴴ * (matOf (α x) * G * (matOf (β y))ᵀ)) := trace_mul_comm _ _
        _ = 0 := by rw [← hsInner_eq_trace]; exact hx x
    rw [Matrix.mul_smul, trace_smul, key, smul_zero]
  have h0 := eq_zero_of_trace_mul hall
  have hMd : ((M k₀)ᴴ).det ≠ 0 := by rw [det_conjTranspose]; exact star_ne_zero.mpr hk₀
  apply hy
  have := congrArg (fun P => G⁻¹ * P * ((M k₀)ᴴ)⁻¹) h0
  simp only [Matrix.mul_zero, Matrix.zero_mul] at this
  rw [← this, Matrix.mul_assoc G⁻¹, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMd), Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG), Matrix.one_mul]

omit [Fintype Z] [Fintype Y] in
/-- **Every label occurs against an invertible `B_y`.** -/
theorem exists_label_left (hα : ∑ x, pureState (α x) = 1)
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hc : ∀ x y, matOf (α x) * G * (matOf (β y))ᵀ = c x y • M (f x y)) (hG : G.det ≠ 0)
    {y : Y} (hy : ((matOf (β y))ᵀ).det ≠ 0) (k : Z) : ∃ x, f x y = k ∧ c x y ≠ 0 := by
  by_contra hno
  push Not at hno
  have hGB : (G * (matOf (β y))ᵀ).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hG hy
  set N := M k * (G * (matOf (β y))ᵀ)⁻¹
  have e1 : N * (G * (matOf (β y))ᵀ) = M k := by
    simp only [N]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hGB), Matrix.mul_one]
  have hMk : M k = ∑ x, (star (α x) ⬝ᵥ matVec N) • (matOf (α x) * G * (matOf (β y))ᵀ) := by
    rw [← e1]
    conv_lhs => rw [span_matOf hα N]
    rw [Matrix.sum_mul]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have h1 : hsInner (M k) (M k) = 1 := by simpa using horth k k
  nth_rewrite 2 [hMk] at h1
  rw [hsInner_sum_right] at h1
  simp only [hsInner_smul_right, hsInner_amplitude horth hc] at h1
  rw [Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · intro x _
    split_ifs with h
    · rw [hno x h, mul_zero]
    · rw [mul_zero]

omit [Fintype Z] [Fintype X] in
/-- **Every label occurs against an invertible `A_x`.** -/
theorem exists_label_right (hβ : ∑ y, pureState (β y) = 1)
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hc : ∀ x y, matOf (α x) * G * (matOf (β y))ᵀ = c x y • M (f x y)) (hG : G.det ≠ 0)
    {x : X} (hx : (matOf (α x)).det ≠ 0) (k : Z) : ∃ y, f x y = k ∧ c x y ≠ 0 := by
  by_contra hno
  push Not at hno
  have hAG : (matOf (α x) * G).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hx hG
  set N := (matOf (α x) * G)⁻¹ * M k
  have e1 : (matOf (α x) * G) * N = M k := by
    simp only [N]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAG), Matrix.one_mul]
  have hMk : M k = ∑ y, (star (β y) ⬝ᵥ matVec Nᵀ) • (matOf (α x) * G * (matOf (β y))ᵀ) := by
    rw [← e1]
    conv_lhs => rw [span_matOf_transpose hβ N]
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul]
  have h1 : hsInner (M k) (M k) = 1 := by simpa using horth k k
  nth_rewrite 2 [hMk] at h1
  rw [hsInner_sum_right] at h1
  simp only [hsInner_smul_right, hsInner_amplitude horth hc] at h1
  rw [Finset.sum_eq_zero] at h1
  · exact zero_ne_one h1
  · intro y _
    split_ifs with h
    · rw [hno y h, mul_zero]
    · rw [mul_zero]

end Data

/-! ### The converse of Theorem 2 -/

section Main

variable {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

/-- The inverse of `c⁻¹ (A G B)`. -/
theorem inv_eq_of_mul_eq {A G B N : Matrix Q Q ℂ} {c : ℂ} (h : A * G * B = c • N) (hc : c ≠ 0)
    (hA : A.det ≠ 0) (hG : G.det ≠ 0) (hB : B.det ≠ 0) : N⁻¹ = c • (B⁻¹ * G⁻¹ * A⁻¹) := by
  apply inv_eq_left_inv
  have hN : N = c⁻¹ • (A * G * B) := by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  simp only [Matrix.mul_assoc]
  rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hA),
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hG),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]

/-- **The converse of Theorem 2, triple products** (`lem:triple_product`, "only if"): if an
orthonormal basis `{M_k}` of `ℂ^{Q × Q}` with an invertible element is localized by a
`d × d` pure resource, every `M_k` is invertible and `M_i M_j⁻¹ M_k ∈ ℂ M_l`. -/
theorem tripleProduct_of_localizable {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0) {k₀ : Z}
    (hk₀ : (M k₀).det ≠ 0) {γ : Q × Q → ℂ} (hγ : IsUnitVector γ)
    (hloc : IsLocalizableStochastic γ fun k => pureState (matVec (M k))) :
    (∀ k, (M k).det ≠ 0) ∧ ∀ i j k, ∃ l, ∃ c : ℂ, M i * (M j)⁻¹ * M k = c • M l := by
  have hm : ∀ c c', ∑ p, star (matVec (M c) p) * matVec (M c') p = if c = c' then 1 else 0 :=
    horth
  obtain ⟨X, Y, _, _, α, β, f, hα, hβ, hcrit⟩ := ((localizable_tfae hγ hm).out 1 3).mp hloc
  choose c hc using hcrit
  have hcm : ∀ x y, matOf (α x) * resMat γ * (matOf (β y))ᵀ = c x y • M (f x y) := fun x y => by
    rw [← matOf_localAmplitude, hc x y, matOf_smul, matOf_matVec]
  -- Every label has a pair with a nonzero amplitude.
  have hex : ∀ k, ∃ x y, f x y = k ∧ c x y ≠ 0 := by
    intro k
    by_contra hno
    push Not at hno
    have hw := (rankOneScheme_weights α hα β hβ f hγ hm c hc).1 k
    rw [Finset.sum_eq_zero] at hw
    · exact zero_ne_one hw
    · intro x _
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with h
      · rw [hno x y h, mul_zero]
      · rfl
  have hne : ∀ k, M k ≠ 0 := fun k => hsInner_self_ne_zero (by simpa using horth k k)
  -- `G = γ̄` is invertible.
  obtain ⟨x₁, y₁, hf₁, hc₁⟩ := hex k₀
  have hG : (resMat γ).det ≠ 0 :=
    (det_ne_zero_of_mul_eq (hcm x₁ y₁) hc₁ (hf₁ ▸ hk₀)).2.1
  -- A pair with nonzero amplitude has invertible local matrices.
  have hpair : ∀ x y, c x y ≠ 0 →
      (matOf (α x)).det ≠ 0 ∧ ((matOf (β y))ᵀ).det ≠ 0 := by
    intro x y hxy
    have hA : matOf (α x) ≠ 0 := by
      intro h0
      have := hcm x y
      rw [h0, Matrix.zero_mul, Matrix.zero_mul] at this
      exact hne _ ((smul_eq_zero.mp this.symm).resolve_left hxy)
    have hB : (matOf (β y))ᵀ ≠ 0 := by
      intro h0
      have := hcm x y
      rw [h0, Matrix.mul_zero] at this
      exact hne _ ((smul_eq_zero.mp this.symm).resolve_left hxy)
    exact ⟨det_matOf_ne_zero_left hβ horth hcm hG hk₀ hA,
      det_matOf_ne_zero_right hα horth hcm hG hk₀ hB⟩
  -- Every `M_k` is invertible.
  have hdet : ∀ k, (M k).det ≠ 0 := by
    intro k
    obtain ⟨x, y, hf, hxy⟩ := hex k
    obtain ⟨hA, hB⟩ := hpair x y hxy
    have h := hcm x y
    rw [hf] at h
    have hprod : (matOf (α x) * resMat γ * (matOf (β y))ᵀ).det ≠ 0 := by
      rw [det_mul, det_mul]
      exact mul_ne_zero (mul_ne_zero hA hG) hB
    rw [h, det_smul] at hprod
    exact right_ne_zero_of_mul hprod
  refine ⟨hdet, fun i j k => ?_⟩
  -- The triple products.
  obtain ⟨xj, yj, hfj, hcj⟩ := hex j
  obtain ⟨hAj, hBj⟩ := hpair xj yj hcj
  obtain ⟨x', hfx', hc'⟩ := exists_label_left hα horth hcm hG hBj i
  obtain ⟨y', hfy', hc''⟩ := exists_label_right hβ horth hcm hG hAj k
  have hj := hcm xj yj
  rw [hfj] at hj
  have hi := hcm x' yj
  rw [hfx'] at hi
  have hk := hcm xj y'
  rw [hfy'] at hk
  refine ⟨f x' y', (c x' yj)⁻¹ * c xj yj * (c xj y')⁻¹ * c x' y', ?_⟩
  have hMi : M i = (c x' yj)⁻¹ • (matOf (α x') * resMat γ * (matOf (β yj))ᵀ) := by
    rw [hi, smul_smul, inv_mul_cancel₀ hc', one_smul]
  have hMk : M k = (c xj y')⁻¹ • (matOf (α xj) * resMat γ * (matOf (β y'))ᵀ) := by
    rw [hk, smul_smul, inv_mul_cancel₀ hc'', one_smul]
  have hMj := inv_eq_of_mul_eq hj hcj hAj hG hBj
  have hcancel : matOf (α x') * resMat γ * (matOf (β yj))ᵀ *
      (((matOf (β yj))ᵀ)⁻¹ * (resMat γ)⁻¹ * (matOf (α xj))⁻¹) *
        (matOf (α xj) * resMat γ * (matOf (β y'))ᵀ) =
      matOf (α x') * resMat γ * (matOf (β y'))ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hBj),
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hG),
      nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hAj)]
  rw [hMi, hMj, hMk]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hcancel, hcm x' y', smul_smul]
  congr 1
  ring

/-- **The converse of Theorem 2, maximal entanglement** (`lem:must_be_maxent`): under the
hypotheses of `tripleProduct_of_localizable`, with `|Z| = d²`, every `M_k` satisfies
`M_k M_k† = I/d`, i.e. `√d M_k` is unitary and `{M_k}` is a maximally entangled basis. -/
theorem maxEntangled_of_localizable {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {k₀ : Z} (hk₀ : (M k₀).det ≠ 0)
    {γ : Q × Q → ℂ} (hγ : IsUnitVector γ)
    (hloc : IsLocalizableStochastic γ fun k => pureState (matVec (M k))) (k : Z) :
    M k * (M k)ᴴ = ((Fintype.card Q : ℂ)⁻¹) • 1 := by
  obtain ⟨hdet, htriple⟩ := tripleProduct_of_localizable horth hk₀ hγ hloc
  have hm : ∀ c c', ∑ p, star (matVec (M c) p) * matVec (M c') p = if c = c' then 1 else 0 :=
    horth
  have hcomp := sum_pureState_eq_one_of_orthonormal hm hcard
  have hne : ∀ k, M k ≠ 0 := fun k => hsInner_self_ne_zero (by simpa using horth k k)
  have hexp : ∀ N : Matrix Q Q ℂ, N = ∑ i, hsInner (M i) N • M i := fun N => by
    have h := congrArg matOf (eq_sum_of_sum_pureState hcomp (matVec N))
    rwa [matOf_matVec, matOf_sum_smul] at h
  have htrace : ∀ k, trace (M k * (M k)ᴴ) = 1 := fun k => by
    rw [trace_mul_comm, ← hsInner_eq_trace]
    simpa using horth k k
  -- `Tr(M_i M_j⁻¹ M_k M_k†) = 0` for `i ≠ j`.
  have hzero : ∀ i j k, i ≠ j → trace (M i * (M j)⁻¹ * (M k * (M k)ᴴ)) = 0 := by
    intro i j k hij
    obtain ⟨l, c, hl⟩ := htriple i j k
    rw [← Matrix.mul_assoc, hl, Matrix.smul_mul, trace_smul, trace_mul_comm,
      ← hsInner_eq_trace, horth]
    split_ifs with hkl
    · exfalso
      subst hkl
      have h1 : M i * (M j)⁻¹ = c • 1 := by
        have := congrArg (fun P => P * (M k)⁻¹) hl
        simp only [Matrix.smul_mul] at this
        rwa [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hdet k)),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet k))] at this
      have h2 : M i = c • M j := by
        have := congrArg (fun P => P * M j) h1
        simp only [Matrix.smul_mul, Matrix.one_mul] at this
        rwa [nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr (hdet j))] at this
      have h3 : hsInner (M j) (M i) = 0 := by simp [horth, Ne.symm hij]
      have h4 : hsInner (M j) (M i) = c := by rw [h2, hsInner_smul_right, horth]; simp
      exact hne i (by rw [h2, ← h4, h3, zero_smul])
    · rw [smul_zero]
  -- `Tr(X M_k M_k†)` does not depend on `k`.
  have hX : ∀ j k (X : Matrix Q Q ℂ), trace (X * (M k * (M k)ᴴ)) = hsInner (M j) (X * M j) := by
    intro j k X
    have hXe : X = ∑ i, hsInner (M i) (X * M j) • (M i * (M j)⁻¹) := by
      conv_lhs => rw [← mul_nonsing_inv_cancel_right (M j) X (isUnit_iff_ne_zero.mpr (hdet j)),
        hexp (X * M j)]
      rw [Matrix.sum_mul]
      simp only [Matrix.smul_mul]
    conv_lhs => rw [hXe]
    rw [Matrix.sum_mul, trace_sum, Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, trace_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet j)), Matrix.one_mul, htrace,
        smul_eq_mul, mul_one]
    · intro i _ hij
      rw [Matrix.smul_mul, trace_smul, hzero i j k hij, smul_zero]
    · simp
  have hall : ∀ k, M k * (M k)ᴴ = M k₀ * (M k₀)ᴴ := by
    intro k
    rw [← sub_eq_zero]
    refine eq_zero_of_trace_mul fun N => ?_
    rw [Matrix.sub_mul, trace_sub, trace_mul_comm, hX k₀ k, trace_mul_comm, hX k₀ k₀, sub_self]
  -- `Σ_k M_k M_k† = d I`.
  have hsum : ∑ k, M k * (M k)ᴴ = (Fintype.card Q : ℂ) • 1 := by
    ext a a'
    have h : ∀ b, ∑ k, pureState (matVec (M k)) (a, b) (a', b) = if a = a' then 1 else 0 := by
      intro b
      rw [← Matrix.sum_apply, hcomp, Matrix.one_apply]
      simp [Prod.ext_iff]
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [pureState, vecMulVec_apply, matVec, Pi.star_apply] at h
    simp only [h, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  simp only [hall] at hsum
  rw [Finset.sum_const, Finset.card_univ, hcard, Fintype.card_prod, ← Nat.cast_smul_eq_nsmul ℂ]
    at hsum
  rw [hall k]
  have hQ : (Fintype.card Q : ℂ) ≠ 0 := by
    have hZ : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨k⟩
    rw [hcard, Fintype.card_prod] at hZ
    have : Fintype.card Q ≠ 0 := fun h => by simp [h] at hZ
    exact_mod_cast this
  have := congrArg (fun P => ((Fintype.card Q : ℂ) * Fintype.card Q)⁻¹ • P) hsum
  simp only [smul_smul] at this
  push_cast at this
  rw [inv_mul_cancel₀ (mul_ne_zero hQ hQ), one_smul] at this
  rw [this]
  congr 1
  field_simp

end Main

end NLQC.Core
