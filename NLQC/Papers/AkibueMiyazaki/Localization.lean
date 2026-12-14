module

public import NLQC.Core.Localization.LocalizationExamples
public import NLQC.Core.Localization.NiceBellConverse
public import NLQC.Math.NiceErrorBasis

@[expose] public section

/-!
# Akibue–Miyazaki: localization with small Schmidt number
-/

namespace NLQC.Papers.AkibueMiyazaki

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core

/-! ### Lemma 4 and `lem:pure` -/

section LemmaFour

variable {ιA ιB ρA ρB Z : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype Z]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq Z]

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
  [Fintype Z] [DecidableEq Z] in
/-- The amplitude is the matrix product `α · R̄ · βᵀ` (the paper's `A R* B`). -/
theorem amplitude_eq_matrix (γ : ρA × ρB → ℂ) (α : ιA × ρA → ℂ) (β : ιB × ρB → ℂ) :
    (Matrix.of fun i j => localAmplitude γ α β (i, j)) =
      (Matrix.of fun i r => α (i, r)) * (Matrix.of fun r s => star (γ (r, s))) *
        (Matrix.of fun j s => β (j, s))ᵀ :=
  localAmplitude_matrix γ α β

/-- **Lemma 4** (`lem:rank-1_localizability`): a rank-one PVM `{|m_c⟩⟨m_c|}` is localizable
by the pure resource `γ` (Definition 1, stochastic referee) iff there are rank-one POVMs and
a pattern function with every amplitude `α_x · γ̄ · β_yᵀ` proportional to `m_{f(x,y)}`. -/
theorem localizable_iff_amplitude {γ : ρA × ρB → ℂ} (hγ : IsUnitVector γ) {m : Z → ιA × ιB → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0) :
    IsLocalizableStochastic γ (fun k => pureState (m k)) ↔ AmplitudeCriterion γ m :=
  (localizable_tfae hγ hm).out 1 3

/-- **`lem:pure`**: a localization of a rank-one PVM with a mixed resource is a localization
with each pure component of positive weight (same POVMs and referee). -/
theorem pure_of_mixed {σA σB : Type} [Fintype σA] [Fintype σB] {n : ℕ}
    (L : FiniteLocalizationScheme ιA ιB ρA ρB σA σB Z) {p : σA → σB → Z → ℝ}
    (hp0 : ∀ x y k, 0 ≤ p x y k) (hp1 : ∀ x y, ∑ k, p x y k = 1) (mr : MixedResource ρA ρB n)
    {m : Z → ιA × ιB → ℂ} (hm : ∀ c c', ∑ q, star (m c q) * m c' q = if c = c' then 1 else 0)
    (h : ∀ k, mixedStochasticEffect L p mr k = pureState (m k)) {i : Fin n}
    (hi : 0 < mr.weight i) :
    LocalizesPOVMStochastic L p (mr.component i) fun k => pureState (m k) :=
  localizesPOVMStochastic_of_mixed L hp0 hp1 mr hm h hi

end LemmaFour

/-! ### Theorems 1 and 2 -/

section Nice

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype S] [DecidableEq S]
  [Nonempty S]

/-- **Theorem 1** (`thm:equivalence_to_nice`) for a unitary error basis. -/
theorem luNice_tfae (E : UnitaryErrorBasis Q S) :
    List.TFAE [NLQC.Math.IsLUNice E.W, ∃ j, NLQC.Math.IsNice fun i => star (E.W j) * E.W i,
      ∀ j, NLQC.Math.IsNice fun i => star (E.W j) * E.W i] := by
  refine NLQC.Math.isLUNice_tfae E.mem fun s t hst => ?_
  have h := E.trace_orth s t
  simp only [hst, ite_false] at h
  rw [trace]
  simp only [diag, Matrix.mul_apply, star_apply]
  rw [Finset.sum_comm]
  exact h

omit [Nonempty S] in
/-- **Theorem 2, construction** (`thm:lcalizable=nice`): if `{W_j† W_i}_i` is nice for some
`j`, the maximally entangled basis `{W_i/√d}` is localized by a `d × d` resource, the
maximally entangled vector `W̄_j†/√d` (Schmidt rank at most `d`). -/
theorem niceBell_localizable (E : UnitaryErrorBasis Q S) (j : S)
    (hnice : NLQC.Math.IsNice fun i => star (E.W j) * E.W i) :
    IsLocalizable (tripleResource (E.W j)ᴴ) fun k => pureState (matVec (errorBasisMat E k)) := by
  refine isLocalizable_niceBell E j fun i k => ?_
  obtain ⟨l, c, hc⟩ := hnice i k
  refine ⟨l, c, ?_⟩
  have hJ : E.W j * star (E.W j) = 1 := (mem_unitaryGroup_iff).mp (E.mem j)
  have := congrArg (fun X => E.W j * X) hc
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hJ, Matrix.one_mul] at this
  rw [← this, star_eq_conjTranspose]

end Nice

/-! ### Theorem 3, "if" direction -/

/-- The bases of [AM] Theorem 3: computational, Bell, and the two orientations of BB84. -/
noncomputable def theoremThreeBases : Fin 4 → Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ
  | 0 => stdVec
  | 1 => bellBasisVec
  | 2 => fun k p => bb84M p k
  | 3 => fun k p => bb84M (p.2, p.1) k

theorem theoremThreeBases_localizable (t : Fin 4) :
    IsLocalizableWithSchmidtRank (fun k => pureState (theoremThreeBases t k)) 2 := by
  fin_cases t
  · exact computational_isLocalizable.mono (by norm_num)
  · exact bell_isLocalizableWithMaxEnt.schmidtRank
  · exact bb84_isLocalizableWithMaxEnt.schmidtRank
  · obtain ⟨σA, σB, _, _, L, hL⟩ := bb84Swap_localizes
    exact IsLocalizableWithMaxEnt.schmidtRank ⟨Fin 2, inferInstance, inferInstance, inferInstance,
      by simp, σA, σB, _, _, L, hL⟩

/-- **Theorem 3, "if"** (`thm:2Qlocalizable`): a two-qubit basis LU-equivalent to the
computational, Bell or either BB84 basis is localizable by a resource of Schmidt rank at
most two. -/
theorem twoQubit_localizable_of_luEquivalent {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ}
    (h : ∃ t, IsLUEquivalent (theoremThreeBases t) m) :
    IsLocalizableWithSchmidtRank (fun k => pureState (m k)) 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨ρA, ρB, _, _, _, _, γ, hγ, hr, hE⟩ := theoremThreeBases_localizable t
  exact ⟨ρA, ρB, _, _, _, _, γ, hγ, hr, hE.of_isLUEquivalent ht⟩

/-! ### Theorem 2, both directions -/

section TheoremTwo

variable {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

/-- **Theorem 2** (`thm:lcalizable=nice`): an orthonormal basis `{M_k}` of `ℂ^{Q × Q}`
(`|Z| = d²`) with an element of maximal Schmidt rank (an invertible `M_{k₀}`) is localizable
by a pure `d × d` resource iff it is a maximally entangled basis (`M_k M_k† = I/d`) such
that `{M_j⁻¹ M_i}_i` is nice for every `j`. -/
theorem theoremTwo {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {k₀ : Z} (hk₀ : (M k₀).det ≠ 0) :
    (∃ γ : Q × Q → ℂ, IsUnitVector γ ∧
        IsLocalizableStochastic γ fun k => pureState (matVec (M k))) ↔
      (∀ k, M k * (M k)ᴴ = ((Fintype.card Q : ℂ)⁻¹) • 1) ∧
        ∀ j, NLQC.Math.IsNice fun i => (M j)⁻¹ * M i := by
  constructor
  · rintro ⟨γ, hγ, hloc⟩
    obtain ⟨_, htriple⟩ := tripleProduct_of_localizable horth hk₀ hγ hloc
    refine ⟨maxEntangled_of_localizable horth hcard hk₀ hγ hloc, fun j i k => ?_⟩
    obtain ⟨l, c, hl⟩ := htriple i j k
    exact ⟨l, c, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M i), hl, Matrix.mul_smul]⟩
  · rintro ⟨-, hnice⟩
    have hN : (M k₀)⁻¹ ≠ 0 := by
      intro h0
      have := Matrix.mul_nonsing_inv (M k₀) (isUnit_iff_ne_zero.mpr hk₀)
      rw [h0, Matrix.mul_zero] at this
      have hZ : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨k₀⟩
      rw [hcard, Fintype.card_prod] at hZ
      obtain ⟨q⟩ : Nonempty Q := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left hZ)
      simpa using congrFun (congrFun this q) q
    have hm : ∀ c c', ∑ p, star (matVec (M c) p) * matVec (M c') p =
        if c = c' then 1 else 0 := horth
    refine ⟨tripleResource (M k₀)⁻¹, isUnitVector_tripleResource hN,
      (isLocalizable_tripleProduct hm hcard hN fun i k => ?_).stochastic⟩
    obtain ⟨l, c, hl⟩ := hnice k₀ i k
    refine ⟨l, c, ?_⟩
    have := congrArg (fun P => M k₀ * P) hl
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk₀), Matrix.one_mul] at this
    exact this

/-- A basis with an invertible element and an element that is not maximally entangled is not
localizable by any pure `d × d` resource. -/
theorem not_localizable_of_not_maxEnt {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {k₀ : Z} (hk₀ : (M k₀).det ≠ 0) {k₁ : Z}
    (hk₁ : M k₁ * (M k₁)ᴴ ≠ ((Fintype.card Q : ℂ)⁻¹) • 1) :
    ¬ ∃ γ : Q × Q → ℂ, IsUnitVector γ ∧
      IsLocalizableStochastic γ fun k => pureState (matVec (M k)) :=
  fun h => hk₁ (((theoremTwo horth hcard hk₀).mp h).1 k₁)

end TheoremTwo

/-! ### The partial Bell measurement needs more than a `2 × 2` resource -/

/-- The partial Bell basis `{ψ⁺, ψ⁻, |00⟩, |11⟩}` as `2 × 2` matrices (`M(a, b)` is the
amplitude of `|ab⟩`). -/
noncomputable def pbsmMat : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | (0, 0) => !![0, (Real.sqrt 2 : ℂ)⁻¹; (Real.sqrt 2 : ℂ)⁻¹, 0]
  | (0, 1) => !![0, (Real.sqrt 2 : ℂ)⁻¹; -(Real.sqrt 2 : ℂ)⁻¹, 0]
  | (1, 0) => !![1, 0; 0, 0]
  | (1, 1) => !![0, 0; 0, 1]

/-- **The partial Bell measurement** (named in [AM] after Theorem 2) is not localizable with
any pure resource of Schmidt rank at most two on `ℂ² ⊗ ℂ²`: `ψ⁺` has full Schmidt rank but
`|00⟩` is not maximally entangled. -/
theorem pbsm_not_localizable :
    ¬ ∃ γ : Fin 2 × Fin 2 → ℂ, IsUnitVector γ ∧
      IsLocalizableStochastic γ fun k => pureState (matVec (pbsmMat k)) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← sq, hs]
  refine not_localizable_of_not_maxEnt (k₀ := (0, 0)) (k₁ := (1, 0)) ?_ (by simp) ?_ ?_
  · intro k k'
    fin_cases k <;> fin_cases k' <;>
      simp [hsInner, pbsmMat, Fintype.sum_prod_type, Fin.sum_univ_two, hinv] <;> norm_num
  · simp [pbsmMat, Matrix.det_fin_two, hs0]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [pbsmMat, Matrix.mul_apply, Fin.sum_univ_two] at this

end NLQC.Papers.AkibueMiyazaki
