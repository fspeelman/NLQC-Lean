module

public import NLQC.Core.Channels.HermitianDiamond

@[expose] public section

/-!
# Trace distance of pure states and of unitary channels

* `two_mul_sqrt_le_traceNorm_sub`: for unit vectors `a`, `b`,
  `‖|a⟩⟨a| - |b⟩⟨b|‖₁ ≥ 2 √(1 - |⟨a, b⟩|²)` (equality holds; the lower bound is what the
  diamond-norm estimates need). The proof uses `M³ = (1 - |⟨a, b⟩|²) M` for
  `M = |a⟩⟨a| - |b⟩⟨b|`, so `M / √(1 - |⟨a, b⟩|²)` is a contraction test.
* `one_sub_normSq_le_diamondError_sq`: for unitaries `V`, `W` and any unit input `χ`,
  `1 - |⟨(V ⊗ 1)χ, (W ⊗ 1)χ⟩|² ≤ diamondError(Ad_V, Ad_W)²`.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker ComplexOrder

section PureStates

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem vecMulVec_mul_vecMulVec_star (u v w x : n → ℂ) :
    vecMulVec u (star v) * vecMulVec w (star x) = (star v ⬝ᵥ w) • vecMulVec u (star x) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

omit [DecidableEq n] in
/-- `M³ = (1 - |c|²) M` for `M = |a⟩⟨a| - |b⟩⟨b|`, `c = ⟨a, b⟩`, unit `a`, `b`. -/
theorem pureDiff_cube {a b : n → ℂ} (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) :
    let M := vecMulVec a (star a) - vecMulVec b (star b)
    M * M * M = (1 - (star a ⬝ᵥ b) * star (star a ⬝ᵥ b)) • M := by
  intro M
  have hc' : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, vecMulVec_mul_vecMulVec_star,
    ha, hb, hc', one_smul, smul_sub, smul_smul]
  module

omit [DecidableEq n] in
theorem trace_pureDiff_sq {a b : n → ℂ} (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) :
    let M := vecMulVec a (star a) - vecMulVec b (star b)
    (M * M).trace = 2 * (1 - (star a ⬝ᵥ b) * star (star a ⬝ᵥ b)) := by
  intro M
  have hc' : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [M, Matrix.sub_mul, Matrix.mul_sub, vecMulVec_mul_vecMulVec_star, ha, hb, hc',
    one_smul, trace_sub, trace_smul, trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm a (star a), ha, dotProduct_comm b (star b), hb,
    dotProduct_comm a (star b), hc', dotProduct_comm b (star a)]
  ring

/-- **Pure-state trace distance**: `‖|a⟩⟨a| - |b⟩⟨b|‖₁ ≥ 2 √(1 - |⟨a, b⟩|²)`. -/
theorem two_mul_sqrt_le_traceNorm_sub {a b : n → ℂ} (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) :
    2 * √(1 - ‖star a ⬝ᵥ b‖ ^ 2) ≤
      traceNorm (vecMulVec a (star a) - vecMulVec b (star b)) := by
  set M := vecMulVec a (star a) - vecMulVec b (star b) with hMdef
  set c := star a ⬝ᵥ b
  set σ := √(1 - ‖c‖ ^ 2)
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rcases (Real.sqrt_nonneg (1 - ‖c‖ ^ 2)).eq_or_lt with hσ | hσ
  · have : σ = 0 := hσ.symm
    rw [this, mul_zero]; exact traceNorm_nonneg _
  have hσ2 : ((σ : ℝ) : ℂ) ^ 2 = 1 - c * star c := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_pos.mp hσ).le, hcc]; push_cast; ring
  have hσne : ((σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hMH : M.IsHermitian :=
    (isHermitian_vecMulVec_star a).sub (isHermitian_vecMulVec_star b)
  set B := ((σ : ℂ)⁻¹) • M
  have hBH : Bᴴ = B := by
    simp only [B, conjTranspose_smul, hMH.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hcube := pureDiff_cube ha hb
  have hB3 : B * B * B = B := by
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show M * M * M = (1 - c * star c) • M from hcube, smul_smul, ← hσ2]
    congr 1
    field_simp
  have hQ : (B * B) * (B * B) = B * B := by
    rw [← Matrix.mul_assoc, hB3]
  have hpsd : ((1 : ℝ) ^ 2 • (1 : Matrix n n ℂ) - Bᴴ * B).PosSemidef := by
    rw [one_pow, one_smul, hBH]
    have he : (1 - B * B) = (1 - B * B)ᴴ * (1 - B * B) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hBH]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQ]
      abel
    rw [he]
    exact posSemidef_conjTranspose_mul_self _
  have hBop : opNorm B ≤ 1 := opNorm_le_of_conjTranspose_mul_self_le B zero_le_one hpsd
  have h := norm_frobInner_le_traceNorm M B hBop
  have hval : frobInner B M = 2 * (σ : ℂ) := by
    rw [frobInner_eq_trace, hBH]
    simp only [B, Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [show (M * M).trace = 2 * (1 - c * star c) from trace_pureDiff_sq ha hb, ← hσ2]
    field_simp
  rw [hval, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hσ.le] at h
  exact h

/-- `Tr(A²) = ∑ᵢ λᵢ²` for a Hermitian `A`. -/
theorem trace_mul_self_eq_sum_sq_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) ^ 2 := by
  have hspec := hA.spectral_theorem
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  calc (A * A).trace
      = (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary D *
          Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary D).trace := by rw [← hspec]
    _ = (D * D).trace := by rw [← map_mul, Matrix.trace_map']
    _ = _ := by
        simp only [D, diagonal_mul_diagonal, trace_diagonal, Function.comp_apply, sq]
        rfl

/-- An eigenvalue of a Hermitian `A` with `A³ = s A` satisfies `λ³ = s λ`. -/
theorem eigenvalues_cube_of_cube {A : Matrix n n ℂ} (hA : A.IsHermitian) {s : ℝ}
    (h3 : A * A * A = (s : ℂ) • A) (i : n) :
    hA.eigenvalues i ^ 3 = s * hA.eigenvalues i := by
  set v : n → ℂ := ⇑(hA.eigenvectorBasis i)
  set μ := hA.eigenvalues i
  have hv : v ≠ 0 := by
    intro h
    apply (hA.eigenvectorBasis.orthonormal.ne_zero i)
    ext j
    simpa [v] using congrFun h j
  have hev : A *ᵥ v = (μ : ℂ) • v := by
    rw [hA.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have h1 : (A * A * A) *ᵥ v = ((μ : ℂ) ^ 3) • v := by
    have e1 : (A * A * A) *ᵥ v = A *ᵥ (A *ᵥ (A *ᵥ v)) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rw [e1]
    simp only [hev, mulVec_smul, smul_smul]
    congr 1; ring
  have h2 : ((s : ℂ) • A) *ᵥ v = ((s : ℂ) * μ) • v := by
    rw [smul_mulVec, hev, smul_smul]
  rw [h3, h2] at h1
  have h0 : ((μ : ℂ) ^ 3 - (s : ℂ) * μ) • v = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  · have : ((μ ^ 3 : ℝ) : ℂ) = ((s * μ : ℝ) : ℂ) := by push_cast; linear_combination h
    exact_mod_cast this
  · exact absurd h hv

/-- **Pure-state trace distance** (upper bound, so equality with
`two_mul_sqrt_le_traceNorm_sub`): `‖|a⟩⟨a| - |b⟩⟨b|‖₁ ≤ 2 √(1 - |⟨a, b⟩|²)`. The eigenvalues of
`M = |a⟩⟨a| - |b⟩⟨b|` solve `λ³ = σ² λ` with `σ² = 1 - |⟨a, b⟩|²`, so `σ |λ| = λ²`, and
`∑ λ² = Tr M² = 2σ²`. -/
theorem traceNorm_sub_le_two_mul_sqrt {a b : n → ℂ} (ha : star a ⬝ᵥ a = 1)
    (hb : star b ⬝ᵥ b = 1) :
    traceNorm (vecMulVec a (star a) - vecMulVec b (star b)) ≤
      2 * √(1 - ‖star a ⬝ᵥ b‖ ^ 2) := by
  set M := vecMulVec a (star a) - vecMulVec b (star b) with hMdef
  set c := star a ⬝ᵥ b
  have hMH : M.IsHermitian :=
    (isHermitian_vecMulVec_star a).sub (isHermitian_vecMulVec_star b)
  have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : M * M * M = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • M := by
    rw [show M * M * M = (1 - c * star c) • M from pureDiff_cube ha hb, hcc]; push_cast; rfl
  set σ := √(1 - ‖c‖ ^ 2)
  set μ := hMH.eigenvalues
  have hcube := eigenvalues_cube_of_cube hMH h3
  have hsum : ∑ i, μ i ^ 2 = 2 * (1 - ‖c‖ ^ 2) := by
    have h := trace_mul_self_eq_sum_sq_eigenvalues hMH
    rw [show (M * M).trace = 2 * (1 - c * star c) from trace_pureDiff_sq ha hb, hcc] at h
    have := congrArg Complex.re h
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at this
    rw [← this]
    simp [Complex.mul_re, -Complex.ofReal_pow]
  have hkey : ∀ i, |μ i| * σ = μ i ^ 2 := by
    intro i
    by_cases hμ : μ i = 0
    · simp [hμ]
    · have hsq : μ i ^ 2 = 1 - ‖c‖ ^ 2 := by
        have h := hcube i
        have : μ i * (μ i ^ 2 - (1 - ‖c‖ ^ 2)) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hμ
        · linarith
      have hσ : σ = |μ i| := by
        rw [show σ = √(1 - ‖c‖ ^ 2) from rfl, ← hsq, Real.sqrt_sq_eq_abs]
      rw [hσ, ← sq, sq_abs]
  rw [IsHermitian.traceNorm_eq M hMH]
  rcases (Real.sqrt_nonneg (1 - ‖c‖ ^ 2)).eq_or_lt with hσ0 | hσpos
  · -- `σ = 0`: every eigenvalue vanishes
    have hz : ∀ i, μ i = 0 := fun i => by
      have := hkey i
      rw [show σ = 0 from hσ0.symm, mul_zero] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this.symm
    have hz' : ∀ i, hMH.eigenvalues i = 0 := hz
    simp only [hz', abs_zero, Finset.sum_const_zero]
    positivity
  · have h := Finset.sum_mul Finset.univ (fun i => |μ i|) σ
    simp only [hkey] at h
    rw [hsum] at h
    have hσ2 : σ ^ 2 = 1 - ‖c‖ ^ 2 := by
      rw [Real.sq_sqrt]
      by_contra hneg
      have : σ = 0 := Real.sqrt_eq_zero'.mpr (not_le.mp hneg).le
      linarith
    have : (∑ i, |μ i|) * σ = 2 * σ * σ := by rw [h, ← hσ2]; ring
    have := mul_right_cancel₀ hσpos.ne' this
    linarith

end PureStates

section Channels

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem dotProduct_isometry_mulVec {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]
    {U : Matrix m k ℂ} (hU : IsIsometry U) (x y : k → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show Uᴴ * U = 1 from hU, vecMul_one]

theorem amplify_adConj_vecMulVec (V : Matrix ι ι ℂ) (χ : ι × α → ℂ) :
    amplify (adConj V) α (vecMulVec χ (star χ)) =
      vecMulVec ((V ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ χ) (star ((V ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ χ)) := by
  rw [ClassicalCommunication.amplify_adConj, mul_vecMulVec_mul_conjTranspose]

/-- **Unitary channels from a pure input**: for unitaries `V`, `W` and a unit input `χ`,
`1 - |⟨(V ⊗ 1)χ, (W ⊗ 1)χ⟩|² ≤ diamondError(Ad_V, Ad_W)²`. -/
theorem one_sub_normSq_le_diamondError_sq {V W : Matrix ι ι ℂ} (hV : IsIsometry V)
    (hW : IsIsometry W) (χ : ι × α → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    1 - ‖star ((V ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ χ) ⬝ᵥ ((W ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ χ)‖ ^ 2 ≤
      diamondError (adConj V) (adConj W) ^ 2 := by
  set a := (V ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ χ
  set b := (W ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ χ
  have ha : star a ⬝ᵥ a = 1 := by
    rw [dotProduct_isometry_mulVec (hV.kronecker isIsometry_one), hχ]
  have hb : star b ⬝ᵥ b = 1 := by
    rw [dotProduct_isometry_mulVec (hW.kronecker isIsometry_one), hχ]
  have hX : traceNorm (vecMulVec χ (star χ)) ≤ 1 := by
    rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star χ), trace_vecMulVec,
      dotProduct_comm, hχ, Complex.one_re]
  have h1 := traceNorm_amplify_le_diamondNorm (adConj V - adConj W) _ hX
  rw [amplify_sub, amplify_adConj_vecMulVec, amplify_adConj_vecMulVec] at h1
  have h2 := (two_mul_sqrt_le_traceNorm_sub ha hb).trans h1
  have hε : √(1 - ‖star a ⬝ᵥ b‖ ^ 2) ≤ diamondError (adConj V) (adConj W) := by
    unfold diamondError; linarith
  rcases le_or_gt (1 - ‖star a ⬝ᵥ b‖ ^ 2) 0 with hneg | hpos
  · exact hneg.trans (sq_nonneg _)
  · have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hε 2
    rwa [Real.sq_sqrt hpos.le] at this

end Channels

end NLQC.Core
