module

public import NLQC.Math.LinearAlgebra.TraceDistance
public import NLQC.Math.LinearAlgebra.ResidualSpectralCutoff

@[expose] public section

/-!
# Trace-norm and Schmidt-mass inequalities

Matrix inequalities for the Schmidt-tail lemma, stated for arbitrary
finite index types. Norms `‖·‖` are Frobenius norms, `opNorm` is the operator
norm and `traceNorm` the trace norm (`NLQC`).

* `traceNorm_conjTranspose_mul_le`, `traceNorm_gram_sub_le`: Hölder for
  `A† B` and the Gram difference `‖A†A − B†B‖₁ ≤ ‖A − B‖ (‖A‖ + ‖B‖)`.
* `opNorm_map_star`: entrywise conjugation preserves the operator norm.
* `blockContract T X = ∑ T_{jj'} X_{(j,·),(j',·)}` and
  `traceNorm_blockContract_le`: `‖blockContract T X‖₁ ≤ ‖T‖_∞ ‖X‖₁`.
* `re_trace_projection_mul_le`: the projection test
  `Re Tr(P A) ≤ ‖A‖₁/2 + Re Tr(A)/2`.
* Ky Fan sums as `schmidtMass`: `schmidtMass_eq_of_gram`,
  `schmidtMass_conjTranspose`, `schmidtMass_le_sum_of_gram` (convexity), and
  `exists_projection_schmidtMass` (a projection attaining the Ky Fan sum).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Matrix.Norms.Frobenius Kronecker ComplexOrder

variable {m n p ι : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype ι]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq ι]

section TraceNorm

omit [DecidableEq m] in
/-- Hölder's inequality `‖A† B‖₁ ≤ ‖A‖_F ‖B‖_F`. -/
theorem traceNorm_conjTranspose_mul_le (A B : Matrix m n ℂ) :
    traceNorm (Aᴴ * B) ≤ ‖A‖ * ‖B‖ := by
  apply traceNorm_le
  intro C hC
  rw [← frobInner_mul_left A C B]
  calc ‖frobInner (A * C) B‖ ≤ ‖A * C‖ * ‖B‖ := norm_frobInner_le _ _
    _ ≤ (‖A‖ * 1) * ‖B‖ := by
        gcongr
        exact (frobNorm_mul_le' A C).trans (by gcongr)
    _ = ‖A‖ * ‖B‖ := by rw [mul_one]

omit [DecidableEq m] in
/-- Gram matrices of nearby matrices are close in trace norm. -/
theorem traceNorm_gram_sub_le (A B : Matrix m n ℂ) :
    traceNorm (Aᴴ * A - Bᴴ * B) ≤ ‖A - B‖ * (‖A‖ + ‖B‖) := by
  have h : Aᴴ * A - Bᴴ * B = Aᴴ * (A - B) + (A - B)ᴴ * B := by
    rw [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [h]
  calc _ ≤ traceNorm (Aᴴ * (A - B)) + traceNorm ((A - B)ᴴ * B) := traceNorm_add_le _ _
    _ ≤ ‖A‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ :=
        add_le_add (traceNorm_conjTranspose_mul_le _ _) (traceNorm_conjTranspose_mul_le _ _)
    _ = _ := by ring

end TraceNorm

section OperatorNorm

omit [DecidableEq m] in
private theorem opNorm_map_star_le (A : Matrix m n ℂ) : opNorm (A.map star) ≤ opNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg A) fun x => ?_
  have hx : (A.map star) *ᵥ WithLp.ofLp x = star (A *ᵥ star (WithLp.ofLp x)) := by
    ext i
    simp [mulVec, dotProduct, star_sum, mul_comm]
  have hn (v : n → ℂ) : ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ n)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ := by
    simp [EuclideanSpace.norm_eq]
  have hm (v : m → ℂ) : ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ m)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ m)‖ := by
    simp [EuclideanSpace.norm_eq]
  rw [toCLM_apply, hx, hm]
  have h := norm_toCLM_le A (WithLp.toLp 2 (star (WithLp.ofLp x)))
  rw [toCLM_apply, hn] at h
  simpa using h

omit [DecidableEq m] in
/-- Entrywise conjugation preserves the operator norm. -/
theorem opNorm_map_star (A : Matrix m n ℂ) : opNorm (A.map star) = opNorm A := by
  refine le_antisymm (opNorm_map_star_le A) ?_
  have h := opNorm_map_star_le (A.map star)
  rwa [Matrix.map_map, show (star ∘ star : ℂ → ℂ) = id from funext star_star,
    Matrix.map_id] at h

end OperatorNorm

section Contraction

/-- The blocks of `X` weighted by `T`: `∑_{j,j'} T_{jj'} X_{(j,·),(j',·)}`. -/
def blockContract (T : Matrix ι ι ℂ) (X : Matrix (ι × n) (ι × n) ℂ) : Matrix n n ℂ :=
  of fun l l' => ∑ j, ∑ j', T j j' * X (j, l) (j', l')

omit [DecidableEq n] [DecidableEq ι] in
theorem frobInner_blockContract (B : Matrix n n ℂ) (T : Matrix ι ι ℂ)
    (X : Matrix (ι × n) (ι × n) ℂ) :
    frobInner B (blockContract T X) = frobInner (T.map star ⊗ₖ B) X := by
  simp only [frobInner, blockContract, of_apply, kroneckerMap_apply, map_apply,
    Fintype.sum_prod_type, Finset.mul_sum, star_mul', star_star]
  calc _ = ∑ l, ∑ j, ∑ l', ∑ j', star (B l l') * (T j j' * X (j, l) (j', l')) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ l', ∑ j', star (B l l') * (T j j' * X (j, l) (j', l')) := Finset.sum_comm
    _ = ∑ j, ∑ l, ∑ j', ∑ l', star (B l l') * (T j j' * X (j, l) (j', l')) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun l' _ => by ring

/-- The block contraction costs the operator norm of the weights. -/
theorem traceNorm_blockContract_le (T : Matrix ι ι ℂ) (X : Matrix (ι × n) (ι × n) ℂ) :
    traceNorm (blockContract T X) ≤ opNorm T * traceNorm X := by
  apply traceNorm_le
  intro B hB
  rw [frobInner_blockContract]
  refine (norm_frobInner_le_opNorm_mul_traceNorm X _).trans
    (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg X))
  calc opNorm (T.map star ⊗ₖ B) ≤ opNorm (T.map star) * opNorm B := opNorm_kronecker_le _ _
    _ ≤ opNorm T * 1 := by rw [opNorm_map_star]; gcongr; exact opNorm_nonneg _
    _ = opNorm T := mul_one _

end Contraction

section Projection

/-- The projection test without a trace condition:
`Re Tr(P A) ≤ ‖A‖₁/2 + Re Tr(A)/2` for an orthogonal projection `P`. -/
theorem re_trace_projection_mul_le {P A : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) : (P * A).trace.re ≤ traceNorm A / 2 + A.trace.re / 2 := by
  have h := norm_frobInner_le_traceNorm A (P + P - 1)
    (isIsometry_projection_reflection hP hPP).opNorm_le_one
  have he : frobInner (P + P - 1) A = 2 * (P * A).trace - A.trace := by
    rw [frobInner_eq_trace, conjTranspose_sub, conjTranspose_add, hP.eq, conjTranspose_one,
      Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, trace_sub, trace_add]
    ring
  rw [he] at h
  have h2 := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at h2
  linarith

end Projection

section KyFan

omit [DecidableEq n] [DecidableEq p] in
/-- The Schmidt weights depend only on the Gram matrix `M M†`. -/
theorem schmidtWeights_eq_of_gram {M : Matrix m n ℂ} {N : Matrix m p ℂ}
    (h : M * Mᴴ = N * Nᴴ) : schmidtWeights M = schmidtWeights N := by
  have key : ∀ (A B : Matrix m m ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.eigenvalues = hB.eigenvalues := by
    rintro A B hA hB rfl; rfl
  exact key _ _ _ _ h

omit [DecidableEq n] [DecidableEq p] in
theorem schmidtMass_eq_of_gram (K : ℕ) {M : Matrix m n ℂ} {N : Matrix m p ℂ}
    (h : M * Mᴴ = N * Nᴴ) : schmidtMass K M = schmidtMass K N := by
  rw [schmidtMass, schmidtMass, schmidtWeights_eq_of_gram h]

omit [DecidableEq n] in
/-- A rank-`K` test matrix sees at most the top-`K` Schmidt mass. -/
theorem norm_frobInner_le_mul_sqrt_schmidtMass {K : ℕ} (M W : Matrix m n ℂ)
    (hrank : W.rank ≤ K) : ‖frobInner W M‖ ≤ ‖W‖ * Real.sqrt (schmidtMass K M) := by
  rcases eq_or_ne W 0 with rfl | hW
  · simp [frobInner]
  have hpos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  set c : ℂ := ((‖W‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c • W‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']
  have hcr : (c • W).rank ≤ K := by
    rw [show c • W = (c • (1 : Matrix m m ℂ)) * W by rw [Matrix.smul_mul, Matrix.one_mul]]
    exact (Matrix.rank_mul_le_right _ _).trans hrank
  have h := norm_frobInner_sq_le_schmidtMass M (c • W) hc hcr
  rw [frobInner_smul_left, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)] at h
  have h' : ‖W‖⁻¹ * ‖frobInner W M‖ ≤ Real.sqrt (schmidtMass K M) :=
    Real.le_sqrt_of_sq_le h
  calc ‖frobInner W M‖ = ‖W‖ * (‖W‖⁻¹ * ‖frobInner W M‖) := by field_simp
    _ ≤ ‖W‖ * Real.sqrt (schmidtMass K M) := by gcongr

private theorem schmidtMass_conjTranspose_le (K : ℕ) (M : Matrix m n ℂ) :
    schmidtMass K Mᴴ ≤ schmidtMass K M := by
  rcases (schmidtMass_nonneg K Mᴴ).eq_or_lt with h0 | hpos
  · rw [← h0]; exact schmidtMass_nonneg K M
  obtain ⟨W, hW, hWr, hWi⟩ := exists_schmidt_truncation Mᴴ K hpos
  have he : frobInner Wᴴ M = star (frobInner W Mᴴ) := by
    simp only [frobInner, conjTranspose_apply, star_star, star_sum, star_mul']
    rw [Finset.sum_comm]
  have h := norm_frobInner_sq_le_schmidtMass (K := K) M Wᴴ
    (by rw [Matrix.frobenius_norm_conjTranspose, hW]) (by rwa [Matrix.rank_conjTranspose])
  rwa [he, norm_star, hWi, norm_complex_sqrt_sq hpos.le] at h

/-- The Ky Fan sums of `M M†` and `M† M` agree. -/
theorem schmidtMass_conjTranspose (K : ℕ) (M : Matrix m n ℂ) :
    schmidtMass K Mᴴ = schmidtMass K M := by
  refine le_antisymm (schmidtMass_conjTranspose_le K M) ?_
  simpa using schmidtMass_conjTranspose_le K Mᴴ

omit [DecidableEq n] [DecidableEq p] [DecidableEq ι] in
/-- **Convexity of Ky Fan sums.** If `∑_y Z_y Z_y† = R R†`, the top-`K` Schmidt
mass of `R` is at most the sum of those of the `Z_y`. -/
theorem schmidtMass_le_sum_of_gram (K : ℕ) (R : Matrix m p ℂ) (Z : ι → Matrix m n ℂ)
    (h : ∑ y, Z y * (Z y)ᴴ = R * Rᴴ) : schmidtMass K R ≤ ∑ y, schmidtMass K (Z y) := by
  classical
  let Zt : Matrix m (ι × n) ℂ := of fun r q => Z q.1 r q.2
  have hg : Zt * Ztᴴ = R * Rᴴ := by
    rw [← h]
    ext r r'
    simp [Zt, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [← schmidtMass_eq_of_gram K hg]
  rcases (schmidtMass_nonneg K Zt).eq_or_lt with h0 | hpos
  · rw [← h0]; exact Finset.sum_nonneg fun y _ => schmidtMass_nonneg _ _
  obtain ⟨X, hX, hXr, hXi⟩ := exists_schmidt_truncation Zt K hpos
  let Xb : ι → Matrix m n ℂ := fun y => of fun r l => X r (y, l)
  have hrank : ∀ y, (Xb y).rank ≤ K := by
    intro y
    have : Xb y = X * of fun (q : ι × n) (l : n) => if q = (y, l) then (1 : ℂ) else 0 := by
      ext r l
      simp [Xb, Matrix.mul_apply]
    rw [this]
    exact (Matrix.rank_mul_le_left _ _).trans hXr
  have hsplit : frobInner X Zt = ∑ y, frobInner (Xb y) (Z y) := by
    simp only [frobInner, Fintype.sum_prod_type, Xb, Zt, of_apply]
    rw [Finset.sum_comm]
  have hnorm : ∑ y, ‖Xb y‖ ^ 2 = 1 := by
    have h1 : ‖X‖ ^ 2 = 1 := by rw [hX, one_pow]
    rw [frobNorm_sq, Fintype.sum_congr _ _ fun r => Fintype.sum_prod_type _] at h1
    rw [← h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [frobNorm_sq]; rfl
  have hsq : schmidtMass K Zt ≤ (∑ y, ‖Xb y‖ * Real.sqrt (schmidtMass K (Z y))) ^ 2 := by
    have h1 : ‖frobInner X Zt‖ ≤ ∑ y, ‖Xb y‖ * Real.sqrt (schmidtMass K (Z y)) := by
      rw [hsplit]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ =>
        norm_frobInner_le_mul_sqrt_schmidtMass _ _ (hrank y))
    rw [hXi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    calc schmidtMass K Zt = Real.sqrt (schmidtMass K Zt) ^ 2 := (Real.sq_sqrt hpos.le).symm
      _ ≤ _ := by gcongr
  refine hsq.trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [hnorm, one_mul]
  exact (Finset.sum_congr rfl fun y _ => Real.sq_sqrt (schmidtMass_nonneg K (Z y))).le

/-- An orthogonal projection of rank at most `K` attains the Ky Fan sum of the
Gram matrix `Z† Z`. -/
theorem exists_projection_schmidtMass (K : ℕ) (Z : Matrix m n ℂ) :
    ∃ P : Matrix n n ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace.re ≤ K ∧
      schmidtMass K Z = (P * (Zᴴ * Z)).trace.re := by
  rw [← schmidtMass_conjTranspose]
  have hG := isHermitian_mul_conjTranspose_self Zᴴ
  obtain ⟨S, hS, hsum⟩ := exists_topWeightMass_support K (schmidtWeights Zᴴ)
  set U : Matrix n n ℂ := (hG.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hG.eigenvectorUnitary
  set D : Matrix n n ℂ := diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  have hDD : D * D = D := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
  have hspec : Zᴴ * Zᴴᴴ = U * diagonal (fun i => (schmidtWeights Zᴴ i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hG.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨cutoffProjection U S, ?_, ?_, ?_, ?_⟩
  · exact conjTranspose_cutoffProjection U S
  · simp only [cutoffProjection]
    calc U * D * Uᴴ * (U * D * Uᴴ) = U * (D * (Uᴴ * U) * D) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hU, Matrix.mul_one, hDD, Matrix.mul_assoc]
  · rw [cutoffProjection, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
    simp only [Complex.re_sum]
    calc ∑ i, (if i ∈ S then (1 : ℂ) else 0).re = (S.card : ℝ) := by
          simp [apply_ite Complex.re]
      _ ≤ K := by exact_mod_cast hS
  · rw [schmidtMass, hsum]
    have hZ : Zᴴ * Z = Zᴴ * Zᴴᴴ := by rw [conjTranspose_conjTranspose]
    set Λ : Matrix n n ℂ := diagonal fun i => (schmidtWeights Zᴴ i : ℂ)
    have hc : cutoffProjection U S * (U * Λ * Uᴴ) = U * (D * Λ) * Uᴴ := by
      calc cutoffProjection U S * (U * Λ * Uᴴ) = U * (D * (Uᴴ * U) * Λ) * Uᴴ := by
            simp only [cutoffProjection, D, Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one]
    rw [hZ, hspec, hc, trace_mul_cycle, hU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal, Complex.re_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp [hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [hx]

end KyFan

end NLQC.Core
