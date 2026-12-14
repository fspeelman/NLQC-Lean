module

public import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.BlockDiagonal
public import NLQC.Math.VonNeumann
public import NLQC.Math.LinearAlgebra.Bipartite
public import NLQC.Core.Entropy.PartialTrace

@[expose] public section

/-!
# Von Neumann entropy: bridge to `PaperLib` and `TauCeti`

`NLQC.Math.vonNeumannEntropy` (bits, on `Matrix n n ℂ`) agrees with
`Matrix.vonNeumannEntropy ρ / Real.log 2` (`Matrix.vonNeumannEntropyTwo`) on
Hermitian matrices (`vonNeumannEntropy_eq_matrix`). Through this bridge the
entropy inequalities of `PaperLib.InformationTheory.QuantumEntropy` and
`TauCeti.Analysis.Matrix.Entropy` hold directly for our matrices with `ptraceA`
and `ptraceB`, using only standard Lean axioms:

* `vonNeumannEntropy_submatrix`: relabelling the basis;
* `vonNeumannEntropy_kronecker`: additivity on product states;
* `vonNeumannEntropy_conj_isometry`: invariance under isometries `ρ ↦ V ρ V†`;
* `vonNeumannEntropy_pure`, `vonNeumannEntropy_ptraceA_pure`: pure states;
* `vonNeumannEntropy_subadditive`: subadditivity;
* `vonNeumannEntropy_ssa`: strong subadditivity (`Matrix.IsDensityMatrix.strongSubadditivity`).
-/

namespace NLQC.Entropy

open Matrix NLQC NLQC.Math
open scoped Kronecker ComplexOrder

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype p] [DecidableEq p]

/-- A density matrix: positive semidefinite with unit trace. -/
structure IsDensity (ρ : Matrix n n ℂ) : Prop where
  psd : ρ.PosSemidef
  trace_eq : ρ.trace = 1

omit [DecidableEq n] in
theorem IsDensity.isDensityMatrix {ρ : Matrix n n ℂ} (h : IsDensity ρ) :
    ρ.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨h.psd, h.trace_eq⟩

omit [DecidableEq n] in
theorem isDensity_of_isDensityMatrix {ρ : Matrix n n ℂ} (h : ρ.IsDensityMatrix) :
    IsDensity ρ :=
  let ⟨h1, h2⟩ := Matrix.isDensityMatrix_iff.mp h
  ⟨h1, h2⟩

/-- **The bridge**: in bits, `NLQC.Math.vonNeumannEntropy ρ = ρ.vonNeumannEntropy / ln 2`. -/
theorem vonNeumannEntropy_eq_matrix {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    NLQC.Math.vonNeumannEntropy ρ = Matrix.vonNeumannEntropy ρ / Real.log 2 := by
  rw [NLQC.Math.vonNeumannEntropy_of_isHermitian hρ, hρ.vonNeumannEntropy_eq_sum_negMulLog]

theorem vonNeumannEntropy_eq_two {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    NLQC.Math.vonNeumannEntropy ρ = Matrix.vonNeumannEntropyTwo ρ := by
  rw [vonNeumannEntropy_eq_matrix hρ, Matrix.vonNeumannEntropyTwo_def]

/-! ## Partial traces and density-matrix closure -/

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
theorem ptraceA_eq_partialTraceLeft (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceA m n ρ = ρ.partialTraceLeft := by
  ext i j
  simp [ptraceA_apply, Matrix.partialTraceLeft_apply]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem ptraceB_eq_partialTraceRight (ρ : Matrix (m × n) (m × n) ℂ) :
    ptraceB m n ρ = ρ.partialTraceRight := by
  ext i j
  simp [ptraceB_apply, Matrix.partialTraceRight_apply]

omit [DecidableEq n] [DecidableEq m] in
theorem IsDensity.ptraceA {ρ : Matrix (m × n) (m × n) ℂ} (h : IsDensity ρ) :
    IsDensity (ptraceA m n ρ) := by
  rw [ptraceA_eq_partialTraceLeft]
  exact isDensity_of_isDensityMatrix h.isDensityMatrix.partialTraceLeft

omit [DecidableEq n] [DecidableEq m] in
theorem IsDensity.ptraceB {ρ : Matrix (m × n) (m × n) ℂ} (h : IsDensity ρ) :
    IsDensity (ptraceB m n ρ) := by
  rw [ptraceB_eq_partialTraceRight]
  exact isDensity_of_isDensityMatrix h.isDensityMatrix.partialTraceRight

omit [DecidableEq n] [DecidableEq m] in
theorem IsDensity.submatrix {ρ : Matrix n n ℂ} (h : IsDensity ρ) (e : m ≃ n) :
    IsDensity (ρ.submatrix e e) := by
  refine ⟨h.psd.submatrix e, ?_⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e _ (fun i => ρ i i) (fun _ => rfl)]
  exact h.trace_eq

/-- Relabelling the basis does not change the entropy. -/
theorem vonNeumannEntropy_submatrix {ρ : Matrix n n ℂ} (h : IsDensity ρ) (e : m ≃ n) :
    NLQC.Math.vonNeumannEntropy (ρ.submatrix e e) = NLQC.Math.vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_two (h.submatrix e).psd.isHermitian,
    vonNeumannEntropy_eq_two h.psd.isHermitian,
    Matrix.vonNeumannEntropyTwo_submatrix_equiv e ρ]

/-- **Subadditivity**: `S(AB) ≤ S(A) + S(B)`. -/
theorem vonNeumannEntropy_subadditive {ρ : Matrix (m × n) (m × n) ℂ} (h : IsDensity ρ) :
    NLQC.Math.vonNeumannEntropy ρ ≤
      NLQC.Math.vonNeumannEntropy (ptraceB m n ρ) + NLQC.Math.vonNeumannEntropy (ptraceA m n ρ) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [vonNeumannEntropy_eq_matrix h.psd.isHermitian,
    vonNeumannEntropy_eq_matrix h.ptraceB.psd.isHermitian,
    vonNeumannEntropy_eq_matrix h.ptraceA.psd.isHermitian,
    ptraceB_eq_partialTraceRight, ptraceA_eq_partialTraceLeft, ← add_div]
  exact div_le_div_of_nonneg_right
    (h.psd.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft h.trace_eq) hl.le

/-- **Strong subadditivity** (`PaperLib`'s `Matrix.IsDensityMatrix.strongSubadditivity`): for `ρ` on
`m × (n × p)`, `S(ABC) + S(B) ≤ S(AB) + S(BC)`. -/
theorem vonNeumannEntropy_ssa {ρ : Matrix (m × (n × p)) (m × (n × p)) ℂ} (h : IsDensity ρ) :
    NLQC.Math.vonNeumannEntropy ρ + NLQC.Math.vonNeumannEntropy (ptraceB n p (ptraceA m (n × p) ρ)) ≤
      NLQC.Math.vonNeumannEntropy (ptraceB (m × n) p
        (ρ.submatrix (Equiv.prodAssoc m n p) (Equiv.prodAssoc m n p))) +
      NLQC.Math.vonNeumannEntropy (ptraceA m (n × p) ρ) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := h.isDensityMatrix.strongSubadditivity
  have hAB : IsDensity (ptraceB (m × n) p
      (ρ.submatrix (Equiv.prodAssoc m n p) (Equiv.prodAssoc m n p))) :=
    (h.submatrix (Equiv.prodAssoc m n p)).ptraceB
  rw [vonNeumannEntropy_eq_matrix h.psd.isHermitian,
    vonNeumannEntropy_eq_matrix h.ptraceA.ptraceB.psd.isHermitian,
    vonNeumannEntropy_eq_matrix hAB.psd.isHermitian,
    vonNeumannEntropy_eq_matrix h.ptraceA.psd.isHermitian,
    ptraceB_eq_partialTraceRight, ptraceA_eq_partialTraceLeft,
    ptraceB_eq_partialTraceRight, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h1 hl.le

omit [DecidableEq n] [DecidableEq m] in
theorem IsDensity.kronecker {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : IsDensity (ρ ⊗ₖ σ) := by
  refine ⟨hρ.psd.kronecker hσ.psd, ?_⟩
  rw [Matrix.trace_kronecker, hρ.trace_eq, hσ.trace_eq, mul_one]

/-- **Additivity on product states**: `S(ρ ⊗ σ) = S(ρ) + S(σ)`. -/
theorem vonNeumannEntropy_kronecker {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) :
    NLQC.Math.vonNeumannEntropy (ρ ⊗ₖ σ) =
      NLQC.Math.vonNeumannEntropy ρ + NLQC.Math.vonNeumannEntropy σ := by
  set U : Matrix m m ℂ := (hρ.psd.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  set V : Matrix n n ℂ := (hσ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hρ.psd.isHermitian.eigenvectorUnitary.2
  have hV : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hσ.psd.isHermitian.eigenvectorUnitary.2
  have hUV : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  set dρ := hρ.psd.isHermitian.eigenvalues
  set dσ := hσ.psd.isHermitian.eigenvalues
  have hρ_eq : ρ = U * diagonal (fun i => (dρ i : ℂ)) * Uᴴ := by
    simpa [U, dρ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hρ.psd.isHermitian.spectral_theorem
  have hσ_eq : σ = V * diagonal (fun j => (dσ j : ℂ)) * Vᴴ := by
    simpa [V, dσ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hσ.psd.isHermitian.spectral_theorem
  have hprod : ρ ⊗ₖ σ =
      (U ⊗ₖ V) * diagonal (fun p : m × n => ((dρ p.1 * dσ p.2 : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    have hdiag : diagonal (fun i => (dρ i : ℂ)) ⊗ₖ diagonal (fun j => (dσ j : ℂ)) =
        diagonal (fun p : m × n => ((dρ p.1 * dσ p.2 : ℝ) : ℂ)) := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [kronecker_apply, diagonal_apply, Prod.mk.injEq, Complex.ofReal_mul]
      split_ifs <;> simp_all
    rw [conjTranspose_kronecker, ← hdiag, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← hρ_eq, ← hσ_eq]
  have hsumρ : ∑ i, dρ i = 1 := by
    have h1 := hρ.psd.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq] at h1
    apply Complex.ofReal_injective
    simpa [dρ, Complex.ofReal_sum] using h1.symm
  have hsumσ : ∑ j, dσ j = 1 := by
    have h1 := hσ.psd.isHermitian.trace_eq_sum_eigenvalues
    rw [hσ.trace_eq] at h1
    apply Complex.ofReal_injective
    simpa [dσ, Complex.ofReal_sum] using h1.symm
  have hent := Matrix.vonNeumannEntropy_eq_sum_negMulLog_of_conjTranspose_mul_diagonal
    (𝕜 := ℂ) hUV (fun p : m × n => dρ p.1 * dσ p.2)
  rw [vonNeumannEntropy_eq_matrix (hρ.kronecker hσ).psd.isHermitian,
    vonNeumannEntropy_eq_matrix hρ.psd.isHermitian,
    vonNeumannEntropy_eq_matrix hσ.psd.isHermitian,
    hprod, show ((U ⊗ₖ V) * diagonal (fun p : m × n => ((dρ p.1 * dσ p.2 : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ)
      = (U ⊗ₖ V) * diagonal (fun p : m × n => (RCLike.ofReal (dρ p.1 * dσ p.2) : ℂ)) * (U ⊗ₖ V)ᴴ
      from rfl, hent,
    hρ.psd.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    hσ.psd.isHermitian.vonNeumannEntropy_eq_sum_negMulLog, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hsumρ, hsumσ, one_mul]
  rfl

/-! ## Pure states and isometries -/

omit [Fintype n] [DecidableEq n] in
theorem vecMulVec_eq_pureVecDensity (v : n → ℂ) :
    vecMulVec v (star v) = Matrix.pureVecDensity v := by
  ext i j
  simp [vecMulVec_apply, Matrix.pureVecDensity_apply]

omit [DecidableEq n] in
theorem sum_norm_sq_of_isUnitVector {v : n → ℂ} (hv : IsUnitVector v) :
    ∑ i, ‖v i‖ ^ 2 = 1 := by
  simpa [IsUnitVector, Complex.normSq_eq_norm_sq] using hv

omit [DecidableEq n] in
theorem IsDensity.vecMulVec {v : n → ℂ} (hv : IsUnitVector v) :
    IsDensity (Matrix.vecMulVec v (star v)) := by
  rw [vecMulVec_eq_pureVecDensity]
  exact isDensity_of_isDensityMatrix (Matrix.isDensityMatrix_pureVecDensity (sum_norm_sq_of_isUnitVector hv))

/-- A pure state has zero entropy. -/
theorem vonNeumannEntropy_pure {v : n → ℂ} (hv : IsUnitVector v) :
    NLQC.Math.vonNeumannEntropy (vecMulVec v (star v)) = 0 := by
  have hd := IsDensity.vecMulVec hv
  rw [vonNeumannEntropy_eq_two hd.psd.isHermitian, vecMulVec_eq_pureVecDensity,
    Matrix.vonNeumannEntropyTwo_pureVecDensity (sum_norm_sq_of_isUnitVector hv)]

/-- The two marginals of a pure state have equal entropy. -/
theorem vonNeumannEntropy_ptraceA_pure {v : m × n → ℂ} (hv : IsUnitVector v) :
    NLQC.Math.vonNeumannEntropy (ptraceA m n (vecMulVec v (star v))) =
      NLQC.Math.vonNeumannEntropy (ptraceB m n (vecMulVec v (star v))) := by
  have hd := IsDensity.vecMulVec hv
  rw [vonNeumannEntropy_eq_two hd.ptraceA.psd.isHermitian,
    vonNeumannEntropy_eq_two hd.ptraceB.psd.isHermitian,
    ptraceA_eq_partialTraceLeft, ptraceB_eq_partialTraceRight,
    vecMulVec_eq_pureVecDensity,
    Matrix.vonNeumannEntropyTwo_partialTraceRight_pureVecDensity v]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem vecMulVec_mulVec (W : Matrix m n ℂ) (v : n → ℂ) :
    vecMulVec (W *ᵥ v) (star (W *ᵥ v)) = W * vecMulVec v (star v) * Wᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq m] in
theorem isUnitVector_mulVec {W : Matrix m n ℂ} (hW : Wᴴ * W = 1) {v : n → ℂ}
    (hv : IsUnitVector v) : IsUnitVector (W *ᵥ v) := by
  unfold IsUnitVector at hv ⊢
  have key : ∀ u : m → ℂ, ((∑ e, Complex.normSq (u e) : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    push_cast
    simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have key' : ∀ u : n → ℂ, ((∑ e, Complex.normSq (u e) : ℝ) : ℂ) = star u ⬝ᵥ u := by
    intro u
    push_cast
    simp only [dotProduct, Pi.star_apply, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  apply Complex.ofReal_injective
  rw [key, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hW, vecMul_one, ← key', hv]

omit [DecidableEq m] in
theorem IsDensity.conj_isometry {ρ : Matrix n n ℂ} (h : IsDensity ρ) {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) : IsDensity (V * ρ * Vᴴ) := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.mul_assoc] using h.psd.mul_mul_conjTranspose_same V
  · rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one, h.trace_eq]

/-- **Isometries preserve entropy**: `S(V ρ V†) = S(ρ)` for `V†V = 1`. -/
theorem vonNeumannEntropy_conj_isometry {ρ : Matrix n n ℂ} (h : IsDensity ρ) {V : Matrix m n ℂ}
    (hV : Vᴴ * V = 1) :
    NLQC.Math.vonNeumannEntropy (V * ρ * Vᴴ) = NLQC.Math.vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_matrix (h.conj_isometry hV).psd.isHermitian,
    vonNeumannEntropy_eq_matrix h.psd.isHermitian,
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hV]

end NLQC.Entropy
