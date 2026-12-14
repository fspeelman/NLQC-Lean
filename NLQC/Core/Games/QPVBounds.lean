module

public import NLQC.Core.Games.BroadcastReductions
public import NLQC.Core.Protocols.FidelityBounds

@[expose] public section

/-!
# LOSQC error bounds from the uncertainty relation
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Kronecker products, trace norms and root fidelities -/

section Kronecker

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
theorem frobInner_kronecker (A B : Matrix m m ℂ) (C D : Matrix n n ℂ) :
    frobInner (A ⊗ₖ C) (B ⊗ₖ D) = frobInner A B * frobInner C D := by
  rw [frobInner_eq_trace, frobInner_eq_trace, frobInner_eq_trace, conjTranspose_kronecker,
    ← mul_kronecker_mul, trace_kronecker]

/-- `‖A‖₁ ‖B‖₁ ≤ ‖A ⊗ B‖₁`. -/
theorem traceNorm_mul_le_traceNorm_kronecker (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    traceNorm A * traceNorm B ≤ traceNorm (A ⊗ₖ B) := by
  obtain ⟨W, hW, hWA⟩ := exists_contraction_traceNorm A
  obtain ⟨W', hW', hWB⟩ := exists_contraction_traceNorm B
  have hop : opNorm (W ⊗ₖ W') ≤ 1 := (opNorm_kronecker_le W W').trans
    (by nlinarith [opNorm_nonneg W, opNorm_nonneg W'])
  have h := norm_frobInner_le_traceNorm (A ⊗ₖ B) _ hop
  rw [frobInner_kronecker, hWA, hWB, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (traceNorm_nonneg A) (traceNorm_nonneg B))] at h
  exact h

theorem msqrt_eq_of_mul_self {ρ R : Matrix m m ℂ} (hR : R.PosSemidef) (h : R * R = ρ) :
    msqrt ρ = R := by
  have hρ : (0 : Matrix m m ℂ) ≤ ρ := by
    rw [← h, Matrix.nonneg_iff_posSemidef]
    simpa [hR.isHermitian.eq] using posSemidef_conjTranspose_mul_self R
  have hR0 : (0 : Matrix m m ℂ) ≤ R := Matrix.nonneg_iff_posSemidef.mpr hR
  rw [← CFC.sqrt_unique h hR0, CFC.sqrt_eq_real_sqrt ρ hρ, cfcₙ_eq_cfc]
  rfl

theorem msqrt_kronecker {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) : msqrt (ρ ⊗ₖ σ) = msqrt ρ ⊗ₖ msqrt σ :=
  msqrt_eq_of_mul_self (msqrt_psd.kronecker msqrt_psd) (by
    rw [← mul_kronecker_mul, msqrt_mul_self hρ, msqrt_mul_self hσ])

/-- **Root fidelity is supermultiplicative**: `F(ρ, ρ') F(σ, σ') ≤ F(ρ ⊗ σ, ρ' ⊗ σ')`. -/
theorem mul_rootFidelity_le_kronecker {ρ ρ' : Matrix m m ℂ} {σ σ' : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hρ' : ρ'.PosSemidef) (hσ : σ.PosSemidef) (hσ' : σ'.PosSemidef) :
    rootFidelity ρ ρ' * rootFidelity σ σ' ≤ rootFidelity (ρ ⊗ₖ σ) (ρ' ⊗ₖ σ') := by
  unfold rootFidelity
  rw [msqrt_kronecker hρ hσ, msqrt_kronecker hρ' hσ', ← mul_kronecker_mul]
  exact traceNorm_mul_le_traceNorm_kronecker _ _

end Kronecker

/-! ### The product lemma `Lem:prod-norm`, corrected -/

section ProdNorm

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `|j⟩ ↦ |j⟩|w⟩`. -/
def kronColR (w : n → ℂ) : Matrix (m × n) m ℂ := of fun p j => if p.1 = j then w p.2 else 0

/-- `|j⟩ ↦ |w⟩|j⟩`. -/
def kronColL (w : m → ℂ) : Matrix (m × n) n ℂ := of fun p j => if p.2 = j then w p.1 else 0

omit [Fintype n] [DecidableEq n] in
theorem kronColR_conj (X : Matrix m m ℂ) (w : n → ℂ) :
    kronColR w * X * (kronColR w)ᴴ = X ⊗ₖ vecMulVec w (star w) := by
  ext p q
  simp [kronColR, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, ite_mul,
    apply_ite (starRingEnd ℂ), mul_ite]
  ring

omit [Fintype m] [DecidableEq m] in
theorem kronColL_conj (X : Matrix n n ℂ) (w : m → ℂ) :
    kronColL w * X * (kronColL w)ᴴ = vecMulVec w (star w) ⊗ₖ X := by
  ext p q
  simp [kronColL, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply, ite_mul,
    apply_ite (starRingEnd ℂ), mul_ite]
  ring

omit [DecidableEq n] in
theorem kronColR_gram (w : n → ℂ) :
    (kronColR (m := m) w)ᴴ * kronColR w = (star w ⬝ᵥ w) • (1 : Matrix m m ℂ) := by
  ext j j'
  by_cases h : j = j'
  · subst h
    simp [kronColR, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, dotProduct,
      ite_mul, mul_comm]
  · simp [kronColR, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, h, Ne.symm h,
      mul_ite]

omit [DecidableEq m] in
theorem kronColL_gram (w : m → ℂ) :
    (kronColL (n := n) w)ᴴ * kronColL w = (star w ⬝ᵥ w) • (1 : Matrix n n ℂ) := by
  ext j j'
  by_cases h : j = j'
  · subst h
    simp [kronColL, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, dotProduct,
      ite_mul, mul_comm]
  · simp [kronColL, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, h, Ne.symm h,
      mul_ite]

omit [DecidableEq m] in
theorem dot_self_eq_re (w : m → ℂ) :
    star w ⬝ᵥ w = ((star w ⬝ᵥ w).re : ℂ) ∧ 0 ≤ (star w ⬝ᵥ w).re := by
  have h := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)
  exact ⟨Complex.ext rfl (by simp [← h.2]), h.1⟩

/-- A matrix with `L† L = c 1` has `‖L‖² ≤ c`. -/
theorem opNorm_sq_le_of_gram {k l : Type} [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] {L : Matrix k l ℂ} {c : ℝ} (hc : 0 ≤ c) (h : Lᴴ * L = (c : ℂ) • 1) :
    opNorm L ^ 2 ≤ c := by
  have := opNorm_le_of_conjTranspose_mul_self_le L (Real.sqrt_nonneg c) (by
    rw [h, Real.sq_sqrt hc, ← Complex.coe_smul, sub_self]
    exact PosSemidef.zero)
  calc opNorm L ^ 2 ≤ √c ^ 2 := pow_le_pow_left₀ (opNorm_nonneg _) this 2
    _ = c := Real.sq_sqrt hc

/-- `‖L X L†‖₁ ≤ c ‖X‖₁` when `L† L = c 1`. -/
theorem traceNorm_conj_le_of_gram {k l : Type} [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] {L : Matrix k l ℂ} {c : ℝ} (hc : 0 ≤ c) (h : Lᴴ * L = (c : ℂ) • 1)
    (X : Matrix l l ℂ) : traceNorm (L * X * Lᴴ) ≤ c * traceNorm X := by
  refine (traceNorm_mul_mul_le L X Lᴴ).trans ?_
  rw [opNorm_conjTranspose]
  have := opNorm_sq_le_of_gram hc h
  nlinarith [traceNorm_nonneg X, opNorm_nonneg L]

/-- **The corrected `Lem:prod-norm`, one factor**: `‖X ⊗ σ‖₁ ≤ ‖X‖₁ Tr σ` for `σ ≥ 0`. -/
theorem traceNorm_kronecker_le (X : Matrix m m ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    traceNorm (X ⊗ₖ σ) ≤ traceNorm X * (trace σ).re := by
  obtain ⟨r, w, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hσ
  simp only [kron_sum, trace_sum, Complex.re_sum, Finset.mul_sum]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨he, hr⟩ := dot_self_eq_re (w j)
  rw [← kronColR_conj, trace_vecMulVec, dotProduct_comm, mul_comm]
  exact traceNorm_conj_le_of_gram hr (by rw [kronColR_gram, ← he]) X

/-- `‖σ ⊗ X‖₁ ≤ Tr σ ‖X‖₁` for `σ ≥ 0`. -/
theorem traceNorm_kronecker_le' {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    traceNorm (σ ⊗ₖ X) ≤ (trace σ).re * traceNorm X := by
  obtain ⟨r, w, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hσ
  simp only [sum_kron, trace_sum, Complex.re_sum, Finset.sum_mul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨he, hr⟩ := dot_self_eq_re (w j)
  rw [← kronColL_conj, trace_vecMulVec, dotProduct_comm]
  exact traceNorm_conj_le_of_gram hr (by rw [kronColL_gram, ← he]) X

/-- **The corrected `Lem:prod-norm`**: for density matrices,
`D(ρ ⊗ σ, ρ' ⊗ σ') ≤ D(ρ, ρ') + D(σ, σ')`, from
`ρ ⊗ σ - ρ' ⊗ σ' = (ρ - ρ') ⊗ σ + ρ' ⊗ (σ - σ')`. -/
theorem traceDist_kronecker_le {ρ ρ' : Matrix m m ℂ} {σ σ' : Matrix n n ℂ}
    (hρ' : ρ'.PosSemidef) (hσ : σ.PosSemidef) (hρ'1 : trace ρ' = 1) (hσ1 : trace σ = 1) :
    traceDist (ρ ⊗ₖ σ) (ρ' ⊗ₖ σ') ≤ traceDist ρ ρ' + traceDist σ σ' := by
  have hsplit : ρ ⊗ₖ σ - ρ' ⊗ₖ σ' = (ρ - ρ') ⊗ₖ σ + ρ' ⊗ₖ (σ - σ') := by
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring
  have h1 := traceNorm_kronecker_le (ρ - ρ') hσ
  have h2 := traceNorm_kronecker_le' hρ' (σ - σ')
  rw [hσ1, Complex.one_re, mul_one] at h1
  rw [hρ'1, Complex.one_re, one_mul] at h2
  unfold traceDist
  rw [hsplit]
  linarith [traceNorm_add_le ((ρ - ρ') ⊗ₖ σ) (ρ' ⊗ₖ (σ - σ'))]

/-- **`Lem:prod-norm` as printed is false**: `0 ≤ W, X, Y, Z ≤ 1` with
`‖W ⊗ X - Y ⊗ Z‖₁ > ‖W - Y‖₁ + ‖X - Z‖₁` (`W = Y = 1` on `ℂ²`, `X = 1`, `Z = 0` on `ℂ`). -/
theorem not_prod_norm : ∃ (W Y : Matrix (Fin 2) (Fin 2) ℂ) (X Z : Matrix (Fin 1) (Fin 1) ℂ),
    W.PosSemidef ∧ (1 - W).PosSemidef ∧ Y.PosSemidef ∧ (1 - Y).PosSemidef ∧
    X.PosSemidef ∧ (1 - X).PosSemidef ∧ Z.PosSemidef ∧ (1 - Z).PosSemidef ∧
    traceNorm (W - Y) + traceNorm (X - Z) < traceNorm (W ⊗ₖ X - Y ⊗ₖ Z) := by
  refine ⟨1, 1, 1, 0, PosSemidef.one, by simpa using PosSemidef.zero, PosSemidef.one,
    by simpa using PosSemidef.zero, PosSemidef.one, by simpa using PosSemidef.zero,
    PosSemidef.zero, by simpa using PosSemidef.one, ?_⟩
  rw [sub_self, kronecker_zero, sub_zero, sub_zero, traceNorm_zero, one_kronecker_one,
    PosSemidef.traceNorm_eq_trace PosSemidef.one, PosSemidef.traceNorm_eq_trace PosSemidef.one]
  simp

end ProdNorm

/-! ### Overlaps, marginals and products -/

section Marginals

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem trace_margY_cross (u v : X × Y → ℂ) : trace (margY u v) = star v ⬝ᵥ u := by
  simp only [trace, diag, margY, ptraceA_apply, vecMulVec_apply, dotProduct,
    Fintype.sum_prod_type, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Overlaps bound the root fidelity of the marginals**: `|⟨u|v⟩| ≤ F(u^X, v^X)`. -/
theorem norm_dot_le_rootFidelity_margX (u v : X × Y → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ rootFidelity (margX u u) (margX v v) := by
  have h := norm_frobInner_margY_le (W := 1) opNorm_one_le v u
  rwa [frobInner_eq_trace, conjTranspose_one, Matrix.one_mul, trace_margY_cross] at h

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem margX_swapV (u : X × Y → ℂ) : margX (swapV u) (swapV u) = margY u u := by
  ext a a'
  simp [margX, margY, swapV, vecMulVec_apply]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem margY_swapV (u : X × Y → ℂ) : margY (swapV u) (swapV u) = margX u u := by
  ext a a'
  simp [margX, margY, swapV, vecMulVec_apply]

omit [DecidableEq X] [DecidableEq Y] in
theorem star_swapV_dot_swapV (u v : X × Y → ℂ) : star (swapV u) ⬝ᵥ swapV v = star u ⬝ᵥ v := by
  simp only [swapV, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact Finset.sum_comm

/-- `|⟨u|v⟩| ≤ F(u^Y, v^Y)`. -/
theorem norm_dot_le_rootFidelity_margY (u v : X × Y → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ rootFidelity (margY u u) (margY v v) := by
  rw [← star_swapV_dot_swapV, ← margX_swapV, ← margX_swapV]
  exact norm_dot_le_rootFidelity_margX _ _

omit [DecidableEq Y] in
theorem trace_mul_margY (M : Matrix Y Y ℂ) (u : X × Y → ℂ) :
    trace (M * margY u u) = star u ⬝ᵥ (((1 : Matrix X X ℂ) ⊗ₖ M) *ᵥ u) := by
  rw [margY, trace_mul_ptraceA, ← pureState, trace_mul_pureState_eq]

omit [DecidableEq X] [DecidableEq Y] in
theorem isDensity_margX {u : X × Y → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (margX u u).PosSemidef ∧ trace (margX u u) = 1 :=
  ⟨margX_psd u, by rw [trace_margX, hu]⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem isDensity_margY {u : X × Y → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (margY u u).PosSemidef ∧ trace (margY u u) = 1 :=
  ⟨margY_psd u, by rw [trace_margY, hu]⟩

/-- For densities, `D(ρ, σ) ≤ √(1 - c²)` whenever `0 ≤ c ≤ F(ρ, σ)`. -/
theorem traceDist_le_of_le_rootFidelity {ρ σ : Matrix X X ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : trace ρ = 1) (hσ1 : trace σ = 1) {c : ℝ} (hc : 0 ≤ c)
    (hcF : c ≤ rootFidelity ρ σ) : traceDist ρ σ ≤ √(1 - c ^ 2) := by
  have hF := rootFidelity_le_sqrt hρ hσ hρ1 hσ1
  have hD : 0 ≤ traceDist ρ σ := div_nonneg (traceNorm_nonneg _) zero_le_two
  have h1 : c ^ 2 ≤ 1 - traceDist ρ σ ^ 2 := by
    have := hcF.trans hF
    have h0 : 0 ≤ 1 - traceDist ρ σ ^ 2 := by
      nlinarith [traceDist_le_one hρ hσ hρ1 hσ1]
    exact (Real.le_sqrt hc h0).mp this
  exact Real.le_sqrt_of_sq_le (by linarith)

end Marginals

section Outputs

variable {A₀ A₁ B₀ B₁ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁]
  [Fintype B₀] [DecidableEq B₀] [Fintype B₁] [DecidableEq B₁]

omit [Fintype A₀] [Fintype A₁] [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀]
  [DecidableEq B₁] in
/-- Alice's reduced state after the isometries: `x^{A₀} ⊗ v^{A₁}`. -/
theorem margX_outVec (x : A₀ × B₁ → ℂ) (v : B₀ × A₁ → ℂ) :
    margX (outVec x v) (outVec x v) = margX x x ⊗ₖ margY v v := by
  ext p q
  simp only [margX, margY, ptraceB_apply, ptraceA_apply, vecMulVec_apply, outVec,
    kroneckerMap_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype B₀] [Fintype B₁] [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀]
  [DecidableEq B₁] in
/-- Bob's reduced state after the isometries: `v^{B₀} ⊗ x^{B₁}`. -/
theorem margY_outVec (x : A₀ × B₁ → ℂ) (v : B₀ × A₁ → ℂ) :
    margY (outVec x v) (outVec x v) = margX v v ⊗ₖ margY x x := by
  ext p q
  simp only [margX, margY, ptraceB_apply, ptraceA_apply, vecMulVec_apply, outVec,
    kroneckerMap_apply, Fintype.sum_prod_type, Pi.star_apply, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Outputs

/-! ### `thm:discrimination-cond` -/

section Discrimination

/-- `cos(θ/2) |b₀⟩ + e^{iφ} sin(θ/2) |b₁⟩`. -/
noncomputable def bloch {ι : Type} (b₀ b₁ : ι → ℂ) (θ φ : ℝ) : ι → ℂ :=
  (Real.cos (θ / 2) : ℂ) • b₀ + ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • b₁

/-- `z₁ = (sin θ e^{-iφ} - sin ω e^{-iφ'})/2`. -/
noncomputable def zOne (θ ω φ φ' : ℝ) : ℂ :=
  ((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
    (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2

/-- `z₂ = (cos θ - cos ω)/2`. -/
noncomputable def zTwo (θ ω : ℝ) : ℝ := (Real.cos θ - Real.cos ω) / 2

theorem star_mulVec_dot_mulVec_isometry {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]
    {F : Matrix n m ℂ} (hF : IsIsometry F) (u v : m → ℂ) :
    star (F *ᵥ u) ⬝ᵥ (F *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, show Fᴴ * F = 1 from hF, one_mulVec]

/-- **Two states identified by one POVM**: if `E_k` accepts `ρ` and `E_j` (`j ≠ k`) accepts `σ`,
each with probability at least `1 - ε`, then `1 - 2ε ≤ D(ρ, σ)`. -/
theorem one_sub_two_mul_le_traceDist {Z K : Type} [Fintype Z] [DecidableEq Z] [Fintype K]
    [DecidableEq K] (E : FinitePOVM Z K) {k j : K} (hkj : k ≠ j) {ρ σ : Matrix Z Z ℂ}
    (hρ1 : trace ρ = 1) (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) {ε : ℝ}
    (hk : 1 - ε ≤ (trace (E.effect k * ρ)).re) (hj : 1 - ε ≤ (trace (E.effect j * σ)).re) :
    1 - 2 * ε ≤ traceDist ρ σ := by
  have hsum : (1 - (E.effect k + E.effect j)).PosSemidef := by
    have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩
    have : 1 - (E.effect k + E.effect j) = ∑ l ∈ (Finset.univ.erase k).erase j, E.effect l := by
      rw [← E.normalized, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ hmem]
      abel
    rw [this]
    exact posSemidef_sum _ fun l _ => E.positive l
  have h0 := trace_mul_re_nonneg hsum hσ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, trace_sub, trace_add, hσ1,
    Complex.sub_re, Complex.add_re, Complex.one_re] at h0
  have hD := re_trace_mul_sub_le (E.positive k) (one_sub_effect_psd E k) hρ1 hσ1
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hD
  linarith

variable {ιA ιB A₀ B₁ B₀ A₁ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁] [Fintype B₀]
  [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K]

theorem LOSQCStrategy.margA_eq (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : S.margA a b k =
      (trace (S.alice.effect k * (margX (S.U *ᵥ a) (S.U *ᵥ a) ⊗ₖ
        margY (S.V *ᵥ b) (S.V *ᵥ b)))).re := by
  rw [← margX_outVec, trace_mul_margX]
  rfl

theorem LOSQCStrategy.margB_eq (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : S.margB a b k =
      (trace (S.bob.effect k * (margX (S.V *ᵥ b) (S.V *ᵥ b) ⊗ₖ
        margY (S.U *ᵥ a) (S.U *ᵥ a)))).re := by
  rw [← margY_outVec, trace_mul_margY]
  rfl

omit [DecidableEq ιB] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] in
theorem swapV_mulVec_bloch (V : Matrix (B₀ × A₁) ιB ℂ) (b₀ b₁ : ιB → ℂ) (θ φ : ℝ) :
    swapV (V *ᵥ bloch b₀ b₁ θ φ) =
      (Real.cos (θ / 2) : ℂ) • swapV (V *ᵥ b₀) +
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • swapV (V *ᵥ b₁) := by
  funext p
  simp [swapV, bloch, mulVec_add, mulVec_smul]

/-- **`thm:discrimination-cond`, sharpened**: if an LOSQC strategy identifies each of
`|a₀⟩|b₀⟩`, `|a₁⟩|b₁⟩`, `|a₂⟩|b_θ⟩`, `|a₃⟩|b_ω⟩` (outcomes `k₀ ≠ k₁`, `k₂ ≠ k₃`) with
probability at least `1 - ε`, where `|b_θ⟩ = cos(θ/2)|b₀⟩ + e^{iφ} sin(θ/2)|b₁⟩`, then
`1 ≤ 2|z₁| √(ε(1-ε)) / |⟨a₀|a₁⟩| + |z₂| √(1 - |⟨b₀|b₁⟩|²) + √(1 - |⟨a₂|a₃⟩|²) + 2ε`.
The source has `|⟨a₀|a₁⟩|²` in the first denominator, a weaker bound
(`discrimination_cond_printed`). -/
theorem discrimination_cond (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) [DecidableEq K]
    {k₀ k₁ k₂ k₃ : K} (h01 : k₀ ≠ k₁) (h23 : k₂ ≠ k₃) {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) (ha01 : star a₀ ⬝ᵥ a₁ ≠ 0) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {ε : ℝ}
    (hp₀ : 1 - ε ≤ S.prob a₀ b₀ k₀) (hp₁ : 1 - ε ≤ S.prob a₁ b₁ k₁)
    (hp₂ : 1 - ε ≤ S.prob a₂ (bloch b₀ b₁ θ φ) k₂)
    (hp₃ : 1 - ε ≤ S.prob a₃ (bloch b₀ b₁ ω φ') k₃) :
    1 ≤ 2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ +
      |zTwo θ ω| * √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) + √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) + 2 * ε := by
  -- unit outputs
  have hU : ∀ a : ιA → ℂ, star a ⬝ᵥ a = 1 → star (S.U *ᵥ a) ⬝ᵥ (S.U *ᵥ a) = 1 :=
    fun a ha => by rw [star_mulVec_dot_isometry S.U_isometry, ha]
  have hV : ∀ b : ιB → ℂ, star b ⬝ᵥ b = 1 → star (S.V *ᵥ b) ⬝ᵥ (S.V *ᵥ b) = 1 :=
    fun b hb => by rw [star_mulVec_dot_isometry S.V_isometry, hb]
  have hdens : ∀ (a : ιA → ℂ) (b : ιB → ℂ), star a ⬝ᵥ a = 1 → star b ⬝ᵥ b = 1 →
      (margX (S.U *ᵥ a) (S.U *ᵥ a) ⊗ₖ margY (S.V *ᵥ b) (S.V *ᵥ b)).PosSemidef ∧
        trace (margX (S.U *ᵥ a) (S.U *ᵥ a) ⊗ₖ margY (S.V *ᵥ b) (S.V *ᵥ b)) = 1 ∧
      (margX (S.V *ᵥ b) (S.V *ᵥ b) ⊗ₖ margY (S.U *ᵥ a) (S.U *ᵥ a)).PosSemidef ∧
        trace (margX (S.V *ᵥ b) (S.V *ᵥ b) ⊗ₖ margY (S.U *ᵥ a) (S.U *ᵥ a)) = 1 := by
    intro a b ha hb
    obtain ⟨h1, h2⟩ := isDensity_margX (hU a ha)
    obtain ⟨h3, h4⟩ := isDensity_margY (hV b hb)
    obtain ⟨h5, h6⟩ := isDensity_margX (hV b hb)
    obtain ⟨h7, h8⟩ := isDensity_margY (hU a ha)
    exact ⟨h1.kronecker h3, by rw [trace_kronecker, h2, h4, one_mul], h5.kronecker h7,
      by rw [trace_kronecker, h6, h8, one_mul]⟩
  -- Alice's pair
  set Fβ := rootFidelity (margY (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margY (S.V *ᵥ b₁) (S.V *ᵥ b₁))
  have hA : 1 - 2 * ε ≤ traceDist
      (margX (S.U *ᵥ a₀) (S.U *ᵥ a₀) ⊗ₖ margY (S.V *ᵥ b₀) (S.V *ᵥ b₀))
      (margX (S.U *ᵥ a₁) (S.U *ᵥ a₁) ⊗ₖ margY (S.V *ᵥ b₁) (S.V *ᵥ b₁)) := by
    refine one_sub_two_mul_le_traceDist S.alice h01 (hdens a₀ b₀ ha₀ hb₀).2.1
      (hdens a₁ b₁ ha₁ hb₁).1 (hdens a₁ b₁ ha₁ hb₁).2.1 ?_ ?_
    · rw [← S.margA_eq]; exact hp₀.trans (S.prob_le_margA _ _ _)
    · rw [← S.margA_eq]; exact hp₁.trans (S.prob_le_margA _ _ _)
  have hFA : ‖star a₀ ⬝ᵥ a₁‖ * Fβ ≤ rootFidelity
      (margX (S.U *ᵥ a₀) (S.U *ᵥ a₀) ⊗ₖ margY (S.V *ᵥ b₀) (S.V *ᵥ b₀))
      (margX (S.U *ᵥ a₁) (S.U *ᵥ a₁) ⊗ₖ margY (S.V *ᵥ b₁) (S.V *ᵥ b₁)) := by
    refine le_trans ?_ (mul_rootFidelity_le_kronecker (margX_psd _) (margX_psd _)
      (margY_psd _) (margY_psd _))
    refine mul_le_mul_of_nonneg_right ?_ (rootFidelity_nonneg _ _)
    rw [← star_mulVec_dot_mulVec_isometry S.U_isometry]
    exact norm_dot_le_rootFidelity_margX _ _
  -- Bob's pair
  set vθ := S.V *ᵥ bloch b₀ b₁ θ φ
  set vω := S.V *ᵥ bloch b₀ b₁ ω φ'
  have hB : 1 - 2 * ε ≤ traceDist
      (margX vθ vθ ⊗ₖ margY (S.U *ᵥ a₂) (S.U *ᵥ a₂))
      (margX vω vω ⊗ₖ margY (S.U *ᵥ a₃) (S.U *ᵥ a₃)) := by
    refine one_sub_two_mul_le_traceDist S.bob h23 (hdens a₂ _ ha₂ hθ).2.2.2
      (hdens a₃ _ ha₃ hω).2.2.1 (hdens a₃ _ ha₃ hω).2.2.2 ?_ ?_
    · rw [← S.margB_eq]; exact hp₂.trans (S.prob_le_margB _ _ _)
    · rw [← S.margB_eq]; exact hp₃.trans (S.prob_le_margB _ _ _)
  have hB2 := traceDist_kronecker_le (ρ := margX vθ vθ) (σ' := margY (S.U *ᵥ a₃) (S.U *ᵥ a₃))
    (isDensity_margX (hV _ hω)).1 (isDensity_margY (hU _ ha₂)).1
    (isDensity_margX (hV _ hω)).2 (isDensity_margY (hU _ ha₂)).2
  have hα : traceDist (margY (S.U *ᵥ a₂) (S.U *ᵥ a₂)) (margY (S.U *ᵥ a₃) (S.U *ᵥ a₃)) ≤
      √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) := by
    refine traceDist_le_of_le_rootFidelity (isDensity_margY (hU _ ha₂)).1
      (isDensity_margY (hU _ ha₃)).1 (isDensity_margY (hU _ ha₂)).2
      (isDensity_margY (hU _ ha₃)).2 (norm_nonneg _) ?_
    rw [← star_mulVec_dot_mulVec_isometry S.U_isometry]
    exact norm_dot_le_rootFidelity_margY _ _
  have hβ : traceDist (margX (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margX (S.V *ᵥ b₁) (S.V *ᵥ b₁)) ≤
      √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) := by
    refine traceDist_le_of_le_rootFidelity (isDensity_margX (hV _ hb₀)).1
      (isDensity_margX (hV _ hb₁)).1 (isDensity_margX (hV _ hb₀)).2
      (isDensity_margX (hV _ hb₁)).2 (norm_nonneg _) ?_
    rw [← star_mulVec_dot_mulVec_isometry S.V_isometry]
    exact norm_dot_le_rootFidelity_margX _ _
  -- the uncertainty relation for Bob's broadcast
  have hUR := uncertainty_relation (swapV (S.V *ᵥ b₀)) (swapV (S.V *ᵥ b₁)) θ ω φ φ'
  rw [← swapV_mulVec_bloch, ← swapV_mulVec_bloch, margY_swapV, margY_swapV, margX_swapV,
    margX_swapV, margY_swapV, margY_swapV] at hUR
  change traceDist (margX vθ vθ) (margX vω vω) ≤ ‖zOne θ ω φ φ'‖ * Fβ + |zTwo θ ω| *
    traceDist (margX (S.V *ᵥ b₀) (S.V *ᵥ b₀)) (margX (S.V *ᵥ b₁) (S.V *ᵥ b₁)) at hUR
  -- combine
  have hz₁ := norm_nonneg (zOne θ ω φ φ')
  have hz₂ := abs_nonneg (zTwo θ ω)
  have hs := Real.sqrt_nonneg (ε * (1 - ε))
  have hn : 0 < ‖star a₀ ⬝ᵥ a₁‖ := norm_pos_iff.mpr ha01
  have hFβ := rootFidelity_nonneg (margY (S.V *ᵥ b₀) (S.V *ᵥ b₀))
    (margY (S.V *ᵥ b₁) (S.V *ᵥ b₁))
  by_cases hε : 1 - 2 * ε < 0
  · have : 0 ≤ 2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ := by positivity
    nlinarith [Real.sqrt_nonneg (1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2),
      Real.sqrt_nonneg (1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2)]
  push Not at hε
  -- `‖⟨a₀|a₁⟩‖ Fβ ≤ 2 √(ε(1-ε))`
  have hFv : ‖star a₀ ⬝ᵥ a₁‖ * Fβ ≤ 2 * √(ε * (1 - ε)) := by
    obtain ⟨hρ0, hρ01, -, -⟩ := hdens a₀ b₀ ha₀ hb₀
    obtain ⟨hρ1, hρ11, -, -⟩ := hdens a₁ b₁ ha₁ hb₁
    have hF := hFA.trans (rootFidelity_le_sqrt hρ0 hρ1 hρ01 hρ11)
    have hD1 := traceDist_le_one hρ0 hρ1 hρ01 hρ11
    set D := traceDist
      (margX (S.U *ᵥ a₀) (S.U *ᵥ a₀) ⊗ₖ margY (S.V *ᵥ b₀) (S.V *ᵥ b₀))
      (margX (S.U *ᵥ a₁) (S.U *ᵥ a₁) ⊗ₖ margY (S.V *ᵥ b₁) (S.V *ᵥ b₁))
    have hc : 0 ≤ ‖star a₀ ⬝ᵥ a₁‖ * Fβ := by positivity
    have h0 : 0 ≤ 1 - D ^ 2 := by nlinarith
    have h4 : (‖star a₀ ⬝ᵥ a₁‖ * Fβ) ^ 2 ≤ 4 * (ε * (1 - ε)) := by
      have := pow_le_pow_left₀ hc hF 2
      rw [Real.sq_sqrt h0] at this
      nlinarith
    have hx : 0 ≤ ε * (1 - ε) := by nlinarith [sq_nonneg (‖star a₀ ⬝ᵥ a₁‖ * Fβ)]
    refine (pow_le_pow_iff_left₀ hc (by positivity) two_ne_zero).mp (h4.trans (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt hx]
    norm_num
  have hFβ' : ‖zOne θ ω φ φ'‖ * Fβ ≤
      2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ := by
    rw [le_div_iff₀ hn]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hβ hz₂]

omit [Fintype ιB] [DecidableEq ιB] in
/-- Cauchy–Schwarz for unit vectors: `|⟨u|v⟩| ≤ 1`. -/
theorem norm_dot_le_one {ι : Type} [Fintype ι] {u v : ι → ℂ} (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) : ‖star u ⬝ᵥ v‖ ≤ 1 := by
  have hsq : ∀ w : ι → ℂ, star w ⬝ᵥ w = 1 → ∑ i, ‖w i‖ ^ 2 = 1 := fun w hw => by
    have := congrArg Complex.re hw
    rw [dotProduct, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ √(∑ i, ‖u i‖ ^ 2) * √(∑ i, ‖v i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = 1 := by rw [hsq u hu, hsq v hv, Real.sqrt_one, mul_one]

/-- **`thm:discrimination-cond` as printed**, with `|⟨a₀|a₁⟩|²` in the first denominator. -/
theorem discrimination_cond_printed (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) [DecidableEq K]
    {k₀ k₁ k₂ k₃ : K} (h01 : k₀ ≠ k₁) (h23 : k₂ ≠ k₃) {a₀ a₁ a₂ a₃ : ιA → ℂ}
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha₂ : star a₂ ⬝ᵥ a₂ = 1)
    (ha₃ : star a₃ ⬝ᵥ a₃ = 1) (ha01 : star a₀ ⬝ᵥ a₁ ≠ 0) {b₀ b₁ : ιB → ℂ}
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) {θ ω φ φ' : ℝ}
    (hθ : star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1)
    (hω : star (bloch b₀ b₁ ω φ') ⬝ᵥ bloch b₀ b₁ ω φ' = 1) {ε : ℝ}
    (hp₀ : 1 - ε ≤ S.prob a₀ b₀ k₀) (hp₁ : 1 - ε ≤ S.prob a₁ b₁ k₁)
    (hp₂ : 1 - ε ≤ S.prob a₂ (bloch b₀ b₁ θ φ) k₂)
    (hp₃ : 1 - ε ≤ S.prob a₃ (bloch b₀ b₁ ω φ') k₃) :
    1 ≤ 2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ ^ 2 +
      |zTwo θ ω| * √(1 - ‖star b₀ ⬝ᵥ b₁‖ ^ 2) + √(1 - ‖star a₂ ⬝ᵥ a₃‖ ^ 2) + 2 * ε := by
  have h := discrimination_cond S h01 h23 ha₀ ha₁ ha₂ ha₃ ha01 hb₀ hb₁ hθ hω hp₀ hp₁ hp₂ hp₃
  have hn : 0 < ‖star a₀ ⬝ᵥ a₁‖ := norm_pos_iff.mpr ha01
  have h1 := norm_dot_le_one ha₀ ha₁
  have hle : 2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ ≤
      2 * ‖zOne θ ω φ φ'‖ * √(ε * (1 - ε)) / ‖star a₀ ⬝ᵥ a₁‖ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  linarith

theorem star_bloch_dot {ι : Type} [Fintype ι] {b₀ b₁ : ι → ℂ} (h₀ : star b₀ ⬝ᵥ b₀ = 1)
    (h₁ : star b₁ ⬝ᵥ b₁ = 1) (h01 : star b₀ ⬝ᵥ b₁ = 0) (θ φ : ℝ) :
    star (bloch b₀ b₁ θ φ) ⬝ᵥ bloch b₀ b₁ θ φ = 1 := by
  have h10 : star b₁ ⬝ᵥ b₀ = 0 := by rw [star_dotProduct, h01, star_zero]
  have he := exp_mul_star_exp φ
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  simp only [bloch, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h₀, h₁, h01, h10, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_zero, add_zero, zero_add, mul_one]
  rw [← Complex.star_def]
  linear_combination (↑(Real.sin (θ / 2)) ^ 2 : ℂ) * he + hcs

/-- **The BB84 root**: if `1 ≤ 2 s √(ε(1-ε)) + c + 2ε` with `c ≥ 0` and `c² + s² = 1`, then
`ε ≥ (1 - c - (√2 - 1) s²) / (2 (1 + s²))`. -/
theorem bb84_root {c s ε : ℝ} (hc : 0 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1)
    (h : 1 ≤ 2 * s * √(ε * (1 - ε)) + c + 2 * ε) :
    (1 - c - (√2 - 1) * s ^ 2) / (2 * (1 + s ^ 2)) ≤ ε := by
  have hD : 0 < 2 * (1 + s ^ 2) := by positivity
  rw [div_le_iff₀ hD]
  by_contra hlt
  push Not at hlt
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hr1 : 1 ≤ √2 := by nlinarith
  have hpos : 0 < 1 - c - 2 * ε := by
    rcases le_or_gt 0 ε with hε | hε
    · nlinarith [mul_nonneg hε (sq_nonneg s), mul_nonneg (sub_nonneg.mpr hr1) (sq_nonneg s)]
    · linarith
  have hx : 0 ≤ ε * (1 - ε) := by
    by_contra hx
    rw [Real.sqrt_eq_zero'.mpr (le_of_not_ge hx)] at h
    linarith
  have hsq : (1 - c - 2 * ε) ^ 2 ≤ 4 * s ^ 2 * (ε * (1 - ε)) := by
    have := pow_le_pow_left₀ hpos.le (show 1 - c - 2 * ε ≤ 2 * s * √(ε * (1 - ε)) by linarith) 2
    rw [mul_pow, Real.sq_sqrt hx] at this
    linarith
  have h1 : 0 < (1 - c + s ^ 2 - √2 * s ^ 2) - 2 * (1 + s ^ 2) * ε := by linarith
  have h2 : 0 < (1 - c + s ^ 2 + √2 * s ^ 2) - 2 * (1 + s ^ 2) * ε := by
    nlinarith [mul_nonneg hr0 (sq_nonneg s)]
  have hprod := mul_pos h1 h2
  have hid : ((1 - c + s ^ 2 - √2 * s ^ 2) - 2 * (1 + s ^ 2) * ε) *
      ((1 - c + s ^ 2 + √2 * s ^ 2) - 2 * (1 + s ^ 2) * ε) =
      (1 + s ^ 2) * ((1 - c - 2 * ε) ^ 2 - 4 * s ^ 2 * (ε * (1 - ε))) := by
    linear_combination (-(s ^ 4)) * hr - s ^ 2 * hcs
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + s ^ 2) (sub_nonneg.mpr hsq)]

end Discrimination

end NLQC.Core.Broadcast
