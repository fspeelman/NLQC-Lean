module

public import NLQC.Papers.CleveMay.CleveMay
public import NLQC.Core.Entropy.Continuity
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import NLQC.Core.Protocols.PartySwap

@[expose] public section

/-!
# Cleve–May: the controllable-correlation bound with error
-/

namespace NLQC.Entropy.CleveMay

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core
open scoped Kronecker ComplexOrder

/-! ## Near-product vectors -/

section Product

variable {X E : Type*} [Fintype X] [Fintype E]

/-- `Σ |w(x,e) − u(x) γ(e)|² = ‖w‖² + ‖u‖² ‖γ‖² − 2 Re Σₑ γ̄(e) c(e)` with
`c(e) = Σₓ ū(x) w(x,e)`. -/
theorem sum_normSq_sub_product (w : X × E → ℂ) (u : X → ℂ) (γ : E → ℂ) :
    ∑ p, Complex.normSq (w p - u p.1 * γ p.2) =
      ∑ p, Complex.normSq (w p) + (∑ x, Complex.normSq (u x)) * (∑ e, Complex.normSq (γ e)) -
        2 * (∑ e, star (γ e) * ∑ x, star (u x) * w (x, e)).re := by
  simp only [Fintype.sum_prod_type, Complex.normSq_sub, Complex.normSq_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [map_mul, Complex.star_def]
    congr 2
    ring

/-- Bessel: `Σₑ |⟨u, w(·,e)⟩|² ≤ 1` for unit vectors. -/
theorem sum_normSq_overlap_le_one {w : X × E → ℂ} {u : X → ℂ} (hw : IsUnitVector w)
    (hu : IsUnitVector u) : ∑ e, Complex.normSq (∑ x, star (u x) * w (x, e)) ≤ 1 := by
  set c : E → ℂ := fun e => ∑ x, star (u x) * w (x, e)
  have h := sum_normSq_sub_product w u c
  have h0 : 0 ≤ ∑ p, Complex.normSq (w p - u p.1 * c p.2) :=
    Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
  have hc : ∑ e, star (c e) * c e = ((∑ e, Complex.normSq (c e) : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun e _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [c] at hc
  rw [hw, hu, hc, Complex.ofReal_re] at h
  simp only [c] at h h0
  linarith

/-- **A unit vector with large overlap on `u ⊗ ·` is near a product**: if
`Σₑ |⟨u, w(·,e)⟩|² ≥ 1 − ε`, then `‖w − u ⊗ γ‖² ≤ 2ε` for a unit vector `γ`. -/
theorem exists_unit_near_product [Nonempty E] {w : X × E → ℂ} {u : X → ℂ}
    (hw : IsUnitVector w) (hu : IsUnitVector u) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : 1 - ε ≤ ∑ e, Complex.normSq (∑ x, star (u x) * w (x, e))) :
    ∃ γ : E → ℂ, IsUnitVector γ ∧ ∑ p, Complex.normSq (w p - u p.1 * γ p.2) ≤ 2 * ε := by
  classical
  set c : E → ℂ := fun e => ∑ x, star (u x) * w (x, e)
  set N := ∑ e, Complex.normSq (c e)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun e _ => Complex.normSq_nonneg _
  rcases hN0.eq_or_lt with hN | hN
  · -- `c = 0`, so `ε ≥ 1` and any unit vector will do.
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hc0 : ∀ e, c e = 0 := fun e => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun e _ => Complex.normSq_nonneg _).mp hN.symm e
        (Finset.mem_univ e))
    refine ⟨Pi.single e₀ 1, ?_, ?_⟩
    · unfold IsUnitVector
      rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [he]) (by simp)]
      simp
    · rw [sum_normSq_sub_product, hw, hu]
      have : ∑ e, star ((Pi.single e₀ 1 : E → ℂ) e) * c e = 0 := by simp [hc0]
      simp only [c] at this
      rw [this]
      have : ∑ e, Complex.normSq ((Pi.single e₀ 1 : E → ℂ) e) = 1 := by
        rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [he]) (by simp)]
        simp
      rw [this]
      simp only [Complex.zero_re]
      linarith
  · set s := Real.sqrt N
    have hs : 0 < s := Real.sqrt_pos.mpr hN
    have hss : s * s = N := Real.mul_self_sqrt hN.le
    refine ⟨fun e => c e * ((1 / s : ℝ) : ℂ), ?_, ?_⟩
    · unfold IsUnitVector
      simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.sum_mul]
      change N * (1 / s * (1 / s)) = 1
      rw [← hss]
      field_simp
    · rw [sum_normSq_sub_product w u (fun e => c e * ((1 / s : ℝ) : ℂ)), hw, hu]
      have h1 : ∑ e, Complex.normSq (c e * ((1 / s : ℝ) : ℂ)) = 1 := by
        simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.sum_mul]
        change N * (1 / s * (1 / s)) = 1
        rw [← hss]
        field_simp
      have h2 : ∑ e, star (c e * ((1 / s : ℝ) : ℂ)) * c e = ((s : ℝ) : ℂ) := by
        have : ∀ e, star (c e * ((1 / s : ℝ) : ℂ)) * c e =
            ((Complex.normSq (c e) * (1 / s) : ℝ) : ℂ) := by
          intro e
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
            Complex.normSq_eq_conj_mul_self]
          ring
        simp only [this, ← Complex.ofReal_sum, ← Finset.sum_mul]
        congr 1
        change N * (1 / s) = s
        rw [← hss]
        field_simp
      simp only [c] at h1 h2
      rw [h1, h2, Complex.ofReal_re]
      have hsq : 1 - ε ≤ s * s := by rw [hss]; exact hc
      nlinarith

end Product

/-! ## Overlap with the target from the diamond error -/

section Fidelity

variable {ι κ ε α : Type*} [Fintype ι] [Fintype κ] [Fintype ε] [Fintype α] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq ε] [DecidableEq α]

omit [Fintype κ] [DecidableEq κ] in
theorem amplify_sub (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (ι × α) (ι × α) ℂ) :
    amplify (Φ - Ψ) α X = amplify Φ α X - amplify Ψ α X := by
  ext p q
  simp [amplify_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq α] in
theorem star_dotProduct_self {v : α → ℂ} (hv : IsUnitVector v) : star v ⬝ᵥ v = 1 := by
  have := sum_mul_star_eq_normSq v
  rw [hv] at this
  simpa [dotProduct, mul_comm] using this

omit [DecidableEq κ] [DecidableEq ε] in
/-- `Tr(|u⟩⟨u| tr_E |w⟩⟨w|) = Σₑ |⟨u, w(·,e)⟩|²`. -/
theorem trace_vecMulVec_mul_ptraceB (u : κ → ℂ) (w : κ × ε → ℂ) :
    (vecMulVec u (star u) * ptraceB κ ε (vecMulVec w (star w))).trace =
      ((∑ e, Complex.normSq (∑ x, star (u x) * w (x, e)) : ℝ) : ℂ) := by
  push_cast
  simp only [← Complex.mul_conj, trace, diag, Matrix.mul_apply, vecMulVec_apply, ptraceB_apply,
    Pi.star_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, Complex.star_def,
    Complex.conj_conj]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => by ring

/-- The test of a map `Φ` against the target `U` on the input `v` (reference `α`):
`⟨u| (Φ ⊗ id)(|v⟩⟨v|) |u⟩` with `u = (U ⊗ 1) v`. -/
theorem one_sub_re_trace_le {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {U : Matrix κ ι ℂ}
    (hU : Uᴴ * U = 1) {v : ι × α → ℂ} (hv : IsUnitVector v)
    (hΦ : (amplify Φ α (vecMulVec v (star v))).trace = 1) :
    1 - (vecMulVec ((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v) (star ((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v)) *
      amplify Φ α (vecMulVec v (star v))).trace.re ≤ diamondError Φ (adConj U) := by
  set u := (U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v
  have hu : IsUnitVector u := isUnitVector_mulVec (isometry_kronecker hU (by simp)) hv
  set X := vecMulVec v (star v)
  have hX : NLQC.traceNorm X = 1 := by
    rw [NLQC.PosSemidef.traceNorm_eq_trace (IsDensity.vecMulVec hv).psd,
      (IsDensity.vecMulVec hv).trace_eq, Complex.one_re]
  have h2 : amplify (adConj U) α X = vecMulVec u (star u) := by
    rw [ClassicalCommunication.amplify_adConj, vecMulVec_mulVec]
  set D := vecMulVec u (star u) - amplify Φ α X
  have hD : NLQC.traceNorm D ≤ 2 * diamondError Φ (adConj U) := by
    have := traceNorm_amplify_le_diamondNorm_mul (Φ - adConj U) X
    rw [amplify_sub, h2, hX, mul_one, ← neg_sub, NLQC.traceNorm_neg] at this
    unfold diamondError
    linarith
  have htr : D.trace = 0 := by
    rw [trace_sub, (IsDensity.vecMulVec hu).trace_eq, hΦ, sub_self]
  have hP0 : (vecMulVec u (star u)).IsHermitian := (IsDensity.vecMulVec hu).psd.isHermitian
  have hPP : vecMulVec u (star u) * vecMulVec u (star u) = vecMulVec u (star u) := by
    rw [vecMulVec_mul_vecMulVec, star_dotProduct_self hu, one_smul]
  have key := re_trace_projection_mul_le_half_traceNorm hP0 hPP htr
  rw [Matrix.mul_sub, trace_sub, hPP, (IsDensity.vecMulVec hu).trace_eq, Complex.sub_re,
    Complex.one_re] at key
  linarith

omit [Fintype κ] [DecidableEq κ] [DecidableEq ε] in
theorem amplify_channelOf_vecMulVec (F : Matrix (κ × ε) ι ℂ) (v : ι × α → ℂ) :
    amplify (channelOf F) α (vecMulVec v (star v)) =
      ptraceB (κ × α) ε (vecMulVec (amplifyStinespring F α *ᵥ v)
        (star (amplifyStinespring F α *ᵥ v))) := by
  rw [amplify_channelOf, channelOf_apply, vecMulVec_mulVec]

omit [DecidableEq κ] [DecidableEq ε] in
theorem trace_amplify_channelOf {F : Matrix (κ × ε) ι ℂ} (hF : Fᴴ * F = 1) {v : ι × α → ℂ}
    (hv : IsUnitVector v) : (amplify (channelOf F) α (vecMulVec v (star v))).trace = 1 := by
  rw [amplify_channelOf_vecMulVec]
  exact (IsDensity.vecMulVec
    (isUnitVector_mulVec (IsIsometry.amplifyStinespring hF) hv)).ptraceB.trace_eq

omit [DecidableEq κ] [DecidableEq ε] in
/-- For a channel with Stinespring isometry `F`, the test is
`Σₑ |⟨u, w(·,e)⟩|²` with `w = (F ⊗ 1) v`. -/
theorem re_trace_amplify_channelOf (F : Matrix (κ × ε) ι ℂ) (U : Matrix κ ι ℂ) (v : ι × α → ℂ) :
    (vecMulVec ((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v) (star ((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v)) *
      amplify (channelOf F) α (vecMulVec v (star v))).trace.re =
      ∑ e, Complex.normSq (∑ x, star (((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v) x) *
        ((amplifyStinespring F α) *ᵥ v) (x, e)) := by
  rw [amplify_channelOf_vecMulVec, trace_vecMulVec_mul_ptraceB, Complex.ofReal_re]

omit [DecidableEq ε] in
/-- **The overlap with the target is at least `1 − ε`**: for a channel with
Stinespring isometry `F`, a target isometry `U`, and a unit input `v` with any
reference `α`, the outputs `w = (F ⊗ 1) v` (with environment) and
`u = (U ⊗ 1) v` satisfy `Σₑ |⟨u, w(·,e)⟩|² ≥ 1 − ε`, `ε` the diamond error. -/
theorem one_sub_diamondError_le {F : Matrix (κ × ε) ι ℂ} (hF : Fᴴ * F = 1) {U : Matrix κ ι ℂ}
    (hU : Uᴴ * U = 1) {v : ι × α → ℂ} (hv : IsUnitVector v) :
    1 - diamondError (channelOf F) (adConj U) ≤
      ∑ e, Complex.normSq (∑ x, star (((U ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ v) x) *
        ((amplifyStinespring F α) *ᵥ v) (x, e)) := by
  have := one_sub_re_trace_le hU hv (trace_amplify_channelOf hF hv)
  rw [re_trace_amplify_channelOf] at this
  linarith

end Fidelity

/-! ## Purified states of the protocol -/

/-- Every positive semidefinite matrix is a Gram matrix `Y Y†`. -/
theorem PosSemidef.exists_eq_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) : ∃ Y : Matrix n n ℂ, P = Y * Yᴴ := by
  set U : Matrix n n ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  refine ⟨U * diagonal fun k => ((Real.sqrt (hP.isHermitian.eigenvalues k) : ℝ) : ℂ), ?_⟩
  ext i j
  rw [isHermitian_apply_eq_sum hP.isHermitian i j]
  simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul']
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Real.mul_self_sqrt (hP.eigenvalues_nonneg k)
  have h' : ((hP.isHermitian.eigenvalues k : ℝ) : ℂ) =
      ((Real.sqrt (hP.isHermitian.eigenvalues k) : ℝ) : ℂ) *
        star ((Real.sqrt (hP.isHermitian.eigenvalues k) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, h]
  rw [h']
  ring

section Purified

variable {ιA ιB εA εB K : Type} [Fintype ιA] [Fintype ιB] [Fintype εA] [Fintype εB] [Fintype K]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq εA] [DecidableEq εB] [DecidableEq K]

/-- The input `φ_B ⊗ Y_{QA,K}` as a vector on `(A × B) × (Q × K)` (with `P = Y Y†`). -/
def inputVec (Y : Matrix (ιA × ιA) K ℂ) (φ : ιB → ℂ) : (ιA × ιB) × (ιA × K) → ℂ :=
  fun p => Y (p.2.1, p.1.1) p.2.2 * φ p.1.2

/-- Matrix entries `(Q × ((A × E_A) × (B × E_B))) × K` as vector entries
`((A × B) × (Q × K)) × (E_A × E_B)`. -/
def regroupZ (ιA ιB εA εB K : Type*) :
    (ιA × ((ιA × εA) × (ιB × εB))) × K ≃ ((ιA × ιB) × (ιA × K)) × (εA × εB) where
  toFun p := (((p.1.2.1.1, p.1.2.2.1), (p.1.1, p.2)), (p.1.2.1.2, p.1.2.2.2))
  invFun i := ((i.1.2.1, ((i.1.1.1, i.2.1), (i.1.1.2, i.2.2))), i.1.2.2)
  left_inv := by rintro ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl

omit [DecidableEq ιA] [DecidableEq ιB] [DecidableEq K] in
theorem isUnitVector_inputVec {Y : Matrix (ιA × ιA) K ℂ} (hY : (Y * Yᴴ).trace = 1)
    {φ : ιB → ℂ} (hφ : IsUnitVector φ) : IsUnitVector (inputVec Y φ) := by
  have h1 : ∑ q, ∑ a, ∑ k, Complex.normSq (Y (q, a) k) = 1 := by
    have h := hY
    simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Complex.star_def, Complex.mul_conj] at h
    exact_mod_cast h
  unfold IsUnitVector at hφ ⊢
  simp only [inputVec, Complex.normSq_mul, Fintype.sum_prod_type]
  have e : ∀ a, ∑ b, ∑ q, ∑ k, Complex.normSq (Y (q, a) k) * Complex.normSq (φ b) =
      ∑ q, ∑ k, Complex.normSq (Y (q, a) k) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hφ, mul_one]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_comm]
  exact h1

omit [Fintype εA] [Fintype εB] [DecidableEq ιB] [DecidableEq εA] [DecidableEq εB] in
/-- The purified output of the protocol is the amplified Stinespring output. -/
theorem refConj_globalIsometry_apply (G : Matrix ((ιA × εA) × (ιB × εB)) (ιA × ιB) ℂ)
    (Y : Matrix (ιA × ιA) K ℂ) (φ : ιB → ℂ) (p : (ιA × ((ιA × εA) × (ιB × εB))) × K) :
    (((1 : Matrix ιA ιA ℂ) ⊗ₖ (G * colVec (ιA := ιA) φ)) * Y) p.1 p.2 =
      (amplifyStinespring (G.submatrix (outputRegroup ιA ιB εA εB) id) (ιA × K) *ᵥ
        inputVec Y φ) (regroupZ ιA ιB εA εB K p) := by
  obtain ⟨⟨q, ⟨a, eA⟩, ⟨b, eB⟩⟩, k⟩ := p
  simp [regroupZ, amplifyStinespring, stinespringAncillaRegroup, inputVec, mulVec, dotProduct,
    Matrix.mul_apply, colVec, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype εA] [Fintype εB] [DecidableEq εA] [DecidableEq εB] in
/-- The purified target output, with an environment vector `γ` appended. -/
theorem target_apply (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (γ : εA × εB → ℂ)
    (Y : Matrix (ιA × ιA) K ℂ) (φ : ιB → ℂ) (p : (ιA × ((ιA × εA) × (ιB × εB))) × K) :
    (((1 : Matrix ιA ιA ℂ) ⊗ₖ (insertResource ιA ιB γ * (U * colVec (ιA := ιA) φ))) * Y) p.1 p.2 =
      ((U ⊗ₖ (1 : Matrix (ιA × K) (ιA × K) ℂ)) *ᵥ inputVec Y φ) (regroupZ ιA ιB εA εB K p).1 *
        γ (regroupZ ιA ιB εA εB K p).2 := by
  obtain ⟨⟨q, ⟨a, eA⟩, ⟨b, eB⟩⟩, k⟩ := p
  simp [regroupZ, inputVec, mulVec, dotProduct, Matrix.mul_apply, colVec, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open scoped Matrix.Norms.Frobenius in
omit [DecidableEq ιA] [DecidableEq ιB] [DecidableEq εA] [DecidableEq εB] [DecidableEq K] in
/-- The Frobenius norm of a matrix whose entries are regrouped vector entries. -/
theorem frobNorm_sq_regroupZ (M : Matrix (ιA × ((ιA × εA) × (ιB × εB))) K ℂ)
    (g : ((ιA × ιB) × (ιA × K)) × (εA × εB) → ℂ)
    (h : ∀ p, M p.1 p.2 = g (regroupZ ιA ιB εA εB K p)) :
    ‖M‖ ^ 2 = ∑ i, Complex.normSq (g i) := by
  rw [frobNorm_sq]
  simp only [Complex.sq_norm]
  rw [← Fintype.sum_prod_type' (f := fun r k => Complex.normSq (M r k))]
  simp only [h]
  exact (regroupZ ιA ιB εA εB K).sum_comp (fun i => Complex.normSq (g i))

/-- The overlap `Σₑ |⟨u, w(·,e)⟩|²` of the purified output `w` of `G` with the
target output `u` of `U`, on the input `φ ⊗ Y` (reference `Q × K`). -/
noncomputable def overlap (G : Matrix ((ιA × εA) × (ιB × εB)) (ιA × ιB) ℂ)
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (Y : Matrix (ιA × ιA) K ℂ) (φ : ιB → ℂ) : ℝ :=
  ∑ e, Complex.normSq (∑ x, star (((U ⊗ₖ (1 : Matrix (ιA × K) (ιA × K) ℂ)) *ᵥ inputVec Y φ) x) *
    ((amplifyStinespring (G.submatrix (outputRegroup ιA ιB εA εB) id) (ιA × K)) *ᵥ
      inputVec Y φ) (x, e))

open scoped Matrix.Norms.Frobenius in
/-- **Approximately frozen environment**: if the purified output of the dilation
`G` on the input `P_{QA} ⊗ φ_B` (`P = Y Y†`) has overlap at least `1 − ε` with the
target, then there is a unit environment vector `γ` with
`‖(1 ⊗ Gφ) P (1 ⊗ Gφ)† − (1 ⊗ J_γ U φ) P (…)†‖₁ ≤ 2 √(2ε)`. -/
theorem exists_traceNorm_refConj_sub_le_of_overlap [Nonempty ιA] [Nonempty ιB]
    {G : Matrix ((ιA × εA) × (ιB × εB)) (ιA × ιB) ℂ} (hG : Gᴴ * G = 1)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) {P : Matrix (ιA × ιA) (ιA × ιA) ℂ}
    (hP : IsDensity P) {Y : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hY : P = Y * Yᴴ) {φ : ιB → ℂ}
    (hφ : IsUnitVector φ) {ε : ℝ} (hε : 0 ≤ ε) (hfid : 1 - ε ≤ overlap G U Y φ) :
    ∃ γ : εA × εB → ℂ, IsUnitVector γ ∧
      NLQC.traceNorm (refConj (G * colVec (ιA := ιA) φ) P -
        refConj (insertResource ιA ιB γ * (U * colVec (ιA := ιA) φ)) P) ≤
      2 * Real.sqrt (2 * ε) := by
  set F := G.submatrix (outputRegroup ιA ιB εA εB) id
  have hF : Fᴴ * F = 1 :=
    IsIsometry.submatrix_equiv (show IsIsometry G from hG) (outputRegroup ιA ιB εA εB)
      (Equiv.refl _)
  have hE : Nonempty (εA × εB) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x⟩ := ‹Nonempty ιA›
    obtain ⟨y⟩ := ‹Nonempty ιB›
    have := congrFun (congrFun hF (x, y)) (x, y)
    simp [Matrix.mul_apply] at this
  set v := inputVec Y φ
  have hv : IsUnitVector v := isUnitVector_inputVec (by rw [← hY]; exact hP.trace_eq) hφ
  set w := amplifyStinespring F (ιA × (ιA × ιA)) *ᵥ v
  set u := (U ⊗ₖ (1 : Matrix (ιA × (ιA × ιA)) (ιA × (ιA × ιA)) ℂ)) *ᵥ v
  have hw : IsUnitVector w := isUnitVector_mulVec (IsIsometry.amplifyStinespring hF) hv
  have hu : IsUnitVector u := isUnitVector_mulVec (isometry_kronecker hU (by simp)) hv
  obtain ⟨γ, hγ, hnear⟩ := exists_unit_near_product hw hu hε hfid
  refine ⟨γ, hγ, ?_⟩
  set Z₁ := ((1 : Matrix ιA ιA ℂ) ⊗ₖ (G * colVec (ιA := ιA) φ)) * Y
  set Z₀ := ((1 : Matrix ιA ιA ℂ) ⊗ₖ (insertResource ιA ιB γ * (U * colVec (ιA := ιA) φ))) * Y
  have hZ : ∀ {m : Type} [Fintype m] [DecidableEq m] (T : Matrix m ιA ℂ),
      refConj T P = (((1 : Matrix ιA ιA ℂ) ⊗ₖ T) * Y) * (((1 : Matrix ιA ιA ℂ) ⊗ₖ T) * Y)ᴴ := by
    intro m _ _ T
    rw [hY, refConj, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h1 : ‖Z₁‖ ^ 2 = 1 := by
    rw [frobNorm_sq_regroupZ Z₁ w (refConj_globalIsometry_apply G Y φ)]
    exact hw
  have h0 : ‖Z₀‖ ^ 2 = 1 := by
    rw [frobNorm_sq_regroupZ Z₀ (fun i => u i.1 * γ i.2) (target_apply U γ Y φ)]
    rw [Fintype.sum_prod_type]
    simp only [Complex.normSq_mul, ← Finset.mul_sum]
    rw [show (∑ e, Complex.normSq (γ e)) = 1 from hγ]
    simp only [mul_one]
    exact hu
  have hd : ‖Z₁ - Z₀‖ ^ 2 ≤ 2 * ε := by
    rw [frobNorm_sq_regroupZ (Z₁ - Z₀) (fun i => w i - u i.1 * γ i.2) fun p => by
      rw [Matrix.sub_apply]
      exact congrArg₂ (· - ·) (refConj_globalIsometry_apply G Y φ p) (target_apply U γ Y φ p)]
    exact hnear
  have hn1 : ‖Z₁‖ = 1 := by
    have := norm_nonneg Z₁
    nlinarith
  have hn0 : ‖Z₀‖ = 1 := by
    have := norm_nonneg Z₀
    nlinarith
  have hds : ‖Z₁ - Z₀‖ ≤ Real.sqrt (2 * ε) := by
    have := Real.abs_le_sqrt hd
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hg := traceNorm_gram_sub_le Z₁ᴴ Z₀ᴴ
  rw [conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← conjTranspose_sub,
    frobenius_norm_conjTranspose, frobenius_norm_conjTranspose, frobenius_norm_conjTranspose,
    hn1, hn0] at hg
  rw [hZ, hZ]
  linarith

omit [DecidableEq εA] [DecidableEq εB] in
/-- `inputVec` is a unit vector, and the overlap is at least `1 − δ` for the
diamond error `δ` of the channel of `G`. -/
theorem one_sub_diamondError_le_overlap
    {G : Matrix ((ιA × εA) × (ιB × εB)) (ιA × ιB) ℂ} (hG : Gᴴ * G = 1)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) {Y : Matrix (ιA × ιA) K ℂ}
    (hY : (Y * Yᴴ).trace = 1) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    1 - diamondError (channelOf (G.submatrix (outputRegroup ιA ιB εA εB) id)) (adConj U) ≤
      overlap G U Y φ :=
  one_sub_diamondError_le (IsIsometry.submatrix_equiv (show IsIsometry G from hG)
    (outputRegroup ιA ιB εA εB) (Equiv.refl _)) hU (isUnitVector_inputVec hY hφ)

omit [DecidableEq εA] [DecidableEq εB] in
/-- The overlap is at most one (Bessel). -/
theorem overlap_le_one {G : Matrix ((ιA × εA) × (ιB × εB)) (ιA × ιB) ℂ} (hG : Gᴴ * G = 1)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) {Y : Matrix (ιA × ιA) K ℂ}
    (hY : (Y * Yᴴ).trace = 1) {φ : ιB → ℂ} (hφ : IsUnitVector φ) : overlap G U Y φ ≤ 1 := by
  have hv := isUnitVector_inputVec hY hφ
  exact sum_normSq_overlap_le_one
    (isUnitVector_mulVec (IsIsometry.amplifyStinespring (IsIsometry.submatrix_equiv
      (show IsIsometry G from hG) (outputRegroup ιA ιB εA εB) (Equiv.refl _))) hv)
    (isUnitVector_mulVec (isometry_kronecker hU (by simp)) hv)


end Purified

/-! ## The protocol -/

/-- The error term `Δ(d, ε) = 3 √(2ε) log₂ d + 2 g(√(2ε))`, with `g` the AFW
correction `afwG` and `ε` the (normalized) diamond error. -/
noncomputable def robustError (d : ℕ) (ε : ℝ) : ℝ :=
  3 * Real.sqrt (2 * ε) * (Real.log d / Real.log 2) + 2 * afwG (Real.sqrt (2 * ε))

theorem robustError_nonneg_aux (d : ℕ) : 0 ≤ Real.log d / Real.log 2 :=
  div_nonneg (Real.log_natCast_nonneg d) (Real.log_pos one_lt_two).le

/-- `Δ(d, ·)` is monotone on `[0, ∞)`. -/
theorem monotoneOn_robustError (d : ℕ) : MonotoneOn (robustError d) (Set.Ici 0) := by
  intro a ha b hb hab
  have hs : Real.sqrt (2 * a) ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt (by linarith)
  have h1 := monotoneOn_afwG (Real.sqrt_nonneg (2 * a)) (Real.sqrt_nonneg (2 * b)) hs
  have h2 := mul_le_mul_of_nonneg_right hs (robustError_nonneg_aux d)
  unfold robustError
  linarith

/-- **Jensen for `Δ(d, ·)`**: `Σ wᵢ Δ(d, εᵢ) ≤ Δ(d, Σ wᵢ εᵢ)` (`Δ` is concave). -/
theorem sum_mul_robustError_le {ι : Type*} (s : Finset ι) {w e : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (he : ∀ i ∈ s, 0 ≤ e i) (d : ℕ) :
    ∑ i ∈ s, w i * robustError d (e i) ≤ robustError d (∑ i ∈ s, w i * e i) := by
  set L := Real.log d / Real.log 2
  have hL : 0 ≤ L := robustError_nonneg_aux d
  set h : ℝ → ℝ := fun x => 3 * x * L + 2 * afwG x
  have hconc : ConcaveOn ℝ (Set.Ici 0) h := by
    refine (((concaveOn_id (convex_Ici (0 : ℝ))).smul (show 0 ≤ 3 * L by positivity)).add
      (concaveOn_afwG.smul (show (0 : ℝ) ≤ 2 by norm_num))).congr fun x _ => ?_
    simp only [h, Pi.add_apply, smul_eq_mul, id]
    ring
  have hmono : MonotoneOn h (Set.Ici 0) := fun a ha b hb hab => by
    have h1 := monotoneOn_afwG ha hb hab
    have h2 := mul_le_mul_of_nonneg_right hab hL
    simp only [h]
    linarith
  have j1 := hconc.le_map_sum hw0 hw1 (p := fun i => Real.sqrt (2 * e i))
    fun i _ => Real.sqrt_nonneg _
  have j2 := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum hw0 hw1 (p := fun i => 2 * e i)
    fun i hi => show (0 : ℝ) ≤ 2 * e i by linarith [he i hi]
  have hsum : ∑ i ∈ s, w i • (2 * e i) = 2 * ∑ i ∈ s, w i * e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
  rw [hsum] at j2
  have j3 := hmono (Finset.sum_nonneg fun i hi => smul_nonneg (hw0 i hi) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _) j2
  calc ∑ i ∈ s, w i * robustError d (e i) = ∑ i ∈ s, w i • h (Real.sqrt (2 * e i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [robustError, h, smul_eq_mul]
        ring
    _ ≤ h (∑ i ∈ s, w i • Real.sqrt (2 * e i)) := j1
    _ ≤ h (Real.sqrt (2 * ∑ i ∈ s, w i * e i)) := j3
    _ = robustError d (∑ i ∈ s, w i * e i) := by simp only [robustError, h]; ring

section Trace

variable {q x y : Type*} [Fintype q] [DecidableEq q] [Fintype x] [DecidableEq x] [Fintype y]
  [DecidableEq y]

omit [Fintype q] [DecidableEq q] [Fintype x] [DecidableEq x] [DecidableEq y] in
theorem traceLast_sub (X X' : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    traceLast X - traceLast X' = traceLast (X - X') := by
  ext i j
  simp [traceLast, Finset.sum_sub_distrib]

theorem traceNorm_traceLast_le (X : Matrix (q × (x × y)) (q × (x × y)) ℂ) :
    NLQC.traceNorm (traceLast X) ≤ NLQC.traceNorm X := by
  unfold traceLast
  exact (traceNorm_ptraceB_le _).trans (traceNorm_submatrix_equiv _ _ _).le

end Trace

section Protocol

variable {ιA ιB ρA ρB κA κB μA μB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq εA] [DecidableEq εB]
  (Pr : PureProtocol ιA ιB ρA ρB κA κB μA μB ιA ιB εA εB)
  (P : Matrix (ιA × ιA) (ιA × ιA) ℂ)

/-- **Approximate exactness** from the overlap: if the purified output on
`P ⊗ φ` (`P = Y Y†`) has overlap at least `1 − ε` with the target `U`, then
`|I(Q : M₁M₂) − I(Q : A)_{ρ_{QA}}| ≤ Δ(|A|, ε)`. -/
theorem abs_qmi_aliceInput_sub_le_of_overlap [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) (hP : IsDensity P)
    {Y : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hY : P = Y * Yᴴ) {φ : ιB → ℂ} (hφ : IsUnitVector φ)
    {ε : ℝ} (hε : 0 ≤ ε) (hfid : 1 - ε ≤ overlap Pr.globalIsometry U Y φ) :
    |qmi (aliceInput Pr P φ) - qmi (NLQC.Papers.CleveMay.correlationState U P φ)| ≤
      robustError (Fintype.card ιA) ε := by
  obtain ⟨γ, hγ, hnear⟩ := exists_traceNorm_refConj_sub_le_of_overlap
    Pr.isIsometry_globalIsometry hU hP hY hφ hε hfid
  have hA := isDensity_aliceInput Pr P hP hφ
  rw [← qmi_conj hA (W := (1 : Matrix ιA ιA ℂ)) (by simp) Pr.decA_isometry]
  change |qmi (refConj Pr.decA (aliceInput Pr P φ)) - _| ≤ _
  rw [refConj_decA_aliceInput]
  have hX₀ : qmi (traceLast (refConj (insertResource ιA ιB γ * (U * colVec (ιA := ιA) φ)) P)) =
      qmi (NLQC.Papers.CleveMay.correlationState U P φ) := by
    rw [← refConj_refConj, traceLast_refConj_insertResource, ← correlationState_eq]
    exact qmi_kronecker (isDensity_correlationState P hP hU hφ) (IsDensity.vecMulVec hγ).ptraceB
  rw [← hX₀]
  have hd1 := (hP.refConj (Pr.isIsometry_globalIsometry.mul (colVec_isometry hφ))).traceLast
  have hd0 := (hP.refConj ((isIsometry_insertResource γ hγ).mul
    ((show IsIsometry U from hU).mul (colVec_isometry hφ)))).traceLast
  refine abs_qmi_sub_le hd1 hd0 ?_
  rw [traceLast_sub]
  have h1 := traceNorm_traceLast_le (refConj (Pr.globalIsometry * colVec (ιA := ιA) φ) P -
    refConj (insertResource ιA ιB γ * (U * colVec (ιA := ιA) φ)) P)
  linarith

/-- **Approximate exactness**: if the protocol implements the isometry `U` up to
diamond error `ε`, then `|I(Q : M₁M₂) − I(Q : A)_{ρ_{QA}}| ≤ Δ(|A|, ε)`. -/
theorem abs_qmi_aliceInput_sub_le [Nonempty ιA] [Nonempty ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : Uᴴ * U = 1) {ε : ℝ} (hε : diamondError Pr.operationalChannel (adConj U) ≤ ε)
    (hP : IsDensity P) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    |qmi (aliceInput Pr P φ) - qmi (NLQC.Papers.CleveMay.correlationState U P φ)| ≤
      robustError (Fintype.card ιA) ε := by
  obtain ⟨Y, hY⟩ := PosSemidef.exists_eq_mul_conjTranspose hP.psd
  have h1 := one_sub_diamondError_le_overlap Pr.isIsometry_globalIsometry hU
    (by rw [← hY]; exact hP.trace_eq) hφ
  have h0 := diamondError_nonneg (channelOf (Pr.globalIsometry.submatrix
    (outputRegroup ιA ιB εA εB) id)) (adConj U)
  have hδ : diamondError (channelOf (Pr.globalIsometry.submatrix (outputRegroup ιA ιB εA εB) id))
      (adConj U) ≤ ε := hε
  exact abs_qmi_aliceInput_sub_le_of_overlap Pr P hU hP hY hφ (by linarith) (by linarith)

/-- The two-input bound from overlaps `1 − ε₁`, `1 − ε₂`:
`S(R) ≥ (λ₁ − λ₂)/2 − (Δ(|A|, ε₁) + Δ(|A|, ε₂))/2`. -/
theorem resourceEntropy_ge_of_overlap [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) (hP : IsDensity P)
    {Y : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hY : P = Y * Yᴴ) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hf₁ : 1 - ε₁ ≤ overlap Pr.globalIsometry U Y φ₁)
    (hf₂ : 1 - ε₂ ≤ overlap Pr.globalIsometry U Y φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 -
        (robustError (Fintype.card ιA) ε₁ + robustError (Fintype.card ιA) ε₂) / 2 ≤
      resourceEntropy Pr.resource := by
  have hA₁ := isDensity_aliceInput Pr P hP h₁
  have hd := qmi_aliceInput_assoc_le Pr P hP h₁
  rw [qmi_prodAssoc hA₁, traceLast_aliceInput Pr P h₁, ← traceLast_aliceInput Pr P h₂] at hd
  have h0 := qmi_nonneg hA₁.ptraceA
  have hm := qmi_traceLast_le (isDensity_aliceInput Pr P hP h₂)
  have e₁ := abs_le.mp (abs_qmi_aliceInput_sub_le_of_overlap Pr P hU hP hY h₁ hε₁ hf₁)
  have e₂ := abs_le.mp (abs_qmi_aliceInput_sub_le_of_overlap Pr P hU hP hY h₂ hε₂ hf₂)
  linarith [e₁.1, e₂.2]

/-- **[CM, `eq:SRlowerboundCC`] with error, for one-round protocols with quantum
messages**: if a pure-resource protocol implements the unitary `U` up to diamond
error `ε`, then for every state `P_{QA}` and inputs `φ₁, φ₂` of `B`,
`S(R) ≥ (λ₁ − λ₂)/2 − Δ(|A|, ε)`. -/
theorem resourceEntropy_ge_controllableCorrelation_robust [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj U) ≤ ε) (hP : IsDensity P)
    {φ₁ φ₂ : ιB → ℂ} (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 - robustError (Fintype.card ιA) ε ≤
      resourceEntropy Pr.resource := by
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hA₁ := isDensity_aliceInput Pr P hP h₁
  have hd := qmi_aliceInput_assoc_le Pr P hP h₁
  rw [qmi_prodAssoc hA₁, traceLast_aliceInput Pr P h₁, ← traceLast_aliceInput Pr P h₂] at hd
  have h0 := qmi_nonneg hA₁.ptraceA
  have hm := qmi_traceLast_le (isDensity_aliceInput Pr P hP h₂)
  have e₁ := abs_le.mp (abs_qmi_aliceInput_sub_le Pr P hU1 hε hP h₁)
  have e₂ := abs_le.mp (abs_qmi_aliceInput_sub_le Pr P hU1 hε hP h₂)
  linarith [e₁.1, e₂.2]

end Protocol

/-- **[CM, `eq:SRlowerboundCC`] with error, for LOSCC protocols with a pure
resource** (through `FiniteClassicalProtocol.coherentProtocol`): diamond error
`ε` costs `Δ(|A|, ε)`. -/
theorem resourceEntropy_ge_controllableCorrelation_loscc
    {ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA]
    [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
    [Fintype εA] [Fintype εB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA]
    [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB] [DecidableEq σA] [DecidableEq σB]
    [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA] [DecidableEq εB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂)
    (Pr : ClassicalCommunication.FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB
      ιA ιB εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj U) ≤ ε) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 - robustError (Fintype.card ιA) ε ≤
      resourceEntropy Pr.resource := by
  have : Nonempty ιA := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.trace_eq
    simp [trace] at this
  have : Nonempty ιB := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [IsUnitVector] at h₁
  have hε' : diamondError Pr.coherentProtocol.operationalChannel (adConj U) ≤ ε := by
    rw [Pr.coherentProtocol_operationalChannel]; exact hε
  exact resourceEntropy_ge_controllableCorrelation_robust Pr.coherentProtocol P hU hε' hP h₁ h₂

section Mixed

open ClassicalCommunication

theorem amplify_sum_smul {ι κ α K : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [Fintype κ] [DecidableEq κ] (s : Finset K) (c : K → ℂ)
    (Φ : K → (Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)) (X : Matrix (ι × α) (ι × α) ℂ) :
    amplify (∑ k ∈ s, c k • Φ k) α X = ∑ k ∈ s, c k • amplify (Φ k) α X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, amplify_add, amplify_smul, ih]

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB]
  (Pr : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB)

/-- The overlaps of the components average to at least `1 − ε` (the test is linear
in the channel). -/
theorem one_sub_le_sum_overlap {n : ℕ} (m : MixedResource ρA ρB n)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) {Y : Matrix (ιA × ιA) (ιA × ιA) ℂ}
    (hY : (Y * Yᴴ).trace = 1) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    1 - diamondError (Pr.mixedOperationalChannel m) (adConj U) ≤
      ∑ k, m.weight k * overlap (Pr.componentProtocol m k).coherentProtocol.globalIsometry U Y φ := by
  have hv := isUnitVector_inputVec hY hφ
  have hF : ∀ k, IsIsometry
      ((Pr.componentProtocol m k).coherentProtocol.globalIsometry.submatrix
        (outputRegroup ιA ιB _ _) id) := fun k =>
    IsIsometry.submatrix_equiv (Pr.componentProtocol m k).coherentProtocol.isIsometry_globalIsometry
      (outputRegroup ιA ιB _ _) (Equiv.refl _)
  have hΦ : Pr.mixedOperationalChannel m = ∑ k, (m.weight k : ℂ) •
      channelOf ((Pr.componentProtocol m k).coherentProtocol.globalIsometry.submatrix
        (outputRegroup ιA ιB _ _) id) := by
    unfold FiniteClassicalProtocol.mixedOperationalChannel
    exact Finset.sum_congr rfl fun k _ => by
      rw [← (Pr.componentProtocol m k).coherentProtocol_operationalChannel]
      rfl
  have htr : (amplify (Pr.mixedOperationalChannel m) (ιA × (ιA × ιA))
      (vecMulVec (inputVec Y φ) (star (inputVec Y φ)))).trace = 1 := by
    rw [hΦ, amplify_sum_smul, trace_sum]
    simp only [trace_smul, trace_amplify_channelOf (hF _) hv, smul_eq_mul, mul_one]
    exact_mod_cast m.weight_sum
  have key := one_sub_re_trace_le hU hv htr
  set δ := diamondError (Pr.mixedOperationalChannel m) (adConj U)
  rw [hΦ, amplify_sum_smul, Matrix.mul_sum, trace_sum, Complex.re_sum] at key
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_trace_amplify_channelOf] at key
  unfold overlap
  linarith

/-- **[CM, `thm:controllablecorrelation`] with error, for LOSCC with a mixed
resource**: if the mixed channel implements `U` up to diamond error `ε`, the
resource has `E_F ≥ (λ₁ − λ₂)/2 − Δ(|A|, ε)`, with the same `Δ` as for a pure
resource (no factor `d_{AB}`). -/
theorem entanglementOfFormation_ge_controllableCorrelation_robust
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιB → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) {n : ℕ} (m : MixedResource ρA ρB n) {ε : ℝ}
    (hε : diamondError (Pr.mixedOperationalChannel m) (adConj U) ≤ ε) :
    (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2 - robustError (Fintype.card ιA) ε ≤
      entanglementOfFormation (mixedDensity m) := by
  have : Nonempty ιA := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.trace_eq
    simp [trace] at this
  have : Nonempty ιB := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [IsUnitVector] at h₁
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  obtain ⟨Y, hY⟩ := PosSemidef.exists_eq_mul_conjTranspose hP.psd
  have hYt : (Y * Yᴴ).trace = 1 := by rw [← hY]; exact hP.trace_eq
  have hε0 : 0 ≤ ε := (diamondError_nonneg _ _).trans hε
  refine le_entanglementOfFormation ⟨n, m, rfl⟩ fun n' m' hm' => ?_
  rw [mixedOperationalChannel_congr Pr hm'.symm] at hε
  set B := (qmi (NLQC.Papers.CleveMay.correlationState U P φ₁) -
    qmi (NLQC.Papers.CleveMay.correlationState U P φ₂)) / 2
  set f : Fin n' → (ιB → ℂ) → ℝ := fun k φ =>
    overlap (Pr.componentProtocol m' k).coherentProtocol.globalIsometry U Y φ
  set d := Fintype.card ιA
  have hfle : ∀ k φ, IsUnitVector φ → f k φ ≤ 1 := fun k φ hφ =>
    overlap_le_one (Pr.componentProtocol m' k).coherentProtocol.isIsometry_globalIsometry hU1 hYt hφ
  have hcomp : ∀ k, B - (robustError d (1 - f k φ₁) + robustError d (1 - f k φ₂)) / 2 ≤
      resourceEntropy (m'.component k) := fun k =>
    resourceEntropy_ge_of_overlap (Pr.componentProtocol m' k).coherentProtocol P hU1 hP hY h₁ h₂
      (by linarith [hfle k φ₁ h₁]) (by linarith [hfle k φ₂ h₂]) (by simp [f]) (by simp [f])
  have hsum : ∀ φ, IsUnitVector φ → ∑ k, m'.weight k * (1 - f k φ) ≤ ε := fun φ hφ => by
    have := one_sub_le_sum_overlap Pr m' hU1 hYt hφ
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, m'.weight_sum]
    simp only [f] at this ⊢
    linarith
  have hjensen : ∀ φ, IsUnitVector φ →
      ∑ k, m'.weight k * robustError d (1 - f k φ) ≤ robustError d ε := fun φ hφ =>
    (sum_mul_robustError_le Finset.univ (fun k _ => m'.weight_nonneg k) m'.weight_sum
      (fun k _ => by linarith [hfle k φ hφ]) d).trans
      (monotoneOn_robustError d (Finset.sum_nonneg fun k _ =>
        mul_nonneg (m'.weight_nonneg k) (by linarith [hfle k φ hφ])) hε0 (hsum φ hφ))
  have hexp : ∑ k, m'.weight k *
      (B - (robustError d (1 - f k φ₁) + robustError d (1 - f k φ₂)) / 2) =
      B - (∑ k, m'.weight k * robustError d (1 - f k φ₁) +
        ∑ k, m'.weight k * robustError d (1 - f k φ₂)) / 2 := by
    have e : ∀ k, m'.weight k *
        (B - (robustError d (1 - f k φ₁) + robustError d (1 - f k φ₂)) / 2) =
        m'.weight k * B - (m'.weight k * robustError d (1 - f k φ₁) +
          m'.weight k * robustError d (1 - f k φ₂)) / 2 := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, ← Finset.sum_mul,
      m'.weight_sum, one_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  have hle : ∑ k, m'.weight k *
      (B - (robustError d (1 - f k φ₁) + robustError d (1 - f k φ₂)) / 2) ≤ averageEntropy m' :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcomp k) (m'.weight_nonneg k)
  linarith [hjensen φ₁ h₁, hjensen φ₂ h₂]

end Mixed

/-! ## The reference on Bob's side -/

section Swap

theorem resourceEntropy_swap {ρA ρB : Type} [Fintype ρA] [Fintype ρB] [DecidableEq ρA]
    [DecidableEq ρB] {η : ρA × ρB → ℂ} (hη : IsUnitVector η) :
    resourceEntropy (fun r : ρB × ρA => η (r.2, r.1)) = resourceEntropy η := by
  have h : ptraceB ρB ρA (vecMulVec (fun r : ρB × ρA => η (r.2, r.1))
      (star fun r : ρB × ρA => η (r.2, r.1))) = ptraceA ρA ρB (vecMulVec η (star η)) := by
    ext b b'
    simp [ptraceB_apply, ptraceA_apply, vecMulVec_apply]
  rw [← NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy,
    ← NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy, h,
    vonNeumannEntropy_ptraceA_pure hη]

variable {ιA ιB ρA ρB κA κB μA μB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq εA] [DecidableEq εB]

/-- **[CM]'s bound with the reference on Bob's input**: for a state `P_{Q B}`
and inputs `φ₁, φ₂` of `A`, with `λᵢ = I(Q : B)` after `U`, every protocol with
quantum messages implementing `U` up to diamond error `ε` has
`S(R) ≥ (λ₁ − λ₂)/2 − Δ(|B|, ε)`. -/
theorem resourceEntropy_ge_controllableCorrelation_robust_swap [Nonempty ιA] [Nonempty ιB]
    (Pr : PureProtocol ιA ιB ρA ρB κA κB μA μB ιA ιB εA εB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj U) ≤ ε)
    {P : Matrix (ιB × ιB) (ιB × ιB) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιA → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂) :
    (qmi (NLQC.Papers.CleveMay.correlationState
          (U.submatrix (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA)) P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState
          (U.submatrix (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA)) P φ₂)) / 2 -
        robustError (Fintype.card ιB) ε ≤ resourceEntropy Pr.resource := by
  have hU' : U.submatrix (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA) ∈
      unitaryGroup (ιB × ιA) ℂ := by
    rw [mem_unitaryGroup_iff'] at hU ⊢
    exact IsIsometry.submatrix_equiv (show IsIsometry U from hU) _ _
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr.swap P hU'
    ((Pr.diamondError_swap_le U).trans hε) hP h₁ h₂
  rwa [show resourceEntropy Pr.swap.resource = resourceEntropy Pr.resource from
    resourceEntropy_swap Pr.resource_unit] at h

/-- The same with the reference on Bob's side, for LOSCC with a pure resource. -/
theorem resourceEntropy_ge_controllableCorrelation_loscc_swap
    {σA σB ηA ηB : Type} [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
    [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    {P : Matrix (ιB × ιB) (ιB × ιB) ℂ} (hP : IsDensity P) {φ₁ φ₂ : ιA → ℂ}
    (h₁ : IsUnitVector φ₁) (h₂ : IsUnitVector φ₂)
    (Pr : ClassicalCommunication.FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB
      ιA ιB εA εB) {ε : ℝ} (hε : diamondError Pr.operationalChannel (adConj U) ≤ ε) :
    (qmi (NLQC.Papers.CleveMay.correlationState
          (U.submatrix (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA)) P φ₁) -
        qmi (NLQC.Papers.CleveMay.correlationState
          (U.submatrix (Equiv.prodComm ιB ιA) (Equiv.prodComm ιB ιA)) P φ₂)) / 2 -
        robustError (Fintype.card ιB) ε ≤ resourceEntropy Pr.resource := by
  have : Nonempty ιB := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hP.trace_eq
    simp [trace] at this
  have : Nonempty ιA := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [IsUnitVector] at h₁
  have hε' : diamondError Pr.coherentProtocol.operationalChannel (adConj U) ≤ ε := by
    rw [Pr.coherentProtocol_operationalChannel]; exact hε
  exact resourceEntropy_ge_controllableCorrelation_robust_swap Pr.coherentProtocol hU hε' hP h₁ h₂

end Swap

end NLQC.Entropy.CleveMay
