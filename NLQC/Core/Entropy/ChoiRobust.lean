module

public import NLQC.Core.Entropy.ChoiLower
public import NLQC.Papers.CleveMay.CleveMayRobust

@[expose] public section

/-!
# The Choi-state lower bound with error
-/

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core
open scoped Kronecker ComplexOrder

section Overlap

variable {Xa Ea Xb Eb : Type*} [Fintype Xa] [DecidableEq Xa] [Fintype Ea] [DecidableEq Ea]
  [Fintype Xb] [DecidableEq Xb] [Fintype Eb] [DecidableEq Eb]

/-- The overlap `Σₑ |⟨c, w(·, e)⟩|²` of a vector on `(X_A × E_A) × (X_B × E_B)`
with `c ⊗ ·`, for `c` on `X_A × X_B`. -/
noncomputable def choiOverlap (c : Xa × Xb → ℂ) (w : (Xa × Ea) × (Xb × Eb) → ℂ) : ℝ :=
  ∑ e : Ea × Eb, Complex.normSq (∑ x : Xa × Xb, star (c x) * w ((x.1, e.1), (x.2, e.2)))

/-- `w` with its registers grouped as `(X_A × X_B) × (E_A × E_B)`. -/
def sideSwap (w : (Xa × Ea) × (Xb × Eb) → ℂ) : (Xa × Xb) × (Ea × Eb) → ℂ :=
  fun p => w ((p.1.1, p.2.1), (p.1.2, p.2.2))

omit [DecidableEq Xa] [DecidableEq Ea] [DecidableEq Xb] [DecidableEq Eb] in
theorem sum_normSq_sideSwap (w : (Xa × Ea) × (Xb × Eb) → ℂ) :
    ∑ p, Complex.normSq (sideSwap w p) = ∑ p, Complex.normSq (w p) :=
  (Equiv.prodProdProdComm Xa Xb Ea Eb).sum_comp fun p => Complex.normSq (w p)

omit [Fintype Xa] [Fintype Xb] [DecidableEq Xa] [DecidableEq Ea] [DecidableEq Xb]
  [DecidableEq Eb] in
theorem margOuter_vecMulVec (w : (Xa × Ea) × (Xb × Eb) → ℂ) :
    margOuter (vecMulVec w (star w)) =
      ptraceB (Xa × Xb) (Ea × Eb) (vecMulVec (sideSwap w) (star (sideSwap w))) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [margOuter, ptraceB_apply, vecMulVec_apply, sideSwap, Fintype.sum_prod_type]

omit [Fintype Xa] [DecidableEq Xa] [DecidableEq Xb] [DecidableEq Ea] [DecidableEq Eb] in
theorem ptraceB_vecMulVec_product' (c : Xa → ℂ) (γ : Ea → ℂ) :
    ptraceB Xa Ea (vecMulVec (fun p => c p.1 * γ p.2) (star fun p => c p.1 * γ p.2)) =
      ((∑ e, Complex.normSq (γ e) : ℝ) : ℂ) • vecMulVec c (star c) := by
  ext a a'
  simp only [ptraceB_apply, vecMulVec_apply, Pi.star_apply, star_mul', Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

section Gram

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The row matrix `⟨z|`. -/
def braRow (z : n → ℂ) : Matrix Unit n ℂ := of fun _ j => star (z j)

omit [Fintype n] [DecidableEq n] in
theorem braRow_gram (z : n → ℂ) : (braRow z)ᴴ * braRow z = vecMulVec z (star z) := by
  ext i j
  simp [braRow, Matrix.mul_apply, vecMulVec_apply]

omit [DecidableEq n] in
theorem norm_braRow_sq (z : n → ℂ) : ‖braRow z‖ ^ 2 = ∑ j, Complex.normSq (z j) := by
  rw [frobNorm_sq]
  simp [braRow, Complex.sq_norm]

/-- Pure states of nearby unit vectors are close in trace norm:
`‖|w⟩⟨w| − |u⟩⟨u|‖₁ ≤ 2 ‖w − u‖`. -/
theorem traceNorm_vecMulVec_sub_le {w u : n → ℂ} (hw : IsUnitVector w) (hu : IsUnitVector u)
    {t : ℝ} (ht : 0 ≤ t) (hd : ∑ j, Complex.normSq (w j - u j) ≤ t ^ 2) :
    NLQC.traceNorm (vecMulVec w (star w) - vecMulVec u (star u)) ≤ 2 * t := by
  have hg := NLQC.Core.traceNorm_gram_sub_le (braRow w) (braRow u)
  rw [braRow_gram, braRow_gram] at hg
  have hn : ∀ z : n → ℂ, IsUnitVector z → ‖braRow z‖ = 1 := fun z hz => by
    have h := norm_braRow_sq z
    rw [show (∑ j, Complex.normSq (z j)) = 1 from hz] at h
    have := norm_nonneg (braRow z)
    nlinarith
  have hsub : braRow w - braRow u = braRow (w - u) := by
    ext i j
    simp [braRow]
  have hd' : ‖braRow (w - u)‖ ≤ t := by
    have h := norm_braRow_sq (w - u)
    simp only [Pi.sub_apply] at h
    rw [← h] at hd
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (braRow (w - u))]
  rw [hsub, hn w hw, hn u hu] at hg
  linarith

end Gram

omit [DecidableEq Ea] [DecidableEq Eb] in
/-- The mutual information of a pure state is twice the entropy of a marginal. -/
theorem qmi_vecMulVec {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {v : X × Y → ℂ} (hv : IsUnitVector v) :
    qmi (vecMulVec v (star v)) = 2 * vonNeumannEntropy (ptraceA X Y (vecMulVec v (star v))) := by
  unfold qmi
  rw [vonNeumannEntropy_ptraceA_pure hv, vonNeumannEntropy_pure hv]
  ring

/-- **Near the Choi state, the entanglement is near the Choi entropy**: a unit
vector `w` on `(X_A × E_A) × (X_B × E_B)` with overlap at least `1 − δ` on
`c ⊗ ·` has entanglement at least `S(c) − Δ(|X_A|, δ)/2`. -/
theorem sub_robustError_le_ent {c : Xa × Xb → ℂ} (hc : IsUnitVector c)
    {w : (Xa × Ea) × (Xb × Eb) → ℂ} (hw : IsUnitVector w) {δ : ℝ} (hδ : 0 ≤ δ)
    (ho : 1 - δ ≤ choiOverlap c w) :
    vonNeumannEntropy (ptraceA Xa Xb (vecMulVec c (star c))) -
      CleveMay.robustError (Fintype.card Xa) δ / 2 ≤ ent w := by
  have hw' : IsUnitVector (sideSwap w) := by
    unfold IsUnitVector; rw [sum_normSq_sideSwap]; exact hw
  have hE : Nonempty (Ea × Eb) := by
    have h0 : ∑ p, Complex.normSq (w p) ≠ 0 := by
      rw [show (∑ p, Complex.normSq (w p)) = 1 from hw]; exact one_ne_zero
    obtain ⟨p, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact ⟨(p.1.2, p.2.2)⟩
  obtain ⟨γ, hγ, hnear⟩ := CleveMay.exists_unit_near_product hw' hc hδ ho
  set u : (Xa × Xb) × (Ea × Eb) → ℂ := fun p => c p.1 * γ p.2
  have hu : IsUnitVector u := by
    unfold IsUnitVector
    simp only [u, Complex.normSq_mul, Fintype.sum_prod_type (f := fun p : (Xa × Xb) × (Ea × Eb) =>
      Complex.normSq (c p.1) * Complex.normSq (γ p.2))]
    rw [← Finset.sum_mul_sum, show (∑ x, Complex.normSq (c x)) = 1 from hc,
      show (∑ e, Complex.normSq (γ e)) = 1 from hγ, one_mul]
  have hσ : ptraceB (Xa × Xb) (Ea × Eb) (vecMulVec u (star u)) = vecMulVec c (star c) := by
    rw [ptraceB_vecMulVec_product', show (∑ e, Complex.normSq (γ e)) = 1 from hγ,
      Complex.ofReal_one, one_smul]
  have hρ : IsDensity (margOuter (vecMulVec w (star w))) := by
    rw [margOuter_vecMulVec]; exact (IsDensity.vecMulVec hw').ptraceB
  have htn : NLQC.traceNorm (margOuter (vecMulVec w (star w)) - vecMulVec c (star c)) / 2 ≤
      Real.sqrt (2 * δ) := by
    rw [margOuter_vecMulVec, ← hσ, ← map_sub]
    have h1 := traceNorm_ptraceB_le (vecMulVec (sideSwap w) (star (sideSwap w)) -
      vecMulVec u (star u))
    have h2 := traceNorm_vecMulVec_sub_le hw' hu (Real.sqrt_nonneg (2 * δ))
      (by rw [Real.sq_sqrt (by linarith)]; exact hnear)
    linarith
  have hcont := abs_qmi_sub_le hρ (IsDensity.vecMulVec hc) htn
  have hdp := qmi_margOuter_le (IsDensity.vecMulVec hw)
  rw [qmi_vecMulVec hc] at hcont
  rw [qmi_vecMulVec hw, ← ent_of_unit hw] at hdp
  have hR : 3 * Real.sqrt (2 * δ) * (Real.log (Fintype.card Xa) / Real.log 2) +
      2 * afwG (Real.sqrt (2 * δ)) = CleveMay.robustError (Fintype.card Xa) δ := rfl
  rw [hR] at hcont
  linarith [(abs_le.mp hcont).1]

omit [DecidableEq Xa] [DecidableEq Xb] [DecidableEq Ea] [DecidableEq Eb] in
theorem choiOverlap_real_smul (c : Xa × Xb → ℂ) (s : ℝ) (w : (Xa × Ea) × (Xb × Eb) → ℂ) :
    choiOverlap c ((s : ℂ) • w) = s ^ 2 * choiOverlap c w := by
  unfold choiOverlap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (s : ℂ), ← Finset.mul_sum,
    Complex.normSq_mul, Complex.normSq_ofReal]
  ring

omit [DecidableEq Xa] [DecidableEq Xb] [DecidableEq Ea] [DecidableEq Eb] in
theorem choiOverlap_zero (c : Xa × Xb → ℂ) :
    choiOverlap c (0 : (Xa × Ea) × (Xb × Eb) → ℂ) = 0 := by
  simp [choiOverlap]

/-- The normalization of a nonzero vector. -/
theorem exists_normalize {ι : Type*} [Fintype ι] {w : ι → ℂ} {p : ℝ}
    (hp : ∑ q, Complex.normSq (w q) = p) (hp0 : 0 < p) :
    ∃ s : ℝ, s ^ 2 * p = 1 ∧ IsUnitVector ((s : ℂ) • w) := by
  refine ⟨(Real.sqrt p)⁻¹, by rw [inv_pow, Real.sq_sqrt hp0.le, inv_mul_cancel₀ hp0.ne'], ?_⟩
  unfold IsUnitVector
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    ← Finset.mul_sum,
    hp, ← sq, inv_pow, Real.sq_sqrt hp0.le, inv_mul_cancel₀ hp0.ne']

theorem eq_zero_of_sum_normSq_eq_zero {ι : Type*} [Fintype ι] {w : ι → ℂ}
    (h : ∑ q, Complex.normSq (w q) = 0) : w = 0 := by
  funext q
  have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg (w q)).mp h q
    (Finset.mem_univ _)
  simpa using this

omit [DecidableEq Xa] [DecidableEq Ea] [DecidableEq Xb] [DecidableEq Eb] in
/-- Bessel for an unnormalized vector: the overlap is at most `‖w‖²`. -/
theorem choiOverlap_le {c : Xa × Xb → ℂ} (hc : IsUnitVector c) (w : (Xa × Ea) × (Xb × Eb) → ℂ) :
    choiOverlap c w ≤ ∑ q, Complex.normSq (w q) := by
  set p := ∑ q, Complex.normSq (w q) with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun q _ => Complex.normSq_nonneg (w q)
  rcases hp0.eq_or_lt with h0 | h0
  · rw [eq_zero_of_sum_normSq_eq_zero h0.symm, choiOverlap_zero]
    exact hp0
  obtain ⟨s, hs, hv⟩ := exists_normalize hp.symm h0
  have hv' : IsUnitVector (sideSwap ((s : ℂ) • w)) := by
    unfold IsUnitVector; rw [sum_normSq_sideSwap]; exact hv
  have h := CleveMay.sum_normSq_overlap_le_one hv' hc
  change choiOverlap c ((s : ℂ) • w) ≤ 1 at h
  rw [choiOverlap_real_smul] at h
  nlinarith

omit [DecidableEq Xa] [DecidableEq Ea] in
theorem ent_real_smul (s : ℝ) (w : (Xa × Ea) × (Xb × Eb) → ℂ) :
    ent ((s : ℂ) • w) = s ^ 2 * ent w := by
  unfold ent
  rw [vecMulVec_real_smul, map_smul]
  set M := ptraceA (Xa × Ea) (Xb × Eb) (vecMulVec w (star w))
  have ht : (0 : ℝ) ≤ s ^ 2 := sq_nonneg s
  have htr : ((((s ^ 2 : ℝ) : ℂ) • M).trace).re = s ^ 2 * M.trace.re := by
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  unfold wEnt
  rw [htr]
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  rcases eq_or_ne M.trace.re 0 with h1 | h1
  · simp [h1]
  · have : ((s ^ 2 * M.trace.re)⁻¹ : ℝ) * s ^ 2 = (M.trace.re)⁻¹ := by
      rw [mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
    rw [smul_smul, ← Complex.ofReal_mul, this]
    ring

/-- **The scaled near-Choi bound**: a branch vector `w` with weight `p = ‖w‖²`
and overlap `o` has entanglement at least `p S(c) − p Δ(|X_A|, 1 − o/p)/2`. -/
theorem mul_sub_robustError_le_ent {c : Xa × Xb → ℂ} (hc : IsUnitVector c)
    (w : (Xa × Ea) × (Xb × Eb) → ℂ) :
    (∑ q, Complex.normSq (w q)) * vonNeumannEntropy (ptraceA Xa Xb (vecMulVec c (star c))) -
      (∑ q, Complex.normSq (w q)) * CleveMay.robustError (Fintype.card Xa)
        (1 - choiOverlap c w / ∑ q, Complex.normSq (w q)) / 2 ≤ ent w := by
  set p := ∑ q, Complex.normSq (w q) with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun q _ => Complex.normSq_nonneg (w q)
  rcases hp0.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [zero_mul, zero_div, sub_zero]; exact ent_nonneg w
  obtain ⟨s, hs, hv⟩ := exists_normalize hp.symm h0
  have hle := choiOverlap_le hc w
  have hδ : 0 ≤ 1 - choiOverlap c w / p := by
    rw [sub_nonneg, div_le_one h0]; exact hle
  have ho : 1 - (1 - choiOverlap c w / p) ≤ choiOverlap c ((s : ℂ) • w) := by
    rw [choiOverlap_real_smul, sub_sub_cancel, div_eq_mul_inv,
      (eq_inv_of_mul_eq_one_left hs).symm, mul_comm]
  have h := sub_robustError_le_ent hc hv hδ ho
  rw [ent_real_smul] at h
  have h' := mul_le_mul_of_nonneg_left h h0.le
  have e : p * (s ^ 2 * ent w) = ent w := by rw [← mul_assoc, mul_comm p, hs, one_mul]
  rw [e] at h'
  linarith

end Overlap

section Input

variable {ι κ ε : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ε]

omit [Fintype κ] [DecidableEq κ] in
theorem kronecker_one_mulVec_maxEntangled (U : Matrix κ ι ℂ) (z : κ × ι) :
    ((U ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ maxEntangled ι) z = U z.1 z.2 * (invSqrtCard ι : ℂ) := by
  obtain ⟨k, a⟩ := z
  simp [mulVec, dotProduct, Matrix.one_apply, maxEntangled, Fintype.sum_prod_type]

omit [Fintype κ] [Fintype ε] [DecidableEq κ] in
theorem amplifyStinespring_mulVec_maxEntangled (F : Matrix (κ × ε) ι ℂ) (z : κ × ι) (e : ε) :
    (amplifyStinespring F ι *ᵥ maxEntangled ι) (z, e) = F (z.1, e) z.2 * (invSqrtCard ι : ℂ) := by
  obtain ⟨k, a⟩ := z
  simp [amplifyStinespring, stinespringAncillaRegroup, mulVec, dotProduct, Matrix.one_apply,
    maxEntangled, Fintype.sum_prod_type]

end Input

section Protocol

open ClassicalCommunication

variable {ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB)

/-- The overlap of the branch vectors with the Choi vector, entrywise: the
coherent output on `Φ_{(AB)(AB)}` against `(U ⊗ 1)Φ` vanishes off the diagonal
of the copied labels and is the branch overlap on it. -/
theorem coherent_overlap_entry (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (u : εA) (x : σA) (y : σB)
    (e : ηA) (v : εB) (x' : σA) (y' : σB) (f : ηB) :
    (∑ z : (ιA × ιB) × (ιA × ιB),
      star (((U ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *ᵥ maxEntangled (ιA × ιB)) z) *
        (amplifyStinespring (P.coherentProtocol.globalIsometry.submatrix
          (outputRegroup ιA ιB _ _) id) (ιA × ιB) *ᵥ maxEntangled (ιA × ιB))
          (z, ((u, (x, (y, e))), (v, (x', (y', f)))))) =
      if x = x' ∧ y = y' then ∑ q : (ιA × ιA) × (ιB × ιB), star (choiVector U q) *
        branchVec P x y e f ((q.1, u), (q.2, v)) else 0 := by
  simp only [kronecker_one_mulVec_maxEntangled, amplifyStinespring_mulVec_maxEntangled,
    submatrix_apply, outputRegroup_apply, id, P.coherentProtocol_globalIsometry_apply]
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    refine Fintype.sum_equiv ((Equiv.prodProdProdComm ιA ιB ιA ιB).trans
      (Equiv.prodCongr (Equiv.prodComm ιA ιA) (Equiv.prodComm ιB ιB))) _ _ fun z => ?_
    obtain ⟨⟨o, o'⟩, ⟨r, s⟩⟩ := z
    simp only [Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply,
      Prod.map, Equiv.prodComm_apply, Prod.swap, branchVec_apply, choiVector,
      invSqrtCard_prod, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  · simp [h]

/-- **The test of the channel on `Φ` is the total branch overlap**:
`⟨(U ⊗ 1)Φ| (Λ ⊗ id)(Φ) |(U ⊗ 1)Φ⟩ = Σ_{xyef} Σ_{uv} |⟨Choi(U), w_{xyef}(·, uv)⟩|²`. -/
theorem re_trace_amplify_operationalChannel (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (vecMulVec ((U ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *ᵥ maxEntangled (ιA × ιB))
        (star ((U ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *ᵥ maxEntangled (ιA × ιB))) *
      amplify P.operationalChannel (ιA × ιB)
        (vecMulVec (maxEntangled (ιA × ιB)) (star (maxEntangled (ιA × ιB))))).trace.re =
      ∑ b : σA × (σB × (ηA × ηB)), choiOverlap (choiVector U)
        (branchVec P b.1 b.2.1 b.2.2.1 b.2.2.2) := by
  set F := P.coherentProtocol.globalIsometry.submatrix (outputRegroup ιA ιB _ _) id
  have hch : channelOf F = P.operationalChannel := by
    rw [← P.coherentProtocol_operationalChannel]; rfl
  rw [← hch, CleveMay.re_trace_amplify_channelOf]
  set g : (εA × (σA × (σB × ηA))) × (εB × (σA × (σB × ηB))) → ℂ := fun t =>
    ∑ z : (ιA × ιB) × (ιA × ιB),
      star (((U ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) *ᵥ maxEntangled (ιA × ιB)) z) *
        (amplifyStinespring F (ιA × ιB) *ᵥ maxEntangled (ιA × ιB)) (z, t) with hg
  change ∑ t, Complex.normSq (g t) = _
  set G : σA × (σB × (ηA × ηB)) → εA × εB → ℂ := fun b uv =>
    ∑ q : (ιA × ιA) × (ιB × ιB), star (choiVector U q) *
      branchVec P b.1 b.2.1 b.2.2.1 b.2.2.2 ((q.1, uv.1), (q.2, uv.2))
  have hgG : ∀ u x y e v x' y' f, g ((u, (x, (y, e))), (v, (x', (y', f)))) =
      if x = x' ∧ y = y' then G (x, (y, (e, f))) (u, v) else 0 := fun u x y e v x' y' f =>
    coherent_overlap_entry P U u x y e v x' y' f
  let emb : (σA × (σB × (ηA × ηB))) × (εA × εB) ↪
      (εA × (σA × (σB × ηA))) × (εB × (σA × (σB × ηB))) :=
    ⟨fun t => ((t.2.1, (t.1.1, (t.1.2.1, t.1.2.2.1))), (t.2.2, (t.1.1, (t.1.2.1, t.1.2.2.2)))),
      by
        rintro ⟨⟨x, y, e, f⟩, u, v⟩ ⟨⟨x', y', e', f'⟩, u', v'⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, -, -, h6⟩⟩ := h
        subst h1 h2 h3 h4 h5 h6
        rfl⟩
  have h1 : ∑ t ∈ Finset.univ.map emb, Complex.normSq (g t) = ∑ t, Complex.normSq (g t) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    rintro ⟨⟨u, x, y, e⟩, ⟨v, x', y', f⟩⟩ _ hq
    by_cases hd : x = x' ∧ y = y'
    · exfalso
      apply hq
      obtain ⟨rfl, rfl⟩ := hd
      exact Finset.mem_map.mpr ⟨((x, (y, (e, f))), (u, v)), Finset.mem_univ _, rfl⟩
    · rw [hgG, ite_eq_right_iff.mpr (fun h => absurd h hd), map_zero]
  rw [← h1, Finset.sum_map]
  have h2 : ∀ t, Complex.normSq (g (emb t)) = Complex.normSq (G t.1 t.2) := by
    rintro ⟨⟨x, y, e, f⟩, u, v⟩
    change Complex.normSq (g ((u, (x, (y, e))), (v, (x, (y, f))))) = _
    rw [hgG]
    simp
  simp only [h2]
  exact Fintype.sum_prod_type _

theorem trace_amplify_operationalChannel [Nonempty ιA] [Nonempty ιB] :
    (amplify P.operationalChannel (ιA × ιB)
      (vecMulVec (maxEntangled (ιA × ιB)) (star (maxEntangled (ιA × ιB))))).trace = 1 := by
  have hF : (P.coherentProtocol.globalIsometry.submatrix (outputRegroup ιA ιB _ _) id)ᴴ *
      P.coherentProtocol.globalIsometry.submatrix (outputRegroup ιA ιB _ _) id = 1 :=
    IsIsometry.submatrix_equiv P.coherentProtocol.isIsometry_globalIsometry
      (outputRegroup ιA ιB _ _) (Equiv.refl _)
  rw [← P.coherentProtocol_operationalChannel]
  exact CleveMay.trace_amplify_channelOf hF (isUnitVector_maxEntangled' (A := ιA × ιB))

/-- **The branches overlap with the Choi vector up to the diamond error**:
`Σ_{xyef} Σ_{uv} |⟨Choi(U), w_{xyef}(·, uv)⟩|² ≥ 1 − ε`. -/
theorem one_sub_diamondError_le_sum_choiOverlap [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) :
    1 - diamondError P.operationalChannel (adConj U) ≤
      ∑ b : σA × (σB × (ηA × ηB)), choiOverlap (choiVector U)
        (branchVec P b.1 b.2.1 b.2.2.1 b.2.2.2) := by
  have h := CleveMay.one_sub_re_trace_le (mem_unitaryGroup_iff'.mp hU)
    (isUnitVector_maxEntangled' (A := ιA × ιB)) (trace_amplify_operationalChannel P)
  rw [re_trace_amplify_operationalChannel] at h
  linarith

theorem sum_prod_four {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (g : α → β → γ → δ → M) :
    ∑ b : α × (β × (γ × δ)), g b.1 b.2.1 b.2.2.1 b.2.2.2 = ∑ x, ∑ y, ∑ e, ∑ f, g x y e f := by
  simp only [Fintype.sum_prod_type]

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] in
/-- The bound from the total branch overlap: if the branches have total overlap
at least `1 − ε` with the Choi vector, then `S(R) ≥ S(Choi(U)) − Δ(|A|², ε)/2`. -/
theorem choiEntropy_sub_robustError_le_of_overlap [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hover : 1 - ε ≤ ∑ b : σA × (σB × (ηA × ηB)), choiOverlap (choiVector U)
      (branchVec P b.1 b.2.1 b.2.2.1 b.2.2.2)) :
    choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 ≤
      resourceEntropy P.resource := by
  have hchoi := isUnitVector_choiVector hU
  have hS : vonNeumannEntropy (ptraceA (ιA × ιA) (ιB × ιB) (vecMulVec (choiVector U)
      (star (choiVector U)))) = choiEntropy U := by
    rw [vonNeumannEntropy_ptraceA_pure hchoi,
      NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy]
    rfl
  set d := Fintype.card (ιA × ιA)
  set w : σA × (σB × (ηA × ηB)) → ((ιA × ιA) × εA) × ((ιB × ιB) × εB) → ℂ :=
    fun b => branchVec P b.1 b.2.1 b.2.2.1 b.2.2.2
  set p : σA × (σB × (ηA × ηB)) → ℝ := fun b => ∑ q, Complex.normSq (w b q)
  set o : σA × (σB × (ηA × ηB)) → ℝ := fun b => choiOverlap (choiVector U) (w b)
  set δ : σA × (σB × (ηA × ηB)) → ℝ := fun b => 1 - o b / p b
  have hp0 : ∀ b, 0 ≤ p b := fun b => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  have ho0 : ∀ b, 0 ≤ o b := fun b => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  have hop : ∀ b, o b ≤ p b := fun b => choiOverlap_le hchoi (w b)
  have hpsum : ∑ b, p b = 1 :=
    (sum_prod_four fun x y e f => ∑ q, Complex.normSq (branchVec P x y e f q)).trans
      (sum_normSq_branchVec P)
  have hent : ∑ b, ent (w b) ≤ resourceEntropy P.resource :=
    ((sum_prod_four fun x y e f => ent (branchVec P x y e f)).trans_le (sum_ent_branchVec_le P))
  have hδ0 : ∀ b, 0 ≤ δ b := fun b => by
    simp only [δ]
    rcases (hp0 b).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, sub_zero]; exact zero_le_one
    · rw [sub_nonneg, div_le_one h0]; exact hop b
  have hpδ : ∀ b, p b * δ b = p b - o b := fun b => by
    simp only [δ]
    rcases (hp0 b).eq_or_lt with h0 | h0
    · have : o b = 0 := le_antisymm (h0 ▸ hop b) (ho0 b)
      rw [← h0, this]; ring
    · field_simp
  have hsumδ : ∑ b, p b * δ b ≤ ε := by
    simp only [hpδ, Finset.sum_sub_distrib, hpsum]
    linarith
  have hjensen : ∑ b, p b * CleveMay.robustError d (δ b) ≤ CleveMay.robustError d ε :=
    (CleveMay.sum_mul_robustError_le Finset.univ (fun b _ => hp0 b) hpsum (fun b _ => hδ0 b)
      d).trans (CleveMay.monotoneOn_robustError d
        (Finset.sum_nonneg fun b _ => mul_nonneg (hp0 b) (hδ0 b)) hε0 hsumδ)
  have hbranch : ∀ b, p b * choiEntropy U - p b * CleveMay.robustError d (δ b) / 2 ≤
      ent (w b) := fun b => by
    have := mul_sub_robustError_le_ent hchoi (w b)
    rw [hS] at this
    exact this
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hbranch b
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpsum, one_mul, ← Finset.sum_div] at hsum
  linarith

/-- **[WSM]'s converse with error, single shot**: every one-round LOSCC protocol
with a pure resource that implements the unitary `U` up to diamond error `ε` has
`S(R) ≥ S(Choi(U)) − Δ(|A|², ε)/2`, i.e.
`S(R) ≥ S(Choi(U)) − 3 √(2ε) log₂ |A| − g(√(2ε))` (`choiEntropy_sub_le`). -/
theorem choiEntropy_sub_robustError_le [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError P.operationalChannel (adConj U) ≤ ε) :
    choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 ≤
      resourceEntropy P.resource := by
  have h := one_sub_diamondError_le_sum_choiOverlap P hU
  exact choiEntropy_sub_robustError_le_of_overlap P hU ((diamondError_nonneg _ _).trans hε)
    (by linarith)

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- The total branch overlap is at most one. -/
theorem sum_choiOverlap_le_one [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) :
    ∑ b : σA × (σB × (ηA × ηB)), choiOverlap (choiVector U)
      (branchVec P b.1 b.2.1 b.2.2.1 b.2.2.2) ≤ 1 := by
  have h := (sum_prod_four fun x y e f => ∑ q, Complex.normSq (branchVec P x y e f q)).trans
    (sum_normSq_branchVec P)
  rw [← h]
  exact Finset.sum_le_sum fun b _ => choiOverlap_le (isUnitVector_choiVector hU) _

/-- The overlaps of the components of a mixed resource average to at least
`1 − ε` (the test is linear in the channel). -/
theorem one_sub_diamondError_le_sum_weight_choiOverlap [Nonempty ιA] [Nonempty ιB] {n : ℕ}
    (m : MixedResource ρA ρB n) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) :
    1 - diamondError (P.mixedOperationalChannel m) (adConj U) ≤
      ∑ k, m.weight k * ∑ b : σA × (σB × (ηA × ηB)), choiOverlap (choiVector U)
        (branchVec (P.componentProtocol m k) b.1 b.2.1 b.2.2.1 b.2.2.2) := by
  have htr : (amplify (P.mixedOperationalChannel m) (ιA × ιB)
      (vecMulVec (maxEntangled (ιA × ιB)) (star (maxEntangled (ιA × ιB))))).trace = 1 := by
    unfold FiniteClassicalProtocol.mixedOperationalChannel
    rw [CleveMay.amplify_sum_smul, trace_sum]
    simp only [trace_smul, trace_amplify_operationalChannel, smul_eq_mul, mul_one]
    exact_mod_cast m.weight_sum
  have key := CleveMay.one_sub_re_trace_le (mem_unitaryGroup_iff'.mp hU)
    (isUnitVector_maxEntangled' (A := ιA × ιB)) htr
  set δ := diamondError (P.mixedOperationalChannel m) (adConj U)
  unfold FiniteClassicalProtocol.mixedOperationalChannel at key
  rw [CleveMay.amplify_sum_smul, Matrix.mul_sum, trace_sum, Complex.re_sum] at key
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_trace_amplify_operationalChannel] at key
  linarith

/-- The mixed bound for one decomposition: `Σₖ wₖ S(ηₖ) ≥ S(Choi(U)) − Δ(|A|², ε)/2`. -/
theorem averageEntropy_ge_choiEntropy_robust [Nonempty ιA] [Nonempty ιB] {n : ℕ}
    (m : MixedResource ρA ρB n) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError (P.mixedOperationalChannel m) (adConj U) ≤ ε) :
    choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 ≤ averageEntropy m := by
  have hε0 : 0 ≤ ε := (diamondError_nonneg _ _).trans hε
  set d := Fintype.card (ιA × ιA)
  set o : Fin n → ℝ := fun k => ∑ b : σA × (σB × (ηA × ηB)), choiOverlap (choiVector U)
    (branchVec (P.componentProtocol m k) b.1 b.2.1 b.2.2.1 b.2.2.2)
  have ho1 : ∀ k, o k ≤ 1 := fun k => sum_choiOverlap_le_one (P.componentProtocol m k) hU
  have hcomp : ∀ k, choiEntropy U - CleveMay.robustError d (1 - o k) / 2 ≤
      resourceEntropy (m.component k) := fun k =>
    choiEntropy_sub_robustError_le_of_overlap (P.componentProtocol m k) hU
      (by linarith [ho1 k]) (by simp [o])
  have hsum : ∑ k, m.weight k * (1 - o k) ≤ ε := by
    have := one_sub_diamondError_le_sum_weight_choiOverlap P m hU
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, m.weight_sum]
    simp only [o] at this ⊢
    linarith
  have hjensen : ∑ k, m.weight k * CleveMay.robustError d (1 - o k) ≤
      CleveMay.robustError d ε :=
    (CleveMay.sum_mul_robustError_le Finset.univ (fun k _ => m.weight_nonneg k) m.weight_sum
      (fun k _ => by linarith [ho1 k]) d).trans
      (CleveMay.monotoneOn_robustError d (Finset.sum_nonneg fun k _ =>
        mul_nonneg (m.weight_nonneg k) (by linarith [ho1 k])) hε0 hsum)
  have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hcomp k) (m.weight_nonneg k)
  have hexp : ∑ k, m.weight k * (choiEntropy U - CleveMay.robustError d (1 - o k) / 2) =
      choiEntropy U - (∑ k, m.weight k * CleveMay.robustError d (1 - o k)) / 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, m.weight_sum, one_mul,
      Finset.sum_div, mul_div_assoc]
  rw [hexp] at hle
  change _ ≤ averageEntropy m at hle
  linarith

/-- **[WSM]'s converse with error, for a mixed resource**: if the mixed channel of
an LOSCC protocol implements `U` up to diamond error `ε`, the resource has
`E_F ≥ S(Choi(U)) − Δ(|A|², ε)/2`, with the same loss as for a pure resource. -/
theorem entanglementOfFormation_ge_choiEntropy_robust [Nonempty ιA] [Nonempty ιB] {n : ℕ}
    (m : MixedResource ρA ρB n) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError (P.mixedOperationalChannel m) (adConj U) ≤ ε) :
    choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 ≤
      entanglementOfFormation (mixedDensity m) := by
  refine le_entanglementOfFormation ⟨n, m, rfl⟩ fun n' m' hm' => ?_
  rw [mixedOperationalChannel_congr P hm'.symm] at hε
  exact averageEntropy_ge_choiEntropy_robust P m' hU hε

/-- `Δ(|A|², ε)/2 = 3 √(2ε) log₂ |A| + g(√(2ε))`. -/
theorem robustError_card_prod_self_div_two (A : Type*) [Fintype A] [Nonempty A] (ε : ℝ) :
    CleveMay.robustError (Fintype.card (A × A)) ε / 2 =
      3 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card A) + afwG (Real.sqrt (2 * ε)) := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [CleveMay.robustError, Fintype.card_prod, Nat.cast_mul, Real.log_mul hA hA, Real.logb]
  ring

/-- **[WSM]'s converse with error, closed form**: diamond error `ε` costs at most
`3 √(2ε) log₂ |A| + g(√(2ε))`. -/
theorem choiEntropy_sub_le [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError P.operationalChannel (adConj U) ≤ ε) :
    choiEntropy U - 3 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card ιA) -
      afwG (Real.sqrt (2 * ε)) ≤ resourceEntropy P.resource := by
  have h := choiEntropy_sub_robustError_le P hU hε
  rw [robustError_card_prod_self_div_two] at h
  linarith

/-- The closed form for a mixed resource. -/
theorem entanglementOfFormation_ge_choiEntropy_sub [Nonempty ιA] [Nonempty ιB] {n : ℕ}
    (m : MixedResource ρA ρB n) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError (P.mixedOperationalChannel m) (adConj U) ≤ ε) :
    choiEntropy U - 3 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card ιA) -
      afwG (Real.sqrt (2 * ε)) ≤ entanglementOfFormation (mixedDensity m) := by
  have h := entanglementOfFormation_ge_choiEntropy_robust P m hU hε
  rw [robustError_card_prod_self_div_two] at h
  linarith

end Protocol

end NLQC.Entropy

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core ClassicalCommunication

section Quantum

variable {ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB εA εB : Type}
  [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB]
  [Fintype μA] [Fintype μB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
  [Fintype εA] [Fintype εB]
  [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA]
  [DecidableEq κB] [DecidableEq μA] [DecidableEq μB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA] [DecidableEq εB]
  [Nonempty μA] [Nonempty μB]

omit [DecidableEq ρB] in
theorem resourceEntropy_prodResource_maxEntangled {η : ρA × ρB → ℂ} (hη : IsUnitVector η) :
    resourceEntropy (prodResource (maxEntangled (μA × μB)) η) =
      resourceEntropy η + Real.logb 2 (Fintype.card μA * Fintype.card μB) := by
  rw [resourceEntropy_prodResource isUnitVector_maxEntangled' hη, resourceEntropy_maxEntangled,
    Fintype.card_prod, Nat.cast_mul]
  ring

omit [DecidableEq ρB] in
theorem averageEntropy_teleportResource {n : ℕ} (m : MixedResource ρA ρB n) :
    averageEntropy (teleportResource (μA := μA) (μB := μB) m) =
      averageEntropy m + Real.logb 2 (Fintype.card μA * Fintype.card μB) := by
  unfold averageEntropy
  change ∑ k, m.weight k * resourceEntropy (prodResource (maxEntangled (μA × μB))
    (m.component k)) = _
  simp only [resourceEntropy_prodResource_maxEntangled (m.component_unit _), mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, m.weight_sum, one_mul]

variable (P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB μA μB σA σB ηA ηB ιA ιB εA εB)

/-- **[WSM]'s converse with quantum messages**: a one-round protocol with quantum
messages `μA`, `μB` and a pure resource that implements `U` exactly has
`S(R) + log₂(|μA| |μB|) ≥ S(Choi(U))` (teleport the messages,
`NLQC.Core.teleport`). -/
theorem choiEntropy_le_resourceEntropy_quantum [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (hex : P.operationalChannel = adConj U) :
    choiEntropy U ≤
      resourceEntropy P.resource + Real.logb 2 (Fintype.card μA * Fintype.card μB) := by
  have h := choiEntropy_le_resourceEntropy (teleport (stdErrorBasis μA) (stdErrorBasis μB) P) hU
    (by rw [operationalChannel_teleport]; exact hex)
  rwa [show (teleport (stdErrorBasis μA) (stdErrorBasis μB) P).resource =
    prodResource (maxEntangled (μA × μB)) P.resource from rfl,
    resourceEntropy_prodResource_maxEntangled P.resource_unit] at h

/-- **With quantum messages and error**: diamond error `ε` gives
`S(R) + log₂(|μA| |μB|) ≥ S(Choi(U)) − Δ(|A|², ε)/2`. -/
theorem choiEntropy_sub_robustError_le_quantum [Nonempty ιA] [Nonempty ιB]
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError P.operationalChannel (adConj U) ≤ ε) :
    choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 ≤
      resourceEntropy P.resource + Real.logb 2 (Fintype.card μA * Fintype.card μB) := by
  have hε' : diamondError (teleport (stdErrorBasis μA) (stdErrorBasis μB) P).operationalChannel
      (adConj U) ≤ ε := by rw [operationalChannel_teleport]; exact hε
  have h := choiEntropy_sub_robustError_le (teleport (stdErrorBasis μA) (stdErrorBasis μB) P) hU hε'
  rwa [show (teleport (stdErrorBasis μA) (stdErrorBasis μB) P).resource =
    prodResource (maxEntangled (μA × μB)) P.resource from rfl,
    resourceEntropy_prodResource_maxEntangled P.resource_unit] at h

/-- **With quantum messages, error and a mixed resource**:
`E_F(ρ) + log₂(|μA| |μB|) ≥ S(Choi(U)) − Δ(|A|², ε)/2`. -/
theorem entanglementOfFormation_ge_choiEntropy_robust_quantum [Nonempty ιA] [Nonempty ιB]
    {n : ℕ} (m : MixedResource ρA ρB n) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) {ε : ℝ}
    (hε : diamondError (P.mixedOperationalChannel m) (adConj U) ≤ ε) :
    choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 ≤
      entanglementOfFormation (mixedDensity m) +
        Real.logb 2 (Fintype.card μA * Fintype.card μB) := by
  have key : choiEntropy U - CleveMay.robustError (Fintype.card (ιA × ιA)) ε / 2 -
      Real.logb 2 (Fintype.card μA * Fintype.card μB) ≤
        entanglementOfFormation (mixedDensity m) := by
    refine le_entanglementOfFormation ⟨n, m, rfl⟩ fun n' m' hm' => ?_
    rw [mixedOperationalChannel_congr P hm'.symm] at hε
    have hε' : diamondError
        ((teleport (stdErrorBasis μA) (stdErrorBasis μB) P).mixedOperationalChannel
          (teleportResource m')) (adConj U) ≤ ε := by
      rw [mixedOperationalChannel_teleport]; exact hε
    have h := averageEntropy_ge_choiEntropy_robust
      (teleport (stdErrorBasis μA) (stdErrorBasis μB) P) (teleportResource m') hU hε'
    rw [averageEntropy_teleportResource] at h
    linarith
  linarith

end Quantum

end NLQC.Entropy
