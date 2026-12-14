module

public import NLQC.Core.Protocols.SixStateLevelTwoSound
public import NLQC.Math.PsdCertSqrtTwo

@[expose] public section

/-!
# Exact level-two certificates over `ℚ(√2)` for the lossy six-state game
-/

namespace NLQC.Core.SixStateLevelTwo

open Matrix NLQC.Math NLQC.Math.KeyedSum NLQC NLQC.ClassicalCommunication
  NLQC.Core.ConstrainedGame NLQC.Core.LossMultiBasis NLQC.Core.DecoderScore NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-- **An exact certificate over `ℚ(√2)`**: words, the rows of `N₀` and `N₁` (zigzag-encoded), the
rational and `√2` parts of `2 half κ` and `2 half λ`, and the positivity data of `N₀ + √2 N₁`. -/
structure ExactCert where
  /-- Alice's words. -/
  wa : List (List ℕ)
  /-- Bob's words. -/
  wb : List (List ℕ)
  /-- The rows of `N₀`. -/
  rows0 : List (List ℕ)
  /-- The rows of `N₁`. -/
  rows1 : List (List ℕ)
  /-- Rational part of `2 half κ`. -/
  kap0 : ℤ
  /-- `√2` part of `2 half κ`. -/
  kap1 : ℤ
  /-- Rational part of `2 half λ`. -/
  lam0 : ℤ
  /-- `√2` part of `2 half λ`. -/
  lam1 : ℤ
  /-- Half the scale. -/
  half : ℕ
  /-- The positivity data of `N₀ + √2 N₁`. -/
  face : PsdCertSqrtTwo.Data2

/-- The rational part as a level-two certificate (no positivity data). -/
def ExactCert.c0 (E : ExactCert) : Cert :=
  ⟨E.wa, E.wb, E.rows0, E.kap0, E.lam0, E.half, ⟨1, [], []⟩⟩

/-- The `√2` part as a level-two certificate (`half = 0`, no positivity data). -/
def ExactCert.c1 (E : ExactCert) : Cert := ⟨E.wa, E.wb, E.rows1, E.kap1, E.lam1, 0, ⟨1, [], []⟩⟩

/-- **The positivity checks** of `N₀ + √2 N₁` (`NLQC.Math.PsdCertSqrtTwo`). -/
def ExactCert.PsdOk (E : ExactCert) : Prop :=
  PsdCertSqrtTwo.shapeOk (2 * E.c0.m) E.c0.rowsZ = true ∧
    PsdCertSqrtTwo.shapeOk (2 * E.c0.m) E.c1.rowsZ = true ∧
    PsdCertSqrtTwo.kerOk (2 * E.c0.m) E.c0.rowsZ E.c1.rowsZ E.face = true ∧
    PsdCertSqrtTwo.pivOk (2 * E.c0.m) E.face = true ∧
    PsdCertSqrtTwo.rowSumOk E.c1.rowsZ E.face = true ∧
    PsdCertSqrtTwo.faceOk (2 * E.c0.m) E.c0.rowsZ E.c1.rowsZ E.face = true

/-- `κ = (kap₀ + √2 kap₁) / (2 half)`. -/
noncomputable def ExactCert.kappa (E : ExactCert) : ℝ :=
  ((E.kap0 : ℝ) + Real.sqrt 2 * E.kap1) / (2 * E.half)

/-- `λ = (lam₀ + √2 lam₁) / (2 half)`. -/
noncomputable def ExactCert.lambda (E : ExactCert) : ℝ :=
  ((E.lam0 : ℝ) + Real.sqrt 2 * E.lam1) / (2 * E.half)

section Sound

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)

/-- **The entries of a certificate sum to its operator** (shape given directly). -/
theorem Cert.sum_wt_ents_of_shape (C : Cert) (hw : C.WordsOk) (hr1 : C.rowsZ.length = 2 * C.m)
    (hr2 : ∀ r ∈ C.rowsZ, r.length = 2 * C.m)
    (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) (hQ : ∀ x, SixStateLevelOne.IsProjPOVM (Q x)) :
    ((C.ents 0 C.m).map (wt P Q)).sum =
      ∑ s, ∑ t, ((C.L P Q s)ᴴ * C.L P Q t) ⊗ₖ blockOf C.Nc s t := by
  obtain ⟨hlb, hA, hB⟩ := hw
  rw [Cert.ents, sum_wt_allEnts P Q hP hQ hA hB hlb 0 C.wa C.wb C.rowsZ hlb hr1 hr2 hA hB le_rfl
    (by simp [Cert.m])]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockOf, Cert.Nc, blkR, PsdCert.ofRows]

theorem shape_of_shapeOk {n : ℕ} {R : List (List ℤ)} (h : PsdCertSqrtTwo.shapeOk n R = true) :
    R.length = n ∧ ∀ r ∈ R, r.length = n := by
  simp only [PsdCertSqrtTwo.shapeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact h.1

/-- The matrix `N₀ + √2 N₁` on (word, referee qubit). -/
noncomputable def ExactCert.Nc (E : ExactCert) :
    Matrix (Fin E.c0.m × Fin 2) (Fin E.c0.m × Fin 2) ℂ :=
  fun p q => (((PsdCert.ofRows E.c0.rowsZ (2 * p.1 + p.2) (2 * q.1 + q.2) : ℝ) +
    Real.sqrt 2 * PsdCert.ofRows E.c1.rowsZ (2 * p.1 + p.2) (2 * q.1 + q.2) : ℝ) : ℂ)

theorem ExactCert.posSemidef_Nc (E : ExactCert) (h : E.PsdOk) : E.Nc.PosSemidef := by
  obtain ⟨h0, h1, hk, hp, hr, hf⟩ := h
  have h0' := PsdCertSqrtTwo.posSemidef_of_checks (𝕜 := ℂ) h0 h1 hk hp hr hf
  have := h0'.submatrix fun p : Fin E.c0.m × Fin 2 =>
    (⟨2 * p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩ : Fin (2 * E.c0.m))
  convert this using 1
  ext p q
  simp [ExactCert.Nc, PsdCertSqrtTwo.realMat]

/-- **Soundness for projective measurements**:
`2 half Σ_x Pr_x[C] + (lam₀ + √2 lam₁) Σ_x Pr_x[⊥, ⊥] ≤ kap₀ + √2 kap₁`. -/
theorem ExactCert.sum_corr_le_proj (E : ExactCert) (hw : E.c0.WordsOk)
    (hpsd : E.PsdOk) (hfib0 : E.c0.FibOk) (hfib1 : E.c1.FibOk)
    (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) (hQ : ∀ x, SixStateLevelOne.IsProjPOVM (Q x))
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    ((2 * E.half : ℤ) : ℝ) * ∑ x, corr (sixState x) (P x) (Q x) ρ +
      ((E.lam0 : ℝ) + Real.sqrt 2 * E.lam1) * ∑ x, lossBoth (P x) (Q x) ρ ≤
        (E.kap0 : ℝ) + Real.sqrt 2 * E.kap1 := by
  have hK := posSemidef_sum_conjTranspose_mul_kronecker (E.c0.L P Q) (E.posSemidef_Nc hpsd)
  obtain ⟨h0, h1, -⟩ := hpsd
  obtain ⟨s0a, s0b⟩ := shape_of_shapeOk h0
  obtain ⟨s1a, s1b⟩ := shape_of_shapeOk h1
  have e0 := Cert.sum_wt_ents_of_shape P Q E.c0 hw s0a s0b hP hQ
  have e1 := Cert.sum_wt_ents_of_shape P Q E.c1 hw s1a s1b hP hQ
  rw [hfib0 HA HB P Q, sum_wt_tgtEnts] at e0
  rw [hfib1 HA HB P Q, sum_wt_tgtEnts] at e1
  have hblk : ∀ s t, blockOf E.Nc s t =
      blockOf E.c0.Nc s t + ((Real.sqrt 2 : ℝ) : ℂ) • blockOf E.c1.Nc s t := by
    intro s t
    ext i j
    simp [blockOf, ExactCert.Nc, Cert.Nc]
  have hsplit : ∑ s, ∑ t, ((E.c0.L P Q s)ᴴ * E.c0.L P Q t) ⊗ₖ blockOf E.Nc s t =
      (∑ s, ∑ t, ((E.c0.L P Q s)ᴴ * E.c0.L P Q t) ⊗ₖ blockOf E.c0.Nc s t) +
        ((Real.sqrt 2 : ℝ) : ℂ) •
          ∑ s, ∑ t, ((E.c1.L P Q s)ᴴ * E.c1.L P Q t) ⊗ₖ blockOf E.c1.Nc s t := by
    simp only [hblk, kronecker_add, kronecker_smul, Finset.sum_add_distrib, Finset.smul_sum]
    rfl
  rw [hsplit, ← e0, ← e1] at hK
  have h0' := cg_zero_le_trace_mul hK hρ
  have h1' := (Complex.nonneg_iff.mp h0').1
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Finset.sum_mul,
    trace_add, trace_sub, trace_smul, trace_sum, hρ1, Complex.add_re, Complex.sub_re, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_one, Complex.sub_im,
    Complex.mul_im, Complex.im_sum, add_zero] at h1'
  simp only [corr, lossBoth, effectScore, ExactCert.c0, ExactCert.c1] at h1' ⊢
  push_cast at h1' ⊢
  linarith

end Sound


section General

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- **A checked exact certificate bounds every strategy** (arbitrary finite POVMs):
`Σ_x Pr_x[Correct] + λ Σ_x Pr_x[⊥, ⊥] ≤ κ`. -/
theorem ExactCert.sum_corr_add_lam_both_le (E : ExactCert) (hh : 0 < E.half) (hw : E.c0.WordsOk)
    (hpsd : E.PsdOk) (hfib0 : E.c0.FibOk) (hfib1 : E.c1.FibOk) (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ + E.lambda * ∑ x, lossBoth (P x) (Q x) ρ ≤ E.kappa := by
  obtain ⟨V, F, hV, hF0, hF1, hF2, hF3⟩ := Naimark.exists_projective_dilation
    (fun x => (P x).effect) (fun x => (P x).positive) (fun x => (P x).normalized)
  obtain ⟨W, F', hW, hF0', hF1', hF2', hF3'⟩ := Naimark.exists_projective_dilation
    (fun x => (Q x).effect) (fun x => (Q x).positive) (fun x => (Q x).normalized)
  let _ : DecidableEq (HA × Answer ⊕ HA × Answer) := fun a b => instDecidableEqSum a b
  let _ : DecidableEq (HB × Answer ⊕ HB × Answer) := fun a b => instDecidableEqSum a b
  let P' : Fin 3 → FinitePOVM (HA × Answer ⊕ HA × Answer) Answer := fun x =>
    ⟨F x, hF0 x, hF1 x⟩
  let Q' : Fin 3 → FinitePOVM (HB × Answer ⊕ HB × Answer) Answer := fun x =>
    ⟨F' x, hF0' x, hF1' x⟩
  let U := (V ⊗ₖ W) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU : Uᴴ * U = 1 := by
    simp only [U, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hV, hW,
      Matrix.one_mul, one_kronecker_one]
  set ρ' := U * ρ * Uᴴ
  have hρ' : ρ'.PosSemidef := hρ.mul_mul_conjTranspose_same U
  have hρ1' : trace ρ' = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hρ1]
  have hcorr : ∀ x, corr (sixState x) (P' x) (Q' x) ρ' = corr (sixState x) (P x) (Q x) ρ := by
    intro x
    rw [corr, corr, SixStateLevelOne.effectScore_conj, corrOp, corrOp, Matrix.mul_sum,
      Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [SixStateLevelOne.kron_conj]
    simp only [P', Q', hF3, hF3']
  have hboth : ∀ x, lossBoth (P' x) (Q' x) ρ' = lossBoth (P x) (Q x) ρ := by
    intro x
    rw [lossBoth, lossBoth, SixStateLevelOne.effectScore_conj, bothOp, bothOp,
      SixStateLevelOne.kron_conj]
    simp only [P', Q', hF3, hF3']
  have h := E.sum_corr_le_proj P' Q' hw hpsd hfib0 hfib1 (fun x => hF2 x) (fun x => hF2' x) hρ'
    hρ1'
  simp only [hcorr, hboth] at h
  have hd : (0 : ℝ) < 2 * E.half := by positivity
  have e : E.lambda * (∑ x, lossBoth (P x) (Q x) ρ) * (2 * E.half) =
      ((E.lam0 : ℝ) + Real.sqrt 2 * E.lam1) * ∑ x, lossBoth (P x) (Q x) ρ := by
    rw [ExactCert.lambda]
    field_simp
  rw [ExactCert.kappa, le_div_iff₀ hd, add_mul, e]
  push_cast at h
  linarith

/-- **The game value** at response rate at most `η`: `value ≤ κ/3 - λ (1 - η)`. -/
theorem ExactCert.value_le_of_respAtMost (E : ExactCert) (hh : 0 < E.half)
    (hlam : 0 ≤ E.lambda) (hw : E.c0.WordsOk) (hpsd : E.PsdOk) (hfib0 : E.c0.FibOk)
    (hfib1 : E.c1.FibOk) (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ E.kappa / 3 - E.lambda * (1 - η) := by
  have h := E.sum_corr_add_lam_both_le hh hw hpsd hfib0 hfib1 P Q hρ hρ1
  rw [RespAtMost, lossProb_moeStrategy] at hresp
  rw [value_moeStrategy]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hresp ⊢
  have := mul_le_mul_of_nonneg_left hresp hlam
  linarith

end General

end NLQC.Core.SixStateLevelTwo
