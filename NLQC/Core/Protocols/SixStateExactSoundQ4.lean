module

public import NLQC.Core.Protocols.SixStateExactSound
public import NLQC.Math.PsdCertSqrtTwoThree

@[expose] public section

/-!
# Exact level-two certificates over `ℚ(√2, √3)` for the lossy six-state game

The four-component version of `NLQC.Core.SixStateExactSound`: an exact certificate
(`ExactCertQ4`) consists of four level-two certificates with the same words, the parts
`c00`, `c10`, `c01`, `c11` of the dual matrix `N = N₀₀ + √2 N₁₀ + √3 N₀₁ + √6 N₁₁` in the basis
`1, √2, √3, √6` (`half = 0` except for `c00`), whose fiber identities give
`Σ_{s,t} L_s† L_t ⊗ N_{st} = κ' · 1 - 2 half Σ_x Correct_x - λ' Σ_x ⊥⊥_x` with
`κ' = kap₀₀ + √2 kap₁₀ + √3 kap₀₁ + √6 kap₁₁` (and `λ'` likewise), and `N ⪰ 0` by
`NLQC.Math.PsdCertSqrtTwoThree`. Soundness (`ExactCertQ4.sum_corr_add_lam_both_le`): every finite
strategy with arbitrary POVMs has `Σ_x Pr_x[C] + λ Σ_x Pr_x[⊥, ⊥] ≤ κ`, `κ = κ'/(2 half)`,
`λ = λ'/(2 half)`.
-/

namespace NLQC.Core.SixStateLevelTwo

open Matrix NLQC.Math NLQC.Math.KeyedSum NLQC NLQC.ClassicalCommunication
  NLQC.Core.ConstrainedGame NLQC.Core.LossMultiBasis NLQC.Core.DecoderScore NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

/-- **An exact certificate over `ℚ(√2, √3)`**: words, the rows of the four parts of `N`
(zigzag-encoded), the four parts of `2 half κ` and `2 half λ`, and the positivity data. -/
structure ExactCertQ4 where
  /-- Alice's words. -/
  wa : List (List ℕ)
  /-- Bob's words. -/
  wb : List (List ℕ)
  /-- The rows of the rational part. -/
  rows00 : List (List ℕ)
  /-- The rows of the `√2` part. -/
  rows10 : List (List ℕ)
  /-- The rows of the `√3` part. -/
  rows01 : List (List ℕ)
  /-- The rows of the `√6` part. -/
  rows11 : List (List ℕ)
  /-- The parts of `2 half κ` (`1, √2, √3, √6`). -/
  kap : ℤ × ℤ × ℤ × ℤ
  /-- The parts of `2 half λ` (`1, √2, √3, √6`). -/
  lam : ℤ × ℤ × ℤ × ℤ
  /-- Half the scale. -/
  half : ℕ
  /-- The positivity data. -/
  face : PsdCertSqrtTwoThree.Data4

/-- The rational part (no positivity data). -/
def ExactCertQ4.c00 (E : ExactCertQ4) : Cert :=
  ⟨E.wa, E.wb, E.rows00, E.kap.1, E.lam.1, E.half, ⟨1, [], []⟩⟩

/-- The `√2` part. -/
def ExactCertQ4.c10 (E : ExactCertQ4) : Cert :=
  ⟨E.wa, E.wb, E.rows10, E.kap.2.1, E.lam.2.1, 0, ⟨1, [], []⟩⟩

/-- The `√3` part. -/
def ExactCertQ4.c01 (E : ExactCertQ4) : Cert :=
  ⟨E.wa, E.wb, E.rows01, E.kap.2.2.1, E.lam.2.2.1, 0, ⟨1, [], []⟩⟩

/-- The `√6` part. -/
def ExactCertQ4.c11 (E : ExactCertQ4) : Cert :=
  ⟨E.wa, E.wb, E.rows11, E.kap.2.2.2, E.lam.2.2.2, 0, ⟨1, [], []⟩⟩

/-- The fiber identities of the four parts. -/
def ExactCertQ4.FibOk (E : ExactCertQ4) : Prop :=
  E.c00.FibOk ∧ E.c10.FibOk ∧ E.c01.FibOk ∧ E.c11.FibOk

/-- **The positivity checks** (`NLQC.Math.PsdCertSqrtTwoThree`). -/
def ExactCertQ4.PsdOk (E : ExactCertQ4) : Prop :=
  PsdCertSqrtTwo.shapeOk (2 * E.c00.m) E.c00.rowsZ = true ∧
    PsdCertSqrtTwo.shapeOk (2 * E.c00.m) E.c10.rowsZ = true ∧
    PsdCertSqrtTwo.shapeOk (2 * E.c00.m) E.c01.rowsZ = true ∧
    PsdCertSqrtTwo.shapeOk (2 * E.c00.m) E.c11.rowsZ = true ∧
    PsdCertSqrtTwoThree.kerOk4 (2 * E.c00.m) E.c00.rowsZ E.c10.rowsZ E.c01.rowsZ E.c11.rowsZ
      E.face = true ∧
    PsdCertSqrtTwoThree.pivOk4 (2 * E.c00.m) E.face = true ∧
    PsdCertSqrtTwoThree.rowSumOk4 E.c10.rowsZ E.c01.rowsZ E.c11.rowsZ E.face = true ∧
    PsdCertSqrtTwoThree.faceOk4 (2 * E.c00.m) E.c00.rowsZ E.c10.rowsZ E.c01.rowsZ E.c11.rowsZ
      E.face = true

/-- The real number `a + √2 b + √3 c + √6 d` of four integers. -/
noncomputable def q4Val (v : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  (v.1 : ℝ) + Real.sqrt 2 * v.2.1 + Real.sqrt 3 * v.2.2.1 + Real.sqrt 2 * Real.sqrt 3 * v.2.2.2

/-- `2 half κ`. -/
noncomputable def ExactCertQ4.kapR (E : ExactCertQ4) : ℝ := q4Val E.kap

/-- `2 half λ`. -/
noncomputable def ExactCertQ4.lamR (E : ExactCertQ4) : ℝ := q4Val E.lam

/-- `κ`. -/
noncomputable def ExactCertQ4.kappa (E : ExactCertQ4) : ℝ := E.kapR / (2 * E.half)

/-- `λ`. -/
noncomputable def ExactCertQ4.lambda (E : ExactCertQ4) : ℝ := E.lamR / (2 * E.half)

section Sound

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
  (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)

/-- The matrix `N` on (word, referee qubit). -/
noncomputable def ExactCertQ4.Nc (E : ExactCertQ4) :
    Matrix (Fin E.c00.m × Fin 2) (Fin E.c00.m × Fin 2) ℂ :=
  fun p q => ((PsdCertSqrtTwoThree.realMat4 (2 * E.c00.m) E.c00.rowsZ E.c10.rowsZ E.c01.rowsZ
    E.c11.rowsZ ⟨2 * p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩
    ⟨2 * q.1 + q.2, by have := q.1.2; have := q.2.2; omega⟩ : ℝ) : ℂ)

theorem ExactCertQ4.posSemidef_Nc (E : ExactCertQ4) (h : E.PsdOk) : E.Nc.PosSemidef := by
  obtain ⟨h0, h1, h2, h3, hk, hp, hr, hf⟩ := h
  have h0' := PsdCertSqrtTwoThree.posSemidef_of_checks4 (𝕜 := ℂ) h0 h1 h2 h3 hk hp hr hf
  have := h0'.submatrix fun p : Fin E.c00.m × Fin 2 =>
    (⟨2 * p.1 + p.2, by have := p.1.2; have := p.2.2; omega⟩ : Fin (2 * E.c00.m))
  convert this using 1
  ext p q
  rfl

/-- **Soundness for projective measurements**:
`2 half Σ_x Pr_x[C] + λ' Σ_x Pr_x[⊥, ⊥] ≤ κ'`. -/
theorem ExactCertQ4.sum_corr_le_proj (E : ExactCertQ4) (hw : E.c00.WordsOk)
    (hpsd : E.PsdOk) (hfib : E.FibOk)
    (hP : ∀ x, SixStateLevelOne.IsProjPOVM (P x)) (hQ : ∀ x, SixStateLevelOne.IsProjPOVM (Q x))
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) :
    ((2 * E.half : ℤ) : ℝ) * ∑ x, corr (sixState x) (P x) (Q x) ρ +
      E.lamR * ∑ x, lossBoth (P x) (Q x) ρ ≤ E.kapR := by
  have hK := posSemidef_sum_conjTranspose_mul_kronecker (E.c00.L P Q) (E.posSemidef_Nc hpsd)
  obtain ⟨h0, h1, h2, h3, -⟩ := hpsd
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hfib
  obtain ⟨s0a, s0b⟩ := shape_of_shapeOk h0
  obtain ⟨s1a, s1b⟩ := shape_of_shapeOk h1
  obtain ⟨s2a, s2b⟩ := shape_of_shapeOk h2
  obtain ⟨s3a, s3b⟩ := shape_of_shapeOk h3
  have e0 := Cert.sum_wt_ents_of_shape P Q E.c00 hw s0a s0b hP hQ
  have e1 := Cert.sum_wt_ents_of_shape P Q E.c10 hw s1a s1b hP hQ
  have e2 := Cert.sum_wt_ents_of_shape P Q E.c01 hw s2a s2b hP hQ
  have e3 := Cert.sum_wt_ents_of_shape P Q E.c11 hw s3a s3b hP hQ
  rw [hf0 HA HB P Q, sum_wt_tgtEnts] at e0
  rw [hf1 HA HB P Q, sum_wt_tgtEnts] at e1
  rw [hf2 HA HB P Q, sum_wt_tgtEnts] at e2
  rw [hf3 HA HB P Q, sum_wt_tgtEnts] at e3
  have hblk : ∀ s t, blockOf E.Nc s t =
      blockOf E.c00.Nc s t + ((Real.sqrt 2 : ℝ) : ℂ) • blockOf E.c10.Nc s t +
        ((Real.sqrt 3 : ℝ) : ℂ) • blockOf E.c01.Nc s t +
        ((Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ) • blockOf E.c11.Nc s t := by
    intro s t
    ext i j
    simp [blockOf, ExactCertQ4.Nc, Cert.Nc, PsdCertSqrtTwoThree.realMat4]
  have hsplit : ∑ s, ∑ t, ((E.c00.L P Q s)ᴴ * E.c00.L P Q t) ⊗ₖ blockOf E.Nc s t =
      (∑ s, ∑ t, ((E.c00.L P Q s)ᴴ * E.c00.L P Q t) ⊗ₖ blockOf E.c00.Nc s t) +
        ((Real.sqrt 2 : ℝ) : ℂ) •
          (∑ s, ∑ t, ((E.c10.L P Q s)ᴴ * E.c10.L P Q t) ⊗ₖ blockOf E.c10.Nc s t) +
        ((Real.sqrt 3 : ℝ) : ℂ) •
          (∑ s, ∑ t, ((E.c01.L P Q s)ᴴ * E.c01.L P Q t) ⊗ₖ blockOf E.c01.Nc s t) +
        ((Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ) •
          ∑ s, ∑ t, ((E.c11.L P Q s)ᴴ * E.c11.L P Q t) ⊗ₖ blockOf E.c11.Nc s t := by
    simp only [hblk, kronecker_add, kronecker_smul, Finset.sum_add_distrib, Finset.smul_sum]
    rfl
  rw [hsplit, ← e0, ← e1, ← e2, ← e3] at hK
  have h0' := cg_zero_le_trace_mul hK hρ
  have h1' := (Complex.nonneg_iff.mp h0').1
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Finset.sum_mul,
    trace_add, trace_sub, trace_smul, trace_sum, hρ1, Complex.add_re, Complex.sub_re, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_one, Complex.sub_im,
    Complex.mul_im, Complex.im_sum, add_zero] at h1'
  simp only [corr, lossBoth, effectScore, ExactCertQ4.c00, ExactCertQ4.c10, ExactCertQ4.c01,
    ExactCertQ4.c11, ExactCertQ4.kapR, ExactCertQ4.lamR, q4Val] at h1' ⊢
  push_cast at h1' ⊢
  linarith

end Sound

section General

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- **A checked exact certificate bounds every strategy** (arbitrary finite POVMs):
`Σ_x Pr_x[Correct] + λ Σ_x Pr_x[⊥, ⊥] ≤ κ`. -/
theorem ExactCertQ4.sum_corr_add_lam_both_le (E : ExactCertQ4) (hh : 0 < E.half) (hw : E.c00.WordsOk)
    (hpsd : E.PsdOk) (hfib : E.FibOk) (P : Fin 3 → FinitePOVM HA Answer)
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
  have h := E.sum_corr_le_proj P' Q' hw hpsd hfib (fun x => hF2 x) (fun x => hF2' x) hρ'
    hρ1'
  simp only [hcorr, hboth] at h
  have hd : (0 : ℝ) < 2 * E.half := by positivity
  have e : E.lambda * (∑ x, lossBoth (P x) (Q x) ρ) * (2 * E.half) =
      E.lamR * ∑ x, lossBoth (P x) (Q x) ρ := by
    rw [ExactCertQ4.lambda]
    field_simp
  rw [ExactCertQ4.kappa, le_div_iff₀ hd, add_mul, e]
  push_cast at h
  linarith

/-- **The game value** at response rate at most `η`: `value ≤ κ/3 - λ (1 - η)`. -/
theorem ExactCertQ4.value_le_of_respAtMost (E : ExactCertQ4) (hh : 0 < E.half)
    (hlam : 0 ≤ E.lambda) (hw : E.c00.WordsOk) (hpsd : E.PsdOk) (hfib : E.FibOk)
    (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
    {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤ E.kappa / 3 - E.lambda * (1 - η) := by
  have h := E.sum_corr_add_lam_both_le hh hw hpsd hfib P Q hρ hρ1
  rw [RespAtMost, lossProb_moeStrategy] at hresp
  rw [value_moeStrategy]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hresp ⊢
  have := mul_le_mul_of_nonneg_left hresp hlam
  linarith

end General

end NLQC.Core.SixStateLevelTwo
