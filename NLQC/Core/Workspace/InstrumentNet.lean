module

public import NLQC.Core.Workspace.InstrumentNormalForm
public import NLQC.Core.Workspace.WorkspaceNet

@[expose] public section

/-!
# Nets of instrument strategies: `d³ × d` isometries with labels
-/

namespace NLQC.Core

open Matrix NLQC BoundedWorkspace
open scoped Kronecker ComplexOrder

/-! ### Optimized scores of unnormalized states -/

namespace DecoderScore

section Unnormalized

variable {ι D : Type} [Fintype ι] [DecidableEq ι] {s : D → Matrix ι ι ℂ → ℝ}

theorem IsDecoderTest.apply_ofReal_smul (hs : IsDecoderTest s) (d : D) (r : ℝ)
    (ρ : Matrix ι ι ℂ) : s d ((r : ℂ) • ρ) = r * s d ρ := by
  obtain ⟨E, _, h⟩ := hs d
  rw [h, h, effectScore, effectScore, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- Optimized scores are positively homogeneous. -/
theorem IsDecoderTest.optScore_ofReal_smul (hs : IsDecoderTest s) {r : ℝ} (hr : 0 ≤ r)
    (ρ : Matrix ι ι ℂ) : optScore s ((r : ℂ) • ρ) = r * optScore s ρ := by
  simp only [optScore, hs.apply_ofReal_smul, Real.mul_iSup_of_nonneg hr]

omit [DecidableEq ι] in
theorem posSemidef_re_trace_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ (trace ρ).re :=
  (Complex.nonneg_iff.mp hρ.trace_nonneg).1

theorem IsDecoderTest.optScore_nonneg_of_posSemidef (hs : IsDecoderTest s) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ optScore s ρ :=
  Real.iSup_nonneg fun d => by
    obtain ⟨E, hE, h⟩ := hs d
    rw [h]
    exact effectScore_nonneg hE.1 hρ

/-- The optimized score of an unnormalized state is at most its trace. -/
theorem IsDecoderTest.optScore_le_re_trace (hs : IsDecoderTest s) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : optScore s ρ ≤ (trace ρ).re :=
  optScore_le (posSemidef_re_trace_nonneg hρ) fun d => by
    obtain ⟨E, hE, h⟩ := hs d
    have h1 := effectScore_nonneg hE.2 hρ
    rw [effectScore, Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at h1
    rw [h, effectScore]
    linarith

/-- **Game bound for unnormalized states**: `(s_0(ρ) + s_1(ρ))/2 ≤ b Re Tr ρ` for every positive
semidefinite `ρ`. -/
theorem IsTwoTargetGameBound.optScore_mean_le_re_trace {s : Bool → D → Matrix ι ι ℂ → ℝ} {b : ℝ}
    (h : IsTwoTargetGameBound s b) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (optScore (s false) ρ + optScore (s true) ρ) / 2 ≤ b * (trace ρ).re := by
  set t := (trace ρ).re with ht
  have ht0 : 0 ≤ t := posSemidef_re_trace_nonneg hρ
  have him : (trace ρ).im = 0 := (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
  have hf := (h.isDecoderTest false).optScore_le_re_trace hρ
  have htr := (h.isDecoderTest true).optScore_le_re_trace hρ
  have hf0 := (h.isDecoderTest false).optScore_nonneg_of_posSemidef hρ
  have ht0' := (h.isDecoderTest true).optScore_nonneg_of_posSemidef hρ
  rcases ht0.eq_or_lt with h0 | hpos
  · have hf' : optScore (s false) ρ ≤ 0 := by rw [h0, ht]; exact hf
    have ht' : optScore (s true) ρ ≤ 0 := by rw [h0, ht]; exact htr
    rw [← h0, mul_zero]
    linarith
  · set σ := ((t⁻¹ : ℝ) : ℂ) • ρ
    have hσ : σ.PosSemidef := hρ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr ht0))
    have htrace : trace ρ = (t : ℂ) := Complex.ext rfl (by simp [him])
    have hσ1 : trace σ = 1 := by
      rw [trace_smul, htrace, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
        Complex.ofReal_one]
    have hρσ : ρ = ((t : ℝ) : ℂ) • σ := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
        one_smul]
    have hmean := h.optScore_mean_le σ hσ hσ1
    rw [hρσ, (h.isDecoderTest false).optScore_ofReal_smul ht0,
      (h.isDecoderTest true).optScore_ofReal_smul ht0]
    have : t * ((optScore (s false) σ + optScore (s true) σ) / 2) ≤ t * b :=
      mul_le_mul_of_nonneg_left hmean ht0
    linarith

end Unnormalized

section RankOne

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem re_trace_vecMulVec_star_self_eq_sq (a : ι → ℂ) :
    (trace (vecMulVec a (star a))).re = vecNorm a ^ 2 := by
  rw [vecNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
  simp only [trace, diag, vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re]

omit [Fintype ι] in
theorem isEffect_zero_matrix : IsEffect (0 : Matrix ι ι ℂ) :=
  ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩

/-- **Rank-one continuity of a test**: for an effect `E`,
`⟨v, E v⟩ - ⟨w, E w⟩ ≤ (‖v - w‖ ‖v + w‖ + ‖v‖² - ‖w‖²)/2` (from `‖2E - 1‖ ≤ 1` and
`2(|v⟩⟨v| - |w⟩⟨w|) = |v - w⟩⟨v + w| + |v + w⟩⟨v - w|`). -/
theorem IsEffect.effectScore_vecMulVec_sub_le {E : Matrix ι ι ℂ} (hE : IsEffect E)
    (v w : ι → ℂ) :
    effectScore E (vecMulVec v (star v)) - effectScore E (vecMulVec w (star w)) ≤
      (vecNorm (v - w) * vecNorm (v + w) + (vecNorm v ^ 2 - vecNorm w ^ 2)) / 2 := by
  set M := (2 : ℂ) • E - 1
  set P := vecMulVec (v - w) (star (v + w))
  set Q := vecMulVec (v + w) (star (v - w))
  have hdecomp : vecMulVec v (star v) - vecMulVec w (star w) = (1 / 2 : ℂ) • (P + Q) := by
    ext i j
    simp only [P, Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
      Pi.star_apply, Pi.sub_apply, Pi.add_apply, star_sub, star_add, smul_eq_mul]
    ring
  have hkey : 2 * (effectScore E (vecMulVec v (star v)) - effectScore E (vecMulVec w (star w)))
      - ((trace (vecMulVec v (star v))).re - (trace (vecMulVec w (star w))).re) =
      ((trace (M * P)).re + (trace (M * Q)).re) / 2 := by
    have h1 : trace (M * (vecMulVec v (star v) - vecMulVec w (star w))) =
        (trace (M * P) + trace (M * Q)) / 2 := by
      rw [hdecomp, Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, smul_eq_mul]
      ring
    have hMX : ∀ Z : Matrix ι ι ℂ, trace (M * Z) = 2 * trace (E * Z) - trace Z := fun Z => by
      simp only [M, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
        smul_eq_mul]
    have h3 : (trace (M * (vecMulVec v (star v) - vecMulVec w (star w)))).re =
        2 * (effectScore E (vecMulVec v (star v)) - effectScore E (vecMulVec w (star w))) -
          ((trace (vecMulVec v (star v))).re - (trace (vecMulVec w (star w))).re) := by
      rw [hMX, Matrix.mul_sub, trace_sub, trace_sub, effectScore, effectScore]
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero]
    have h2 := congrArg Complex.re h1
    rw [h3, Complex.div_ofNat_re, Complex.add_re] at h2
    exact h2
  have hM := hE.opNorm_two_mul_sub_one_le
  have hP := abs_re_trace_mul_le M P
  have hQ := abs_re_trace_mul_le M Q
  have hPn : traceNorm P = vecNorm (v - w) * vecNorm (v + w) := by
    rw [traceNorm_vecMulVec, vecNorm_star]
  have hQn : traceNorm Q = vecNorm (v - w) * vecNorm (v + w) := by
    rw [traceNorm_vecMulVec, vecNorm_star, mul_comm]
  have hn0 : 0 ≤ vecNorm (v - w) * vecNorm (v + w) :=
    mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)
  have hP' : (trace (M * P)).re ≤ vecNorm (v - w) * vecNorm (v + w) := by
    rw [hPn] at hP
    have := opNorm_nonneg M
    nlinarith [le_abs_self (trace (M * P)).re]
  have hQ' : (trace (M * Q)).re ≤ vecNorm (v - w) * vecNorm (v + w) := by
    rw [hQn] at hQ
    have := opNorm_nonneg M
    nlinarith [le_abs_self (trace (M * Q)).re]
  rw [re_trace_vecMulVec_star_self_eq_sq, re_trace_vecMulVec_star_self_eq_sq] at hkey
  linarith

/-- **Blockwise continuity of optimized scores** (the classical-record continuity of
`lem:continuity`). For decoder tests `s_k` on blocks `k` and vectors `v_k`, `w_k`:
`Σ_k s_k(|v_k⟩⟨v_k|) ≤ Σ_k s_k(|w_k⟩⟨w_k|) + (√Σ‖v_k - w_k‖² √Σ‖v_k + w_k‖² + Σ‖v_k‖² - Σ‖w_k‖²)/2`.
-/
theorem sum_optScore_vecMulVec_le {β : Type} [Fintype β] {κ : β → Type} [∀ k, Fintype (κ k)]
    [∀ k, DecidableEq (κ k)] {D : β → Type} {s : (k : β) → D k → Matrix (κ k) (κ k) ℂ → ℝ}
    (hs : ∀ k, IsDecoderTest (s k)) (v w : (k : β) → κ k → ℂ) :
    ∑ k, optScore (s k) (vecMulVec (v k) (star (v k))) ≤
      ∑ k, optScore (s k) (vecMulVec (w k) (star (w k))) +
        (√(∑ k, vecNorm (v k - w k) ^ 2) * √(∑ k, vecNorm (v k + w k) ^ 2) +
          (∑ k, vecNorm (v k) ^ 2 - ∑ k, vecNorm (w k) ^ 2)) / 2 := by
  set c : β → ℝ := fun k =>
    (vecNorm (v k - w k) * vecNorm (v k + w k) + (vecNorm (v k) ^ 2 - vecNorm (w k) ^ 2)) / 2
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have := (isEffect_zero_matrix (ι := κ k)).effectScore_vecMulVec_sub_le (v k) (w k)
    simpa [effectScore, c] using this
  have hk : ∀ k, optScore (s k) (vecMulVec (v k) (star (v k))) ≤
      optScore (s k) (vecMulVec (w k) (star (w k))) + c k := fun k => by
    rcases isEmpty_or_nonempty (D k) with hD | hD
    · simp only [optScore, Real.iSup_of_isEmpty, zero_add]
      exact hc0 k
    · refine ciSup_le fun d => ?_
      obtain ⟨E, hE, h⟩ := hs k d
      have h1 := hE.effectScore_vecMulVec_sub_le (v k) (w k)
      have h2 := (hs k).le_optScore d (vecMulVec (w k) (star (w k)))
      rw [h] at h2 ⊢
      simp only [c]
      linarith
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => vecNorm (v k - w k))
    (fun k => vecNorm (v k + w k))
  have hsumc : ∑ k, c k = (∑ k, vecNorm (v k - w k) * vecNorm (v k + w k) +
      (∑ k, vecNorm (v k) ^ 2 - ∑ k, vecNorm (w k) ^ 2)) / 2 := by
    simp only [c, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  calc ∑ k, optScore (s k) (vecMulVec (v k) (star (v k))) ≤
      ∑ k, (optScore (s k) (vecMulVec (w k) (star (w k))) + c k) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = ∑ k, optScore (s k) (vecMulVec (w k) (star (w k))) + ∑ k, c k :=
        Finset.sum_add_distrib
    _ ≤ _ := by rw [hsumc]; linarith

end RankOne

end DecoderScore

/-! ### Rectangular telescoping and nets of isometries -/

section Rect

variable {α α' β β' γ : Type} [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [Fintype γ]
  [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β'] [DecidableEq γ]

omit [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq α']
  [DecidableEq β] [DecidableEq β'] in
theorem instrumentNet_sub_kronecker (A₁ A₂ : Matrix α α' ℂ) (B : Matrix β β' ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

omit [Fintype α] [Fintype α'] [Fintype β] [Fintype β'] [DecidableEq α] [DecidableEq α']
  [DecidableEq β] [DecidableEq β'] in
theorem instrumentNet_kronecker_sub (A : Matrix α α' ℂ) (B₁ B₂ : Matrix β β' ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

omit [DecidableEq α] in
/-- `‖A ⊗ B - A' ⊗ B'‖ ≤ ‖A - A'‖ ‖B‖ + ‖A'‖ ‖B - B'‖` for rectangular matrices. -/
theorem opNorm_kronecker_sub_kronecker_le_rect (A A' : Matrix α α' ℂ) (B B' : Matrix β β' ℂ) :
    opNorm (A ⊗ₖ B - A' ⊗ₖ B') ≤ opNorm (A - A') * opNorm B + opNorm A' * opNorm (B - B') := by
  have h : A ⊗ₖ B - A' ⊗ₖ B' = (A - A') ⊗ₖ B + A' ⊗ₖ (B - B') := by
    rw [instrumentNet_sub_kronecker, instrumentNet_kronecker_sub]
    abel
  rw [h]
  exact (opNorm_add_le _ _).trans (add_le_add (opNorm_kronecker_le _ _) (opNorm_kronecker_le _ _))

omit [DecidableEq α] in
/-- **Rectangular telescoping.** For contractions `A`, `B`, `A'` and `‖ψ'‖ ≤ 1`,
`‖((A ⊗ B) ⊗ 1)ψ - ((A' ⊗ B') ⊗ 1)ψ'‖ ≤ ‖ψ - ψ'‖ + ‖A - A'‖ + ‖B - B'‖`. -/
theorem vecNorm_kronecker_mulVec_sub_le_rect {A A' : Matrix α α' ℂ} {B B' : Matrix β β' ℂ}
    (hA : opNorm A ≤ 1) (hB : opNorm B ≤ 1) (hA' : opNorm A' ≤ 1) (ψ ψ' : (α' × β') × γ → ℂ)
    (hψ' : vecNorm ψ' ≤ 1) :
    vecNorm (((A ⊗ₖ B) ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ ψ - ((A' ⊗ₖ B') ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ ψ') ≤
      vecNorm (ψ - ψ') + opNorm (A - A') + opNorm (B - B') := by
  have h1 := vecNorm_mulVec_sub_mulVec_le ((A ⊗ₖ B) ⊗ₖ (1 : Matrix γ γ ℂ))
    ((A' ⊗ₖ B') ⊗ₖ (1 : Matrix γ γ ℂ)) ψ ψ'
  rw [← instrumentNet_sub_kronecker] at h1
  have hM : opNorm ((A ⊗ₖ B) ⊗ₖ (1 : Matrix γ γ ℂ)) ≤ 1 := by
    refine (opNorm_kronecker_one_le _).trans ((opNorm_kronecker_le _ _).trans ?_)
    nlinarith [opNorm_nonneg A, opNorm_nonneg B]
  have hD : opNorm ((A ⊗ₖ B - A' ⊗ₖ B') ⊗ₖ (1 : Matrix γ γ ℂ)) ≤
      opNorm (A - A') + opNorm (B - B') := by
    refine (opNorm_kronecker_one_le _).trans
      ((opNorm_kronecker_sub_kronecker_le_rect _ _ _ _).trans ?_)
    nlinarith [opNorm_nonneg (A - A'), opNorm_nonneg (B - B'), opNorm_nonneg A',
      opNorm_nonneg B]
  have h0 := vecNorm_nonneg (ψ - ψ')
  have h0' := vecNorm_nonneg ψ'
  have hD0 := opNorm_nonneg ((A ⊗ₖ B - A' ⊗ₖ B') ⊗ₖ (1 : Matrix γ γ ℂ))
  nlinarith [opNorm_nonneg (A - A'), opNorm_nonneg (B - B')]

end Rect

section IsometryNet

open scoped Matrix.Norms.L2Operator

/-- **Operator-norm net of isometries with isometric centres.** For `δ > 0` the isometries
`ℂ^n → ℂ^m` have a `δ`-net of at most `(1 + 2/δ)^(2 |m| |n|)` isometries (the volumetric net in the
real `2|m||n|`-dimensional space of complex `m × n` matrices with the operator norm). -/
theorem exists_isometry_opNorm_net (m n : Type) [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Matrix m n ℂ), (∀ W ∈ F, IsIsometry W) ∧
      (F.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * (Fintype.card m * Fintype.card n)) ∧
      ∀ W : Matrix m n ℂ, IsIsometry W → ∃ W' ∈ F, opNorm (W - W') ≤ δ := by
  obtain ⟨F, hFA, hcard, hnet⟩ := exists_finset_net_of_subset_closedBall
    (E := Matrix m n ℂ) (A := {W | IsIsometry W})
    (fun W hW => by rw [← opNorm_eq_l2_opNorm]; exact IsIsometry.opNorm_le_one hW) hδ
  have hdim : Module.finrank ℝ (Matrix m n ℂ) = 2 * (Fintype.card m * Fintype.card n) := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]
    ring
  refine ⟨F, hFA, by rwa [hdim] at hcard, fun W hW => ?_⟩
  obtain ⟨W', hW', h⟩ := hnet W hW
  exact ⟨W', hW', by rwa [opNorm_eq_l2_opNorm]⟩

end IsometryNet

/-! ### Labelled isometries, branch vectors and scores -/

namespace BoundedIOInstrument

open DecoderScore

section Blocks

variable {WA WB JA JB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [Fintype JA] [Fintype JB]
  [DecidableEq JA] [DecidableEq JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)]
  [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

/-- The pre-decoding vector `((K ⊗ L) ⊗ 1_R)ψ` of rectangular first-stage maps
`K : W_A → K_A × M_A`, `L : W_B → K_B × M_B`, after the exchange of the messages. -/
noncomputable def instrumentNetVec {KA' MA' KB' MB' : Type} [Fintype KA'] [Fintype MA']
    [Fintype KB'] [Fintype MB'] (K : Matrix (KA' × MA') WA ℂ) (L : Matrix (KB' × MB') WB ℂ)
    (ψ : (WA × WB) × Fin 2 → ℂ) : ((KA' × MB') × (KB' × MA')) × Fin 2 → ℂ :=
  (((K ⊗ₖ L) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ) ∘ workspaceNetEquiv KA' MA' KB' MB'

omit [Fintype JA] [Fintype JB] [DecidableEq JA]
  [DecidableEq JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)]
  [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
  [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] in
/-- The first stage and the exchange map `|ψ⟩⟨ψ|` to the pure pre-decoding state. -/
theorem amplify_exchange_vecMulVec_rect {KA' MA' KB' MB' : Type} [Fintype KA'] [Fintype MA']
    [Fintype KB'] [Fintype MB'] [DecidableEq KA'] [DecidableEq MA'] [DecidableEq KB']
    [DecidableEq MB'] (K : Matrix (KA' × MA') WA ℂ) (L : Matrix (KB' × MB') WB ℂ)
    (ψ : (WA × WB) × Fin 2 → ℂ) :
    amplify ((reindexMap (exchangeEquiv KA' MA' KB' MB').symm).comp (adConj (K ⊗ₖ L))) (Fin 2)
        (vecMulVec ψ (star ψ)) =
      vecMulVec (instrumentNetVec K L ψ) (star (instrumentNetVec K L ψ)) := by
  rw [← adConj_submatrix_left, ClassicalCommunication.amplify_adConj,
    mul_vecMulVec_mul_conjTranspose]
  rfl

/-- **The branch vector** `v_{jl} = ((K_j ⊗ L_l) ⊗ 1)ψ` of the labelled isometries
`W = Σ_j |j⟩ ⊗ K_j`, `V = Σ_l |l⟩ ⊗ L_l`, after the exchange. -/
noncomputable def instrumentBlockVec {σ : JA → SA} {τ : JB → SB}
    (W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) (V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)
    (ψ : (WA × WB) × Fin 2 → ℂ) (j : JA) (l : JB) :
    ((KA (σ j) × MB (τ l)) × (KB (τ l) × MA (σ j))) × Fin 2 → ℂ :=
  instrumentNetVec (W.submatrix (fun km => (⟨j, km⟩ : Σ j, KA (σ j) × MA (σ j))) id)
    (V.submatrix (fun km => (⟨l, km⟩ : Σ l, KB (τ l) × MB (τ l))) id) ψ

/-- The stacked post-instrument vector `((W ⊗ V) ⊗ 1)ψ`, records included. -/
noncomputable def instrumentStackVec {σ : JA → SA} {τ : JB → SB}
    (W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) (V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)
    (ψ : (WA × WB) × Fin 2 → ℂ) :
    ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × Fin 2 → ℂ :=
  ((W ⊗ₖ V) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ ψ

variable (σ : JA → SA) (τ : JB → SB) in
/-- The position of the branch `(j, l)` inside the stacked register. -/
def instrumentBlockEmb (j : JA) (l : JB) :
    ((KA (σ j) × MB (τ l)) × (KB (τ l) × MA (σ j))) × Fin 2 →
      ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × Fin 2 :=
  fun i => ((⟨j, (i.1.1.1, i.1.2.2)⟩, ⟨l, (i.1.2.1, i.1.1.2)⟩), i.2)

variable (σ : JA → SA) (τ : JB → SB) in
/-- The stacked register is the disjoint union of the branch registers. -/
def instrumentBlockEquiv :
    (Σ p : JA × JB, ((KA (σ p.1) × MB (τ p.2)) × (KB (τ p.2) × MA (σ p.1))) × Fin 2) ≃
      ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × Fin 2 where
  toFun z := instrumentBlockEmb σ τ z.1.1 z.1.2 z.2
  invFun u := ⟨(u.1.1.1, u.1.2.1), (((u.1.1.2.1, u.1.2.2.2), (u.1.2.2.1, u.1.1.2.2)), u.2)⟩
  left_inv := by rintro ⟨⟨j, l⟩, ⟨⟨⟨k, mb⟩, ⟨kb, m⟩⟩, r⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨j, ⟨k, m⟩⟩, ⟨l, ⟨kb, mb⟩⟩⟩, r⟩; rfl

omit [DecidableEq WA] [DecidableEq WB] [Fintype JA] [Fintype JB] [DecidableEq JA]
  [DecidableEq JB] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)]
  [∀ s, DecidableEq (MB s)] in
theorem instrumentBlockVec_eq {σ : JA → SA} {τ : JB → SB}
    (W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) (V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)
    (ψ : (WA × WB) × Fin 2 → ℂ) (j : JA) (l : JB) :
    instrumentBlockVec W V ψ j l = instrumentStackVec W V ψ ∘ instrumentBlockEmb σ τ j l :=
  rfl

omit [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [DecidableEq JA]
  [DecidableEq JB] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
  [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] in
/-- **The branch norms add up**: `Σ_{j,l} ‖u ∘ ι_{jl}‖² = ‖u‖²`. -/
theorem sum_vecNorm_sq_comp_blockEmb (σ : JA → SA) (τ : JB → SB)
    (u : ((Σ j, KA (σ j) × MA (σ j)) × (Σ l, KB (τ l) × MB (τ l))) × Fin 2 → ℂ) :
    ∑ j, ∑ l, vecNorm (u ∘ instrumentBlockEmb σ τ j l) ^ 2 = vecNorm u ^ 2 := by
  have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ), vecNorm v ^ 2 = ∑ i, Complex.normSq (v i) :=
    fun v => by rw [vecNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
  simp only [hsq]
  rw [← Equiv.sum_comp (instrumentBlockEquiv σ τ), Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

end Blocks

section Scores

variable {WA WB JA JB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [Fintype JA] [Fintype JB]
  [DecidableEq JA] [DecidableEq JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)]
  [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

variable (KA MA KB MB) in
/-- The pre-decoding register of the branch with splits `p = (s_A, s_B)`:
`((K_A(s_A) × M_B(s_B)) × (K_B(s_B) × M_A(s_A))) × R`. -/
abbrev InstrumentBlockIdx (p : SA × SB) : Type :=
  ((KA p.1 × MB p.2) × (KB p.2 × MA p.1)) × Fin 2

variable {D : SA × SB → Type}
  {s : (p : SA × SB) → Bool → D p → Matrix (InstrumentBlockIdx KA MA KB MB p)
    (InstrumentBlockIdx KA MA KB MB p) ℂ → ℝ}

variable (s) in
/-- **The score of labelled isometries** for a game family `s` (one two-target game for every
pair of splits): `Σ_{j,l} s_z^{(σ j, τ l)}(|v_{jl}⟩⟨v_{jl}|)`, the decoder-optimized scores of the
unnormalized branches, decoders chosen separately for every outcome pair. -/
noncomputable def instrumentGameScore (ψ : (WA × WB) × Fin 2 → ℂ)
    (a : Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ)
    (c : Σ τ : JB → SB, Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ) (z : Bool) : ℝ :=
  ∑ j, ∑ l, optScore (s (a.1 j, c.1 l) z)
    (vecMulVec (instrumentBlockVec a.2 c.2 ψ j l) (star (instrumentBlockVec a.2 c.2 ψ j l)))

omit [DecidableEq JA] [DecidableEq JB] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
  [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] in
theorem isUnitVector_instrumentStackVec {σ : JA → SA} {τ : JB → SB}
    {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ} {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ}
    {ψ : (WA × WB) × Fin 2 → ℂ} (hW : IsIsometry W) (hV : IsIsometry V)
    (hψ : IsUnitVector ψ) : IsUnitVector (instrumentStackVec W V ψ) := by
  classical
  rw [isUnitVector_iff_star_dotProduct_self]
  have hM : IsIsometry ((W ⊗ₖ V) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    (hW.kronecker hV).kronecker isIsometry_one
  rw [instrumentStackVec, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show _ = (1 : Matrix _ _ ℂ) from hM, vecMul_one]
  exact (isUnitVector_iff_star_dotProduct_self ψ).mp hψ

omit [DecidableEq JA] [DecidableEq JB] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
  [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] in
theorem sum_vecNorm_sq_instrumentBlockVec {σ : JA → SA} {τ : JB → SB}
    {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ} {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ}
    {ψ : (WA × WB) × Fin 2 → ℂ} (hW : IsIsometry W) (hV : IsIsometry V)
    (hψ : IsUnitVector ψ) : ∑ j, ∑ l, vecNorm (instrumentBlockVec W V ψ j l) ^ 2 = 1 := by
  simp only [instrumentBlockVec_eq]
  rw [sum_vecNorm_sq_comp_blockEmb, vecNorm_of_isUnitVector
    (isUnitVector_instrumentStackVec hW hV hψ), one_pow]

variable {b : ℝ}

omit [DecidableEq JA] [DecidableEq JB] in
/-- Scores of normalized labelled isometries lie in `[0, 1]`. -/
theorem instrumentGameScore_mem_Icc (hs : ∀ p, IsTwoTargetGameBound (s p) b)
    {ψ : (WA × WB) × Fin 2 → ℂ} {σ : JA → SA} {τ : JB → SB}
    {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ} {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ}
    (hψ : IsUnitVector ψ) (hW : IsIsometry W) (hV : IsIsometry V) (z : Bool) :
    instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    ((hs _).isDecoderTest z).optScore_nonneg_of_posSemidef
      (vecMulVec_star_self_posSemidef _), ?_⟩
  calc instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z ≤
      ∑ j, ∑ l, vecNorm (instrumentBlockVec W V ψ j l) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
          rw [← re_trace_vecMulVec_star_self_eq_sq]
          exact ((hs _).isDecoderTest z).optScore_le_re_trace
            (vecMulVec_star_self_posSemidef _)
    _ = 1 := sum_vecNorm_sq_instrumentBlockVec hW hV hψ

omit [DecidableEq JA] [DecidableEq JB] in
/-- **Per-input mean `≤ b`** for normalized labelled isometries. -/
theorem instrumentGameScore_mean_le (hs : ∀ p, IsTwoTargetGameBound (s p) b)
    {ψ : (WA × WB) × Fin 2 → ℂ} {σ : JA → SA} {τ : JB → SB}
    {W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ} {V : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ}
    (hψ : IsUnitVector ψ) (hW : IsIsometry W) (hV : IsIsometry V) :
    (instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ false +
      instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ true) / 2 ≤ b := by
  calc (instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ false +
      instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ true) / 2 =
      ∑ j, ∑ l, (optScore (s (σ j, τ l) false)
          (vecMulVec (instrumentBlockVec W V ψ j l) (star (instrumentBlockVec W V ψ j l))) +
        optScore (s (σ j, τ l) true)
          (vecMulVec (instrumentBlockVec W V ψ j l)
            (star (instrumentBlockVec W V ψ j l)))) / 2 := by
        simp only [instrumentGameScore, ← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ ∑ j, ∑ l, b * vecNorm (instrumentBlockVec W V ψ j l) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
          rw [← re_trace_vecMulVec_star_self_eq_sq]
          exact (hs _).optScore_mean_le_re_trace (vecMulVec_star_self_posSemidef _)
    _ = b := by
        simp only [← Finset.mul_sum]
        rw [sum_vecNorm_sq_instrumentBlockVec hW hV hψ, mul_one]

omit [DecidableEq JA] [DecidableEq JB] in
/-- **Continuity with classical records** (`lem:continuity`, single shot). Same labels, unit
states, isometries: the score moves by at most `‖ψ - ψ'‖ + ‖W - W'‖ + ‖V - V'‖`. -/
theorem instrumentGameScore_le_add (hs : ∀ p, IsTwoTargetGameBound (s p) b)
    {ψ ψ' : (WA × WB) × Fin 2 → ℂ} {σ : JA → SA} {τ : JB → SB}
    {W W' : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ}
    {V V' : Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ} (hψ : IsUnitVector ψ)
    (hψ' : IsUnitVector ψ') (hW : IsIsometry W) (hW' : IsIsometry W') (hV : IsIsometry V)
    (hV' : IsIsometry V') (z : Bool) :
    instrumentGameScore s ψ ⟨σ, W⟩ ⟨τ, V⟩ z ≤
      instrumentGameScore s ψ' ⟨σ, W'⟩ ⟨τ, V'⟩ z +
        (vecNorm (ψ - ψ') + opNorm (W - W') + opNorm (V - V')) := by
  classical
  set u := instrumentStackVec W V ψ
  set u' := instrumentStackVec W' V' ψ'
  have hu : vecNorm u = 1 := vecNorm_of_isUnitVector (isUnitVector_instrumentStackVec hW hV hψ)
  have hu' : vecNorm u' = 1 :=
    vecNorm_of_isUnitVector (isUnitVector_instrumentStackVec hW' hV' hψ')
  have hsub : vecNorm (u - u') ≤ vecNorm (ψ - ψ') + opNorm (W - W') + opNorm (V - V') :=
    vecNorm_kronecker_mulVec_sub_le_rect hW.opNorm_le_one hV.opNorm_le_one hW'.opNorm_le_one
      ψ ψ' (vecNorm_of_isUnitVector hψ').le
  have hadd : vecNorm (u + u') ≤ 2 := by
    have := vecNorm_add_le u u'
    linarith
  -- blocks indexed by `JA × JB`
  have key := sum_optScore_vecMulVec_le (β := JA × JB)
    (κ := fun p => InstrumentBlockIdx KA MA KB MB (σ p.1, τ p.2))
    (s := fun p => s (σ p.1, τ p.2) z) (fun p => ((hs _).isDecoderTest z))
    (fun p => u ∘ instrumentBlockEmb σ τ p.1 p.2) (fun p => u' ∘ instrumentBlockEmb σ τ p.1 p.2)
  simp only [Fintype.sum_prod_type] at key
  have e1 : ∑ j, ∑ l, vecNorm (u ∘ instrumentBlockEmb σ τ j l - u' ∘ instrumentBlockEmb σ τ j l)
      ^ 2 = vecNorm (u - u') ^ 2 := by
    rw [← sum_vecNorm_sq_comp_blockEmb σ τ (u - u')]
    rfl
  have e2 : ∑ j, ∑ l, vecNorm (u ∘ instrumentBlockEmb σ τ j l + u' ∘ instrumentBlockEmb σ τ j l)
      ^ 2 = vecNorm (u + u') ^ 2 := by
    rw [← sum_vecNorm_sq_comp_blockEmb σ τ (u + u')]
    rfl
  have e3 := sum_vecNorm_sq_comp_blockEmb σ τ u
  have e4 := sum_vecNorm_sq_comp_blockEmb σ τ u'
  rw [e1, e2, e3, e4, Real.sqrt_sq (vecNorm_nonneg _), Real.sqrt_sq (vecNorm_nonneg _), hu,
    hu'] at key
  simp only [instrumentGameScore, instrumentBlockVec_eq]
  have h0 := vecNorm_nonneg (u - u')
  have hprod : vecNorm (u - u') * vecNorm (u + u') ≤
      (vecNorm (ψ - ψ') + opNorm (W - W') + opNorm (V - V')) * 2 :=
    mul_le_mul hsub hadd (vecNorm_nonneg _) (h0.trans hsub)
  linarith

end Scores

/-! ### Net descriptions -/

section Net

variable (X Y WA WB JA JB SA SB : Type) (KA MA : SA → Type) (KB MB : SB → Type)
  [Fintype JA] [Fintype JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)]
  [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] in
/-- **A net description**: an initial state and, for every input, a split labelling with its
stacked isometry. -/
abbrev InstrumentNetDesc : Type :=
  ((WA × WB) × Fin 2 → ℂ) × (X → Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) ×
    (Y → Σ τ : JB → SB, Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ)

variable {X Y WA WB JA JB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [Fintype JA] [Fintype JB]
  [DecidableEq JA] [DecidableEq JB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)]
  [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

/-- A description with a normalized state and isometric stacked instruments. -/
def IsInstrumentNetCentre (c : InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB) : Prop :=
  IsUnitVector c.1 ∧ (∀ x, IsIsometry (c.2.1 x).2) ∧ ∀ y, IsIsometry (c.2.2 y).2

variable {D : SA × SB → Type}
  {s : (p : SA × SB) → Bool → D p → Matrix (InstrumentBlockIdx KA MA KB MB p)
    (InstrumentBlockIdx KA MA KB MB p) ℂ → ℝ}

variable (s) in
/-- **The score table of a description** on the input pair `i = (x, y)`. -/
noncomputable def instrumentNetScore (c : InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB)
    (i : X × Y) (z : Bool) : ℝ :=
  instrumentGameScore s c.1 (c.2.1 i.1) (c.2.2 i.2) z

variable {b : ℝ}

omit [DecidableEq JA] [DecidableEq JB] in
theorem instrumentNetScore_mem_Icc (hs : ∀ p, IsTwoTargetGameBound (s p) b)
    {c : InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB} (hc : IsInstrumentNetCentre c)
    (i : X × Y) (z : Bool) : instrumentNetScore s c i z ∈ Set.Icc (0 : ℝ) 1 :=
  instrumentGameScore_mem_Icc hs hc.1 (hc.2.1 i.1) (hc.2.2 i.2) z

omit [DecidableEq JA] [DecidableEq JB] in
theorem instrumentNetScore_mean_le (hs : ∀ p, IsTwoTargetGameBound (s p) b)
    {c : InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB} (hc : IsInstrumentNetCentre c)
    (i : X × Y) : (instrumentNetScore s c i false + instrumentNetScore s c i true) / 2 ≤ b :=
  instrumentGameScore_mean_le hs hc.1 (hc.2.1 i.1) (hc.2.2 i.2)

omit [DecidableEq JA] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)] in
/-- The stacked register of a labelling has at most `|J_A| d_A` elements. -/
theorem card_sigma_le {σ : JA → SA} {dA : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA) :
    Fintype.card (Σ j, KA (σ j) × MA (σ j)) ≤ Fintype.card JA * dA := by
  rw [Fintype.card_sigma]
  calc ∑ j, Fintype.card (KA (σ j) × MA (σ j)) ≤ ∑ _j : JA, dA :=
        Finset.sum_le_sum fun j _ => by rw [Fintype.card_prod]; exact hdA _
    _ = Fintype.card JA * dA := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Local nets with labels**: for every labelling `σ` an isometry net; together at most
`|S_A|^|J_A| (1 + 2/δ)^(2 |J_A| d_A |W_A|)` labelled isometries, and every labelled isometry has a
centre with the same labels within `δ`. -/
theorem exists_labelledIsometry_net [Fintype SA] [DecidableEq SA] {dA : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ),
      (∀ a ∈ F, IsIsometry a.2) ∧
      (F.card : ℝ) ≤ (Fintype.card SA : ℝ) ^ Fintype.card JA *
        (1 + 2 / δ) ^ (2 * (Fintype.card JA * dA * Fintype.card WA)) ∧
      ∀ (σ : JA → SA) (W : Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ), IsIsometry W →
        ∃ W', (⟨σ, W'⟩ : Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ) ∈ F ∧
          IsIsometry W' ∧ opNorm (W - W') ≤ δ := by
  classical
  choose G hGiso hGcard hGnet using fun σ : JA → SA =>
    exists_isometry_opNorm_net (Σ j, KA (σ j) × MA (σ j)) WA hδ
  refine ⟨Finset.univ.sigma G, fun a ha => hGiso a.1 a.2 (Finset.mem_sigma.mp ha).2, ?_,
    fun σ W hW => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + 2 / δ := by
      have : 0 < 2 / δ := by positivity
      linarith
    rw [Finset.card_sigma]
    push_cast
    calc ∑ σ, ((G σ).card : ℝ) ≤ ∑ _σ : JA → SA,
        (1 + 2 / δ) ^ (2 * (Fintype.card JA * dA * Fintype.card WA)) :=
          Finset.sum_le_sum fun σ _ => (hGcard σ).trans (pow_le_pow_right₀ h1 (by
            have := card_sigma_le (σ := σ) hdA
            have := Nat.mul_le_mul_right (Fintype.card WA) this
            omega))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
          push_cast
          ring
  · obtain ⟨W', hW', hd⟩ := hGnet σ W hW
    exact ⟨W', Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hW'⟩, hGiso σ W' hW', hd⟩

/-- **The net of instrument strategies.** For `δ > 0` there is a finite family `C` of
centres (normalized state, isometric stacked instruments) with
`|C| ≤ (1 + 2/δ)^(2|ι|) (|S_A|^|J_A| (1 + 2/δ)^(2 |J_A| d_A |W_A|))^|X|
(|S_B|^|J_B| (1 + 2/δ)^(2 |J_B| d_B |W_B|))^|Y|`, `ι = (W_A × W_B) × R`, such that every
normalized state with labelled isometries for every input has a centre with the **same labels**,
`δ`-close in the state and in every isometry. -/
theorem exists_instrumentNet [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype SA] [Fintype SB] [DecidableEq SA] [DecidableEq SB] {dA dB : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA)
    (hdB : ∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ dB) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card ((WA × WB) × Fin 2)) *
        ((Fintype.card SA : ℝ) ^ Fintype.card JA *
          (1 + 2 / δ) ^ (2 * (Fintype.card JA * dA * Fintype.card WA))) ^ Fintype.card X *
        ((Fintype.card SB : ℝ) ^ Fintype.card JB *
          (1 + 2 / δ) ^ (2 * (Fintype.card JB * dB * Fintype.card WB))) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsInstrumentNetCentre c) ∧
      ∀ (ψ : (WA × WB) × Fin 2 → ℂ), IsUnitVector ψ →
        ∀ (a : X → Σ σ : JA → SA, Matrix (Σ j, KA (σ j) × MA (σ j)) WA ℂ),
          (∀ x, IsIsometry (a x).2) →
        ∀ (e : Y → Σ τ : JB → SB, Matrix (Σ l, KB (τ l) × MB (τ l)) WB ℂ),
          (∀ y, IsIsometry (e y).2) →
        ∃ c ∈ C, vecNorm (ψ - c.1) ≤ δ ∧
          (∀ x, ∃ W', c.2.1 x = ⟨(a x).1, W'⟩ ∧ opNorm ((a x).2 - W') ≤ δ) ∧
          ∀ y, ∃ V', c.2.2 y = ⟨(e y).1, V'⟩ ∧ opNorm ((e y).2 - V') ≤ δ := by
  classical
  obtain ⟨FS, hFS, hFScard, hFSnet⟩ := exists_unitVector_net ((WA × WB) × Fin 2) hδ
  obtain ⟨FA, hFA, hFAcard, hFAnet⟩ :=
    exists_labelledIsometry_net (JA := JA) (KA := KA) (MA := MA) (WA := WA) hdA hδ
  obtain ⟨FB, hFB, hFBcard, hFBnet⟩ :=
    exists_labelledIsometry_net (JA := JB) (KA := KB) (MA := MB) (WA := WB) hdB hδ
  refine ⟨FS ×ˢ (Fintype.piFinset fun _ : X => FA) ×ˢ (Fintype.piFinset fun _ : Y => FB),
    ?_, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ]
    push_cast
    rw [← mul_assoc]
    gcongr
  · intro c hc
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hc
    exact ⟨hFS _ hc.1, fun x => hFA _ (hc.2.1 x), fun y => hFB _ (hc.2.2 y)⟩
  · intro ψ hψ a ha e he
    obtain ⟨w, hw, hwd⟩ := hFSnet ψ hψ
    choose WA' hWA' _ hWAd using fun x => hFAnet (a x).1 (a x).2 (ha x)
    choose VB' hVB' _ hVBd using fun y => hFBnet (e y).1 (e y).2 (he y)
    refine ⟨(w, fun x => ⟨(a x).1, WA' x⟩, fun y => ⟨(e y).1, VB' y⟩), ?_, hwd,
      fun x => ⟨WA' x, rfl, hWAd x⟩, fun y => ⟨VB' y, rfl, hVBd y⟩⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hw, hWA', hVB'⟩

/-- **Score form.** The net of `exists_instrumentNet` bounds the average score of every
centre description `d`: for every `f` some `c ∈ C` has
`avg_{x,y} s_d((x, y), f x y) ≤ avg_{x,y} s_c((x, y), f x y) + 3δ`. -/
theorem exists_instrumentNet_avg_le [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype SA] [Fintype SB] [DecidableEq SA] [DecidableEq SB] {dA dB : ℕ}
    (hs : ∀ p, IsTwoTargetGameBound (s p) b)
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA)
    (hdB : ∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ dB) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Finset (InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB),
      (C.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card ((WA × WB) × Fin 2)) *
        ((Fintype.card SA : ℝ) ^ Fintype.card JA *
          (1 + 2 / δ) ^ (2 * (Fintype.card JA * dA * Fintype.card WA))) ^ Fintype.card X *
        ((Fintype.card SB : ℝ) ^ Fintype.card JB *
          (1 + 2 / δ) ^ (2 * (Fintype.card JB * dB * Fintype.card WB))) ^ Fintype.card Y ∧
      (∀ c ∈ C, IsInstrumentNetCentre c) ∧
      ∀ (d : InstrumentNetDesc X Y WA WB JA JB SA SB KA MA KB MB), IsInstrumentNetCentre d →
        ∀ f : X → Y → Bool, ∃ c ∈ C,
          inputAverage (fun x y => instrumentNetScore s d (x, y) (f x y)) ≤
            (∑ i : X × Y, instrumentNetScore s c i (f i.1 i.2)) / Fintype.card (X × Y) +
              3 * δ := by
  obtain ⟨C, hcard, hcen, hnet⟩ := exists_instrumentNet (X := X) (Y := Y) (WA := WA) (WB := WB)
    (JA := JA) (JB := JB) (KA := KA) (MA := MA) (KB := KB) (MB := MB) hdA hdB hδ
  refine ⟨C, hcard, hcen, fun d hd f => ?_⟩
  obtain ⟨c, hc, hψ, hW, hV⟩ := hnet d.1 hd.1 d.2.1 hd.2.1 d.2.2 hd.2.2
  refine ⟨c, hc, inputAverage_le_sum_div_add (by linarith) fun x y => ?_⟩
  obtain ⟨W', hcW, hWd⟩ := hW x
  obtain ⟨V', hcV, hVd⟩ := hV y
  have hcc := hcen c hc
  have hW'iso : IsIsometry W' := by
    have := hcc.2.1 x
    rw [hcW] at this
    exact this
  have hV'iso : IsIsometry V' := by
    have := hcc.2.2 y
    rw [hcV] at this
    exact this
  have h := instrumentGameScore_le_add hs hd.1 hcc.1 (hd.2.1 x) hW'iso (hd.2.2 y) hV'iso (f x y)
    (σ := (d.2.1 x).1) (τ := (d.2.2 y).1) (W := (d.2.1 x).2) (V := (d.2.2 y).2)
  change instrumentGameScore s d.1 (d.2.1 x) (d.2.2 y) (f x y) ≤
    instrumentGameScore s c.1 (c.2.1 x) (c.2.2 y) (f x y) + 3 * δ
  rw [hcW, hcV]
  linarith

end Net

end BoundedIOInstrument

/-! ### Strategies as net descriptions -/

namespace BoundedIOInstrumentStrategy

open BoundedIOInstrument DecoderScore

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {OA OB : Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] [Fintype OA]
  [Fintype OB] [DecidableEq OA] [DecidableEq OB]

/-- **Alice's stacked isometry** `W_A^x = Σ_j |j⟩ ⊗ K_j^x` (`eq:isometry`). -/
def krausStackA (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) :
    Matrix (Σ j : S.JA, KA (S.splitA x j) × MA (S.splitA x j)) WA ℂ :=
  fun p w => S.krausA x p.1 p.2 w

/-- **Bob's stacked isometry** `W_B^y = Σ_l |l⟩ ⊗ L_l^y`. -/
def krausStackB (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (y : Y) :
    Matrix (Σ l : S.JB, KB (S.splitB y l) × MB (S.splitB y l)) WB ℂ :=
  fun p w => S.krausB y p.1 p.2 w

theorem isIsometry_krausStackA (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB)
    (x : X) : IsIsometry (S.krausStackA x) := by
  unfold IsIsometry
  rw [← S.krausA_complete x]
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Fintype.sum_sigma,
    krausStackA]

theorem isIsometry_krausStackB (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB)
    (y : Y) : IsIsometry (S.krausStackB y) := by
  unfold IsIsometry
  rw [← S.krausB_complete y]
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Fintype.sum_sigma,
    krausStackB]

/-- **The net description of a strategy**: its state and labelled stacked isometries. -/
def toNetDesc (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) :
    InstrumentNetDesc X Y WA WB S.JA S.JB SA SB KA MA KB MB :=
  (S.state, fun x => ⟨S.splitA x, S.krausStackA x⟩, fun y => ⟨S.splitB y, S.krausStackB y⟩)

theorem isInstrumentNetCentre_toNetDesc
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) :
    IsInstrumentNetCentre S.toNetDesc :=
  ⟨S.state_unit, S.isIsometry_krausStackA, S.isIsometry_krausStackB⟩

/-- **A branch score is a decoder test of the pure branch vector**: the effect `T` after the two
decoder channels, applied to `|v_{jl}⟩⟨v_{jl}|`. -/
theorem branchScore_eq_effectScore
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) (y : Y)
    (T : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) (j : S.JA) (l : S.JB) :
    S.branchScore x y T j l = effectScore T
      (kronMap (kronMap (channelOf (S.decA x y j l)) (channelOf (S.decB x y j l))) LinearMap.id
        (vecMulVec (instrumentBlockVec (S.krausStackA x) (S.krausStackB y) S.state j l)
          (star (instrumentBlockVec (S.krausStackA x) (S.krausStackB y) S.state j l)))) := by
  simp only [branchScore, branchChannel, exchangeRound, testScore, effectScore]
  rw [amplify_comp, amplify_exchange_vecMulVec_rect, ← kronMap_id_right]
  rfl

end BoundedIOInstrumentStrategy

end NLQC.Core
