module

public import NLQC.Core.Games.BroadcastUncertainty

@[expose] public section

/-!
# Helstrom measurements and the Fuchs–van de Graaf bound
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The Helstrom projector**: for Hermitian `D` there is `0 ≤ M ≤ 1` with
`Re Tr(M D) = (‖D‖₁ + Re Tr D)/2` (the projector onto the positive part). -/
theorem exists_helstrom {D : Matrix X X ℂ} (hD : D.IsHermitian) :
    ∃ M : Matrix X X ℂ, M.PosSemidef ∧ (1 - M).PosSemidef ∧
      (trace (M * D)).re = (traceNorm D + (trace D).re) / 2 := by
  let U := hD.eigenvectorUnitary
  set ev := hD.eigenvalues
  have hUU : (U : Matrix X X ℂ)ᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hUU' : (U : Matrix X X ℂ) * (U : Matrix X X ℂ)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  have hDU : D = (U : Matrix X X ℂ) * diagonal (fun i => (ev i : ℂ)) * (U : Matrix X X ℂ)ᴴ := by
    conv_lhs => rw [hD.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  set ind : X → ℝ := fun i => if 0 < ev i then 1 else 0
  set M := (U : Matrix X X ℂ) * diagonal (fun i => (ind i : ℂ)) * (U : Matrix X X ℂ)ᴴ
  have hdiag : ∀ w : X → ℝ, (∀ i, 0 ≤ w i) →
      ((U : Matrix X X ℂ) * diagonal (fun i => (w i : ℂ)) * (U : Matrix X X ℂ)ᴴ).PosSemidef :=
    fun w hw => (posSemidef_diagonal_iff.mpr fun i => by
      exact_mod_cast hw i).mul_mul_conjTranspose_same _
  refine ⟨M, hdiag ind fun i => by simp only [ind]; split_ifs <;> norm_num, ?_, ?_⟩
  · have : 1 - M = (U : Matrix X X ℂ) * diagonal (fun i => ((1 - ind i : ℝ) : ℂ)) *
        (U : Matrix X X ℂ)ᴴ := by
      rw [show (fun i => ((1 - ind i : ℝ) : ℂ)) = fun i => 1 - (ind i : ℂ) by
        funext i; push_cast; ring, ← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hUU']
    rw [this]
    exact hdiag _ fun i => by simp only [ind]; split_ifs <;> norm_num
  · have htr : trace (M * D) = ∑ i, ((ind i * ev i : ℝ) : ℂ) := by
      rw [hDU]
      have : M * ((U : Matrix X X ℂ) * diagonal (fun i => (ev i : ℂ)) * (U : Matrix X X ℂ)ᴴ) =
          (U : Matrix X X ℂ) * (diagonal (fun i => (ind i : ℂ)) *
            diagonal (fun i => (ev i : ℂ))) * (U : Matrix X X ℂ)ᴴ := by
        simp only [M, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix X X ℂ)ᴴ (U : Matrix X X ℂ), hUU, Matrix.one_mul]
      rw [this, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
        trace_diagonal]
      push_cast; rfl
    have hnorm := IsHermitian.traceNorm_eq D hD
    have hsum : (trace D).re = ∑ i, ev i := by
      rw [hD.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]; rfl
    rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re, hnorm, hsum, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ind]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; ring

/-- The trace norm is attained by a contraction with real positive pairing. -/
theorem exists_contraction_traceNorm (A : Matrix X X ℂ) :
    ∃ W : Matrix X X ℂ, opNorm W ≤ 1 ∧ frobInner W A = traceNorm A := by
  obtain ⟨B, hB, hmax⟩ := (isCompact_opNorm_ball (m := X) (n := X)).exists_isMaxOn
    ⟨0, show opNorm (0 : Matrix X X ℂ) ≤ 1 by rw [(opNorm_eq_zero_iff _).mpr rfl]; norm_num⟩
    (continuous_norm.comp (by unfold frobInner; fun_prop : Continuous fun B : Matrix X X ℂ =>
      frobInner B A)).continuousOn
  have hB' : opNorm B ≤ 1 := hB
  have heq : ‖frobInner B A‖ = traceNorm A :=
    le_antisymm (norm_frobInner_le_traceNorm A B hB')
      (traceNorm_le fun C hC => hmax (show opNorm C ≤ 1 from hC))
  set c := frobInner B A
  by_cases hc : c = 0
  · refine ⟨0, by rw [(opNorm_eq_zero_iff _).mpr rfl]; norm_num, ?_⟩
    rw [← heq, hc]; simp [frobInner]
  · refine ⟨(c / (‖c‖ : ℂ)) • B, ?_, ?_⟩
    · have hn : ‖c / (‖c‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc)]
      rw [opNorm_eq_l2_opNorm, norm_smul, hn, one_mul, ← opNorm_eq_l2_opNorm]
      exact hB'
    · rw [frobInner_eq_trace, conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
        ← frobInner_eq_trace, ← heq]
      have hc' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        show frobInner B A = c from rfl, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast; ring

/-- A contraction satisfies `W W† ≤ 1`. -/
theorem one_sub_mul_conjTranspose_psd {W : Matrix X X ℂ} (hW : opNorm W ≤ 1) :
    (1 - W * Wᴴ).PosSemidef := by
  have h1 := CStarAlgebra.mul_star_le_algebraMap_norm_sq W
  rw [← opNorm_eq_l2_opNorm, Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose] at h1
  have h2 : opNorm W ^ 2 ≤ 1 := by
    have := opNorm_nonneg W; nlinarith
  have hsplit : 1 - W * Wᴴ = ((1 - opNorm W ^ 2) • (1 : Matrix X X ℂ)) +
      (opNorm W ^ 2 • (1 : Matrix X X ℂ) - W * Wᴴ) := by
    rw [sub_smul, one_smul]; abel
  rw [hsplit]
  exact (PosSemidef.one.smul (sub_nonneg.mpr h2)).add (Matrix.le_iff.mp h1)

omit [DecidableEq X] in
/-- `Re ⟨A, A⟩ = Σ |A_{ki}|²`. -/
theorem re_frobInner_self (A : Matrix X X ℂ) :
    (frobInner A A).re = ∑ p : X × X, ‖A p.1 p.2‖ ^ 2 := by
  rw [frobInner, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

omit [DecidableEq X] in
/-- **Cauchy–Schwarz** for the Hilbert–Schmidt pairing. -/
theorem norm_frobInner_le_sqrt (A B : Matrix X X ℂ) :
    ‖frobInner A B‖ ≤ √(frobInner A A).re * √(frobInner B B).re := by
  rw [re_frobInner_self, re_frobInner_self]
  calc ‖frobInner A B‖ ≤ ∑ p : X × X, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
        rw [frobInner, Fintype.sum_prod_type]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **Fidelity under a two-outcome measurement**: for `0 ≤ M ≤ 1`,
`F(ρ, σ) ≤ √(Tr(Mρ) Tr(Mσ)) + √(Tr((1-M)ρ) Tr((1-M)σ))`. -/
theorem rootFidelity_le_measure {ρ σ M : Matrix X X ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hM : M.PosSemidef) (hM' : (1 - M).PosSemidef) :
    rootFidelity ρ σ ≤ √((trace (M * ρ)).re * (trace (M * σ)).re) +
      √((trace ((1 - M) * ρ)).re * (trace ((1 - M) * σ)).re) := by
  obtain ⟨W, hW, hWA⟩ := exists_contraction_traceNorm (msqrt ρ * msqrt σ)
  set R := msqrt ρ
  set T := msqrt σ
  have hR : Rᴴ = R := (msqrt_isHermitian ρ).eq
  have hT : Tᴴ = T := (msqrt_isHermitian σ).eq
  -- one term for each effect `N = C C`
  have term : ∀ N : Matrix X X ℂ, N.PosSemidef →
      ‖frobInner (msqrt N * R * W) (msqrt N * T)‖ ≤ √((trace (N * ρ)).re * (trace (N * σ)).re) := by
    intro N hN
    set C := msqrt N
    have hC : Cᴴ = C := (msqrt_isHermitian N).eq
    refine (norm_frobInner_le_sqrt _ _).trans ?_
    rw [Real.sqrt_mul' _ (trace_mul_re_nonneg hN hσ)]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (le_of_eq (congrArg Real.sqrt ?_))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · -- `‖C R W‖² ≤ Tr(N ρ)`
      have hpsd := (one_sub_mul_conjTranspose_psd hW).mul_mul_conjTranspose_same (C * R)
      have h0 := trace_mul_re_nonneg PosSemidef.one hpsd
      rw [Matrix.one_mul] at h0
      rw [frobInner_eq_trace, conjTranspose_mul, conjTranspose_mul, hC, hR]
      have e2 : (C * R * (1 - W * Wᴴ) * (C * R)ᴴ) =
          C * R * R * C - C * R * W * (Wᴴ * (R * C)) := by
        rw [conjTranspose_mul, hC, hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      rw [e2, trace_sub, Complex.sub_re] at h0
      have e3 : (trace (Wᴴ * (R * C) * (C * R * W))).re =
          (trace (C * R * W * (Wᴴ * (R * C)))).re := by
        rw [trace_mul_comm]
      have e4 : (trace (C * R * R * C)).re = (trace (N * ρ)).re := by
        rw [show C * R * R * C = C * (R * R) * C by simp only [Matrix.mul_assoc],
          msqrt_mul_self hρ, trace_mul_comm, ← Matrix.mul_assoc, msqrt_mul_self hN]
      rw [e3]; linarith
    · rw [frobInner_eq_trace, conjTranspose_mul, hC, hT,
        show T * C * (C * T) = T * (C * C) * T by simp only [Matrix.mul_assoc],
        msqrt_mul_self hN, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
        msqrt_mul_self hσ]
  have hsplit : R * T = R * (msqrt M * msqrt M) * T + R * (msqrt (1 - M) * msqrt (1 - M)) * T := by
    rw [msqrt_mul_self hM, msqrt_mul_self hM', ← Matrix.add_mul, ← Matrix.mul_add,
      add_sub_cancel, Matrix.mul_one]
  have hkey : ∀ N : Matrix X X ℂ, frobInner W (R * (msqrt N * msqrt N) * T) =
      frobInner (msqrt N * R * W) (msqrt N * T) := by
    intro N
    rw [frobInner_eq_trace, frobInner_eq_trace, conjTranspose_mul, conjTranspose_mul,
      (msqrt_isHermitian N).eq, hR]
    simp only [Matrix.mul_assoc]
  calc rootFidelity ρ σ = (frobInner W (R * T)).re := by rw [hWA]; rfl
    _ = (frobInner W (R * (msqrt M * msqrt M) * T)).re +
        (frobInner W (R * (msqrt (1 - M) * msqrt (1 - M)) * T)).re := by
        rw [hsplit, frobInner_eq_trace, frobInner_eq_trace, frobInner_eq_trace, Matrix.mul_add,
          trace_add, Complex.add_re]
    _ ≤ ‖frobInner W (R * (msqrt M * msqrt M) * T)‖ +
        ‖frobInner W (R * (msqrt (1 - M) * msqrt (1 - M)) * T)‖ :=
        add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ _ := by
        rw [hkey, hkey]
        exact add_le_add (term M hM) (term (1 - M) hM')

/-- `√(pq) + √((1-p)(1-q)) ≤ √(1 - (p-q)²)` for `p, q ∈ [0, 1]`. -/
theorem sqrt_mul_add_sqrt_mul_le {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : √(p * q) + √((1 - p) * (1 - q)) ≤ √(1 - (p - q) ^ 2) := by
  set a := √p
  set b := √(1 - p)
  set c := √q
  set d := √(1 - q)
  have ha : a ^ 2 = p := Real.sq_sqrt hp0
  have hb : b ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have hc : c ^ 2 = q := Real.sq_sqrt hq0
  have hd : d ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have e1 : √(p * q) = a * c := Real.sqrt_mul hp0 q
  have e2 : √((1 - p) * (1 - q)) = b * d := Real.sqrt_mul (by linarith) (1 - q)
  rw [e1, e2]
  have hnn : 0 ≤ a * c + b * d :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.le_sqrt_of_sq_le
  have h1 : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = 1 := by
    linear_combination (c ^ 2 + d ^ 2) * ha + (c ^ 2 + d ^ 2) * hb + hc + hd
  have h2 : (a * d + b * c) ^ 2 ≤ 1 := by
    have : (a * d + b * c) ^ 2 + (a * c - b * d) ^ 2 = 1 := by
      linear_combination (c ^ 2 + d ^ 2) * ha + (c ^ 2 + d ^ 2) * hb + hc + hd
    nlinarith [sq_nonneg (a * c - b * d)]
  have h3 : p - q = (a * d - b * c) * (a * d + b * c) := by
    linear_combination (-d ^ 2) * ha - p * hd + c ^ 2 * hb + (1 - p) * hc
  rw [h3]
  nlinarith [sq_nonneg (a * d - b * c), h2, sq_nonneg (a * d + b * c)]

section Density

variable {ρ σ : Matrix X X ℂ}

theorem re_trace_mul_le_one {M : Matrix X X ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    (hM' : (1 - M).PosSemidef) : (trace (M * ρ)).re ≤ 1 := by
  have := trace_mul_re_nonneg hM' hρ
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ1, Complex.one_re] at this
  linarith

theorem re_trace_one_sub_mul {M : Matrix X X ℂ} (hρ1 : trace ρ = 1) :
    (trace ((1 - M) * ρ)).re = 1 - (trace (M * ρ)).re := by
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ1, Complex.one_re]

/-- Every two-outcome measurement distinguishes at most by the trace distance. -/
theorem re_trace_mul_sub_le {M : Matrix X X ℂ} (hM : M.PosSemidef) (hM' : (1 - M).PosSemidef)
    (hρ1 : trace ρ = 1) (hσ1 : trace σ = 1) :
    (trace (M * (ρ - σ))).re ≤ traceDist ρ σ := by
  have hle := norm_frobInner_le_traceNorm (ρ - σ) _ (opNorm_two_mul_sub_one_le hM hM')
  have hval : frobInner (M - (1 - M)) (ρ - σ) = 2 * trace (M * (ρ - σ)) := by
    rw [frobInner_eq_trace, conjTranspose_sub, conjTranspose_sub, conjTranspose_one,
      hM.isHermitian.eq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_sub,
      trace_sub, hρ1, hσ1]
    ring
  rw [hval] at hle
  have := Complex.re_le_norm (2 * trace (M * (ρ - σ)))
  rw [show (2 * trace (M * (ρ - σ))).re = 2 * (trace (M * (ρ - σ))).re by simp] at this
  unfold traceDist
  linarith

/-- The Helstrom measurement attains the trace distance. -/
theorem exists_helstrom_density (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : trace ρ = 1)
    (hσ1 : trace σ = 1) :
    ∃ M : Matrix X X ℂ, M.PosSemidef ∧ (1 - M).PosSemidef ∧
      (trace (M * (ρ - σ))).re = traceDist ρ σ := by
  obtain ⟨M, hM, hM', h⟩ := exists_helstrom (hρ.isHermitian.sub hσ.isHermitian)
  refine ⟨M, hM, hM', ?_⟩
  rw [h, trace_sub, hρ1, hσ1, sub_self, Complex.zero_re, add_zero]
  rfl

/-- **Fuchs–van de Graaf** (upper bound): `F(ρ, σ) ≤ √(1 - D(ρ, σ)²)` for density matrices. -/
theorem rootFidelity_le_sqrt (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : trace ρ = 1)
    (hσ1 : trace σ = 1) : rootFidelity ρ σ ≤ √(1 - traceDist ρ σ ^ 2) := by
  obtain ⟨M, hM, hM', hD⟩ := exists_helstrom_density hρ hσ hρ1 hσ1
  have hF := rootFidelity_le_measure hρ hσ hM hM'
  rw [re_trace_one_sub_mul hρ1, re_trace_one_sub_mul hσ1] at hF
  have hpq : (trace (M * ρ)).re - (trace (M * σ)).re = traceDist ρ σ := by
    rw [← hD, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rw [← hpq]
  exact hF.trans (sqrt_mul_add_sqrt_mul_le (trace_mul_re_nonneg hM hρ)
    (re_trace_mul_le_one hρ hρ1 hM') (trace_mul_re_nonneg hM hσ)
    (re_trace_mul_le_one hσ hσ1 hM'))

end Density

/-- The optimal probability of guessing which of two equiprobable states `ρ`, `σ` was
prepared. -/
noncomputable def guessProb (ρ σ : Matrix X X ℂ) : ℝ :=
  sSup {s | ∃ M : Matrix X X ℂ, M.PosSemidef ∧ (1 - M).PosSemidef ∧
    s = ((trace (M * ρ)).re + (trace ((1 - M) * σ)).re) / 2}

/-- **Holevo–Helstrom** (equiprobable case): `p_g(ρ, σ) = (1 + D(ρ, σ))/2`. -/
theorem guessProb_eq {ρ σ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ1 : trace ρ = 1) (hσ1 : trace σ = 1) : guessProb ρ σ = (1 + traceDist ρ σ) / 2 := by
  have hval : ∀ M : Matrix X X ℂ, ((trace (M * ρ)).re + (trace ((1 - M) * σ)).re) / 2 =
      (1 + (trace (M * (ρ - σ))).re) / 2 := fun M => by
    rw [re_trace_one_sub_mul hσ1, Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, hM', hD⟩ := exists_helstrom_density hρ hσ hρ1 hσ1
    exact ⟨M, hM, hM', by rw [hval, hD]⟩
  · rintro s ⟨M, hM, hM', rfl⟩
    rw [hval]
    have := re_trace_mul_sub_le hM hM' hρ1 hσ1
    linarith

section Guessing

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- `cos(θ/2) α₀ + e^{iφ} sin(θ/2) α₁`. -/
noncomputable def blochComb (a₀ a₁ : X × Y → ℂ) (θ φ : ℝ) : X × Y → ℂ :=
  (Real.cos (θ / 2) : ℂ) • a₀ + ((Real.sin (θ / 2) : ℂ) * Complex.exp (φ * Complex.I)) • a₁

/-- **The uncertainty relation for guessing probabilities** (`cor:guessing-probability-UR`): for
unit vectors `α₀`, `α₁`, `α_θ`, `α_ω` as in `uncertainty_relation`,
`p_g(α_θ^Y, α_ω^Y) ≤ ½ [|z₁| √(1 - (2 p_g(α₀^X, α₁^X) - 1)²) + |z₂| (2 p_g(α₀^Y, α₁^Y) - 1) + 1]`.
It combines the uncertainty relation with Holevo–Helstrom and Fuchs–van de Graaf. -/
theorem guessProb_uncertainty (a₀ a₁ : X × Y → ℂ) (θ ω φ φ' : ℝ)
    (h₀ : star a₀ ⬝ᵥ a₀ = 1) (h₁ : star a₁ ⬝ᵥ a₁ = 1)
    (hθ : star (blochComb a₀ a₁ θ φ) ⬝ᵥ blochComb a₀ a₁ θ φ = 1)
    (hω : star (blochComb a₀ a₁ ω φ') ⬝ᵥ blochComb a₀ a₁ ω φ' = 1) :
    guessProb (margY (blochComb a₀ a₁ θ φ) (blochComb a₀ a₁ θ φ))
        (margY (blochComb a₀ a₁ ω φ') (blochComb a₀ a₁ ω φ')) ≤
      (‖((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
            (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2‖ *
          √(1 - (2 * guessProb (margX a₀ a₀) (margX a₁ a₁) - 1) ^ 2) +
        |(Real.cos θ - Real.cos ω) / 2| *
          (2 * guessProb (margY a₀ a₀) (margY a₁ a₁) - 1) + 1) / 2 := by
  have hUR := uncertainty_relation a₀ a₁ θ ω φ φ'
  rw [guessProb_eq (margY_psd _) (margY_psd _) (by rw [trace_margY, hθ])
      (by rw [trace_margY, hω]),
    guessProb_eq (margX_psd _) (margX_psd _) (by rw [trace_margX, h₀]) (by rw [trace_margX, h₁]),
    guessProb_eq (margY_psd _) (margY_psd _) (by rw [trace_margY, h₀]) (by rw [trace_margY, h₁])]
  have hF := rootFidelity_le_sqrt (margX_psd a₀) (margX_psd a₁) (by rw [trace_margX, h₀])
    (by rw [trace_margX, h₁])
  have hz := norm_nonneg (((Real.sin θ : ℂ) * Complex.exp (-(φ * Complex.I)) -
    (Real.sin ω : ℂ) * Complex.exp (-(φ' * Complex.I))) / 2)
  have h2 : ∀ t : ℝ, 2 * ((1 + t) / 2) - 1 = t := fun t => by ring
  rw [h2, h2]
  have := mul_le_mul_of_nonneg_left hF hz
  unfold blochComb
  linarith

end Guessing

end NLQC.Core.Broadcast
