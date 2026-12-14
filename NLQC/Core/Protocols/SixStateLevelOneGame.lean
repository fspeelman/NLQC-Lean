module

public import NLQC.Core.Protocols.SixStateLevelOne
public import NLQC.Math.NaimarkDilation

@[expose] public section

/-!
# First-level certificates bound the lossy six-state game
-/

namespace NLQC.Core.SixStateLevelOne

open Matrix NLQC.Math NLQC NLQC.ClassicalCommunication NLQC.Core.ConstrainedGame
  NLQC.Core.LossMultiBasis NLQC.Core.DecoderScore NLQC.Core.LossBB84
open scoped ComplexOrder Kronecker

variable {HA HB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

/-- A projective measurement with answers `{0, 1, ⊥}`. -/
def IsProjPOVM {H : Type} [Fintype H] [DecidableEq H] (P : FinitePOVM H Answer) : Prop :=
  ∀ a a', P.effect a * P.effect a' = if a = a' then P.effect a else 0

/-! ### Moment-matrix identities for strategies -/

section Moment

variable (P : Fin 3 → FinitePOVM HA Answer) (Q : Fin 3 → FinitePOVM HB Answer)
  (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ)

/-- The moment matrix of the strategy `(ρ, P, Q)`. -/
noncomputable abbrev mm : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ :=
  momentMatrix (moeStrategy P Q ρ)

theorem mm_sum_left_a (j : Let1 × Fin 2) (x : Fin 3) (r : Fin 2) :
    ∑ a, mm P Q ρ (la x a, r) j = mm P Q ρ (none, r) j := by
  have hH : ∀ a, ((P x).effect a)ᴴ = (P x).effect a := fun a => ((P x).positive a).isHermitian.eq
  simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker, conjTranspose_one,
    hH, Matrix.one_mul]
  rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker, ← Finset.sum_mul, ← sum_kronecker,
    (P x).normalized, one_kronecker_one, Matrix.one_mul]

theorem mm_sum_left_b (j : Let1 × Fin 2) (y : Fin 3) (r : Fin 2) :
    ∑ b, mm P Q ρ (lb y b, r) j = mm P Q ρ (none, r) j := by
  have hH : ∀ b, ((Q y).effect b)ᴴ = (Q y).effect b := fun b => ((Q y).positive b).isHermitian.eq
  simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker, conjTranspose_one,
    hH, Matrix.one_mul]
  rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker, ← Finset.sum_mul, ← kronecker_sum,
    (Q y).normalized, one_kronecker_one, Matrix.one_mul]

theorem mm_proj_a' (x : Fin 3) (a : Answer) (r r' : Fin 2) :
    mm P Q ρ (la x a, r) (none, r') = mm P Q ρ (none, r) (la x a, r') := by
  simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker, conjTranspose_one,
    ((P x).positive a).isHermitian.eq, Matrix.one_mul, Matrix.mul_one]

theorem mm_proj_b' (y : Fin 3) (b : Answer) (r r' : Fin 2) :
    mm P Q ρ (lb y b, r) (none, r') = mm P Q ρ (none, r) (lb y b, r') := by
  simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker, conjTranspose_one,
    ((Q y).positive b).isHermitian.eq, Matrix.one_mul, Matrix.mul_one]

theorem mm_proj_b (y : Fin 3) (hQ : IsProjPOVM (Q y)) (b b' : Answer) (r r' : Fin 2) :
    mm P Q ρ (lb y b, r) (lb y b', r') = if b = b' then mm P Q ρ (none, r) (lb y b, r') else 0 := by
  simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker, conjTranspose_one,
    ((Q y).positive b).isHermitian.eq, ← mul_kronecker_mul, Matrix.one_mul, hQ b b']
  split_ifs with h
  · subst h
    rfl
  · simp

/-- `Σ_r M((x,⊥) r, (x,⊥) r)` is the probability of `(⊥, ⊥)` in basis `x`. -/
theorem sum_mm_bot (hρ : ρ.PosSemidef) (x : Fin 3) :
    ∑ r, mm P Q ρ (la x none, r) (lb x none, r) = ((lossBoth (P x) (Q x) ρ : ℝ) : ℂ) := by
  have hK : (bothOp (P x) (Q x)).PosSemidef :=
    (((P x).positive none).kronecker ((Q x).positive none)).kronecker PosSemidef.one
  have h0 := cg_zero_le_trace_mul hK hρ
  have e : ∑ r, mm P Q ρ (la x none, r) (lb x none, r) = trace (bothOp (P x) (Q x) * ρ) := by
    rw [bothOp, trace_kron_eq_sum_single]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker,
      conjTranspose_one, ((P x).positive none).isHermitian.eq, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [e, lossBoth, effectScore]
  exact Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp h0).2.symm)

/-- **The objective of a moment matrix is the mean Correct probability.** -/
theorem objective_mm :
    objective (mm P Q ρ) = (∑ x, corr (sixState x) (P x) (Q x) ρ) / 3 := by
  rw [objective]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [corr, effectScore, corrOp, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [trace_kron_eq_sum_single]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  congr 1
  simp only [mm, momentMatrix, letterOp, moeStrategy, conjTranspose_kronecker,
    conjTranspose_one, ((P x).positive (some v)).isHermitian.eq, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **Soundness of the first-level relaxation**: for projective measurements, the moment matrix
is admissible at `η = 1 - mean Pr[⊥, ⊥]`. -/
theorem admissible_mm (hP : ∀ x, IsProjPOVM (P x)) (hQ : ∀ x, IsProjPOVM (Q x))
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    Admissible (mm P Q ρ) (1 - (∑ x, lossBoth (P x) (Q x) ρ) / 3) where
  psd := momentMatrix_posSemidef _ hρ
  trace_one := (momentMatrix_trace _).trans hρ1
  sum_right_a i x r := momentMatrix_sum_alice _ i x r
  sum_left_a j x r := mm_sum_left_a P Q ρ j x r
  sum_right_b i y r := momentMatrix_sum_bob _ i y r
  sum_left_b j y r := mm_sum_left_b P Q ρ j y r
  proj_a x a a' r r' := momentMatrix_projective (moeStrategy P Q ρ) x (hP x) a a' r r'
  proj_a' x a r r' := mm_proj_a' P Q ρ x a r r'
  proj_b y b b' r r' := mm_proj_b P Q ρ y (hQ y) b b' r r'
  proj_b' y b r r' := mm_proj_b' P Q ρ y b r r'
  comm x a y b r r' := momentMatrix_alice_bob_comm _ x a y b r r'
  loss := by
    simp only [sum_mm_bot P Q ρ hρ]
    push_cast
    ring

end Moment

/-! ### Naimark dilation preserves the Correct and `(⊥, ⊥)` probabilities -/

section Naimark

variable {HA' HB' : Type} [Fintype HA'] [DecidableEq HA'] [Fintype HB'] [DecidableEq HB']

omit [DecidableEq HA] [DecidableEq HB] [DecidableEq HA'] [DecidableEq HB'] in
theorem effectScore_conj (K : Matrix ((HA' × HB') × Fin 2) ((HA' × HB') × Fin 2) ℂ)
    (U : Matrix ((HA' × HB') × Fin 2) ((HA × HB) × Fin 2) ℂ)
    (ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ) :
    effectScore K (U * ρ * Uᴴ) = effectScore (Uᴴ * K * U) ρ := by
  rw [effectScore, effectScore, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

omit [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB] [DecidableEq HA']
  [DecidableEq HB'] in
theorem kron_conj (V : Matrix HA' HA ℂ) (W : Matrix HB' HB ℂ) (X : Matrix HA' HA' ℂ)
    (Y : Matrix HB' HB' ℂ) (E : Matrix (Fin 2) (Fin 2) ℂ) :
    ((V ⊗ₖ W) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * ((X ⊗ₖ Y) ⊗ₖ E) *
        ((V ⊗ₖ W) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((Vᴴ * X * V) ⊗ₖ (Wᴴ * Y * W)) ⊗ₖ E := by
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

end Naimark

/-- **A checked certificate bounds every strategy** (arbitrary finite POVMs):
`Σ_x Pr_x[Correct] + λ Σ_x Pr_x[⊥, ⊥] ≤ κ`. -/
theorem Cert.sum_corr_add_lam_both_le (C : Cert) (hh : 0 < C.half) (hlam : 0 ≤ C.lam)
    (hC : C.Check) (hZ : C.Z.PosSemidef) (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∑ x, corr (sixState x) (P x) (Q x) ρ +
        (C.lam : ℝ) / C.den * ∑ x, lossBoth (P x) (Q x) ρ ≤ (C.kap : ℝ) / C.den := by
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
    rw [corr, corr, effectScore_conj, corrOp, corrOp, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [kron_conj]
    simp only [P', Q', hF3, hF3']
  have hboth : ∀ x, lossBoth (P' x) (Q' x) ρ' = lossBoth (P x) (Q x) ρ := by
    intro x
    rw [lossBoth, lossBoth, effectScore_conj, bothOp, bothOp, kron_conj]
    simp only [P', Q', hF3, hF3']
  have hadm := admissible_mm P' Q' ρ' (fun x => hF2 x) (fun x => hF2' x) hρ' hρ1'
  have h := C.objective_le hh hlam hC hZ hadm
  rw [objective_mm] at h
  simp only [hcorr, hboth] at h
  have hden : (0 : ℝ) < C.den := by
    simp only [Cert.den]
    exact_mod_cast (by omega : 0 < 2 * C.half)
  have e : (C.lam : ℝ) / C.den * (1 - (1 - (∑ x, lossBoth (P x) (Q x) ρ) / 3)) =
      (C.lam : ℝ) / C.den * (∑ x, lossBoth (P x) (Q x) ρ) / 3 := by ring
  rw [e] at h
  linarith

/-- **The game value** at response rate at most `η`: `value ≤ κ/3 - λ (1 - η)`. -/
theorem Cert.value_le_of_respAtMost (C : Cert) (hh : 0 < C.half) (hlam : 0 ≤ C.lam)
    (hC : C.Check) (hZ : C.Z.PosSemidef) (P : Fin 3 → FinitePOVM HA Answer)
    (Q : Fin 3 → FinitePOVM HB Answer) {ρ : Matrix ((HA × HB) × Fin 2) ((HA × HB) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {η : ℝ}
    (hresp : RespAtMost (lossyMoEGame sixState) (moeStrategy P Q ρ) none none η) :
    value (lossyMoEGame sixState) (moeStrategy P Q ρ) ≤
      (C.kap : ℝ) / C.den / 3 - (C.lam : ℝ) / C.den * (1 - η) := by
  have h := C.sum_corr_add_lam_both_le hh hlam hC hZ P Q hρ hρ1
  rw [RespAtMost, lossProb_moeStrategy] at hresp
  rw [value_moeStrategy]
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hresp ⊢
  have hl : 0 ≤ (C.lam : ℝ) / C.den := div_nonneg (by exact_mod_cast hlam) (by positivity)
  have := mul_le_mul_of_nonneg_left hresp hl
  linarith

end NLQC.Core.SixStateLevelOne
