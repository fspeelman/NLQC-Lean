module

public import NLQC.Core.CDQS.CDQSPolarization
public import NLQC.Math.RampCode

@[expose] public section

/-!
# CDQS amplification with linear overhead from robust ramp codes
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

namespace CDQS

variable {X Y : Type}

/-! ### The secret states of `bitPow` -/

section States

variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

theorem secretState_relabelSecret (C : CDQS X Y S) (e : S' ≃ S) (x : X) (y : Y) (s : S') :
    (C.relabelSecret e).secretState x y s = C.secretState x y (e s) := by
  rw [secretState_randPre]
  simp

theorem secretState_bitPow_zero (B : CDQS X Y (Fin 2)) (x : X) (y : Y)
    (c : Fin (0 + 1) → Fin 2) : (B.bitPow 0).secretState x y c = B.secretState x y (c 0) :=
  secretState_relabelSecret B _ x y c

theorem secretState_bitPow_succ (B : CDQS X Y (Fin 2)) (n : ℕ) (x : X) (y : Y)
    (c : Fin (n + 1 + 1) → Fin 2) :
    (B.bitPow (n + 1)).secretState x y c =
      reindexMap (parMsgEquiv B (B.bitPow n)).symm
        (B.secretState x y (c 0) ⊗ₖ (B.bitPow n).secretState x y (Fin.tail c)) := by
  change ((B.par (B.bitPow n)).relabelSecret _).secretState x y c = _
  rw [secretState_relabelSecret, ← secretState_par]
  rfl

end States

/-! ### The Walsh–Fourier bound -/

section Fourier

theorem traceNorm_secretState (C : CDQS X Y (Fin 2)) (x : X) (y : Y) (b : Fin 2) :
    traceNorm (C.secretState x y b) = 1 := by
  have h := C.density_secretState x y b
  rw [PosSemidef.traceNorm_eq_trace h.1, h.2, Complex.one_re]

/-- The decomposition `ρ(b) = μ + (-1)^b D`. -/
theorem secretState_eq_mean_add (C : CDQS X Y (Fin 2)) (x : X) (y : Y) (b : Fin 2) :
    C.secretState x y b = (1 / 2 : ℂ) • (C.secretState x y 0 + C.secretState x y 1) +
      (((if b = 1 then -1 else 1 : ℝ)) : ℂ) • ((1 / 2 : ℂ) •
        (C.secretState x y 0 - C.secretState x y 1)) := by
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, Complex.ofReal_one, one_smul]
    module
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul]
    module

theorem traceNorm_mean_le (C : CDQS X Y (Fin 2)) (x : X) (y : Y) :
    traceNorm ((1 / 2 : ℂ) • (C.secretState x y 0 + C.secretState x y 1)) ≤ 1 := by
  rw [traceNorm_smul]
  have := traceNorm_add_le (C.secretState x y 0) (C.secretState x y 1)
  rw [traceNorm_secretState, traceNorm_secretState] at this
  norm_num
  linarith

/-- Splitting a sum over `𝔽₂^{m+1}` along the first coordinate. -/
theorem sum_fin_succ_fun {m : ℕ} (F : (Fin (m + 1) → Fin 2) → ℝ) :
    ∑ u, F u = ∑ a : Fin 2, ∑ u' : Fin m → Fin 2, F (Fin.cons a u') := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  rfl

/-- `Σ_j w_j (A_j ⊗ B_j)` with `A_j = μ + χ_j D`. -/
theorem sum_smul_kronecker_split {J M N : Type} [Fintype J] [Fintype M] [Fintype N]
    (w χ : J → ℝ) (μ Δ : Matrix M M ℂ) (B : J → Matrix N N ℂ) :
    ∑ j, (w j : ℂ) • ((μ + (χ j : ℂ) • Δ) ⊗ₖ B j) =
      μ ⊗ₖ (∑ j, (w j : ℂ) • B j) + Δ ⊗ₖ (∑ j, ((w j * χ j : ℝ) : ℂ) • B j) := by
  ext ⟨i, i'⟩ ⟨k, k'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **The Walsh–Fourier bound for parallel one-bit instances** (quantum XOR lemma): for weights
`w_j` and share vectors `g_j`, `‖Σ_j w_j ρ_M(g_j)‖₁ ≤ Σ_u |Σ_j w_j χ_u(g_j)| t^{|u|}` whenever
`‖(ρ(0) - ρ(1))/2‖₁ ≤ t`. -/
theorem traceNorm_sum_bitPow_le (B : CDQS X Y (Fin 2)) (x : X) (y : Y) {t : ℝ}
    (ht : traceNorm ((1 / 2 : ℂ) • (B.secretState x y 0 - B.secretState x y 1)) ≤ t) :
    ∀ (n : ℕ) {J : Type} [Fintype J] (w : J → ℝ) (g : J → Fin (n + 1) → Fin 2),
      traceNorm (∑ j, (w j : ℂ) • (B.bitPow n).secretState x y (g j)) ≤
        ∑ u, |∑ j, w j * walshChar u (g j)| * weightPow t u := by
  set μ := (1 / 2 : ℂ) • (B.secretState x y 0 + B.secretState x y 1) with hμ
  set Δ := (1 / 2 : ℂ) • (B.secretState x y 0 - B.secretState x y 1) with hΔ
  have hμ1 : traceNorm μ ≤ 1 := traceNorm_mean_le B x y
  have ht0 : 0 ≤ t := (traceNorm_nonneg _).trans ht
  set χ : Fin 2 → ℝ := fun b => if b = 1 then -1 else 1 with hχ
  have hdec : ∀ b, B.secretState x y b = μ + (χ b : ℂ) • Δ := secretState_eq_mean_add B x y
  -- the right-hand side after splitting the first coordinate
  have hsplit : ∀ {m : ℕ} {J : Type} [Fintype J] (w : J → ℝ) (g : J → Fin (m + 1) → Fin 2),
      ∑ u, |∑ j, w j * walshChar u (g j)| * weightPow t u =
        ∑ u', |∑ j, w j * walshChar u' (Fin.tail (g j))| * weightPow t u' +
          t * ∑ u', |∑ j, (w j * χ (g j 0)) * walshChar u' (Fin.tail (g j))| * weightPow t u' := by
    intro m J _ w g
    have hg : ∀ j, g j = Fin.cons (g j 0) (Fin.tail (g j)) := fun j => (Fin.cons_self_tail _).symm
    rw [sum_fin_succ_fun, Fin.sum_univ_two, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [weightPow_cons, Fin.isValue, zero_ne_one, ↓reduceIte, one_mul]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg j, walshChar_cons]
      simp
    · refine Finset.sum_congr rfl fun u' _ => ?_
      simp only [weightPow_cons, Fin.isValue, ↓reduceIte]
      have e : ∑ j, w j * walshChar (Fin.cons 1 u' : Fin (m + 1) → Fin 2) (g j) =
          ∑ j, (w j * χ (g j 0)) * walshChar u' (Fin.tail (g j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hg j, walshChar_cons, Fin.cons_zero, Fin.tail_cons, hχ]
        simp only [Fin.isValue, true_and]
        ring
      rw [e]
      ring
  intro n
  induction n with
  | zero =>
    intro J _ w g
    show traceNorm (∑ j, (w j : ℂ) •
      (B.relabelSecret (Equiv.funUnique (Fin 1) (Fin 2))).secretState x y (g j)) ≤ _
    have hS : ∑ j, (w j : ℂ) •
        (B.relabelSecret (Equiv.funUnique (Fin 1) (Fin 2))).secretState x y (g j) =
        (((∑ j, w j : ℝ)) : ℂ) • μ + (∑ j, ((w j * χ (g j 0) : ℝ) : ℂ)) • Δ := by
      have hf : ∀ j, (Equiv.funUnique (Fin 1) (Fin 2)) (g j) = g j 0 := fun j => rfl
      simp only [secretState_relabelSecret, hf, hdec, smul_add, Finset.sum_add_distrib,
        Finset.sum_smul, smul_smul]
      push_cast
      rw [Finset.sum_smul]
    rw [hS, hsplit]
    have hu0 : ∀ (F : (Fin 0 → Fin 2) → ℝ), ∑ u', F u' = F Fin.elim0 := fun F => by
      rw [Fintype.sum_unique]; congr 1
    rw [hu0, hu0]
    simp only [walshChar, weightPow, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine (traceNorm_add_le _ _).trans ?_
    have n1 : ‖(((∑ j, w j : ℝ)) : ℂ)‖ = |∑ j, w j| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have n2 : ‖∑ j, ((w j * χ (g j 0) : ℝ) : ℂ)‖ = |∑ j, w j * χ (g j 0)| := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [traceNorm_smul (((∑ j, w j : ℝ)) : ℂ) μ,
      traceNorm_smul (∑ j, ((w j * χ (g j 0) : ℝ) : ℂ)) Δ, n1, n2]
    have h1 := mul_le_mul_of_nonneg_left hμ1 (abs_nonneg (∑ j, w j))
    have h2 := mul_le_mul_of_nonneg_left ht (abs_nonneg (∑ j, w j * χ (g j 0)))
    nlinarith
  | succ n ih =>
    intro J _ w g
    show traceNorm (∑ j, (w j : ℂ) • ((B.par (B.bitPow n)).relabelSecret
      (Fin.consEquiv fun _ => Fin 2).symm).secretState x y (g j)) ≤ _
    have hS : ∑ j, (w j : ℂ) • ((B.par (B.bitPow n)).relabelSecret
        (Fin.consEquiv fun _ => Fin 2).symm).secretState x y (g j) =
        reindexMap (parMsgEquiv B (B.bitPow n)).symm
          (μ ⊗ₖ (∑ j, (w j : ℂ) • (B.bitPow n).secretState x y (Fin.tail (g j))) +
            Δ ⊗ₖ (∑ j, ((w j * χ (g j 0) : ℝ) : ℂ) •
              (B.bitPow n).secretState x y (Fin.tail (g j)))) := by
      have hc : ∀ j, (Fin.consEquiv fun _ => Fin 2).symm (g j) = (g j 0, Fin.tail (g j)) :=
        fun j => rfl
      have e := sum_smul_kronecker_split w (fun j => χ (g j 0)) μ Δ
        (fun j => (B.bitPow n).secretState x y (Fin.tail (g j)))
      simp only at e
      simp only [secretState_relabelSecret, hc, secretState_par, ← map_smul, ← map_sum, hdec, e]
    rw [hS, reindexMap_apply, traceNorm_submatrix_equiv, hsplit]
    refine (traceNorm_add_le _ _).trans ?_
    have k1 := traceNorm_kronecker_le_mul μ
      (∑ j, (w j : ℂ) • (B.bitPow n).secretState x y (Fin.tail (g j)))
    have k2 := traceNorm_kronecker_le_mul Δ
      (∑ j, ((w j * χ (g j 0) : ℝ) : ℂ) • (B.bitPow n).secretState x y (Fin.tail (g j)))
    have i1 := ih w (fun j => Fin.tail (g j))
    have i2 := ih (fun j => w j * χ (g j 0)) (fun j => Fin.tail (g j))
    have n1 := traceNorm_nonneg
      (∑ j, (w j : ℂ) • (B.bitPow n).secretState x y (Fin.tail (g j)))
    have n2 := traceNorm_nonneg
      (∑ j, ((w j * χ (g j 0) : ℝ) : ℂ) • (B.bitPow n).secretState x y (Fin.tail (g j)))
    have m1 := mul_le_mul hμ1 i1 n1 zero_le_one
    have m2 := mul_le_mul ht i2 n2 ht0
    linarith

end Fourier

/-! ### The product decoder of `bitPow` -/

section Decoder

/-- **Product noise on the shares**: from a decoder `D` of one instance, a decoder of
`bitPow n` whose output distribution is the i.i.d. product of the one-instance channel
`p(t | b) = ⟨t| D(ρ_M(b)) |t⟩`. -/
theorem exists_bitPow_decoder (B : CDQS X Y (Fin 2)) (x : X) (y : Y)
    {D : Matrix (B.MA × B.MB) (B.MA × B.MB) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hD : IsChannel D) : ∀ n : ℕ, ∃ Dn : Matrix ((B.bitPow n).MA × (B.bitPow n).MB)
      ((B.bitPow n).MA × (B.bitPow n).MB) ℂ →ₗ[ℂ]
        Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ,
      IsChannel Dn ∧ ∀ c t, Dn ((B.bitPow n).secretState x y c) t t =
        ((∏ i, (D (B.secretState x y (c i)) (t i) (t i)).re : ℝ) : ℂ)
  | 0 => by
    refine ⟨(postMap (fun b : Fin 2 => (fun _ : Fin (0 + 1) => b))).comp D,
      (isChannel_postMap _).comp hD, fun c t => ?_⟩
    show postMap (fun b : Fin 2 => (fun _ : Fin (0 + 1) => b))
      (D ((B.relabelSecret (Equiv.funUnique (Fin 1) (Fin 2))).secretState x y c)) t t = _
    rw [secretState_relabelSecret, postMap_apply_self, Finset.sum_eq_single (t 0)]
    · have ht : (fun _ : Fin (0 + 1) => t 0) = t := funext fun i => by fin_cases i; rfl
      simp only [ht, ↓reduceIte]
      rw [show (Equiv.funUnique (Fin 1) (Fin 2)) c = c 0 from rfl, Fin.prod_univ_one,
        (decoded_diag B hD x y (c 0) (t 0)).2.2, Complex.ofReal_re]
    · intro b _ hb
      have hne : (fun _ : Fin (0 + 1) => b) ≠ t := fun h => hb (by rw [← h])
      simp only [hne, ↓reduceIte]
    · simp
  | n + 1 => by
    obtain ⟨Dn, hDn, hprod⟩ := exists_bitPow_decoder B x y hD n
    refine ⟨(postMap (fun q : Fin 2 × (Fin (n + 1) → Fin 2) =>
        (Fin.cons q.1 q.2 : Fin (n + 1 + 1) → Fin 2))).comp (parDec B (B.bitPow n) D Dn),
      (isChannel_postMap _).comp (isChannel_parDec B (B.bitPow n) hD hDn), fun c t => ?_⟩
    show postMap (fun q : Fin 2 × (Fin (n + 1) → Fin 2) =>
        (Fin.cons q.1 q.2 : Fin (n + 1 + 1) → Fin 2)) (parDec B (B.bitPow n) D Dn
        (((B.par (B.bitPow n)).relabelSecret (Fin.consEquiv fun _ => Fin 2).symm).secretState
          x y c)) t t = _
    rw [secretState_relabelSecret,
      show (Fin.consEquiv fun _ => Fin 2).symm c = (c 0, Fin.tail c) from rfl,
      parDec_secretState, postMap_apply_self, Finset.sum_eq_single (t 0, Fin.tail t)]
    · simp only [Fin.cons_self_tail, ↓reduceIte]
      rw [kroneckerMap_apply, hprod, (decoded_diag B hD x y (c 0) (t 0)).2.2,
        Fin.prod_univ_succ (fun i => (D (B.secretState x y (c i)) (t i) (t i)).re)]
      push_cast
      rfl
    · rintro ⟨a, u⟩ _ hq
      have hne : (Fin.cons a u : Fin (n + 1 + 1) → Fin 2) ≠ t := by
        intro h
        apply hq
        rw [← h]
        simp
      simp only [hne, ↓reduceIte]
    · simp

end Decoder

/-! ### Coded CDQS' -/

section Coded

variable {k n d : ℕ} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]

/-- **Correctness of a coded bit string**: robust reconstruction against the i.i.d. product
channel of one instance. -/
theorem CorrectC.rampCode {B : CDQS X Y (Fin 2)} {f : X → Y → Bool} {e₀ e η : ℝ}
    (hB : B.CorrectC f e₀) (he : e₀ ≤ e) {enc : (Fin k → Fin 2) → R → Fin (n + 1) → Fin 2}
    {dec : (Fin (n + 1) → Fin 2) → Fin k → Fin 2} (h : IsRobustRampCode enc dec d e η) :
    ((B.bitPow n).randPre enc).CorrectC f η := by
  intro x y hf
  obtain ⟨D, hD, hs⟩ := hB x y hf
  obtain ⟨Dn, hDn, hprod⟩ := exists_bitPow_decoder B x y hD n
  refine ⟨(postMap dec).comp Dn, (isChannel_postMap _).comp hDn, fun s => ?_⟩
  have key : ((postMap dec).comp Dn) (((B.bitPow n).randPre enc).secretState x y s) s s =
      (((Fintype.card R : ℝ)⁻¹ * ∑ r, ∑ t, if dec t = s then
        ∏ i, (D (B.secretState x y (enc s r i)) (t i) (t i)).re else 0 : ℝ) : ℂ) := by
    rw [LinearMap.comp_apply, secretState_randPre, map_smul, map_sum, postMap_apply_self]
    simp only [Matrix.smul_apply, Matrix.sum_apply, hprod, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    refine Eq.trans ?_ Finset.sum_comm.symm
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [key, Complex.ofReal_re]
  refine h.reconstruct (fun b t => (D (B.secretState x y b) t t).re)
    (fun b t => (decoded_diag B hD x y b t).1) (fun b => decoded_sum_fin2 B hD x y b)
    (fun b => ?_) s
  have := hs b
  linarith

/-- **Security of a coded bit string**: with `‖ρ_M(0) - ρ_M(1)‖₁ ≤ 4δ₀`, `2δ₀ ≤ t ≤ 1` and
`d`-privacy, the coded protocol is `2^{n+1} t^d`-secure. -/
theorem SecureC.rampCode {B : CDQS X Y (Fin 2)} {f : X → Y → Bool} {δ₀ t e η : ℝ}
    (hB : B.SecureC f δ₀) (ht : 2 * δ₀ ≤ t) (ht1 : t ≤ 1)
    {enc : (Fin k → Fin 2) → R → Fin (n + 1) → Fin 2}
    {dec : (Fin (n + 1) → Fin 2) → Fin k → Fin 2} (h : IsRobustRampCode enc dec d e η) :
    ((B.bitPow n).randPre enc).SecureC f (2 ^ (n + 1) * t ^ d) := by
  intro x y hf
  set P := (B.bitPow n).randPre enc
  set s₀ : Fin k → Fin 2 := fun _ => 0
  have hρ := P.density_secretState x y s₀
  refine ⟨P.secretState x y s₀, hρ.1, hρ.2, fun s => ?_⟩
  have hΔ : traceNorm ((1 / 2 : ℂ) • (B.secretState x y 0 - B.secretState x y 1)) ≤ t := by
    rw [traceNorm_smul]
    have := hB.traceNorm_sub_le hf
    norm_num
    linarith
  have ht0 : 0 ≤ t := (traceNorm_nonneg _).trans hΔ
  set c := (Fintype.card R : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcR : c * Fintype.card R = 1 := by
    rw [hc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  set w : Bool × R → ℝ := fun j => if j.1 then -c else c with hw
  set g : Bool × R → Fin (n + 1) → Fin 2 := fun j => if j.1 then enc s j.2 else enc s₀ j.2
    with hg
  have hdiff : P.secretState x y s₀ - P.secretState x y s =
      ∑ j, (w j : ℂ) • (B.bitPow n).secretState x y (g j) := by
    rw [secretState_randPre, secretState_randPre, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hw, hg, ↓reduceIte, Bool.false_eq_true, Finset.smul_sum, hc]
    push_cast
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  have hb := traceNorm_sum_bitPow_le B x y hΔ n w g
  -- each Walsh coefficient: zero below the privacy threshold, at most `2` in absolute value
  have hterm : ∀ u : Fin (n + 1) → Fin 2,
      |∑ j, w j * walshChar u (g j)| * weightPow t u ≤ 2 * t ^ d := by
    intro u
    have hsum : ∑ j, w j * walshChar u (g j) =
        c * (∑ r, walshChar u (enc s₀ r) - ∑ r, walshChar u (enc s r)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [hw, hg, ↓reduceIte, Bool.false_eq_true]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    by_cases hu : hammingWt u < d
    · rw [hsum, h.sum_walshChar_eq hu s₀ s, sub_self, mul_zero, abs_zero, zero_mul]
      positivity
    · have h2 : |∑ j, w j * walshChar u (g j)| ≤ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [abs_mul, abs_walshChar, mul_one]
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [hw, ↓reduceIte, Bool.false_eq_true, abs_neg, abs_of_nonneg hc0,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        nlinarith
      have hp : weightPow t u ≤ t ^ d := by
        rw [weightPow_eq_pow]
        exact pow_le_pow_of_le_one ht0 ht1 (not_lt.mp hu)
      exact mul_le_mul h2 hp (weightPow_nonneg ht0 u) (by norm_num)
  have hsumle : ∑ u : Fin (n + 1) → Fin 2, |∑ j, w j * walshChar u (g j)| * weightPow t u ≤
      2 ^ (n + 1) * (2 * t ^ d) := by
    refine (Finset.sum_le_sum fun u _ => hterm u).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  unfold traceDist
  rw [hdiff]
  linarith

end Coded

/-! ### Linear-overhead amplification -/

section Linear

/-- The polarization depth `J` reaches crossover `2^{-E}` and `2 · 2^{-2^J} ≤ 2^{-2q}`. -/
theorem polarDepth_bounds (q E : ℕ) :
    ((1 : ℝ) / 2) ^ 2 ^ (2 * q + E + 1) ≤ (1 / 2) ^ E ∧
      2 * ((1 : ℝ) / 2) ^ 2 ^ (2 * q + E + 1) ≤ (1 / 2) ^ (2 * q) := by
  have hJ : 2 * q + E + 1 < 2 ^ (2 * q + E + 1) := Nat.lt_two_pow_self
  constructor
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · have h : ((1 : ℝ) / 2) ^ 2 ^ (2 * q + E + 1) ≤ (1 / 2) ^ (2 * q + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ ((1 : ℝ) / 2) (2 * q)] at h
    linarith

/-- **CDQS amplification with linear overhead from robust ramp codes**: from a qubit protocol
with CDQS' errors `0.09` and constant-rate robust ramp codes (`HasRobustRampCodes c q E`), for
every `k ≥ 1` a `k`-qubit CDQS with errors `2^{-k}` built from `6^{3+J} m` instances,
`m ≤ 2ck`, `J = 2q + E + 1`. -/
theorem exists_amplified_of_rampCodes {C : CDQS X Y (Fin 2)} {f : X → Y → Bool}
    (hc : C.CorrectC f (9 / 100)) (hs : C.SecureC f (9 / 100)) {c q E : ℕ}
    (hcodes : HasRobustRampCodes c q E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C' : CDQS X Y (Fin k → Fin 2)) (m : ℕ), m ≤ c * (2 * k) ∧
      C'.Correct f ((1 / 2) ^ k) ∧ C'.Secure f ((1 / 2) ^ k) ∧
      resCard C' = resCard C ^ (6 ^ (3 + (2 * q + E + 1)) * m) ∧
      msgCard C' = 2 ^ k * msgCard C ^ (6 ^ (3 + (2 * q + E + 1)) * m) := by
  set J := 2 * q + E + 1 with hJ
  set B := (C.polarIter 3).polarIter J
  obtain ⟨hcB, hsB⟩ := polarBit_correct_secure hc hs J
  obtain ⟨hJE, hJq⟩ := polarDepth_bounds q E
  obtain ⟨n, d, R, _, _, _, enc, dec, hkn, hnc, hnq, hcode⟩ := hcodes (2 * k) (by omega)
  set P := (B.bitPow n).randPre enc
  set t : ℝ := (1 / 2) ^ (2 * q)
  have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hcP : P.CorrectC f ((1 / 2) ^ (2 * k)) := hcB.rampCode hJE hcode
  have hsP : P.SecureC f (2 ^ (n + 1) * t ^ d) := hsB.rampCode hJq ht1 hcode
  -- the security error is at most `2^{-(n+1)} ≤ 2^{-2k}`
  have hsec : 2 ^ (n + 1) * t ^ d ≤ ((1 : ℝ) / 2) ^ (2 * k) := by
    have h1 : t ^ d ≤ ((1 : ℝ) / 2) ^ (2 * (n + 1)) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have h2 : (2 : ℝ) ^ (n + 1) * ((1 : ℝ) / 2) ^ (2 * (n + 1)) = (1 / 2) ^ (n + 1) := by
      have h22 : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [two_mul, pow_add ((1 : ℝ) / 2), ← mul_assoc, h22, one_mul]
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ (1 / 2) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
    calc 2 ^ (n + 1) * t ^ d ≤ 2 ^ (n + 1) * ((1 : ℝ) / 2) ^ (2 * (n + 1)) := by gcongr
      _ ≤ _ := by rw [h2]; exact h3
  have hkk : ((1 : ℝ) / 2) ^ (2 * k) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hcard : Fintype.card (ZMod (2 ^ k) × ZMod (2 ^ k)) = Fintype.card (Fin (2 * k) → Fin 2) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_add, two_mul]
  have hcardQ : Fintype.card (ZMod (2 ^ k)) = Fintype.card (Fin k → Fin 2) := by
    simp [ZMod.card]
  set P' := P.relabelSecret (Fintype.equivOfCardEq hcard)
  set Eb := (clockShiftBasis (2 ^ k)).reindex (Fintype.equivOfCardEq hcardQ)
  refine ⟨otp P' Eb, n + 1, hnc, (otp_correct P' Eb (hcP.relabelSecret _)).mono' hkk,
    (otp_secure P' Eb ((hsP.relabelSecret _).mono hsec)).mono' hkk, ?_, ?_⟩
  · change resCard (B.bitPow n) = _
    rw [resCard_bitPow, resCard_polarIter, resCard_polarIter, ← pow_mul, ← pow_mul]
    ring
  · have : msgCard (otp P' Eb) = Fintype.card (Fin k → Fin 2) * msgCard (B.bitPow n) := by
      simp only [msgCard, Fintype.card_prod]
      ring
    rw [this, msgCard_bitPow, msgCard_polarIter, msgCard_polarIter, ← pow_mul, ← pow_mul]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    ring

end Linear

end CDQS

end NLQC.Core
