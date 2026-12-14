module

public import NLQC.Core.Protocols.EntanglementGeneration
public import NLQC.Core.Protocols.IdleRegister
public import NLQC.Math.PsdFunctions

@[expose] public section

/-!
# Uniform decoupling: one environment state for an almost-unitary channel

If the channel of an isometry `V : Q → O ⊗ E` is within diamond error `δ < 1` (half norm) of
`Ad_U` for an isometry `U`, then there is a **single, input-independent** unit vector `Θ ∈ E`
with `(V - U ⊗ Θ)† (V - U ⊗ Θ) ≤ 2δ` (`exists_uniform_env`), so for every finite reference `R`
and every `ψ ∈ Q ⊗ R`, `‖((V - U ⊗ Θ) ⊗ 1) ψ‖² ≤ 2δ ‖ψ‖²` (`exists_uniform_env_ref`). This is
the Kretschmann–Schlingemann–Werner continuity of the Stinespring dilation for a unitary
target, with the dimension-free constant (`‖V - U ⊗ Θ‖ ≤ √(full-norm error)`).

Proof (no minimax theorem needed): the environment overlap `w(ρ)_e = Tr(U† V_e ρ)` is linear in
the density matrix `ρ`; by the diamond bound on purifications, `‖w(ρ)‖² ≥ 1 - δ`
(`one_sub_diamondError_le_envOverlap`). The norm `‖w(ρ)‖` attains its minimum at some `ρ₀`
(compactness of unit purifications, `exists_envOverlap_min`), and the first-order condition
on the segment `(1 - t) ρ₀ + t ρ` gives `‖w₀‖² ≤ Re ⟨w₀, w(ρ)⟩` for every `ρ`. With
`Θ = w₀ / ‖w₀‖`, `Re Tr((U ⊗ Θ)† V ρ) ≥ ‖w₀‖ Tr ρ ≥ (1 - δ) Tr ρ`.
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math
open scoped Kronecker ComplexOrder

section UniformDecoupling

variable {Q O E : Type} [Fintype Q] [Fintype O] [Fintype E] [DecidableEq Q] [DecidableEq O]
  [DecidableEq E]

/-- **The environment overlap** `w(ρ)_e = Tr(U† V_e ρ)`, `V_e = (1 ⊗ ⟨e|) V`. -/
def envOverlap (V : Matrix (O × E) Q ℂ) (U : Matrix O Q ℂ) (ρ : Matrix Q Q ℂ) : E → ℂ :=
  fun e => ∑ o, ∑ q, ∑ q', star (U o q) * V (o, e) q' * ρ q' q

/-- The isometry `|q⟩ ↦ U|q⟩ ⊗ |Θ⟩` with a fixed environment state `Θ`. -/
def envProd (U : Matrix O Q ℂ) (Θ : E → ℂ) : Matrix (O × E) Q ℂ :=
  Matrix.of fun p q => U p.1 q * Θ p.2

/-- The reduced state `Tr_R |ψ⟩⟨ψ|` of `ψ ∈ Q ⊗ R`. -/
def redState {R : Type} [Fintype R] (ψ : Q × R → ℂ) : Matrix Q Q ℂ :=
  Matrix.of fun q q' => ∑ r, ψ (q, r) * star (ψ (q', r))

omit [DecidableEq E] in
/-- **Fidelity of the environment overlap.** For every unit `ψ ∈ Q ⊗ R` (any finite reference),
`1 - δ ≤ Σ_e |w(Tr_R ψψ†)_e|²` with `δ = diamondError (channelOf V) (Ad_U)`. -/
theorem one_sub_diamondError_le_envOverlap {V : Matrix (O × E) Q ℂ} {U : Matrix O Q ℂ}
    (hV : IsIsometry V) (hU : IsIsometry U) {R : Type} [Fintype R] [DecidableEq R]
    {ψ : Q × R → ℂ} (hψ : IsUnitVector ψ) :
    1 - diamondError (channelOf V) (adConj U) ≤
      ∑ e, ‖envOverlap V U (redState ψ) e‖ ^ 2 := by
  have hψ1 := star_dotProduct_self_of_isUnitVector hψ
  set Φ := amplify (channelOf V) R
  have hΦ : Φ = channelOf (amplifyStinespring V R) := by
    ext X : 1
    exact amplify_channelOf V X
  have hUR : adConj (U ⊗ₖ (1 : Matrix R R ℂ)) = amplify (adConj U) R := by
    ext X : 1
    exact (ClassicalCommunication.amplify_adConj U X).symm
  have htr : (Φ (vecMulVec ψ (star ψ))).trace = 1 := by
    rw [hΦ, trace_channelOf_of_isIsometry hV.amplifyStinespring, trace_vecMulVec,
      dotProduct_comm, hψ1]
  have h := one_sub_diamondError_le_re_overlap (hU.kronecker isIsometry_one) hψ htr
  have hd : diamondError Φ (adConj (U ⊗ₖ (1 : Matrix R R ℂ))) ≤
      diamondError (channelOf V) (adConj U) := by
    rw [hUR]
    exact diamondError_amplify_le _ _
  refine le_trans (by linarith) (h.trans (le_of_eq ?_))
  rw [hΦ, channelOf_vecMulVec_self, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [trace_vecMulVec_mul_vecMulVec_self, Complex.ofReal_re]
  congr 2
  simp only [dotProduct, mulVec, Pi.star_apply, kroneckerMap_apply, amplifyStinespring,
    Matrix.submatrix_apply, stinespringAncillaRegroup, envOverlap, redState, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, star_sum, star_mul', id, Equiv.coe_fn_mk]
  simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun r _ => ?_
  ring

omit [Fintype E] [DecidableEq Q] [DecidableEq O] [DecidableEq E] in
theorem envOverlap_add (V : Matrix (O × E) Q ℂ) (U : Matrix O Q ℂ) (ρ σ : Matrix Q Q ℂ) :
    envOverlap V U (ρ + σ) = envOverlap V U ρ + envOverlap V U σ := by
  ext e
  simp only [envOverlap, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]

omit [Fintype E] [DecidableEq Q] [DecidableEq O] [DecidableEq E] in
theorem envOverlap_smul (V : Matrix (O × E) Q ℂ) (U : Matrix O Q ℂ) (c : ℂ)
    (ρ : Matrix Q Q ℂ) : envOverlap V U (c • ρ) = c • envOverlap V U ρ := by
  ext e
  simp only [envOverlap, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype Q] [DecidableEq Q] in
/-- `Tr_R ψψ†` is positive with trace `‖ψ‖²`. -/
theorem redState_posSemidef {R : Type} [Fintype R] (ψ : Q × R → ℂ) :
    (redState ψ).PosSemidef := by
  have e : redState ψ = (Matrix.of fun q r => ψ (q, r)) * (Matrix.of fun q r => ψ (q, r))ᴴ := by
    ext q q'
    simp [redState, Matrix.mul_apply]
  rw [e]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq Q] in
theorem trace_redState {R : Type} [Fintype R] (ψ : Q × R → ℂ) :
    trace (redState ψ) = ∑ p, ψ p * star (ψ p) := by
  simp [redState, trace, Fintype.sum_prod_type]

/-- **Purification** of a density matrix on `Q ⊗ Q`: `ψ(q, r) = (√ρ)_{q r}`. -/
theorem exists_purification {ρ : Matrix Q Q ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    ∃ ψ : Q × Q → ℂ, IsUnitVector ψ ∧ redState ψ = ρ := by
  set M := msqrt ρ
  have hMH : Mᴴ = M := (msqrt_psd (σ := ρ)).1
  have hMM : M * M = ρ := msqrt_mul_self hρ
  have hred : redState (fun p : Q × Q => M p.1 p.2) = ρ := by
    have e : redState (fun p : Q × Q => M p.1 p.2) = M * Mᴴ := by
      ext q q'
      simp [redState, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [e, hMH, hMM]
  refine ⟨fun p => M p.1 p.2, ?_, hred⟩
  rw [isUnitVector_iff_sum, ← trace_redState, hred, hρ1]

theorem nonneg_of_forall_two_mul_add {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra ha'
  have ha := not_le.mp ha'
  set t := min 1 (-a / (b + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ -a / (b + 1) := min_le_right _ _
  have htb : t * b ≤ -a := by
    have : t * (b + 1) ≤ -a := by rwa [le_div_iff₀ (by linarith)] at ht2
    nlinarith
  have := h t ht0 ht1
  nlinarith

theorem norm_add_mul_sq (x y : ℂ) (t : ℝ) :
    ‖x + (t : ℂ) * y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * (star x * y).re + t ^ 2 * ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq O] [DecidableEq E] in
/-- **The minimal environment overlap.** There is a density matrix `ρ₀` such that
`w₀ = w(ρ₀)` satisfies `‖w₀‖² ≤ Re ⟨w₀, w(ρ)⟩` for every density matrix `ρ` (the
nearest point to `0` of the compact convex set `{w(ρ)}`). -/
theorem exists_envOverlap_min [Nonempty Q] (V : Matrix (O × E) Q ℂ) (U : Matrix O Q ℂ) :
    ∃ ρ₀ : Matrix Q Q ℂ, ρ₀.PosSemidef ∧ trace ρ₀ = 1 ∧
      ∀ ρ : Matrix Q Q ℂ, ρ.PosSemidef → trace ρ = 1 →
        ∑ e, ‖envOverlap V U ρ₀ e‖ ^ 2 ≤
          (∑ e, star (envOverlap V U ρ₀ e) * envOverlap V U ρ e).re := by
  set T : Set (Q × Q → ℂ) := {ψ | IsUnitVector ψ}
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (continuous_finsetSum _ fun p _ =>
        Complex.continuous_normSq.comp (continuous_apply p)) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun ψ hψ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
      have h1 : Complex.normSq (ψ p) ≤ 1 := by
        have : Complex.normSq (ψ p) ≤ ∑ p, Complex.normSq (ψ p) :=
          Finset.single_le_sum (fun p _ => Complex.normSq_nonneg (ψ p)) (Finset.mem_univ p)
        have hψ' : ∑ p, Complex.normSq (ψ p) = 1 := hψ
        linarith
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg (ψ p)]
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hTn : T.Nonempty := ⟨(Pi.single (q₀, q₀) (1 : ℂ) : Q × Q → ℂ), by
    change ∑ p, Complex.normSq ((Pi.single (q₀, q₀) (1 : ℂ) : Q × Q → ℂ) p) = 1
    rw [Finset.sum_eq_single (q₀, q₀) (fun p _ hp => by simp [hp])
      (by simp)]
    simp⟩
  set F : (Q × Q → ℂ) → ℝ := fun ψ => ∑ e, ‖envOverlap V U (redState ψ) e‖ ^ 2
  have hF : Continuous F := by
    simp only [F, envOverlap, redState, Matrix.of_apply]
    fun_prop
  obtain ⟨ψ₀, hψ₀, hmin⟩ := hTc.exists_isMinOn hTn hF.continuousOn
  set ρ₀ := redState ψ₀
  have hρ₀1 : trace ρ₀ = 1 := by
    rw [trace_redState, sum_mul_star_eq_normSq, show (∑ p, Complex.normSq (ψ₀ p)) = 1 from hψ₀]
    simp
  refine ⟨ρ₀, redState_posSemidef ψ₀, hρ₀1, fun ρ hρ hρ1 => ?_⟩
  set w₀ := envOverlap V U ρ₀
  set w := envOverlap V U ρ
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ 2 * t * (∑ e, star (w₀ e) * (w e - w₀ e)).re + t ^ 2 * ∑ e, ‖w e - w₀ e‖ ^ 2 := by
    intro t ht0 ht1
    set ρt := ((1 - t : ℝ) : ℂ) • ρ₀ + (t : ℂ) • ρ
    have hρt : ρt.PosSemidef :=
      ((redState_posSemidef ψ₀).smul (Complex.zero_le_real.mpr (by linarith))).add
        (hρ.smul (Complex.zero_le_real.mpr ht0.le))
    have hρt1 : trace ρt = 1 := by
      rw [trace_add, trace_smul, trace_smul, hρ₀1, hρ1]; push_cast; ring
    obtain ⟨ψt, hψt, hred⟩ := exists_purification hρt hρt1
    have hle : F ψ₀ ≤ F ψt := hmin hψt
    have hw : ∀ e, envOverlap V U ρt e = w₀ e + (t : ℂ) * (w e - w₀ e) := by
      intro e
      simp only [ρt, envOverlap_add, envOverlap_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        w, w₀]
      push_cast; ring
    simp only [F, hred, hw, norm_add_mul_sq] at hle
    change ∑ e, ‖w₀ e‖ ^ 2 ≤ _ at hle
    have hsplit : ∑ x, (‖w₀ x‖ ^ 2 + 2 * t * (star (w₀ x) * (w x - w₀ x)).re +
        t ^ 2 * ‖w x - w₀ x‖ ^ 2) = ∑ x, ‖w₀ x‖ ^ 2 +
          (2 * t * ∑ x, (star (w₀ x) * (w x - w₀ x)).re + t ^ 2 * ∑ x, ‖w x - w₀ x‖ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      ring
    rw [Complex.re_sum]
    linarith
  have ha := nonneg_of_forall_two_mul_add (Finset.sum_nonneg fun e _ => sq_nonneg _) key
  have e1 : ∑ e, star (w₀ e) * (w e - w₀ e) =
      ∑ e, star (w₀ e) * w e - ∑ e, ((‖w₀ e‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, Complex.star_def, Complex.conj_mul']
    push_cast; ring
  rw [e1, Complex.sub_re, ← Complex.ofReal_sum, Complex.ofReal_re] at ha
  linarith

omit [DecidableEq Q] [DecidableEq O] [DecidableEq E] in
/-- The variational inequality for all positive `ρ`: `‖w₀‖² Re Tr ρ ≤ Re ⟨w₀, w(ρ)⟩`. -/
theorem envOverlap_min_posSemidef {V : Matrix (O × E) Q ℂ} {U : Matrix O Q ℂ}
    {ρ₀ : Matrix Q Q ℂ}
    (hmin : ∀ ρ : Matrix Q Q ℂ, ρ.PosSemidef → trace ρ = 1 →
      ∑ e, ‖envOverlap V U ρ₀ e‖ ^ 2 ≤ (∑ e, star (envOverlap V U ρ₀ e) * envOverlap V U ρ e).re)
    {ρ : Matrix Q Q ℂ} (hρ : ρ.PosSemidef) :
    (∑ e, ‖envOverlap V U ρ₀ e‖ ^ 2) * (trace ρ).re ≤
      (∑ e, star (envOverlap V U ρ₀ e) * envOverlap V U ρ e).re := by
  by_cases h0 : trace ρ = 0
  · have hz : ρ = 0 := hρ.trace_eq_zero_iff.mp h0
    have hw : envOverlap V U ρ = 0 := by
      ext e; simp [envOverlap, hz]
    simp [h0, hw]
  · have htr : trace ρ = ((trace ρ).re : ℂ) := by
      have := hρ.trace_nonneg
      exact (Complex.ext rfl (by
        rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp this).2.symm))
    set τ := (trace ρ).re
    have hτ : 0 < τ := by
      rcases (Complex.nonneg_iff.mp hρ.trace_nonneg).1.lt_or_eq with h | h
      · exact h
      · exact absurd (htr.trans (by rw [show τ = 0 from h.symm]; simp)) h0
    have hρ' : ((τ⁻¹ : ℝ) : ℂ) • ρ = ((τ⁻¹ : ℝ) : ℂ) • ρ := rfl
    have h1 := hmin (((τ⁻¹ : ℝ) : ℂ) • ρ)
      (hρ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hτ.le)))
      (by rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hτ.ne',
        Complex.ofReal_one])
    clear hρ'
    rw [envOverlap_smul] at h1
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ((τ⁻¹ : ℝ) : ℂ), ← Finset.mul_sum,
      Complex.re_ofReal_mul] at h1
    have := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul] at this
    linarith

omit [DecidableEq Q] [DecidableEq O] [DecidableEq E] in
theorem trace_envProd_conj_mul (V : Matrix (O × E) Q ℂ) (U : Matrix O Q ℂ) (Θ : E → ℂ)
    (ρ : Matrix Q Q ℂ) :
    trace ((envProd U Θ)ᴴ * V * ρ) = ∑ e, star (Θ e) * envOverlap V U ρ e := by
  simp only [trace, diag, Matrix.mul_apply, Matrix.conjTranspose_apply, envProd, Matrix.of_apply,
    envOverlap, star_mul', Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  have h4 : ∀ (f : Q → Q → O → E → ℂ),
      ∑ q, ∑ q', ∑ o, ∑ e, f q q' o e = ∑ e, ∑ o, ∑ q, ∑ q', f q q' o e := by
    intro f
    calc ∑ q, ∑ q', ∑ o, ∑ e, f q q' o e = ∑ q, ∑ q', ∑ e, ∑ o, f q q' o e :=
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => Finset.sum_comm
      _ = ∑ q, ∑ e, ∑ q', ∑ o, f q q' o e := Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ e, ∑ q, ∑ q', ∑ o, f q q' o e := Finset.sum_comm
      _ = ∑ e, ∑ q, ∑ o, ∑ q', f q q' o e :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ e, ∑ o, ∑ q, ∑ q', f q q' o e := Finset.sum_congr rfl fun e _ => Finset.sum_comm
  rw [h4]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun o _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

omit [DecidableEq E] in
/-- **Uniform decoupling (Stinespring continuity for a unitary target).** If the channel of an
isometry `V : Q → O ⊗ E` is within diamond error `δ < 1` of `Ad_U` (`U` an isometry), there is
one input-independent unit environment state `Θ` with `(V - U ⊗ Θ)† (V - U ⊗ Θ) ≤ 2δ` in the
form `Re Tr((V - U ⊗ Θ)† (V - U ⊗ Θ) ρ) ≤ 2δ Re Tr ρ` for all positive `ρ`; that is,
`‖V - U ⊗ Θ‖_op ≤ √(2δ)` (dimension free; half-norm `δ`, so `√(full-norm error)`). -/
theorem exists_uniform_env [Nonempty Q] {V : Matrix (O × E) Q ℂ} {U : Matrix O Q ℂ}
    (hV : IsIsometry V) (hU : IsIsometry U) (hδ : diamondError (channelOf V) (adConj U) < 1) :
    ∃ Θ : E → ℂ, star Θ ⬝ᵥ Θ = 1 ∧ ∀ ρ : Matrix Q Q ℂ, ρ.PosSemidef →
      (trace ((V - envProd U Θ)ᴴ * (V - envProd U Θ) * ρ)).re ≤
        2 * diamondError (channelOf V) (adConj U) * (trace ρ).re := by
  set δ := diamondError (channelOf V) (adConj U)
  have hδ0 : 0 ≤ δ := diamondError_nonneg _ _
  obtain ⟨ρ₀, hρ₀, hρ₀1, hmin⟩ := exists_envOverlap_min V U
  set w₀ := envOverlap V U ρ₀
  set N := ∑ e, ‖w₀ e‖ ^ 2
  have hN : 1 - δ ≤ N := by
    obtain ⟨ψ, hψ, hred⟩ := exists_purification hρ₀ hρ₀1
    have := one_sub_diamondError_le_envOverlap hV hU hψ
    rwa [hred] at this
  have hNpos : 0 < N := by linarith
  set sN := √N
  have hs : 0 < sN := Real.sqrt_pos.mpr hNpos
  have hsN : sN * sN = N := Real.mul_self_sqrt hNpos.le
  have hs1 : 1 - δ ≤ sN := by
    have h1 : √(1 - δ) ≤ sN := Real.sqrt_le_sqrt hN
    have h2 : 1 - δ ≤ √(1 - δ) := by
      have hx : 0 ≤ 1 - δ := by linarith
      have hx1 : 1 - δ ≤ 1 := by linarith
      have := Real.sqrt_le_sqrt hx1
      rw [Real.sqrt_one] at this
      calc 1 - δ = √(1 - δ) * √(1 - δ) := (Real.mul_self_sqrt hx).symm
        _ ≤ √(1 - δ) * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
        _ = √(1 - δ) := mul_one _
    linarith
  set Θ : E → ℂ := fun e => ((sN⁻¹ : ℝ) : ℂ) * w₀ e
  have hΘ : star Θ ⬝ᵥ Θ = 1 := by
    have e1 : star Θ ⬝ᵥ Θ = (((sN⁻¹) ^ 2 * N : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Θ, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    rw [e1, inv_pow, ← hsN, sq, inv_mul_cancel₀ (by positivity)]
    simp
  refine ⟨Θ, hΘ, fun ρ hρ => ?_⟩
  set P := envProd U Θ
  have hPP : Pᴴ * P = 1 := by
    ext q q'
    simp only [P, envProd, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_mul', Fintype.sum_prod_type]
    have h := congrFun (congrFun hU q) q'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    rw [← h]
    have hΘ' : ∑ e, star (Θ e) * Θ e = 1 := hΘ
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← mul_one (star (U o q) * U o q'), ← hΘ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hexp : (V - P)ᴴ * (V - P) * ρ = ρ + ρ - Vᴴ * P * ρ - Pᴴ * V * ρ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hV.conjTranspose_mul_self, hPP]
    simp only [Matrix.sub_mul, Matrix.one_mul]
    abel
  have hstar : (trace (Vᴴ * P * ρ)).re = (trace (Pᴴ * V * ρ)).re := by
    have : trace (Vᴴ * P * ρ) = star (trace (Pᴴ * V * ρ)) := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hρ.1.eq, ← Matrix.mul_assoc, trace_mul_comm]
      rw [Matrix.mul_assoc]
    rw [this, Complex.star_def, Complex.conj_re]
  have hcross : sN * (trace ρ).re ≤ (trace (Pᴴ * V * ρ)).re := by
    rw [trace_envProd_conj_mul]
    have hv := envOverlap_min_posSemidef hmin hρ
    have e2 : (∑ e, star (Θ e) * envOverlap V U ρ e).re =
        sN⁻¹ * (∑ e, star (w₀ e) * envOverlap V U ρ e).re := by
      simp only [Θ, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
        ← Finset.mul_sum, Complex.re_ofReal_mul]
    rw [e2]
    have htr0 : 0 ≤ (trace ρ).re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
    rw [le_inv_mul_iff₀ hs]
    calc sN * (sN * (trace ρ).re) = N * (trace ρ).re := by rw [← mul_assoc, hsN]
      _ ≤ _ := hv
  rw [hexp, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, hstar, trace_add,
    Complex.add_re]
  have htr0 : 0 ≤ (trace ρ).re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  nlinarith

omit [DecidableEq Q] in
theorem dotProduct_kronecker_one_mulVec {R : Type} [Fintype R] [DecidableEq R]
    (M : Matrix Q Q ℂ) (ψ : Q × R → ℂ) :
    star ψ ⬝ᵥ ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) = trace (M * redState ψ) := by
  simp only [dotProduct, mulVec, Pi.star_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Fintype.sum_prod_type, trace, diag, Matrix.mul_apply, redState,
    Matrix.of_apply, Finset.mul_sum, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun r _ => ?_
  ring

omit [DecidableEq E] in
/-- **Uniform decoupling with a reference.** With `Θ` from `exists_uniform_env`, for every
finite reference `R` and every `ψ ∈ Q ⊗ R`:
`‖((V - U ⊗ Θ) ⊗ 1) ψ‖² ≤ 2δ ‖ψ‖²`. -/
theorem exists_uniform_env_ref [Nonempty Q] {V : Matrix (O × E) Q ℂ} {U : Matrix O Q ℂ}
    (hV : IsIsometry V) (hU : IsIsometry U) (hδ : diamondError (channelOf V) (adConj U) < 1) :
    ∃ Θ : E → ℂ, star Θ ⬝ᵥ Θ = 1 ∧ ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : Q × R → ℂ),
      ∑ p, ‖(((V - envProd U Θ) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) p‖ ^ 2 ≤
        2 * diamondError (channelOf V) (adConj U) * ∑ p, ‖ψ p‖ ^ 2 := by
  obtain ⟨Θ, hΘ, h⟩ := exists_uniform_env hV hU hδ
  refine ⟨Θ, hΘ, fun R _ _ ψ => ?_⟩
  set K := V - envProd U Θ
  have hsq : ∀ {ι : Type} [Fintype ι] (x : ι → ℂ), ∑ p, ‖x p‖ ^ 2 = (star x ⬝ᵥ x).re := by
    intro ι _ x
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hKK : (K ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K ⊗ₖ (1 : Matrix R R ℂ)) =
      (Kᴴ * K) ⊗ₖ (1 : Matrix R R ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have h1 : star ((K ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) ⬝ᵥ ((K ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) =
      trace (Kᴴ * K * redState ψ) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hKK, dotProduct_kronecker_one_mulVec]
  have h2 : ∑ p, ‖ψ p‖ ^ 2 = (trace (redState ψ)).re := by
    rw [hsq, trace_redState, dotProduct_comm]
    simp [dotProduct]
  rw [hsq, h1, h2]
  exact h _ (redState_posSemidef ψ)

end UniformDecoupling

end NLQC.Core
