module

public import NLQC.Core.Games.BroadcastReductions
public import NLQC.Core.Unitaries.MagicBasis
public import NLQC.Core.Localization.RankOneLocalization

@[expose] public section

/-!
# Explicit LOSQC strategies for the paper's QPV ensembles
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast
open scoped ComplexOrder Real

/-! ### Helpers -/

theorem re_trace_fnPOVM_pureState {Z K : Type} [Fintype Z] [DecidableEq Z] [Fintype K]
    [DecidableEq K] (f : Z → K) (k : K) (b : Z → ℂ) :
    (trace ((fnPOVM f).effect k * pureState b)).re = ∑ z, if f z = k then ‖b z‖ ^ 2 else 0 := by
  simp only [fnPOVM, diagPOVM, trace, diag, diagonal_mul, pureState_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [Complex.ofReal_one, one_mul, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · simp

theorem norm_invSqrtTwo_sq : ‖invSqrtTwo‖ ^ 2 = 1 / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h : invSqrtTwo = ((√2 : ℝ)⁻¹ : ℝ) := by simp [invSqrtTwo]
  rw [h, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, ← sq, inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Real vectors -/

section Real

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y]

/-- A real vector as a complex one. -/
def rvec (v : ι → ℝ) : ι → ℂ := fun i => (v i : ℂ)

omit [Fintype ι] [DecidableEq ι] in
theorem norm_rvec_sq (v : ι → ℝ) (i : ι) : ‖rvec v i‖ ^ 2 = v i ^ 2 := by
  rw [rvec, Complex.norm_real, Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
theorem star_rvec_dot (v : ι → ℝ) : star (rvec v) ⬝ᵥ rvec v = ((∑ i, v i ^ 2 : ℝ) : ℂ) := by
  simp [rvec, dotProduct, sq]

omit [DecidableEq ι] in
theorem re_trace_pureState_rvec (v u : ι → ℝ) :
    (trace (pureState (rvec v) * pureState (rvec u))).re = (∑ i, v i * u i) ^ 2 := by
  rw [trace_mul_pureState_eq, pureState_mulVec, dotProduct_smul]
  have h1 : star (rvec v) ⬝ᵥ rvec u = ((∑ i, v i * u i : ℝ) : ℂ) := by
    simp [rvec, dotProduct]
  have h2 : star (rvec u) ⬝ᵥ rvec v = ((∑ i, v i * u i : ℝ) : ℂ) := by
    simp [rvec, dotProduct, mul_comm]
  rw [h1, h2, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- The projective measurement in a real orthonormal basis `{v_y}`. -/
noncomputable def realPOVM (v : Y → ι → ℝ)
    (h : ∀ i j, ∑ y, v y i * v y j = if i = j then 1 else 0) : FinitePOVM ι Y where
  effect y := pureState (rvec (v y))
  positive _ := posSemidef_vecMulVec_self_star _
  normalized := by
    ext i j
    simp only [Matrix.sum_apply, pureState_apply, rvec, Matrix.one_apply]
    have := h i j
    split_ifs at this ⊢ <;>
      simpa [← Complex.ofReal_mul, ← Complex.ofReal_sum] using congrArg (fun r : ℝ => (r : ℂ)) this

end Real

/-! ### The overlapping BB84 ensemble -/

/-- Alice's classical labels in `S_OBB`: `ψ₁, …, ψ₇` have `|0⟩, |0⟩, |1⟩, |1⟩, |0⟩, |2⟩, |2⟩`. -/
def obbCls : Fin 7 → Fin 3 := ![0, 0, 1, 1, 0, 2, 2]

/-- Bob's states in `S_OBB`: `|1⟩, |2⟩, |1+2⟩, |1-2⟩, |0⟩, |0+1⟩, |0-1⟩`. -/
noncomputable def obbBob : Fin 7 → Fin 3 → ℂ :=
  ![![0, 1, 0], ![0, 0, 1], invSqrtTwo • ![0, 1, 1], invSqrtTwo • ![0, 1, -1], ![1, 0, 0],
    invSqrtTwo • ![1, 1, 0], invSqrtTwo • ![1, -1, 0]]

/-- The prior of `thm:Overlapping-BB84`: `1/4` for `ψ₁`, `1/8` for the others. -/
noncomputable def obbPrior : Fin 7 → ℝ := ![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8]

/-- The standard-basis decoder: after `(x, y)`, guess the state with Alice label `x` and Bob
outcome `y` (for `x = 1, 2` the guess is `ψ₃`, `ψ₆`). -/
def obbDec : Fin 3 → Fin 3 → Fin 7 := ![![4, 0, 1], ![2, 2, 2], ![5, 5, 5]]

theorem obbBob_unit (k : Fin 7) : star (obbBob k) ⬝ᵥ obbBob k = 1 := by
  have h2 := invSqrtTwo_sq
  fin_cases k <;> simp [obbBob, dotProduct, Fin.sum_univ_three, conj_invSqrtTwo] <;>
    linear_combination 2 * h2

theorem obb_score : ∑ k, obbPrior k *
    (quantumLOSQC (fnPOVM id) obbDec).prob (Pi.single (obbCls k) 1) (obbBob k) k = 3 / 4 := by
  have h2 := norm_invSqrtTwo_sq
  simp only [quantumLOSQC_prob, re_trace_fnPOVM_pureState, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp [obbPrior, obbCls, obbDec, obbBob, h2]
  norm_num

/-- **`thm:Overlapping-BB84` fails**: `Pr_LOSQC[S_OBB] ≥ 3/4`. -/
theorem obb_losqcValue_ge :
    3 / 4 ≤ losqcValue obbPrior (fun k => (Pi.single (obbCls k) 1 : Fin 3 → ℂ)) obbBob := by
  rw [← obb_score]
  refine le_losqcValue (fun k => ?_) (fun k => star_single_dot _) obbBob_unit _
  fin_cases k <;> norm_num [obbPrior]

/-- The bound `Pr_LOSQC[S_OBB] ≤ 0.603554` of `thm:Overlapping-BB84` is false. -/
theorem not_overlapping_BB84 :
    ¬ losqcValue obbPrior (fun k => (Pi.single (obbCls k) 1 : Fin 3 → ℂ)) obbBob ≤ 0.603554 :=
  fun h => by linarith [obb_losqcValue_ge]

/-! ### The quantum-quantum ensemble -/

/-- Unnormalized Alice states of `S_qq` (`eq:qq-states`): `|1⟩, |1⟩-|0⟩, |0⟩, |0⟩, |2⟩, |2⟩,
|1⟩+|2⟩`. -/
def qqAliceU : Fin 7 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![-1, 1, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 1], ![0, 0, 1], ![0, 1, 1]]

/-- Unnormalized Bob states of `S_qq`: `|1⟩, |2⟩, |0⟩±|1⟩, |1⟩±|2⟩, |0⟩`. -/
def qqBobU : Fin 7 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, -1, 0], ![0, 1, 1], ![0, 1, -1], ![1, 0, 0]]

/-- The normalizations `1` or `1/√2`. -/
noncomputable def qqAliceS : Fin 7 → ℝ := ![1, (√2)⁻¹, 1, 1, 1, 1, (√2)⁻¹]

noncomputable def qqBobS : Fin 7 → ℝ := ![1, 1, (√2)⁻¹, (√2)⁻¹, (√2)⁻¹, (√2)⁻¹, 1]

/-- Alice's states of `S_qq`. -/
noncomputable def qqAlice (k : Fin 7) : Fin 3 → ℂ := rvec fun i => qqAliceS k * qqAliceU k i

/-- Bob's states of `S_qq`. -/
noncomputable def qqBob (k : Fin 7) : Fin 3 → ℂ := rvec fun i => qqBobS k * qqBobU k i

/-- The prior of `thm:qq-qc-separation`: `1/4` for `ψ₁`, `1/8` for the others. -/
noncomputable def qqPrior : Fin 7 → ℝ := ![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8]

/-- Bob's rational orthonormal basis `(32, 8, -1)/33`, `(8, -31, 8)/33`, `(1, -8, -32)/33`. -/
noncomputable def qqBasis : Fin 3 → Fin 3 → ℝ :=
  ![![32 / 33, 8 / 33, -1 / 33], ![8 / 33, -31 / 33, 8 / 33], ![1 / 33, -8 / 33, -32 / 33]]

theorem qqBasis_complete (i j : Fin 3) :
    ∑ y, qqBasis y i * qqBasis y j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [qqBasis, Fin.sum_univ_three] <;> norm_num

/-- The decoder: Alice's standard-basis outcome `x`, Bob's outcome `y`. -/
def qqDec : Fin 3 → Fin 3 → Fin 7 := ![![2, 3, 1], ![6, 0, 1], ![6, 5, 4]]

theorem sqrt_two_inv_sq : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem qqAliceS_sq (k : Fin 7) : qqAliceS k ^ 2 = ![1, 1 / 2, 1, 1, 1, 1, 1 / 2] k := by
  fin_cases k <;> simp [qqAliceS]

theorem qqBobS_sq (k : Fin 7) : qqBobS k ^ 2 = ![1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1] k := by
  fin_cases k <;> simp [qqBobS]

theorem qqAlice_unit (k : Fin 7) : star (qqAlice k) ⬝ᵥ qqAlice k = 1 := by
  rw [qqAlice, star_rvec_dot]
  simp only [mul_pow, ← Finset.mul_sum, qqAliceS_sq]
  fin_cases k <;> norm_num [qqAliceU, Fin.sum_univ_three]

theorem qqBob_unit (k : Fin 7) : star (qqBob k) ⬝ᵥ qqBob k = 1 := by
  rw [qqBob, star_rvec_dot]
  simp only [mul_pow, ← Finset.mul_sum, qqBobS_sq]
  fin_cases k <;> norm_num [qqBobU, Fin.sum_univ_three]

theorem qq_score : ∑ k, qqPrior k *
    (quantumLOSQC (realPOVM qqBasis qqBasis_complete) qqDec).prob (qqAlice k) (qqBob k) k =
      7091 / 8712 := by
  simp only [quantumLOSQC_prob_general, realPOVM, qqAlice, qqBob, norm_rvec_sq,
    re_trace_pureState_rvec, mul_pow, qqAliceS_sq]
  have ht := sqrt_two_inv_sq
  simp [Fin.sum_univ_succ, qqPrior, qqAliceU, qqBobU, qqBasis, qqDec]
  simp only [qqBobS]
  simp
  linear_combination (6242 / 8712 : ℝ) * ht

/-- **The bound of `thm:qq-qc-separation` fails**: `Pr_LOSQC[S_qq] ≥ 7091/8712 > 0.8139`, so
`Pr_LOSQC[S_qq] ≤ 0.7805` is false. Alice measures in the standard basis and Bob in a rational
orthonormal basis. -/
theorem qq_losqcValue_ge : (7091 / 8712 : ℝ) ≤ losqcValue qqPrior qqAlice qqBob := by
  rw [← qq_score]
  refine le_losqcValue (fun k => ?_) qqAlice_unit qqBob_unit _
  fin_cases k <;> norm_num [qqPrior]

theorem not_qq_bound : ¬ losqcValue qqPrior qqAlice qqBob ≤ 0.7805 :=
  fun h => by linarith [qq_losqcValue_ge]

/-! ### The ensemble of `lem:qq-bound` -/

/-- Unnormalized Alice states of `S̃_qq` (`eq:alt-CS-qq`): `|1⟩, |1⟩-|2⟩, |0⟩, |0⟩, |0⟩+|1⟩,
|2⟩, |2⟩`. -/
def qqtAliceU : Fin 7 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 1, -1], ![1, 0, 0], ![1, 0, 0], ![1, 1, 0], ![0, 0, 1], ![0, 0, 1]]

/-- Unnormalized Bob states of `S̃_qq`: `|1⟩, |2⟩, |1⟩±|2⟩, |0⟩, |0⟩±|1⟩`. -/
def qqtBobU : Fin 7 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1], ![1, 0, 0], ![1, 1, 0], ![1, -1, 0]]

noncomputable def qqtAliceS : Fin 7 → ℝ := ![1, (√2)⁻¹, 1, 1, (√2)⁻¹, 1, 1]

noncomputable def qqtBobS : Fin 7 → ℝ := ![1, 1, (√2)⁻¹, (√2)⁻¹, 1, (√2)⁻¹, (√2)⁻¹]

noncomputable def qqtAlice (k : Fin 7) : Fin 3 → ℂ := rvec fun i => qqtAliceS k * qqtAliceU k i

noncomputable def qqtBob (k : Fin 7) : Fin 3 → ℂ := rvec fun i => qqtBobS k * qqtBobU k i

/-- The decoder for `S̃_qq` (the `S_qq` decoder after exchanging Alice's `|0⟩` and `|2⟩`). -/
def qqtDec : Fin 3 → Fin 3 → Fin 7 := ![![4, 3, 2], ![4, 0, 1], ![5, 6, 1]]

theorem qqtAliceS_sq (k : Fin 7) : qqtAliceS k ^ 2 = ![1, 1 / 2, 1, 1, 1 / 2, 1, 1] k := by
  fin_cases k <;> simp [qqtAliceS]

theorem qqtBobS_sq (k : Fin 7) : qqtBobS k ^ 2 = ![1, 1, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2] k := by
  fin_cases k <;> simp [qqtBobS]

theorem qqtAlice_unit (k : Fin 7) : star (qqtAlice k) ⬝ᵥ qqtAlice k = 1 := by
  rw [qqtAlice, star_rvec_dot]
  simp only [mul_pow, ← Finset.mul_sum, qqtAliceS_sq]
  fin_cases k <;> norm_num [qqtAliceU, Fin.sum_univ_three]

theorem qqtBob_unit (k : Fin 7) : star (qqtBob k) ⬝ᵥ qqtBob k = 1 := by
  rw [qqtBob, star_rvec_dot]
  simp only [mul_pow, ← Finset.mul_sum, qqtBobS_sq]
  fin_cases k <;> norm_num [qqtBobU, Fin.sum_univ_three]

theorem qqt_score : ∑ k, qqPrior k *
    (quantumLOSQC (realPOVM qqBasis qqBasis_complete) qqtDec).prob (qqtAlice k) (qqtBob k) k =
      7091 / 8712 := by
  simp only [quantumLOSQC_prob_general, realPOVM, qqtAlice, qqtBob, norm_rvec_sq,
    re_trace_pureState_rvec, mul_pow, qqtAliceS_sq]
  have ht := sqrt_two_inv_sq
  simp [Fin.sum_univ_succ, qqPrior, qqtAliceU, qqtBobU, qqBasis, qqtDec]
  simp only [qqtBobS]
  simp
  linear_combination (6242 / 8712 : ℝ) * ht

/-- **`lem:qq-bound` fails**: `Pr_LOSQC[S̃_qq] ≥ 7091/8712`, so `Pr_LOSQC[S̃_qq] ≤ 0.78033` is
false. -/
theorem not_qq_lemma_bound : ¬ losqcValue qqPrior qqtAlice qqtBob ≤ 0.78033 := by
  intro h
  have := le_losqcValue (p := qqPrior) (fun k => by fin_cases k <;> norm_num [qqPrior])
    qqtAlice_unit
    qqtBob_unit (quantumLOSQC (realPOVM qqBasis qqBasis_complete) qqtDec)
  rw [qqt_score] at this
  linarith

/-! ### `cos²(π/8)` -/

theorem cos_pi_div_eight_sq : Real.cos (π / 8) ^ 2 = (2 + √2) / 4 := by
  rw [Real.cos_sq, show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]; ring

theorem sin_pi_div_eight_sq : Real.sin (π / 8) ^ 2 = (2 - √2) / 4 := by
  rw [Real.sin_sq, cos_pi_div_eight_sq]; ring

theorem sin_mul_cos_pi_div_eight : Real.sin (π / 8) * Real.cos (π / 8) = √2 / 4 := by
  have := Real.sin_two_mul (π / 8)
  rw [show 2 * (π / 8) = π / 4 by ring, Real.sin_pi_div_four] at this
  linarith

/-! ### `S_cq`: classical-quantum states with success `cos²(π/8)` -/

/-- Alice's classical labels in `S_cq` (`eq:cq-states`): `|1⟩, |1⟩, |1⟩, |0⟩, |0⟩, |2⟩, |2⟩`. -/
def cqCls : Fin 7 → Fin 3 := ![1, 1, 1, 0, 0, 2, 2]

def cqBobU : Fin 7 → Fin 3 → ℝ :=
  ![![0, 1, 0], ![1, 0, 1], ![1, 0, -1], ![1, 1, 0], ![1, -1, 0], ![0, 1, 1], ![0, 1, -1]]

noncomputable def cqBobS : Fin 7 → ℝ :=
  ![1, (√2)⁻¹, (√2)⁻¹, (√2)⁻¹, (√2)⁻¹, (√2)⁻¹, (√2)⁻¹]

/-- Bob's states of `S_cq`: `|1⟩, |0±2⟩, |0±1⟩, |1±2⟩`. -/
noncomputable def cqBob (k : Fin 7) : Fin 3 → ℂ := rvec fun i => cqBobS k * cqBobU k i

/-- The four vectors `|φ_y⟩` of the proof of `thm:qq-qc-separation`, for `c = cos(π/8)`,
`s = sin(π/8)`. -/
noncomputable def cqPOVMVec (c s : ℝ) (y : Fin 4) (i : Fin 3) : ℝ :=
  (√2)⁻¹ * ![![s, c, s], ![s, c, -s], ![-c, s, -c], ![-c, s, c]] y i

theorem cqPOVMVec_complete {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (i j : Fin 3) :
    ∑ y, cqPOVMVec c s y i * cqPOVMVec c s y j = if i = j then 1 else 0 := by
  have ht := sqrt_two_inv_sq
  fin_cases i <;> fin_cases j <;> simp [cqPOVMVec, Fin.sum_univ_four] <;>
    ring_nf <;> rw [ht] <;> linarith

/-- The decoder of the proof, with its table corrected: `ψ₆` is guessed on Bob's outcomes `1, 4`
and `ψ₇` on `2, 3` (the source lists `{1, 2}` and `{3, 4}`). -/
def cqDec : Fin 3 → Fin 4 → Fin 7 := ![![3, 3, 4, 4], ![0, 0, 1, 2], ![5, 6, 6, 5]]

theorem cq_prob {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h2 : 2 * c * s = c ^ 2 - s ^ 2)
    (k : Fin 7) :
    (classicalLOSCC (realPOVM (cqPOVMVec c s) (cqPOVMVec_complete h)) cqDec).prob
      (Pi.single (cqCls k) 1) (cqBob k) k = c ^ 2 := by
  have ht := sqrt_two_inv_sq
  have h4 : (√2)⁻¹ ^ 4 = (1 / 4 : ℝ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, ht]; norm_num
  rw [classicalLOSCC_prob]
  simp only [realPOVM, cqBob, re_trace_pureState_rvec]
  fin_cases k <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, cqCls, cqDec, cqBobU, cqBobS,
    cqPOVMVec] <;> ring_nf <;> (try rw [h4]) <;> (try rw [ht]) <;> linarith

theorem cqBob_unit (k : Fin 7) : star (cqBob k) ⬝ᵥ cqBob k = 1 := by
  have ht := sqrt_two_inv_sq
  rw [cqBob, star_rvec_dot]
  fin_cases k <;> simp [cqBobU, cqBobS, Fin.sum_univ_three, mul_pow, ht] <;> norm_num

theorem cos_sin_pi_div_eight :
    Real.cos (π / 8) ^ 2 + Real.sin (π / 8) ^ 2 = 1 ∧
      2 * Real.cos (π / 8) * Real.sin (π / 8) =
        Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 := by
  refine ⟨Real.cos_sq_add_sin_sq _, ?_⟩
  rw [cos_pi_div_eight_sq, sin_pi_div_eight_sq, mul_assoc, mul_comm (Real.cos _),
    sin_mul_cos_pi_div_eight]
  ring

theorem quantumLOSQC_prob_eq_classical {Θ ιB Y K : Type} [Fintype Θ] [DecidableEq Θ]
    [Fintype ιB] [DecidableEq ιB] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
    (M : FinitePOVM ιB Y) (g : Θ → Y → K) (θ : Θ) (b : ιB → ℂ) (k : K) :
    (quantumLOSQC M g).prob (Pi.single θ 1) b k = (classicalLOSCC M g).prob (Pi.single θ 1) b k :=
  by rw [quantumLOSQC_prob, classicalLOSCC_prob]

/-- **`thm:qq-qc-separation`, the `S_cq` side**: for every prior, an LOSCC strategy identifies
each state of `S_cq` with probability `cos²(π/8) = (2 + √2)/4`, so
`Pr_LOSCC[S_cq] ≥ cos²(π/8)`. -/
theorem cq_losccValue_ge {p : Fin 7 → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    Real.cos (π / 8) ^ 2 ≤
      losccValue p (fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) cqBob := by
  obtain ⟨h, h2⟩ := cos_sin_pi_div_eight
  have := le_losccValue (a := fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) hp0
    (fun k => star_single_dot _) cqBob_unit
    (classicalLOSCC (realPOVM (cqPOVMVec _ _) (cqPOVMVec_complete h)) cqDec)
  simp only [cq_prob h h2, ← Finset.sum_mul, hp1, one_mul] at this
  exact this

/-- The same lower bound for `Pr_LOSQC[S_cq]`. -/
theorem cq_losqcValue_ge {p : Fin 7 → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    Real.cos (π / 8) ^ 2 ≤
      losqcValue p (fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) cqBob := by
  obtain ⟨h, h2⟩ := cos_sin_pi_div_eight
  have := le_losqcValue (a := fun k => (Pi.single (cqCls k) 1 : Fin 3 → ℂ)) hp0
    (fun k => star_single_dot _) cqBob_unit
    (quantumLOSQC (realPOVM (cqPOVMVec _ _) (cqPOVMVec_complete h)) cqDec)
  simp only [quantumLOSQC_prob_eq_classical, cq_prob h h2, ← Finset.sum_mul, hp1,
    one_mul] at this
  exact this

/-! ### BB84 with the Breidbart measurement -/

/-- Alice's labels for `{|0⟩|0⟩, |0⟩|1⟩, |1⟩|+⟩, |1⟩|-⟩}`. -/
def bbCls : Fin 4 → Fin 2 := ![0, 0, 1, 1]

def bbBobU : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

noncomputable def bbBobS : Fin 4 → ℝ := ![1, 1, (√2)⁻¹, (√2)⁻¹]

/-- Bob's BB84 states `|0⟩, |1⟩, |+⟩, |-⟩`. -/
noncomputable def bbBob (k : Fin 4) : Fin 2 → ℂ := rvec fun i => bbBobS k * bbBobU k i

/-- The Breidbart basis `(c, s)`, `(s, -c)`. -/
def breidbart (c s : ℝ) : Fin 2 → Fin 2 → ℝ := ![![c, s], ![s, -c]]

theorem breidbart_complete {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (i j : Fin 2) :
    ∑ y, breidbart c s y i * breidbart c s y j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [breidbart, Fin.sum_univ_two] <;> nlinarith [h]

def bbDec : Fin 2 → Fin 2 → Fin 4 := ![![0, 1], ![2, 3]]

theorem bb_prob {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (h2 : 2 * c * s = c ^ 2 - s ^ 2)
    (k : Fin 4) :
    (quantumLOSQC (realPOVM (breidbart c s) (breidbart_complete h)) bbDec).prob
      (Pi.single (bbCls k) 1) (bbBob k) k = c ^ 2 := by
  have ht := sqrt_two_inv_sq
  rw [quantumLOSQC_prob]
  simp only [realPOVM, bbBob, re_trace_pureState_rvec]
  fin_cases k <;> simp [Fin.sum_univ_two, bbCls, bbDec, bbBobU, bbBobS, breidbart] <;>
    ring_nf <;> rw [ht] <;> linarith

/-- **Tightness of `cor:LOSQC-BB84` at `θ = π/2`** (BB84): Alice measures her bit and Bob the
Breidbart basis; each of the four states is identified by both with probability
`cos²(π/8) = (2 + √2)/4`. -/
theorem bb84_breidbart (k : Fin 4) :
    (quantumLOSQC (realPOVM (breidbart _ _) (breidbart_complete cos_sin_pi_div_eight.1)) bbDec).prob
      (Pi.single (bbCls k) 1) (bbBob k) k = (2 + √2) / 4 := by
  rw [bb_prob cos_sin_pi_div_eight.1 cos_sin_pi_div_eight.2, cos_pi_div_eight_sq]

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
