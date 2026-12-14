module

public import NLQC.Papers.CleveMay.CleveMayGates

@[expose] public section

/-!
# Cleve–May for the Cartan family
-/

namespace NLQC.Entropy.CleveMay

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core
open scoped Kronecker ComplexOrder

/-! ## Entropy of a qubit -/

/-- `Σ λᵢ² = Tr(ρ²)` for a Hermitian matrix. -/
theorem sum_eigenvalues_sq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((∑ k, hA.eigenvalues k ^ 2 : ℝ) : ℂ) = (A * A).trace := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : A = U * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  conv_rhs => rw [hspec]
  have : U * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ *
      (U * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Uᴴ) =
      U * (diagonal (fun k => (hA.eigenvalues k : ℂ)) * diagonal (fun k => (hA.eigenvalues k : ℂ)))
        * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, diagonal_mul_diagonal,
    trace_diagonal]
  push_cast
  simp [sq]

/-- **Entropy of a qubit**: `S(ρ) = h((1 + r)/2)` with the Bloch length
`r = √((ρ₀₀ − ρ₁₁)² + 4|ρ₀₁|²)`. -/
theorem vonNeumannEntropy_qubit {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : IsDensity ρ) :
    vonNeumannEntropy ρ = binEnt ((1 + Real.sqrt (((ρ 0 0).re - (ρ 1 1).re) ^ 2 +
      4 * Complex.normSq (ρ 0 1))) / 2) := by
  have hH := h.psd.isHermitian
  set l := hH.eigenvalues
  have hsum : l 0 + l 1 = 1 := by
    have := h.sum_eigenvalues
    rwa [Fin.sum_univ_two] at this
  have hsq : l 0 ^ 2 + l 1 ^ 2 = (ρ 0 0).re ^ 2 + (ρ 1 1).re ^ 2 + 2 * Complex.normSq (ρ 0 1) := by
    have h1 := congrArg Complex.re (sum_eigenvalues_sq hH)
    have h10 : ρ 1 0 = star (ρ 0 1) := by
      have := congrFun (congrFun hH.eq 1) 0
      simpa [conjTranspose_apply] using this.symm
    have hd0 : (ρ 0 0).im = 0 := by
      have := congrFun (congrFun hH.eq 0) 0
      simp [conjTranspose_apply, Complex.ext_iff] at this
      linarith
    have hd1 : (ρ 1 1).im = 0 := by
      have := congrFun (congrFun hH.eq 1) 1
      simp [conjTranspose_apply, Complex.ext_iff] at this
      linarith
    simp only [Fin.sum_univ_two, Complex.ofReal_re, trace, diag, Matrix.mul_apply] at h1
    rw [h1, h10]
    simp [Complex.normSq_apply, hd0, hd1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have htr : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re h.trace_eq
    simpa [trace, Fin.sum_univ_two] using this
  have hr : ((ρ 0 0).re - (ρ 1 1).re) ^ 2 + 4 * Complex.normSq (ρ 0 1) = (l 0 - l 1) ^ 2 := by
    nlinarith
  rw [hr, Real.sqrt_sq_eq_abs, vonNeumannEntropy_of_isHermitian hH, Fin.sum_univ_two, binEnt]
  have hl1 : l 1 = 1 - l 0 := by linarith
  rcases le_total (l 1) (l 0) with hle | hle
  · rw [abs_of_nonneg (by linarith), show (1 + (l 0 - l 1)) / 2 = l 0 by linarith, ← hl1]
  · rw [abs_of_nonpos (by linarith), show (1 + -(l 0 - l 1)) / 2 = l 1 by linarith,
      show 1 - l 1 = l 0 by linarith]
    ring

/-! ## Classical–quantum mutual information -/

theorem qmi_cq_half {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    qmi (cq (1 / 2) ρ σ) = vonNeumannEntropy (mix (1 / 2) ρ σ) -
      (vonNeumannEntropy ρ + vonNeumannEntropy σ) / 2 := by
  unfold qmi
  rw [ptraceB_cq _ hρ.trace_eq hσ.trace_eq, ptraceA_cq,
    vonNeumannEntropy_binary (by norm_num) (by norm_num),
    vonNeumannEntropy_cq (by norm_num) (by norm_num) hρ hσ]
  ring

/-! ## Parity-preserving gates -/

/-- A gate preserving the parity of `|a b⟩`: `|00⟩ ↦ p|00⟩ + q|11⟩`,
`|11⟩ ↦ q|00⟩ + p|11⟩`, `|01⟩ ↦ p'|01⟩ + q'|10⟩`, `|10⟩ ↦ q'|01⟩ + p'|10⟩`. Every
Cartan core `exp(i(a XX + b YY + c ZZ))` has this form. -/
def parityGate (p q p' q' : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y => if x.1 + x.2 = y.1 + y.2 then
    (if y.1 + y.2 = 0 then (if x = y then p else q) else (if x = y then p' else q')) else 0

variable {p q p' q' : ℂ}

/-- With input `|0⟩` on `B`, [CM]'s state for a parity gate and `ρ_cc` is classical. -/
theorem correlationState_parityGate_ket0 :
    NLQC.Papers.CleveMay.correlationState (parityGate p q p' q') rhoCC ket0 =
      cq (1 / 2) (diagonal ![((Complex.normSq p : ℝ) : ℂ), ((Complex.normSq q : ℝ) : ℂ)])
        (diagonal ![((Complex.normSq q' : ℝ) : ℂ), ((Complex.normSq p' : ℝ) : ℂ)]) := by
  ext ⟨q₀, a⟩ ⟨q₁, a'⟩
  rw [correlationState_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases q₀ <;> fin_cases a <;> fin_cases q₁ <;> fin_cases a' <;>
    simp [parityGate, rhoCC, ket0, cq]
  all_goals rw [← Complex.mul_conj]; ring

/-- The two branch states of `A` for input `|+⟩` on `B`. -/
noncomputable def plusBranch0 (p q p' q' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (vecMulVec ![p, q'] (star ![p, q']) + vecMulVec ![p', q] (star ![p', q]))

noncomputable def plusBranch1 (p q p' q' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (vecMulVec ![q, p'] (star ![q, p']) + vecMulVec ![q', p] (star ![q', p]))

theorem plusBranch0_apply (i j : Fin 2) : plusBranch0 p q p' q' i j =
    (1 / 2 : ℂ) * (![p, q'] i * star (![p, q'] j) + ![p', q] i * star (![p', q] j)) := by
  rw [plusBranch0, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply,
    smul_eq_mul]
  rfl

theorem plusBranch1_apply (i j : Fin 2) : plusBranch1 p q p' q' i j =
    (1 / 2 : ℂ) * (![q, p'] i * star (![q, p'] j) + ![q', p] i * star (![q', p] j)) := by
  rw [plusBranch1, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, vecMulVec_apply,
    smul_eq_mul]
  rfl

/-- With input `|+⟩` on `B`: a classical–quantum state with branches
`plusBranch0`, `plusBranch1`. -/
theorem correlationState_parityGate_ketPlus :
    NLQC.Papers.CleveMay.correlationState (parityGate p q p' q') rhoCC ketPlus =
      cq (1 / 2) (plusBranch0 p q p' q') (plusBranch1 p q p' q') := by
  ext ⟨q₀, a⟩ ⟨q₁, a'⟩
  rw [correlationState_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases q₀ <;> fin_cases a <;> fin_cases q₁ <;> fin_cases a' <;>
    simp [parityGate, rhoCC, ketPlus, cq, plusBranch0_apply, plusBranch1_apply,
      NLQC.Core.conj_invSqrtTwo, NLQC.Core.invSqrtTwo_sq]
  all_goals ring

/-! ## The two values of `λ` -/

/-- The Bloch length `√((ρ₀₀ − ρ₁₁)² + 4|ρ₀₁|²)` of a qubit state. -/
noncomputable def blochLength (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (((ρ 0 0).re - (ρ 1 1).re) ^ 2 + 4 * Complex.normSq (ρ 0 1))

theorem isDensity_diagonal_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1) :
    IsDensity (diagonal ![(x : ℂ), (y : ℂ)]) := by
  have : diagonal ![(x : ℂ), (y : ℂ)] = diagonal fun i => ((![x, y] i : ℝ) : ℂ) := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [this]
  exact isDensity_diagonal (fun i => by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_two])

theorem vonNeumannEntropy_diagonal_two {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    vonNeumannEntropy (diagonal ![(x : ℂ), ((1 - x : ℝ) : ℂ)]) = binEnt x := by
  have : diagonal ![(x : ℂ), ((1 - x : ℝ) : ℂ)] = diagonal fun i => ((![x, 1 - x] i : ℝ) : ℂ) := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [this, vonNeumannEntropy_diagonal (fun i => by fin_cases i <;> simp [hx, hx1])
    (by simp), Fin.sum_univ_two, binEnt]
  rfl

/-- `λ₀` of a parity gate (input `|0⟩`):
`h((|p|² + |q'|²)/2) − (h(|p|²) + h(|q'|²))/2`. -/
noncomputable def lambdaZero (p q' : ℂ) : ℝ :=
  binEnt ((Complex.normSq p + Complex.normSq q') / 2) -
    (binEnt (Complex.normSq p) + binEnt (Complex.normSq q')) / 2

theorem qmi_parityGate_ket0 (hpq : Complex.normSq p + Complex.normSq q = 1)
    (hpq' : Complex.normSq p' + Complex.normSq q' = 1) :
    qmi (NLQC.Papers.CleveMay.correlationState (parityGate p q p' q') rhoCC ket0) =
      lambdaZero p q' := by
  have h0 := Complex.normSq_nonneg p
  have h1 := Complex.normSq_nonneg q
  have h2 := Complex.normSq_nonneg p'
  have h3 := Complex.normSq_nonneg q'
  have eq : Complex.normSq q = 1 - Complex.normSq p := by linarith
  have eq' : Complex.normSq p' = 1 - Complex.normSq q' := by linarith
  rw [correlationState_parityGate_ket0, qmi_cq_half (isDensity_diagonal_two h0 h1 hpq)
    (isDensity_diagonal_two h3 h2 (by linarith))]
  have hmix : mix (1 / 2) (diagonal ![((Complex.normSq p : ℝ) : ℂ), ((Complex.normSq q : ℝ) : ℂ)])
      (diagonal ![((Complex.normSq q' : ℝ) : ℂ), ((Complex.normSq p' : ℝ) : ℂ)]) =
      diagonal ![(((Complex.normSq p + Complex.normSq q') / 2 : ℝ) : ℂ),
        ((1 - (Complex.normSq p + Complex.normSq q') / 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mix, eq, eq'] <;> ring
  rw [hmix, eq, eq', vonNeumannEntropy_diagonal_two (by linarith) (by linarith),
    vonNeumannEntropy_diagonal_two h0 (by linarith)]
  rw [vonNeumannEntropy_diagonal_two h3 (by linarith), lambdaZero]

theorem isDensity_half_vecMulVec_add {v w : Fin 2 → ℂ}
    (h : Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (w 0) +
      Complex.normSq (w 1) = 2) :
    IsDensity ((1 / 2 : ℂ) • (vecMulVec v (star v) + vecMulVec w (star w))) := by
  refine ⟨?_, ?_⟩
  · exact ((posSemidef_vecMulVec_self_star v).add (posSemidef_vecMulVec_self_star w)).smul
      (show (0 : ℂ) ≤ 1 / 2 by rw [Complex.le_def]; norm_num)
  · rw [trace_smul, trace_add, trace_vecMulVec, trace_vecMulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, smul_eq_mul, Complex.star_def,
      Complex.mul_conj]
    have h' : ((Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (w 0) +
      Complex.normSq (w 1) : ℝ) : ℂ) = 2 := by rw [h]; norm_num
    push_cast at h'
    linear_combination (1 / 2 : ℂ) * h'

/-- `λ₊` of a parity gate (input `|+⟩`), through the Bloch lengths of the two
branches and of their average. -/
noncomputable def lambdaPlus (p q p' q' : ℂ) : ℝ :=
  binEnt ((1 + blochLength (mix (1 / 2) (plusBranch0 p q p' q') (plusBranch1 p q p' q'))) / 2) -
    (binEnt ((1 + blochLength (plusBranch0 p q p' q')) / 2) +
      binEnt ((1 + blochLength (plusBranch1 p q p' q')) / 2)) / 2

theorem qmi_parityGate_ketPlus (hpq : Complex.normSq p + Complex.normSq q = 1)
    (hpq' : Complex.normSq p' + Complex.normSq q' = 1) :
    qmi (NLQC.Papers.CleveMay.correlationState (parityGate p q p' q') rhoCC ketPlus) =
      lambdaPlus p q p' q' := by
  have h0 : IsDensity (plusBranch0 p q p' q') :=
    isDensity_half_vecMulVec_add (by simp; linarith)
  have h1 : IsDensity (plusBranch1 p q p' q') :=
    isDensity_half_vecMulVec_add (by simp; linarith)
  rw [correlationState_parityGate_ketPlus, qmi_cq_half h0 h1,
    vonNeumannEntropy_qubit (h0.mix (by norm_num) (by norm_num) h1), vonNeumannEntropy_qubit h0,
    vonNeumannEntropy_qubit h1, lambdaPlus]
  rfl

/-- The coherence `w = p q̄' + p' q̄` of a parity gate. -/
def parityCoherence (p q p' q' : ℂ) : ℂ := p * star q' + p' * star q

theorem blochLength_plusBranch0 (p q p' q' : ℂ) :
    blochLength (plusBranch0 p q p' q') = Real.sqrt
      (((Complex.normSq p + Complex.normSq p' - Complex.normSq q - Complex.normSq q') / 2) ^ 2 +
        Complex.normSq (parityCoherence p q p' q')) := by
  rw [blochLength, plusBranch0_apply, plusBranch0_apply, plusBranch0_apply]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.mul_conj,
    parityCoherence]
  rw [Complex.normSq_mul]
  simp [Complex.normSq_apply]
  ring

theorem blochLength_plusBranch1 (p q p' q' : ℂ) :
    blochLength (plusBranch1 p q p' q') = blochLength (plusBranch0 p q p' q') := by
  rw [blochLength_plusBranch0, blochLength, plusBranch1_apply, plusBranch1_apply,
    plusBranch1_apply]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.mul_conj,
    parityCoherence]
  rw [Complex.normSq_mul]
  simp [Complex.normSq_apply]
  ring

theorem blochLength_mix_plusBranch (p q p' q' : ℂ) :
    blochLength (mix (1 / 2) (plusBranch0 p q p' q') (plusBranch1 p q p' q')) =
      |(parityCoherence p q p' q').re| := by
  rw [blochLength]
  simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, plusBranch0_apply,
    plusBranch1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    Complex.mul_conj]
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  simp [Complex.normSq_apply, parityCoherence, Complex.mul_re, Complex.mul_im]
  ring

/-! ## The Cartan core -/

theorem I_cube : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring

/-- `e^{ic}`, written with real cosine and sine. -/
noncomputable def phaseC (c : ℝ) : ℂ := (Real.cos c : ℂ) + (Real.sin c : ℂ) * Complex.I

/-- **The Cartan core is a parity gate**: `exp(i(a XX + b YY + c ZZ))` acts as
`e^{ic} exp(i(a − b)σₓ)` on `{|00⟩, |11⟩}` and `e^{−ic} exp(i(a + b)σₓ)` on
`{|01⟩, |10⟩}`. -/
theorem cartanCore_eq_parityGate (a b c : ℝ) :
    cartanCore a b c = parityGate (phaseC c * Real.cos (a - b))
      (phaseC c * (Complex.I * Real.sin (a - b))) (phaseC (-c) * Real.cos (a + b))
      (phaseC (-c) * (Complex.I * Real.sin (a + b))) := by
  rw [cartanCore, involutionRotation_eq_cos_sin, involutionRotation_eq_cos_sin,
    involutionRotation_eq_cos_sin]
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [parityGate, phaseC, pauliXX, pauliYY, pauliZZ, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Real.cos_sub, Real.sin_sub,
      Real.cos_add, Real.sin_add]
  all_goals
    first
    | ring1
    | (ring_nf; simp only [Complex.I_sq, I_cube]; ring1)

theorem normSq_phaseC (c : ℝ) : Complex.normSq (phaseC c) = 1 := by
  rw [phaseC, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq]

theorem normSq_phaseC_mul_ofReal (c x : ℝ) : Complex.normSq (phaseC c * x) = x ^ 2 := by
  rw [Complex.normSq_mul, normSq_phaseC, Complex.normSq_ofReal, one_mul, sq]

theorem normSq_phaseC_mul_I_ofReal (c x : ℝ) :
    Complex.normSq (phaseC c * (Complex.I * x)) = x ^ 2 := by
  rw [Complex.normSq_mul, normSq_phaseC, Complex.normSq_mul, Complex.normSq_I,
    Complex.normSq_ofReal, one_mul, one_mul, sq]

/-- `λ` for the Cartan core, `ρ_cc` and input `|0⟩`. -/
noncomputable def cartanLambdaZero (a b : ℝ) : ℝ :=
  binEnt ((Real.cos (a - b) ^ 2 + Real.sin (a + b) ^ 2) / 2) -
    (binEnt (Real.cos (a - b) ^ 2) + binEnt (Real.sin (a + b) ^ 2)) / 2

/-- `λ` for the Cartan core, `ρ_cc` and input `|+⟩`. -/
noncomputable def cartanLambdaPlus (a b c : ℝ) : ℝ :=
  binEnt ((1 + |Real.sin (2 * b) * Real.sin (2 * c)|) / 2) -
    binEnt ((1 + Real.sqrt (Real.cos (2 * a) ^ 2 * Real.cos (2 * b) ^ 2 +
      (Real.sin (2 * a) ^ 2 + Real.sin (2 * b) ^ 2) / 2 +
      (Real.sin (2 * a) ^ 2 - Real.sin (2 * b) ^ 2) / 2 * Real.cos (4 * c))) / 2)

theorem parityCoherence_cartan (a b c : ℝ) :
    parityCoherence (phaseC c * Real.cos (a - b)) (phaseC c * (Complex.I * Real.sin (a - b)))
      (phaseC (-c) * Real.cos (a + b)) (phaseC (-c) * (Complex.I * Real.sin (a + b))) =
      ⟨Real.sin (2 * b) * Real.sin (2 * c), -(Real.sin (2 * a) * Real.cos (2 * c))⟩ := by
  have hX : Real.sin (2 * a) = Real.sin (a + b) * Real.cos (a - b) +
      Real.cos (a + b) * Real.sin (a - b) := by
    rw [show 2 * a = (a + b) + (a - b) by ring, Real.sin_add]
  have hY : Real.sin (2 * b) = Real.sin (a + b) * Real.cos (a - b) -
      Real.cos (a + b) * Real.sin (a - b) := by
    rw [show 2 * b = (a + b) - (a - b) by ring, Real.sin_sub]
  rw [hX, hY, Real.sin_two_mul, Real.cos_two_mul']
  apply Complex.ext <;>
    simp only [parityCoherence, phaseC, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Real.cos_neg, Real.sin_neg] <;>
    ring

theorem re_parityCoherence_cartan (a b c : ℝ) :
    (parityCoherence (phaseC c * Real.cos (a - b)) (phaseC c * (Complex.I * Real.sin (a - b)))
      (phaseC (-c) * Real.cos (a + b)) (phaseC (-c) * (Complex.I * Real.sin (a + b)))).re =
      Real.sin (2 * b) * Real.sin (2 * c) := by
  rw [parityCoherence_cartan]

theorem normSq_parityCoherence_cartan (a b c : ℝ) :
    Complex.normSq (parityCoherence (phaseC c * Real.cos (a - b))
      (phaseC c * (Complex.I * Real.sin (a - b))) (phaseC (-c) * Real.cos (a + b))
      (phaseC (-c) * (Complex.I * Real.sin (a + b)))) =
      (Real.sin (2 * a) ^ 2 + Real.sin (2 * b) ^ 2) / 2 +
        (Real.sin (2 * a) ^ 2 - Real.sin (2 * b) ^ 2) / 2 * Real.cos (4 * c) := by
  have h4 : Real.cos (4 * c) = 2 * Real.cos (2 * c) ^ 2 - 1 := by
    rw [show 4 * c = 2 * (2 * c) by ring, Real.cos_two_mul]
  rw [parityCoherence_cartan, Complex.normSq_mk, h4]
  linear_combination Real.sin (2 * b) ^ 2 * Real.sin_sq_add_cos_sq (2 * c)

theorem cartan_diag (a b : ℝ) :
    (Real.cos (a - b) ^ 2 + Real.cos (a + b) ^ 2 - Real.sin (a - b) ^ 2 - Real.sin (a + b) ^ 2) / 2 =
      Real.cos (2 * a) * Real.cos (2 * b) := by
  have h1 : Real.cos (a - b) ^ 2 - Real.sin (a - b) ^ 2 = Real.cos (2 * a - 2 * b) := by
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring, Real.cos_two_mul']
  have h2 : Real.cos (a + b) ^ 2 - Real.sin (a + b) ^ 2 = Real.cos (2 * a + 2 * b) := by
    rw [show 2 * a + 2 * b = 2 * (a + b) by ring, Real.cos_two_mul']
  rw [show Real.cos (a - b) ^ 2 + Real.cos (a + b) ^ 2 - Real.sin (a - b) ^ 2 -
    Real.sin (a + b) ^ 2 = (Real.cos (a - b) ^ 2 - Real.sin (a - b) ^ 2) +
    (Real.cos (a + b) ^ 2 - Real.sin (a + b) ^ 2) by ring, h1, h2, Real.cos_sub, Real.cos_add]
  ring

theorem qmi_cartanCore_ket0 (a b c : ℝ) :
    qmi (NLQC.Papers.CleveMay.correlationState (cartanCore a b c) rhoCC ket0) =
      cartanLambdaZero a b := by
  rw [cartanCore_eq_parityGate, qmi_parityGate_ket0, lambdaZero, normSq_phaseC_mul_ofReal,
    normSq_phaseC_mul_I_ofReal, cartanLambdaZero]
  · rw [normSq_phaseC_mul_ofReal, normSq_phaseC_mul_I_ofReal, Real.cos_sq_add_sin_sq]
  · rw [normSq_phaseC_mul_ofReal, normSq_phaseC_mul_I_ofReal, Real.cos_sq_add_sin_sq]

theorem qmi_cartanCore_ketPlus (a b c : ℝ) :
    qmi (NLQC.Papers.CleveMay.correlationState (cartanCore a b c) rhoCC ketPlus) =
      cartanLambdaPlus a b c := by
  rw [cartanCore_eq_parityGate, qmi_parityGate_ketPlus, lambdaPlus,
    blochLength_mix_plusBranch, blochLength_plusBranch1, blochLength_plusBranch0]
  rotate_left
  · rw [normSq_phaseC_mul_ofReal, normSq_phaseC_mul_I_ofReal, Real.cos_sq_add_sin_sq]
  · rw [normSq_phaseC_mul_ofReal, normSq_phaseC_mul_I_ofReal, Real.cos_sq_add_sin_sq]
  rw [re_parityCoherence_cartan, normSq_parityCoherence_cartan, normSq_phaseC_mul_ofReal,
    normSq_phaseC_mul_ofReal, normSq_phaseC_mul_I_ofReal, normSq_phaseC_mul_I_ofReal,
    cartan_diag, cartanLambdaPlus, mul_pow, add_self_div_two, ← add_assoc]

/-- The Dagwood Bumstead gate ([CM], appendix `sec:gates`): `|00⟩, |11⟩` fixed,
`cos(3π/8) I − i sin(3π/8) σₓ` on `{|01⟩, |10⟩}`. -/
noncomputable def dagwoodBumstead : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y => if x = y then (if x.1 = x.2 then 1 else (Real.cos (3 * Real.pi / 8) : ℂ))
    else if x = (y.2, y.1) ∧ y.1 ≠ y.2 then -(Complex.I * Real.sin (3 * Real.pi / 8)) else 0

/-- Dagwood Bumstead is the Cartan core `U(−3π/16, −3π/16, 0)`. -/
theorem dagwoodBumstead_eq_cartanCore :
    dagwoodBumstead = cartanCore (-(3 * Real.pi / 16)) (-(3 * Real.pi / 16)) 0 := by
  rw [cartanCore_eq_parityGate, show -(3 * Real.pi / 16) - -(3 * Real.pi / 16) = 0 by ring,
    show -(3 * Real.pi / 16) + -(3 * Real.pi / 16) = -(3 * Real.pi / 8) by ring]
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [dagwoodBumstead, parityGate, phaseC]

/-! ## Lower bounds for every Cartan core -/

section Bounds

open ClassicalCommunication

variable {ρA ρB κA κB μA μB εA εB σA σB ηA ηB : Type}
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB] [Fintype εA]
  [Fintype εB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB] [DecidableEq μA]
  [DecidableEq μB] [DecidableEq εA] [DecidableEq εB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB]

/-- **Cartan core, quantum messages**: every one-round protocol implementing
`exp(i(a XX + b YY + c ZZ))` up to diamond error `ε` has
`S(R) ≥ (λ₊ − λ₀)/2 − 3√(2ε) − 2 g(√(2ε))`. -/
theorem resourceEntropy_ge_cartan (a b c : ℝ)
    (Pr : PureProtocol (Fin 2) (Fin 2) ρA ρB κA κB μA μB (Fin 2) (Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj (cartanCore a b c)) ≤ ε) :
    (cartanLambdaPlus a b c - cartanLambdaZero a b) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr rhoCC
    (cartanCore_mem_unitaryGroup a b c) hε isDensity_rhoCC isUnitVector_ketPlus isUnitVector_ket0
  rwa [qmi_cartanCore_ketPlus, qmi_cartanCore_ket0, robustError_card_two] at h

/-- **Cartan core, LOSCC with a pure resource**: the same bound. -/
theorem resourceEntropy_ge_cartan_loscc (a b c : ℝ)
    (Pr : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2)
      (Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj (cartanCore a b c)) ≤ ε) :
    (cartanLambdaPlus a b c - cartanLambdaZero a b) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  have h := resourceEntropy_ge_controllableCorrelation_loscc (cartanCore_mem_unitaryGroup a b c)
    isDensity_rhoCC isUnitVector_ketPlus isUnitVector_ket0 Pr hε
  rwa [qmi_cartanCore_ketPlus, qmi_cartanCore_ket0, robustError_card_two] at h

/-- **Cartan core, LOSCC with a mixed resource**: the same bound for the
entanglement of formation. -/
theorem entanglementOfFormation_ge_cartan (a b c : ℝ)
    (Pr : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2)
      (Fin 2) εA εB) {n : ℕ} (m : MixedResource ρA ρB n) {ε : ℝ}
    (hε : diamondError (Pr.mixedOperationalChannel m) (adConj (cartanCore a b c)) ≤ ε) :
    (cartanLambdaPlus a b c - cartanLambdaZero a b) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
      entanglementOfFormation (mixedDensity m) := by
  have h := entanglementOfFormation_ge_controllableCorrelation_robust Pr
    (cartanCore_mem_unitaryGroup a b c) isDensity_rhoCC isUnitVector_ketPlus isUnitVector_ket0 m hε
  rwa [qmi_cartanCore_ketPlus, qmi_cartanCore_ket0, robustError_card_two] at h

/-- **Dagwood Bumstead**: `S(R) ≥ (λ₊ − λ₀)/2 − 3√(2ε) − 2 g(√(2ε))` at the
Cartan point `(−3π/16, −3π/16, 0)`; numerically `(λ₊ − λ₀)/2 ≈ 0.358`. -/
theorem resourceEntropy_ge_dagwoodBumstead
    (Pr : PureProtocol (Fin 2) (Fin 2) ρA ρB κA κB μA μB (Fin 2) (Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj dagwoodBumstead) ≤ ε) :
    (cartanLambdaPlus (-(3 * Real.pi / 16)) (-(3 * Real.pi / 16)) 0 -
        cartanLambdaZero (-(3 * Real.pi / 16)) (-(3 * Real.pi / 16))) / 2 -
        (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  rw [dagwoodBumstead_eq_cartanCore] at hε
  exact resourceEntropy_ge_cartan _ _ _ Pr hε

end Bounds

end NLQC.Entropy.CleveMay
