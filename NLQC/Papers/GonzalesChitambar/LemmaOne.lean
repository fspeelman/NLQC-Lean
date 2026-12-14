module

public import NLQC.Papers.GonzalesChitambar.ClassL
public import NLQC.Core.Unitaries.Cartan

@[expose] public section

/-!
# Gonzales–Chitambar, Lemma 1: `L` is the locally Clifford class
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC NLQC.Core Complex
open scoped Kronecker

/-! ## Pauli algebra -/

section Pauli

theorem pauliFam_conjTranspose (k : Fin 4) : (pauliFam k)ᴴ = pauliFam k := by
  fin_cases k
  · simp [pauliFam]
  · exact pauliX_isHermitianInvolution.isHermitian
  · exact pauliY_isHermitianInvolution.isHermitian
  · exact pauliZ_isHermitianInvolution.isHermitian

theorem pauliFam_mul_self (k : Fin 4) : pauliFam k * pauliFam k = 1 := by
  fin_cases k
  · simp [pauliFam]
  · exact pauliX_isHermitianInvolution.mul_self
  · exact pauliY_isHermitianInvolution.mul_self
  · exact pauliZ_isHermitianInvolution.mul_self

/-- The Pauli index of `σₖ σₗ`. -/
def pauliIdx : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The phase of `σₖ σₗ`. -/
def pauliPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, I, -I], ![1, -I, 1, I], ![1, I, -I, 1]]

theorem pauliFam_mul_eq (k l : Fin 4) :
    pauliFam k * pauliFam l = pauliPhase k l • pauliFam (pauliIdx k l) := by
  fin_cases k <;> fin_cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliFam, pauliIdx, pauliPhase, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Products of Paulis are Paulis up to a phase. -/
theorem pauliFam_mul (k l : Fin 4) :
    ∃ (c : ℂ) (m : Fin 4), pauliFam k * pauliFam l = c • pauliFam m :=
  ⟨_, _, pauliFam_mul_eq k l⟩

/-- `σₖ σₗ = ± σₗ σₖ`. -/
theorem pauliFam_mul_comm_sign (k l : Fin 4) :
    pauliFam k * pauliFam l =
      (if k = 0 ∨ l = 0 ∨ k = l then (1 : ℂ) else -1) • (pauliFam l * pauliFam k) := by
  fin_cases k <;> fin_cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliFam, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two Paulis commute or anticommute. -/
theorem pauliFam_comm_or_anti (k l : Fin 4) :
    pauliFam k * pauliFam l = pauliFam l * pauliFam k ∨
      pauliFam k * pauliFam l = -(pauliFam l * pauliFam k) := by
  rw [pauliFam_mul_comm_sign]
  split_ifs
  · left; rw [one_smul]
  · right; rw [neg_one_smul]

theorem neg_kron {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j; simp

theorem kron_neg {m n : Type*} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j; simp

/-- Two-qubit Pauli products commute or anticommute. -/
theorem pauliPair_comm_or_anti (k l p q : Fin 4) :
    (pauliFam p ⊗ₖ pauliFam q) * (pauliFam k ⊗ₖ pauliFam l) =
        (pauliFam k ⊗ₖ pauliFam l) * (pauliFam p ⊗ₖ pauliFam q) ∨
      (pauliFam p ⊗ₖ pauliFam q) * (pauliFam k ⊗ₖ pauliFam l) =
        -((pauliFam k ⊗ₖ pauliFam l) * (pauliFam p ⊗ₖ pauliFam q)) := by
  simp only [← mul_kronecker_mul]
  rcases pauliFam_comm_or_anti p k with h1 | h1 <;> rcases pauliFam_comm_or_anti q l with h2 | h2
  · left; rw [h1, h2]
  · right; rw [h1, h2, kron_neg]
  · right; rw [h1, h2, neg_kron]
  · left; rw [h1, h2, neg_kron, kron_neg, neg_neg]

/-- Products of two-qubit Paulis are two-qubit Paulis up to a phase. -/
theorem pauliPair_mul (k l p q : Fin 4) :
    ∃ (c : ℂ) (k' l' : Fin 4),
      (pauliFam k ⊗ₖ pauliFam l) * (pauliFam p ⊗ₖ pauliFam q) =
        c • (pauliFam k' ⊗ₖ pauliFam l') := by
  obtain ⟨c₁, m₁, h₁⟩ := pauliFam_mul k p
  obtain ⟨c₂, m₂, h₂⟩ := pauliFam_mul l q
  refine ⟨c₁ * c₂, m₁, m₂, ?_⟩
  rw [← mul_kronecker_mul, h₁, h₂, smul_kronecker, kronecker_smul, smul_smul]

end Pauli

/-! ## Clifford gates -/

section Clifford

theorem IsTwoQubitClifford.mul {U V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : IsTwoQubitClifford U) (hV : IsTwoQubitClifford V) : IsTwoQubitClifford (U * V) := by
  intro k l
  obtain ⟨c, k', l', h⟩ := hV k l
  obtain ⟨c', k'', l'', h'⟩ := hU k' l'
  refine ⟨c * c', k'', l'', ?_⟩
  calc U * V * (pauliFam k ⊗ₖ pauliFam l) * star (U * V)
      = U * (V * (pauliFam k ⊗ₖ pauliFam l) * star V) * star U := by
        simp only [star_mul, Matrix.mul_assoc]
    _ = c • (U * (pauliFam k' ⊗ₖ pauliFam l') * star U) := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h', smul_smul]

/-- A rotation `cos θ + i sin θ P` about a two-qubit Pauli product `P` with
`e^{2iθ} ∈ {±1, ±i}` is Clifford. -/
theorem isTwoQubitClifford_involutionRotation (p q : Fin 4) {θ : ℝ}
    (hθ : (Real.cos (2 * θ) = 1 ∨ Real.cos (2 * θ) = -1) ∧ Real.sin (2 * θ) = 0 ∨
      Real.cos (2 * θ) = 0 ∧ (Real.sin (2 * θ) = 1 ∨ Real.sin (2 * θ) = -1)) :
    IsTwoQubitClifford (involutionRotation (pauliFam p ⊗ₖ pauliFam q) θ) := by
  intro k l
  set P := pauliFam p ⊗ₖ pauliFam q
  set Q := pauliFam k ⊗ₖ pauliFam l
  have hPP : P * P = 1 := by
    rw [← mul_kronecker_mul, pauliFam_mul_self, pauliFam_mul_self, one_kronecker_one]
  have hPs : star P = P := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, pauliFam_conjTranspose,
      pauliFam_conjTranspose]
  set cθ : ℂ := (Real.cos θ : ℂ)
  set sθ : ℂ := I * (Real.sin θ : ℂ)
  have hR : involutionRotation P θ = cθ • 1 + sθ • P := involutionRotation_eq_cos_sin P θ
  have hRs : star (involutionRotation P θ) = cθ • 1 - sθ • P := by
    rw [hR, star_add, star_smul, star_smul, star_one, hPs]
    simp only [cθ, sθ, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [neg_mul, neg_smul, sub_eq_add_neg]
  have hc2 : cθ * cθ + (-(sθ * sθ)) = 1 := by
    have h1 : cθ * cθ + (-(sθ * sθ)) =
        ((Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ : ℝ) : ℂ) := by
      simp only [cθ, sθ]
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      linear_combination (-((Real.sin θ : ℂ) * (Real.sin θ : ℂ))) * I_mul_I
    rw [h1, ← sq, ← sq, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rcases pauliPair_comm_or_anti k l p q with hc | hc
  · -- commuting: the conjugate is `Q`
    refine ⟨1, k, l, ?_⟩
    rw [hRs, hR, one_smul]
    clear_value cθ sθ
    have hc' : P * Q = Q * P := hc
    have : (cθ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + sθ • P) * Q * (cθ • 1 - sθ • P) =
        (cθ * cθ + -(sθ * sθ)) • Q := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, hc', hPP]
      module
    rw [this, hc2, one_smul]
  · -- anticommuting: the conjugate is `Q (cos 2θ − i sin 2θ P)`
    have hcos : cθ * cθ + sθ * sθ = (Real.cos (2 * θ) : ℂ) := by
      have hr : Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ = Real.cos (2 * θ) := by
        rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq θ]
      rw [← hr, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
      simp only [cθ, sθ]
      linear_combination ((Real.sin θ : ℂ) * (Real.sin θ : ℂ)) * I_mul_I
    have hsin : cθ * sθ + cθ * sθ = I * (Real.sin (2 * θ) : ℂ) := by
      rw [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      simp only [cθ, sθ]
      ring
    clear_value cθ sθ
    have hc' : P * Q = -(Q * P) := hc
    have key : (cθ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + sθ • P) * Q *
        (cθ • 1 - sθ • P) =
        (Real.cos (2 * θ) : ℂ) • Q - (I * (Real.sin (2 * θ) : ℂ)) • (Q * P) := by
      rw [← hcos, ← hsin]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_assoc, hc', hPP, Matrix.neg_mul, smul_neg]
      module
    obtain ⟨c, k', l', hQP⟩ := pauliPair_mul k l p q
    rw [hRs, hR, key, hQP, smul_smul]
    rcases hθ with ⟨hc1 | hc1, hs⟩ | ⟨hc0, hs1 | hs1⟩
    · exact ⟨1, k, l, by rw [hc1, hs]; simp [Q]⟩
    · exact ⟨-1, k, l, by rw [hc1, hs]; simp [Q]⟩
    · exact ⟨-(I * c), k', l', by rw [hc0, hs1]; simp [sub_eq_add_neg]⟩
    · exact ⟨I * c, k', l', by rw [hc0, hs1]; simp [sub_eq_add_neg]⟩

/-- `e^{8iθ} = 1` gives `e^{2iθ} ∈ {±1, ±i}`. -/
theorem cos_sin_two_mul_of_exp {θ : ℝ} (h : exp (((8 * θ : ℝ) : ℂ) * I) = 1) :
    (Real.cos (2 * θ) = 1 ∨ Real.cos (2 * θ) = -1) ∧ Real.sin (2 * θ) = 0 ∨
      Real.cos (2 * θ) = 0 ∧ (Real.sin (2 * θ) = 1 ∨ Real.sin (2 * θ) = -1) := by
  set z := exp (((2 * θ : ℝ) : ℂ) * I)
  have hz4 : z ^ 4 = 1 := by
    rw [← h, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz : z = (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * I := by
    simp only [z]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hfac : (z - 1) * (z + 1) * (z - I) * (z + I) = 0 := by
    have hI : I * I = -1 := I_mul_I
    linear_combination hz4 + (1 - z ^ 2) * hI
  have hre : ∀ w : ℂ, z = w → Real.cos (2 * θ) = w.re ∧ Real.sin (2 * θ) = w.im := by
    intro w hw
    rw [hz] at hw
    rw [← hw]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, and_self]
  rcases mul_eq_zero.mp hfac with h3 | h4
  · rcases mul_eq_zero.mp h3 with h2 | h3
    · rcases mul_eq_zero.mp h2 with h1 | h2
      · obtain ⟨hc, hs⟩ := hre 1 (sub_eq_zero.mp h1)
        left; simp at hc hs; exact ⟨Or.inl hc, hs⟩
      · obtain ⟨hc, hs⟩ := hre (-1) (eq_neg_of_add_eq_zero_left h2)
        left; simp at hc hs; exact ⟨Or.inr hc, hs⟩
    · obtain ⟨hc, hs⟩ := hre I (sub_eq_zero.mp h3)
      right; simp at hc hs; exact ⟨hc, Or.inl hs⟩
  · obtain ⟨hc, hs⟩ := hre (-I) (eq_neg_of_add_eq_zero_left h4)
    right; simp at hc hs; exact ⟨hc, Or.inr hs⟩

/-- **[GC, Prop. `Prop:magic-2`], one direction**: a Cartan core with
`e^{8ia} = e^{8ib} = e^{8ic} = 1` (angles in `(π/4)ℤ`) is Clifford. -/
theorem isTwoQubitClifford_cartanCore {a b c : ℝ} (ha : exp (((8 * a : ℝ) : ℂ) * I) = 1)
    (hb : exp (((8 * b : ℝ) : ℂ) * I) = 1) (hc : exp (((8 * c : ℝ) : ℂ) * I) = 1) :
    IsTwoQubitClifford (cartanCore a b c) := by
  have hX : pauliXX = pauliFam 1 ⊗ₖ pauliFam 1 := rfl
  have hY : pauliYY = pauliFam 2 ⊗ₖ pauliFam 2 := rfl
  have hZ : pauliZZ = pauliFam 3 ⊗ₖ pauliFam 3 := rfl
  rw [cartanCore, hX, hY, hZ]
  exact (isTwoQubitClifford_involutionRotation 1 1 (cos_sin_two_mul_of_exp ha)).mul
    ((isTwoQubitClifford_involutionRotation 2 2 (cos_sin_two_mul_of_exp hb)).mul
      (isTwoQubitClifford_involutionRotation 3 3 (cos_sin_two_mul_of_exp hc)))

end Clifford

/-! ## Product gates in the magic basis -/

section Magic

/-- `ε = [[0, 1], [−1, 0]]`. -/
def epsM : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- `Tᵀ ε T = det T · ε` for every `2 × 2` matrix. -/
theorem transpose_mul_epsM_mul (T : Matrix (Fin 2) (Fin 2) ℂ) :
    Tᵀ * epsM * T = T.det • epsM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epsM, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem transpose_mul_epsJ_mul (T V : Matrix (Fin 2) (Fin 2) ℂ) :
    (T ⊗ₖ V)ᵀ * (epsM ⊗ₖ epsM) * (T ⊗ₖ V) = (T.det * V.det) • (epsM ⊗ₖ epsM) := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, transpose_mul_epsM_mul,
    transpose_mul_epsM_mul, smul_kronecker, kronecker_smul, smul_smul]

theorem magic_transpose_mul_epsJ_mul : magicᵀ * (epsM ⊗ₖ epsM) * magic = 1 := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [magic, epsM, Matrix.mul_apply, Fintype.sum_prod_type] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

theorem conjTranspose_magic_transpose_mul : (magicᴴ)ᵀ * magicᴴ = epsM ⊗ₖ epsM := by
  ext p q
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  fin_cases p₁ <;> fin_cases p₂ <;> fin_cases q₁ <;> fin_cases q₂ <;>
    simp [magic, epsM, Matrix.mul_apply, Fin.sum_univ_four, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> norm_num

/-- **Product gates in the magic basis**: `M = magic† (T ⊗ V) magic` satisfies
`Mᵀ M = det T det V · 1` (it is a complex orthogonal matrix up to a scalar). -/
theorem transpose_mul_self_magic_kronecker (T V : Matrix (Fin 2) (Fin 2) ℂ) :
    (magicᴴ * (T ⊗ₖ V) * magic)ᵀ * (magicᴴ * (T ⊗ₖ V) * magic) = (T.det * V.det) • 1 := by
  rw [transpose_mul, transpose_mul]
  calc magicᵀ * ((T ⊗ₖ V)ᵀ * (magicᴴ)ᵀ) * (magicᴴ * (T ⊗ₖ V) * magic)
      = magicᵀ * ((T ⊗ₖ V)ᵀ * ((magicᴴ)ᵀ * magicᴴ) * (T ⊗ₖ V)) * magic := by
        simp only [Matrix.mul_assoc]
    _ = (T.det * V.det) • 1 := by
        rw [conjTranspose_magic_transpose_mul, transpose_mul_epsJ_mul, Matrix.mul_smul,
          Matrix.smul_mul, magic_transpose_mul_epsJ_mul]

/-- `N ⊗ I` in the magic basis. -/
theorem magic_conj_kronecker_one (N : Matrix (Fin 2) (Fin 2) ℂ) :
    magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic =
      !![(N 0 0 + N 1 1) / 2, I * (N 0 0 - N 1 1) / 2, I * (N 0 1 + N 1 0) / 2,
          (N 1 0 - N 0 1) / 2;
        I * (N 1 1 - N 0 0) / 2, (N 0 0 + N 1 1) / 2, (N 0 1 - N 1 0) / 2,
          I * (N 0 1 + N 1 0) / 2;
        -(I * (N 0 1 + N 1 0)) / 2, (N 1 0 - N 0 1) / 2, (N 0 0 + N 1 1) / 2,
          I * (N 1 1 - N 0 0) / 2;
        (N 0 1 - N 1 0) / 2, -(I * (N 0 1 + N 1 0)) / 2, I * (N 0 0 - N 1 1) / 2,
          (N 0 0 + N 1 1) / 2] := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [magic, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, conj_invSqrtTwo] <;>
    ring_nf <;> simp only [I_sq, invSqrtTwo_pow_two] <;> ring

end Magic

/-! ## The phase relations -/

section Phases

/-- **The entry relation.** If `A` is antisymmetric with `A² = 1` and
`M = D A D†`, `D = diag(ω)` unitary, satisfies `Mᵀ M = d · 1`, then
`−A_{kl} ω_l² = d ω_k² A_{kl}` for all `k, l`. -/
theorem entry_relation {A : Matrix (Fin 4) (Fin 4) ℂ} (hAt : Aᵀ = -A) (hAA : A * A = 1)
    {ω : Fin 4 → ℂ} (hω : ∀ k, star (ω k) * ω k = 1) {d : ℂ}
    (h : (diagonal ω * A * diagonal (star ω))ᵀ * (diagonal ω * A * diagonal (star ω)) = d • 1)
    (k l : Fin 4) : -(A k l * ω l ^ 2) = d * ω k ^ 2 * A k l := by
  set D := diagonal ω
  set Dc := diagonal (star ω)
  have hDcD : Dc * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hω i
  have hDDc : D * Dc = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [mul_comm]; exact hω i
  rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose, hAt] at h
  have e : -(A * (D * D)) = d • (D * D * A) := by
    have h2 := congrArg (fun X => D * X * D * A) h
    have lhs : D * (Dc * (-A * D) * (D * A * Dc)) * D * A = -(A * (D * D)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dc D A, hDcD, Matrix.one_mul, hAA, Matrix.mul_one,
        ← Matrix.mul_assoc D Dc, hDDc, Matrix.one_mul, Matrix.neg_mul]
    rw [lhs] at h2
    rw [h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
  have e2 := congrFun (congrFun e k) l
  simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, D, diagonal_mul_diagonal,
    mul_diagonal, diagonal_mul] at e2
  rw [sq, sq]
  linear_combination e2

theorem exp_mul_I_mul_exp_mul_I (u v : ℝ) :
    exp ((u : ℂ) * I) * exp ((v : ℂ) * I) = exp (((u + v : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add]; push_cast; ring_nf

/-- From `e^{iu} e^{iv} = e^{iw} e^{iz}`: `e^{i(u + v − w − z)} = 1`. -/
theorem exp_eq_one_of_mul_eq {u v w z : ℝ}
    (h : exp ((u : ℂ) * I) * exp ((v : ℂ) * I) = exp ((w : ℂ) * I) * exp ((z : ℂ) * I)) :
    exp (((u + v - w - z : ℝ) : ℂ) * I) = 1 := by
  rw [exp_mul_I_mul_exp_mul_I, exp_mul_I_mul_exp_mul_I] at h
  have : (((u + v - w - z : ℝ) : ℂ) * I) = ((u + v : ℝ) : ℂ) * I - ((w + z : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]

end Phases

/-! ## The Cartan core -/

section Core

/-- The magic-basis eigenvalues `e^{iθ_k}` of the Cartan core. -/
noncomputable def cartanPhase (a b c : ℝ) (k : Fin 4) : ℂ :=
  exp (((a * magicSgnX k + b * magicSgnY k + c * magicSgnZ k : ℝ) : ℂ) * I)

theorem star_cartanPhase_mul (a b c : ℝ) (k : Fin 4) :
    star (cartanPhase a b c k) * cartanPhase a b c k = 1 := by
  rw [cartanPhase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem magic_conj_star_cartanCore (a b c : ℝ) :
    magicᴴ * star (cartanCore a b c) * magic = diagonal (star (cartanPhase a b c)) := by
  have h := congrArg conjTranspose (magic_conj_cartanCore a b c)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    ← Matrix.mul_assoc] at h
  rw [star_eq_conjTranspose, h]
  rfl

/-- **The phase relation for one operator**: if `Ω (N ⊗ I) Ω†` is a product for a
traceless `N` with `N² = 1`, then `−A_{kl} ω_l² = d ω_k² A_{kl}` with
`A = magic† (N ⊗ I) magic` and `ω` the eigenvalues of `Ω`. -/
theorem exists_phase_relation {a b c : ℝ} {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N * N = 1)
    (htr : N 0 0 + N 1 1 = 0)
    (hprod : ∃ T V : Matrix (Fin 2) (Fin 2) ℂ,
      cartanCore a b c * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star (cartanCore a b c) =
        T ⊗ₖ V) :
    ∃ d : ℂ, ∀ k l, -((magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) k l *
      cartanPhase a b c l ^ 2) = d * cartanPhase a b c k ^ 2 *
        (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) k l := by
  obtain ⟨T, V, hTV⟩ := hprod
  set A := magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic with hA
  have hAt : Aᵀ = -A := by
    rw [hA, magic_conj_kronecker_one]
    have h11 : N 1 1 = -N 0 0 := by linear_combination htr
    ext k l
    fin_cases k <;> fin_cases l <;> simp [h11] <;> ring
  have hAA : A * A = 1 := by
    rw [hA, ← magic_conj_mul, ← mul_kronecker_mul, hN, Matrix.one_mul, one_kronecker_one,
      Matrix.mul_one, magic_conjTranspose_mul_self]
  have hM : magicᴴ * (T ⊗ₖ V) * magic =
      diagonal (cartanPhase a b c) * A * diagonal (star (cartanPhase a b c)) := by
    rw [← hTV, magic_conj_mul, magic_conj_mul, magic_conj_star_cartanCore,
      magic_conj_cartanCore]
    rfl
  have h := transpose_mul_self_magic_kronecker T V
  rw [hM] at h
  exact ⟨T.det * V.det, entry_relation hAt hAA (star_cartanPhase_mul a b c) h⟩

theorem cartanPhase_sq (a b c : ℝ) (k : Fin 4) :
    cartanPhase a b c k ^ 2 =
      exp (((2 * (a * magicSgnX k + b * magicSgnY k + c * magicSgnZ k) : ℝ) : ℂ) * I) := by
  rw [cartanPhase, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-- An `X` component of `N` forces `e^{8ib} = e^{8ic} = 1`. -/
theorem exp_eight_of_trace_X {a b c : ℝ} {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N * N = 1)
    (htr : N 0 0 + N 1 1 = 0) (hX : N 0 1 + N 1 0 ≠ 0)
    (hprod : ∃ T V : Matrix (Fin 2) (Fin 2) ℂ,
      cartanCore a b c * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star (cartanCore a b c) =
        T ⊗ₖ V) :
    exp (((8 * b : ℝ) : ℂ) * I) = 1 ∧ exp (((8 * c : ℝ) : ℂ) * I) = 1 := by
  obtain ⟨d, hd⟩ := exists_phase_relation hN htr hprod
  have hent := magic_conj_kronecker_one N
  set x := cartanPhase a b c
  have hne : I * (N 0 1 + N 1 0) / 2 ≠ 0 := by
    simp [hX, Complex.I_ne_zero]
  have r02 := hd 0 2
  have r13 := hd 1 3
  have r31 := hd 3 1
  have a02 : (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) 0 2 =
      I * (N 0 1 + N 1 0) / 2 := by rw [hent]; rfl
  have a13 : (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) 1 3 =
      I * (N 0 1 + N 1 0) / 2 := by rw [hent]; rfl
  have a31 : (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) 3 1 =
      -(I * (N 0 1 + N 1 0) / 2) := by rw [hent, neg_div]; rfl
  rw [a02] at r02
  rw [a13] at r13
  rw [a31] at r31
  have e2 : x 2 ^ 2 = -d * x 0 ^ 2 := by
    apply mul_left_cancel₀ hne; linear_combination -r02
  have e3 : x 3 ^ 2 = -d * x 1 ^ 2 := by
    apply mul_left_cancel₀ hne; linear_combination -r13
  have e1 : x 1 ^ 2 = -d * x 3 ^ 2 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hne)
    linear_combination -r31
  have hb : x 1 ^ 2 * x 2 ^ 2 = x 0 ^ 2 * x 3 ^ 2 := by rw [e2, e3]; ring
  have hc : x 0 ^ 2 * x 1 ^ 2 = x 2 ^ 2 * x 3 ^ 2 := by rw [e2, e1]; ring
  simp only [x, cartanPhase_sq] at hb hc
  have hb' := exp_eq_one_of_mul_eq hb
  have hc' := exp_eq_one_of_mul_eq hc
  refine ⟨?_, ?_⟩
  · convert hb' using 3
    simp [magicSgnX, magicSgnY, magicSgnZ]; ring
  · convert hc' using 3
    simp [magicSgnX, magicSgnY, magicSgnZ]; ring

/-- A `Z` component of `N` forces `e^{8ia} = e^{8ib} = 1`. -/
theorem exp_eight_of_trace_Z {a b c : ℝ} {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N * N = 1)
    (htr : N 0 0 + N 1 1 = 0) (hZ : N 0 0 - N 1 1 ≠ 0)
    (hprod : ∃ T V : Matrix (Fin 2) (Fin 2) ℂ,
      cartanCore a b c * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star (cartanCore a b c) =
        T ⊗ₖ V) :
    exp (((8 * a : ℝ) : ℂ) * I) = 1 ∧ exp (((8 * b : ℝ) : ℂ) * I) = 1 := by
  obtain ⟨d, hd⟩ := exists_phase_relation hN htr hprod
  have hent := magic_conj_kronecker_one N
  set x := cartanPhase a b c
  have hne : I * (N 0 0 - N 1 1) / 2 ≠ 0 := by
    simp [hZ, Complex.I_ne_zero]
  have r01 := hd 0 1
  have r23 := hd 2 3
  have r32 := hd 3 2
  have a01 : (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) 0 1 =
      I * (N 0 0 - N 1 1) / 2 := by rw [hent]; rfl
  have a23 : (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) 2 3 =
      -(I * (N 0 0 - N 1 1) / 2) := by
    rw [hent, show I * (N 1 1 - N 0 0) / 2 = -(I * (N 0 0 - N 1 1) / 2) by ring]; rfl
  have a32 : (magicᴴ * (N ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * magic) 3 2 =
      I * (N 0 0 - N 1 1) / 2 := by rw [hent]; rfl
  rw [a01] at r01
  rw [a23] at r23
  rw [a32] at r32
  have e1 : x 1 ^ 2 = -d * x 0 ^ 2 := by
    apply mul_left_cancel₀ hne; linear_combination -r01
  have e3 : x 3 ^ 2 = -d * x 2 ^ 2 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hne); linear_combination -r23
  have e2 : x 2 ^ 2 = -d * x 3 ^ 2 := by
    apply mul_left_cancel₀ hne; linear_combination -r32
  have ha : x 0 ^ 2 * x 2 ^ 2 = x 1 ^ 2 * x 3 ^ 2 := by rw [e1, e2]; ring
  have hb : x 1 ^ 2 * x 2 ^ 2 = x 0 ^ 2 * x 3 ^ 2 := by rw [e1, e3]; ring
  simp only [x, cartanPhase_sq] at ha hb
  have ha' := exp_eq_one_of_mul_eq ha
  have hb' := exp_eq_one_of_mul_eq hb
  refine ⟨?_, ?_⟩
  · convert ha' using 3
    simp [magicSgnX, magicSgnY, magicSgnZ]; ring
  · convert hb' using 3
    simp [magicSgnX, magicSgnY, magicSgnZ]; ring

end Core

/-! ## Lemma 1 -/

section LemmaOne

/-- The conjugates `W σ_j W†` of the three Paulis have a nonzero component along
every traceless involution `P` (`tr(W σ_j W† P) ≠ 0` for some `j`). -/
theorem exists_trace_ne {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ unitaryGroup (Fin 2) ℂ)
    {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = 1) (htr : P.trace = 0) :
    ∃ j : Fin 3, (W * sigma j * star W * P).trace ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hWW : star W * W = 1 := mem_unitaryGroup_iff'.mp hW
  have hWW' : W * star W = 1 := mem_unitaryGroup_iff.mp hW
  set G := star W * P * W with hG
  have hj : ∀ j, (sigma j * G).trace = 0 := fun j => by
    rw [← hcon j, hG]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm W]
    simp only [Matrix.mul_assoc]
  have h0 : G.trace = 0 := by
    rw [hG, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW', Matrix.one_mul, htr]
  have hGG : G * G = 1 := by
    rw [hG]
    calc star W * P * W * (star W * P * W) = star W * (P * (W * star W) * P) * W := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWW', Matrix.mul_one, hP, Matrix.mul_one, hWW]
  have hx := hj 0
  have hy := hj 1
  have hz := hj 2
  simp only [sigma, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliY,
    pauliZ] at hx hy hz h0
  simp at hx hy hz h0
  have e00 : G 0 0 = 0 := by linear_combination (h0 + hz) / 2
  have e11 : G 1 1 = 0 := by linear_combination (h0 - hz) / 2
  have e01 : G 0 1 = 0 := by
    linear_combination (hx - I * hy) / 2 + ((G 0 1 - G 1 0) / 2) * I_mul_I
  have e10 : G 1 0 = 0 := by
    linear_combination (hx + I * hy) / 2 + ((G 1 0 - G 0 1) / 2) * I_mul_I
  have := congrFun (congrFun hGG 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10] at this

theorem trace_mul_pauliX (N : Matrix (Fin 2) (Fin 2) ℂ) :
    (N * pauliX).trace = N 0 1 + N 1 0 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliX]

theorem trace_mul_pauliZ (N : Matrix (Fin 2) (Fin 2) ℂ) :
    (N * pauliZ).trace = N 0 0 - N 1 1 := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliZ, sub_eq_add_neg]

/-- **The core of [GC] Lemma 1**: if `Ω (W σ_j W† ⊗ I) Ω†` is a product for
`j = 1, 2, 3`, the Cartan angles of `Ω = U(a, b, c)` lie in `(π/4)ℤ`. -/
theorem exp_eight_of_products {a b c : ℝ} {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ unitaryGroup (Fin 2) ℂ)
    (hprod : ∀ j : Fin 3, ∃ T V : Matrix (Fin 2) (Fin 2) ℂ,
      cartanCore a b c * ((W * sigma j * star W) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        star (cartanCore a b c) = T ⊗ₖ V) :
    exp (((8 * a : ℝ) : ℂ) * I) = 1 ∧ exp (((8 * b : ℝ) : ℂ) * I) = 1 ∧
      exp (((8 * c : ℝ) : ℂ) * I) = 1 := by
  have hWW : star W * W = 1 := mem_unitaryGroup_iff'.mp hW
  have hsq : ∀ j : Fin 3, sigma j * sigma j = 1 := fun j => by
    fin_cases j
    · exact pauliX_isHermitianInvolution.mul_self
    · exact pauliY_isHermitianInvolution.mul_self
    · exact pauliZ_isHermitianInvolution.mul_self
  have htr : ∀ j : Fin 3, (sigma j).trace = 0 := fun j => by
    fin_cases j <;> simp [sigma, Matrix.trace_fin_two, pauliX, pauliY, pauliZ]
  have hN : ∀ j, (W * sigma j * star W) * (W * sigma j * star W) = 1 := fun j => by
    calc W * sigma j * star W * (W * sigma j * star W) =
          W * (sigma j * (star W * W) * sigma j) * star W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWW, Matrix.mul_one, hsq, Matrix.mul_one, mem_unitaryGroup_iff.mp hW]
  have hNtr : ∀ j, (W * sigma j * star W) 0 0 + (W * sigma j * star W) 1 1 = 0 := fun j => by
    rw [← Matrix.trace_fin_two, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul,
      htr]
  have hXtr : pauliX.trace = 0 := by simp [Matrix.trace_fin_two, pauliX]
  have hZtr : pauliZ.trace = 0 := by simp [Matrix.trace_fin_two, pauliZ]
  obtain ⟨jx, hjx⟩ := exists_trace_ne hW pauliX_isHermitianInvolution.mul_self hXtr
  obtain ⟨jz, hjz⟩ := exists_trace_ne hW pauliZ_isHermitianInvolution.mul_self hZtr
  rw [trace_mul_pauliX] at hjx
  rw [trace_mul_pauliZ] at hjz
  obtain ⟨-, hc⟩ := exp_eight_of_trace_X (hN jx) (hNtr jx) hjx (hprod jx)
  obtain ⟨ha, hb⟩ := exp_eight_of_trace_Z (hN jz) (hNtr jz) hjz (hprod jz)
  exact ⟨ha, hb, hc⟩

/-- **The Cartan form of a gate in `L`**: `U = (L₁ ⊗ M₁) U(a, b, c) (L₂ ⊗ M₂)` with
`e^{8ia} = e^{8ib} = e^{8ic} = 1` (Cartan angles in `(π/4)ℤ`). -/
theorem exists_cartan_of_classL {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hL : ClassL U) :
    ∃ (a b c : ℝ) (L₁ M₁ L₂ M₂ : Matrix (Fin 2) (Fin 2) ℂ),
      exp (((8 * a : ℝ) : ℂ) * I) = 1 ∧ exp (((8 * b : ℝ) : ℂ) * I) = 1 ∧
        exp (((8 * c : ℝ) : ℂ) * I) = 1 ∧ L₁ ∈ unitaryGroup (Fin 2) ℂ ∧
          M₁ ∈ unitaryGroup (Fin 2) ℂ ∧ L₂ ∈ unitaryGroup (Fin 2) ℂ ∧
            M₂ ∈ unitaryGroup (Fin 2) ℂ ∧ U = (L₁ ⊗ₖ M₁) * cartanCore a b c * (L₂ ⊗ₖ M₂) := by
  obtain ⟨A₁, B₁, A₂, B₂, φ, a, b, c, hA₁, hB₁, hA₂, hB₂, hdec⟩ := cartan_decomposition hU
  obtain ⟨R, hR, hLR⟩ := hL
  set Ω := cartanCore a b c
  set e : ℂ := exp ((φ : ℂ) * I)
  have he : star e * e = 1 := by
    simp only [e, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have hU1 : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, U * X * star U =
      (A₁ ⊗ₖ B₁) * (Ω * ((A₂ ⊗ₖ B₂) * X * star (A₂ ⊗ₖ B₂)) * star Ω) * star (A₁ ⊗ₖ B₁) := by
    intro X
    rw [hdec, star_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, one_smul, star_mul,
      Matrix.mul_assoc]
  have hprod : ∀ j : Fin 3, ∃ T V : Matrix (Fin 2) (Fin 2) ℂ,
      Ω * (((A₂ * R) * sigma j * star (A₂ * R)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Ω =
        T ⊗ₖ V := by
    intro j
    obtain ⟨T, V, -, -, hTV⟩ := hLR j
    refine ⟨star A₁ * T * A₁, star B₁ * V * B₁, ?_⟩
    have hinner : (A₂ ⊗ₖ B₂) * ((R * sigma j * star R) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        star (A₂ ⊗ₖ B₂) =
          ((A₂ * R) * sigma j * star (A₂ * R)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hstar : star (A₂ ⊗ₖ B₂) = star A₂ ⊗ₖ star B₂ := by
        rw [star_eq_conjTranspose, conjTranspose_kronecker]; rfl
      rw [hstar, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        mem_unitaryGroup_iff.mp hB₂, star_mul]
      simp only [Matrix.mul_assoc]
    rw [hU1, hinner] at hTV
    have hAA : star (A₁ ⊗ₖ B₁) * (A₁ ⊗ₖ B₁) = 1 :=
      mem_unitaryGroup_iff'.mp (kronecker_mem_unitaryGroup hA₁ hB₁)
    calc Ω * (((A₂ * R) * sigma j * star (A₂ * R)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Ω
        = star (A₁ ⊗ₖ B₁) * ((A₁ ⊗ₖ B₁) * (Ω * (((A₂ * R) * sigma j * star (A₂ * R)) ⊗ₖ
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star Ω) * star (A₁ ⊗ₖ B₁)) * (A₁ ⊗ₖ B₁) := by
          simp only [← Matrix.mul_assoc]
          rw [hAA, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
          rw [mem_unitaryGroup_iff'.mp (kronecker_mem_unitaryGroup hA₁ hB₁), Matrix.mul_one]
      _ = (star A₁ * T * A₁) ⊗ₖ (star B₁ * V * B₁) := by
          have hstar : star (A₁ ⊗ₖ B₁) = star A₁ ⊗ₖ star B₁ := by
            rw [star_eq_conjTranspose, conjTranspose_kronecker]; rfl
          rw [hTV, hstar, ← mul_kronecker_mul, ← mul_kronecker_mul]
  obtain ⟨ha, hb, hc⟩ := exp_eight_of_products (mul_mem hA₂ hR) hprod
  refine ⟨a, b, c, e • A₁, B₁, A₂, B₂, ha, hb, hc, ?_, hB₁, hA₂, hB₂, ?_⟩
  · rw [mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, he, one_smul,
      mem_unitaryGroup_iff'.mp hA₁]
  · rw [hdec, smul_kronecker, Matrix.smul_mul, Matrix.smul_mul]

/-- **[GC, Lemma 1], hard direction**: every `U ∈ L` is locally equivalent to a
two-qubit Clifford gate, `U = (L₁ ⊗ M₁) C (L₂ ⊗ M₂)`. -/
theorem clifford_of_classL {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hL : ClassL U) :
    ∃ (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (L₁ M₁ L₂ M₂ : Matrix (Fin 2) (Fin 2) ℂ),
      C ∈ unitaryGroup _ ℂ ∧ IsTwoQubitClifford C ∧ L₁ ∈ unitaryGroup (Fin 2) ℂ ∧
        M₁ ∈ unitaryGroup (Fin 2) ℂ ∧ L₂ ∈ unitaryGroup (Fin 2) ℂ ∧
          M₂ ∈ unitaryGroup (Fin 2) ℂ ∧ U = (L₁ ⊗ₖ M₁) * C * (L₂ ⊗ₖ M₂) := by
  obtain ⟨a, b, c, L₁, M₁, L₂, M₂, ha, hb, hc, h₁, h₂, h₃, h₄, rfl⟩ :=
    exists_cartan_of_classL hU hL
  exact ⟨cartanCore a b c, L₁, M₁, L₂, M₂, cartanCore_mem_unitaryGroup a b c,
    isTwoQubitClifford_cartanCore ha hb hc, h₁, h₂, h₃, h₄, rfl⟩

/-- **[GC, Lemma 1]** (`Lem:1`): a two-qubit unitary lies in `L` if and only if it
is locally equivalent to a two-qubit Clifford gate. -/
theorem classL_iff_locally_clifford {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) :
    ClassL U ↔ ∃ (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (L₁ M₁ L₂ M₂ : Matrix (Fin 2) (Fin 2) ℂ),
      C ∈ unitaryGroup _ ℂ ∧ IsTwoQubitClifford C ∧ L₁ ∈ unitaryGroup (Fin 2) ℂ ∧
        M₁ ∈ unitaryGroup (Fin 2) ℂ ∧ L₂ ∈ unitaryGroup (Fin 2) ℂ ∧
          M₂ ∈ unitaryGroup (Fin 2) ℂ ∧ U = (L₁ ⊗ₖ M₁) * C * (L₂ ⊗ₖ M₂) := by
  refine ⟨clifford_of_classL hU, ?_⟩
  rintro ⟨C, L₁, M₁, L₂, M₂, hC, hCl, hL₁, hM₁, hL₂, hM₂, rfl⟩
  exact classL_of_clifford hC hCl hL₁ hM₁ hL₂ hM₂

/-! ## Choi entropies of class `L` -/

theorem cos_sq_mem_of_exp {θ : ℝ} (h : exp (((8 * θ : ℝ) : ℂ) * I) = 1) :
    Real.cos θ ^ 2 = 0 ∨ Real.cos θ ^ 2 = 1 / 2 ∨ Real.cos θ ^ 2 = 1 := by
  rw [Real.cos_sq θ]
  rcases cos_sin_two_mul_of_exp h with ⟨h1 | h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num

theorem cartanWeight_eq (a b c : ℝ) :
    cartanWeight a b c 0 = Real.cos a ^ 2 * Real.cos b ^ 2 * Real.cos c ^ 2 +
        (1 - Real.cos a ^ 2) * (1 - Real.cos b ^ 2) * (1 - Real.cos c ^ 2) ∧
      cartanWeight a b c 1 = (1 - Real.cos a ^ 2) * Real.cos b ^ 2 * Real.cos c ^ 2 +
        Real.cos a ^ 2 * (1 - Real.cos b ^ 2) * (1 - Real.cos c ^ 2) ∧
      cartanWeight a b c 2 = Real.cos a ^ 2 * (1 - Real.cos b ^ 2) * Real.cos c ^ 2 +
        (1 - Real.cos a ^ 2) * Real.cos b ^ 2 * (1 - Real.cos c ^ 2) ∧
      cartanWeight a b c 3 = Real.cos a ^ 2 * Real.cos b ^ 2 * (1 - Real.cos c ^ 2) +
        (1 - Real.cos a ^ 2) * (1 - Real.cos b ^ 2) * Real.cos c ^ 2 := by
  have ha : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := Real.sin_sq a
  have hb : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := Real.sin_sq b
  have hc : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := Real.sin_sq c
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cartanWeight, ha, hb, hc]

theorem negMulLog_half : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]; ring

theorem negMulLog_quarter : Real.negMulLog (1 / 4) = Real.log 2 / 2 := by
  rw [Real.negMulLog, show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast; ring

theorem negMulLog_two_inv : Real.negMulLog 2⁻¹ = Real.log 2 / 2 := by
  rw [← negMulLog_half]; norm_num

theorem negMulLog_four_inv : Real.negMulLog 4⁻¹ = Real.log 2 / 2 := by
  rw [← negMulLog_quarter]; norm_num

/-- The Shannon entropy (nats) of the Cartan weights when `cos²a, cos²b, cos²c ∈ {0, 1/2, 1}`
is `0`, `log 2` or `2 log 2`. -/
theorem cartan_entropy_mem {x y z : ℝ} (hx : x = 0 ∨ x = 1 / 2 ∨ x = 1)
    (hy : y = 0 ∨ y = 1 / 2 ∨ y = 1) (hz : z = 0 ∨ z = 1 / 2 ∨ z = 1) :
    let T := Real.negMulLog (x * y * z + (1 - x) * (1 - y) * (1 - z)) +
      Real.negMulLog ((1 - x) * y * z + x * (1 - y) * (1 - z)) +
      Real.negMulLog (x * (1 - y) * z + (1 - x) * y * (1 - z)) +
      Real.negMulLog (x * y * (1 - z) + (1 - x) * (1 - y) * z)
    T = 0 ∨ T = Real.log 2 ∨ T = 2 * Real.log 2 := by
  intro T
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; right; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]; ring
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · right; left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]
  · left; simp only [T]; norm_num [negMulLog_half, negMulLog_quarter,
      negMulLog_two_inv, negMulLog_four_inv, Real.negMulLog_zero, Real.negMulLog_one]

/-- The Choi entropy of a member of class `L` is
`0`, `1` or `2` bits. -/
theorem choiEntropy_classL {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (hL : ClassL U) :
    choiEntropy U = 0 ∨ choiEntropy U = 1 ∨ choiEntropy U = 2 := by
  obtain ⟨a, b, c, L₁, M₁, L₂, M₂, ha, hb, hc, h₁, h₂, h₃, h₄, rfl⟩ :=
    exists_cartan_of_classL hU hL
  obtain ⟨w0, w1, w2, w3⟩ := cartanWeight_eq a b c
  rw [choiEntropy_local _ h₁ h₂ h₃ h₄, choiEntropy_cartanCore, Fin.sum_univ_four, w0, w1, w2, w3]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rcases cartan_entropy_mem (cos_sq_mem_of_exp ha) (cos_sq_mem_of_exp hb)
    (cos_sq_mem_of_exp hc) with h | h | h
  · left; rw [h, zero_div]
  · right; left; rw [h, div_self h2]
  · right; right; rw [h, mul_div_assoc, div_self h2, mul_one]

end LemmaOne

/-! ## Clifford gates in Wakakuwa–Soeda–Murao form -/

section CliffordForm

/-- The Pauli error basis `X^a Z^b` consists of Paulis up to phases. -/
theorem pauliW_eq_smul (s : Fin 2 × Fin 2) : ∃ (c : ℂ) (k : Fin 4), pauliW s = c • pauliFam k := by
  obtain ⟨a, b⟩ := s
  fin_cases a <;> fin_cases b
  · exact ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliW, pauliFam]⟩
  · exact ⟨1, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliW, pauliFam, pauliZ]⟩
  · exact ⟨1, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliW, pauliFam, pauliX]⟩
  · exact ⟨-I, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliW, pauliFam, pauliY]⟩

/-- **Two-qubit Clifford gates are generalized Clifford gates** for the Pauli basis
(Wakakuwa–Soeda–Murao's condition `U (W_s ⊗ W_t) = c (P ⊗ Q) U`). -/
theorem isCliffordForm_of_twoQubitClifford {C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hC : C ∈ unitaryGroup _ ℂ) (hCl : IsTwoQubitClifford C) :
    IsCliffordForm pauliBasis pauliBasis C := by
  intro s t
  obtain ⟨c₁, k, hk⟩ := pauliW_eq_smul s
  obtain ⟨c₂, l, hl⟩ := pauliW_eq_smul t
  obtain ⟨c, k', l', h⟩ := hCl k l
  refine ⟨c₁ * c₂ * c, pauliFam k', pauliFam l', pauliFam_mem_unitaryGroup k',
    pauliFam_mem_unitaryGroup l', ?_⟩
  change C * (pauliW s ⊗ₖ pauliW t) = _
  have hCC : star C * C = 1 := mem_unitaryGroup_iff'.mp hC
  calc C * (pauliW s ⊗ₖ pauliW t) = (c₁ * c₂) • (C * (pauliFam k ⊗ₖ pauliFam l) * star C * C) := by
        rw [hk, hl, smul_kronecker, kronecker_smul, smul_smul, Matrix.mul_smul,
          Matrix.mul_assoc _ (star C), hCC, Matrix.mul_one]
    _ = _ := by rw [h, Matrix.smul_mul, smul_smul]

end CliffordForm

end NLQC.Papers.GonzalesChitambar
