module

public import NLQC.Core.Entropy.Information
public import NLQC.Math.LinearAlgebra.TraceDistance

@[expose] public section

/-!
# Continuity of conditional entropy and mutual information

The Alicki–Fannes–Winter bound (A. Winter, *Tight uniform continuity bounds for
quantum entropies*, Commun. Math. Phys. 347 (2016), Lemma 2), proved from
strong subadditivity for our matrices (bits):

* `vonNeumannEntropy_diagonal`, `vonNeumannEntropy_cq`: entropy of a diagonal
  state and of a binary classical–quantum state
  `p |0⟩⟨0| ⊗ ρ + (1 − p) |1⟩⟨1| ⊗ σ`;
* `vonNeumannEntropy_mix_ge`, `vonNeumannEntropy_mix_le`, `condEnt_mix_ge`,
  `condEnt_mix_le`: concavity and almost-convexity (up to the binary entropy
  `h(p)`) of the entropy and of the conditional entropy `H(A|B)`;
* `exists_sub_eq_smul`: Jordan decomposition `ρ − σ = t (Δ₊ − Δ₋)` for any
  `t ≥ ‖ρ − σ‖₁/2`;
* `afw_aux`, `condEnt_sub_le`: the AFW argument,
  `H(A|B)_ρ − H(A|B)_σ ≤ 2 t log₂ |A| + g(t)` with
  `g(t) = (1 + t) h(t/(1 + t))` (`afwG`, closed form `afwG_eq`; concave and
  monotone on `[0, ∞)`: `concaveOn_afwG`, `monotoneOn_afwG`);
* `abs_qmi_sub_le`: `|I(Q : X)_ρ − I(Q : X)_σ| ≤ 3 t log₂ |Q| + 2 g(t)`.

Nothing is imported from Lean-QIT; the argument follows Winter's paper.
-/

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math
open scoped Kronecker ComplexOrder

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ## Spectral facts -/

theorem isHermitian_apply_eq_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) (i j : n) :
    A i j = ∑ k, (hA.eigenvectorUnitary : Matrix n n ℂ) i k * (hA.eigenvalues k : ℂ) *
      star ((hA.eigenvectorUnitary : Matrix n n ℂ) j k) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  simp [Matrix.mul_apply, diagonal_apply, Matrix.star_apply]

theorem isHermitian_sum_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((∑ k, hA.eigenvalues k : ℝ) : ℂ) = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  push_cast
  rfl

/-- Entropy of a diagonal state: `S(diag d) = H(d)` in bits. -/
theorem vonNeumannEntropy_diagonal {d : n → ℝ} (_h0 : ∀ i, 0 ≤ d i) (_h1 : ∑ i, d i = 1) :
    NLQC.Math.vonNeumannEntropy (diagonal fun i => (d i : ℂ)) =
      (∑ i, Real.negMulLog (d i)) / Real.log 2 := by
  have hd : (diagonal fun i => (d i : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  rw [vonNeumannEntropy_eq_matrix hd]
  have h := Matrix.vonNeumannEntropy_diagonal (𝕜 := ℂ) d
  exact congrArg (· / Real.log 2) h

/-! ## Binary classical–quantum states -/

/-- `p |0⟩⟨0| ⊗ ρ + (1 − p) |1⟩⟨1| ⊗ σ`. -/
def cq (p : ℝ) (ρ σ : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  of fun i j => if i.1 = j.1 then
    (if i.1 = 0 then (p : ℂ) * ρ i.2 j.2 else ((1 - p : ℝ) : ℂ) * σ i.2 j.2) else 0

/-- The binary entropy in bits. -/
noncomputable def binEnt (p : ℝ) : ℝ := (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2

/-- The block-diagonal unitary `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ V`. -/
def blockDiag (U V : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  of fun i j => if i.1 = j.1 then (if i.1 = 0 then U i.2 j.2 else V i.2 j.2) else 0

theorem blockDiag_isometry {U V : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (blockDiag U V)ᴴ * blockDiag U V = 1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  have hU' := congrFun (congrFun hU a) b
  have hV' := congrFun (congrFun hV a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at hU' hV'
  simp only [conjTranspose_apply, Complex.star_def] at hU' hV'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl <;>
    simp [blockDiag, conjTranspose_apply, Fintype.sum_prod_type, hU', hV']

theorem cq_eq_conj {p : ℝ} {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    cq p ρ σ = blockDiag (hρ.eigenvectorUnitary : Matrix n n ℂ) (hσ.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i : Fin 2 × n => ((if i.1 = 0 then p * hρ.eigenvalues i.2
        else (1 - p) * hσ.eigenvalues i.2 : ℝ) : ℂ)) *
      (blockDiag (hρ.eigenvectorUnitary : Matrix n n ℂ) (hσ.eigenvectorUnitary : Matrix n n ℂ))ᴴ := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.mul_apply]
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
  · simp [cq, blockDiag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      diagonal_apply, isHermitian_apply_eq_sum hρ a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [cq, blockDiag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      diagonal_apply]
  · simp [cq, blockDiag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      diagonal_apply]
  · simp [cq, blockDiag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      diagonal_apply, isHermitian_apply_eq_sum hσ a b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem IsDensity.sum_eigenvalues {ρ : Matrix n n ℂ} (h : IsDensity ρ) :
    ∑ k, h.psd.isHermitian.eigenvalues k = 1 := by
  have := isHermitian_sum_eigenvalues h.psd.isHermitian
  rw [h.trace_eq] at this
  exact_mod_cast this

/-- The eigenvalue vector of a binary classical–quantum state. -/
noncomputable def cqEigen (p : ℝ) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    Fin 2 × n → ℝ := fun i => if i.1 = 0 then p * hρ.psd.isHermitian.eigenvalues i.2
    else (1 - p) * hσ.psd.isHermitian.eigenvalues i.2

theorem cqEigen_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (i : Fin 2 × n) : 0 ≤ cqEigen p hρ hσ i := by
  obtain ⟨x, a⟩ := i
  fin_cases x
  · exact mul_nonneg hp0 (hρ.psd.eigenvalues_nonneg a)
  · exact mul_nonneg (by linarith) (hσ.psd.eigenvalues_nonneg a)

theorem sum_cqEigen (p : ℝ) {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ∑ i, cqEigen p hρ hσ i = 1 := by
  simp only [cqEigen, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true,
    one_ne_zero, ite_false, ← Finset.mul_sum, hρ.sum_eigenvalues, hσ.sum_eigenvalues]
  ring

theorem isDensity_diagonal {d : n → ℝ} (h0 : ∀ i, 0 ≤ d i) (h1 : ∑ i, d i = 1) :
    IsDensity (diagonal fun i => (d i : ℂ)) := by
  refine ⟨posSemidef_diagonal_iff.mpr fun i => ?_, ?_⟩
  · exact_mod_cast h0 i
  · rw [trace_diagonal]; exact_mod_cast h1

theorem cq_eq_conj' {p : ℝ} {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    cq p ρ σ = blockDiag (hρ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
      (hσ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun i => (cqEigen p hρ hσ i : ℂ)) *
      (blockDiag (hρ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
        (hσ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ))ᴴ := by
  rw [cq_eq_conj hρ.psd.isHermitian hσ.psd.isHermitian]
  rfl

theorem blockDiag_eigen_isometry {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (blockDiag (hρ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
      (hσ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ))ᴴ *
      blockDiag (hρ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
        (hσ.psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  blockDiag_isometry (mem_unitaryGroup_iff'.mp hρ.psd.isHermitian.eigenvectorUnitary.2)
    (mem_unitaryGroup_iff'.mp hσ.psd.isHermitian.eigenvectorUnitary.2)

/-- **Entropy of a binary classical–quantum state**:
`S(p |0⟩⟨0| ⊗ ρ + (1 − p) |1⟩⟨1| ⊗ σ) = h(p) + p S(ρ) + (1 − p) S(σ)`. -/
theorem vonNeumannEntropy_cq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    vonNeumannEntropy (cq p ρ σ) =
      binEnt p + p * vonNeumannEntropy ρ + (1 - p) * vonNeumannEntropy σ := by
  have h0 := cqEigen_nonneg hp0 hp1 hρ hσ
  have h1 := sum_cqEigen p hρ hσ
  rw [cq_eq_conj' hρ hσ, vonNeumannEntropy_conj_isometry (isDensity_diagonal h0 h1)
    (blockDiag_eigen_isometry hρ hσ), vonNeumannEntropy_diagonal h0 h1,
    vonNeumannEntropy_of_isHermitian hρ.psd.isHermitian,
    vonNeumannEntropy_of_isHermitian hσ.psd.isHermitian]
  simp only [cqEigen, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero,
    ite_false, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hρ.sum_eigenvalues, hσ.sum_eigenvalues, binEnt]
  ring

theorem IsDensity.cq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) : IsDensity (cq p ρ σ) := by
  rw [cq_eq_conj' hρ hσ]
  exact (isDensity_diagonal (cqEigen_nonneg hp0 hp1 hρ hσ) (sum_cqEigen p hρ hσ)).conj_isometry
    (blockDiag_eigen_isometry hρ hσ)

section Conditional

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The conditional entropy `H(A|B) = S(AB) − S(B)` (bits). -/
noncomputable def condEnt (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vonNeumannEntropy ρ - vonNeumannEntropy (ptraceA a b ρ)

/-- The mixture `p ρ + (1 − p) σ`. -/
def mix (p : ℝ) (ρ σ : Matrix n n ℂ) : Matrix n n ℂ := (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ

omit [DecidableEq n] in
theorem IsDensity.mix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) : IsDensity (mix p ρ σ) := by
  refine ⟨?_, ?_⟩
  · have h1 : (0 : ℂ) ≤ (p : ℂ) := by exact_mod_cast hp0
    have h2 : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := by exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - p)
    exact (hρ.psd.smul h1).add (hσ.psd.smul h2)
  · simp only [NLQC.Entropy.mix, trace_add, trace_smul, hρ.trace_eq, hσ.trace_eq, smul_eq_mul]
    push_cast; ring

/-- `a × (b × X) ≃ X × (a × b)`: the classical register moved to the end. -/
def cqArrange (a b : Type*) : a × (b × Fin 2) ≃ Fin 2 × (a × b) where
  toFun x := (x.2.2, (x.1, x.2.1))
  invFun y := (y.2.1, (y.2.2, y.1))
  left_inv := by rintro ⟨_, _, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem ptraceA_cqArrange (p : ℝ) (ρ σ : Matrix (a × b) (a × b) ℂ) :
    ptraceA a (b × Fin 2) ((cq p ρ σ).submatrix (cqArrange a b) (cqArrange a b)) =
      (cq p (ptraceA a b ρ) (ptraceA a b σ)).submatrix (Equiv.prodComm b (Fin 2))
        (Equiv.prodComm b (Fin 2)) := by
  ext ⟨y, x⟩ ⟨y', x'⟩
  by_cases h : x = x'
  · subst h
    fin_cases x <;> simp [cq, cqArrange, Finset.mul_sum]
  · simp [cq, cqArrange, h]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
omit [DecidableEq n] in
theorem ptraceB_cqArrange (p : ℝ) (ρ σ : Matrix (a × b) (a × b) ℂ) :
    ptraceB (a × b) (Fin 2) (((cq p ρ σ).submatrix (cqArrange a b) (cqArrange a b)).submatrix
      (Equiv.prodAssoc a b (Fin 2)) (Equiv.prodAssoc a b (Fin 2))) = mix p ρ σ := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [cq, cqArrange, mix, Fin.sum_univ_two]

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem ptraceB_ptraceA_cqArrange (p : ℝ) (ρ σ : Matrix (a × b) (a × b) ℂ) :
    ptraceB b (Fin 2) (ptraceA a (b × Fin 2) ((cq p ρ σ).submatrix (cqArrange a b)
      (cqArrange a b))) = ptraceA a b (mix p ρ σ) := by
  ext y y'
  simp only [ptraceB_apply, ptraceA_apply, submatrix_apply, cqArrange, Equiv.coe_fn_mk, cq,
    of_apply, mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Fin.isValue, ite_true, one_ne_zero, ite_false, Finset.sum_add_distrib]

/-- Strong subadditivity for a classical–quantum state: conditioning on the
classical register lowers the conditional entropy. -/
theorem ssa_cq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix (a × b) (a × b) ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    vonNeumannEntropy (cq p ρ σ) + vonNeumannEntropy (ptraceA a b (mix p ρ σ)) ≤
      vonNeumannEntropy (mix p ρ σ) +
        vonNeumannEntropy (cq p (ptraceA a b ρ) (ptraceA a b σ)) := by
  have hcq := hρ.cq hp0 hp1 hσ
  have hΩ := hcq.submatrix (cqArrange a b)
  have h := vonNeumannEntropy_ssa hΩ
  rw [ptraceB_ptraceA_cqArrange, ptraceB_cqArrange, ptraceA_cqArrange,
    vonNeumannEntropy_submatrix hcq, vonNeumannEntropy_submatrix (hρ.ptraceA.cq hp0 hp1 hσ.ptraceA)]
    at h
  exact h

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
theorem ptraceA_mix (p : ℝ) (ρ σ : Matrix (a × b) (a × b) ℂ) :
    ptraceA a b (mix p ρ σ) = mix p (ptraceA a b ρ) (ptraceA a b σ) := by
  ext y y'
  simp [mix, Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype a] [DecidableEq a] [DecidableEq b] in
theorem ptraceB_mix (p : ℝ) (ρ σ : Matrix (a × b) (a × b) ℂ) :
    ptraceB a b (mix p ρ σ) = mix p (ptraceB a b ρ) (ptraceB a b σ) := by
  ext y y'
  simp [mix, Finset.sum_add_distrib, Finset.mul_sum]

end Conditional

/-! ## Concavity and almost-convexity of the entropy -/

omit [Fintype n] [DecidableEq n] in
theorem ptraceA_cq (p : ℝ) (ρ σ : Matrix n n ℂ) : ptraceA (Fin 2) n (cq p ρ σ) = mix p ρ σ := by
  ext i j
  simp [cq, mix, Fin.sum_univ_two]

omit [DecidableEq n] in
theorem ptraceB_cq (p : ℝ) {ρ σ : Matrix n n ℂ} (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    ptraceB (Fin 2) n (cq p ρ σ) = diagonal fun i => ((![p, 1 - p] i : ℝ) : ℂ) := by
  have hρ' : ∑ k, ρ k k = 1 := hρ
  have hσ' : ∑ k, σ k k = 1 := hσ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cq, ← Finset.mul_sum, hρ', hσ']

theorem vonNeumannEntropy_binary {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    vonNeumannEntropy (diagonal fun i : Fin 2 => ((![p, 1 - p] i : ℝ) : ℂ)) = binEnt p := by
  rw [vonNeumannEntropy_diagonal (fun i => by fin_cases i <;> simp [hp0, hp1]) (by simp),
    binEnt, Fin.sum_univ_two]
  rfl

theorem binEnt_one_sub (p : ℝ) : binEnt (1 - p) = binEnt p := by
  rw [binEnt, binEnt, sub_sub_cancel, add_comm]

theorem binEnt_zero : binEnt 0 = 0 := by simp [binEnt]

theorem binEnt_one : binEnt 1 = 0 := by simp [binEnt]

omit [Fintype n] [DecidableEq n] in
theorem mix_one (ρ σ : Matrix n n ℂ) : mix 1 ρ σ = ρ := by simp [mix]

omit [Fintype n] [DecidableEq n] in
theorem mix_zero (ρ σ : Matrix n n ℂ) : mix 0 ρ σ = σ := by simp [mix]

omit [Fintype n] [DecidableEq n] in
theorem mix_cq_one_zero (p : ℝ) (ρ σ : Matrix n n ℂ) :
    mix p (cq 1 ρ ρ) (cq 0 σ σ) = cq p ρ σ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  fin_cases x <;> fin_cases y <;> simp [mix, cq]

/-- **Concavity of the entropy**: `p S(ρ) + (1 − p) S(σ) ≤ S(p ρ + (1 − p) σ)`. -/
theorem vonNeumannEntropy_mix_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    p * vonNeumannEntropy ρ + (1 - p) * vonNeumannEntropy σ ≤ vonNeumannEntropy (mix p ρ σ) := by
  have h := vonNeumannEntropy_subadditive (hρ.cq hp0 hp1 hσ)
  rw [vonNeumannEntropy_cq hp0 hp1 hρ hσ, ptraceB_cq p hρ.trace_eq hσ.trace_eq, ptraceA_cq,
    vonNeumannEntropy_binary hp0 hp1] at h
  linarith

/-- **Almost-convexity of the entropy**:
`S(p ρ + (1 − p) σ) ≤ h(p) + p S(ρ) + (1 − p) S(σ)`. -/
theorem vonNeumannEntropy_mix_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix n n ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    vonNeumannEntropy (mix p ρ σ) ≤
      binEnt p + p * vonNeumannEntropy ρ + (1 - p) * vonNeumannEntropy σ := by
  have h1 := hρ.cq zero_le_one le_rfl hρ
  have h0 := hσ.cq le_rfl zero_le_one hσ
  have h := ssa_cq hp0 hp1 h1 h0
  simp only [mix_cq_one_zero, ptraceA_cq, mix_one, mix_zero] at h
  rw [vonNeumannEntropy_cq hp0 hp1 h1 h0, vonNeumannEntropy_cq zero_le_one le_rfl hρ hρ,
    vonNeumannEntropy_cq le_rfl zero_le_one hσ hσ, vonNeumannEntropy_cq hp0 hp1 hρ hσ,
    binEnt_one, binEnt_zero] at h
  linarith

/-! ## Jordan decomposition -/

private theorem posPart_sub_negPart (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

private theorem posPart_add_negPart (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring

private theorem trace_unitary_conj {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (D : Matrix n n ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- A traceless Hermitian matrix is `P₊ − P₋` with positive semidefinite parts of
trace `‖A‖₁/2`. -/
theorem exists_jordan {A : Matrix n n ℂ} (hA : A.IsHermitian) (h0 : A.trace = 0) :
    ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ A = P - Q ∧
      P.trace = ((NLQC.traceNorm A / 2 : ℝ) : ℂ) ∧
        Q.trace = ((NLQC.traceNorm A / 2 : ℝ) : ℂ) := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  set l := hA.eigenvalues
  have hspec : A = U * diagonal (fun k => (l k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hsum : ∑ k, l k = 0 := by
    have := isHermitian_sum_eigenvalues hA
    rw [h0] at this
    exact_mod_cast this
  have hnorm : NLQC.traceNorm A = ∑ k, |l k| := NLQC.IsHermitian.traceNorm_eq A hA
  have hpos : ∑ k, max (l k) 0 = NLQC.traceNorm A / 2 := by
    rw [hnorm, ← Finset.sum_congr rfl fun k _ => posPart_add_negPart (l k), Finset.sum_add_distrib]
    have := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => posPart_sub_negPart (l k)
    rw [Finset.sum_sub_distrib, hsum] at this
    linarith
  have hneg : ∑ k, max (-l k) 0 = NLQC.traceNorm A / 2 := by
    have := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => posPart_sub_negPart (l k)
    rw [Finset.sum_sub_distrib, hsum] at this
    linarith
  refine ⟨U * diagonal (fun k => ((max (l k) 0 : ℝ) : ℂ)) * Uᴴ,
    U * diagonal (fun k => ((max (-l k) 0 : ℝ) : ℂ)) * Uᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast le_max_right _ _)
      |>.mul_mul_conjTranspose_same U
  · exact (posSemidef_diagonal_iff.mpr fun k => by exact_mod_cast le_max_right _ _)
      |>.mul_mul_conjTranspose_same U
  · rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub, hspec]
    congr 3
    ext k
    rw [← Complex.ofReal_sub, posPart_sub_negPart]
  · rw [trace_unitary_conj hU, trace_diagonal, ← hpos]
    push_cast
    rfl
  · rw [trace_unitary_conj hU, trace_diagonal, ← hneg]
    push_cast
    rfl

/-- **Jordan decomposition of a difference of states**: for `t ≥ ‖ρ − σ‖₁/2`,
`ρ − σ = t (Δ₊ − Δ₋)` with states `Δ₊`, `Δ₋`. -/
theorem exists_sub_eq_smul {ρ σ : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) {t : ℝ}
    (ht : NLQC.traceNorm (ρ - σ) / 2 ≤ t) :
    ∃ Δp Δm : Matrix n n ℂ, IsDensity Δp ∧ IsDensity Δm ∧ ρ - σ = (t : ℂ) • (Δp - Δm) := by
  have hA : (ρ - σ).IsHermitian := hρ.psd.isHermitian.sub hσ.psd.isHermitian
  have h0 : (ρ - σ).trace = 0 := by rw [trace_sub, hρ.trace_eq, hσ.trace_eq, sub_self]
  have hT := NLQC.traceNorm_nonneg (ρ - σ)
  rcases (show 0 ≤ t by linarith).eq_or_lt with ht0 | ht0
  · subst ht0
    refine ⟨ρ, ρ, hρ, hρ, ?_⟩
    ext i j
    have := (norm_entry_le_traceNorm (ρ - σ) i j).trans
      (show NLQC.traceNorm (ρ - σ) ≤ 0 by linarith)
    simp only [Complex.ofReal_zero, zero_smul, Matrix.zero_apply]
    exact norm_le_zero_iff.mp this
  obtain ⟨P, Q, hP, hQ, hPQ, htrP, htrQ⟩ := exists_jordan hA h0
  set t₀ := NLQC.traceNorm (ρ - σ) / 2
  have hc0 : (0 : ℂ) ≤ ((1 / t : ℝ) : ℂ) := by exact_mod_cast (one_div_pos.mpr ht0).le
  have hc1 : (0 : ℂ) ≤ ((1 - t₀ / t : ℝ) : ℂ) := by
    have : t₀ / t ≤ 1 := (div_le_one ht0).mpr ht
    exact_mod_cast (by linarith : (0 : ℝ) ≤ 1 - t₀ / t)
  have htr : ∀ R : Matrix n n ℂ, R.trace = ((t₀ : ℝ) : ℂ) →
      (((1 / t : ℝ) : ℂ) • R + ((1 - t₀ / t : ℝ) : ℂ) • ρ).trace = 1 := by
    intro R hR
    rw [trace_add, trace_smul, trace_smul, hR, hρ.trace_eq, smul_eq_mul, smul_eq_mul, mul_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    norm_num
    field_simp
    ring
  refine ⟨((1 / t : ℝ) : ℂ) • P + ((1 - t₀ / t : ℝ) : ℂ) • ρ,
    ((1 / t : ℝ) : ℂ) • Q + ((1 - t₀ / t : ℝ) : ℂ) • ρ,
    ⟨(hP.smul hc0).add (hρ.psd.smul hc1), htr P htrP⟩,
    ⟨(hQ.smul hc0).add (hρ.psd.smul hc1), htr Q htrQ⟩, ?_⟩
  rw [add_sub_add_right_eq_sub, ← smul_sub, smul_smul, ← hPQ, ← Complex.ofReal_mul,
    mul_one_div_cancel ht0.ne', Complex.ofReal_one, one_smul]

section Conditional

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Concavity of the conditional entropy** (strong subadditivity). -/
theorem condEnt_mix_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix (a × b) (a × b) ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    p * condEnt ρ + (1 - p) * condEnt σ ≤ condEnt (mix p ρ σ) := by
  have h := ssa_cq hp0 hp1 hρ hσ
  rw [vonNeumannEntropy_cq hp0 hp1 hρ hσ,
    vonNeumannEntropy_cq hp0 hp1 hρ.ptraceA hσ.ptraceA] at h
  unfold condEnt
  linarith

/-- **Almost-convexity of the conditional entropy**:
`H(A|B)_{p ρ + (1 − p) σ} ≤ h(p) + p H(A|B)_ρ + (1 − p) H(A|B)_σ`. -/
theorem condEnt_mix_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ σ : Matrix (a × b) (a × b) ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    condEnt (mix p ρ σ) ≤ binEnt p + p * condEnt ρ + (1 - p) * condEnt σ := by
  have h1 := vonNeumannEntropy_mix_le hp0 hp1 hρ hσ
  have h2 := vonNeumannEntropy_mix_ge hp0 hp1 hρ.ptraceA hσ.ptraceA
  rw [← ptraceA_mix] at h2
  unfold condEnt
  linarith

end Conditional

/-! ## Entropy bounds -/

theorem vonNeumannEntropy_nonneg {ρ : Matrix n n ℂ} (h : IsDensity ρ) :
    0 ≤ NLQC.Math.vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_two h.psd.isHermitian]
  exact h.isDensityMatrix.vonNeumannEntropyTwo_nonneg

/-- `S(ρ) ≤ log₂ d`. -/
theorem vonNeumannEntropy_le_log {ρ : Matrix n n ℂ} (h : IsDensity ρ) :
    NLQC.Math.vonNeumannEntropy ρ ≤ (Real.log (Fintype.card n) / Real.log 2) := by
  rw [vonNeumannEntropy_eq_matrix h.psd.isHermitian]
  exact div_le_div_of_nonneg_right (h.psd.vonNeumannEntropy_le_log_card h.trace_eq)
    (Real.log_pos one_lt_two).le

/-- **Araki–Lieb**: `|S(A) − S(B)| ≤ S(AB)` (via purification and subadditivity). -/
theorem vonNeumannEntropy_arakiLieb {ρ : Matrix (m × n) (m × n) ℂ} (h : IsDensity ρ) :
    |NLQC.Math.vonNeumannEntropy (ptraceB m n ρ) - NLQC.Math.vonNeumannEntropy (ptraceA m n ρ)| ≤
      NLQC.Math.vonNeumannEntropy ρ := by
  obtain ⟨V, hV, hVtr⟩ := h.psd.exists_purification
  set ψ : (m × n) × (m × n) → ℂ := fun x => V x ()
  have hVV : V * Vᴴ = vecMulVec ψ (star ψ) := by
    ext i j; simp [Matrix.mul_apply, vecMulVec_apply, ψ]
  have hψ : IsUnitVector ψ := by
    have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [← hVV, hVtr, h.trace_eq]
    have h1 : (vecMulVec ψ (star ψ)).trace = ((∑ x, Complex.normSq (ψ x) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply, Complex.star_def,
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => Complex.mul_conj (ψ x)
    rw [h1] at htr
    exact_mod_cast htr
  -- Pure state `σ = |ψ⟩⟨ψ|` on `(m × n) × (m × n)`
  let σ : Matrix ((m × n) × (m × n)) ((m × n) × (m × n)) ℂ := vecMulVec ψ (star ψ)
  have hσ_AB : ptraceB (m × n) (m × n) σ = ρ := by
    rw [ptraceB_eq_partialTraceRight]; change (vecMulVec ψ (star ψ)).partialTraceRight = ρ
    rw [← hVV]; exact hV
  -- `S(R) = S(AB)`
  have hSR : NLQC.Math.vonNeumannEntropy (ptraceA (m × n) (m × n) σ) = NLQC.Math.vonNeumannEntropy ρ := by
    change NLQC.Math.vonNeumannEntropy (ptraceA (m × n) (m × n) (vecMulVec ψ (star ψ))) = _
    rw [vonNeumannEntropy_ptraceA_pure hψ]
    exact congrArg NLQC.Math.vonNeumannEntropy hσ_AB
  -- Reassociate `(m × n) × (m × n) ≃ m × (n × (m × n))` for `S(A) - S(B) ≤ S(AB)`
  let e1 : m × (n × (m × n)) ≃ (m × n) × (m × n) := (Equiv.prodAssoc m n (m × n)).symm
  let ψ1 : m × (n × (m × n)) → ℂ := ψ ∘ e1
  have hψ1 : IsUnitVector ψ1 := by
    unfold IsUnitVector
    rw [Fintype.sum_equiv e1 (fun x => Complex.normSq (ψ1 x)) (fun x => Complex.normSq (ψ x))
      (fun _ => rfl)]
    exact hψ
  have hσ1 : vecMulVec ψ1 (star ψ1) = σ.submatrix e1 e1 := by
    ext x y; simp [σ, ψ1, vecMulVec_apply]
  have h1_A : ptraceB m (n × (m × n)) (vecMulVec ψ1 (star ψ1)) = ptraceB m n ρ := by
    rw [← hσ_AB]; ext a a'
    simp [hσ1, e1, ptraceB_apply, Fintype.sum_prod_type]
  have h1_BR_B : ptraceB n (m × n) (ptraceA m (n × (m × n)) (vecMulVec ψ1 (star ψ1))) = ptraceA m n ρ := by
    rw [← hσ_AB]; ext b b'
    simp only [hσ1, e1, ptraceA_apply, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_symm_apply]
    exact Finset.sum_comm
  have h1_BR_R : ptraceA n (m × n) (ptraceA m (n × (m × n)) (vecMulVec ψ1 (star ψ1))) = ptraceA (m × n) (m × n) σ := by
    ext x y; simp [hσ1, e1, ptraceA_apply, Fintype.sum_prod_type]; exact Finset.sum_comm
  have h1_sub := vonNeumannEntropy_subadditive (IsDensity.vecMulVec hψ1).ptraceA
  rw [vonNeumannEntropy_ptraceA_pure hψ1, h1_A, h1_BR_B, h1_BR_R, hSR] at h1_sub
  -- Reassociate `(m × n) × (m × n) ≃ n × (m × (m × n))` for `S(B) - S(A) ≤ S(AB)`
  let e2 : n × (m × (m × n)) ≃ (m × n) × (m × n) :=
    { toFun := fun ⟨b, a, c⟩ => ((a, b), c)
      invFun := fun ⟨⟨a, b⟩, c⟩ => (b, a, c)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let ψ2 : n × (m × (m × n)) → ℂ := ψ ∘ e2
  have hψ2 : IsUnitVector ψ2 := by
    unfold IsUnitVector
    rw [Fintype.sum_equiv e2 (fun x => Complex.normSq (ψ2 x)) (fun x => Complex.normSq (ψ x))
      (fun _ => rfl)]
    exact hψ
  have hσ2 : vecMulVec ψ2 (star ψ2) = σ.submatrix e2 e2 := by
    ext x y; simp [σ, ψ2, vecMulVec_apply]
  have h2_B : ptraceB n (m × (m × n)) (vecMulVec ψ2 (star ψ2)) = ptraceA m n ρ := by
    rw [← hσ_AB]; ext b b'
    simp [hσ2, e2, ptraceA_apply, ptraceB_apply, Fintype.sum_prod_type]
  have h2_AR_A : ptraceB m (m × n) (ptraceA n (m × (m × n)) (vecMulVec ψ2 (star ψ2))) = ptraceB m n ρ := by
    rw [← hσ_AB]; ext a a'
    simp only [hσ2, e2, ptraceA_apply, ptraceB_apply, submatrix_apply]
    exact Finset.sum_comm
  have h2_AR_R : ptraceA m (m × n) (ptraceA n (m × (m × n)) (vecMulVec ψ2 (star ψ2))) = ptraceA (m × n) (m × n) σ := by
    ext x y; simp [hσ2, e2, ptraceA_apply, Fintype.sum_prod_type]
  have h2_sub := vonNeumannEntropy_subadditive (IsDensity.vecMulVec hψ2).ptraceA
  rw [vonNeumannEntropy_ptraceA_pure hψ2, h2_B, h2_AR_A, h2_AR_R, hSR] at h2_sub
  rw [abs_le]
  constructor <;> linarith

section Conditional

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- `−log₂ |A| ≤ H(A|B) ≤ log₂ |A|`. -/
theorem abs_condEnt_le {ρ : Matrix (a × b) (a × b) ℂ} (h : IsDensity ρ) :
    |condEnt ρ| ≤ (Real.log (Fintype.card a) / Real.log 2) := by
  have h1 := vonNeumannEntropy_subadditive h
  have h2 := vonNeumannEntropy_arakiLieb h
  have h3 := vonNeumannEntropy_le_log h.ptraceB
  rw [abs_le] at h2 ⊢
  unfold condEnt
  constructor <;> linarith

end Conditional

/-! ## The Alicki–Fannes–Winter bound -/

/-- `g(t) = (1 + t) h(t / (1 + t))`, the AFW correction (bits). -/
noncomputable def afwG (t : ℝ) : ℝ := (1 + t) * binEnt (t / (1 + t))

/-- `g(t) = ((1 + t) log₂(1 + t) − t log₂ t)`. -/
theorem afwG_eq {t : ℝ} (ht : 0 ≤ t) :
    afwG t = ((1 + t) * Real.log (1 + t) - t * Real.log t) / Real.log 2 := by
  have h1 : 0 < 1 + t := by linarith
  have hs : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp; ring
  rw [afwG, binEnt, hs]
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  rw [Real.negMulLog, Real.negMulLog, Real.log_div ht0.ne' h1.ne', one_div, Real.log_inv]
  field_simp
  ring

theorem afwG_zero : afwG 0 = 0 := by simp [afwG, binEnt_zero]

/-- `g(t) = (η(t) − η(1 + t)) / log 2` with `η = negMulLog`. -/
theorem afwG_eq_negMulLog {t : ℝ} (ht : 0 ≤ t) :
    afwG t = (Real.negMulLog t - Real.negMulLog (1 + t)) / Real.log 2 := by
  rw [afwG_eq ht, Real.negMulLog, Real.negMulLog]
  ring

private theorem hasDerivAt_afwG' {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => (Real.negMulLog t - Real.negMulLog (1 + t)) / Real.log 2)
      ((Real.log (1 + t) - Real.log t) / Real.log 2) t := by
  have h1 := Real.hasDerivAt_negMulLog ht.ne'
  have h2 := (Real.hasDerivAt_negMulLog (show 1 + t ≠ 0 by linarith)).comp t
    ((hasDerivAt_id t).const_add 1)
  convert (h1.sub h2).div_const (Real.log 2) using 1
  · rfl
  · ring

private theorem deriv_afwG' {t : ℝ} (ht : 0 < t) :
    deriv (fun t => (Real.negMulLog t - Real.negMulLog (1 + t)) / Real.log 2) t =
      (Real.log (1 + t) - Real.log t) / Real.log 2 :=
  (hasDerivAt_afwG' ht).deriv

private theorem continuous_afwG' :
    Continuous (fun t => (Real.negMulLog t - Real.negMulLog (1 + t)) / Real.log 2) := by
  fun_prop

/-- `g` is concave on `[0, ∞)`. -/
theorem concaveOn_afwG : ConcaveOn ℝ (Set.Ici 0) afwG := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine (AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_afwG'.continuousOn
    (fun t ht => ?_) ?_).congr fun t ht => (afwG_eq_negMulLog ht).symm
  · rw [interior_Ici] at ht
    exact (hasDerivAt_afwG' ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs t ht hst
    rw [deriv_afwG' hs, deriv_afwG' ht]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [← Real.log_div (by linarith [Set.mem_Ioi.mp ht]) (Set.mem_Ioi.mp ht).ne',
      ← Real.log_div (by linarith [Set.mem_Ioi.mp hs]) (Set.mem_Ioi.mp hs).ne']
    have hs' : 0 < s := hs
    have ht' : 0 < t := ht
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ ht' hs']
    nlinarith

/-- `g` is monotone on `[0, ∞)`. -/
theorem monotoneOn_afwG : MonotoneOn afwG (Set.Ici 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_afwG'.continuousOn
    (fun t ht => by
      rw [interior_Ici] at ht
      exact (hasDerivAt_afwG' ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [deriv_afwG' ht]
      exact div_nonneg (sub_nonneg.mpr (Real.log_le_log ht (by linarith))) hl.le)
  intro s hs t ht hst
  rw [afwG_eq_negMulLog hs, afwG_eq_negMulLog ht]
  exact h hs ht hst

omit [DecidableEq n] in
/-- The AFW argument for any functional that is concave and almost convex on
mixtures and bounded on states: `f ρ − f σ ≤ t (hi − lo) + g(t)` when
`ρ − σ = t (Δ₊ − Δ₋)`. -/
theorem afw_aux (f : Matrix n n ℂ → ℝ) {lo hi : ℝ} (hlo : ∀ ρ, IsDensity ρ → lo ≤ f ρ)
    (hhi : ∀ ρ, IsDensity ρ → f ρ ≤ hi)
    (hcave : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ ρ σ, IsDensity ρ → IsDensity σ →
      p * f ρ + (1 - p) * f σ ≤ f (mix p ρ σ))
    (hvex : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ ρ σ, IsDensity ρ → IsDensity σ →
      f (mix p ρ σ) ≤ binEnt p + p * f ρ + (1 - p) * f σ)
    {ρ σ Δp Δm : Matrix n n ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) (hp : IsDensity Δp)
    (hm : IsDensity Δm) {t : ℝ} (ht : 0 ≤ t) (h : ρ - σ = (t : ℂ) • (Δp - Δm)) :
    f ρ - f σ ≤ t * (hi - lo) + afwG t := by
  have h1 : 0 < 1 + t := by linarith
  set s := t / (1 + t) with hs
  have hs0 : 0 ≤ s := div_nonneg ht h1.le
  have hs1 : s ≤ 1 := (div_le_one h1).mpr (by linarith)
  set p := 1 - s
  have hp0 : 0 ≤ p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hps : 1 - p = s := by ring
  have hpt : p * t = s := by
    simp only [p, hs]
    field_simp
    ring
  have hω : mix p ρ Δm = mix p σ Δp := by
    have hρ' : ρ = σ + (t : ℂ) • (Δp - Δm) := by rw [← h]; abel
    subst hρ'
    simp only [mix, smul_add, smul_sub, smul_smul, hps]
    rw [← Complex.ofReal_mul, hpt]
    abel
  have c1 := hcave p hp0 hp1 ρ Δm hρ hm
  have c2 := hvex p hp0 hp1 σ Δp hσ hp
  rw [hω, hps] at c1
  rw [hps] at c2
  have c3 := hlo Δm hm
  have c4 := hhi Δp hp
  have key : p * (f ρ - f σ) ≤ binEnt p + s * (hi - lo) := by nlinarith
  have hp' : (1 + t) * p = 1 := by
    simp only [p, hs]
    field_simp
    ring
  have hs' : (1 + t) * s = t := by
    simp only [hs]
    field_simp
  calc f ρ - f σ = (1 + t) * (p * (f ρ - f σ)) := by rw [← mul_assoc, hp', one_mul]
    _ ≤ (1 + t) * (binEnt p + s * (hi - lo)) := mul_le_mul_of_nonneg_left key h1.le
    _ = t * (hi - lo) + afwG t := by
      rw [afwG, mul_add, ← mul_assoc, hs', show p = 1 - s from rfl, binEnt_one_sub]
      ring

section Information

variable {q x : Type*} [Fintype q] [DecidableEq q] [Fintype x] [DecidableEq x]

/-- **Continuity of the conditional entropy** (Alicki–Fannes–Winter):
`H(A|B)_ρ − H(A|B)_σ ≤ 2 t log₂ |A| + g(t)` whenever `ρ − σ = t (Δ₊ − Δ₋)`. -/
theorem condEnt_sub_le {ρ σ Δp Δm : Matrix (q × x) (q × x) ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) (hp : IsDensity Δp) (hm : IsDensity Δm) {t : ℝ} (ht : 0 ≤ t)
    (h : ρ - σ = (t : ℂ) • (Δp - Δm)) :
    condEnt ρ - condEnt σ ≤ 2 * t * (Real.log (Fintype.card q) / Real.log 2) + afwG t := by
  have := afw_aux condEnt (lo := -(Real.log (Fintype.card q) / Real.log 2))
    (hi := (Real.log (Fintype.card q) / Real.log 2)) (fun ρ hρ => (abs_le.mp (abs_condEnt_le hρ)).1)
    (fun ρ hρ => (abs_le.mp (abs_condEnt_le hρ)).2)
    (fun p hp0 hp1 ρ σ hρ hσ => condEnt_mix_ge hp0 hp1 hρ hσ)
    (fun p hp0 hp1 ρ σ hρ hσ => condEnt_mix_le hp0 hp1 hρ hσ) hρ hσ hp hm ht h
  linarith

omit [DecidableEq x] in
/-- Continuity of the entropy of the first marginal:
`S(Q)_ρ − S(Q)_σ ≤ t log₂ |Q| + g(t)`. -/
theorem vonNeumannEntropy_ptraceB_sub_le {ρ σ Δp Δm : Matrix (q × x) (q × x) ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hp : IsDensity Δp) (hm : IsDensity Δm) {t : ℝ}
    (ht : 0 ≤ t) (h : ρ - σ = (t : ℂ) • (Δp - Δm)) :
    vonNeumannEntropy (ptraceB q x ρ) - vonNeumannEntropy (ptraceB q x σ) ≤
      t * (Real.log (Fintype.card q) / Real.log 2) + afwG t := by
  have := afw_aux (fun ρ => vonNeumannEntropy (ptraceB q x ρ)) (lo := 0)
    (hi := (Real.log (Fintype.card q) / Real.log 2)) (fun ρ hρ => vonNeumannEntropy_nonneg hρ.ptraceB)
    (fun ρ hρ => vonNeumannEntropy_le_log hρ.ptraceB)
    (fun p hp0 hp1 ρ σ hρ hσ => by
      simpa only [ptraceB_mix] using vonNeumannEntropy_mix_ge hp0 hp1 hρ.ptraceB hσ.ptraceB)
    (fun p hp0 hp1 ρ σ hρ hσ => by
      simpa only [ptraceB_mix] using vonNeumannEntropy_mix_le hp0 hp1 hρ.ptraceB hσ.ptraceB)
    hρ hσ hp hm ht h
  linarith

/-- **Continuity of the mutual information**: for states `ρ`, `σ` on `Q × X` and
any `t ≥ ‖ρ − σ‖₁/2`, `|I(Q : X)_ρ − I(Q : X)_σ| ≤ 3 t log₂ |Q| + 2 g(t)`. -/
theorem abs_qmi_sub_le {ρ σ : Matrix (q × x) (q × x) ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    {t : ℝ} (ht : NLQC.traceNorm (ρ - σ) / 2 ≤ t) :
    |qmi ρ - qmi σ| ≤ 3 * t * (Real.log (Fintype.card q) / Real.log 2) + 2 * afwG t := by
  have ht0 : 0 ≤ t := le_trans (div_nonneg (NLQC.traceNorm_nonneg _) zero_le_two) ht
  obtain ⟨Δp, Δm, hp, hm, h⟩ := exists_sub_eq_smul hρ hσ ht
  have h' : σ - ρ = (t : ℂ) • (Δm - Δp) := by
    rw [← neg_sub, h, ← smul_neg, neg_sub]
  have a1 := condEnt_sub_le hρ hσ hp hm ht0 h
  have a2 := condEnt_sub_le hσ hρ hm hp ht0 h'
  have b1 := vonNeumannEntropy_ptraceB_sub_le hρ hσ hp hm ht0 h
  have b2 := vonNeumannEntropy_ptraceB_sub_le hσ hρ hm hp ht0 h'
  have e : ∀ τ : Matrix (q × x) (q × x) ℂ,
      qmi τ = vonNeumannEntropy (ptraceB q x τ) - condEnt τ := by
    intro τ; unfold qmi condEnt; ring
  rw [e, e, abs_le]
  constructor <;> linarith

end Information

end NLQC.Entropy
