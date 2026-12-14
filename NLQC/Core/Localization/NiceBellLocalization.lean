module

public import NLQC.Core.Localization.MeasurementInterface
public import NLQC.Core.Unitaries.TwoQubitCore
public import NLQC.Core.Protocols.Teleportation

@[expose] public section

/-!
# Triple-product bases and nice Bell bases are localizable

Source: Akibue–Miyazaki, arXiv:2601.02660v2,
Theorem 2 (`thm:lcalizable=nice`, the construction after it) and Lemma
`lem:triple_product` (the "if" direction).

A basis of `Q × Q` is written as matrices: `m_k(a, b) = M_k(a, b)` (`matVec`).

* `tripleProduct_localizes`: let `M_k` be orthonormal (`Σ_{a,b} M̄_k M_{k'} = δ`), with
  `|Z| = |Q|²` elements, and let `N ≠ 0` satisfy the **triple-product condition**
  `M_i N M_k ∈ ℂ M_{l(i,k)}` for all `i, k`. Then Alice measuring `{M_i}` on her data and
  resource half, Bob measuring `{M_kᵀ}`, and the resource `γ = N̄/‖N‖` localize the basis
  with the referee `(i, k) ↦ l(i, k)`. The paper takes `N = M_j⁻¹`; any nonzero `N` with
  the condition works.
* `niceBell_localizes`: for a unitary error basis `W_s` with
  `W_i W_j† W_k ∈ ℂ W_{l(i,k)}` the maximally entangled basis `W_s/√d` is localized by the
  maximally entangled resource `W̄_j†/√d`, hence with Schmidt rank `d`.
* `bell_localizes`: the Bell measurement (Pauli basis `X^a Z^b`, `pauliW_mul`) is localized
  by one Bell pair, `IsLocalizableWithMaxEnt _ 2`.
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication
open scoped Kronecker ComplexOrder

/-! ### Completeness of orthonormal families -/

section Complete

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]

/-- An orthonormal family of `|ι|` vectors in `ℂ^ι` is complete: `Σ_k |m_k⟩⟨m_k| = I`. -/
theorem sum_pureState_eq_one_of_orthonormal {m : Z → ι → ℂ}
    (hm : ∀ c c', ∑ p, star (m c p) * m c' p = if c = c' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card ι) : ∑ k, pureState (m k) = 1 := by
  let e : Z ≃ ι := Fintype.equivOfCardEq hcard
  let V : Matrix ι ι ℂ := Matrix.of fun i k => m (e.symm k) i
  have hV : Vᴴ * V = 1 := by
    ext k k'
    simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply, hm, Matrix.one_apply,
      e.symm.injective.eq_iff]
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  ext i j
  have h := congrFun (congrFun hV' i) j
  simp only [V, Matrix.mul_apply, conjTranspose_apply, of_apply] at h
  rw [← h, Matrix.sum_apply]
  exact (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun k _ => by
    simp [pureState, vecMulVec_apply])

end Complete

/-! ### Triple-product bases -/

section TripleProduct

variable {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

/-- A matrix as a vector on `Q × Q`. -/
def matVec (A : Matrix Q Q ℂ) : Q × Q → ℂ := fun p => A p.1 p.2

/-- The transposed vector (Bob's convention: `βᵀ = A`). -/
def matVecT (A : Matrix Q Q ℂ) : Q × Q → ℂ := fun p => A p.2 p.1

/-- The squared Frobenius norm. -/
def frobSq (N : Matrix Q Q ℂ) : ℝ := ∑ p : Q × Q, Complex.normSq (N p.1 p.2)

omit [DecidableEq Q] in
theorem frobSq_pos {N : Matrix Q Q ℂ} (hN : N ≠ 0) : 0 < frobSq N := by
  obtain ⟨a, b, hab⟩ : ∃ a b, N a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (Matrix.ext h)
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hab)
    (Finset.single_le_sum (f := fun p : Q × Q => Complex.normSq (N p.1 p.2))
      (fun p _ => Complex.normSq_nonneg _) (Finset.mem_univ (a, b)))

/-- The resource `γ_N = N̄/‖N‖` (as a vector on `Q × Q`). -/
noncomputable def tripleResource (N : Matrix Q Q ℂ) : Q × Q → ℂ :=
  fun p => ((Real.sqrt (frobSq N))⁻¹ : ℝ) * star (N p.1 p.2)

omit [DecidableEq Q] in
theorem isUnitVector_tripleResource {N : Matrix Q Q ℂ} (hN : N ≠ 0) :
    IsUnitVector (tripleResource N) := by
  unfold IsUnitVector tripleResource
  have hpos := frobSq_pos hN
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
  rw [← Finset.mul_sum]
  change (Real.sqrt (frobSq N))⁻¹ * (Real.sqrt (frobSq N))⁻¹ * frobSq N = 1
  rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

omit [DecidableEq Q] [Fintype Z] in
theorem orthonormal_matVecT {M : Z → Matrix Q Q ℂ}
    (horth : ∀ c c', ∑ p, star (matVec (M c) p) * matVec (M c') p = if c = c' then 1 else 0)
    (c c' : Z) : ∑ p, star (matVecT (M c) p) * matVecT (M c') p = if c = c' then 1 else 0 := by
  rw [← horth c c']
  exact Fintype.sum_equiv (Equiv.prodComm Q Q) _ _ fun p => rfl

omit [DecidableEq Q] in
theorem localAmplitude_tripleResource (A B N : Matrix Q Q ℂ) :
    localAmplitude (tripleResource N) (matVec A) (matVecT B) =
      ((Real.sqrt (frobSq N))⁻¹ : ℂ) • matVec (A * N * B) := by
  funext p
  have h := congrFun (congrFun (localAmplitude_matrix (tripleResource N) (matVec A)
    (matVecT B)) p.1) p.2
  simp only [of_apply] at h
  rw [h]
  simp only [matVec, matVecT, tripleResource, Matrix.mul_apply, of_apply, transpose_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

theorem frobSq_one : frobSq (1 : Matrix Q Q ℂ) = Fintype.card Q := by
  rw [frobSq, Fintype.sum_prod_type]
  simp [Matrix.one_apply, apply_ite Complex.normSq]

/-- For `N = I` the resource is the maximally entangled state. -/
theorem tripleResource_one : tripleResource (1 : Matrix Q Q ℂ) = maxEntangled Q := by
  funext p
  simp only [tripleResource, frobSq_one, maxEntangled, invSqrtCard, Matrix.one_apply]
  split_ifs <;> simp

/-- **Triple-product bases are localizable** (Akibue–Miyazaki, `lem:triple_product`, "if"):
an orthonormal basis `{M_k}` of `ℂ^{Q × Q}` with `M_i N M_k ∈ ℂ M_{l(i,k)}` for a nonzero
`N` is localized by Alice's basis `{M_i}`, Bob's basis `{M_kᵀ}`, the resource `N̄/‖N‖`
and the referee `l`. -/
theorem tripleProduct_localizes {M : Z → Matrix Q Q ℂ}
    (horth : ∀ c c', ∑ p, star (matVec (M c) p) * matVec (M c') p = if c = c' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {N : Matrix Q Q ℂ} (hN : N ≠ 0)
    (l : Z → Z → Z) (hl : ∀ i k, ∃ c : ℂ, M i * N * M k = c • M (l i k)) :
    LocalizesPOVM (rankOneScheme (fun i => matVec (M i))
      (sum_pureState_eq_one_of_orthonormal horth hcard) (fun k => matVecT (M k))
      (sum_pureState_eq_one_of_orthonormal (orthonormal_matVecT horth) hcard) l)
      (tripleResource N) fun k => pureState (matVec (M k)) := by
  refine rankOneScheme_localizes _ _ _ _ l (isUnitVector_tripleResource hN) horth fun i k => ?_
  obtain ⟨c, hc⟩ := hl i k
  refine ⟨((Real.sqrt (frobSq N))⁻¹ : ℂ) * c, ?_⟩
  rw [localAmplitude_tripleResource, hc, mul_smul]
  congr 1

theorem isLocalizable_tripleProduct {M : Z → Matrix Q Q ℂ}
    (horth : ∀ c c', ∑ p, star (matVec (M c) p) * matVec (M c') p = if c = c' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {N : Matrix Q Q ℂ} (hN : N ≠ 0)
    (hl : ∀ i k, ∃ l, ∃ c : ℂ, M i * N * M k = c • M l) :
    IsLocalizable (tripleResource N) fun k => pureState (matVec (M k)) := by
  choose l c hc using hl
  exact ⟨Z, Z, _, _, _, tripleProduct_localizes horth hcard hN l fun i k => ⟨c i k, hc i k⟩⟩

end TripleProduct

/-! ### Nice Bell bases -/

section NiceBell

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype S] [DecidableEq S]

/-- The maximally entangled basis of a unitary error basis: `W_s/√d`. -/
noncomputable def errorBasisMat (E : UnitaryErrorBasis Q S) (s : S) : Matrix Q Q ℂ :=
  ((invSqrtCard Q : ℝ) : ℂ) • E.W s

theorem orthonormal_errorBasisMat (E : UnitaryErrorBasis Q S) (c c' : S) :
    ∑ p, star (matVec (errorBasisMat E c) p) * matVec (errorBasisMat E c') p =
      if c = c' then 1 else 0 := by
  have h : ∀ p : Q × Q, star (matVec (errorBasisMat E c) p) * matVec (errorBasisMat E c') p =
      ((invSqrtCard Q : ℂ)) ^ 2 * (star (E.W c p.1 p.2) * E.W c' p.1 p.2) := fun p => by
    simp only [matVec, errorBasisMat, Matrix.smul_apply, smul_eq_mul, star_mul',
      star_invSqrtCard]
    ring
  simp only [h, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [E.trace_orth c' c]
  split_ifs with h1 h2 h2
  · exact invSqrtCard_sq_complex
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- **Nice Bell bases are localizable with Schmidt rank `d`** (Akibue–Miyazaki, Theorem 2,
construction): if `W_i W_j† W_k ∈ ℂ W_{l(i,k)}` for a fixed `j`, the basis `{W_s/√d}` is
localized by the resource `W̄_j†/√d`, which is maximally entangled of Schmidt rank `d`. -/
theorem isLocalizable_niceBell (E : UnitaryErrorBasis Q S) (j : S)
    (hl : ∀ i k, ∃ l, ∃ c : ℂ, E.W i * (E.W j)ᴴ * E.W k = c • E.W l) :
    IsLocalizable (tripleResource (E.W j)ᴴ) fun k => pureState (matVec (errorBasisMat E k)) := by
  have hcard : Fintype.card S = Fintype.card (Q × Q) := by
    have h := card_errorBasis E
    rw [sq] at h
    rw [Fintype.card_prod]
    exact_mod_cast h
  have hN : (E.W j)ᴴ ≠ 0 := by
    intro h0
    have h1 : (E.W j)ᴴ * E.W j = 1 := mem_unitaryGroup_iff'.mp (E.mem j)
    rw [h0, Matrix.zero_mul] at h1
    obtain ⟨q⟩ := ‹Nonempty Q›
    have := congrFun (congrFun h1 q) q
    simp at this
  refine isLocalizable_tripleProduct (orthonormal_errorBasisMat E) hcard hN fun i k => ?_
  obtain ⟨l, c, hc⟩ := hl i k
  refine ⟨l, (invSqrtCard Q : ℂ) * c, ?_⟩
  simp only [errorBasisMat, Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul]
  congr 1
  ring

end NiceBell

/-! ### The Bell measurement -/

section Bell

/-- The Pauli multiplication table: `X^a Z^b X^c Z^d = (-1)^{bc} X^{a+c} Z^{b+d}`. -/
theorem pauliW_mul (s t : Fin 2 × Fin 2) :
    pauliW s * pauliW t = (if s.2 = 1 ∧ t.1 = 1 then -1 else 1 : ℂ) • pauliW (s + t) := by
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;>
    fin_cases j <;> simp [pauliW, Matrix.mul_apply]

/-- The Pauli basis is nice with `j = (0, 0)` (`W_j = I`). -/
theorem pauliBasis_triple (i k : Fin 2 × Fin 2) :
    ∃ l, ∃ c : ℂ, pauliBasis.W i * (pauliBasis.W 0)ᴴ * pauliBasis.W k = c • pauliBasis.W l := by
  have h0 : pauliBasis.W 0 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliBasis, pauliW]
  refine ⟨i + k, (if i.2 = 1 ∧ k.1 = 1 then -1 else 1 : ℂ), ?_⟩
  rw [h0, conjTranspose_one, Matrix.mul_one]
  exact pauliW_mul i k

/-- The Bell vectors `W_s/√2` (as vectors on `Fin 2 × Fin 2`): `Φ⁺, Ψ⁺, Φ⁻, -Ψ⁻`. -/
noncomputable def bellBasisVec (s : Fin 2 × Fin 2) : Fin 2 × Fin 2 → ℂ :=
  matVec (errorBasisMat pauliBasis s)

/-- **The Bell measurement is localizable with one Bell pair.** -/
theorem bell_isLocalizableWithMaxEnt :
    IsLocalizableWithMaxEnt (fun s => pureState (bellBasisVec s)) 2 := by
  have h0 : pauliBasis.W 0 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliBasis, pauliW]
  have hres : tripleResource (pauliBasis.W 0)ᴴ = maxEntangled (Fin 2) := by
    rw [h0, conjTranspose_one, tripleResource_one]
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, by simp, ?_⟩
  rw [← hres]
  exact isLocalizable_niceBell pauliBasis 0 pauliBasis_triple

end Bell

end NLQC.Core
