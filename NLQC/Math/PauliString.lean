module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Pauli strings and their projective normalizer (the Clifford group)
-/

namespace NLQC.Math

open Matrix
open scoped Kronecker

section PiKron

variable {Q d R : Type*} [Fintype Q]

/-- The tensor product `⊗_q M_q` of a finite family of square matrices, on the
index type `Q → d`: `(⊗ M)(i, j) = ∏_q M_q(i_q, j_q)`. -/
def piKron [CommSemiring R] (M : Q → Matrix d d R) : Matrix (Q → d) (Q → d) R :=
  of fun i j => ∏ q, M q (i q) (j q)

theorem piKron_apply [CommSemiring R] (M : Q → Matrix d d R) (i j : Q → d) :
    piKron M i j = ∏ q, M q (i q) (j q) := rfl

variable [DecidableEq Q] [Fintype d]

theorem piKron_mul [CommSemiring R] (M N : Q → Matrix d d R) :
    piKron M * piKron N = piKron fun q => M q * N q := by
  ext i k
  simp only [piKron_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun q (b : d) => M q (i q) b * N q b (k q))).symm

omit [DecidableEq Q] [Fintype d] in
theorem piKron_one [CommSemiring R] [DecidableEq d] :
    piKron (fun _ : Q => (1 : Matrix d d R)) = 1 := by
  ext i j
  simp only [piKron_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

omit [DecidableEq Q] [Fintype d] in
theorem piKron_smul [CommSemiring R] (c : Q → R) (M : Q → Matrix d d R) :
    piKron (fun q => c q • M q) = (∏ q, c q) • piKron M := by
  ext i j
  simp [piKron_apply, Finset.prod_mul_distrib]

omit [DecidableEq Q] [Fintype d] in
theorem conjTranspose_piKron [CommSemiring R] [StarRing R] (M : Q → Matrix d d R) :
    (piKron M)ᴴ = piKron fun q => (M q)ᴴ := by
  ext i j
  simp [piKron_apply, star_prod]

theorem trace_piKron [CommSemiring R] (M : Q → Matrix d d R) :
    trace (piKron M) = ∏ q, trace (M q) := by
  simp only [trace, diag, piKron_apply]
  exact (Fintype.prod_sum (fun q (a : d) => M q a a)).symm

end PiKron

section Pauli

open Complex

/-- The single-qubit Pauli matrices `I, X, Y, Z`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

theorem pauliMat_zero : pauliMat 0 = 1 := rfl

theorem conjTranspose_pauliMat (a : Fin 4) : (pauliMat a)ᴴ = pauliMat a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliMat]

theorem pauliMat_mul_self (a : Fin 4) : pauliMat a * pauliMat a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The index of the Pauli proportional to `pauliMat a * pauliMat b`. -/
def pauliMulIdx : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The phase of `pauliMat a * pauliMat b`: `XY = iZ`, `YZ = iX`, `ZX = iY`. -/
def pauliMulPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, I, -I], ![1, -I, 1, I], ![1, I, -I, 1]]

/-- The multiplication table of the single-qubit Paulis. -/
theorem pauliMat_mul_eq (a b : Fin 4) :
    pauliMat a * pauliMat b = pauliMulPhase a b • pauliMat (pauliMulIdx a b) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliMulPhase, pauliMulIdx, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

/-- Products of single-qubit Paulis are scalar multiples of Paulis. -/
theorem pauliMat_mul (a b : Fin 4) :
    ∃ (k : ℂ) (c : Fin 4), pauliMat a * pauliMat b = k • pauliMat c :=
  ⟨_, _, pauliMat_mul_eq a b⟩

/-- Trace orthogonality of the single-qubit Paulis. -/
theorem trace_pauliMat_mul (a b : Fin 4) :
    trace (pauliMat b * pauliMat a) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliMat, trace, Fin.sum_univ_two] <;> norm_num

/-- Completeness of the single-qubit Paulis. -/
theorem sum_pauliMat_mul_star (i j k l : Fin 2) :
    ∑ a, pauliMat a i j * star (pauliMat a k l) = if i = k ∧ j = l then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pauliMat, Fin.sum_univ_four] <;> norm_num

/-- The commutation sign of two single-qubit Paulis: `+1` if they commute,
`-1` if they anticommute. -/
def pauliCommSign (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

theorem pauliMat_mul_comm (a b : Fin 4) :
    pauliMat a * pauliMat b = pauliCommSign a b • (pauliMat b * pauliMat a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliCommSign, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliCommSign_mul_self (a b : Fin 4) : pauliCommSign a b * pauliCommSign a b = 1 := by
  unfold pauliCommSign
  split_ifs <;> norm_num

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The Pauli string `⊗_q pauliMat (σ q)` on the qubits `Q`. -/
def pauliString (σ : Q → Fin 4) : Matrix (Q → Fin 2) (Q → Fin 2) ℂ :=
  piKron fun q => pauliMat (σ q)

omit [DecidableEq Q] in
theorem pauliString_zero : pauliString (0 : Q → Fin 4) = 1 := by
  simp only [pauliString, Pi.zero_apply, pauliMat_zero]
  exact piKron_one

omit [DecidableEq Q] in
theorem conjTranspose_pauliString (σ : Q → Fin 4) : (pauliString σ)ᴴ = pauliString σ := by
  simp only [pauliString, conjTranspose_piKron, conjTranspose_pauliMat]

omit [DecidableEq Q] in
theorem isHermitian_pauliString (σ : Q → Fin 4) : Matrix.IsHermitian (pauliString σ) :=
  conjTranspose_pauliString σ

theorem pauliString_mul_self (σ : Q → Fin 4) : pauliString σ * pauliString σ = 1 := by
  simp only [pauliString, piKron_mul, pauliMat_mul_self]
  exact piKron_one

theorem pauliString_mem_unitaryGroup (σ : Q → Fin 4) :
    pauliString σ ∈ unitaryGroup (Q → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_pauliString,
    pauliString_mul_self]

/-- Products of Pauli strings are scalar multiples of Pauli strings. -/
theorem pauliString_mul (σ τ : Q → Fin 4) :
    ∃ (k : ℂ) (ρ : Q → Fin 4), pauliString σ * pauliString τ = k • pauliString ρ := by
  choose k c hc using fun q => pauliMat_mul (σ q) (τ q)
  refine ⟨∏ q, k q, c, ?_⟩
  simp only [pauliString, piKron_mul, hc, piKron_smul]

/-- **Pauli strings commute or anticommute:** `P_σ P_τ = e P_τ P_σ` with `e = ±1`. -/
theorem pauliString_mul_comm (σ τ : Q → Fin 4) :
    ∃ e : ℂ, e * e = 1 ∧ pauliString σ * pauliString τ = e • (pauliString τ * pauliString σ) := by
  refine ⟨∏ q, pauliCommSign (σ q) (τ q), ?_, ?_⟩
  · rw [← Finset.prod_mul_distrib]
    simp [pauliCommSign_mul_self]
  · have h : (fun q => pauliMat (σ q) * pauliMat (τ q)) =
        fun q => pauliCommSign (σ q) (τ q) • (pauliMat (τ q) * pauliMat (σ q)) :=
      funext fun q => pauliMat_mul_comm _ _
    rw [pauliString, pauliString, piKron_mul, piKron_mul, h, piKron_smul]

/-- **Trace orthogonality:** `tr(P_τ P_σ) = 2^|Q| δ_στ`. -/
theorem trace_pauliString_mul (σ τ : Q → Fin 4) :
    trace (pauliString τ * pauliString σ) =
      if σ = τ then (2 : ℂ) ^ Fintype.card Q else 0 := by
  simp only [pauliString, piKron_mul, trace_piKron, trace_pauliMat_mul]
  by_cases h : σ = τ
  · subst h
    simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

/-- **Completeness:** `∑_σ P_σ(i, j) P̄_σ(k, l) = 2^|Q| δ_ik δ_jl`. -/
theorem sum_pauliString_mul_star (i j k l : Q → Fin 2) :
    ∑ σ : Q → Fin 4, pauliString σ i j * star (pauliString σ k l) =
      if i = k ∧ j = l then (2 : ℂ) ^ Fintype.card Q else 0 := by
  simp only [pauliString, piKron_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun q (a : Fin 4) => pauliMat a (i q) (j q) *
    star (pauliMat a (k q) (l q)))]
  simp only [sum_pauliMat_mul_star]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right h]
    have : ∃ q, ¬ (i q = k q ∧ j q = l q) := by
      by_contra hcon
      push Not at hcon
      exact h ⟨funext fun q => (hcon q).1, funext fun q => (hcon q).2⟩
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

end Pauli

section Normalizer

variable {n S : Type*} [Fintype n] [DecidableEq n]

/-- `C` **normalizes the family `P` up to scalars**: `C` is unitary and every
`C P_s C†` is a scalar multiple of some `P_t`. For the Pauli strings this is the
Clifford group. -/
def IsProjNormalizer (P : S → Matrix n n ℂ) (C : Matrix n n ℂ) : Prop :=
  C ∈ unitaryGroup n ℂ ∧ ∀ s, ∃ (c : ℂ) (t : S), C * P s * star C = c • P t

variable {P : S → Matrix n n ℂ}

theorem isProjNormalizer_one : IsProjNormalizer P 1 :=
  ⟨one_mem _, fun s => ⟨1, s, by rw [star_one, Matrix.one_mul, Matrix.mul_one, one_smul]⟩⟩

theorem IsProjNormalizer.mul {C D : Matrix n n ℂ} (hC : IsProjNormalizer P C)
    (hD : IsProjNormalizer P D) : IsProjNormalizer P (C * D) := by
  refine ⟨mul_mem hC.1 hD.1, fun s => ?_⟩
  obtain ⟨c, t, ht⟩ := hD.2 s
  obtain ⟨c', t', ht'⟩ := hC.2 t
  refine ⟨c * c', t', ?_⟩
  rw [star_mul, show C * D * P s * (star D * star C) = C * (D * P s * star D) * star C by
    simp only [Matrix.mul_assoc], ht, Matrix.mul_smul, Matrix.smul_mul, ht', smul_smul]

/-- `C† (C X C†) C = X` for unitary `C`. -/
theorem star_mul_conj_mul {C : Matrix n n ℂ} (hC : C ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    star C * (C * X * star C) * C = X := by
  have h := mem_unitaryGroup_iff'.mp hC
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, h,
    Matrix.mul_one]

/-- **The projective normalizer is closed under adjoints.** For a trace-orthogonal
family (`tr(P_t† P_s) = N δ_st`, `N ≠ 0`) indexed by a finite set, conjugation by
a normalizer permutes the family up to scalars, so its adjoint is a normalizer
too. -/
theorem IsProjNormalizer.star [Finite S] [DecidableEq S] {N : ℂ} (hN : N ≠ 0)
    (horth : ∀ s t, trace ((P t)ᴴ * P s) = if s = t then N else 0) {C : Matrix n n ℂ}
    (hC : IsProjNormalizer P C) : IsProjNormalizer P (Star.star C) := by
  have hP0 : ∀ s, P s ≠ 0 := fun s h0 => by
    have := horth s s
    rw [h0, Matrix.mul_zero, trace_zero, ite_eq_left rfl] at this
    exact hN this.symm
  have hind : ∀ s t (k : ℂ), P s = k • P t → s = t := by
    intro s t k h
    by_contra hst
    have h1 := horth s s
    have h2 := horth t s
    rw [ite_eq_left rfl] at h1
    rw [ite_eq_right (Ne.symm hst)] at h2
    have : trace ((P s)ᴴ * P s) = k * trace ((P s)ᴴ * P t) := by
      conv_lhs => rw [h]
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
      congr 2
      exact (congrArg conjTranspose h).symm ▸ rfl
    rw [h1, h2, mul_zero] at this
    exact hN this
  choose c f hf using hC.2
  have hc0 : ∀ s, c s ≠ 0 := fun s h0 => by
    apply hP0 s
    have := star_mul_conj_mul hC.1 (P s)
    rw [hf s, h0, zero_smul, Matrix.mul_zero, Matrix.zero_mul] at this
    exact this.symm
  have hback : ∀ s, P s = c s • (Star.star C * P (f s) * C) := fun s => by
    have := star_mul_conj_mul hC.1 (P s)
    rw [hf s, Matrix.mul_smul, Matrix.smul_mul] at this
    exact this.symm
  have hinj : Function.Injective f := by
    intro s s' hss'
    refine hind s s' (c s / c s') ?_
    rw [hback s, hback s', hss', smul_smul, div_mul_cancel₀ _ (hc0 s')]
  have hsurj := Finite.injective_iff_surjective.mp hinj
  refine ⟨Unitary.star_mem hC.1, fun t => ?_⟩
  obtain ⟨s, rfl⟩ := hsurj t
  refine ⟨(c s)⁻¹, s, ?_⟩
  rw [star_star, hback s, smul_smul, inv_mul_cancel₀ (hc0 s), one_smul]

end Normalizer

section Bipartite

variable (QA QB : Type*) [Fintype QA] [DecidableEq QA] [Fintype QB] [DecidableEq QB]

/-- The Pauli strings of the bipartite qubit system `(QA → Fin 2) × (QB → Fin 2)`:
`P_ω = pauliString ω.1 ⊗ₖ pauliString ω.2`. -/
def bipartitePauli (ω : (QA → Fin 4) × (QB → Fin 4)) :
    Matrix ((QA → Fin 2) × (QB → Fin 2)) ((QA → Fin 2) × (QB → Fin 2)) ℂ :=
  pauliString ω.1 ⊗ₖ pauliString ω.2

/-- **Global Clifford unitaries** of a bipartite qubit system: the unitaries
that map every Pauli string to a scalar multiple of a Pauli string. -/
def IsBipartiteClifford
    (C : Matrix ((QA → Fin 2) × (QB → Fin 2)) ((QA → Fin 2) × (QB → Fin 2)) ℂ) : Prop :=
  IsProjNormalizer (bipartitePauli QA QB) C

variable {QA QB}

omit [DecidableEq QA] [DecidableEq QB] in
theorem conjTranspose_bipartitePauli (ω : (QA → Fin 4) × (QB → Fin 4)) :
    (bipartitePauli QA QB ω)ᴴ = bipartitePauli QA QB ω := by
  rw [bipartitePauli, conjTranspose_kronecker, conjTranspose_pauliString,
    conjTranspose_pauliString]

theorem bipartitePauli_mem_unitaryGroup (ω : (QA → Fin 4) × (QB → Fin 4)) :
    bipartitePauli QA QB ω ∈ unitaryGroup ((QA → Fin 2) × (QB → Fin 2)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_bipartitePauli, bipartitePauli,
    ← mul_kronecker_mul, pauliString_mul_self, pauliString_mul_self, one_kronecker_one]

theorem bipartitePauli_mul_self (ω : (QA → Fin 4) × (QB → Fin 4)) :
    bipartitePauli QA QB ω * bipartitePauli QA QB ω = 1 := by
  rw [bipartitePauli, ← mul_kronecker_mul, pauliString_mul_self, pauliString_mul_self,
    one_kronecker_one]

/-- **Trace orthogonality** of the bipartite Pauli strings. -/
theorem trace_bipartitePauli_mul (ω ω' : (QA → Fin 4) × (QB → Fin 4)) :
    trace ((bipartitePauli QA QB ω')ᴴ * bipartitePauli QA QB ω) =
      if ω = ω' then (2 : ℂ) ^ (Fintype.card QA + Fintype.card QB) else 0 := by
  rw [conjTranspose_bipartitePauli, bipartitePauli, bipartitePauli, ← mul_kronecker_mul,
    trace_kronecker, trace_pauliString_mul, trace_pauliString_mul]
  obtain ⟨σ, τ⟩ := ω
  obtain ⟨σ', τ'⟩ := ω'
  by_cases h1 : σ = σ' <;> by_cases h2 : τ = τ' <;> simp [h1, h2, pow_add]

/-- Products of bipartite Pauli strings are scalar multiples of Pauli strings. -/
theorem bipartitePauli_mul (ω ω' : (QA → Fin 4) × (QB → Fin 4)) :
    ∃ (k : ℂ) (ρ : (QA → Fin 4) × (QB → Fin 4)),
      bipartitePauli QA QB ω * bipartitePauli QA QB ω' = k • bipartitePauli QA QB ρ := by
  obtain ⟨k₁, ρ₁, h₁⟩ := pauliString_mul ω.1 ω'.1
  obtain ⟨k₂, ρ₂, h₂⟩ := pauliString_mul ω.2 ω'.2
  refine ⟨k₁ * k₂, (ρ₁, ρ₂), ?_⟩
  rw [bipartitePauli, bipartitePauli, bipartitePauli, ← mul_kronecker_mul, h₁, h₂,
    smul_kronecker, kronecker_smul, smul_smul]

/-- **Bipartite Pauli strings commute or anticommute.** -/
theorem bipartitePauli_mul_comm (ω ω' : (QA → Fin 4) × (QB → Fin 4)) :
    ∃ e : ℂ, e * e = 1 ∧ bipartitePauli QA QB ω * bipartitePauli QA QB ω' =
      e • (bipartitePauli QA QB ω' * bipartitePauli QA QB ω) := by
  obtain ⟨e₁, he₁, h₁⟩ := pauliString_mul_comm ω.1 ω'.1
  obtain ⟨e₂, he₂, h₂⟩ := pauliString_mul_comm ω.2 ω'.2
  refine ⟨e₁ * e₂, by rw [mul_mul_mul_comm, he₁, he₂, one_mul], ?_⟩
  rw [bipartitePauli, bipartitePauli, ← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₂,
    smul_kronecker, kronecker_smul, smul_smul]

theorem isBipartiteClifford_one : IsBipartiteClifford QA QB 1 := isProjNormalizer_one

/-- Pauli strings are Clifford. -/
theorem isBipartiteClifford_bipartitePauli (ω : (QA → Fin 4) × (QB → Fin 4)) :
    IsBipartiteClifford QA QB (bipartitePauli QA QB ω) := by
  refine ⟨bipartitePauli_mem_unitaryGroup ω, fun ω' => ?_⟩
  obtain ⟨e, -, h⟩ := bipartitePauli_mul_comm ω ω'
  refine ⟨e, ω', ?_⟩
  rw [h, star_eq_conjTranspose, conjTranspose_bipartitePauli, Matrix.smul_mul, Matrix.mul_assoc,
    bipartitePauli_mul_self, Matrix.mul_one]

/-- Global Cliffords form a group: products. -/
theorem IsBipartiteClifford.mul {C D : Matrix ((QA → Fin 2) × (QB → Fin 2))
    ((QA → Fin 2) × (QB → Fin 2)) ℂ} (hC : IsBipartiteClifford QA QB C)
    (hD : IsBipartiteClifford QA QB D) : IsBipartiteClifford QA QB (C * D) :=
  IsProjNormalizer.mul hC hD

/-- Global Cliffords form a group: adjoints (inverses). -/
theorem IsBipartiteClifford.star {C : Matrix ((QA → Fin 2) × (QB → Fin 2))
    ((QA → Fin 2) × (QB → Fin 2)) ℂ} (hC : IsBipartiteClifford QA QB C) :
    IsBipartiteClifford QA QB (Star.star C) :=
  IsProjNormalizer.star (pow_ne_zero _ two_ne_zero) trace_bipartitePauli_mul hC

/-- If `c • U` is unitary for a unitary `U` on a nonempty space, `|c| = 1`. -/
theorem star_mul_self_eq_one_of_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {c : ℂ}
    (hcU : c • U ∈ unitaryGroup n ℂ) : Star.star c * c = 1 := by
  have h := mem_unitaryGroup_iff'.mp hcU
  rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff'.mp hU] at h
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congrFun (congrFun h i) i
  simpa [Matrix.one_apply] using this

/-- **Pauli transport through a Clifford.** A global Clifford maps every unitary
scalar multiple of a Pauli string to a product of local unitaries:
`C (c P_ω) = (a ⊗ b) C` with `a`, `b` unitary (`a` is a scalar multiple of a
Pauli string on `QA`, `b` a Pauli string on `QB`). -/
theorem IsBipartiteClifford.exists_mul_smul_eq_kronecker_mul
    {C : Matrix ((QA → Fin 2) × (QB → Fin 2)) ((QA → Fin 2) × (QB → Fin 2)) ℂ}
    (hC : IsBipartiteClifford QA QB C) (ω : (QA → Fin 4) × (QB → Fin 4)) {c : ℂ}
    (hc : Star.star c * c = 1) :
    ∃ (a : Matrix (QA → Fin 2) (QA → Fin 2) ℂ) (b : Matrix (QB → Fin 2) (QB → Fin 2) ℂ),
      a ∈ unitaryGroup (QA → Fin 2) ℂ ∧ b ∈ unitaryGroup (QB → Fin 2) ℂ ∧
        C * (c • bipartitePauli QA QB ω) = (a ⊗ₖ b) * C := by
  obtain ⟨k, ω', hk⟩ := hC.2 ω
  have hCC := mem_unitaryGroup_iff'.mp hC.1
  have hmem : k • bipartitePauli QA QB ω' ∈ unitaryGroup ((QA → Fin 2) × (QB → Fin 2)) ℂ := by
    rw [← hk]
    exact mul_mem (mul_mem hC.1 (bipartitePauli_mem_unitaryGroup ω)) (Unitary.star_mem hC.1)
  have hk1 := star_mul_self_eq_one_of_smul_mem_unitaryGroup
    (bipartitePauli_mem_unitaryGroup ω') hmem
  have hck : Star.star (c * k) * (c * k) = 1 := by
    rw [star_mul', show Star.star c * Star.star k * (c * k) =
      (Star.star c * c) * (Star.star k * k) by ring, hc, hk1, one_mul]
  refine ⟨(c * k) • pauliString ω'.1, pauliString ω'.2, ?_, pauliString_mem_unitaryGroup _, ?_⟩
  · rw [mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm, hck, one_smul,
      mem_unitaryGroup_iff'.mp (pauliString_mem_unitaryGroup _)]
  · have hCP : C * bipartitePauli QA QB ω = (k • bipartitePauli QA QB ω') * C := by
      rw [← hk, Matrix.mul_assoc, Matrix.mul_assoc, hCC, Matrix.mul_one]
    rw [Matrix.mul_smul, hCP, smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      bipartitePauli]

end Bipartite

end NLQC.Math
