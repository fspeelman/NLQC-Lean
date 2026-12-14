module

public import NLQC.Core.Localization.BlindTeleportation
public import NLQC.Core.Localization.QuadraticIntegers

@[expose] public section

/-!
# Exact certificates for the qubit Vaidman hierarchy

Source: Pauwels et
al., arXiv:2408.00831v2, `eq:1ebit`, `eq:3ebit`.

For qubits with the Pauli basis `W_{(x,z)} = X^x Z^z` the hierarchy conditions reduce to the
generators `X ⊗ I`, `Z ⊗ I`, `I ⊗ X`, `I ⊗ Z` (`mem_vbar_one_pauli`, `mem_vaidman_one_pauli`,
`mem_vaidman_two_pauli`): conjugation by a unitary is multiplicative and monomials are closed
under products.

A basis `M = n^{-1/2} M_R` with entries `M_R` in a ring `R` with a conjugation and an
embedding into `ℂ` (for instance `ℤ[√2, i]`) is certified by finitely many identities over
`R`, decided by evaluation (`ExactBasis.vaidmanOne`, `ExactBasis.vaidmanTwo`): unitarity
`M_R† M_R = n I` and monomiality of `M_R† (I ⊗ G) M_R` (level 1) or of `N† G N` with
`N = M_R† (I ⊗ W_b) M_R` (level 2), for every generator `G`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker ComplexOrder

/-! ### Reduction to generators -/

section Generators

/-- `X^x Z^z = (X^x)(Z^z)`. -/
theorem pauliW_split (s : Fin 2 × Fin 2) : pauliW s = pauliW (s.1, 0) * pauliW (0, s.2) := by
  rw [pauliW_mul]
  simp

theorem pauliW_zero : pauliW (0, 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliW]

/-- The generators `X ⊗ I`, `Z ⊗ I` (`side = 0`) and `I ⊗ X`, `I ⊗ Z` (`side = 1`). -/
def pauliGen (side kind : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  if side = 0 then pauliW (if kind = 0 then (1, 0) else (0, 1)) ⊗ₖ 1
  else 1 ⊗ₖ pauliW (if kind = 0 then (1, 0) else (0, 1))

variable {N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}

theorem conj_mul_of_unitary (hN : N ∈ unitaryGroup (Fin 2 × Fin 2) ℂ)
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    star N * (A * B) * N = (star N * A * N) * (star N * B * N) := by
  have h : N * star N = 1 := (mem_unitaryGroup_iff).mp hN
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc N (star N), h, Matrix.one_mul]

/-- Monomiality of `N† (W ⊗ I) N` for all Pauli `W` (resp. `N† (I ⊗ W) N`) from the two
generators of that side. -/
theorem isRowMonomial_conj_side (hN : N ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) (side : Fin 2)
    (h : ∀ kind, IsRowMonomial (star N * pauliGen side kind * N)) (s : Fin 2 × Fin 2) :
    IsRowMonomial (star N * (if side = 0 then pauliW s ⊗ₖ 1 else 1 ⊗ₖ pauliW s) * N) := by
  have hNN : star N * N = 1 := (mem_unitaryGroup_iff').mp hN
  have hfac : ∀ (x : Fin 2) (kind : Fin 2), IsRowMonomial (star N *
      (if side = 0 then pauliW (if kind = 0 then (x, 0) else (0, x)) ⊗ₖ 1
        else 1 ⊗ₖ pauliW (if kind = 0 then (x, 0) else (0, x))) * N) := by
    intro x kind
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · have h1 : (if kind = 0 then ((0 : Fin 2), (0 : Fin 2)) else (0, 0)) = (0, 0) := by
        split_ifs <;> rfl
      rw [h1, pauliW_zero, one_kronecker_one]
      split_ifs <;> simpa only [Matrix.mul_one, hNN] using isRowMonomial_one
    · have := h kind
      simpa only [pauliGen] using this
  have hs : (if side = 0 then pauliW s ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      else (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW s) =
      (if side = 0 then pauliW (if (0 : Fin 2) = 0 then (s.1, 0) else (0, s.1)) ⊗ₖ 1
        else 1 ⊗ₖ pauliW (if (0 : Fin 2) = 0 then (s.1, 0) else (0, s.1))) *
      (if side = 0 then pauliW (if (1 : Fin 2) = 0 then (s.2, 0) else (0, s.2)) ⊗ₖ 1
        else 1 ⊗ₖ pauliW (if (1 : Fin 2) = 0 then (s.2, 0) else (0, s.2))) := by
    simp only [ite_true, one_ne_zero, ite_false]
    split_ifs
    · rw [← mul_kronecker_mul, ← pauliW_split, Matrix.mul_one]
    · rw [← mul_kronecker_mul, ← pauliW_split, Matrix.mul_one]
  rw [hs, conj_mul_of_unitary hN]
  exact (hfac s.1 0).mul (hfac s.2 1)

/-- **Level-1 membership from generators.** -/
theorem mem_vbar_one_pauli (hN : N ∈ unitaryGroup (Fin 2 × Fin 2) ℂ)
    (h : ∀ side kind, IsRowMonomial (star N * pauliGen side kind * N)) : N ∈ vbar pauliBasis 1 := by
  refine ⟨hN, fun a a' => ⟨?_, ?_⟩⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hN)
      (kronecker_mem_unitaryGroup (pauliBasis.mem a) (pauliBasis.mem a'))) hN
  · have hsplit : pauliBasis.W a ⊗ₖ pauliBasis.W a' =
        (pauliW a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW a') := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rfl
    rw [hsplit, conj_mul_of_unitary hN]
    have h0 := isRowMonomial_conj_side hN 0 (h 0) a
    have h1 := isRowMonomial_conj_side hN 1 (h 1) a'
    simp only [ite_true, one_ne_zero, ite_false] at h0 h1
    exact h0.mul h1

/-- **`V₁` from generators** (`eq:1ebit` for `b = X, Z` suffices). -/
theorem mem_vaidman_one_pauli {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M ∈ unitaryGroup (Fin 2 × Fin 2) ℂ)
    (h : ∀ kind, IsRowMonomial (star M * pauliGen 1 kind * M)) : M ∈ vaidman pauliBasis 1 := by
  refine ⟨hM, fun b => ⟨?_, ?_⟩⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM)
      (kronecker_mem_unitaryGroup (Submonoid.one_mem _) (pauliBasis.mem b))) hM
  · have := isRowMonomial_conj_side hM 1 h b
    simp only [one_ne_zero, ite_false] at this
    exact this

/-- **`V₂` from generators** (`eq:3ebit` for the four generators suffices). -/
theorem mem_vaidman_two_pauli {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M ∈ unitaryGroup (Fin 2 × Fin 2) ℂ)
    (h : ∀ b side kind, IsRowMonomial (star (star M * (1 ⊗ₖ pauliW b) * M) * pauliGen side kind *
      (star M * (1 ⊗ₖ pauliW b) * M))) : M ∈ vaidman pauliBasis 2 :=
  ⟨hM, fun b => mem_vbar_one_pauli (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM)
    (kronecker_mem_unitaryGroup (Submonoid.one_mem _) (pauliBasis.mem b))) hM) (h b)⟩

end Generators

/-! ### Exact data over a ring with conjugation -/

section Exact

variable {R : Type} [CommRing R]

/-- The Pauli matrices `X^x Z^z` over `R`. -/
def pauliWR (s : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i = j + s.1 then (if s.2 = 1 ∧ j = 1 then -1 else 1) else 0

theorem pauliWR_map (f : R →+* ℂ) (s : Fin 2 × Fin 2) : (pauliWR s).map f = pauliW s := by
  ext i j
  simp only [pauliWR, pauliW, map_apply, of_apply]
  split_ifs <;> simp

/-- The generators over `R`. -/
def pauliGenR (side kind : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  if side = 0 then pauliWR (if kind = 0 then (1, 0) else (0, 1)) ⊗ₖ 1
  else 1 ⊗ₖ pauliWR (if kind = 0 then (1, 0) else (0, 1))

theorem kronecker_map {m n m' n' : Type*} (f : R →+* ℂ) (A : Matrix m n R) (B : Matrix m' n' R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext p q
  simp [kroneckerMap_apply, map_mul]

theorem pauliGenR_map (f : R →+* ℂ) (side kind : Fin 2) :
    (pauliGenR side kind).map f = pauliGen side kind := by
  simp only [pauliGenR, pauliGen]
  split_ifs <;> simp [kronecker_map, pauliWR_map, Matrix.map_one]

/-- The conjugate transpose over `R`. -/
def cTR {m n : Type*} (conj : R → R) (A : Matrix m n R) : Matrix n m R := (A.map conj)ᵀ

theorem map_cTR {m n : Type*} (C : ConjEmbedding R) (A : Matrix m n R) :
    (cTR C.conj A).map C.toComplex = (A.map C.toComplex)ᴴ := by
  ext i j
  simp [cTR, C.toComplex_conj]

/-- Row-monomiality over `R` (decidable for decidable equality). -/
def IsRowMonomialR {Z : Type*} (P : Matrix Z Z R) : Prop := ∀ z, ∃ z', ∀ w, w = z' ∨ P z w = 0

instance {Z : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq R] (P : Matrix Z Z R) :
    Decidable (IsRowMonomialR P) :=
  @Fintype.decidableForallFintype Z _ (fun z =>
    inferInstanceAs (Decidable (∃ z' : Z, ∀ w : Z, w = z' ∨ P z w = 0))) _

theorem IsRowMonomialR.map {Z : Type*} [Fintype Z] [DecidableEq Z] {P : Matrix Z Z R}
    (h : IsRowMonomialR P) (f : R →+* ℂ) : IsRowMonomial (P.map f) := by
  intro z
  obtain ⟨z', hz'⟩ := h z
  exact ⟨z', fun w hw => by rw [map_apply, (hz' w).resolve_left hw, map_zero]⟩

/-- A two-qubit basis `M = n^{-1/2} M_R` given by exact data `M_R` over `R`. -/
structure ExactBasis (R : Type) where
  n : ℕ
  Mz : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R

namespace ExactBasis

variable (B : ExactBasis R)

/-- The complex basis matrix `n^{-1/2} M_R` (columns are the basis vectors). -/
noncomputable def M (C : ConjEmbedding R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((Real.sqrt B.n)⁻¹ : ℝ) : ℂ) • B.Mz.map C.toComplex

/-- Exact unitarity: `M_R† M_R = n I`, `n > 0`. -/
def UnitaryR (conj : R → R) : Prop := 0 < B.n ∧ cTR conj B.Mz * B.Mz = (B.n : R) • 1

/-- Exact level-1 data: `M_R† (I ⊗ G) M_R` monomial for `G = X, Z`. -/
def LevelOneR (conj : R → R) : Prop :=
  ∀ kind, IsRowMonomialR (cTR conj B.Mz * pauliGenR 1 kind * B.Mz)

/-- `N_R(b) = M_R† (I ⊗ W_b) M_R`. -/
def NR (conj : R → R) (b : Fin 2 × Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  cTR conj B.Mz * (1 ⊗ₖ pauliWR b) * B.Mz

/-- Exact level-2 data: `N_R(b)† G N_R(b)` monomial for all `b` and generators `G`. -/
def LevelTwoR (conj : R → R) : Prop :=
  ∀ b side kind, IsRowMonomialR (cTR conj (B.NR conj b) * pauliGenR side kind * B.NR conj b)

instance [DecidableEq R] (conj : R → R) : Decidable (B.UnitaryR conj) := by
  unfold UnitaryR; infer_instance

instance [DecidableEq R] (conj : R → R) : Decidable (B.LevelOneR conj) := by
  unfold LevelOneR; infer_instance

instance [DecidableEq R] (conj : R → R) : Decidable (B.LevelTwoR conj) := by
  unfold LevelTwoR; infer_instance

variable {B}

omit [CommRing R] in
/-- `(t A)† G (t A) = t² (A_R† G_R A_R)` for exact matrices and a real scalar `t`. -/
theorem star_smul_map_mul_mul [CommRing R] (C : ConjEmbedding R) (t : ℝ)
    (A G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    star ((t : ℂ) • A.map C.toComplex) * G.map C.toComplex * ((t : ℂ) • A.map C.toComplex) =
      ((t : ℂ) * (t : ℂ)) • (cTR C.conj A * G * A).map C.toComplex := by
  rw [Matrix.map_mul, Matrix.map_mul, map_cTR, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_eq_conjTranspose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- `M† G M = n⁻¹ (M_R† G_R M_R)` for exact `G = G_R`. -/
theorem star_M_mul_mul (C : ConjEmbedding R) (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R) :
    star (B.M C) * G.map C.toComplex * B.M C =
      ((((Real.sqrt B.n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt B.n)⁻¹ : ℝ) : ℂ)) •
        (cTR C.conj B.Mz * G * B.Mz).map C.toComplex :=
  star_smul_map_mul_mul C _ B.Mz G

theorem mem_unitary (C : ConjEmbedding R) (h : B.UnitaryR C.conj) :
    B.M C ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  have := star_M_mul_mul (B := B) C 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_one, h.2] at this
  have hmap : ((B.n : R) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)).map C.toComplex =
      (B.n : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [this, hmap, smul_smul]
  have hn : (0 : ℝ) < B.n := by exact_mod_cast h.1
  have hs : ((((Real.sqrt B.n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt B.n)⁻¹ : ℝ) : ℂ)) * (B.n : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn.le]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hn.ne')
  rw [hs, one_smul]

/-- **Level 1 from exact data.** -/
theorem vaidmanOne (C : ConjEmbedding R) (hU : B.UnitaryR C.conj) (h1 : B.LevelOneR C.conj) :
    B.M C ∈ vaidman pauliBasis 1 := by
  refine mem_vaidman_one_pauli (mem_unitary C hU) fun kind => ?_
  rw [← pauliGenR_map C.toComplex, star_M_mul_mul]
  exact ((h1 kind).map C.toComplex).smul _

/-- **Level 2 from exact data.** -/
theorem vaidmanTwo (C : ConjEmbedding R) (hU : B.UnitaryR C.conj) (h2 : B.LevelTwoR C.conj) :
    B.M C ∈ vaidman pauliBasis 2 := by
  refine mem_vaidman_two_pauli (mem_unitary C hU) fun b side kind => ?_
  have hN : star (B.M C) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW b) * B.M C =
      ((((Real.sqrt B.n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt B.n)⁻¹ : ℝ) : ℂ)) •
        (B.NR C.conj b).map C.toComplex := by
    have h := star_M_mul_mul (B := B) C (1 ⊗ₖ pauliWR b)
    rw [kronecker_map, Matrix.map_one _ (map_zero _) (map_one _), pauliWR_map] at h
    exact h
  rw [hN, ← pauliGenR_map C.toComplex, ← Complex.ofReal_mul, star_smul_map_mul_mul]
  exact ((h2 b side kind).map C.toComplex).smul _

end ExactBasis

end Exact

end NLQC.Core
