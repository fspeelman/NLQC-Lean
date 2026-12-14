module

public import NLQC.Core.Localization.LocalizationExamples

@[expose] public section

/-!
# Pauwels et al.: finite blind-teleportation localization
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix NLQC NLQC.Core

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **Definition 1**: `{E_c}` is `n`-ebit localizable (stochastic referee, resource
`Φ⁺^{⊗n}`). -/
def IsNEbitLocalizable (E : Z → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (n : ℕ) : Prop :=
  IsLocalizableStochastic (maxEntangled (Fin n → Fin 2)) E

theorem isNEbitLocalizable_of_maxEnt {E : Z → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {n : ℕ}
    (h : IsLocalizableWithMaxEnt E (2 ^ n)) : IsNEbitLocalizable E n := by
  obtain ⟨ρ, _, _, _, hcard, hE⟩ := h
  have e : (Fin n → Fin 2) ≃ ρ := Fintype.equivOfCardEq (by simp [hcard])
  exact (hE.maxEntangled_congr e).stochastic

/-- **One ebit** (`eq:1ebit`): level 1 of the hierarchy is one-ebit localizable. -/
theorem oneEbit_of_mem_vaidman {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M ∈ vaidman pauliBasis 1) : IsNEbitLocalizable (pvmProj M) 1 :=
  isNEbitLocalizable_of_maxEnt (by simpa using vaidmanOne_isLocalizableWithMaxEnt pauliBasis hM)

/-- **Three ebits** (`eq:3ebit`): level 2 of the hierarchy is three-ebit localizable. -/
theorem threeEbit_of_mem_vaidman {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hM : M ∈ vaidman pauliBasis 2) : IsNEbitLocalizable (pvmProj M) 3 :=
  isNEbitLocalizable_of_maxEnt (by simpa using vaidmanTwo_isLocalizableWithMaxEnt pauliBasis hM)

/-- Every level-1 measurement is also in level 2 (Pauli matrices are monomial). -/
theorem vaidman_one_subset_two_pauli : vaidman pauliBasis 1 ⊆ vaidman pauliBasis 2 := by
  refine vaidman_one_subset_two fun s => ?_
  obtain ⟨a, b⟩ := s
  intro i
  refine ⟨i + a, fun j hj => ?_⟩
  simp only [pauliBasis, pauliW, of_apply]
  rw [ite_eq_right_iff]
  intro h
  exact absurd (by rw [h]; fin_cases j <;> fin_cases a <;> decide) hj

/-! ### One ebit: the Bell measurement and the twisted basis -/

/-- **BSM** (`eq:BSM`) is one-ebit localizable. -/
theorem bsm_oneEbit : IsNEbitLocalizable (fun s => pureState (bellBasisVec s)) 1 :=
  isNEbitLocalizable_of_maxEnt (by simpa using bell_isLocalizableWithMaxEnt)

/-- **The `π/2`-twisted basis** `{|00⟩, |01⟩, |1+⟩, |1−⟩}` (`eq:twisted`) is one-ebit
localizable. -/
theorem twisted_oneEbit : IsNEbitLocalizable (pvmProj bb84M) 1 :=
  oneEbit_of_mem_vaidman bb84_mem_vaidman

/-! ### Three ebits: exact certificates -/

/-- `a + b √2 + (c + e √2) i ∈ ℤ[√2, i]`. -/
def z2 (a b c e : ℤ) : ZsqrtI 2 := ⟨a, b, c, e⟩

/-- `√8 M_EJM` (`eq:EJM`, rows and columns ordered `00, 01, 10, 11`). -/
def ejmZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZsqrtI 2) := Matrix.of fun p k =>
  match p, k with
  | (0, 0), (0, 0) => z2 1 0 1 0
  | (0, 0), (0, 1) => z2 (-1) 0 1 0
  | (0, 0), (1, 0) => z2 1 0 (-1) 0
  | (0, 0), (1, 1) => z2 (-1) 0 (-1) 0
  | (0, 1), (0, 0) => z2 0 0 (-2) 0
  | (0, 1), (1, 1) => z2 0 0 (-2) 0
  | (1, 0), (0, 1) => z2 0 0 2 0
  | (1, 0), (1, 0) => z2 0 0 2 0
  | (1, 1), (0, 0) => z2 1 0 (-1) 0
  | (1, 1), (0, 1) => z2 (-1) 0 (-1) 0
  | (1, 1), (1, 0) => z2 1 0 1 0
  | (1, 1), (1, 1) => z2 (-1) 0 1 0
  | _, _ => 0

/-- `√2 M_pBSM`, columns `ψ⁺, ψ⁻, |00⟩, |11⟩` (`eq:pBSM`). -/
def pbsmZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZsqrtI 2) := Matrix.of fun p k =>
  match k, p with
  | (0, 0), (0, 1) => 1
  | (0, 0), (1, 0) => 1
  | (0, 1), (0, 1) => 1
  | (0, 1), (1, 0) => -1
  | (1, 0), (0, 0) => z2 0 1 0 0
  | (1, 1), (1, 1) => z2 0 1 0 0
  | _, _ => 0

/-- `2 M_{E₂}`, columns `(ψ⁻ ± |00⟩)/√2, (ψ⁺ ± |11⟩)/√2` (`eq:E2`). -/
def e2Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZsqrtI 2) := Matrix.of fun p k =>
  match k, p with
  | (0, 0), (0, 0) => z2 0 1 0 0
  | (0, 0), (0, 1) => 1
  | (0, 0), (1, 0) => -1
  | (0, 1), (0, 0) => z2 0 (-1) 0 0
  | (0, 1), (0, 1) => 1
  | (0, 1), (1, 0) => -1
  | (1, 0), (0, 1) => 1
  | (1, 0), (1, 0) => 1
  | (1, 0), (1, 1) => z2 0 1 0 0
  | (1, 1), (0, 1) => 1
  | (1, 1), (1, 0) => 1
  | (1, 1), (1, 1) => z2 0 (-1) 0 0
  | _, _ => 0

/-- `2 M_tBSM`, columns `(|0+⟩ ± |11⟩)/√2, (|0−⟩ ± |10⟩)/√2` (`eq:tbsm`). -/
def tbsmZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZsqrtI 2) := Matrix.of fun p k =>
  match k, p with
  | (0, 0), (0, 0) => 1
  | (0, 0), (0, 1) => 1
  | (0, 0), (1, 1) => z2 0 1 0 0
  | (0, 1), (0, 0) => 1
  | (0, 1), (0, 1) => 1
  | (0, 1), (1, 1) => z2 0 (-1) 0 0
  | (1, 0), (0, 0) => 1
  | (1, 0), (0, 1) => -1
  | (1, 0), (1, 0) => z2 0 1 0 0
  | (1, 1), (0, 0) => 1
  | (1, 1), (0, 1) => -1
  | (1, 1), (1, 0) => z2 0 (-1) 0 0
  | _, _ => 0

/-- `2 M_{B₂}`, columns `(|1−⟩ ± |01⟩)/√2, (|1+⟩ ± i|00⟩)/√2` (`eq:B2`). -/
def b2Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZsqrtI 2) := Matrix.of fun p k =>
  match k, p with
  | (0, 0), (1, 0) => 1
  | (0, 0), (1, 1) => -1
  | (0, 0), (0, 1) => z2 0 1 0 0
  | (0, 1), (1, 0) => 1
  | (0, 1), (1, 1) => -1
  | (0, 1), (0, 1) => z2 0 (-1) 0 0
  | (1, 0), (1, 0) => 1
  | (1, 0), (1, 1) => 1
  | (1, 0), (0, 0) => z2 0 0 0 1
  | (1, 1), (1, 0) => 1
  | (1, 1), (1, 1) => 1
  | (1, 1), (0, 0) => z2 0 0 0 (-1)
  | _, _ => 0

/-- The exact bases with their normalizations `M = n^{-1/2} M_R`. -/
def ejm : ExactBasis (ZsqrtI 2) := ⟨8, ejmZ⟩
/-- . -/
def pbsm : ExactBasis (ZsqrtI 2) := ⟨2, pbsmZ⟩
/-- . -/
def e2 : ExactBasis (ZsqrtI 2) := ⟨4, e2Z⟩
/-- . -/
def tbsm : ExactBasis (ZsqrtI 2) := ⟨4, tbsmZ⟩
/-- . -/
def b2 : ExactBasis (ZsqrtI 2) := ⟨4, b2Z⟩

set_option maxRecDepth 10000

theorem ejm_valid : ejm.UnitaryR ZsqrtI.conj ∧ ejm.LevelTwoR ZsqrtI.conj := by decide +kernel
theorem pbsm_valid : pbsm.UnitaryR ZsqrtI.conj ∧ pbsm.LevelTwoR ZsqrtI.conj := by decide +kernel
theorem e2_valid : e2.UnitaryR ZsqrtI.conj ∧ e2.LevelTwoR ZsqrtI.conj := by decide +kernel
theorem tbsm_valid : tbsm.UnitaryR ZsqrtI.conj ∧ tbsm.LevelTwoR ZsqrtI.conj := by decide +kernel
theorem b2_valid : b2.UnitaryR ZsqrtI.conj ∧ b2.LevelTwoR ZsqrtI.conj := by decide +kernel

/-- **The elegant joint measurement** (`eq:EJM`) is three-ebit localizable. -/
theorem ejm_threeEbit : IsNEbitLocalizable (pvmProj (ejm.M (ZsqrtI.embedding 2))) 3 :=
  threeEbit_of_mem_vaidman (ejm.vaidmanTwo _ ejm_valid.1 ejm_valid.2)

/-- **The partial Bell measurement** (`eq:pBSM`) is three-ebit localizable. -/
theorem pbsm_threeEbit : IsNEbitLocalizable (pvmProj (pbsm.M (ZsqrtI.embedding 2))) 3 :=
  threeEbit_of_mem_vaidman (pbsm.vaidmanTwo _ pbsm_valid.1 pbsm_valid.2)

/-- **`E₂`** (`eq:E2`) is three-ebit localizable. -/
theorem e2_threeEbit : IsNEbitLocalizable (pvmProj (e2.M (ZsqrtI.embedding 2))) 3 :=
  threeEbit_of_mem_vaidman (e2.vaidmanTwo _ e2_valid.1 e2_valid.2)

/-- **The twisted Bell measurement** (`eq:tbsm`) is three-ebit localizable. -/
theorem tbsm_threeEbit : IsNEbitLocalizable (pvmProj (tbsm.M (ZsqrtI.embedding 2))) 3 :=
  threeEbit_of_mem_vaidman (tbsm.vaidmanTwo _ tbsm_valid.1 tbsm_valid.2)

/-- **`B₂`** (`eq:B2`) is three-ebit localizable. -/
theorem b2_threeEbit : IsNEbitLocalizable (pvmProj (b2.M (ZsqrtI.embedding 2))) 3 :=
  threeEbit_of_mem_vaidman (b2.vaidmanTwo _ b2_valid.1 b2_valid.2)

end NLQC.Papers.PauwelsLocalization
