module

public import NLQC.Papers.AkibueMiyazaki.Localization
public import NLQC.Core.Localization.SchmidtNumberConverse

@[expose] public section

/-!
# Akibue–Miyazaki: resources of Schmidt number at most `d`
-/

namespace NLQC.Papers.AkibueMiyazaki

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core

section EqualSize

variable {ιA ιB Z : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
  [Fintype Z] [DecidableEq Z]

/-- **`lem:SchmidtNbound_implies_equalsize`**: a rank-one PVM `{|m_c⟩⟨m_c|}` (orthonormal and
complete `m`) is localizable by a mixed resource of Schmidt number at most `d` iff it is
localizable by a pure resource on `ℂ^d ⊗ ℂ^d`. -/
theorem schmidtNumber_iff_equalSize {m : Z → ιA × ιB → ℂ}
    (hm : ∀ c c', ∑ q, star (m c q) * m c' q = if c = c' then 1 else 0)
    (hcomp : ∑ c, pureState (m c) = 1) (d : ℕ) :
    IsLocalizableWithSchmidtNumber (fun c => pureState (m c)) d ↔
      ∃ γ : Fin d × Fin d → ℂ, IsUnitVector γ ∧
        IsLocalizableStochastic γ fun c => pureState (m c) := by
  simpa using isLocalizableWithSchmidtNumber_iff hm hcomp (Fin d)

/-- For two qubits, Schmidt number at most two is a pure resource on `ℂ² ⊗ ℂ²`. -/
theorem twoQubit_schmidtNumber_iff {m : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℂ}
    (hm : ∀ c c', ∑ q, star (m c q) * m c' q = if c = c' then 1 else 0) :
    IsLocalizableWithSchmidtNumber (fun c => pureState (m c)) 2 ↔
      ∃ γ : Fin 2 × Fin 2 → ℂ, IsUnitVector γ ∧
        IsLocalizableStochastic γ fun c => pureState (m c) :=
  schmidtNumber_iff_equalSize hm (sum_pureState_eq_one_of_orthonormal hm rfl) 2

end EqualSize

section TheoremTwo

variable {Q Z : Type} [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]

/-- **Theorem 2** (`thm:lcalizable=nice`) with resources of Schmidt number at most `d`: an
orthonormal basis `{M_k}` of `ℂ^{Q × Q}` (`|Z| = d²`) with an invertible element is localizable
by a mixed resource of Schmidt number at most `d = |Q|` on arbitrary finite registers iff
`M_k M_k† = I/d` for all `k` and `{M_j⁻¹ M_i}_i` is nice for every `j`. -/
theorem theoremTwo_schmidtNumber {M : Z → Matrix Q Q ℂ}
    (horth : ∀ k k', hsInner (M k) (M k') = if k = k' then 1 else 0)
    (hcard : Fintype.card Z = Fintype.card (Q × Q)) {k₀ : Z} (hk₀ : (M k₀).det ≠ 0) :
    IsLocalizableWithSchmidtNumber (fun k => pureState (matVec (M k))) (Fintype.card Q) ↔
      (∀ k, M k * (M k)ᴴ = ((Fintype.card Q : ℂ)⁻¹) • 1) ∧
        ∀ j, NLQC.Math.IsNice fun i => (M j)⁻¹ * M i := by
  rw [isLocalizableWithSchmidtNumber_iff (μ := fun k => matVec (M k)) horth
    (sum_pureState_eq_one_of_orthonormal horth hcard) Q]
  exact theoremTwo horth hcard hk₀

end TheoremTwo

/-- The partial Bell basis is orthonormal. -/
theorem pbsmMat_orthonormal (k k' : Fin 2 × Fin 2) :
    hsInner (pbsmMat k) (pbsmMat k') = if k = k' then 1 else 0 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← sq, hs]
  fin_cases k <;> fin_cases k' <;>
    simp [hsInner, pbsmMat, Fintype.sum_prod_type, Fin.sum_univ_two, hinv] <;> norm_num

/-- **The partial Bell measurement needs Schmidt number at least three.** -/
theorem pbsm_not_schmidtNumber_two :
    ¬ IsLocalizableWithSchmidtNumber (fun k => pureState (matVec (pbsmMat k))) 2 := by
  intro h
  rw [twoQubit_schmidtNumber_iff (m := fun k => matVec (pbsmMat k)) pbsmMat_orthonormal] at h
  exact pbsm_not_localizable h

end NLQC.Papers.AkibueMiyazaki
