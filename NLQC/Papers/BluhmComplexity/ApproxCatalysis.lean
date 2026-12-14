module

public import NLQC.Core.CDQS.UniformDecoupling
public import NLQC.Papers.BluhmComplexity.LeakageSharpness

@[expose] public section

/-!
# `lem:approx-catalysis`: the uniform environment step
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC
open scoped Kronecker ComplexOrder

section Protocol

variable {QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]

/-- The global isometry of a one-round protocol: input `QA ⊗ QB` (with the resource inserted)
to output `OA ⊗ OB` and the final environments `E_A ⊗ E_B`. -/
noncomputable def protocolStine (P : ControlledNLQC Unit Unit QA QB OA OB) :
    Matrix ((OA × OB) × (P.EA × P.EB)) (QA × QB) ℂ :=
  globalIsometryRegrouped P.resource (P.encA ()) (P.encB ()) (P.decA () ()) (P.decB () ())

theorem isIsometry_protocolStine (P : ControlledNLQC Unit Unit QA QB OA OB) :
    IsIsometry (protocolStine P) :=
  (isIsometry_globalIsometry P.resource_unit (P.encA_isometry ()) (P.encB_isometry ())
    (P.decA_isometry () ()) (P.decB_isometry () ())).submatrix_equiv
      (outputRegroup OA OB P.EA P.EB) (Equiv.refl _)

/-- **Uniform final environment** (the corrected first step of `lem:approx-catalysis`). A
protocol that `δ`-implements an isometry `W` with `δ < 1` leaves one input-independent final
environment state `Θ`: `‖((G - W ⊗ Θ) ⊗ 1_R) ψ‖² ≤ 2δ ‖ψ‖²` for every finite reference `R`
and every `ψ ∈ (QA ⊗ QB) ⊗ R`. -/
theorem exists_uniform_final_env [Nonempty QA] [Nonempty QB]
    (P : ControlledNLQC Unit Unit QA QB OA OB) {W : Matrix (OA × OB) (QA × QB) ℂ}
    (hW : IsIsometry W) {δ : ℝ} (h : ImplementsUnitary P W δ) (hδ : δ < 1) :
    ∃ Θ : P.EA × P.EB → ℂ, star Θ ⬝ᵥ Θ = 1 ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (ψ : (QA × QB) × R → ℂ),
        ∑ p, ‖(((protocolStine P - envProd W Θ) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) p‖ ^ 2 ≤
          2 * δ * ∑ p, ‖ψ p‖ ^ 2 := by
  have hch : P.channel () () = channelOf (protocolStine P) := rfl
  have hd : diamondError (channelOf (protocolStine P)) (adConj W) ≤ δ := by
    rw [← hch]; exact h
  obtain ⟨Θ, hΘ, hb⟩ := exists_uniform_env_ref (isIsometry_protocolStine P) hW
    (hd.trans_lt hδ)
  refine ⟨Θ, hΘ, fun R _ _ ψ => (hb R ψ).trans ?_⟩
  have := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => sq_nonneg ‖ψ p‖
  nlinarith

end Protocol

/-! ### The quantifier order: per-input environments versus one environment -/

section Quantifier

/-- The leaking isometry `|s⟩ ↦ |s⟩ ⊗ |φ_s⟩` on one qubit. -/
noncomputable abbrev leakIso (c t : ℝ) :
    Matrix ((Fin 2 × Unit) × (Unit × Fin 2)) (Fin 2 × Unit) ℂ :=
  leakStine (QA := Fin 2) (QB := Unit) id c t

/-- The constant-environment candidate `|s⟩ ↦ |s⟩ ⊗ |Θ⟩`. -/
noncomputable abbrev constEnv (Θ : Unit × Fin 2 → ℂ) :
    Matrix ((Fin 2 × Unit) × (Unit × Fin 2)) (Fin 2 × Unit) ℂ :=
  envProd (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) Θ

/-- **Per input, the environment is exact**: on the basis input `|s⟩` the leaking isometry
equals `1 ⊗ Θ` with `Θ = φ_s`. -/
theorem leak_env_per_input {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (s : Fin 2) :
    ∃ Θ : Unit × Fin 2 → ℂ, star Θ ⬝ᵥ Θ = 1 ∧
      ∀ p, leakIso c t p (s, ()) = constEnv Θ p (s, ()) := by
  refine ⟨fun e => leakVec c t s e.2, ?_, fun p => ?_⟩
  · have h := leakVec_overlap hct s s
    simp only [↓reduceIte] at h
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Finset.univ_unique,
      Finset.sum_singleton]
    rw [← h]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  · obtain ⟨⟨a, u⟩, ⟨u', m⟩⟩ := p
    cases u; cases u'
    by_cases ha : a = s
    · subst ha; simp [leakStine, envProd]
    · simp [leakStine, envProd, ha]

/-- **No single environment is exact**: for every `Θ` one of the two basis inputs has squared
error at least `(1 - c)/2`, the diamond error of the leaking channel. -/
theorem leak_env_uniform_ge {c t : ℝ} (hct : c ^ 2 + t ^ 2 = 1) (Θ : Unit × Fin 2 → ℂ) :
    ∃ s : Fin 2, (1 - c) / 2 ≤
      ∑ p, ‖(leakIso c t - constEnv Θ) p (s, ())‖ ^ 2 := by
  have hcol : ∀ s : Fin 2, ∑ p, ‖(leakIso c t - constEnv Θ) p (s, ())‖ ^ 2 =
      ∑ m, ‖leakVec c t s m - Θ ((), m)‖ ^ 2 := by
    intro s
    simp only [Matrix.sub_apply, leakStine, envProd, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.univ_unique, Finset.sum_singleton, Prod.mk.injEq, and_true, Matrix.one_apply, id]
    rw [Finset.sum_eq_single s (fun a _ ha => by simp [ha]) (by simp)]
    simp
  have hpar : ∀ x y θ : ℂ, ‖x - y‖ ^ 2 ≤ 2 * ‖x - θ‖ ^ 2 + 2 * ‖y - θ‖ ^ 2 := by
    intro x y θ
    have h2 : ‖x - y‖ ≤ ‖x - θ‖ + ‖y - θ‖ := by
      calc ‖x - y‖ = ‖(x - θ) - (y - θ)‖ := by ring_nf
        _ ≤ ‖x - θ‖ + ‖y - θ‖ := norm_sub_le _ _
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖x - θ‖ - ‖y - θ‖)]
  have hdiff : ∑ m, ‖leakVec c t 0 m - leakVec c t 1 m‖ ^ 2 = 2 - 2 * c := by
    simp only [leakVec, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub]
    have e1 : ((1 : ℂ) - (c : ℂ)) = ((1 - c : ℝ) : ℂ) := by push_cast; ring
    rw [e1, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    nlinarith
  have hsum : 2 - 2 * c ≤ 2 * ∑ m, ‖leakVec c t 0 m - Θ ((), m)‖ ^ 2 +
      2 * ∑ m, ‖leakVec c t 1 m - Θ ((), m)‖ ^ 2 := by
    rw [← hdiff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => hpar _ _ _
  by_cases h0 : (1 - c) / 2 ≤ ∑ m, ‖leakVec c t 0 m - Θ ((), m)‖ ^ 2
  · exact ⟨0, by rw [hcol]; exact h0⟩
  · exact ⟨1, by rw [hcol]; linarith⟩

end Quantifier

end NLQC.Papers.BluhmComplexity
