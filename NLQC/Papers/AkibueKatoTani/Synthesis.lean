module

public import NLQC.Core.Unitaries.QubitMixedUnitary
public import NLQC.Core.Unitaries.ProbabilisticSynthesis
public import NLQC.Core.Channels.MixtureLowerBound

@[expose] public section

/-!
# Akibue–Kato–Tani: probabilistic unitary synthesis
-/

namespace NLQC.Papers.AkibueKatoTani

open Matrix NLQC NLQC.Core

/-- **[AKT, `lemma:1QMES`]** -/
theorem lemma_1QMES {X : Type*} [Fintype X] (r : X → ℝ) {U : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ x, U x ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (M : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (μ : Fin 4 → ℝ)
      (W : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
      Mᴴ * M = 1 ∧ (∀ i, W i ∈ unitaryGroup (Fin 2) ℂ) ∧
      (∀ p i, M p i = invSqrtTwo * W i p.1 p.2) ∧
      ∑ x, (r x : ℂ) • vecMulVec (matVec (U x)) (star (matVec (U x))) =
        M * diagonal (fun i => (μ i : ℂ)) * Mᴴ :=
  exists_unitary_eigenbasis r hU

/-- **[AKT, `lemma:1Qdiamondnorm`]** with the paper's unnormalized Choi operator
`J(Υ) = 2 · choiMatrix Υ` on one qubit. -/
theorem lemma_1Qdiamondnorm {X : Type*} [Fintype X] (p q : X → ℝ)
    {U : X → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ x, U x ∈ unitaryGroup (Fin 2) ℂ) :
    diamondNorm (∑ x, (p x : ℂ) • adConj (U x) - ∑ x, (q x : ℂ) • adConj (U x)) =
      traceNorm ((2 : ℂ) • choiMatrix
        (∑ x, (p x : ℂ) • adConj (U x) - ∑ x, (q x : ℂ) • adConj (U x))) / 2 := by
  have h : ∑ x, (p x : ℂ) • adConj (U x) - ∑ x, (q x : ℂ) • adConj (U x) =
      ∑ x, ((p x - q x : ℝ) : ℂ) • adConj (U x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; exact (sub_smul _ _ _).symm
  rw [h, diamondNorm_eq_traceNorm_choiMatrix _ hU, traceNorm_smul]
  norm_num

/-- **[AKT, Lemma 4.2]** -/
theorem lemma_upperbound {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) {ε : ℝ}
    (hcover : ∀ W ∈ unitaryGroup ι ℂ, ∃ x, diamondError (adConj W) (adConj (V x)) ≤ ε) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) ≤ ε ^ 2 :=
  exists_mixture_diamondError_le_sq (mem_unitaryGroup_iff'.mp hU)
    (fun x => mem_unitaryGroup_iff'.mp (hV x))
    fun W hW => hcover W (mem_unitaryGroup_iff'.mpr hW)

/-- **[AKT, Lemma 4.1]** For unitaries `U` and `Vₓ` on `ℂᵈ` (`d ≥ 2`), let
`ε = minₓ diamondError(Ad_U, Ad_{Vₓ})` and `δ = 1 - √(1 - ε²)`. Then
`2ε²/d ≤ (4δ/d)(1 - δ/d)` and every probability vector `p` has
`(4δ/d)(1 - δ/d) ≤ diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})`. -/
theorem lemma_lowerbound {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (hd : 2 ≤ Fintype.card ι) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    {V : X → Matrix ι ι ℂ} (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) :
    let ε := ⨅ x, diamondError (adConj U) (adConj (V x))
    let δ := 1 - √(1 - ε ^ 2)
    let d : ℝ := Fintype.card ι
    2 / d * ε ^ 2 ≤ 4 * δ / d * (1 - δ / d) ∧
      ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
        4 * δ / d * (1 - δ / d) ≤ diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) := by
  intro ε δ d
  have hVi : ∀ x, IsIsometry (V x) := fun x => mem_unitaryGroup_iff'.mp (hV x)
  have hε : ε = deterministicError U V := rfl
  have hd' : (2 : ℝ) ≤ d := by simp only [d]; exact_mod_cast hd
  refine ⟨two_div_mul_sq_le_mixtureBound hd' ?_ ?_, fun p hp hp1 =>
    le_diamondError_mixture hd hU hV ?_ (fun x => ?_) p hp hp1⟩
  · rw [hε]; exact deterministicError_nonneg U V
  · rw [hε]; exact deterministicError_le_one (mem_unitaryGroup_iff'.mp hU) hVi
  · rw [hε]; exact deterministicError_nonneg U V
  · rw [hε]; exact deterministicError_le U V x

/-- **[AKT, Theorem 4.3]** For unitaries `U` and `Vₓ` on `ℂᵈ` (`d ≥ 2`), with
`ε_U = minₓ diamondError(Ad_U, Ad_{Vₓ})`, `δ_U = 1 - √(1 - ε_U²)` and the cover radius
`ε = sup_W minₓ diamondError(Ad_W, Ad_{Vₓ})` over all unitaries `W`:
`(4δ_U/d)(1 - δ_U/d) ≤ min_p diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ}) ≤ ε²`, and the minimum over
probability vectors is attained. -/
theorem thm_main1 {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (hd : 2 ≤ Fintype.card ι) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    {V : X → Matrix ι ι ℂ} (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) :
    mixtureLowerBound (Fintype.card ι) (deterministicError U V) ≤ mixtureError U V ∧
      mixtureError U V ≤ coverRadius V ^ 2 ∧
      ∃ p ∈ probSimplex X, mixtureDiamondError U V p = mixtureError U V :=
  ⟨(mixtureError_bounds hd hU hV).1, (mixtureError_bounds hd hU hV).2,
    exists_mixtureError_eq U fun x => mem_unitaryGroup_iff'.mp (hV x)⟩

/-- **[AKT, Theorem 4.3], simplified version** (`ineq:worstbound`): with `ε` the cover radius
and `δ = 1 - √(1 - ε²)`, `(4δ/d)(1 - δ/d) ≤ sup_W min_p diamondError(Ad_W, ∑ₓ pₓ Ad_{Vₓ}) ≤ ε²`.
-/
theorem thm_main1_worst {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (hd : 2 ≤ Fintype.card ι) {V : X → Matrix ι ι ℂ} (hV : ∀ x, V x ∈ unitaryGroup ι ℂ) :
    mixtureLowerBound (Fintype.card ι) (coverRadius V) ≤ worstMixtureError V ∧
      worstMixtureError V ≤ coverRadius V ^ 2 :=
  worstMixtureError_bounds hd hV

end NLQC.Papers.AkibueKatoTani
