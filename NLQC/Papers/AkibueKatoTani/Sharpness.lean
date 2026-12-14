module

public import NLQC.Core.Unitaries.SharpUpperFamily
public import NLQC.Core.Unitaries.SharpLowerFamily

@[expose] public section

/-!
# Akibue–Kato–Tani: sharpness of the bounds (Appendix C)
-/

namespace NLQC.Papers.AkibueKatoTani

open Matrix NLQC NLQC.Core Real

/-- **[AKT, Appendix C, upper bound]**: `𝐕_ε` covers all unitaries within `ε`. -/
theorem appC_upper_cover {κ : Type} [Fintype κ] [DecidableEq κ] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {W : Matrix (Option (Option κ)) (Option (Option κ)) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) :
    ∃ V ∈ sharpUpperSet κ ε, diamondError (adConj W) (adConj V) ≤ ε :=
  exists_mem_sharpUpperSet_le hε0 hε1 hW

/-- **[AKT, `ineq:AL_convex`]**: every finite mixture of `𝐕_ε` has error at least `ε²` for the
target `R(π/2) ⊕ 1`. -/
theorem appC_upper_convex {κ : Type} [Fintype κ] [DecidableEq κ] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {X : Type} [Fintype X]
    {V : X → Matrix (Option (Option κ)) (Option (Option κ)) ℂ}
    (hV : ∀ x, V x ∈ sharpUpperSet κ ε) (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    ε ^ 2 ≤ diamondError (adConj (rotBlock (π / 2))) (∑ x, (p x : ℂ) • adConj (V x)) :=
  sq_le_diamondError_sharpUpper hε0 hε1 hV p hp0 hp1

/-- **[AKT, Appendix C]: the upper bound `ε²` of `ineq:worstbound` is sharp.** For every
`η > 0` a finite nonempty `F ⊆ 𝐕_ε` has `ε² ≤ sup_W min_p error ≤ (cover radius)² ≤ (ε + η)²`. -/
theorem appC_upper_sharp {κ : Type} [Fintype κ] [DecidableEq κ] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset (Matrix (Option (Option κ)) (Option (Option κ)) ℂ),
      F.Nonempty ∧ (∀ V ∈ F, V ∈ sharpUpperSet κ ε) ∧
      ε ^ 2 ≤
        worstMixtureError (fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) ∧
      worstMixtureError (fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) ≤
        coverRadius (fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) ^ 2 ∧
      coverRadius (fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) ≤
        ε + η := by
  obtain ⟨F, hne, hFA, hcov, hworst⟩ := exists_finite_sharpUpper (κ := κ) hε0 hε1 hη
  have : Nonempty F := hne.coe_sort
  have hd : 2 ≤ Fintype.card (Option (Option κ)) := by
    rw [Fintype.card_option, Fintype.card_option]; omega
  exact ⟨F, hne, hFA, hworst, (worstMixtureError_bounds hd
    (V := fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) fun v : F =>
    mem_unitaryGroup_of_mem_sharpUpperSet (hFA v v.2)).2, hcov⟩

/-- **[AKT, `ineq:A_epsilon`]**: every element of `𝐖_ε` is at least `ε` from the identity. -/
theorem appC_lower_epsilon {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {W : Matrix ι ι ℂ} (hW : W ∈ sharpLowerSet ι ε) :
    ε ≤ diamondError (adConj (1 : Matrix ι ι ℂ)) (adConj W) :=
  le_diamondError_of_mem_sharpLowerSet hε0 hε1 hW

/-- **[AKT, `ineq:A_supW`]**: for every state `ρ = S diag(q) S†` and unitary `V₀ = R S†` some
`W ∈ 𝐖_ε` has `|Tr(ρ V₀† W)| ≥ 1 - 2δ/d`. -/
theorem appC_lower_supW {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 2 ≤ Fintype.card ι)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {R S : Matrix ι ι ℂ} (hR : IsIsometry R)
    (hS : IsIsometry S) {q : ι → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1) :
    ∃ W ∈ sharpLowerSet ι ε,
      1 - 2 * (1 - √(1 - ε ^ 2)) / Fintype.card ι ≤ ‖traceForm R S q W‖ :=
  exists_mem_sharpLowerSet_traceForm hd hε0 hε1 hR hS hq0 hq1

/-- **[AKT, Appendix C]: the lower bound of `ineq:worstbound` is sharp.** For every `η > 0` a
finite nonempty `F ⊆ 𝐖_ε` has cover radius `ε' ≥ ε` and
`(4δ/d)(1 - δ/d) ≤ (4δ'/d)(1 - δ'/d) ≤ sup_W min_p error ≤ (4δ/d)(1 - δ/d) + η`. -/
theorem appC_lower_sharp {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 2 ≤ Fintype.card ι)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset (Matrix ι ι ℂ), F.Nonempty ∧ (∀ W ∈ F, W ∈ sharpLowerSet ι ε) ∧
      ε ≤ coverRadius (fun W : F => (W : Matrix ι ι ℂ)) ∧
      mixtureLowerBound (Fintype.card ι) ε ≤
        mixtureLowerBound (Fintype.card ι) (coverRadius (fun W : F => (W : Matrix ι ι ℂ))) ∧
      mixtureLowerBound (Fintype.card ι) (coverRadius (fun W : F => (W : Matrix ι ι ℂ))) ≤
        worstMixtureError (fun W : F => (W : Matrix ι ι ℂ)) ∧
      worstMixtureError (fun W : F => (W : Matrix ι ι ℂ)) ≤
        mixtureLowerBound (Fintype.card ι) ε + η := by
  obtain ⟨F, hne, hFA, hcov, hworst⟩ := exists_finite_sharpLower hd hε0 hε1 hη
  have : Nonempty F := hne.coe_sort
  have hd' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  exact ⟨F, hne, hFA, hcov, mixtureLowerBound_mono hd' hε0 hcov,
    (worstMixtureError_bounds hd (V := fun W : F => (W : Matrix ι ι ℂ))
      fun v : F => (hFA v v.2).1).1, hworst⟩

end NLQC.Papers.AkibueKatoTani
