module

public import NLQC.Core.Protocols.QubitSupport

@[expose] public section

/-!
# Akibue–Kato–Tani: the support lemma for qubits
-/

namespace NLQC.Papers.AkibueKatoTani

open Matrix NLQC NLQC.Core

open scoped Classical in
/-- **[AKT, `lemma:support`]** For a finite `ε`-cover `Vₓ` of the qubit unitaries (in
`diamondError = ½‖·‖⋄`) and a qubit unitary `U`,
`min_p diamondError(Ad_U, ∑_{x∈X} pₓ Ad_{Vₓ}) = min_q diamondError(Ad_U, ∑_{x∈X̂} qₓ Ad_{Vₓ})`
with `X̂ = {x | diamondError(Ad_U, Ad_{Vₓ}) ≤ 2ε}` nonempty. -/
theorem lemma_support {X : Type} [Fintype X] [Nonempty X] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) {V : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) {ε : ℝ}
    (hcover : ∀ W ∈ unitaryGroup (Fin 2) ℂ, ∃ x, diamondError (adConj W) (adConj (V x)) ≤ ε) :
    Nonempty {x // diamondError (adConj U) (adConj (V x)) ≤ 2 * ε} ∧
      mixtureError U V =
        mixtureError U (fun y : {x // diamondError (adConj U) (adConj (V x)) ≤ 2 * ε} => V y) :=
  ⟨(mixtureError_support_eq hU hV hcover).1, (mixtureError_support_eq hU hV hcover).2.symm⟩

/-- **[AKT, `lemma:support`], pointwise form**: every probability vector `p` on `X` is matched by
a probability vector `q` supported on `X̂` with no larger mixture error. -/
theorem lemma_support_le {X : Type} [Fintype X] [Nonempty X] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) {V : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) {ε : ℝ}
    (hcover : ∀ W ∈ unitaryGroup (Fin 2) ℂ, ∃ x, diamondError (adConj W) (adConj (V x)) ≤ ε)
    {p : X → ℝ} (hp : p ∈ probSimplex X) :
    ∃ q ∈ probSimplex X, (∀ x, q x ≠ 0 → diamondError (adConj U) (adConj (V x)) ≤ 2 * ε) ∧
      mixtureDiamondError U V q ≤ mixtureDiamondError U V p :=
  exists_mixture_supported_le hU hV hcover hp

open scoped Classical in
/-- **[AKT, `thm:main2`], quadratic improvement.** If `Vₓ` is a finite `ε`-cover of the qubit
unitaries, then mixing only the elements within `2ε` of the target already achieves error
`≤ ε²`. -/
theorem thm_main2_quadratic {X : Type} [Fintype X] [Nonempty X]
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    {V : X → Matrix (Fin 2) (Fin 2) ℂ} (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) {ε : ℝ}
    (hcover : ∀ W ∈ unitaryGroup (Fin 2) ℂ, ∃ x, diamondError (adConj W) (adConj (V x)) ≤ ε) :
    mixtureError U (fun y : {x // diamondError (adConj U) (adConj (V x)) ≤ 2 * ε} => V y) ≤
      ε ^ 2 := by
  rw [(mixtureError_support_eq hU hV hcover).2]
  obtain ⟨p, hp0, hp1, hp⟩ := exists_mixture_diamondError_le_sq (mem_unitaryGroup_iff'.mp hU)
    (fun x => mem_unitaryGroup_iff'.mp (hV x)) (η := ε) fun W hW =>
      hcover W (mem_unitaryGroup_iff'.mpr hW)
  exact (mixtureError_le ⟨hp0, hp1⟩).trans hp

end NLQC.Papers.AkibueKatoTani
