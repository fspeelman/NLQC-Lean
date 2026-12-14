module

public import NLQC.Papers.BluhmComplexity.PauliToCDQS
public import NLQC.Papers.HasegawaMataraarachchi.SignRankRouting
public import NLQC.Core.Protocols.ResourceCopiesRank

@[expose] public section

/-!
# Section 5 of Bluhm et al.: routing lower bounds for `f`-measure and the coherent tasks
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {RA RB : Type} [Fintype RA] [Fintype RB] [DecidableEq RB]

theorem schmidtRank_bellRes_le : schmidtRank bellRes ≤ 2 :=
  (schmidtRank_le_card_left bellRes).trans (by simp)

omit [DecidableEq X] [DecidableEq Y] in
theorem signRank_le_of_route_exact {f : X → Y → Bool}
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} (hP : IsRoute P f 0) {d : ℕ}
    (hd : schmidtRank P.resource ≤ d) : NLQC.Math.signRank f ≤ d ^ 4 + 1 :=
  (NLQC.Papers.HasegawaMataraarachchi.thm_main_diamond (δ := 0)
    (isRouteErr_self_iff.mpr hP) (by norm_num)).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left hd 4) 1)

omit [DecidableEq X] [DecidableEq Y] in
/-- **`f`-measure inherits the sign-rank lower bound of `f`-route** (Section 5): an exact
`f`-measure`(I, H)` protocol with `n` copies of `η` gives (Theorem 1) an exact `f`-routing
protocol with `2n` copies, so `signrank(S_f) ≤ SR(η)^{8n} + 1`. -/
theorem exact_measure_signRank {f : X → Y → Bool} {η : RA × RB → ℂ} {n : ℕ}
    (h : MeasureWith f η n 0) : NLQC.Math.signRank f ≤ schmidtRank η ^ (8 * n) + 1 := by
  have hc := measure_cdqs_arrow h
  simp only [mul_zero, Real.sqrt_zero, max_self] at hc
  have hr := cdqs_route_arrow hc
  simp only [mul_zero, Real.sqrt_zero, max_self] at hr
  obtain ⟨P, hR, hP⟩ := hr
  refine (signRank_le_of_route_exact hP hR.schmidtRank_le).trans (le_of_eq ?_)
  rw [← pow_mul]
  ring_nf

/-- **`Cf-SWAP` inherits the sign-rank lower bound**: exact `Cf-SWAP` with `n` copies of `η`
has `signrank(S_f) ≤ SR(η)^{4n} + 1`. -/
theorem exact_cfswap_signRank {f : X → Y → Bool} {η : RA × RB → ℂ} {n : ℕ}
    (h : CfUWith f swapTarget η n 0 0) : NLQC.Math.signRank f ≤ schmidtRank η ^ (4 * n) + 1 := by
  obtain ⟨P, hR, hP⟩ := cfswap_routeWith h
  refine (signRank_le_of_route_exact hP hR.schmidtRank_le).trans (le_of_eq ?_)
  rw [← pow_mul, mul_comm]

/-- **`Cf-PAULI` inherits the sign-rank lower bound** (via `thm:PaulitoCDQS` and CDQS ⇒
`f`-route): exact `Cf-PAULI` with `n` copies of `η` and `m` Bell pairs has
`signrank(S_f) ≤ (SR(η)^{2n} 2^{2m+4})^4 + 1`. -/
theorem exact_cfpauli_signRank [Inhabited X] [Inhabited Y] {f : X → Y → Bool}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : Vᴴ * V = 1) {η : RA × RB → ℂ} {n m : ℕ}
    (h : CfUWith f (pauliTarget V) η n m 0) :
    NLQC.Math.signRank f ≤ (schmidtRank η ^ (2 * n) * 2 ^ (2 * m + 4)) ^ 4 + 1 := by
  have hc := thm_PaulitoCDQS f hV h
  simp only [mul_zero, Real.sqrt_zero, max_self] at hc
  obtain ⟨C, hR, hcor, hsec⟩ := hc
  obtain ⟨P, eA, eB, hres, hP⟩ := cdqs_to_routing hcor hsec
  simp only [mul_zero, Real.sqrt_zero, mul_zero, max_self] at hP
  refine signRank_le_of_route_exact hP ?_
  rw [schmidtRank_congr eA eB hres]
  exact hR.schmidtRank_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    schmidtRank_bellRes_le _))

/-- **`Cf-PHASE` inherits the sign-rank lower bound**: exact `Cf-PHASE` with `n` copies of `η`
and `m` Bell pairs has `signrank(S_f) ≤ (SR(η)^{2n} 2^{2m+6})^4 + 1`. -/
theorem exact_phase_signRank [Inhabited X] [Inhabited Y] {f : X → Y → Bool} {η : RA × RB → ℂ}
    {n m : ℕ} (h : PhaseWith f η n m 0) :
    NLQC.Math.signRank f ≤ (schmidtRank η ^ (2 * n) * 2 ^ (2 * m + 6)) ^ 4 + 1 := by
  have := exact_cfpauli_signRank (V := 1) (by simp)
    (phase_to_cfpauli f (V := 1) (by simp) (by simp) h)
  rwa [show 2 * (m + 1) + 4 = 2 * m + 6 by ring] at this

end NLQC.Papers.BluhmComplexity
