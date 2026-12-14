module

public import NLQC.Core.Games.ParallelPMRouting

@[expose] public section

/-!
# Escolà-Farràs–Speelman: the printed (prepare-and-measure) parallel f-routing protocol
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanParallel

open NLQC.Core NLQC.Core.CloningGame NLQC.Core.ParallelWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {m : ℕ}

/-- **The printed parallel f-routing protocol (prepare-and-measure), `γ = 0`**: for a uniform
target string, every fixed-state strategy passes all `m` rounds with probability at most
`((1 + β)/2)^m`, and the product phase-covariant cloner passes with probability `β^m`. -/
theorem routing_prepareMeasure_parallel_bracket :
    (∀ S : ParallelStrategy (Fin 2) m, S.pmValue ≤ ((1 + BB84Game.beta) / 2) ^ m) ∧
      ∃ S : ParallelStrategy (Fin 2) m, S.pmValue = BB84Game.beta ^ m :=
  parallelPMValue_bracket

/-- **Random functions for the printed (prepare-and-measure) parallel f-routing protocol**: with
`b = ((1 + β)/2)^m`, `e² b ≤ t ≤ 1`, `m ≤ n`, `2q + k ≤ n` and `14 ln(1 + 6/t)/t ≤ 2^k`, except
for a fraction `exp(-4^n t/2)` of the functions `f : X × Y → {0,1}^m`, every `q`-qubit strategy
passes all `m` rounds with average probability at most `2t`. -/
theorem thm_main_routing_prepareMeasure_parallel_direct {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q k : ℕ) (hmn : m ≤ n) (hq : 2 * q + k ≤ n) {t : ℝ}
    (ht1 : t ≤ 1) (htb : Real.exp 2 * pmRoutingBound m ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    labelFunctionProb (fun f => ParallelPMRoutingBeats (X := X) (Y := Y) q m f (2 * t)) ≤
      Real.exp (-(4 ^ n * t / 2)) :=
  labelFunctionProb_parallelPMRoutingBeats_le_of_pow hX hY q m k hmn hq ht1 htb hk

end NLQC.Papers.EscolaFarrasSpeelmanParallel
