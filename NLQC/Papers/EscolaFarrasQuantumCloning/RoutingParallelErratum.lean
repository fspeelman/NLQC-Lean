module

public import NLQC.Papers.EscolaFarrasQuantumCloning.Parallel
public import NLQC.Core.Games.ParallelPMRoutingOperational

@[expose] public section

/-!
# Escolà-Farràs–Colisson Palais–Speelman: `thm:routing_n_parallel` is false as printed
-/

namespace NLQC.Papers.EscolaFarrasQuantumCloning

open NLQC NLQC.Core NLQC.Core.CloningGame NLQC.Core.CloningGame.PMOperational
open scoped ComplexOrder

/-- **Erratum to `thm:routing_n_parallel` (two rounds)**: the operational flag attack — Alice's
isometry `choiIso flagChoi` on the two intercepted BB84 qubits and the flag decoders — is accepted
by the printed two-round protocol with probability `457057/627264 > (1/2 + 1/(2√2))²`. -/
theorem thm_routing_n_parallel_false_two :
    IsIsometry (choiIso flagChoi) ∧
      pmOperationalAccept 2 0 (channelOf (choiIso flagChoi)) PMFlag.flagStrategy.encA
        PMFlag.flagStrategy.encB = 457057 / 627264 ∧
      (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ 2 < 457057 / 627264 := by
  rw [half_add_inv_two_sqrt_two]
  exact ⟨flag_operational.1, flag_operational.2, PMFlag.beta_sq_lt_flagValue⟩

/-- **Erratum to `thm:routing_n_parallel`**: for every `n ≥ 2` the printed (prepare-and-measure)
routing protocol executed `n` times in parallel is not `(1/2 + 1/(2√2))^n`-sound in the No-PE
model: some isometry `F` of Alice and decoders are accepted with larger probability. -/
theorem thm_routing_n_parallel_false {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : ParallelStrategy (Fin 2) n,
      ∃ F : Matrix ((((Fin n → Fin 2) × S.EA) × ((Fin n → Fin 2) × S.EB)) × Fin 1)
        (Fin n → Fin 2) ℂ, IsIsometry F ∧
        (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n <
          pmOperationalAccept n 0 (channelOf F) S.encA S.encB := by
  rw [half_add_inv_two_sqrt_two]
  exact exists_operational_beta_pow_lt hn

/-- **`thm:routing_n_parallel`, purified (Bell-test) reading**: true, the upper bound of
`thm:optimal2QCGparallel`. -/
theorem thm_routing_n_parallel_purified (n : ℕ) (S : ParallelStrategy (Fin 2) n) :
    S.value ≤ (1 / 2 + 1 / (2 * Real.sqrt 2)) ^ n :=
  (thm_optimal2QCGparallel n).1 S

end NLQC.Papers.EscolaFarrasQuantumCloning
