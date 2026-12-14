module

public import NLQC.Core.CDQS.CDQSPar
public import NLQC.Core.Protocols.ResourceCopies
public import NLQC.Core.Unitaries.TwoQubitCore
public import NLQC.Papers.BluhmComplexity.RouteToMeasure
public import NLQC.Papers.BluhmComplexity.CDQSToRoute
public import NLQC.Papers.BluhmComplexity.MeasureToCDQS

@[expose] public section

/-!
# Theorem 1: `f`-route, `f`-measure and CDQS are equivalent
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core Filter Topology

variable {X Y : Type}

/-! ### The tasks -/

/-- **Qubit `f`-routing** with `n` copies of `η` and error `ε`. -/
def RouteWith (f : X → Y → Bool) {RA RB : Type} (η : RA × RB → ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
    ResourceCopies P.resource η n ∧ IsRoute P f ε

/-- **`f`-measure`(I, H)`** with `n` copies of `η` and diamond error `ε`. -/
def MeasureWith (f : X → Y → Bool) {RA RB : Type} (η : RA × RB → ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
    ResourceCopies P.resource η n ∧ ImplementsControlled P f (measureIH Unit) ε

/-- **Qubit CDQS**, `ε`-correct and `ε`-secure, with `n` copies of `η`. -/
def CDQSWith (f : X → Y → Bool) {RA RB : Type} (η : RA × RB → ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ C : CDQS X Y (Fin 2), ResourceCopies C.resource η n ∧ C.Correct f ε ∧ C.Secure f ε

/-- **CDQS'** with secret type `S`, `ε`-correct and `δ`-secure, with `n` copies of `η`. -/
def CDQSPrimeWith (S : Type) [Fintype S] [DecidableEq S] (f : X → Y → Bool) {RA RB : Type}
    (η : RA × RB → ℂ) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∃ C : CDQS X Y S, ResourceCopies C.resource η n ∧ C.CorrectC f ε ∧ C.SecureC f δ

variable {f : X → Y → Bool} {RA RB : Type} {η : RA × RB → ℂ} {n : ℕ}

/-! ### The arrows -/

/-- **CDQS ⇒ `f`-route**, same copies. -/
theorem cdqs_route_arrow [Fintype X] [Fintype Y] {ε : ℝ} (h : CDQSWith f η n ε) :
    RouteWith f η n (max ε (2 * √(2 * ε))) := by
  obtain ⟨C, hC, hc, hs⟩ := h
  obtain ⟨P, eA, eB, hres, hP⟩ := cdqs_to_routing hc hs
  refine ⟨P, hC.congr eA eB hres, ?_⟩
  simpa using hP

/-- **`f`-route ⇒ `f`-measure** (`lem:frouteTOfmeasure`), `2n` copies. -/
theorem route_measure_arrow {ε : ℝ} (h : RouteWith f η n ε) : MeasureWith f η (2 * n) (2 * ε) := by
  obtain ⟨P, hP, hR⟩ := h
  refine ⟨routeToMeasure P f, ?_, routing_to_measurement hR⟩
  rw [two_mul]
  exact (hP.prod hP).congr
    ((Equiv.uniqueProd P.RA Unit).prodCongr (Equiv.refl P.RA))
    ((Equiv.uniqueProd P.RB Unit).prodCongr (Equiv.refl P.RB))
    (fun r => routeToMeasure_resource P f r)

/-- **`f`-measure ⇒ CDQS'** (`lem:fmeasureTOcdqs`), same copies. -/
theorem measure_cdqsPrime_arrow {ε : ℝ} (h : MeasureWith f η n ε) :
    CDQSPrimeWith (Fin 2) f η n ε (√ε) := by
  obtain ⟨P, hP, hM⟩ := h
  obtain ⟨hc, hs⟩ := measurement_to_cdqsPrime P hM
  exact ⟨measureCDQS P, hP, hc, hs⟩

/-- **Two CDQS' instances** in parallel hide a pair of secrets, `2n` copies. -/
theorem cdqsPrime_pair_arrow {ε δ : ℝ} (h : CDQSPrimeWith (Fin 2) f η n ε δ) :
    CDQSPrimeWith (Fin 2 × Fin 2) f η (2 * n) (2 * ε) (2 * δ) := by
  obtain ⟨C, hC, hc, hs⟩ := h
  refine ⟨C.par C, ?_, ?_, ?_⟩
  · rw [two_mul]; exact hC.prod hC
  · rw [two_mul]; exact hc.par hc
  · rw [two_mul]; exact hs.par hs

/-- **CDQS' ⇒ CDQS** (`thm:CDQS'toCDQS`): the two-bit secret indexes the Pauli one-time pad of
a qubit; same copies. -/
theorem cdqsPrime_cdqs_arrow {ε δ : ℝ} (h : CDQSPrimeWith (Fin 2 × Fin 2) f η n ε δ) :
    CDQSWith f η n (max ε δ) := by
  obtain ⟨C, hC, hc, hs⟩ := h
  obtain ⟨hc', hs'⟩ := cdqsPrime_to_cdqs C pauliBasis hc hs
  refine ⟨quantumPad C pauliBasis, hC, ?_, ?_⟩
  · intro x y hf
    obtain ⟨D, hD, he⟩ := hc' x y hf
    exact ⟨D, hD, he.trans (le_max_left _ _)⟩
  · intro x y hf
    obtain ⟨σ, hσ, hσ1, he⟩ := hs' x y hf
    exact ⟨σ, hσ, hσ1, he.trans (le_max_right _ _)⟩

/-- **`f`-measure ⇒ CDQS**, `2n` copies, error `max(2ε, 2√ε)`. -/
theorem measure_cdqs_arrow {ε : ℝ} (h : MeasureWith f η n ε) :
    CDQSWith f η (2 * n) (max (2 * ε) (2 * √ε)) :=
  cdqsPrime_cdqs_arrow (cdqsPrime_pair_arrow (measure_cdqsPrime_arrow h))

/-! ### Theorem 1 -/

/-- The task predicates in the form of `IsResourceReduction`. -/
def routeTask (f : X → Y → Bool) : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℝ → Prop :=
  fun _ _ η n ε => RouteWith f η n ε

/-- `f`-measure`(I, H)` as a task predicate. -/
def measureTask (f : X → Y → Bool) : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℝ → Prop :=
  fun _ _ η n ε => MeasureWith f η n ε

/-- Qubit CDQS as a task predicate. -/
def cdqsTask (f : X → Y → Bool) : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℝ → Prop :=
  fun _ _ η n ε => CDQSWith f η n ε

theorem tendsto_zero_of_continuous {e : ℝ → ℝ} (hc : Continuous e) (h0 : e 0 = 0) :
    Tendsto e (𝓝 0) (𝓝 0) := by
  have := hc.tendsto 0
  rwa [h0] at this

/-- **Theorem 1 (`thm:measureandroute`)**: CDQS ⇒ `f`-route ⇒ `f`-measure ⇒ CDQS, as
resource-state reductions with copy factors `1`, `2`, `2` and errors (half-norm)
`ε ↦ max(ε, 2√(2ε))`, `ε ↦ 2ε`, `ε ↦ max(2ε, 2√ε)`, all tending to `0` with `ε`. -/
theorem thm_measureandroute [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    IsResourceReduction (cdqsTask f) (routeTask f) 1 (fun ε => max ε (2 * √(2 * ε))) ∧
    IsResourceReduction (routeTask f) (measureTask f) 2 (fun ε => 2 * ε) ∧
    IsResourceReduction (measureTask f) (cdqsTask f) 2 (fun ε => max (2 * ε) (2 * √ε)) := by
  refine ⟨⟨fun RA RB η n ε _ h => ?_, fun ε hε => ?_, ?_⟩,
    ⟨fun RA RB η n ε _ h => route_measure_arrow h, fun ε hε => by positivity, ?_⟩,
    ⟨fun RA RB η n ε _ h => measure_cdqs_arrow h, fun ε hε => ?_, ?_⟩⟩
  · rw [one_mul]; exact cdqs_route_arrow h
  · exact le_max_of_le_left hε
  · exact tendsto_zero_of_continuous (continuous_id.max (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))) (by simp)
  · exact tendsto_zero_of_continuous (continuous_const.mul continuous_id) (by simp)
  · exact le_max_of_le_left (by positivity)
  · exact tendsto_zero_of_continuous ((continuous_const.mul continuous_id).max
      (continuous_const.mul Real.continuous_sqrt)) (by simp)

/-- **The cycle closes**: CDQS ⇒ CDQS through `f`-route and `f`-measure, with four copies. -/
theorem cdqs_cycle [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    IsResourceReduction (cdqsTask f) (cdqsTask f) (2 * (2 * 1))
      ((fun ε => max (2 * ε) (2 * √ε)) ∘ (fun ε => 2 * ε) ∘
        (fun ε => max ε (2 * √(2 * ε)))) := by
  obtain ⟨h1, h2, h3⟩ := thm_measureandroute f
  exact (h1.trans h2).trans h3

/-- **Routing and CDQS for a qubit.** Routing gives CDQS with four copies via
Hadamard measurement. The reverse reduction uses the original resource. -/
theorem routing_cdqs_equivalence [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    IsResourceReduction (routeTask f) (cdqsTask f) 4
      (fun ε => max (2 * (2 * ε)) (2 * √(2 * ε))) ∧
    IsResourceReduction (cdqsTask f) (routeTask f) 1
      (fun ε => max ε (2 * √(2 * ε))) := by
  obtain ⟨cr, rm, mc⟩ := thm_measureandroute f
  exact ⟨rm.trans mc, cr⟩

/-- **Routing and Hadamard measurement for a qubit.** Both reductions use twice
as many copies. The return direction composes measurement-to-CDQS with recovery. -/
theorem routing_measure_equivalence [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    IsResourceReduction (routeTask f) (measureTask f) 2 (fun ε => 2 * ε) ∧
    IsResourceReduction (measureTask f) (routeTask f) 2
      (fun ε => let δ := max (2 * ε) (2 * √ε)
                max δ (2 * √(2 * δ))) := by
  obtain ⟨cr, rm, mc⟩ := thm_measureandroute f
  exact ⟨rm, mc.trans cr⟩

end NLQC.Papers.BluhmComplexity
