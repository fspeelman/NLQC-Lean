module

public import NLQC.Core.CDQS.CDQSRoute
public import NLQC.Core.Protocols.ResourceCopies
public import NLQC.Papers.BluhmComplexity.CDQSProperties

@[expose] public section

/-!
# Routing and perfectly private quantum disclosure with the same resource

Send Alice's outgoing message and Bob's retained register to the referee.
Together they are Bob's input to his decoder. When Alice recovers the input
perfectly, complementarity makes this pair independent of the secret.
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- Perfect routing to Alice on false inputs gives perfect privacy. The
correctness error on true inputs and the shared state are unchanged. -/
theorem route_to_private_cdqs {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool}
    {ε : ℝ} (h : P.IsRouteErr f 0 ε) :
    P.toCDQS.Correct f ε ∧ P.toCDQS.Secure f 0 := by
  have hid : (ptraceB Q Unit).comp (reindexMap (Equiv.prodUnique Q Unit).symm) =
      LinearMap.id := by
    ext ρ i j
    simp
  constructor
  · intro x y hf
    refine ⟨(channelOf (P.decB x y)).comp (reindexMap (Equiv.prodComm P.MA P.KB)),
      (isChannel_channelOf (P.decB_isometry x y)).comp (isChannel_reindexMap _), ?_⟩
    have hb := (P.diamondError_routeOutput_le (f x y) x y).trans (h x y)
    rw [hf, ite_eq_left rfl, routeOutput, ite_eq_left rfl, P.toCDQS_ptraceA_comp_channel,
      LinearMap.comp_assoc, hid, LinearMap.comp_id] at hb
    exact hb
  · intro x y hf
    have ha := (P.diamondError_routeOutput_le (f x y) x y).trans (h x y)
    rw [hf, ite_eq_right Bool.false_ne_true] at ha
    have hs : scoreU 1 (P.routeOutput false x y) = 1 :=
      le_antisymm (P.scoreU_routeOutput_le_one false x y)
        (by linarith [P.one_sub_diamondError_le_scoreU false x y])
    rw [routeOutput, ite_eq_right Bool.false_ne_true, P.toCDQS_ptraceB_comp_channel,
      LinearMap.comp_assoc, hid, LinearMap.comp_id] at hs
    have hv : IsIsometry (P.toCDQS.compStine x y) :=
      (P.toCDQS.isIsometry_stine x y).submatrix_equiv _ (Equiv.refl _)
    obtain ⟨σ, hσ⟩ := exists_replacement_of_scoreU_eq_one hv (P.decA_isometry x y) hs
    have he : ∀ ρ, P.toCDQS.channel x y ρ = trace ρ • σ := hσ
    obtain ⟨q⟩ := ‹Nonempty Q›
    have hd := secretState_density P.toCDQS x y q
    rw [CDQS.secretState, he, trace_single_eq_same, one_smul] at hd
    exact ⟨σ, hd.1, hd.2, le_of_eq ((diamondError_eq_zero_iff _ _).mpr (LinearMap.ext he))⟩

/-- For any finite nonempty secret register, routing perfectly on false inputs
and disclosing with perfect privacy are equivalent at the same copy count.
The true-input error ε may be zero. -/
theorem routing_iff_private_cdqs [Fintype X] [Fintype Y] (Q : Type)
    [Fintype Q] [DecidableEq Q] [Nonempty Q] (f : X → Y → Bool)
    {RA RB : Type} (η : RA × RB → ℂ) (n : ℕ) (ε : ℝ) :
    (∃ P : ControlledNLQC X Y Q Unit Q Q, ResourceCopies P.resource η n ∧ P.IsRouteErr f 0 ε) ↔
    (∃ C : CDQS X Y Q, ResourceCopies C.resource η n ∧ C.Correct f ε ∧ C.Secure f 0) := by
  constructor
  · rintro ⟨P, hp, h⟩
    exact ⟨P.toCDQS, hp, route_to_private_cdqs h⟩
  · rintro ⟨C, hc, h, hs⟩
    obtain ⟨P, eA, eB, he, hr⟩ := CDQS.exists_isRouteErr h hs
    exact ⟨P, hc.congr eA eB he, by simpa using hr⟩

end NLQC.Papers.BluhmComplexity
