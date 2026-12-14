module

public import NLQC.Core.Protocols.GateTeleportation

@[expose] public section

/-!
# Wakakuwa–Soeda–Murao: generalized Clifford gates and the Choi state
-/

namespace NLQC.Papers.WakakuwaSoedaMurao

open Matrix NLQC NLQC.Core ClassicalCommunication

/-- **[WSM], converse** (single shot): every exact one-round LOSCC protocol
with a pure resource needs entanglement entropy at least `S(Choi(U))`. -/
def ChoiLowerBound : Prop :=
  ∀ (ιA ιB ρA ρB κA κB σA σB ηA ηB εA εB : Type) [Fintype ιA] [Fintype ιB] [Fintype ρA]
    [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
    [Fintype εA] [Fintype εB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]
    [DecidableEq κA] [DecidableEq κB] [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA]
    [DecidableEq ηB] [DecidableEq εA] [DecidableEq εB] [Nonempty ιA] [Nonempty ιB]
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ),
    U ∈ unitaryGroup (ιA × ιB) ℂ →
    ∀ P : FiniteClassicalProtocol ιA ιB ρA ρB κA κB Unit Unit σA σB ηA ηB ιA ιB εA εB,
      P.operationalChannel = adConj U → choiEntropy U ≤ resourceEntropy P.resource

/-- **[WSM], protocol for generalized Clifford gates** (single shot): exact, with
the Choi state as resource. -/
theorem cliffordUpper {ιA ιB SA SB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] [Fintype SA] [DecidableEq SA] [Fintype SB] [DecidableEq SB] [Nonempty ιA]
    [Nonempty ιB] (EA : UnitaryErrorBasis ιA SA) (EB : UnitaryErrorBasis ιB SB)
    {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (h : IsCliffordForm EA EB U) :
    HasApproxLOSCCS U (schmidtRank (choiVector U)) 0 (choiEntropy U) :=
  hasApproxLOSCCS_choi EA EB hU h

end NLQC.Papers.WakakuwaSoedaMurao
