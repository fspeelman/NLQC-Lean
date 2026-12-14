module

public import NLQC.Core.Workspace.BoundedWorkspaceStrategy

@[expose] public section

/-!
# Bounded quantum input/output dimensions with free classical instrument records
-/

namespace NLQC.Core

open Matrix NLQC BoundedWorkspace
open scoped Kronecker

/-- **A general-instrument strategy with bounded quantum input/output dimensions and free
classical records.** -/
structure BoundedIOInstrumentStrategy (X Y WA WB SA SB : Type) (KA MA : SA → Type)
    (KB MB : SB → Type) (OA OB : Type) [Fintype WA] [Fintype WB] [DecidableEq WA]
    [DecidableEq WB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)]
    [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
    [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] [Fintype OA] [Fintype OB]
    [DecidableEq OA] [DecidableEq OB] where
  /-- Alice's classical instrument record. -/
  JA : Type
  /-- Bob's classical instrument record. -/
  JB : Type
  /-- Alice's final environment. -/
  EA : Type
  /-- Bob's final environment. -/
  EB : Type
  [fJA : Fintype JA]
  [fJB : Fintype JB]
  [fEA : Fintype EA]
  [fEB : Fintype EB]
  [dJA : DecidableEq JA]
  [dJB : DecidableEq JB]
  [dEA : DecidableEq EA]
  [dEB : DecidableEq EB]
  /-- The initial state on the input registers and the reference qubit. -/
  state : (WA × WB) × Fin 2 → ℂ
  state_unit : IsUnitVector state
  /-- Alice's retained/message split after outcome `j` on input `x`. -/
  splitA : X → JA → SA
  /-- Bob's retained/message split after outcome `l` on input `y`. -/
  splitB : Y → JB → SB
  /-- Alice's Kraus operators. -/
  krausA : (x : X) → (j : JA) → Matrix (KA (splitA x j) × MA (splitA x j)) WA ℂ
  /-- Bob's Kraus operators. -/
  krausB : (y : Y) → (l : JB) → Matrix (KB (splitB y l) × MB (splitB y l)) WB ℂ
  krausA_complete : ∀ x, ∑ j, (krausA x j)ᴴ * krausA x j = 1
  krausB_complete : ∀ y, ∑ l, (krausB y l)ᴴ * krausB y l = 1
  /-- Alice's final decoder, depending on both inputs and both records. -/
  decA : (x : X) → (y : Y) → (j : JA) → (l : JB) →
    Matrix (OA × EA) (KA (splitA x j) × MB (splitB y l)) ℂ
  /-- Bob's final decoder, depending on both inputs and both records. -/
  decB : (x : X) → (y : Y) → (j : JA) → (l : JB) →
    Matrix (OB × EB) (KB (splitB y l) × MA (splitA x j)) ℂ
  decA_isometry : ∀ x y j l, IsIsometry (decA x y j l)
  decB_isometry : ∀ x y j l, IsIsometry (decB x y j l)

attribute [instance] BoundedIOInstrumentStrategy.fJA BoundedIOInstrumentStrategy.fJB
  BoundedIOInstrumentStrategy.fEA BoundedIOInstrumentStrategy.fEB
  BoundedIOInstrumentStrategy.dJA BoundedIOInstrumentStrategy.dJB
  BoundedIOInstrumentStrategy.dEA BoundedIOInstrumentStrategy.dEB

namespace BoundedIOInstrumentStrategy

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {OA OB : Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] [Fintype OA]
  [Fintype OB] [DecidableEq OA] [DecidableEq OB]

/-- The unnormalized branch of outcomes `(j, l)`. -/
noncomputable def branchChannel
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) (y : Y)
    (j : S.JA) (l : S.JB) :
    Matrix (WA × WB) (WA × WB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ :=
  exchangeRound (S.krausA x j) (S.krausB y l) (S.decA x y j l) (S.decB x y j l)

/-- The map on the inputs for inputs `(x, y)`, records discarded after decoding. -/
noncomputable def channel (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB)
    (x : X) (y : Y) : Matrix (WA × WB) (WA × WB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ :=
  ∑ j, ∑ l, S.branchChannel x y j l

/-- The final state on outputs and reference for an initial density matrix `ρ`. -/
noncomputable def finalStateOf
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) (y : Y)
    (ρ : Matrix ((WA × WB) × Fin 2) ((WA × WB) × Fin 2) ℂ) :
    Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ :=
  amplify (S.channel x y) (Fin 2) ρ

/-- The final state of the strategy's own initial state. -/
noncomputable def finalState
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) (y : Y) :
    Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ :=
  S.finalStateOf x y (vecMulVec S.state (star S.state))

section Scores

variable (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB (Fin 2) (Fin 2))
  (f : X → Y → Bool)

/-- Routing Bell-test success on inputs `(x, y)`. -/
noncomputable def routeSuccess (x : X) (y : Y) : ℝ :=
  testScore (routeTest (f x y)) (S.finalState x y)

/-- BB84 success on inputs `(x, y)`. -/
noncomputable def bb84Success (x : X) (y : Y) : ℝ :=
  testScore (bb84Test (f x y)) (S.finalState x y)

/-- Average routing success over uniform inputs. -/
noncomputable def avgRouteSuccess [Fintype X] [Fintype Y] : ℝ := inputAverage (S.routeSuccess f)

/-- Average BB84 success over uniform inputs. -/
noncomputable def avgBB84Success [Fintype X] [Fintype Y] : ℝ := inputAverage (S.bb84Success f)

end Scores

end BoundedIOInstrumentStrategy

/-- **The dimension budget of the instrument model**: inputs and every post-instrument
register have dimension at most `2^q`. Classical records are not bounded. -/
def BoundedIODims (q : ℕ) (WA WB : Type) {SA SB : Type} (KA MA : SA → Type)
    (KB MB : SB → Type) [Fintype WA] [Fintype WB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)]
    [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] : Prop :=
  Fintype.card WA ≤ 2 ^ q ∧ Fintype.card WB ≤ 2 ^ q ∧
    (∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ 2 ^ q) ∧
    (∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ 2 ^ q)

/-! ### Coherent-workspace strategies are instrument strategies -/

namespace BoundedWorkspaceStrategy

variable {X Y KA MA KB MB OA OB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [Fintype OA] [Fintype OB] [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [DecidableEq OA] [DecidableEq OB]

/-- **A coherent-workspace strategy as an instrument strategy** with a single outcome: input
registers are the workspaces, the instrument is the unitary `U_x`. -/
noncomputable def toInstrument (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) :
    BoundedIOInstrumentStrategy X Y (KA × MA) (KB × MB) Unit Unit (fun _ => KA) (fun _ => MA)
      (fun _ => KB) (fun _ => MB) OA OB where
  JA := Unit
  JB := Unit
  EA := S.EA
  EB := S.EB
  state := S.state
  state_unit := S.state_unit
  splitA _ _ := ()
  splitB _ _ := ()
  krausA x _ := S.encA x
  krausB y _ := S.encB y
  krausA_complete x := by simpa [IsIsometry] using S.encA_unitary x
  krausB_complete y := by simpa [IsIsometry] using S.encB_unitary y
  decA x y _ _ := S.decA x y
  decB x y _ _ := S.decB x y
  decA_isometry x y _ _ := S.decA_isometry x y
  decB_isometry x y _ _ := S.decB_isometry x y

theorem channel_toInstrument (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) : S.toInstrument.channel x y = S.channel x y := by
  change (∑ _j : Unit, ∑ _l : Unit,
    exchangeRound (S.encA x) (S.encB y) (S.decA x y) (S.decB x y)) = _
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem finalState_toInstrument (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (x : X)
    (y : Y) : S.toInstrument.finalState x y = S.finalState x y := by
  rw [BoundedIOInstrumentStrategy.finalState, BoundedIOInstrumentStrategy.finalStateOf,
    channel_toInstrument]
  rfl

/-- The routing success is the same in both models. -/
theorem routeSuccess_toInstrument (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y) :
    S.toInstrument.routeSuccess f x y = S.routeSuccess f x y := by
  rw [BoundedIOInstrumentStrategy.routeSuccess, finalState_toInstrument]
  rfl

/-- The BB84 success is the same in both models. -/
theorem bb84Success_toInstrument (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y) :
    S.toInstrument.bb84Success f x y = S.bb84Success f x y := by
  rw [BoundedIOInstrumentStrategy.bb84Success, finalState_toInstrument]
  rfl

end BoundedWorkspaceStrategy

/-- **A budget-`q` coherent workspace is within the instrument model's budget `q`.** -/
theorem boundedIODims_atBudget (q : ℕ) (p : BoundedWorkspacePartition q) :
    BoundedIODims q (Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ)))
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))
      (fun _ : Unit => Fin (2 ^ (q - p.1))) (fun _ : Unit => Fin (2 ^ (p.1 : ℕ)))
      (fun _ : Unit => Fin (2 ^ (q - p.2))) (fun _ : Unit => Fin (2 ^ (p.2 : ℕ))) := by
  refine ⟨(card_boundedWorkspaceA_atBudget q p).le, (card_boundedWorkspaceB_atBudget q p).le,
    fun _ => ?_, fun _ => ?_⟩
  · rw [← Fintype.card_prod]
    exact (card_boundedWorkspaceA_atBudget q p).le
  · rw [← Fintype.card_prod]
    exact (card_boundedWorkspaceB_atBudget q p).le

end NLQC.Core
