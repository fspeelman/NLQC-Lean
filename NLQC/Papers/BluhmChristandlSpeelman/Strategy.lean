module

public import NLQC.Core.Workspace.BoundedWorkspaceAdapter
public import NLQC.Core.Workspace.BoundedIOInstrumentStrategy

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: the `q`-qubit strategies
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open Matrix NLQC NLQC.Core NLQC.Core.BoundedWorkspace
open scoped ComplexOrder

/-- The `n`-bit classical inputs. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- **`defi:strategy`**: the `q`-qubit strategies for `n`-bit inputs with message partition
`p` (Alice sends `p.1` of her `q` qubits, Bob `p.2` of his). -/
abbrev QubitStrategy (n q : ℕ) (p : BoundedWorkspacePartition q) :=
  BoundedWorkspaceStrategy.AtBudget (Bits n) (Bits n) q p

/-- **`defi:strategy`**: the combined dimension of `R A Ã A_c B B̃ B_c` is `2^(2q+1)`. -/
theorem defi_strategy_card (q : ℕ) (p : BoundedWorkspacePartition q) :
    Fintype.card (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2) = 2 ^ (2 * q + 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_boundedWorkspaceA_atBudget,
    card_boundedWorkspaceB_atBudget, Fintype.card_fin]
  ring

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

/-- **`(ε, l)`-perfect routing strategy**: on `l` input pairs the attackers are caught with
probability at most `ε²`. -/
def IsPerfectRoute (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (ε : ℝ) (l : ℕ) : Prop :=
  ∃ s : Finset (X × Y), s.card = l ∧ ∀ xy ∈ s, 1 - ε ^ 2 ≤ S.routeSuccess f xy.1 xy.2

/-- **`(ε, l)`-perfect BB84 strategy**. -/
def IsPerfectBB84 (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) (ε : ℝ) (l : ℕ) : Prop :=
  ∃ s : Finset (X × Y), s.card = l ∧ ∀ xy ∈ s, 1 - ε ^ 2 ≤ S.bb84Success f xy.1 xy.2

section Product

variable [Fintype X] [Fintype Y] (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))

/-- **`rmk:initial-state-product` (routing).** A bound on the average routing success of all
strategies on the workspaces `K_A × M_A`, `K_B × M_B` (arbitrary initial states) bounds the
average entanglement fidelity of the LOSQC protocol `P`. -/
theorem rmk_initial_state_product_route (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) {f : X → Y → Bool} {c : ℝ}
    (h : ∀ S : BoundedWorkspaceStrategy X Y P.KA P.MA P.KB P.MB (Fin 2) (Fin 2),
      S.avgRouteSuccess f ≤ c) :
    inputAverage (fun x y => scoreU 1 (P.routeOutput (f x y) x y)) ≤ c := by
  have e := h (BoundedWorkspaceStrategy.ofControlledNLQC P jA jB)
  have hfun : (BoundedWorkspaceStrategy.ofControlledNLQC P jA jB).routeSuccess f =
      fun x y => scoreU 1 (P.routeOutput (f x y) x y) :=
    funext₂ fun x y => BoundedWorkspaceStrategy.routeSuccess_ofControlledNLQC P jA jB f x y
  rwa [BoundedWorkspaceStrategy.avgRouteSuccess, hfun] at e

/-- **`rmk:initial-state-product` (BB84).** -/
theorem rmk_initial_state_product_bb84 (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) {f : X → Y → Bool} {c : ℝ}
    (h : ∀ S : BoundedWorkspaceStrategy X Y P.KA P.MA P.KB P.MB (Fin 2) (Fin 2),
      S.avgBB84Success f ≤ c) :
    inputAverage (fun x y => bb84ChannelSuccess (P.channel x y) (f x y)) ≤ c := by
  have e := h (BoundedWorkspaceStrategy.ofControlledNLQC P jA jB)
  have hfun : (BoundedWorkspaceStrategy.ofControlledNLQC P jA jB).bb84Success f =
      fun x y => bb84ChannelSuccess (P.channel x y) (f x y) :=
    funext₂ fun x y => BoundedWorkspaceStrategy.bb84Success_ofControlledNLQC P jA jB f x y
  rwa [BoundedWorkspaceStrategy.avgBB84Success, hfun] at e

end Product

section Random

variable [Fintype X] [Fintype Y]

/-- **`rmk:random-does-not-help` (routing)**: if every strategy with the given register types
has average routing success at most `c`, so does every mixed initial state of the same
dimension and every convex combination of strategies (shared randomness). -/
theorem rmk_random_does_not_help_route {f : X → Y → Bool} {c : ℝ}
    (h : ∀ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
      S.avgRouteSuccess f ≤ c) :
    (∀ (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
      (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ),
        ρ.PosSemidef → ρ.trace = 1 → S.avgRouteSuccessOf f ρ ≤ c) ∧
    (∀ {ι : Type} [Fintype ι] (S : ι → BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
      (p : ι → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∑ i, p i * (S i).avgRouteSuccess f ≤ c) :=
  ⟨fun S _ hρ htr => S.avgRouteSuccessOf_le_of_pure f (fun _ _ => h _) hρ htr,
    fun S _ hp hp1 => BoundedWorkspaceStrategy.sum_mul_avgRouteSuccess_le S f hp hp1
      fun i => h (S i)⟩

/-- **`rmk:random-does-not-help` (BB84).** -/
theorem rmk_random_does_not_help_bb84 {f : X → Y → Bool} {c : ℝ}
    (h : ∀ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
      S.avgBB84Success f ≤ c) :
    (∀ (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
      (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ),
        ρ.PosSemidef → ρ.trace = 1 → S.avgBB84SuccessOf f ρ ≤ c) ∧
    (∀ {ι : Type} [Fintype ι] (S : ι → BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
      (p : ι → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → ∑ i, p i * (S i).avgBB84Success f ≤ c) :=
  ⟨fun S _ hρ htr => S.avgBB84SuccessOf_le_of_pure f (fun _ _ => h _) hρ htr,
    fun S _ hp hp1 => BoundedWorkspaceStrategy.sum_mul_avgBB84Success_le S f hp hp1
      fun i => h (S i)⟩

end Random

end NLQC.Papers.BluhmChristandlSpeelman
