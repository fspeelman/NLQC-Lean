module

public import NLQC.Core.CDQS.RandomRouteCounting
public import NLQC.Core.Protocols.RandomBB84Counting
public import NLQC.Core.Workspace.WorkspacePadding
public import NLQC.Core.Games.CloningRouting
public import NLQC.Core.CDQS.ProtocolResourceRank

@[expose] public section

/-!
# Matching attacks at a qubit budget: the limiting values `3/4` and `β` are sharp
-/

namespace NLQC.Core

open Matrix NLQC Real
open scoped Kronecker ComplexOrder

namespace BoundedWorkspace

/-- The partition `(m_A, m_B) = (1, 0)` at budget `q ≥ 1`: Alice sends one qubit, Bob none. -/
def oneZeroPartition (q : ℕ) (hq : 1 ≤ q) : BoundedWorkspacePartition q :=
  (⟨1, by omega⟩, ⟨0, by omega⟩)

/-- The embedding of `Unit` as the first basis vector. -/
def unitEmbFin {m : ℕ} (hm : 0 < m) : Unit ↪ Fin m :=
  ⟨fun _ => ⟨0, hm⟩, fun _ _ _ => Subsingleton.elim _ _⟩

theorem two_le_two_pow_sub_one {q : ℕ} (hq : 2 ≤ q) : 2 ≤ 2 ^ (q - 1) := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem four_le_two_pow_sub_one {q : ℕ} (hq : 3 ≤ q) : 2 * 2 ≤ 2 ^ (q - 1) := by
  calc 2 * 2 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Certain events**: an event containing every `f` has probability one. -/
theorem uniformFunctionProb_eq_one {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {E : (X → Y → Bool) → Prop} (h : ∀ f, E f) : uniformFunctionProb E = 1 := by
  classical
  unfold uniformFunctionProb
  rw [Finset.filter_true_of_mem fun f _ => h f, Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

end BoundedWorkspace

open BoundedWorkspace

/-! ### BB84: the Breidbart attack at budget `q ≥ 2` -/

namespace BB84Game

variable (X Y : Type) {q : ℕ} (hq : 2 ≤ q)

/-- **The Breidbart attack at budget `q ≥ 2`**, partition `(1, 0)`: `breidbartStrategy` padded
into Alice's `2^(q-1) × 2` and Bob's `2^q × 1` workspaces. -/
noncomputable def breidbartAtBudget :
    BoundedWorkspaceStrategy.AtBudget X Y q (oneZeroPartition q (by omega)) :=
  (breidbartStrategy X Y).pad
    (Fin.castLEEmb (show 2 ≤ 2 ^ (q - 1) from two_le_two_pow_sub_one hq))
    (Fin.castLEEmb (show 2 ≤ 2 ^ 1 by norm_num))
    (unitEmbFin (show 0 < 2 ^ (q - 0) by positivity))
    (unitEmbFin (show 0 < 2 ^ 0 by norm_num))

/-- **The Breidbart attack at budget `q` attains `β` on average, for every `f`.** -/
theorem avgBB84Success_breidbartAtBudget [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) : (breidbartAtBudget X Y hq).avgBB84Success f = beta := by
  rw [breidbartAtBudget, BoundedWorkspaceStrategy.avgBB84Success_pad,
    avgBB84Success_breidbartStrategy]

end BB84Game

namespace BoundedWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X]
  [Nonempty Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **`β` is sharp (BB84)**: for `q ≥ 2`, every `f` and every threshold `s < β`, some budget-`q`
strategy (the padded Breidbart attack, no pre-shared entanglement) has average BB84 success
`> s`. -/
theorem bb84Beats_of_lt_beta {q : ℕ} (hq : 2 ≤ q) (f : X → Y → Bool) {s : ℝ}
    (hs : s < BB84Game.beta) : BB84Beats q f s :=
  ⟨oneZeroPartition q (by omega), BB84Game.breidbartAtBudget X Y hq, by
    rw [BB84Game.avgBB84Success_breidbartAtBudget]
    exact hs⟩

/-- **The BB84 threshold cannot be lowered below `β`**: for `q ≥ 2` and `s < β`,
`Pr_f[BB84Beats q f s] = 1`. -/
theorem uniformFunctionProb_bb84Beats_of_lt_beta {q : ℕ} (hq : 2 ≤ q) {s : ℝ}
    (hs : s < BB84Game.beta) :
    uniformFunctionProb (fun f : X → Y → Bool => BB84Beats q f s) = 1 :=
  uniformFunctionProb_eq_one fun f => bb84Beats_of_lt_beta hq f hs

end BoundedWorkspace

/-! ### Routing: the cloner attack at budget `q ≥ 3` -/

namespace CloningGame

variable (X Y : Type) {q : ℕ} (hq : 3 ≤ q)

/-- The universal cloner attack for arbitrary inputs: `clonerProtocol` ignores the inputs. -/
noncomputable def clonerProtocolOn : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  (clonerProtocol (Fin 2)).comap (fun _ => ()) (fun _ => false)

/-- Alice's input qubit in her cloner workspace `(Q × Q) × Q` (first register). -/
def clonerEmbA : Fin 2 × Unit ↪ (Fin 2 × Fin 2) × Fin 2 :=
  ⟨fun p => ((p.1, 0), 0), fun a b h => Prod.ext (by simpa using congrArg (·.1.1) h)
    (Subsingleton.elim _ _)⟩

/-- The cloner attack as a bounded coherent-workspace strategy (charged dilation). -/
noncomputable def clonerWorkspaceStrategy :
    BoundedWorkspaceStrategy X Y (Fin 2 × Fin 2) (Fin 2) Unit Unit (Fin 2) (Fin 2) :=
  BoundedWorkspaceStrategy.ofControlledNLQC (clonerProtocolOn X Y) clonerEmbA
    (Function.Embedding.refl _)

theorem routeSuccess_clonerWorkspaceStrategy [Fintype X] [Fintype Y] (f : X → Y → Bool) (x : X)
    (y : Y) :
    (clonerWorkspaceStrategy X Y).routeSuccess f x y = 3 / 4 := by
  have h := clonerProtocol_scoreU (Q := Fin 2) (f x y) false
  rw [Fintype.card_fin] at h
  norm_num at h
  exact (BoundedWorkspaceStrategy.routeSuccess_ofControlledNLQC (clonerProtocolOn X Y) clonerEmbA
    (Function.Embedding.refl _) f x y).trans h

/-- **The cloner attack at budget `q ≥ 3`**, partition `(1, 0)`: `clonerWorkspaceStrategy`
padded into Alice's `2^(q-1) × 2` and Bob's `2^q × 1` workspaces. -/
noncomputable def clonerAtBudget :
    BoundedWorkspaceStrategy.AtBudget X Y q (oneZeroPartition q (by omega)) :=
  (clonerWorkspaceStrategy X Y).pad
    (finProdFinEquiv.toEmbedding.trans
      (Fin.castLEEmb (show 2 * 2 ≤ 2 ^ (q - 1) from four_le_two_pow_sub_one hq)))
    (Fin.castLEEmb (show 2 ≤ 2 ^ 1 by norm_num))
    (unitEmbFin (show 0 < 2 ^ (q - 0) by positivity))
    (unitEmbFin (show 0 < 2 ^ 0 by norm_num))

/-- **The cloner attack at budget `q` attains `3/4` on average, for every `f`.** -/
theorem avgRouteSuccess_clonerAtBudget [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) : (clonerAtBudget X Y hq).avgRouteSuccess f = 3 / 4 := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [clonerAtBudget, BoundedWorkspaceStrategy.avgRouteSuccess_pad,
    BoundedWorkspaceStrategy.avgRouteSuccess, inputAverage]
  simp only [routeSuccess_clonerWorkspaceStrategy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end CloningGame

namespace BoundedWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X]
  [Nonempty Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **`3/4` is sharp (routing)**: for `q ≥ 3`, every `f` and every threshold `s < 3/4`, some
budget-`q` strategy (the padded cloner attack, no pre-shared entanglement) has average Bell-test
success `> s`. -/
theorem routeBeats_of_lt_three_quarters {q : ℕ} (hq : 3 ≤ q) (f : X → Y → Bool) {s : ℝ}
    (hs : s < 3 / 4) : RouteBeats q f s :=
  ⟨oneZeroPartition q (by omega), CloningGame.clonerAtBudget X Y hq, by
    rw [CloningGame.avgRouteSuccess_clonerAtBudget]
    exact hs⟩

/-- **The routing threshold cannot be lowered below `3/4`**: for `q ≥ 3` and `s < 3/4`,
`Pr_f[RouteBeats q f s] = 1`. -/
theorem uniformFunctionProb_routeBeats_of_lt_three_quarters {q : ℕ} (hq : 3 ≤ q) {s : ℝ}
    (hs : s < 3 / 4) :
    uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f s) = 1 :=
  uniformFunctionProb_eq_one fun f => routeBeats_of_lt_three_quarters hq f hs

end BoundedWorkspace

end NLQC.Core
