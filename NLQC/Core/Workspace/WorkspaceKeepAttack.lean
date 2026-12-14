module

public import NLQC.Core.Workspace.WorkspaceGameAttacks

@[expose] public section

/-!
# The perfect routing attack for the constant function

For the constant function `f ≡ false` (the qubit always goes back to the first verifier), the
trivial attack in which Alice keeps the intercepted qubit passes the routing Bell test with
certainty. It is a bounded-workspace strategy at every budget `q ≥ 1`.

* `keepProtocol`: the LOSQC protocol (Alice keeps her input, Bob outputs `|0⟩`), with channel
  `channelOf keepGlobal`; `scoreU_routeOutput_false_keepProtocol`: its routed channel to Alice
  has entanglement fidelity `1`.
* `keepAtBudget q`: its charged dilation padded into budget `q ≥ 1` with message partition
  `(0, 0)`; `avgRouteSuccess_keepAtBudget`: average routing success `1` for `f ≡ false`.

This is the witness for the averaging erratum of the sequential-repetition statements of
Bluhm–Christandl–Speelman (`NLQC.Papers.BluhmChristandlSpeelman.prop_repitition_counterexample`).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

namespace BoundedWorkspace

/-- Bob's decoder in the keep attack: he outputs `|0⟩` from his trivial registers. -/
def keepDecB : Matrix (Fin 2 × Unit) (Unit × Unit) ℂ := fun p _ => if p.1 = 0 then 1 else 0

theorem isIsometry_keepDecB : IsIsometry keepDecB := by
  unfold IsIsometry
  ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  simp [keepDecB, Matrix.mul_apply, Fintype.sum_prod_type]

variable (X Y : Type)

/-- **The keep attack**: Alice keeps the intercepted qubit and returns it, Bob outputs `|0⟩`; no
pre-shared entanglement, no messages. -/
noncomputable def keepProtocol : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) where
  RA := Unit
  RB := Unit
  KA := Fin 2
  KB := Unit
  MA := Unit
  MB := Unit
  EA := Unit
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA _ := 1
  encB _ := 1
  decA _ _ := 1
  decB _ _ := keepDecB
  encA_isometry _ := isIsometry_one
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one
  decB_isometry _ _ := isIsometry_keepDecB

/-- The global isometry of the keep attack, `|i⟩ ↦ |i⟩_{O_A} |0⟩_{O_B}`. -/
def keepGlobal : Matrix ((Fin 2 × Fin 2) × (Unit × Unit)) (Fin 2 × Unit) ℂ :=
  fun p q => if p.1.1 = q.1 ∧ p.1.2 = 0 then 1 else 0

theorem keepGlobal_eq :
    globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ))
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) keepDecB = keepGlobal := by
  ext ⟨⟨o, o'⟩, ⟨e, e'⟩⟩ ⟨q, u⟩
  simp [globalIsometryRegrouped, globalIsometry, decoder, encodedState, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, exchangeMatrix, insertResource, keepDecB,
    keepGlobal, Matrix.one_apply]
  fin_cases o <;> fin_cases o' <;> fin_cases q <;> simp

theorem channel_keepProtocol (x : X) (y : Y) :
    (keepProtocol X Y).channel x y = channelOf keepGlobal := by
  show channelOf (globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ))
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
      (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ) keepDecB) = _
  rw [keepGlobal_eq]

/-- **The keep attack routes perfectly to Alice**: its routed channel to the first verifier has
entanglement fidelity `1`. -/
theorem scoreU_routeOutput_false_keepProtocol (x : X) (y : Y) :
    scoreU 1 ((keepProtocol X Y).routeOutput false x y) = 1 := by
  rw [BoundedWorkspace.scoreU_one_fin_two]
  simp only [ControlledNLQC.routeOutput, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
    channel_keepProtocol, reindexMap_apply, Equiv.symm_symm, single_submatrix_prodUnique]
  simp [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Fintype.sum_prod_type, keepGlobal,
    Matrix.single_apply, Fin.sum_univ_two, conjTranspose_apply]
  norm_num

/-- The keep attack as a bounded coherent-workspace strategy (charged dilation: Alice's
workspace is her input qubit, Bob's is trivial). -/
noncomputable def keepWorkspaceStrategy :
    BoundedWorkspaceStrategy X Y (Fin 2) Unit Unit Unit (Fin 2) (Fin 2) :=
  BoundedWorkspaceStrategy.ofControlledNLQC (keepProtocol X Y) (Function.Embedding.refl _)
    (Function.Embedding.refl _)

theorem routeSuccess_keepWorkspaceStrategy [Fintype X] [Fintype Y] (x : X) (y : Y) :
    (keepWorkspaceStrategy X Y).routeSuccess (fun _ _ => false) x y = 1 :=
  (BoundedWorkspaceStrategy.routeSuccess_ofControlledNLQC (keepProtocol X Y)
    (Function.Embedding.refl _) (Function.Embedding.refl _) (fun _ _ => false) x y).trans
    (scoreU_routeOutput_false_keepProtocol X Y x y)

/-- The partition `(m_A, m_B) = (0, 0)`: no messages. -/
def zeroPartition (q : ℕ) : BoundedWorkspacePartition q := (⟨0, by omega⟩, ⟨0, by omega⟩)

/-- **The keep attack at budget `q ≥ 1`**, partition `(0, 0)`. -/
noncomputable def keepAtBudget {q : ℕ} (hq : 1 ≤ q) :
    BoundedWorkspaceStrategy.AtBudget X Y q (zeroPartition q) :=
  (keepWorkspaceStrategy X Y).pad
    (Fin.castLEEmb (show 2 ≤ 2 ^ (q - 0) by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (q - 0) := Nat.pow_le_pow_right (by norm_num) (by omega)))
    (unitEmbFin (show 0 < 2 ^ 0 by norm_num))
    (unitEmbFin (show 0 < 2 ^ (q - 0) by positivity))
    (unitEmbFin (show 0 < 2 ^ 0 by norm_num))

/-- **The keep attack is perfect for `f ≡ false`**: average routing success `1`. -/
theorem avgRouteSuccess_keepAtBudget [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {q : ℕ}
    (hq : 1 ≤ q) : (keepAtBudget X Y hq).avgRouteSuccess (fun _ _ => false) = 1 := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [keepAtBudget, BoundedWorkspaceStrategy.avgRouteSuccess_pad,
    BoundedWorkspaceStrategy.avgRouteSuccess, inputAverage]
  simp only [routeSuccess_keepWorkspaceStrategy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end BoundedWorkspace

end NLQC.Core
