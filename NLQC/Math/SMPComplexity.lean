module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Deterministic simultaneous-message (SMP) communication complexity

For `f : X → Y → Bool`, `numRows f` and `numCols f` are the numbers of distinct rows
`f(x, ·)` and columns `f(·, y)`. A deterministic SMP protocol (`SMPProtocol`) has Alice send
`a(x) ∈ {0,1}^{k_A}` and Bob `b(y) ∈ {0,1}^{k_B}` to a referee, who outputs a function of the
two messages only; its cost is `k_A + k_B`, and `smpComplexity f` (the paper's `D^∥(f)`) is the
least cost of a protocol computing `f`.

Hasegawa–Mataraarachchi, arXiv:2609.24291v1, `fact:deterministic-one-way` (SMP part):
`D^∥(f) = ⌈log₂ N_row(f)⌉ + ⌈log₂ N_col(f)⌉` (`smpComplexity_eq`). Alice's message must
separate distinct rows (`numRows_le_two_pow`), and sending the row and column indices
suffices (`exists_smpProtocol`).
-/

namespace NLQC.Math

variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
/-- The number of distinct rows `N_row(f) = |{f(x, ·) : x ∈ X}|`. -/
noncomputable def numRows (f : X → Y → Bool) : ℕ := (Finset.univ.image f).card

open Classical in
/-- The number of distinct columns `N_col(f) = |{f(·, y) : y ∈ Y}|`. -/
noncomputable def numCols (f : X → Y → Bool) : ℕ :=
  (Finset.univ.image fun y x => f x y).card

/-- A deterministic simultaneous-message protocol. -/
structure SMPProtocol (X Y : Type*) where
  /-- Length of Alice's message. -/
  bitsA : ℕ
  /-- Length of Bob's message. -/
  bitsB : ℕ
  /-- Alice's message. -/
  msgA : X → Fin bitsA → Bool
  /-- Bob's message. -/
  msgB : Y → Fin bitsB → Bool
  /-- The referee's output, a function of the two messages. -/
  referee : (Fin bitsA → Bool) → (Fin bitsB → Bool) → Bool

/-- The protocol computes `f`. -/
def SMPProtocol.Computes {X Y : Type*} (P : SMPProtocol X Y) (f : X → Y → Bool) : Prop :=
  ∀ x y, P.referee (P.msgA x) (P.msgB y) = f x y

/-- **Deterministic SMP complexity** `D^∥(f)`: the least total message length. -/
noncomputable def smpComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {c | ∃ P : SMPProtocol X Y, P.Computes f ∧ P.bitsA + P.bitsB = c}

/-- If `g` distinguishes no more than `f` does (`g x = g x' → f x = f x'`), the image of `f`
is at most as large as the image of `g`. -/
theorem card_image_le_of_factor {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (h : ∀ a a', g a = g a' → f a = f a') :
    (Finset.univ.image f).card ≤ (Finset.univ.image g).card := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Finset.univ_eq_empty]
  have key : Finset.univ.image f ⊆ (Finset.univ.image g).image fun c =>
      if hc : ∃ a, g a = c then f hc.choose else f (Classical.arbitrary α) := by
    intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨g a, Finset.mem_image_of_mem g (Finset.mem_univ a), ?_⟩
    have hc : ∃ a', g a' = g a := ⟨a, rfl⟩
    simp only [hc, ↓reduceDIte]
    exact h _ _ hc.choose_spec
  exact (Finset.card_le_card key).trans Finset.card_image_le

/-- A finite set of size `n` embeds into the bit strings of length `⌈log₂ n⌉`. -/
theorem exists_embedding_bits {α : Type*} [Fintype α] :
    Nonempty (α ↪ (Fin (Nat.clog 2 (Fintype.card α)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.le_pow_clog (by norm_num) _

variable (f : X → Y → Bool)

/-- **Alice's message separates the rows**: `N_row(f) ≤ 2^{k_A}`. -/
theorem SMPProtocol.numRows_le {P : SMPProtocol X Y} {f : X → Y → Bool} (hP : P.Computes f) :
    numRows f ≤ 2 ^ P.bitsA := by
  classical
  unfold numRows
  have h : ∀ x x', P.msgA x = P.msgA x' → f x = f x' := fun x x' hx => by
    funext y; rw [← hP x y, ← hP x' y, hx]
  refine (card_image_le_of_factor f P.msgA h).trans ?_
  refine (Finset.card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Bob's message separates the columns**: `N_col(f) ≤ 2^{k_B}`. -/
theorem SMPProtocol.numCols_le {P : SMPProtocol X Y} {f : X → Y → Bool} (hP : P.Computes f) :
    numCols f ≤ 2 ^ P.bitsB := by
  classical
  unfold numCols
  have h : ∀ y y', P.msgB y = P.msgB y' → (fun x => f x y) = fun x => f x y' :=
    fun y y' hy => by
    funext x; rw [← hP x y, ← hP x y', hy]
  refine (card_image_le_of_factor _ P.msgB h).trans ?_
  refine (Finset.card_le_univ _).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Sending the row and column indices** computes `f` with
`⌈log₂ N_row⌉ + ⌈log₂ N_col⌉` bits. -/
theorem exists_smpProtocol :
    ∃ P : SMPProtocol X Y, P.Computes f ∧
      P.bitsA + P.bitsB = Nat.clog 2 (numRows f) + Nat.clog 2 (numCols f) := by
  classical
  set SA := Finset.univ.image f
  set SB := Finset.univ.image fun y x => f x y
  obtain ⟨eA⟩ := exists_embedding_bits (α := SA)
  obtain ⟨eB⟩ := exists_embedding_bits (α := SB)
  have hA : Fintype.card SA = numRows f := by rw [Fintype.card_coe]; rfl
  have hB : Fintype.card SB = numCols f := by rw [Fintype.card_coe]; rfl
  let msgA : X → Fin (Nat.clog 2 (Fintype.card SA)) → Bool := fun x =>
    eA ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let msgB : Y → Fin (Nat.clog 2 (Fintype.card SB)) → Bool := fun y =>
    eB ⟨fun x => f x y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  let referee : (Fin (Nat.clog 2 (Fintype.card SA)) → Bool) →
      (Fin (Nat.clog 2 (Fintype.card SB)) → Bool) → Bool := fun a b =>
    if ha : ∃ x, msgA x = a then if hb : ∃ y, msgB y = b then f ha.choose hb.choose else false
    else false
  refine ⟨⟨_, _, msgA, msgB, referee⟩, fun x y => ?_, by simp only [hA, hB]⟩
  have ha : ∃ x', msgA x' = msgA x := ⟨x, rfl⟩
  have hb : ∃ y', msgB y' = msgB y := ⟨y, rfl⟩
  change referee (msgA x) (msgB y) = f x y
  simp only [referee, ha, hb, ↓reduceDIte]
  have hrow : f ha.choose = f x := by
    have := eA.injective ha.choose_spec
    simpa using congrArg Subtype.val this
  have hcol : (fun x' => f x' hb.choose) = fun x' => f x' y := by
    have := eB.injective hb.choose_spec
    simpa using congrArg Subtype.val this
  rw [hrow]
  exact congrFun hcol x

/-- **`fact:deterministic-one-way`** (SMP part):
`D^∥(f) = ⌈log₂ N_row(f)⌉ + ⌈log₂ N_col(f)⌉`. -/
theorem smpComplexity_eq :
    smpComplexity f = Nat.clog 2 (numRows f) + Nat.clog 2 (numCols f) := by
  obtain ⟨P, hP, hc⟩ := exists_smpProtocol f
  apply le_antisymm
  · exact (Nat.sInf_le (s := {c | ∃ P : SMPProtocol X Y, P.Computes f ∧ P.bitsA + P.bitsB = c})
      ⟨P, hP, rfl⟩).trans (le_of_eq hc)
  · obtain ⟨Q, hQ, hQc⟩ := Nat.sInf_mem
      (s := {c | ∃ P : SMPProtocol X Y, P.Computes f ∧ P.bitsA + P.bitsB = c}) ⟨_, P, hP, rfl⟩
    change Nat.clog 2 (numRows f) + Nat.clog 2 (numCols f) ≤ smpComplexity f
    unfold smpComplexity
    rw [← hQc]
    have h1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (SMPProtocol.numRows_le hQ)
    have h2 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (SMPProtocol.numCols_le hQ)
    omega

end NLQC.Math
