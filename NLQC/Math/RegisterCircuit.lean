module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

@[expose] public section

/-!
# Register circuits: layers, depth, size and local gates
-/

namespace NLQC.Math

open Matrix Finset

/-! ### Circuits over an abstract gate set -/

section Circuit

variable {G β : Type*} [Fintype β] [DecidableEq β] (den : G → Matrix β β ℂ)

/-- **The operator of a layer** `den g₁ * ⋯ * den g_k` (for a valid layer the order is
irrelevant, `layerOp_perm`). -/
def layerOp (l : List G) : Matrix β β ℂ := (l.map den).prod

/-- **The operator of a circuit**, a list of layers; the first layer acts first. -/
def circuitOp : List (List G) → Matrix β β ℂ
  | [] => 1
  | l :: c => circuitOp c * layerOp den l

@[simp] theorem circuitOp_nil : circuitOp den [] = 1 := rfl

@[simp] theorem circuitOp_cons (l : List G) (c : List (List G)) :
    circuitOp den (l :: c) = circuitOp den c * layerOp den l := rfl

@[simp] theorem layerOp_nil : layerOp den ([] : List G) = 1 := rfl

theorem layerOp_cons (g : G) (l : List G) : layerOp den (g :: l) = den g * layerOp den l := by
  simp [layerOp]

theorem layerOp_append (l l' : List G) :
    layerOp den (l ++ l') = layerOp den l * layerOp den l' := by
  simp [layerOp]

/-- **Sequential composition**: `op (c ++ d) = op d * op c`. -/
theorem circuitOp_append (c d : List (List G)) :
    circuitOp den (c ++ d) = circuitOp den d * circuitOp den c := by
  induction c with
  | nil => simp
  | cons l c ih => simp [ih, Matrix.mul_assoc]

theorem circuitOp_singleton (l : List G) : circuitOp den [l] = layerOp den l := by simp

/-- **Depth**: the number of layers. -/
def circuitDepth (c : List (List G)) : ℕ := c.length

/-- **Size**: the number of gates. -/
def circuitSize (c : List (List G)) : ℕ := (c.map List.length).sum

/-- **Cost depth**: the sum over layers of the largest gate cost in the layer (with `cost` the
depth of an implementation of each gate, the depth of the implementation of the circuit). -/
def circuitCostDepth (cost : G → ℕ) (c : List (List G)) : ℕ :=
  (c.map fun l => (l.map cost).foldr max 0).sum

/-- **Cost size**: the sum of all gate costs. -/
def circuitCostSize (cost : G → ℕ) (c : List (List G)) : ℕ :=
  (c.map fun l => (l.map cost).sum).sum

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitDepth_append (c d : List (List G)) :
    circuitDepth (c ++ d) = circuitDepth c + circuitDepth d := by
  simp [circuitDepth]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitSize_append (c d : List (List G)) :
    circuitSize (c ++ d) = circuitSize c + circuitSize d := by
  simp [circuitSize]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitCostDepth_append (cost : G → ℕ) (c d : List (List G)) :
    circuitCostDepth cost (c ++ d) = circuitCostDepth cost c + circuitCostDepth cost d := by
  simp [circuitCostDepth]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitCostSize_append (cost : G → ℕ) (c d : List (List G)) :
    circuitCostSize cost (c ++ d) = circuitCostSize cost c + circuitCostSize cost d := by
  simp [circuitCostSize]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitDepth_singleton (l : List G) : circuitDepth [l] = 1 := rfl

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitSize_singleton (l : List G) : circuitSize [l] = l.length := by
  simp [circuitSize]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitDepth_nil : circuitDepth ([] : List (List G)) = 0 := rfl

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitSize_nil : circuitSize ([] : List (List G)) = 0 := rfl

omit [Fintype β] [DecidableEq β] in
/-- The cost of a layer whose gates all cost `a` is `a` (for a nonempty layer). -/
theorem foldr_max_map_eq_of_forall {cost : G → ℕ} {a : ℕ} :
    ∀ {l : List G}, l ≠ [] → (∀ g ∈ l, cost g = a) → (l.map cost).foldr max 0 = a
  | [], h, _ => (h rfl).elim
  | [g], _, hc => by simp [hc g (by simp)]
  | g :: g' :: l, _, hc => by
    have ih := foldr_max_map_eq_of_forall (l := g' :: l) (by simp)
      (fun x hx => hc x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, hc g (by simp), max_self]

omit [Fintype β] [DecidableEq β] in
theorem le_foldr_max_map {cost : G → ℕ} : ∀ {l : List G} {g : G}, g ∈ l →
    cost g ≤ (l.map cost).foldr max 0
  | g' :: l, g, h => by
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max_map h).trans (le_max_right _ _)

omit [Fintype β] [DecidableEq β] in
theorem foldr_max_map_le {cost : G → ℕ} {a : ℕ} :
    ∀ {l : List G}, (∀ g ∈ l, cost g ≤ a) → (l.map cost).foldr max 0 ≤ a
  | [], _ => Nat.zero_le _
  | g :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h g (by simp)) (foldr_max_map_le fun x hx => h x (List.mem_cons_of_mem _ hx))

omit [Fintype β] [DecidableEq β] in
/-- A cost depth bound: every gate of cost at most `a` gives cost depth at most `a · depth`. -/
theorem circuitCostDepth_le {cost : G → ℕ} {a : ℕ} :
    ∀ {c : List (List G)}, (∀ l ∈ c, ∀ g ∈ l, cost g ≤ a) →
      circuitCostDepth cost c ≤ a * circuitDepth c
  | [], _ => by simp [circuitCostDepth]
  | l :: c, h => by
    have ih := circuitCostDepth_le (c := c) fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    have hl := foldr_max_map_le (cost := cost) (a := a) (h l (by simp))
    simp only [circuitCostDepth, circuitDepth, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    rw [Nat.mul_succ]
    omega

/-- **Unitarity**: a circuit of unitary gates is unitary. -/
theorem circuitOp_unitary (hden : ∀ g, (den g)ᴴ * den g = 1) :
    ∀ c : List (List G), (circuitOp den c)ᴴ * circuitOp den c = 1 := by
  have hl : ∀ l : List G, (layerOp den l)ᴴ * layerOp den l = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      rw [layerOp_cons, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (den g)ᴴ,
        hden g, Matrix.one_mul, ih]
  intro c
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [circuitOp_cons, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (circuitOp den c),
      ih, Matrix.one_mul, hl]

/-! #### Supports and valid layers -/

variable {ι : Type*} (supp : G → Finset ι)

/-- **A valid layer**: its gates act on pairwise disjoint registers. -/
def IsRegLayer (l : List G) : Prop := l.Pairwise fun g g' => Disjoint (supp g) (supp g')

/-- **A valid circuit**: every layer is valid. -/
def IsRegCircuit (c : List (List G)) : Prop := ∀ l ∈ c, IsRegLayer supp l

omit [Fintype β] [DecidableEq β] in
theorem isRegCircuit_append {c d : List (List G)} :
    IsRegCircuit supp (c ++ d) ↔ IsRegCircuit supp c ∧ IsRegCircuit supp d := by
  simp only [IsRegCircuit, List.mem_append]
  constructor
  · intro h; exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    exacts [h1 l hl, h2 l hl]

/-- **Order independence**: if gates with disjoint supports commute, the operator of a valid
layer does not depend on the order of its gates. -/
theorem layerOp_perm (hcomm : ∀ g g', Disjoint (supp g) (supp g') → Commute (den g) (den g'))
    {l l' : List G} (hl : IsRegLayer supp l) (hp : l.Perm l') : layerOp den l = layerOp den l' := by
  unfold layerOp
  refine (hp.map den).prod_eq' ?_
  exact (List.pairwise_map).2 (hl.imp fun h => hcomm _ _ h)

/-! #### Parallel composition -/

omit [Fintype β] [DecidableEq β] in
/-- **Parallel composition**, layer by layer. -/
def circuitPar : List (List G) → List (List G) → List (List G)
  | [], d => d
  | l :: c, [] => l :: c
  | l :: c, m :: d => (l ++ m) :: circuitPar c d

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitPar_nil_right (c : List (List G)) : circuitPar c [] = c := by
  cases c <;> rfl

omit [Fintype β] [DecidableEq β] in
theorem circuitDepth_circuitPar :
    ∀ c d : List (List G), circuitDepth (circuitPar c d) = max (circuitDepth c) (circuitDepth d)
  | [], d => by simp [circuitPar, circuitDepth]
  | l :: c, [] => by simp [circuitPar, circuitDepth]
  | l :: c, m :: d => by
    have := circuitDepth_circuitPar c d
    simp only [circuitPar, circuitDepth, List.length_cons] at this ⊢
    omega

omit [Fintype β] [DecidableEq β] in
theorem circuitSize_circuitPar :
    ∀ c d : List (List G), circuitSize (circuitPar c d) = circuitSize c + circuitSize d
  | [], d => by simp [circuitPar, circuitSize]
  | l :: c, [] => by simp [circuitPar, circuitSize]
  | l :: c, m :: d => by
    have := circuitSize_circuitPar c d
    simp only [circuitPar, circuitSize, List.map_cons, List.sum_cons, List.length_append]
      at this ⊢
    omega

omit [Fintype β] [DecidableEq β] in
/-- Parallel composition of valid circuits on disjoint registers is valid. -/
theorem isRegCircuit_circuitPar :
    ∀ {c d : List (List G)}, IsRegCircuit supp c → IsRegCircuit supp d →
      (∀ l ∈ c, ∀ g ∈ l, ∀ m ∈ d, ∀ g' ∈ m, Disjoint (supp g) (supp g')) →
      IsRegCircuit supp (circuitPar c d)
  | [], d, _, hd, _ => hd
  | l :: c, [], hc, _, _ => hc
  | l :: c, m :: d, hc, hd, hdis => by
    intro l' hl'
    simp only [circuitPar, List.mem_cons] at hl'
    rcases hl' with rfl | hl'
    · refine List.pairwise_append.2 ⟨hc l (by simp), hd m (by simp), ?_⟩
      intro g hg g' hg'
      exact hdis l (by simp) g hg m (by simp) g' hg'
    · refine isRegCircuit_circuitPar (fun l hl => hc l (List.mem_cons_of_mem _ hl))
        (fun m hm => hd m (List.mem_cons_of_mem _ hm)) (fun l₁ hl₁ g hg m₁ hm₁ g' hg' =>
          hdis l₁ (List.mem_cons_of_mem _ hl₁) g hg m₁ (List.mem_cons_of_mem _ hm₁) g' hg')
        l' hl'

/-- **Parallel composition implements the product** when the gates of the two circuits commute
(for instance local gates on disjoint registers, `IsRegLocal.commute`). -/
theorem circuitOp_circuitPar :
    ∀ {c d : List (List G)},
      (∀ l ∈ c, ∀ g ∈ l, ∀ m ∈ d, ∀ g' ∈ m, Commute (den g) (den g')) →
      circuitOp den (circuitPar c d) = circuitOp den d * circuitOp den c
  | [], d, _ => by simp [circuitPar]
  | l :: c, [], _ => by simp
  | l :: c, m :: d, h => by
    have ih := circuitOp_circuitPar (c := c) (d := d) fun l₁ hl₁ g hg m₁ hm₁ g' hg' =>
      h l₁ (List.mem_cons_of_mem _ hl₁) g hg m₁ (List.mem_cons_of_mem _ hm₁) g' hg'
    have hcomm : Commute (layerOp den m) (circuitOp den c * layerOp den l) := by
      have hcg : ∀ l₁ ∈ l :: c, Commute (layerOp den m) (layerOp den l₁) := by
        intro l₁ hl₁
        refine Commute.list_prod_left _ _ fun x hx => ?_
        obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
        refine Commute.list_prod_right _ _ fun y hy => ?_
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
        exact (h l₁ hl₁ g hg m (by simp) g' hg').symm
      have hc : ∀ c' : List (List G), (∀ l₁ ∈ c', l₁ ∈ l :: c) →
          Commute (layerOp den m) (circuitOp den c') := by
        intro c'
        induction c' with
        | nil => intro _; simp
        | cons l₁ c' ih' =>
          intro hc'
          simp only [circuitOp_cons]
          exact (ih' fun l₂ hl₂ => hc' l₂ (List.mem_cons_of_mem _ hl₂)).mul_right
            (hcg l₁ (hc' l₁ (by simp)))
      exact (hc c fun l₁ hl₁ => List.mem_cons_of_mem _ hl₁).mul_right (hcg l (by simp))
    simp only [circuitPar, circuitOp_cons, layerOp_append, ih]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (circuitOp den c),
      ← hcomm.eq]

/-! #### Daggered gates and the inverse circuit -/

/-- **The operator of a gate with dagger flag**: `den g` or `(den g)ᴴ`. -/
def daggerOp (p : G × Bool) : Matrix β β ℂ := if p.2 then (den p.1)ᴴ else den p.1

/-- **The inverse circuit**: layers in reverse order, gates daggered. -/
def circuitInv (c : List (List (G × Bool))) : List (List (G × Bool)) :=
  (c.map fun l => (l.map fun p => (p.1, !p.2)).reverse).reverse

omit [Fintype β] [DecidableEq β] in
theorem circuitInv_cons (l : List (G × Bool)) (c : List (List (G × Bool))) :
    circuitInv (l :: c) = circuitInv c ++ [(l.map fun p => (p.1, !p.2)).reverse] := by
  simp [circuitInv]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitInv_append (c d : List (List (G × Bool))) :
    circuitInv (c ++ d) = circuitInv d ++ circuitInv c := by
  simp [circuitInv]

omit [Fintype β] [DecidableEq β] in
theorem daggerOp_flip (p : G × Bool) : daggerOp den (p.1, !p.2) = (daggerOp den p)ᴴ := by
  rcases p with ⟨g, _ | _⟩ <;> simp [daggerOp]

/-- **The inverse circuit implements the adjoint.** -/
theorem circuitOp_circuitInv (c : List (List (G × Bool))) :
    circuitOp (daggerOp den) (circuitInv c) = (circuitOp (daggerOp den) c)ᴴ := by
  induction c with
  | nil => simp [circuitInv]
  | cons l c ih =>
    rw [circuitInv_cons, circuitOp_append, ih, circuitOp_singleton, circuitOp_cons,
      conjTranspose_mul]
    congr 1
    simp only [layerOp, conjTranspose_list_prod, List.map_reverse, List.map_map]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply]
    exact daggerOp_flip den p

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitDepth_circuitInv (c : List (List (G × Bool))) :
    circuitDepth (circuitInv c) = circuitDepth c := by
  simp [circuitInv, circuitDepth]

omit [Fintype β] [DecidableEq β] in
@[simp] theorem circuitSize_circuitInv (c : List (List (G × Bool))) :
    circuitSize (circuitInv c) = circuitSize c := by
  induction c with
  | nil => simp [circuitInv]
  | cons l c ih =>
    simp only [circuitSize] at ih
    simp [circuitInv_cons, circuitSize, ih, Nat.add_comm]

/-- The inverse of a valid circuit is valid (supports ignore the dagger flag). -/
theorem isRegCircuit_circuitInv {ι : Type*} (supp : G → Finset ι) {c : List (List (G × Bool))}
    (hc : IsRegCircuit (fun p => supp p.1) c) :
    IsRegCircuit (fun p => supp p.1) (circuitInv c) := by
  intro l hl
  simp only [circuitInv, List.mem_reverse, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  unfold IsRegLayer
  rw [List.pairwise_reverse, List.pairwise_map]
  exact (hc l' hl').imp fun h => h.symm

/-- The largest element of a list of costs depends only on its members. -/
theorem foldr_max_congr {L L' : List ℕ} (h : ∀ a, a ∈ L ↔ a ∈ L') :
    L.foldr max 0 = L'.foldr max 0 := by
  have h1 := foldr_max_map_le (cost := id) (l := L) (a := L'.foldr max 0)
    fun g hg => by simpa using le_foldr_max_map (cost := id) ((h g).1 hg)
  have h2 := foldr_max_map_le (cost := id) (l := L') (a := L.foldr max 0)
    fun g hg => by simpa using le_foldr_max_map (cost := id) ((h g).2 hg)
  rw [List.map_id] at h1 h2
  exact le_antisymm h1 h2

/-- The inverse circuit has the same cost depth when costs ignore the dagger flag. -/
theorem circuitCostDepth_circuitInv (cost : G → ℕ) (c : List (List (G × Bool))) :
    circuitCostDepth (fun p => cost p.1) (circuitInv c) =
      circuitCostDepth (fun p => cost p.1) c := by
  induction c with
  | nil => simp [circuitInv, circuitCostDepth]
  | cons l c ih =>
    rw [circuitInv_cons, circuitCostDepth_append, ih]
    simp only [circuitCostDepth, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      add_zero]
    rw [Nat.add_comm]
    congr 1
    refine foldr_max_congr fun a => ?_
    simp only [List.map_reverse, List.map_map, List.mem_reverse, List.mem_map,
      Function.comp_apply]

theorem daggerOp_unitary (hden : ∀ g, (den g)ᴴ * den g = 1) (p : G × Bool) :
    (daggerOp den p)ᴴ * daggerOp den p = 1 := by
  rcases p with ⟨g, _ | _⟩
  · simpa [daggerOp] using hden g
  · simpa [daggerOp] using mul_eq_one_comm.mp (hden g)

end Circuit

/-! ### Basis permutations -/

section BasisPerm

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- **The permutation matrix of a bijection of basis states**: `|x⟩ ↦ |f x⟩`. -/
def regBasisPerm (f : Equiv.Perm β) : Matrix β β ℂ := of fun y x => if y = f x then 1 else 0

omit [Fintype β] in
theorem regBasisPerm_apply (f : Equiv.Perm β) (y x : β) :
    regBasisPerm f y x = if y = f x then 1 else 0 := rfl

theorem regBasisPerm_mul (f g : Equiv.Perm β) :
    regBasisPerm f * regBasisPerm g = regBasisPerm (f * g) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (g x)]
  · by_cases h : y = f (g x) <;> simp [regBasisPerm, h]
  · intro z _ hz; simp [regBasisPerm, hz]
  · simp

omit [Fintype β] in
@[simp] theorem regBasisPerm_one : regBasisPerm (1 : Equiv.Perm β) = 1 := by
  ext y x
  by_cases h : y = x <;> simp [regBasisPerm, Matrix.one_apply, h]

omit [Fintype β] in
theorem conjTranspose_regBasisPerm (f : Equiv.Perm β) :
    (regBasisPerm f)ᴴ = regBasisPerm f⁻¹ := by
  ext y x
  simp only [regBasisPerm, conjTranspose_apply, of_apply]
  have : (x = f y) ↔ (y = f⁻¹ x) := by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · simp

theorem regBasisPerm_unitary (f : Equiv.Perm β) : (regBasisPerm f)ᴴ * regBasisPerm f = 1 := by
  rw [conjTranspose_regBasisPerm, regBasisPerm_mul, inv_mul_cancel, regBasisPerm_one]

/-- `regBasisPerm` as a monoid homomorphism. -/
def regBasisPermHom : Equiv.Perm β →* Matrix β β ℂ where
  toFun := regBasisPerm
  map_one' := regBasisPerm_one
  map_mul' f g := (regBasisPerm_mul f g).symm

@[simp] theorem regBasisPermHom_apply (f : Equiv.Perm β) :
    regBasisPermHom f = regBasisPerm f := rfl

theorem regBasisPerm_mulVec (f : Equiv.Perm β) (v : β → ℂ) (y : β) :
    (regBasisPerm f *ᵥ v) y = v (f⁻¹ y) := by
  simp only [mulVec, dotProduct, regBasisPerm, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (f⁻¹ y)]
  · simp
  · intro z _ hz
    have : y ≠ f z := fun h => hz (by rw [h]; simp)
    simp [this]
  · simp

theorem regBasisPerm_mul_apply {κ : Type*} (f : Equiv.Perm β) (M : Matrix β κ ℂ) (y : β)
    (k : κ) : (regBasisPerm f * M) y k = M (f⁻¹ y) k := by
  have := regBasisPerm_mulVec f (fun x => M x k) y
  simpa [mulVec, dotProduct, Matrix.mul_apply] using this

theorem mul_regBasisPerm_apply {κ : Type*} [Fintype κ] (f : Equiv.Perm β) (M : Matrix κ β ℂ)
    (k : κ) (x : β) : (M * regBasisPerm f) k x = M k (f x) := by
  simp only [Matrix.mul_apply, regBasisPerm, of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A circuit of permutation gates implements the permutation matrix of the composed
bijection. -/
def circuitPermOf {G : Type*} (pf : G → Equiv.Perm β) : List (List G) → Equiv.Perm β
  | [] => 1
  | l :: c => circuitPermOf pf c * (l.map pf).prod

omit [Fintype β] [DecidableEq β] in
theorem circuitPermOf_append {G : Type*} (pf : G → Equiv.Perm β) (c d : List (List G)) :
    circuitPermOf pf (c ++ d) = circuitPermOf pf d * circuitPermOf pf c := by
  induction c with
  | nil => simp [circuitPermOf]
  | cons l c ih => simp [circuitPermOf, ih, mul_assoc]

omit [Fintype β] [DecidableEq β] in
theorem circuitPermOf_singleton {G : Type*} (pf : G → Equiv.Perm β) (l : List G) :
    circuitPermOf pf [l] = (l.map pf).prod := by
  simp [circuitPermOf]

theorem circuitOp_eq_regBasisPerm {G : Type*} (den : G → Matrix β β ℂ)
    (pf : G → Equiv.Perm β) :
    ∀ (c : List (List G)), (∀ l ∈ c, ∀ g ∈ l, den g = regBasisPerm (pf g)) →
      circuitOp den c = regBasisPerm (circuitPermOf pf c)
  | [], _ => by simp [circuitPermOf]
  | l :: c, h => by
    rw [circuitOp_cons, circuitOp_eq_regBasisPerm den pf c fun l' hl' => h l'
      (List.mem_cons_of_mem _ hl'), circuitPermOf, ← regBasisPerm_mul]
    congr 1
    have hl : l.map den = l.map (regBasisPermHom ∘ pf) :=
      List.map_congr_left fun g hg => h l (by simp) g hg
    rw [layerOp, hl, ← List.map_map, ← map_list_prod]
    rfl

end BasisPerm

/-! ### Registers and local operators -/

section Registers

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*}

/-- `x` and `y` agree outside `S`. -/
def RegAgreeOff (S : Finset ι) (x y : ∀ i, V i) : Prop := ∀ i, i ∉ S → x i = y i

/-- `x` and `y` agree on `S`. -/
def RegAgreeOn (S : Finset ι) (x y : ∀ i, V i) : Prop := ∀ i ∈ S, x i = y i

omit [DecidableEq ι] in
theorem RegAgreeOff.symm {S : Finset ι} {x y : ∀ i, V i} (h : RegAgreeOff S x y) :
    RegAgreeOff S y x := fun i hi => (h i hi).symm

omit [DecidableEq ι] in
theorem RegAgreeOff.trans {S : Finset ι} {x y z : ∀ i, V i} (h : RegAgreeOff S x y)
    (h' : RegAgreeOff S y z) : RegAgreeOff S x z := fun i hi => (h i hi).trans (h' i hi)

omit [DecidableEq ι] in
theorem RegAgreeOff.mono {S T : Finset ι} {x y : ∀ i, V i} (h : RegAgreeOff S x y)
    (hST : S ⊆ T) : RegAgreeOff T x y := fun i hi => h i fun h' => hi (hST h')

omit [DecidableEq ι] in
theorem RegAgreeOff.refl (S : Finset ι) (x : ∀ i, V i) : RegAgreeOff S x x := fun _ _ => rfl

omit [DecidableEq ι] in
theorem RegAgreeOn.mono {S T : Finset ι} {x y : ∀ i, V i} (h : RegAgreeOn T x y)
    (hST : S ⊆ T) : RegAgreeOn S x y := fun i hi => h i (hST hi)

variable [Fintype ι] [∀ i, DecidableEq (V i)]

instance (S : Finset ι) (x y : ∀ i, V i) : Decidable (RegAgreeOff S x y) := by
  unfold RegAgreeOff; infer_instance

variable [∀ i, Fintype (V i)]

/-- **An operator local on the registers `S`**: it acts as the identity off `S` and its matrix
entries depend only on the `S`-coordinates. -/
structure IsRegLocal (S : Finset ι) (M : Matrix (∀ i, V i) (∀ i, V i) ℂ) : Prop where
  eq_zero : ∀ y x, ¬ RegAgreeOff S y x → M y x = 0
  congr : ∀ y x y' x', RegAgreeOff S y x → RegAgreeOff S y' x' → RegAgreeOn S y y' →
    RegAgreeOn S x x' → M y x = M y' x'

/-- `x` on `S`, `y` elsewhere. -/
def regMix (S : Finset ι) (x y : ∀ i, V i) : ∀ i, V i := fun i => if i ∈ S then x i else y i

omit [(i : ι) → DecidableEq (V i)] in
/-- **Matrix product of operators supported on disjoint registers**: a single intermediate
basis state contributes. -/
theorem mul_apply_of_isRegLocal {S T : Finset ι} {A B : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hA : IsRegLocal S A) (hB : IsRegLocal T B) (hST : Disjoint S T) (y x : ∀ i, V i) :
    (A * B) y x = A y (regMix S x y) * B (regMix S x y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (regMix S x y)]
  · intro z _ hz
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ regMix S x y i := by
      exact Function.ne_iff.mp hz
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := Finset.disjoint_left.1 hST hiS
      have : ¬ RegAgreeOff T z x := fun h => hi (by simp [regMix, hiS, h i hiT])
      rw [hB.eq_zero _ _ this, mul_zero]
    · have : ¬ RegAgreeOff S y z := fun h => hi (by simp [regMix, hiS, h i hiS])
      rw [hA.eq_zero _ _ this, zero_mul]
  · simp

/-- **Local operators on disjoint registers commute.** -/
theorem IsRegLocal.commute {S T : Finset ι} {A B : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hA : IsRegLocal S A) (hB : IsRegLocal T B) (hST : Disjoint S T) : Commute A B := by
  ext y x
  rw [mul_apply_of_isRegLocal hA hB hST, mul_apply_of_isRegLocal hB hA hST.symm]
  set z₁ := regMix S x y
  set z₂ := regMix T x y
  by_cases hyx : RegAgreeOff (S ∪ T) y x
  · have h1 : A y z₁ = A z₂ x := by
      refine hA.congr _ _ _ _ (fun i hi => by simp [z₁, regMix, hi]) (fun i hi => ?_)
        (fun i hi => ?_) (fun i hi => by simp [z₁, regMix, hi])
      · by_cases hiT : i ∈ T
        · simp [z₂, regMix, hiT]
        · simp only [z₂, regMix, hiT, ite_false]
          exact hyx i (by simp [hi, hiT])
      · have : i ∉ T := Finset.disjoint_left.1 hST hi
        simp [z₂, regMix, this]
    have h2 : B z₁ x = B y z₂ := by
      refine hB.congr _ _ _ _ (fun i hi => ?_) (fun i hi => by simp [z₂, regMix, hi])
        (fun i hi => ?_) (fun i hi => by simp [z₂, regMix, hi])
      · by_cases hiS : i ∈ S
        · simp [z₁, regMix, hiS]
        · simp only [z₁, regMix, hiS, ite_false]
          exact hyx i (by simp [hi, hiS])
      · have : i ∉ S := Finset.disjoint_right.1 hST hi
        simp [z₁, regMix, this]
    rw [h1, h2, mul_comm]
  · obtain ⟨i, hi, hne⟩ : ∃ i, i ∉ S ∪ T ∧ y i ≠ x i := by
      by_contra h
      exact hyx fun i hi => by_contra fun hne => h ⟨i, hi, hne⟩
    have hiS : i ∉ S := fun h => hi (Finset.mem_union_left _ h)
    have hiT : i ∉ T := fun h => hi (Finset.mem_union_right _ h)
    have hB0 : B z₁ x = 0 := hB.eq_zero _ _ fun h => hne (by
      have := h i hiT; simpa [z₁, regMix, hiS] using this)
    have hA0 : A z₂ x = 0 := hA.eq_zero _ _ fun h => hne (by
      have := h i hiS; simpa [z₂, regMix, hiT] using this)
    rw [hB0, hA0, mul_zero, mul_zero]

omit [(i : ι) → Fintype (V i)] in
theorem IsRegLocal.mono {S T : Finset ι} {M : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hM : IsRegLocal S M) (hST : S ⊆ T) : IsRegLocal T M := by
  refine ⟨fun y x h => hM.eq_zero y x fun h' => h (h'.mono hST), ?_⟩
  intro y x y' x' hyx hyx' hyy hxx
  by_cases h1 : RegAgreeOff S y x
  · by_cases h2 : RegAgreeOff S y' x'
    · exact hM.congr _ _ _ _ h1 h2 (hyy.mono hST) (hxx.mono hST)
    · exfalso
      apply h2
      intro i hi
      by_cases hiT : i ∈ T
      · rw [← hyy i hiT, ← hxx i hiT]; exact h1 i hi
      · exact hyx' i hiT
  · by_cases h2 : RegAgreeOff S y' x'
    · exfalso
      apply h1
      intro i hi
      by_cases hiT : i ∈ T
      · rw [hyy i hiT, hxx i hiT]; exact h2 i hi
      · exact hyx i hiT
    · rw [hM.eq_zero _ _ h1, hM.eq_zero _ _ h2]

omit [DecidableEq ι] [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
/-- A local operator preserves the coordinates outside its support. -/
theorem IsRegLocal.apply_eq_zero_of_ne {S : Finset ι} {M : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hM : IsRegLocal S M) {i : ι} (hi : i ∉ S) {y x : ∀ i, V i} (h : y i ≠ x i) :
    M y x = 0 :=
  hM.eq_zero y x fun h' => h (h' i hi)

omit [(i : ι) → Fintype (V i)] in
theorem isRegLocal_one (S : Finset ι) :
    IsRegLocal S (1 : Matrix (∀ i, V i) (∀ i, V i) ℂ) := by
  refine ⟨fun y x h => ?_, fun y x y' x' h1 h2 h3 h4 => ?_⟩
  · have : y ≠ x := fun e => h (e ▸ RegAgreeOff.refl S y)
    simp [this]
  · have e1 : (y = x) ↔ (y' = x') := by
      constructor
      · rintro rfl
        funext i
        by_cases hi : i ∈ S
        · rw [← h3 i hi, h4 i hi]
        · exact h2 i hi
      · rintro rfl
        funext i
        by_cases hi : i ∈ S
        · rw [h3 i hi, ← h4 i hi]
        · exact h1 i hi
    by_cases h : y = x
    · simp [Matrix.one_apply, h, e1.1 h]
    · simp [h, (not_congr e1).1 h]

theorem IsRegLocal.mul {S : Finset ι} {A B : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hA : IsRegLocal S A) (hB : IsRegLocal S B) : IsRegLocal S (A * B) := by
  refine ⟨fun y x h => ?_, fun y x y' x' h1 h2 h3 h4 => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : RegAgreeOff S y z
    · rw [hB.eq_zero z x fun h' => h (hz.trans h'), mul_zero]
    · rw [hA.eq_zero y z hz, zero_mul]
  · -- the map `z ↦ regMix S z y'` matches the intermediate states agreeing with `y` off `S`
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hl : ∀ z, A y z * B z x =
        if RegAgreeOff S y z then A y z * B z x else 0 := by
      intro z
      split_ifs with h
      · rfl
      · rw [hA.eq_zero y z h, zero_mul]
    have hr : ∀ z, A y' z * B z x' =
        if RegAgreeOff S y' z then A y' z * B z x' else 0 := by
      intro z
      split_ifs with h
      · rfl
      · rw [hA.eq_zero y' z h, zero_mul]
    rw [Finset.sum_congr rfl (fun z _ => hl z), Finset.sum_congr rfl (fun z _ => hr z),
      ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun z _ => regMix S z y') (fun z _ => regMix S z y) ?_ ?_ ?_ ?_ ?_
    · intro z _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      simp [regMix, hi]
    · intro z _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      simp [regMix, hi]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      funext i
      by_cases hi : i ∈ S
      · simp [regMix, hi]
      · simp [regMix, hi, hz i hi]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      funext i
      by_cases hi : i ∈ S
      · simp [regMix, hi]
      · simp [regMix, hi, hz i hi]
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hz' : RegAgreeOff S z x := hz.symm.trans h1
      congr 1
      · refine hA.congr _ _ _ _ hz (fun i hi => by simp [regMix, hi]) h3
          (fun i hi => by simp [regMix, hi])
      · refine hB.congr _ _ _ _ hz' (fun i hi => ?_) (fun i hi => by simp [regMix, hi]) h4
        simp only [regMix, hi, ite_false]
        exact h2 i hi

/-! #### Permutations of basis states moving only `S` -/

/-- **A permutation of basis states local on `S`**: it changes only the `S`-coordinates, and the
new `S`-coordinates depend only on the old ones. -/
structure IsRegLocalPerm (S : Finset ι) (f : Equiv.Perm (∀ i, V i)) : Prop where
  agreeOff : ∀ x, RegAgreeOff S (f x) x
  congr : ∀ x x', RegAgreeOn S x x' → RegAgreeOn S (f x) (f x')

omit [(i : ι) → Fintype (V i)] in
theorem IsRegLocalPerm.isRegLocal {S : Finset ι} {f : Equiv.Perm (∀ i, V i)}
    (hf : IsRegLocalPerm S f) : IsRegLocal S (regBasisPerm f) := by
  refine ⟨fun y x h => ?_, fun y x y' x' h1 h2 h3 h4 => ?_⟩
  · have : y ≠ f x := fun e => h (e ▸ hf.agreeOff x)
    simp [regBasisPerm, this]
  · have key : ∀ y x y' x', RegAgreeOff S y' x' → RegAgreeOn S y y' → RegAgreeOn S x x' →
        y = f x → y' = f x' := by
      intro y x y' x' h2 h3 h4 e
      funext i
      by_cases hi : i ∈ S
      · rw [← h3 i hi, e, hf.congr x x' h4 i hi]
      · rw [h2 i hi, hf.agreeOff x' i hi]
    have e1 : (y = f x) ↔ (y' = f x') :=
      ⟨key y x y' x' h2 h3 h4, key y' x' y x h1 (fun i hi => (h3 i hi).symm)
        (fun i hi => (h4 i hi).symm)⟩
    by_cases h : y = f x
    · simp [regBasisPerm, h, e1.1 h]
    · simp [regBasisPerm, h, (not_congr e1).1 h]

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
theorem IsRegLocalPerm.mono {S T : Finset ι} {f : Equiv.Perm (∀ i, V i)}
    (hf : IsRegLocalPerm S f) (hST : S ⊆ T) : IsRegLocalPerm T f := by
  refine ⟨fun x => (hf.agreeOff x).mono hST, fun x x' h i hi => ?_⟩
  by_cases hiS : i ∈ S
  · exact hf.congr x x' (h.mono hST) i hiS
  · rw [hf.agreeOff x i hiS, hf.agreeOff x' i hiS, h i hi]

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] [DecidableEq ι] in
theorem IsRegLocalPerm.mul {S : Finset ι} {f g : Equiv.Perm (∀ i, V i)}
    (hf : IsRegLocalPerm S f) (hg : IsRegLocalPerm S g) : IsRegLocalPerm S (f * g) :=
  ⟨fun x => (hf.agreeOff (g x)).trans (hg.agreeOff x),
    fun x x' h => hf.congr _ _ (hg.congr x x' h)⟩

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] [DecidableEq ι] in
theorem isRegLocalPerm_one (S : Finset ι) : IsRegLocalPerm S (1 : Equiv.Perm (∀ i, V i)) :=
  ⟨fun x => RegAgreeOff.refl S x, fun _ _ h => h⟩

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
theorem IsRegLocalPerm.inv {S : Finset ι} {f : Equiv.Perm (∀ i, V i)}
    (hf : IsRegLocalPerm S f) : IsRegLocalPerm S f⁻¹ := by
  refine ⟨fun x => ?_, fun x x' h => ?_⟩
  · have := hf.agreeOff (f⁻¹ x)
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x] at this
    exact this.symm
  · set y := f⁻¹ x
    set y' := f⁻¹ x'
    have hz : f (regMix S y' y) = f y := by
      have h1 := hf.congr (regMix S y' y) y' (fun i hi => by simp [regMix, hi])
      funext i
      by_cases hi : i ∈ S
      · rw [h1 i hi, show f y' = x' from f.apply_symm_apply x',
          show f y = x from f.apply_symm_apply x]
        exact (h i hi).symm
      · rw [hf.agreeOff _ i hi, hf.agreeOff y i hi]; simp [regMix, hi]
    have hz' := f.injective hz
    intro i hi
    have := congrFun hz' i
    simp only [regMix, hi, ite_true] at this
    exact this.symm

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] [DecidableEq ι] in
theorem IsRegLocalPerm.list_prod {S : Finset ι} :
    ∀ {l : List (Equiv.Perm (∀ i, V i))}, (∀ f ∈ l, IsRegLocalPerm S f) →
      IsRegLocalPerm S l.prod
  | [], _ => isRegLocalPerm_one S
  | f :: l, h => by
    rw [List.prod_cons]
    exact (h f (by simp)).mul (IsRegLocalPerm.list_prod fun g hg => h g (List.mem_cons_of_mem _ hg))

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] [DecidableEq ι] in
theorem isRegLocalPerm_circuitPermOf {G : Type*} {S : Finset ι}
    (pf : G → Equiv.Perm (∀ i, V i)) :
    ∀ {c : List (List G)}, (∀ l ∈ c, ∀ g ∈ l, IsRegLocalPerm S (pf g)) →
      IsRegLocalPerm S (circuitPermOf pf c)
  | [], _ => isRegLocalPerm_one S
  | l :: c, h => by
    refine (isRegLocalPerm_circuitPermOf pf fun l' hl' => h l' (List.mem_cons_of_mem _ hl')).mul
      (IsRegLocalPerm.list_prod fun f hf => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact h l (by simp) g hg

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
/-- A local permutation commutes with updates of registers outside its support. -/
theorem IsRegLocalPerm.apply_update {S : Finset ι} {f : Equiv.Perm (∀ i, V i)}
    (hf : IsRegLocalPerm S f) {i : ι} (hi : i ∉ S) (x : ∀ i, V i) (v : V i) :
    f (Function.update x i v) = Function.update (f x) i v := by
  have hne : ∀ j ∈ S, j ≠ i := fun j hj e => hi (by rw [← e]; exact hj)
  have hon : RegAgreeOn S (Function.update x i v) x := fun j hj => by
    rw [Function.update_of_ne (hne j hj)]
  funext j
  by_cases hj : j ∈ S
  · rw [hf.congr _ _ hon j hj, Function.update_of_ne (hne j hj)]
  · rw [hf.agreeOff _ j hj]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, hf.agreeOff x j hj]

/-! #### Classical reversible gates updating one register -/

/-- **A classical reversible gate on register `q`**: `x ↦ x[q := (c x)(x_q)]`, where the
permutation `c x` of the values of `q` does not depend on `q` itself. -/
def regActEquiv (q : ι) (c : (∀ i, V i) → Equiv.Perm (V q))
    (hc : ∀ x v, c (Function.update x q v) = c x) : Equiv.Perm (∀ i, V i) where
  toFun x := Function.update x q (c x (x q))
  invFun x := Function.update x q ((c x)⁻¹ (x q))
  left_inv x := by
    simp only [hc, Function.update_self, Function.update_idem]
    rw [show (c x)⁻¹ (c x (x q)) = x q from (c x).symm_apply_apply (x q),
      Function.update_eq_self]
  right_inv x := by
    simp only [hc, Function.update_self, Function.update_idem]
    rw [show c x ((c x)⁻¹ (x q)) = x q from (c x).apply_symm_apply (x q),
      Function.update_eq_self]

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
theorem regActEquiv_apply (q : ι) (c : (∀ i, V i) → Equiv.Perm (V q))
    (hc : ∀ x v, c (Function.update x q v) = c x) (x : ∀ i, V i) :
    regActEquiv q c hc x = Function.update x q (c x (x q)) := rfl

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
theorem regActEquiv_symm_apply (q : ι) (c : (∀ i, V i) → Equiv.Perm (V q))
    (hc : ∀ x v, c (Function.update x q v) = c x) (x : ∀ i, V i) :
    (regActEquiv q c hc)⁻¹ x = Function.update x q ((c x)⁻¹ (x q)) := rfl

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
/-- The gate is local on `q` and the registers `R` that `c` reads. -/
theorem isRegLocalPerm_regActEquiv (q : ι) (c : (∀ i, V i) → Equiv.Perm (V q))
    (hc : ∀ x v, c (Function.update x q v) = c x) {R : Finset ι}
    (hR : ∀ x x', RegAgreeOn R x x' → c x = c x') :
    IsRegLocalPerm (insert q R) (regActEquiv q c hc) := by
  refine ⟨fun x i hi => ?_, fun x x' h i hi => ?_⟩
  · have : i ≠ q := fun e => hi (e ▸ Finset.mem_insert_self q R)
    rw [regActEquiv_apply, Function.update_of_ne this]
  · rw [regActEquiv_apply, regActEquiv_apply]
    by_cases hiq : i = q
    · subst hiq
      rw [Function.update_self, Function.update_self, hR x x' (h.mono (Finset.subset_insert _ _)),
        h i (Finset.mem_insert_self _ _)]
    · rw [Function.update_of_ne hiq, Function.update_of_ne hiq]
      exact h i hi

omit [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
/-- **Parallel updates**: permutations each updating one register `q g`, on distinct registers,
whose new values read no register updated by another gate of the list, compose to the
simultaneous update. -/
theorem list_prod_apply_of_updates {G : Type*} (pf : G → Equiv.Perm (∀ i, V i)) (q : G → ι)
    (val : ∀ g, (∀ i, V i) → V (q g)) :
    ∀ (l : List G), (l.map q).Nodup →
      (∀ g ∈ l, ∀ x, pf g x = Function.update x (q g) (val g x)) →
      (∀ g ∈ l, ∀ x x', (∀ i, (∀ g' ∈ l, i ≠ q g' ∨ g' = g) → x i = x' i) →
        val g x = val g x') →
      ∀ x, (∀ g ∈ l, (l.map pf).prod x (q g) = val g x) ∧
        (∀ i, i ∉ l.map q → (l.map pf).prod x i = x i)
  | [], _, _, _, x => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl⟩
  | g :: l, hnd, hpf, hval, x => by
    have hnd' : (l.map q).Nodup := (List.nodup_cons.1 (by simpa using hnd)).2
    have hqg : q g ∉ l.map q := (List.nodup_cons.1 (by simpa using hnd)).1
    have hval' : ∀ g' ∈ l, ∀ x x',
        (∀ i, (∀ g'' ∈ l, i ≠ q g'' ∨ g'' = g') → x i = x' i) →
        val g' x = val g' x' := by
      intro g' hg' x x' hxx
      refine hval g' (List.mem_cons_of_mem _ hg') x x' fun i hi => hxx i fun g'' hg'' =>
        hi g'' (List.mem_cons_of_mem _ hg'')
    obtain ⟨ih1, ih2⟩ := list_prod_apply_of_updates pf q val l hnd'
      (fun g' hg' => hpf g' (List.mem_cons_of_mem _ hg')) hval' x
    set P := (l.map pf).prod
    have hPx : val g (P x) = val g x := by
      refine hval g (by simp) _ _ fun i hi => ?_
      refine ih2 i fun hil => ?_
      obtain ⟨g'', hg'', rfl⟩ := List.mem_map.1 hil
      rcases hi g'' (List.mem_cons_of_mem _ hg'') with h | h
      · exact h rfl
      · subst h; exact hqg (List.mem_map_of_mem hg'')
    have hres : ((g :: l).map pf).prod x = Function.update (P x) (q g) (val g x) := by
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hpf g (by simp), hPx]
    refine ⟨fun g' hg' => ?_, fun i hi => ?_⟩
    · rw [hres]
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact Function.update_self _ _ _
      · have hne : q g' ≠ q g := fun e => hqg (e ▸ List.mem_map_of_mem hg')
        rw [Function.update_of_ne hne, ih1 g' hg']
    · have hne : i ≠ q g := fun e => hi (e ▸ by simp)
      rw [hres, Function.update_of_ne hne]
      exact ih2 i fun h => hi (List.mem_cons_of_mem _ h)

/-! #### Single-register operators and their tensor products -/

/-- **A single-register operator** `u` on register `q` (the identity elsewhere). -/
def singleRegOp (q : ι) (u : Matrix (V q) (V q) ℂ) : Matrix (∀ i, V i) (∀ i, V i) ℂ :=
  of fun y x => if RegAgreeOff {q} y x then u (y q) (x q) else 0

/-- **The tensor product of single-register operators** `u q` over the registers `q ∈ Q`. -/
def regTensorOp (Q : Finset ι) (u : ∀ q, Matrix (V q) (V q) ℂ) :
    Matrix (∀ i, V i) (∀ i, V i) ℂ :=
  of fun y x => if RegAgreeOff Q y x then ∏ q ∈ Q, u q (y q) (x q) else 0

omit [(i : ι) → Fintype (V i)] in
theorem isRegLocal_regTensorOp (Q : Finset ι) (u : ∀ q, Matrix (V q) (V q) ℂ) :
    IsRegLocal Q (regTensorOp Q u) := by
  refine ⟨fun y x h => by simp [regTensorOp, h], fun y x y' x' h1 h2 h3 h4 => ?_⟩
  simp only [regTensorOp, of_apply, h1, h2, ite_true]
  exact Finset.prod_congr rfl fun q hq => by rw [h3 q hq, h4 q hq]

omit [(i : ι) → Fintype (V i)] in
theorem singleRegOp_eq_regTensorOp (q : ι) (u : ∀ q, Matrix (V q) (V q) ℂ) :
    singleRegOp q (u q) = regTensorOp {q} u := by
  ext y x
  simp [singleRegOp, regTensorOp]

omit [(i : ι) → Fintype (V i)] in
theorem isRegLocal_singleRegOp (q : ι) (u : Matrix (V q) (V q) ℂ) :
    IsRegLocal {q} (singleRegOp q u) := by
  refine ⟨fun y x h => by simp [singleRegOp, h], fun y x y' x' h1 h2 h3 h4 => ?_⟩
  simp only [singleRegOp, of_apply, h1, h2, ite_true]
  rw [h3 q (by simp), h4 q (by simp)]

omit [(i : ι) → Fintype (V i)] in
@[simp] theorem regTensorOp_empty (u : ∀ q, Matrix (V q) (V q) ℂ) :
    regTensorOp (∅ : Finset ι) u = 1 := by
  ext y x
  by_cases h : y = x
  · subst h; simp [regTensorOp, RegAgreeOff]
  · have : ¬ RegAgreeOff (∅ : Finset ι) y x := fun h' => h (funext fun i => h' i (by simp))
    simp [regTensorOp, this, h]

theorem regTensorOp_mul_regTensorOp {Q Q' : Finset ι} (hQ : Disjoint Q Q')
    (u : ∀ q, Matrix (V q) (V q) ℂ) :
    regTensorOp Q u * regTensorOp Q' u = regTensorOp (Q ∪ Q') u := by
  ext y x
  rw [mul_apply_of_isRegLocal (isRegLocal_regTensorOp Q u) (isRegLocal_regTensorOp Q' u) hQ]
  set z := regMix Q x y
  by_cases hyx : RegAgreeOff (Q ∪ Q') y x
  · have h1 : RegAgreeOff Q y z := fun i hi => by simp [z, regMix, hi]
    have h2 : RegAgreeOff Q' z x := fun i hi => by
      by_cases hiQ : i ∈ Q
      · simp [z, regMix, hiQ]
      · simp only [z, regMix, hiQ, ite_false]; exact hyx i (by simp [hiQ, hi])
    simp only [regTensorOp, of_apply, h1, h2, hyx, ite_true]
    rw [Finset.prod_union hQ]
    congr 1
    · exact Finset.prod_congr rfl fun q hq => by simp [z, regMix, hq]
    · exact Finset.prod_congr rfl fun q hq => by
        have : q ∉ Q := Finset.disjoint_right.1 hQ hq
        simp [z, regMix, this]
  · simp only [regTensorOp, of_apply, hyx, ite_false]
    by_cases h1 : RegAgreeOff Q y z
    · have h2 : ¬ RegAgreeOff Q' z x := fun h2 => hyx fun i hi => by
        have hiQ : i ∉ Q := fun h => hi (Finset.mem_union_left _ h)
        have hiQ' : i ∉ Q' := fun h => hi (Finset.mem_union_right _ h)
        rw [h1 i hiQ, h2 i hiQ']
      simp [h2]
    · simp [h1]

/-- **A list of single-register operators on distinct registers is their tensor product.** -/
theorem list_prod_singleRegOp (u : ∀ q, Matrix (V q) (V q) ℂ) :
    ∀ {qs : List ι}, qs.Nodup →
      (qs.map fun q => singleRegOp q (u q)).prod = regTensorOp qs.toFinset u
  | [], _ => by simp
  | q :: qs, h => by
    have hq : q ∉ qs := (List.nodup_cons.1 h).1
    rw [List.map_cons, List.prod_cons, list_prod_singleRegOp u (List.nodup_cons.1 h).2,
      singleRegOp_eq_regTensorOp, regTensorOp_mul_regTensorOp (by simpa using hq)]
    congr 1
    ext i; simp

omit [(i : ι) → Fintype (V i)] in
theorem conjTranspose_singleRegOp (q : ι) (u : Matrix (V q) (V q) ℂ) :
    (singleRegOp q u)ᴴ = singleRegOp q uᴴ := by
  ext y x
  simp only [singleRegOp, conjTranspose_apply, of_apply]
  by_cases h : RegAgreeOff {q} x y
  · simp [h, h.symm]
  · have h' : ¬ RegAgreeOff {q} y x := fun h' => h h'.symm
    simp [h, h']

/-- Sum over the basis states that agree with `y` off one register. -/
theorem sum_regAgreeOff_singleton (q : ι) (y : ∀ i, V i) (F : (∀ i, V i) → ℂ) :
    ∑ z, (if RegAgreeOff {q} y z then F z else 0) = ∑ a : V q, F (Function.update y q a) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun z _ => z q) (fun a _ => Function.update y q a) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have : i ≠ q := by simpa using hi
    rw [Function.update_of_ne this]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hz i (by simpa using hi)
  · intro a _; simp
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    congr 1
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact (hz i (by simpa using hi)).symm

theorem singleRegOp_mul (q : ι) (u u' : Matrix (V q) (V q) ℂ) :
    singleRegOp q u * singleRegOp q u' = singleRegOp q (u * u') := by
  ext y x
  rw [Matrix.mul_apply]
  have hl : ∀ z, singleRegOp q u y z * singleRegOp q u' z x =
      if RegAgreeOff {q} y z then
        (if RegAgreeOff {q} y x then u (y q) (z q) * u' (z q) (x q) else 0) else 0 := by
    intro z
    by_cases h1 : RegAgreeOff {q} y z
    · by_cases h2 : RegAgreeOff {q} y x
      · have h3 : RegAgreeOff {q} z x := h1.symm.trans h2
        simp [singleRegOp, h1, h2, h3]
      · have h3 : ¬ RegAgreeOff {q} z x := fun h3 => h2 (h1.trans h3)
        simp [singleRegOp, h1, h2, h3]
    · simp [singleRegOp, h1]
  simp only [hl]
  rw [sum_regAgreeOff_singleton]
  by_cases h2 : RegAgreeOff {q} y x
  · simp [singleRegOp, h2, Matrix.mul_apply]
  · simp [singleRegOp, h2]

omit [(i : ι) → Fintype (V i)] in
@[simp] theorem singleRegOp_one (q : ι) : singleRegOp q (1 : Matrix (V q) (V q) ℂ) = 1 := by
  ext y x
  by_cases h : y = x
  · subst h; simp [singleRegOp, RegAgreeOff.refl]
  · by_cases h' : RegAgreeOff {q} y x
    · have : y q ≠ x q := fun e => h (funext fun i => by
        by_cases hi : i = q
        · subst hi; exact e
        · exact h' i (by simpa using hi))
      simp [singleRegOp, h', Matrix.one_apply, this, h]
    · simp [singleRegOp, h', Matrix.one_apply, h]

theorem singleRegOp_unitary (q : ι) {u : Matrix (V q) (V q) ℂ} (hu : uᴴ * u = 1) :
    (singleRegOp q u)ᴴ * singleRegOp q u = 1 := by
  rw [conjTranspose_singleRegOp, singleRegOp_mul, hu, singleRegOp_one]

/-- A single-register operator applied to a basis vector. -/
theorem singleRegOp_mulVec_single (q : ι) (u : Matrix (V q) (V q) ℂ) (x : ∀ i, V i) (c : ℂ) :
    singleRegOp q u *ᵥ Pi.single x c =
      ∑ a : V q, (u a (x q) * c) • Pi.single (Function.update x q a) 1 := by
  funext y
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mulVec, dotProduct, Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp),
    Pi.single_eq_same]
  unfold singleRegOp
  rw [of_apply]
  by_cases h : RegAgreeOff {q} y x
  · have hupd : Function.update x q (y q) = y := by
      funext i
      by_cases hi : i = q
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact (h i (by simpa using hi)).symm
    simp only [h, ite_true]
    rw [Finset.sum_eq_single (y q)]
    · rw [hupd]; simp
    · intro a _ ha
      have : y ≠ Function.update x q a := fun e => ha (by rw [e]; simp)
      simp [this]
    · simp
  · simp only [h, ite_false, zero_mul]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    have : y ≠ Function.update x q a := by
      rintro rfl
      exact h fun i hi => Function.update_of_ne (by simpa using hi) _ _
    simp [this]

omit [(i : ι) → Fintype (V i)] in
/-- **A diagonal operator** whose entries depend only on the `S`-coordinates is local on `S`. -/
theorem isRegLocal_diagonal {S : Finset ι} {g : (∀ i, V i) → ℂ}
    (hg : ∀ x x', RegAgreeOn S x x' → g x = g x') : IsRegLocal S (diagonal g) := by
  refine ⟨fun y x h => ?_, fun y x y' x' h1 h2 h3 h4 => ?_⟩
  · have : y ≠ x := fun e => h (e ▸ RegAgreeOff.refl S y)
    simp [diagonal_apply_ne _ this]
  · have e1 : (y = x) ↔ (y' = x') := by
      constructor
      · rintro rfl
        funext i
        by_cases hi : i ∈ S
        · rw [← h3 i hi, h4 i hi]
        · exact h2 i hi
      · rintro rfl
        funext i
        by_cases hi : i ∈ S
        · rw [h3 i hi, ← h4 i hi]
        · exact h1 i hi
    by_cases h : y = x
    · subst h
      rw [diagonal_apply_eq, e1.1 rfl, diagonal_apply_eq]
      exact hg _ _ h4
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ ((not_congr e1).1 h)]

/-! #### Operators that never change a set of registers -/

/-- **`M` never changes the registers `N`**: its entries vanish unless the input and output
agree on `N`. -/
def RegFixes (N : Finset ι) (M : Matrix (∀ i, V i) (∀ i, V i) ℂ) : Prop :=
  ∀ y x, ¬ RegAgreeOn N y x → M y x = 0

omit [(i : ι) → DecidableEq (V i)] in
theorem RegFixes.mul {N : Finset ι} {A B : Matrix (∀ i, V i) (∀ i, V i) ℂ} (hA : RegFixes N A)
    (hB : RegFixes N B) : RegFixes N (A * B) := by
  intro y x hyx
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hyz : RegAgreeOn N y z
  · have : ¬ RegAgreeOn N z x := fun hzx => hyx fun i hi => (hyz i hi).trans (hzx i hi)
    rw [hB z x this, mul_zero]
  · rw [hA y z hyz, zero_mul]

omit [DecidableEq ι] [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
theorem RegFixes.conjTranspose {N : Finset ι} {M : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hM : RegFixes N M) : RegFixes N Mᴴ := by
  intro y x hyx
  rw [conjTranspose_apply, hM x y fun h => hyx fun i hi => (h i hi).symm, star_zero]

omit [DecidableEq ι] [Fintype ι] [(i : ι) → DecidableEq (V i)] [(i : ι) → Fintype (V i)] in
theorem IsRegLocal.regFixes {S N : Finset ι} {M : Matrix (∀ i, V i) (∀ i, V i) ℂ}
    (hM : IsRegLocal S M) (hSN : Disjoint S N) : RegFixes N M := fun y x hyx =>
  hM.eq_zero y x fun h => hyx fun i hi => h i (Finset.disjoint_right.1 hSN hi)

omit [DecidableEq ι] [(i : ι) → Fintype (V i)] in
theorem regFixes_regBasisPerm {N : Finset ι} {f : Equiv.Perm (∀ i, V i)}
    (hf : ∀ x, RegAgreeOn N (f x) x) : RegFixes N (regBasisPerm f) := by
  intro y x hyx
  have : y ≠ f x := fun e => hyx (e ▸ hf x)
  simp [regBasisPerm, this]

omit [DecidableEq ι] [(i : ι) → Fintype (V i)] in
theorem regFixes_one (N : Finset ι) : RegFixes N (1 : Matrix (∀ i, V i) (∀ i, V i) ℂ) := by
  intro y x hyx
  have : y ≠ x := fun e => hyx (e ▸ fun _ _ => rfl)
  simp [this]

end Registers

/-! ### Workspace registers restored by a circuit -/

section Workspace

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- **`M` never changes the workspace `W`.** -/
def IsWorkspaceDiag (M : Matrix (X × W) (X × W) ℂ) : Prop :=
  ∀ a b w w', w ≠ w' → M (a, w) (b, w') = 0

/-- **The block of `M` on the workspace value `w₀`.** -/
def workspaceBlock (M : Matrix (X × W) (X × W) ℂ) (w₀ : W) : Matrix X X ℂ :=
  of fun a b => M (a, w₀) (b, w₀)

/-- The embedding `x ↦ x ⊗ |w₀⟩`. -/
def workspaceInsert (w₀ : W) : Matrix (X × W) X ℂ := of fun p b => if p = (b, w₀) then 1 else 0

omit [DecidableEq X] in
theorem IsWorkspaceDiag.mul {A B : Matrix (X × W) (X × W) ℂ} (hA : IsWorkspaceDiag A)
    (hB : IsWorkspaceDiag B) : IsWorkspaceDiag (A * B) := by
  intro a b w w' hw
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : w = p.2
  · rw [hB _ _ _ _ (fun e => hw (hp.trans e)), mul_zero]
  · rw [hA _ _ _ _ hp, zero_mul]

omit [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] in
theorem IsWorkspaceDiag.conjTranspose {M : Matrix (X × W) (X × W) ℂ}
    (hM : IsWorkspaceDiag M) : IsWorkspaceDiag Mᴴ := fun a b w w' hw => by
  rw [conjTranspose_apply, hM _ _ _ _ (Ne.symm hw), star_zero]

omit [DecidableEq X] [DecidableEq W] in
theorem workspaceBlock_mul {A : Matrix (X × W) (X × W) ℂ} (hA : IsWorkspaceDiag A)
    (B : Matrix (X × W) (X × W) ℂ) (w₀ : W) :
    workspaceBlock (A * B) w₀ = workspaceBlock A w₀ * workspaceBlock B w₀ := by
  ext a b
  simp only [workspaceBlock, of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single w₀]
  · intro w _ hw
    rw [hA _ _ _ _ (Ne.symm hw), zero_mul]
  · simp

omit [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] in
theorem workspaceBlock_conjTranspose (M : Matrix (X × W) (X × W) ℂ) (w₀ : W) :
    workspaceBlock Mᴴ w₀ = (workspaceBlock M w₀)ᴴ := by
  ext a b
  simp [workspaceBlock]

omit [Fintype X] [Fintype W] in
theorem workspaceBlock_one (w₀ : W) : workspaceBlock (1 : Matrix (X × W) (X × W) ℂ) w₀ = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [workspaceBlock]
  · simp [workspaceBlock, Matrix.one_apply, h]

/-- **A unitary that never changes the workspace is unitary on each workspace block.** -/
theorem workspaceBlock_unitary {M : Matrix (X × W) (X × W) ℂ} (hM : IsWorkspaceDiag M)
    (hU : Mᴴ * M = 1) (w₀ : W) : (workspaceBlock M w₀)ᴴ * workspaceBlock M w₀ = 1 := by
  rw [← workspaceBlock_conjTranspose, ← workspaceBlock_mul hM.conjTranspose, hU,
    workspaceBlock_one]

/-- **On the workspace value `w₀`, `M` acts as its block**: `M (x ⊗ w₀) = (M_{w₀} x) ⊗ w₀`. -/
theorem mul_workspaceInsert {M : Matrix (X × W) (X × W) ℂ} (hM : IsWorkspaceDiag M) (w₀ : W) :
    M * workspaceInsert w₀ = workspaceInsert w₀ * workspaceBlock M w₀ := by
  ext ⟨a, w⟩ b
  simp only [Matrix.mul_apply, workspaceInsert, workspaceBlock, of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (b, w₀)]
  · rw [ite_eq_left rfl]
    by_cases hw : w = w₀
    · subst hw
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        rw [ite_eq_right fun e => hc (Prod.mk.inj e).1.symm]
      · simp
    · rw [hM _ _ _ _ hw]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have : (a, w) ≠ (c, w₀) := fun e => hw (Prod.mk.inj e).2
      simp [this]
  · intro p _ hp; simp [hp]
  · simp

end Workspace

end NLQC.Math
