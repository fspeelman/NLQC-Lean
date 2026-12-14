module

public import NLQC.Math.RegisterCircuit
public import NLQC.Math.CoherentSwapTest

@[expose] public section

/-!
# A register circuit for coherent random SWAP tests
-/

namespace NLQC.Math

open Matrix Finset Equiv
open scoped Kronecker

/-! ### Descending products along a word -/

section DescProd

variable {G : Type*} [Monoid G]

/-- `descProd f a n = f (a + n - 1) ⋯ f (a + 1) f a`. -/
def descProd (f : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => f (a + n) * descProd f a n

@[simp] theorem descProd_zero (f : ℕ → G) (a : ℕ) : descProd f a 0 = 1 := rfl

theorem descProd_succ (f : ℕ → G) (a n : ℕ) : descProd f a (n + 1) = f (a + n) * descProd f a n :=
  rfl

theorem descProd_one (f : ℕ → G) (a : ℕ) : descProd f a 1 = f a := by
  simp [descProd]

theorem descProd_add (f : ℕ → G) (a n : ℕ) :
    ∀ m, descProd f a (n + m) = descProd f (a + n) m * descProd f a n
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc, descProd_succ, descProd_add f a n m, descProd_succ, Nat.add_assoc,
      mul_assoc]

theorem descProd_shift (f : ℕ → G) (a : ℕ) :
    ∀ n, descProd f (a + 1) n = descProd (fun j => f (j + 1)) a n
  | 0 => rfl
  | n + 1 => by
    rw [descProd_succ, descProd_succ, descProd_shift f a n, Nat.add_right_comm]

/-- A word `Fin L → G` extended by `1` to all of `ℕ`. -/
def finExt {L : ℕ} (σ : Fin L → G) (j : ℕ) : G := if hj : j < L then σ ⟨j, hj⟩ else 1

/-- The ordered product of Kraus operators of a monoid homomorphism is the image of the
descending product. -/
theorem krausProd_monoidHom {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) :
    ∀ (L : ℕ) (σ : Fin L → G), krausProd ρ L σ = ρ (descProd (finExt σ) 0 L)
  | 0, _ => by simp [krausProd]
  | L + 1, σ => by
    rw [krausProd, krausProd_monoidHom ρ L, ← map_mul,
      congrArg (descProd (finExt σ) 0) (Nat.add_comm L 1), descProd_add, descProd_one,
      Nat.zero_add, descProd_shift]
    have e1 : (fun j => finExt σ (j + 1)) = finExt (Fin.tail σ) := by
      funext j
      simp only [finExt]
      by_cases hj : j < L
      · have hj' : j + 1 < L + 1 := by omega
        simp only [hj, hj', dite_true]; rfl
      · have hj' : ¬ j + 1 < L + 1 := by omega
        simp only [hj, hj', dite_false]
    have e2 : finExt σ 0 = σ 0 := by simp [finExt]
    rw [e1, e2]

/-- **Expansion of an ordered product of sums**: if `A ω = ∑_b c(ω, b) B_b`, then
`A(w_{L-1}) ⋯ A(w_0) = ∑_v (∏ⱼ c(wⱼ, vⱼ)) B(v_{L-1}) ⋯ B(v_0)`. -/
theorem krausProd_eq_sum_smul {n Ω β' : Type*} [Fintype n] [DecidableEq n] [Fintype β']
    {A : Ω → Matrix n n ℂ} {B : β' → Matrix n n ℂ} {c : Ω → β' → ℂ}
    (hA : ∀ ω, A ω = ∑ b, c ω b • B b) :
    ∀ (L : ℕ) (w : Fin L → Ω), krausProd A L w = ∑ v : Fin L → β', (∏ j, c (w j) (v j)) •
      krausProd B L v
  | 0, w => by simp [krausProd]
  | L + 1, w => by
    rw [krausProd, krausProd_eq_sum_smul hA L, hA, sum_pi_fin_succ_cons, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [krausProd_cons, Fin.prod_univ_succ, smul_mul_smul_comm]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [mul_comm]

end DescProd

/-! ### The Hadamard gate -/

/-- **The Hadamard gate** on a bit: `⟨a|H|b⟩ = (-1)^{ab}/√2`. -/
noncomputable def boolHadamard : Matrix Bool Bool ℂ :=
  of fun a b => (if a && b then -1 else 1) * ((√2 : ℝ) : ℂ)⁻¹

theorem inv_sqrt_two_mul_self : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem boolHadamard_unitary : boolHadamardᴴ * boolHadamard = 1 := by
  have hc : star ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, boolHadamard, of_apply, Fintype.sum_bool, star_mul',
    hc, Matrix.one_apply]
  have h := inv_sqrt_two_mul_self
  cases a <;> cases b <;> simp <;> linear_combination 2 * h

theorem kronecker_unitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]

/-! ### Registers -/

/-- **The registers** of the coherent random-SWAP-test circuit with stages `S` and `2^(h s)`
tests in stage `s`. -/
inductive SwapReg (S : Type) (h : S → ℕ) : Type
  /-- The data register. -/
  | data
  /-- Test `j` of stage `s`: the test bit and the pair choice. -/
  | test (s : S) (j : Fin (2 ^ h s))
  /-- Node `k` of the permutation tree of stage `s` (heap order, root `0`). -/
  | node (s : S) (k : Fin (2 ^ (h s + 1) - 1))
  /-- The label register of stage `s`. -/
  | label (s : S)
  deriving DecidableEq

namespace SwapReg

variable {S : Type} {h : S → ℕ}

/-- The registers as a sum type. -/
def equivSum : SwapReg S h ≃
    Unit ⊕ (Σ s, Fin (2 ^ h s)) ⊕ (Σ s, Fin (2 ^ (h s + 1) - 1)) ⊕ S where
  toFun
    | data => .inl ()
    | test s j => .inr (.inl ⟨s, j⟩)
    | node s k => .inr (.inr (.inl ⟨s, k⟩))
    | label s => .inr (.inr (.inr s))
  invFun
    | .inl _ => data
    | .inr (.inl ⟨s, j⟩) => test s j
    | .inr (.inr (.inl ⟨s, k⟩)) => node s k
    | .inr (.inr (.inr s)) => label s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨s, j⟩ | ⟨s, k⟩ | s <;> rfl

instance [Fintype S] : Fintype (SwapReg S h) := Fintype.ofEquiv _ equivSum.symm

theorem test_injective (s : S) : Function.Injective (test (h := h) s) := fun _ _ e => by
  cases e; rfl

theorem node_injective (s : S) : Function.Injective (node (h := h) s) := fun _ _ e => by
  cases e; rfl

end SwapReg

variable {S : Type} [Fintype S] [DecidableEq S] {h : S → ℕ} {D : Type} [Fintype D]
  [DecidableEq D] {r : S → ℕ}

variable (D r) in
/-- **The value types** of the registers. -/
def swapVal : SwapReg S h → Type
  | .data => D
  | .test s _ => Bool × (Fin (r s) × Fin (r s))
  | .node s _ => Perm (Fin (r s))
  | .label s => SwapLabel (r s)

instance instFintypeSwapVal : ∀ i : SwapReg S h, Fintype (swapVal D r i)
  | .data => ‹Fintype D›
  | .test _ _ => inferInstanceAs (Fintype (Bool × (Fin _ × Fin _)))
  | .node _ _ => inferInstanceAs (Fintype (Perm (Fin _)))
  | .label _ => inferInstanceAs (Fintype (SwapLabel _))

instance instDecidableEqSwapVal : ∀ i : SwapReg S h, DecidableEq (swapVal D r i)
  | .data => ‹DecidableEq D›
  | .test _ _ => inferInstanceAs (DecidableEq (Bool × (Fin _ × Fin _)))
  | .node _ _ => inferInstanceAs (DecidableEq (Perm (Fin _)))
  | .label _ => inferInstanceAs (DecidableEq (SwapLabel _))

variable (h D r) in
/-- **The basis states** of the registers. -/
abbrev SwapBasis : Type := ∀ i : SwapReg S h, swapVal D r i

/-! ### Tree indices -/

section Tree

variable {H : ℕ}

theorem two_pow_succ_sub_one (H : ℕ) : 2 ^ (H + 1) - 1 = 2 * 2 ^ H - 1 := by
  rw [pow_succ, mul_comm]

theorem one_le_two_pow (H : ℕ) : 1 ≤ 2 ^ H := Nat.one_le_two_pow

/-- The leaf of test `j`: node `2^H - 1 + j`. -/
def leafNode (j : Fin (2 ^ H)) : Fin (2 ^ (H + 1) - 1) :=
  ⟨2 ^ H - 1 + j, by have := one_le_two_pow H; rw [two_pow_succ_sub_one]; omega⟩

/-- An internal node `k < 2^H - 1`. -/
def innerNode (k : Fin (2 ^ H - 1)) : Fin (2 ^ (H + 1) - 1) :=
  ⟨k, by have := one_le_two_pow H; rw [two_pow_succ_sub_one]; omega⟩

/-- The lower child `2k + 1` of an internal node. -/
def childLo (k : Fin (2 ^ H - 1)) : Fin (2 ^ (H + 1) - 1) :=
  ⟨2 * k + 1, by have := one_le_two_pow H; have := k.isLt; rw [two_pow_succ_sub_one]; omega⟩

/-- The upper child `2k + 2` of an internal node. -/
def childHi (k : Fin (2 ^ H - 1)) : Fin (2 ^ (H + 1) - 1) :=
  ⟨2 * k + 2, by have := one_le_two_pow H; have := k.isLt; rw [two_pow_succ_sub_one]; omega⟩

/-- The root. -/
def rootNode (H : ℕ) : Fin (2 ^ (H + 1) - 1) :=
  ⟨0, by have := one_le_two_pow H; rw [two_pow_succ_sub_one]; omega⟩

end Tree

/-! ### The gates -/

/-- **The gates** of the coherent random-SWAP-test circuit. -/
inductive SwapGate (S : Type) (h : S → ℕ) : Type
  /-- Hadamard on the test bit and pair-state preparation on the pair choice of a test. -/
  | hp (s : S) (j : Fin (2 ^ h s))
  /-- Hadamard on the test bit of a test. -/
  | hh (s : S) (j : Fin (2 ^ h s))
  /-- `leaf(j) ← (a b)^z · leaf(j)`. -/
  | leaf (s : S) (j : Fin (2 ^ h s))
  /-- `node k ← node (2k+2) · node (2k+1) · node k`. -/
  | mul (s : S) (k : Fin (2 ^ h s - 1))
  /-- The data register is permuted by the root permutation. -/
  | apply (s : S)
  /-- The estimate is written into the label. -/
  | est (s : S)
  /-- The phase of the labels. -/
  | phase

/-- The permutation `(a b)^z` of a test register `(z, (a, b))`. -/
def testPerm {n : ℕ} (w : Bool × (Fin n × Fin n)) : Perm (Fin n) :=
  if w.1 then swap w.2.1 w.2.2 else 1

/-- The initial label `0`. -/
def swapLabelZero (n : ℕ) : SwapLabel n := ⟨0, by simp⟩

/-- **The registers of a gate.** -/
def swapGateSupp : SwapGate S h → Finset (SwapReg S h)
  | .hp s j => {.test s j}
  | .hh s j => {.test s j}
  | .leaf s j => {.node s (leafNode j), .test s j}
  | .mul s k => {.node s (innerNode k), .node s (childLo k), .node s (childHi k)}
  | .apply s => {.data, .node s (rootNode (h s))}
  | .est s => insert (.label s) (univ.image (.test s))
  | .phase => univ.image .label

section Gates

variable (h D r)

/-- The data value of a basis state. -/
def dataVal (x : SwapBasis h D r) : D := x .data

/-- The value of test register `j` of stage `s`. -/
def testVal (x : SwapBasis h D r) (s : S) (j : Fin (2 ^ h s)) : Bool × (Fin (r s) × Fin (r s)) :=
  x (.test s j)

/-- The value of node `k` of stage `s`. -/
def nodeVal (x : SwapBasis h D r) (s : S) (k : Fin (2 ^ (h s + 1) - 1)) : Perm (Fin (r s)) :=
  x (.node s k)

/-- The label of stage `s`. -/
def labelVal (x : SwapBasis h D r) (s : S) : SwapLabel (r s) := x (.label s)

/-- The basis state `x` with the data replaced by `v`. -/
def setData (x : SwapBasis h D r) (v : D) : SwapBasis h D r := Function.update x .data v

omit [Fintype S] [Fintype D] [DecidableEq D] in
@[simp] theorem setData_data (x : SwapBasis h D r) (v : D) : setData h D r x v .data = v :=
  Function.update_self _ _ _

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem setData_of_ne (x : SwapBasis h D r) (v : D) {i : SwapReg S h} (hi : i ≠ .data) :
    setData h D r x v i = x i :=
  Function.update_of_ne hi _ _

theorem childHi_ne_innerNode {H : ℕ} (k : Fin (2 ^ H - 1)) : childHi k ≠ innerNode k := by
  simp only [ne_eq, Fin.ext_iff, innerNode, childHi]; omega

theorem childLo_ne_innerNode {H : ℕ} (k : Fin (2 ^ H - 1)) : childLo k ≠ innerNode k := by
  simp only [ne_eq, Fin.ext_iff, innerNode, childLo]; omega

/-- The leaf gate as a permutation of basis states. -/
def leafEquiv (s : S) (j : Fin (2 ^ h s)) : Perm (SwapBasis h D r) :=
  regActEquiv (V := swapVal D r) (.node s (leafNode j))
    (fun x => (Equiv.mulLeft (testPerm (testVal h D r x s j)) : Perm (Perm (Fin (r s)))))
    fun x v => by
      simp only [testVal]
      rw [Function.update_of_ne (by simp)]

/-- The composition gate as a permutation of basis states. -/
def mulEquiv (s : S) (k : Fin (2 ^ h s - 1)) : Perm (SwapBasis h D r) :=
  regActEquiv (V := swapVal D r) (.node s (innerNode k))
    (fun x => (Equiv.mulLeft (nodeVal h D r x s (childHi k) * nodeVal h D r x s (childLo k)) :
      Perm (Perm (Fin (r s))))) fun x v => by
      simp only [nodeVal]
      rw [Function.update_of_ne (by simpa using childHi_ne_innerNode k),
        Function.update_of_ne (by simpa using childLo_ne_innerNode k)]

/-- The controlled permutation of the data register by the root. -/
def applyEquiv (act : ∀ s, Perm (Fin (r s)) →* Perm D) (s : S) : Perm (SwapBasis h D r) :=
  regActEquiv (V := swapVal D r) .data
    (fun x => (act s (nodeVal h D r x s (rootNode (h s))) : Perm D))
    fun x v => by
      simp only [nodeVal]
      rw [Function.update_of_ne (by simp)]

/-- The estimate `k̂(tests)` of stage `s`. -/
noncomputable def stageEstimate (s : S) (x : SwapBasis h D r) : SwapLabel (r s) :=
  swapLabelEstimate (r s) (2 ^ h s) fun j => testVal h D r x s j

/-- The estimate gate as a permutation of basis states. -/
noncomputable def estEquiv (s : S) : Perm (SwapBasis h D r) :=
  regActEquiv (V := swapVal D r) (.label s)
    (fun x => (swap (swapLabelZero (r s)) (stageEstimate h D r s x) : Perm (SwapLabel (r s))))
    fun x v => by
      have : (fun j => testVal h D r (Function.update x (.label s) v) s j) =
          fun j => testVal h D r x s j := by
        funext j
        simp only [testVal]
        rw [Function.update_of_ne (by simp)]
      unfold stageEstimate
      rw [this]

/-- The pair-state preparations and the phase: the parameters of the gate set. -/
structure SwapGateParams where
  /-- The data permutations of the stages. -/
  act : ∀ s, Perm (Fin (r s)) →* Perm D
  /-- The pair-state preparation unitaries. -/
  prep : ∀ s, Matrix (Fin (r s) × Fin (r s)) (Fin (r s) × Fin (r s)) ℂ
  /-- The phase of the labels. -/
  phase : (∀ s, SwapLabel (r s)) → ℂ

variable {h D r}

/-- **The operators of the gates.** -/
noncomputable def swapGateOp (P : SwapGateParams D r) :
    SwapGate S h → Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ
  | .hp s j => singleRegOp (V := swapVal D r) (.test s j) (boolHadamard ⊗ₖ P.prep s)
  | .hh s j => singleRegOp (V := swapVal D r) (.test s j) (boolHadamard ⊗ₖ 1)
  | .leaf s j => regBasisPerm (leafEquiv h D r s j)
  | .mul s k => regBasisPerm (mulEquiv h D r s k)
  | .apply s => regBasisPerm (applyEquiv h D r P.act s)
  | .est s => regBasisPerm (estEquiv h D r s)
  | .phase => diagonal fun x => P.phase fun s => labelVal h D r x s

omit [Fintype D] [DecidableEq D] in
theorem isRegLocalPerm_leafEquiv (s : S) (j : Fin (2 ^ h s)) :
    IsRegLocalPerm (swapGateSupp (.leaf s j)) (leafEquiv h D r s j) := by
  refine isRegLocalPerm_regActEquiv (R := {SwapReg.test s j}) _ _ _ fun x x' hx => ?_
  simp only [testVal]
  rw [hx _ (by simp)]

omit [Fintype D] [DecidableEq D] in
theorem isRegLocalPerm_mulEquiv (s : S) (k : Fin (2 ^ h s - 1)) :
    IsRegLocalPerm (swapGateSupp (.mul s k)) (mulEquiv h D r s k) := by
  refine isRegLocalPerm_regActEquiv
    (R := {SwapReg.node s (childLo k), SwapReg.node s (childHi k)}) _ _ _
    fun x x' hx => ?_
  simp only [nodeVal]
  rw [hx _ (by simp), hx _ (by simp)]

omit [Fintype D] [DecidableEq D] in
theorem isRegLocalPerm_applyEquiv (act : ∀ s, Perm (Fin (r s)) →* Perm D) (s : S) :
    IsRegLocalPerm (swapGateSupp (.apply s)) (applyEquiv h D r act s) := by
  refine isRegLocalPerm_regActEquiv (R := {SwapReg.node s (rootNode (h s))}) _ _ _ fun x x' hx => ?_
  simp only [nodeVal]
  rw [hx _ (by simp)]

omit [Fintype D] [DecidableEq D] in
theorem isRegLocalPerm_estEquiv (s : S) :
    IsRegLocalPerm (swapGateSupp (.est s)) (estEquiv h D r s) := by
  refine isRegLocalPerm_regActEquiv _ _ _ fun x x' hx => ?_
  have : (fun j => testVal h D r x s j) = fun j => testVal h D r x' s j := by
    funext j
    exact hx _ (by simp)
  unfold stageEstimate
  rw [this]

omit [Fintype D] in
/-- **Every gate is local on its declared registers.** -/
theorem isRegLocal_swapGateOp (P : SwapGateParams D r) (g : SwapGate S h) :
    IsRegLocal (swapGateSupp g) (swapGateOp P g) := by
  cases g with
  | hp s j => exact isRegLocal_singleRegOp _ _
  | hh s j => exact isRegLocal_singleRegOp _ _
  | leaf s j => exact (isRegLocalPerm_leafEquiv s j).isRegLocal
  | mul s k => exact (isRegLocalPerm_mulEquiv s k).isRegLocal
  | apply s => exact (isRegLocalPerm_applyEquiv P.act s).isRegLocal
  | est s => exact (isRegLocalPerm_estEquiv s).isRegLocal
  | phase =>
    refine isRegLocal_diagonal fun x x' hx => ?_
    have : (fun s => labelVal h D r x s) = fun s => labelVal h D r x' s := by
      funext s
      exact hx _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    exact congrArg P.phase this

/-- **Gates on disjoint registers commute.** -/
theorem commute_swapGateOp (P : SwapGateParams D r) {g g' : SwapGate S h}
    (hgg : Disjoint (swapGateSupp g) (swapGateSupp g')) :
    Commute (swapGateOp P g) (swapGateOp P g') :=
  (isRegLocal_swapGateOp P g).commute (isRegLocal_swapGateOp P g') hgg

/-- The hypotheses on the parameters: unitary preparations and a unimodular phase. -/
structure SwapGateParams.IsUnitary (P : SwapGateParams D r) : Prop where
  prep : ∀ s, (P.prep s)ᴴ * P.prep s = 1
  phase : ∀ l, star (P.phase l) * P.phase l = 1

/-- **Every gate is unitary.** -/
theorem swapGateOp_unitary {P : SwapGateParams D r} (hP : P.IsUnitary) (g : SwapGate S h) :
    (swapGateOp P g)ᴴ * swapGateOp P g = 1 := by
  cases g with
  | hp s j =>
    exact singleRegOp_unitary _ (kronecker_unitary boolHadamard_unitary (hP.prep s))
  | hh s j =>
    exact singleRegOp_unitary _ (kronecker_unitary boolHadamard_unitary
      (by rw [conjTranspose_one, Matrix.one_mul]))
  | leaf s j => exact regBasisPerm_unitary _
  | mul s k => exact regBasisPerm_unitary _
  | apply s => exact regBasisPerm_unitary _
  | est s => exact regBasisPerm_unitary _
  | phase =>
    simp only [swapGateOp]
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    exact hP.phase _

end Gates

/-! ### The stage circuit -/

section Circuit

/-- A layer with one gate on each test of stage `s`. -/
def testLayer (s : S) (g : Fin (2 ^ h s) → SwapGate S h) : List (SwapGate S h × Bool) :=
  (List.finRange (2 ^ h s)).map fun j => (g j, false)

theorem two_mul_two_pow_sub_le {H t : ℕ} (ht : t < H) : 2 * 2 ^ (H - (t + 1)) ≤ 2 ^ H := by
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The composition layer computing the nodes of height `t + 1` (empty for `t ≥ h s`). -/
def mulLayer (s : S) (t : ℕ) : List (SwapGate S h × Bool) :=
  if ht : t < h s then
    (List.finRange (2 ^ (h s - (t + 1)))).map fun i : Fin (2 ^ (h s - (t + 1))) =>
      (.mul s ⟨2 ^ (h s - (t + 1)) - 1 + i.val, by
        have := two_mul_two_pow_sub_le ht; have := i.isLt; omega⟩, false)
  else []

/-- **The composition circuit**: the leaf layer, then heights `1, …, h`. -/
def computeCircuit (s : S) : List (List (SwapGate S h × Bool)) :=
  testLayer s (.leaf s) :: (List.range (h s)).map (mulLayer s)

/-- **The circuit of stage `s`**: tests prepared, controlled permutation by the composed word,
workspace uncomputed, tests rotated back, estimate written. -/
def swapStageCircuit (s : S) : List (List (SwapGate S h × Bool)) :=
  [testLayer s (.hp s)] ++ computeCircuit s ++ [[(.apply s, false)]] ++
    circuitInv (computeCircuit s) ++ [testLayer s (.hh s)] ++ [[(.est s, false)]]

omit [Fintype S] [DecidableEq S] in
theorem length_mulLayer (s : S) (t : ℕ) (ht : t < h s) :
    (mulLayer (h := h) s t).length = 2 ^ (h s - (t + 1)) := by
  simp [mulLayer, ht]

theorem sum_range_two_pow_sub (H : ℕ) : ∑ t ∈ Finset.range H, 2 ^ (H - (t + 1)) = 2 ^ H - 1 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ t ∈ Finset.range H, 2 ^ (H + 1 - (t + 1 + 1)) = 2 ^ (H - (t + 1)) :=
      fun t _ => by congr 1; omega
    rw [Finset.sum_congr rfl e, ih, show H + 1 - (0 + 1) = H by omega, pow_succ]
    have := Nat.one_le_two_pow (n := H)
    omega

omit [Fintype S] [DecidableEq S] in
theorem circuitSize_computeCircuit (s : S) :
    circuitSize (computeCircuit (h := h) s) = 2 ^ h s + (2 ^ h s - 1) := by
  simp only [computeCircuit, circuitSize, List.map_cons, List.sum_cons, testLayer,
    List.length_map, List.length_finRange, List.map_map]
  congr 1
  rw [← sum_range_two_pow_sub, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  · refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Function.comp_apply]
    exact length_mulLayer s t (Finset.mem_range.1 ht)

omit [Fintype S] [DecidableEq S] in
/-- **Depth of a stage**: `2h + 6`. -/
theorem circuitDepth_swapStageCircuit (s : S) :
    circuitDepth (swapStageCircuit (h := h) s) = 2 * h s + 6 := by
  simp only [swapStageCircuit, circuitDepth_append, circuitDepth_circuitInv,
    circuitDepth_singleton]
  simp only [circuitDepth, computeCircuit, List.length_cons, List.length_map, List.length_range]
  ring

omit [Fintype S] [DecidableEq S] in
/-- **Size of a stage**: `6L` with `L = 2^h` tests. -/
theorem circuitSize_swapStageCircuit (s : S) :
    circuitSize (swapStageCircuit (h := h) s) = 6 * 2 ^ h s := by
  simp only [swapStageCircuit, circuitSize_append, circuitSize_circuitInv,
    circuitSize_computeCircuit, circuitSize_singleton, testLayer, List.length_map,
    List.length_finRange, List.length_singleton]
  have := Nat.one_le_two_pow (n := h s)
  omega

end Circuit

/-! ### Semantics: the layers -/

section Semantics

variable (P : SwapGateParams D r)

/-- The operators of the daggered gates. -/
noncomputable abbrev swapOp : SwapGate S h × Bool → Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ :=
  daggerOp (swapGateOp P)

/-- **The operator of stage `s`.** -/
noncomputable def swapStageOp (s : S) : Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ :=
  circuitOp (swapOp P) (swapStageCircuit s)

variable (h) in
/-- The test registers of stage `s`. -/
def testSet (s : S) : Finset (SwapReg S h) := univ.image (.test s)

/-- The same operator on every test register. -/
def testU (M : ∀ s, Matrix (Bool × (Fin (r s) × Fin (r s))) (Bool × (Fin (r s) × Fin (r s))) ℂ) :
    ∀ q : SwapReg S h, Matrix (swapVal D r q) (swapVal D r q) ℂ
  | .test s _ => M s
  | _ => 1

theorem layerOp_testLayer {M : ∀ s, Matrix (Bool × (Fin (r s) × Fin (r s)))
      (Bool × (Fin (r s) × Fin (r s))) ℂ} (s : S) (g : Fin (2 ^ h s) → SwapGate S h)
    (hg : ∀ j, swapGateOp P (g j) = singleRegOp (V := swapVal D r) (.test s j) (M s)) :
    layerOp (swapOp P) (testLayer s g) = regTensorOp (testSet h s) (testU (D := D) M) := by
  have hnd : ((List.finRange (2 ^ h s)).map (SwapReg.test (h := h) s)).Nodup :=
    (List.nodup_finRange _).map (SwapReg.test_injective s)
  have := list_prod_singleRegOp (testU (D := D) M) hnd
  rw [List.map_map] at this
  have e : ((List.finRange (2 ^ h s)).map (SwapReg.test (h := h) s)).toFinset = testSet h s := by
    ext q; simp [testSet]
  rw [e] at this
  rw [← this, layerOp, testLayer, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, swapOp, daggerOp, Bool.false_eq_true, ite_false]
  exact hg j

omit [Fintype D] in
theorem regTensorOp_testSet_apply (M : ∀ s, Matrix (Bool × (Fin (r s) × Fin (r s)))
      (Bool × (Fin (r s) × Fin (r s))) ℂ) (s : S) (y z : SwapBasis h D r) :
    regTensorOp (testSet h s) (testU (D := D) M) y z =
      if RegAgreeOff (testSet h s) y z then
        ∏ j, M s (testVal h D r y s j) (testVal h D r z s j) else 0 := by
  simp only [regTensorOp, of_apply]
  congr 1
  rw [testSet, Finset.prod_image fun j _ k _ e => SwapReg.test_injective s e]
  rfl

variable (h D r) in
/-- **The test registers of stage `s` overwritten by a record `w`.** -/
def setTests (s : S) (y : SwapBasis h D r) (w : Fin (2 ^ h s) → Bool × (Fin (r s) × Fin (r s))) :
    SwapBasis h D r := fun i =>
  match i with
  | .test s' j => if hs : s' = s then by subst hs; exact w j else y (.test s' j)
  | .data => y .data
  | .node s' k => y (.node s' k)
  | .label s' => y (.label s')

omit [Fintype S] [Fintype D] [DecidableEq D] in
@[simp] theorem testVal_setTests (s : S) (y : SwapBasis h D r) (w) (j : Fin (2 ^ h s)) :
    testVal h D r (setTests h D r s y w) s j = w j := by
  simp [testVal, setTests]

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem setTests_of_not_mem (s : S) (y : SwapBasis h D r) (w) {i : SwapReg S h}
    (hi : i ∉ testSet h s) : setTests h D r s y w i = y i := by
  cases i with
  | test s' j =>
    have : s' ≠ s := fun e => hi (by subst e; simp [testSet])
    simp [setTests, this]
  | data => rfl
  | node s' k => rfl
  | label s' => rfl

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem regAgreeOff_setTests (s : S) (y : SwapBasis h D r) (w) :
    RegAgreeOff (testSet h s) y (setTests h D r s y w) := fun _ hi =>
  (setTests_of_not_mem s y w hi).symm

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem setTests_testVal {s : S} {y z : SwapBasis h D r} (hz : RegAgreeOff (testSet h s) y z) :
    setTests h D r s y (fun j => testVal h D r z s j) = z := by
  funext i
  by_cases hi : i ∈ testSet h s
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
    exact testVal_setTests s y _ j
  · rw [setTests_of_not_mem s y _ hi]
    exact hz i hi

/-- **Sums over the basis states that differ from `y` only in the tests of stage `s`.** -/
theorem sum_regAgreeOff_testSet (s : S) (y : SwapBasis h D r) (F : SwapBasis h D r → ℂ) :
    ∑ z, (if RegAgreeOff (testSet h s) y z then F z else 0) =
      ∑ w : Fin (2 ^ h s) → Bool × (Fin (r s) × Fin (r s)), F (setTests h D r s y w) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun z _ => fun j => testVal h D r z s j)
    (fun w _ => setTests h D r s y w) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact regAgreeOff_setTests s y w
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact setTests_testVal hz
  · intro w _
    funext j
    exact testVal_setTests s y w j
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [setTests_testVal hz]

end Semantics

/-! ### Semantics: the composition tree -/

section Compute

variable (h D r)

/-- The permutations of basis states of the classical gates (the identity for the others). -/
noncomputable def swapGatePerm (act : ∀ s, Perm (Fin (r s)) →* Perm D) :
    SwapGate S h → Perm (SwapBasis h D r)
  | .leaf s j => leafEquiv h D r s j
  | .mul s k => mulEquiv h D r s k
  | .apply s => applyEquiv h D r act s
  | .est s => estEquiv h D r s
  | _ => 1

/-- The same with the dagger flag. -/
noncomputable def swapFlagPerm (act : ∀ s, Perm (Fin (r s)) →* Perm D) (p : SwapGate S h × Bool) :
    Perm (SwapBasis h D r) :=
  if p.2 then (swapGatePerm h D r act p.1)⁻¹ else swapGatePerm h D r act p.1

/-- **The composition permutation** of stage `s`. -/
noncomputable def computePerm (act : ∀ s, Perm (Fin (r s)) →* Perm D) (s : S) :
    Perm (SwapBasis h D r) :=
  circuitPermOf (swapFlagPerm h D r act) (computeCircuit s)

variable {h D r}

omit [Fintype S] [DecidableEq S] in
theorem mem_computeCircuit {s : S} {l : List (SwapGate S h × Bool)} (hl : l ∈ computeCircuit s)
    {p : SwapGate S h × Bool} (hp : p ∈ l) :
    (∃ j, p = (.leaf s j, false)) ∨ (∃ k, p = (.mul s k, false)) := by
  simp only [computeCircuit, List.mem_cons, List.mem_map, List.mem_range] at hl
  rcases hl with rfl | ⟨t, ht, rfl⟩
  · simp only [testLayer, List.mem_map] at hp
    obtain ⟨j, _, rfl⟩ := hp
    exact Or.inl ⟨j, rfl⟩
  · simp only [mulLayer, ht, dite_true, List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact Or.inr ⟨_, rfl⟩

theorem circuitOp_computeCircuit (P : SwapGateParams D r) (s : S) :
    circuitOp (swapOp P) (computeCircuit s) = regBasisPerm (computePerm h D r P.act s) := by
  refine circuitOp_eq_regBasisPerm _ _ _ fun l hl p hp => ?_
  rcases mem_computeCircuit hl hp with ⟨j, rfl⟩ | ⟨k, rfl⟩ <;> rfl

variable (h) in
/-- The tree registers of stage `s`. -/
def nodeSet (s : S) : Finset (SwapReg S h) := univ.image (.node s)

omit [Fintype D] [DecidableEq D] in
theorem isRegLocalPerm_computePerm (act : ∀ s, Perm (Fin (r s)) →* Perm D) (s : S) :
    IsRegLocalPerm (testSet h s ∪ nodeSet h s) (computePerm h D r act s) := by
  refine isRegLocalPerm_circuitPermOf _ fun l hl p hp => ?_
  rcases mem_computeCircuit hl hp with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · refine (isRegLocalPerm_leafEquiv s j).mono ?_
    intro q hq
    simp only [swapGateSupp, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [testSet, nodeSet]
  · refine (isRegLocalPerm_mulEquiv s k).mono ?_
    intro q hq
    simp only [swapGateSupp, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [nodeSet]

/-- The word of permutations `(aⱼ bⱼ)^{zⱼ}` read from the tests. -/
def testWord (x : SwapBasis h D r) (s : S) : ℕ → Perm (Fin (r s)) :=
  finExt fun j => testPerm (testVal h D r x s j)

theorem pow_sub_eq_two_mul {H n : ℕ} (hn : n < H) : 2 ^ (H - n) = 2 * 2 ^ (H - (n + 1)) := by
  rw [← pow_succ']; congr 1; omega

/-- **The tree invariant** after the heights `1, …, n`: nodes of height `t ≤ n` hold the
descending product of their block of leaves, higher nodes the identity, and no other register
changed. -/
def TreeInv (s : S) (σ : ℕ → Perm (Fin (r s))) (z y : SwapBasis h D r) (n : ℕ) : Prop :=
  (∀ k : Fin (2 ^ (h s + 1) - 1), ∀ t ≤ n, 2 ^ (h s - t) ≤ k.val + 1 →
      k.val + 1 < 2 * 2 ^ (h s - t) →
      nodeVal h D r y s k = descProd σ ((k.val + 1 - 2 ^ (h s - t)) * 2 ^ t) (2 ^ t)) ∧
    (∀ k : Fin (2 ^ (h s + 1) - 1), k.val + 1 < 2 ^ (h s - n) → nodeVal h D r y s k = 1) ∧
    (∀ i, (∀ k, i ≠ .node s k) → y i = z i)

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem treeInv_mulLayer (act : ∀ s, Perm (Fin (r s)) →* Perm D) {s : S}
    {σ : ℕ → Perm (Fin (r s))} {z y : SwapBasis h D r} {n : ℕ} (hn : n < h s)
    (hy : TreeInv s σ z y n) :
    TreeInv s σ z (((mulLayer s n).map (swapFlagPerm h D r act)).prod y) (n + 1) := by
  have h2a : 2 ^ (h s - n) = 2 * 2 ^ (h s - (n + 1)) := pow_sub_eq_two_mul hn
  have ha1 : 1 ≤ 2 ^ (h s - (n + 1)) := Nat.one_le_two_pow
  have haH := two_mul_two_pow_sub_le hn
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  have hk : ∀ i : Fin (2 ^ (h s - (n + 1))), 2 ^ (h s - (n + 1)) - 1 + i.val < 2 ^ h s - 1 :=
    fun i => by have := i.isLt; omega
  have hk' : ∀ i : Fin (2 ^ (h s - (n + 1))),
      2 ^ (h s - (n + 1)) - 1 + i.val < 2 ^ (h s + 1) - 1 := fun i => by
    have := hk i; rw [two_pow_succ_sub_one]; omega
  let K : Fin (2 ^ (h s - (n + 1))) → Fin (2 ^ h s - 1) := fun i =>
    ⟨2 ^ (h s - (n + 1)) - 1 + i.val, hk i⟩
  let q : Fin (2 ^ (h s - (n + 1))) → SwapReg S h := fun i => .node s (innerNode (K i))
  have hqv : ∀ i k, q i = .node s k ↔ 2 ^ (h s - (n + 1)) - 1 + i.val = k.val := by
    intro i k
    constructor
    · intro e
      have e2 := congrArg Fin.val (SwapReg.node_injective s e)
      simpa [innerNode, K] using e2
    · intro e
      exact congrArg (SwapReg.node s) (Fin.ext (by simpa [innerNode, K] using e))
  have hlist : (mulLayer s n).map (swapFlagPerm h D r act) =
      (List.finRange (2 ^ (h s - (n + 1)))).map fun i => mulEquiv h D r s (K i) := by
    simp only [mulLayer, hn, dite_true, List.map_map]
    rfl
  let val : ∀ i, SwapBasis h D r → swapVal D r (q i) := fun i x =>
    (nodeVal h D r x s (childHi (K i)) * nodeVal h D r x s (childLo (K i)) *
      nodeVal h D r x s (innerNode (K i)) : Perm (Fin (r s)))
  have hnd : ((List.finRange (2 ^ (h s - (n + 1)))).map q).Nodup := by
    refine (List.nodup_finRange _).map fun i i' e => ?_
    have := (hqv i _).1 e
    simp only [innerNode, K] at this
    exact Fin.ext (by omega)
  obtain ⟨hu1, hu2⟩ := list_prod_apply_of_updates (fun i => mulEquiv h D r s (K i)) q val
    (List.finRange _) hnd (fun i _ x => rfl) (fun i _ x x' hxx => by
      simp only [val, nodeVal]
      have hc : ∀ c : Fin (2 ^ (h s + 1) - 1), (c.val = 2 * (K i).val + 1 ∨
          c.val = 2 * (K i).val + 2 ∨ c.val = (K i).val) →
          x (.node s c) = x' (.node s c) := by
        intro c hc
        refine hxx _ fun g' _ => ?_
        by_cases hg : g' = i
        · exact Or.inr hg
        · left
          intro e
          have e2 := (hqv g' c).1 e.symm
          have : g'.val ≠ i.val := fun e' => hg (Fin.ext e')
          have := g'.isLt; have := i.isLt
          simp only [K] at hc
          omega
      rw [hc (childHi (K i)) (Or.inr (Or.inl rfl)), hc (childLo (K i)) (Or.inl rfl),
        hc (innerNode (K i)) (Or.inr (Or.inr rfl))]) y
  rw [hlist]
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hmem : ∀ k : Fin (2 ^ (h s + 1) - 1),
      (SwapReg.node s k ∈ (List.finRange (2 ^ (h s - (n + 1)))).map q) ↔
      (2 ^ (h s - (n + 1)) ≤ k.val + 1 ∧ k.val + 1 < 2 * 2 ^ (h s - (n + 1))) := by
    intro k
    rw [List.mem_map]
    constructor
    · rintro ⟨i, -, e⟩
      have := (hqv i k).1 e
      have := i.isLt
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k.val + 1 - 2 ^ (h s - (n + 1)), by omega⟩, List.mem_finRange _,
        (hqv _ k).2 (by simp only; omega)⟩
  refine ⟨fun k t ht hk1 hk2 => ?_, fun k hk1 => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_or_ge t (n + 1) with htn | htn
    · have hnot : SwapReg.node s k ∉ (List.finRange (2 ^ (h s - (n + 1)))).map q := by
        rw [hmem]
        have : 2 ^ (h s - n) ≤ 2 ^ (h s - t) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have := hu2 _ hnot
      simp only [nodeVal] at this ⊢
      rw [this]
      exact hy1 k t (by omega) hk1 hk2
    · have htn' : t = n + 1 := le_antisymm ht htn
      subst htn'
      have hi : k.val + 1 - 2 ^ (h s - (n + 1)) < 2 ^ (h s - (n + 1)) := by omega
      let i : Fin (2 ^ (h s - (n + 1))) := ⟨k.val + 1 - 2 ^ (h s - (n + 1)), hi⟩
      have hki : q i = .node s k := (hqv i k).2 (by simp only [i]; omega)
      have eK : innerNode (K i) = k := Fin.ext (by simp only [innerNode, K, i]; omega)
      have this' : nodeVal h D r ((List.map (fun i => mulEquiv h D r s (K i))
          (List.finRange (2 ^ (h s - (n + 1))))).prod y) s (innerNode (K i)) =
          nodeVal h D r y s (childHi (K i)) * nodeVal h D r y s (childLo (K i)) *
            nodeVal h D r y s (innerNode (K i)) := hu1 i (List.mem_finRange i)
      rw [eK] at this'
      rw [this']
      have eHi : (childHi (K i)).val + 1 =
          2 * 2 ^ (h s - (n + 1)) + 2 * (k.val + 1 - 2 ^ (h s - (n + 1))) + 1 := by
        simp only [childHi, K, i]; omega
      have eLo : (childLo (K i)).val + 1 =
          2 * 2 ^ (h s - (n + 1)) + 2 * (k.val + 1 - 2 ^ (h s - (n + 1))) := by
        simp only [childLo, K, i]; omega
      have hkK := hk i
      rw [hy2 k (by omega), mul_one,
        hy1 (childHi (K i)) n le_rfl (by omega) (by omega),
        hy1 (childLo (K i)) n le_rfl (by omega) (by omega), eHi, eLo, h2a]
      set m := k.val + 1 - 2 ^ (h s - (n + 1))
      set A := 2 ^ (h s - (n + 1))
      rw [show (2 * A + 2 * m + 1 - 2 * A) * 2 ^ n = 2 * m * 2 ^ n + 2 ^ n by
            rw [show 2 * A + 2 * m + 1 - 2 * A = 2 * m + 1 by omega]; ring,
        show (2 * A + 2 * m - 2 * A) * 2 ^ n = 2 * m * 2 ^ n by
            rw [show 2 * A + 2 * m - 2 * A = 2 * m by omega],
        ← descProd_add, hpow, two_mul (2 ^ n)]
      congr 1
      ring
  · have hnot : SwapReg.node s k ∉ (List.finRange (2 ^ (h s - (n + 1)))).map q := by
      rw [hmem]; omega
    have := hu2 _ hnot
    simp only [nodeVal] at this ⊢
    rw [this]
    exact hy2 k (by omega)
  · have hnot : i ∉ (List.finRange (2 ^ (h s - (n + 1)))).map q := by
      simp only [List.mem_map, not_exists, not_and]
      intro j _ e
      exact hi _ e.symm
    rw [hu2 i hnot]
    exact hy3 i hi

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem treeInv_leafLayer (act : ∀ s, Perm (Fin (r s)) →* Perm D) {s : S} {z : SwapBasis h D r}
    (hz : ∀ k, nodeVal h D r z s k = 1) :
    TreeInv s (testWord z s) z (((testLayer s (.leaf s)).map (swapFlagPerm h D r act)).prod z)
      0 := by
  have hL := one_le_two_pow (h s)
  have hT := two_pow_succ_sub_one (h s)
  let q : Fin (2 ^ h s) → SwapReg S h := fun j => .node s (leafNode j)
  have hqv : ∀ j k, q j = .node s k ↔ 2 ^ h s - 1 + j.val = k.val := by
    intro j k
    constructor
    · intro e
      have e2 := congrArg Fin.val (SwapReg.node_injective s e)
      simpa [leafNode] using e2
    · intro e
      exact congrArg (SwapReg.node s) (Fin.ext (by simpa [leafNode] using e))
  let val : ∀ j, SwapBasis h D r → swapVal D r (q j) := fun j x =>
    (testPerm (testVal h D r x s j) * nodeVal h D r x s (leafNode j) : Perm (Fin (r s)))
  have hlist : (testLayer s (.leaf s)).map (swapFlagPerm h D r act) =
      (List.finRange (2 ^ h s)).map fun j => leafEquiv h D r s j := by
    simp only [testLayer, List.map_map]
    rfl
  have hnd : ((List.finRange (2 ^ h s)).map q).Nodup := by
    refine (List.nodup_finRange _).map fun j j' e => ?_
    have := (hqv j _).1 e
    simp only [leafNode] at this
    exact Fin.ext (by omega)
  obtain ⟨hu1, hu2⟩ := list_prod_apply_of_updates (fun j => leafEquiv h D r s j) q val
    (List.finRange (2 ^ h s)) hnd (fun j _ x => rfl) (fun j _ x x' hxx => by
      simp only [val, testVal, nodeVal]
      rw [hxx (.test s j) fun g' _ => Or.inl (by simp [q]),
        hxx (.node s (leafNode j)) fun g' _ => by
          by_cases hg : g' = j
          · exact Or.inr hg
          · left
            intro e
            have e2 := (hqv g' _).1 e.symm
            simp only [leafNode] at e2
            exact hg (Fin.ext (by omega))]) z
  rw [hlist]
  have hmem : ∀ k : Fin (2 ^ (h s + 1) - 1), (SwapReg.node s k ∈ (List.finRange _).map q) ↔
      2 ^ h s ≤ k.val + 1 := by
    intro k
    rw [List.mem_map]
    have := k.isLt
    constructor
    · rintro ⟨j, -, e⟩; have := (hqv j k).1 e; omega
    · intro hk
      exact ⟨⟨k.val + 1 - 2 ^ h s, by omega⟩, List.mem_finRange _,
        (hqv _ k).2 (by simp only; omega)⟩
  refine ⟨fun k t ht hk1 hk2 => ?_, fun k hk1 => ?_, fun i hi => ?_⟩
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [Nat.sub_zero, pow_zero, mul_one] at hk1 hk2 ⊢
    have hj : k.val + 1 - 2 ^ h s < 2 ^ h s := by omega
    let j : Fin (2 ^ h s) := ⟨k.val + 1 - 2 ^ h s, hj⟩
    have e1 : leafNode j = k := Fin.ext (by simp only [leafNode, j]; omega)
    have this' : nodeVal h D r ((List.map (fun j => leafEquiv h D r s j)
        (List.finRange (2 ^ h s))).prod z) s (leafNode j) =
        testPerm (testVal h D r z s j) * nodeVal h D r z s (leafNode j) :=
      hu1 j (List.mem_finRange j)
    rw [e1] at this'
    rw [this', hz k, mul_one, descProd_one]
    simp only [testWord, finExt, hj, dite_true]
    rfl
  · have hnot : SwapReg.node s k ∉ (List.finRange _).map q := by
      rw [hmem]; simpa using hk1
    have := hu2 _ hnot
    simp only [nodeVal] at this ⊢
    rw [this]
    exact hz k
  · have hnot : i ∉ (List.finRange _).map q := by
      simp only [List.mem_map, not_exists, not_and]
      intro j _ e
      exact hi _ e.symm
    exact hu2 i hnot

omit [Fintype S] [Fintype D] [DecidableEq D] in
theorem treeInv_heights (act : ∀ s, Perm (Fin (r s)) →* Perm D) {s : S}
    {σ : ℕ → Perm (Fin (r s))} {z y : SwapBasis h D r} (hy : TreeInv s σ z y 0) :
    ∀ n ≤ h s, TreeInv s σ z
      (circuitPermOf (swapFlagPerm h D r act) ((List.range n).map (mulLayer s)) y) n
  | 0, _ => by simpa [circuitPermOf] using hy
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, circuitPermOf_append, List.map_singleton,
      circuitPermOf_singleton, Equiv.Perm.mul_apply]
    exact treeInv_mulLayer act (by omega) (treeInv_heights act hy n (by omega))

omit [Fintype S] [Fintype D] [DecidableEq D] in
/-- **The root of the composition tree is the ordered product of the tests**:
`π(z, τ) = τ_{L-1}^{z_{L-1}} ⋯ τ_0^{z_0}`, on inputs with the tree registers at the identity. -/
theorem nodeVal_computePerm_root (act : ∀ s, Perm (Fin (r s)) →* Perm D) (s : S)
    {z : SwapBasis h D r} (hz : ∀ k, nodeVal h D r z s k = 1) :
    nodeVal h D r (computePerm h D r act s z) s (rootNode (h s)) =
      descProd (testWord z s) 0 (2 ^ h s) := by
  have h0 := treeInv_leafLayer act hz
  have hH := treeInv_heights act h0 (h s) le_rfl
  have hroot := hH.1 (rootNode (h s)) (h s) le_rfl (by simp [rootNode])
    (by simp [rootNode])
  simp only [rootNode, Nat.sub_self, pow_zero, Nat.zero_add, Nat.sub_self, zero_mul] at hroot
  rw [computePerm, computeCircuit, circuitPermOf, Equiv.Perm.mul_apply]
  exact hroot

end Compute

/-! ### Semantics: the stage -/

section Stage

variable (P : SwapGateParams D r)

/-- **The block** `F⁻¹ · apply · F`: compose the word, permute the data, uncompose. -/
noncomputable def blockPerm (s : S) : Perm (SwapBasis h D r) :=
  (computePerm h D r P.act s)⁻¹ * applyEquiv h D r P.act s * computePerm h D r P.act s

omit [Fintype S] in
theorem data_not_mem_testSet_union_nodeSet (s : S) :
    (SwapReg.data : SwapReg S h) ∉ testSet h s ∪ nodeSet h s := by
  simp [testSet, nodeSet]

omit [Fintype D] [DecidableEq D] in
/-- **The block changes only the data**, by the inverse root permutation. -/
theorem blockPerm_inv_apply (s : S) (z : SwapBasis h D r) :
    (blockPerm P s)⁻¹ z = setData h D r z
      ((P.act s (nodeVal h D r (computePerm h D r P.act s z) s (rootNode (h s))))⁻¹
        (dataVal h D r z)) := by
  have hF := isRegLocalPerm_computePerm (h := h) (D := D) P.act s
  have hd := data_not_mem_testSet_union_nodeSet (h := h) s
  rw [blockPerm, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply]
  have e1 : (applyEquiv h D r P.act s)⁻¹ (computePerm h D r P.act s z) =
      Function.update (computePerm h D r P.act s z) .data
        ((P.act s (nodeVal h D r (computePerm h D r P.act s z) s (rootNode (h s))))⁻¹
          (dataVal h D r (computePerm h D r P.act s z))) := rfl
  rw [e1]
  unfold setData
  refine (hF.inv.apply_update hd _ _).trans ?_
  congr 1
  · exact (computePerm h D r P.act s).symm_apply_apply z
  · simp only [dataVal]
    rw [hF.agreeOff z .data hd]

omit [Fintype D] [DecidableEq D] in
theorem regAgreeOn_blockPerm (N : Finset (SwapReg S h)) (hN : SwapReg.data ∉ N) (s : S)
    (z : SwapBasis h D r) : RegAgreeOn N (blockPerm P s z) z := by
  intro i hi
  have hne : i ≠ .data := fun e => hN (e ▸ hi)
  have := blockPerm_inv_apply P s (blockPerm P s z)
  rw [show (blockPerm P s)⁻¹ (blockPerm P s z) = z from (blockPerm P s).symm_apply_apply z]
    at this
  have h3 : ∀ v : D, setData h D r (blockPerm P s z) v i = blockPerm P s z i :=
    fun v => setData_of_ne h D r _ v hne
  exact ((congrFun this i).trans (h3 _)).symm

/-- The layer of `H ⊗ P` on the tests of stage `s`. -/
noncomputable def hpOp (s : S) : Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ :=
  regTensorOp (testSet h s) (testU (D := D) fun s => boolHadamard ⊗ₖ P.prep s)

/-- The layer of `H ⊗ 1` on the tests of stage `s`. -/
noncomputable def hhOp (s : S) : Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ :=
  regTensorOp (testSet h s)
    (testU (D := D) fun s => boolHadamard ⊗ₖ (1 : Matrix (Fin (r s) × Fin (r s)) _ ℂ))

/-- **The stage operator**: `Est · (H ⊗ 1)^{⊗L} · Block · (H ⊗ P)^{⊗L}`. -/
theorem swapStageOp_eq (s : S) :
    swapStageOp P s = regBasisPerm (estEquiv h D r s) * hhOp s * regBasisPerm (blockPerm P s) *
      hpOp P s := by
  have hhp : layerOp (swapOp P) (testLayer s (.hp s)) = hpOp P s :=
    layerOp_testLayer (h := h) P s _ fun _ => rfl
  have hhh : layerOp (swapOp P) (testLayer s (.hh s)) = hhOp s :=
    layerOp_testLayer (h := h) P s _ fun _ => rfl
  have happ : layerOp (swapOp P) [(SwapGate.apply s, false)] =
      regBasisPerm (applyEquiv h D r P.act s) := by
    simp [layerOp, swapOp, daggerOp, swapGateOp]
  have hest : layerOp (swapOp P) [(SwapGate.est s, false)] = regBasisPerm (estEquiv h D r s) := by
    simp [layerOp, swapOp, daggerOp, swapGateOp]
  simp only [swapStageOp, swapStageCircuit, circuitOp_append, circuitOp_singleton,
    circuitOp_circuitInv, circuitOp_computeCircuit, conjTranspose_regBasisPerm, hhp, hhh, happ,
    hest, blockPerm]
  rw [← regBasisPerm_mul, ← regBasisPerm_mul]
  simp only [Matrix.mul_assoc]

/-- The amplitudes of the uniform state on ordered pairs `a ≠ b`, with the normalization of
`swapTestKraus`. -/
noncomputable def pairAmp (n : ℕ) (τ : Fin n × Fin n) : ℂ :=
  if τ.1 ≠ τ.2 then (((√((n * (n - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) else 0

theorem boolHadamard_apply (a b : Bool) :
    boolHadamard a b = (if a && b then -1 else 1) * ((√2 : ℝ) : ℂ)⁻¹ := rfl

/-- **One coherent SWAP test**: `H` on the test bit, controlled transposition, `H`, with the
pair state prepared, has the Kraus operators `swapTestKraus`. -/
theorem swapTestKraus_eq_sum {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Perm (Fin n) →* Matrix m m ℂ) {Pr : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {p₀ : Fin n × Fin n} (hP : ∀ τ, Pr τ p₀ = pairAmp n τ) (ω : Bool × (Fin n × Fin n)) :
    swapTestKraus ρ ω = ∑ v, ((boolHadamard ⊗ₖ (1 : Matrix (Fin n × Fin n) _ ℂ)) ω v *
      (boolHadamard ⊗ₖ Pr) v (true, p₀)) • ρ (testPerm v) := by
  rcases ω with ⟨b, τ⟩
  have hsum : ∀ a : Bool, ∑ τ' : Fin n × Fin n,
      ((boolHadamard ⊗ₖ (1 : Matrix (Fin n × Fin n) _ ℂ)) (b, τ) (a, τ') *
        (boolHadamard ⊗ₖ Pr) (a, τ') (true, p₀)) • ρ (testPerm (a, τ')) =
      (boolHadamard b a * (boolHadamard a true * pairAmp n τ)) • ρ (testPerm (a, τ)) := by
    intro a
    rw [Finset.sum_eq_single τ]
    · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, mul_one, hP]
    · intro τ' _ hne
      simp [kroneckerMap_apply, Ne.symm hne]
    · simp
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hsum, hsum]
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := inv_sqrt_two_mul_self
  simp only [swapTestKraus, swapTestProj, testPerm, pairAmp, boolHadamard_apply, ite_true,
    Bool.false_eq_true, ite_false, map_one]
  generalize ((√2 : ℝ) : ℂ)⁻¹ = t at h2 ⊢
  generalize (((√((n * (n - 1) : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = c
  by_cases hτ : τ.1 = τ.2
  · simp [hτ]
  · simp only [ne_eq, hτ, not_false_eq_true, ite_true]
    ext i j
    cases b
    · simp only [boolSign, Bool.false_eq_true, ite_false, Bool.and_true, Bool.and_false,
        ite_true, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast
      linear_combination (c * (ρ (swap τ.1 τ.2) i j - (1 : Matrix m m ℂ) i j)) * h2
    · simp only [boolSign, ite_true, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, ite_false, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast
      linear_combination (-(c * (ρ (swap τ.1 τ.2) i j + (1 : Matrix m m ℂ) i j))) * h2

end Stage

/-! ### The stage on initial ancillas -/

section StageApply

variable (P : SwapGateParams D r)

/-- **Stage-initial ancillas**: tests at `(true, p₀)`, tree at the identity, label `0`. -/
def IsStageInit (s : S) (p₀ : Fin (r s) × Fin (r s)) (x : SwapBasis h D r) : Prop :=
  (∀ j, testVal h D r x s j = (true, p₀)) ∧ (∀ k, nodeVal h D r x s k = 1) ∧
    labelVal h D r x s = swapLabelZero (r s)

variable (h) in
/-- The registers written by stage `s`: the data, the label and the tests. -/
def stageOutSet (s : S) : Finset (SwapReg S h) := insert .data (insert (.label s) (testSet h s))

variable (h) in
/-- **The Kraus operator of a record of stage `s`**, `K_w = A(w_{L-1}) ⋯ A(w_0)` with
`A = swapTestKraus` of the data representation. -/
noncomputable def stageKraus (s : S) (w : Fin (2 ^ h s) → Bool × (Fin (r s) × Fin (r s))) :
    Matrix D D ℂ :=
  krausProd (swapTestKraus (regBasisPermHom.comp (P.act s))) (2 ^ h s) w

omit [DecidableEq D] in
theorem krausProd_comp {n Ω Ω' : Type*} [Fintype n] [DecidableEq n] (A : Ω' → Matrix n n ℂ)
    (f : Ω → Ω') : ∀ (L : ℕ) (w : Fin L → Ω),
      krausProd (fun ω => A (f ω)) L w = krausProd A L fun j => f (w j)
  | 0, _ => rfl
  | L + 1, w => by
    rw [krausProd, krausProd, krausProd_comp A f L]
    rfl

/-- **The stage on initial ancillas is the coherent extraction with retained records**: the
output has the record `w` in the tests, the estimate `k̂(w)` in the label, the tree back at the
identity, and the data acted on by `K_w`. -/
theorem swapStageOp_apply_init {s : S} {p₀ : Fin (r s) × Fin (r s)}
    (hprep : ∀ τ, P.prep s τ p₀ = pairAmp (r s) τ) {x : SwapBasis h D r}
    (hx : IsStageInit s p₀ x) (y : SwapBasis h D r) :
    swapStageOp P s y x =
      if RegAgreeOff (stageOutSet h s) y x ∧ labelVal h D r y s = stageEstimate h D r s y then
        stageKraus h P s (fun j => testVal h D r y s j) (dataVal h D r y) (dataVal h D r x)
      else 0 := by
  obtain ⟨hxt, hxn, hxl⟩ := hx
  rw [swapStageOp_eq, Matrix.mul_assoc, Matrix.mul_assoc, regBasisPerm_mul_apply]
  set e := stageEstimate h D r s y with he
  have hy' : (estEquiv h D r s)⁻¹ y =
      Function.update y (.label s) (swap (swapLabelZero (r s)) e (labelVal h D r y s)) := rfl
  rw [hy']
  set y' := Function.update y (.label s) (swap (swapLabelZero (r s)) e (labelVal h D r y s))
    with hy'def
  have hyo : ∀ i, i ≠ .label s → y' i = y i := fun i hi => Function.update_of_ne hi _ _
  have hyt : ∀ j, testVal h D r y' s j = testVal h D r y s j := fun j => hyo _ (by simp)
  have hyd : dataVal h D r y' = dataVal h D r y := hyo _ (by simp)
  have hyl : labelVal h D r y' s = swap (swapLabelZero (r s)) e (labelVal h D r y s) :=
    Function.update_self _ _ _
  rw [Matrix.mul_apply]
  have hstep : ∀ z, (hhOp s : Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ) y' z *
      (regBasisPerm (blockPerm P s) * hpOp P s : Matrix (SwapBasis h D r) _ ℂ) z x =
      if RegAgreeOff (testSet h s) y' z then
        (∏ j, (boolHadamard ⊗ₖ (1 : Matrix (Fin (r s) × Fin (r s)) _ ℂ)) (testVal h D r y' s j)
          (testVal h D r z s j)) * hpOp P s ((blockPerm P s)⁻¹ z) x else 0 := by
    intro z
    rw [hhOp, regTensorOp_testSet_apply, regBasisPerm_mul_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun z _ => hstep z, sum_regAgreeOff_testSet]
  simp only [testVal_setTests, hyt]
  have hdset : ∀ w, dataVal h D r (setTests h D r s y' w) = dataVal h D r y := fun w => by
    rw [← hyd]; exact setTests_of_not_mem s y' w (by simp [testSet])
  have hblk : ∀ w, (blockPerm P s)⁻¹ (setTests h D r s y' w) =
      setData h D r (setTests h D r s y' w)
        ((P.act s (nodeVal h D r (computePerm h D r P.act s (setTests h D r s y' w)) s
          (rootNode (h s))))⁻¹ (dataVal h D r y)) := fun w => by
    rw [blockPerm_inv_apply, hdset]
  have hhp : ∀ w (v : D), hpOp P s (setData h D r (setTests h D r s y' w) v) x =
      if v = dataVal h D r x ∧ RegAgreeOff (insert .data (testSet h s)) y' x then
        ∏ j, (boolHadamard ⊗ₖ P.prep s) (w j) (true, p₀) else 0 := by
    intro w v
    have ht : ∀ j, testVal h D r (setData h D r (setTests h D r s y' w) v) s j = w j :=
      fun j => (setData_of_ne h D r _ v (by simp)).trans (testVal_setTests s y' w j)
    rw [hpOp, regTensorOp_testSet_apply]
    simp only [ht, hxt]
    have hiff : RegAgreeOff (testSet h s) (setData h D r (setTests h D r s y' w) v) x ↔
        (v = dataVal h D r x ∧ RegAgreeOff (insert .data (testSet h s)) y' x) := by
      constructor
      · intro hA
        refine ⟨?_, fun i hi => ?_⟩
        · have := hA .data (by simp [testSet])
          rwa [setData_data] at this
        · have hid : i ≠ .data := fun e => hi (e ▸ Finset.mem_insert_self _ _)
          have hiT : i ∉ testSet h s := fun h' => hi (Finset.mem_insert_of_mem h')
          have := hA i hiT
          rwa [setData_of_ne h D r _ v hid, setTests_of_not_mem s y' w hiT] at this
      · rintro ⟨hv, hA⟩ i hi
        by_cases hid : i = .data
        · subst hid; rw [setData_data]; exact hv
        · rw [setData_of_ne h D r _ v hid, setTests_of_not_mem s y' w hi]
          exact hA i (by simp [hid, hi])
    simp only [hiff]
  simp only [hblk, hhp]
  by_cases hc : RegAgreeOff (stageOutSet h s) y x ∧ labelVal h D r y s = e
  · have hagree : RegAgreeOff (insert .data (testSet h s)) y' x := by
      intro i hi
      by_cases hil : i = .label s
      · subst hil
        show labelVal h D r y' s = labelVal h D r x s
        rw [hyl, hc.2, swap_apply_right, hxl]
      · rw [hyo i hil]
        exact hc.1 i (by
          simp only [stageOutSet, Finset.mem_insert, not_or]
          simp only [Finset.mem_insert, not_or] at hi
          exact ⟨hi.1, hil, hi.2⟩)
    have hnodes : ∀ w k, nodeVal h D r (setTests h D r s y' w) s k = 1 := by
      intro w k
      simp only [nodeVal]
      rw [setTests_of_not_mem s y' w (by simp [testSet]), hyo _ (by simp)]
      rw [hc.1 _ (by simp [stageOutSet, testSet])]
      exact hxn k
    have hroot : ∀ w, nodeVal h D r (computePerm h D r P.act s (setTests h D r s y' w)) s
        (rootNode (h s)) = descProd (finExt fun j => testPerm (w j)) 0 (2 ^ h s) := by
      intro w
      rw [nodeVal_computePerm_root P.act s (hnodes w)]
      congr 1
      funext j
      simp only [testWord, finExt]
      split_ifs <;> simp
    simp only [hagree, and_true, hroot, hc, and_self, ite_true]
    rw [stageKraus, krausProd_eq_sum_smul (swapTestKraus_eq_sum _ hprep), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, krausProd_comp, krausProd_monoidHom,
      Finset.prod_mul_distrib]
    simp only [MonoidHom.comp_apply, regBasisPermHom_apply, regBasisPerm_apply,
      Equiv.Perm.inv_eq_iff_eq]
    split_ifs <;> ring
  · have hnot : ¬ RegAgreeOff (insert .data (testSet h s)) y' x := by
      intro hA
      apply hc
      by_cases h1 : RegAgreeOff (stageOutSet h s) y x
      · refine ⟨h1, ?_⟩
        have := hA (.label s) (by simp [testSet])
        change labelVal h D r y' s = labelVal h D r x s at this
        rw [hyl, hxl, swap_apply_eq_iff, swap_apply_left] at this
        exact this
      · exfalso
        apply h1
        intro i hi
        have hil : i ≠ .label s := fun e => hi (e ▸ by simp [stageOutSet])
        rw [← hyo i hil]
        exact hA i (by
          simp only [stageOutSet, Finset.mem_insert, not_or] at hi
          simp [hi.1, hi.2.2])
    simp only [hnot, and_false, ite_false, mul_zero, Finset.sum_const_zero, hc]

omit [Fintype S] in
theorem mem_stageOutSet {s : S} {i : SwapReg S h} :
    i ∈ stageOutSet h s ↔ i = .data ∨ i = .label s ∨ ∃ j, i = .test s j := by
  simp only [stageOutSet, testSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h1 | h1 | ⟨j, rfl⟩)
    exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr ⟨j, rfl⟩)]
  · rintro (h1 | h1 | ⟨j, rfl⟩)
    exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr ⟨j, rfl⟩)]

omit [Fintype S] in
theorem not_mem_stageOutSet_of_mem {s₁ s₂ : S} (hs : s₁ ≠ s₂) {i : SwapReg S h}
    (h1 : i ∈ stageOutSet h s₁) (hd : i ≠ .data) : i ∉ stageOutSet h s₂ := by
  rw [mem_stageOutSet] at h1 ⊢
  rintro (h2 | h2 | ⟨j', rfl⟩)
  · exact hd h2
  · rcases h1 with h1 | h1 | ⟨j, rfl⟩
    · exact hd h1
    · rw [h1] at h2; cases h2; exact hs rfl
    · cases h2
  · rcases h1 with h1 | h1 | ⟨j, h1⟩
    · cases h1
    · cases h1
    · cases h1; exact hs rfl

omit [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] in
theorem stageEstimate_congr {s : S} {y z : SwapBasis h D r}
    (hyz : ∀ j, testVal h D r y s j = testVal h D r z s j) :
    stageEstimate h D r s y = stageEstimate h D r s z := by
  unfold stageEstimate
  congr 1
  funext j
  exact hyz j

/-- **Two stages in sequence** (`s₁` first) on ancillas initial for both: the coherent
extraction for the joint record, with Kraus operators `K^{s₂}_{w₂} K^{s₁}_{w₁}`. -/
theorem swapStageOp_mul_apply_init {s₁ s₂ : S} (hs : s₁ ≠ s₂) {p₁ : Fin (r s₁) × Fin (r s₁)}
    {p₂ : Fin (r s₂) × Fin (r s₂)} (hp₁ : ∀ τ, P.prep s₁ τ p₁ = pairAmp (r s₁) τ)
    (hp₂ : ∀ τ, P.prep s₂ τ p₂ = pairAmp (r s₂) τ) {x : SwapBasis h D r}
    (hx₁ : IsStageInit s₁ p₁ x) (hx₂ : IsStageInit s₂ p₂ x) (y : SwapBasis h D r) :
    (swapStageOp P s₂ * swapStageOp P s₁ : Matrix (SwapBasis h D r) (SwapBasis h D r) ℂ) y x =
      if RegAgreeOff (stageOutSet h s₁ ∪ stageOutSet h s₂) y x ∧
          labelVal h D r y s₁ = stageEstimate h D r s₁ y ∧
          labelVal h D r y s₂ = stageEstimate h D r s₂ y then
        (stageKraus h P s₂ (fun j => testVal h D r y s₂ j) *
          stageKraus h P s₁ (fun j => testVal h D r y s₁ j)) (dataVal h D r y) (dataVal h D r x)
      else 0 := by
  set O₁ := stageOutSet h s₁
  set O₂ := stageOutSet h s₂
  have hdO₁ : (SwapReg.data : SwapReg S h) ∈ O₁ := by simp [O₁, stageOutSet]
  have hdO₂ : (SwapReg.data : SwapReg S h) ∈ O₂ := by simp [O₂, stageOutSet]
  -- intermediate states agreeing with `x` off `O₁` are initial for `s₂`
  have hinit : ∀ z, RegAgreeOff O₁ z x → IsStageInit s₂ p₂ z := by
    intro z hz
    obtain ⟨ht, hn, hl⟩ := hx₂
    refine ⟨fun j => ?_, fun k => ?_, ?_⟩
    · rw [← ht j]
      exact hz _ (not_mem_stageOutSet_of_mem hs.symm (by simp [stageOutSet, testSet])
        (by simp))
    · rw [← hn k]
      exact hz _ (by simp [O₁, stageOutSet, testSet])
    · rw [← hl]
      exact hz _ (not_mem_stageOutSet_of_mem hs.symm (by simp [stageOutSet]) (by simp))
  set z₀ := regMix O₂ x y
  have hterm : ∀ z, swapStageOp P s₂ y z * swapStageOp P s₁ z x =
      if RegAgreeOff {SwapReg.data} z₀ z then
        (if (RegAgreeOff O₁ z x ∧ labelVal h D r z s₁ = stageEstimate h D r s₁ z) ∧
            (RegAgreeOff O₂ y z ∧ labelVal h D r y s₂ = stageEstimate h D r s₂ y) then
          stageKraus h P s₂ (fun j => testVal h D r y s₂ j) (dataVal h D r y) (dataVal h D r z) *
          stageKraus h P s₁ (fun j => testVal h D r z s₁ j) (dataVal h D r z) (dataVal h D r x)
        else 0) else 0 := by
    intro z
    rw [swapStageOp_apply_init P hp₁ hx₁ z]
    by_cases hA₁ : RegAgreeOff O₁ z x ∧ labelVal h D r z s₁ = stageEstimate h D r s₁ z
    · rw [ite_eq_left hA₁, swapStageOp_apply_init P hp₂ (hinit z hA₁.1) y]
      by_cases hA₂ : RegAgreeOff O₂ y z ∧ labelVal h D r y s₂ = stageEstimate h D r s₂ y
      · have hz : RegAgreeOff {SwapReg.data} z₀ z := by
          intro i hi
          have hid : i ≠ .data := by simpa using hi
          by_cases hi2 : i ∈ O₂
          · simp only [z₀, regMix, hi2, ite_true]
            exact (hA₁.1 i (not_mem_stageOutSet_of_mem hs.symm hi2 hid)).symm
          · simp only [z₀, regMix, hi2, ite_false]
            exact hA₂.1 i hi2
        rw [ite_eq_left hA₂, ite_eq_left hz, ite_eq_left ⟨hA₁, hA₂⟩]
      · rw [ite_eq_right hA₂, zero_mul]
        split_ifs with h1 h2
        · exact absurd h2.2 hA₂
        · rfl
        · rfl
    · rw [ite_eq_right hA₁, mul_zero]
      split_ifs with h1 h2
      · exact absurd h2.1 hA₁
      · rfl
      · rfl
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun z _ => hterm z, sum_regAgreeOff_singleton]
  -- evaluate at `z = z₀[data := d]`
  have hz₁ : ∀ d, ∀ j, testVal h D r (Function.update z₀ .data d) s₁ j = testVal h D r y s₁ j := by
    intro d j
    simp only [testVal]
    rw [Function.update_of_ne (by simp)]
    have : SwapReg.test s₁ j ∉ O₂ :=
      not_mem_stageOutSet_of_mem hs (by simp [stageOutSet, testSet]) (by simp)
    exact ite_eq_right this
  have hl₁ : ∀ d, labelVal h D r (Function.update z₀ .data d) s₁ = labelVal h D r y s₁ := by
    intro d
    simp only [labelVal]
    rw [Function.update_of_ne (by simp)]
    have : SwapReg.label s₁ ∉ O₂ :=
      not_mem_stageOutSet_of_mem hs (by simp [stageOutSet]) (by simp)
    exact ite_eq_right this
  have hcond : ∀ d, ((RegAgreeOff O₁ (Function.update z₀ .data d) x ∧
      labelVal h D r (Function.update z₀ .data d) s₁ =
        stageEstimate h D r s₁ (Function.update z₀ .data d)) ∧
      (RegAgreeOff O₂ y (Function.update z₀ .data d) ∧
        labelVal h D r y s₂ = stageEstimate h D r s₂ y)) ↔
      (RegAgreeOff (O₁ ∪ O₂) y x ∧ labelVal h D r y s₁ = stageEstimate h D r s₁ y ∧
        labelVal h D r y s₂ = stageEstimate h D r s₂ y) := by
    intro d
    rw [hl₁, stageEstimate_congr (hz₁ d)]
    have hoff2 : RegAgreeOff O₂ y (Function.update z₀ .data d) := by
      intro i hi
      have hid : i ≠ .data := fun e => hi (e ▸ hdO₂)
      rw [Function.update_of_ne hid]
      simp [z₀, regMix, hi]
    have hoff1 : RegAgreeOff O₁ (Function.update z₀ .data d) x ↔ RegAgreeOff (O₁ ∪ O₂) y x := by
      constructor
      · intro h1 i hi
        have hi1 : i ∉ O₁ := fun h' => hi (Finset.mem_union_left _ h')
        have hi2 : i ∉ O₂ := fun h' => hi (Finset.mem_union_right _ h')
        have hid : i ≠ .data := fun e => hi1 (e ▸ hdO₁)
        have := h1 i hi1
        rw [Function.update_of_ne hid] at this
        simpa [z₀, regMix, hi2] using this
      · intro h1 i hi
        have hid : i ≠ .data := fun e => hi (e ▸ hdO₁)
        rw [Function.update_of_ne hid]
        by_cases hi2 : i ∈ O₂
        · simp [z₀, regMix, hi2]
        · simp only [z₀, regMix, hi2, ite_false]
          exact h1 i (by simp [hi, hi2])
    rw [hoff1]
    simp only [hoff2, true_and]
    tauto
  simp only [hcond]
  split_ifs with hc
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd : dataVal h D r (Function.update z₀ .data d) = d := Function.update_self _ _ _
    have ht : (fun j => testVal h D r (Function.update z₀ .data d) s₁ j) =
        fun j => testVal h D r y s₁ j := funext (hz₁ d)
    rw [hd, ht]
  · simp

variable (h) in
/-- The tree registers of all stages. -/
def allNodes : Finset (SwapReg S h) := univ.filter fun i => ∃ s k, i = .node s k

theorem node_mem_allNodes (s : S) (k : Fin (2 ^ (h s + 1) - 1)) :
    SwapReg.node s k ∈ allNodes h :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, s, k, rfl⟩

/-- **The stage circuit restores its workspace for every input**: it never changes any tree
register. -/
theorem swapStageOp_regFixes (s : S) : RegFixes (allNodes h) (swapStageOp P s) := by
  have hT : Disjoint (testSet h s) (allNodes h) := by
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    simp only [testSet, allNodes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi hi'
    obtain ⟨j, rfl⟩ := hi
    obtain ⟨s', k, hk⟩ := hi'
    cases hk
  rw [swapStageOp_eq]
  refine (((isRegLocalPerm_estEquiv s).isRegLocal.regFixes ?_).mul
    ((isRegLocal_regTensorOp _ _).regFixes hT)).mul
      (regFixes_regBasisPerm (regAgreeOn_blockPerm P _ (by simp [allNodes]) s)) |>.mul
      ((isRegLocal_regTensorOp _ _).regFixes hT)
  refine Finset.disjoint_left.2 fun i hi hi' => ?_
  simp only [swapGateSupp, Finset.mem_insert] at hi
  simp only [allNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
  obtain ⟨s', k, rfl⟩ := hi'
  rcases hi with hi | hi
  · cases hi
  · simp [Finset.mem_image] at hi

end StageApply

/-! ### Validity of the layers and gate costs -/

section Accounting

/-- The registers of a daggered gate. -/
def swapFlagSupp (p : SwapGate S h × Bool) : Finset (SwapReg S h) := swapGateSupp p.1

theorem isRegLayer_testLayer (s : S) (g : Fin (2 ^ h s) → SwapGate S h)
    (hg : ∀ j j', j ≠ j' → Disjoint (swapGateSupp (g j)) (swapGateSupp (g j'))) :
    IsRegLayer swapFlagSupp (testLayer s g) :=
  List.pairwise_map.2 ((List.nodup_finRange _).pairwise_of_forall_ne fun j _ j' _ hne =>
    hg j j' hne)

theorem leafNode_injective {H : ℕ} : Function.Injective (leafNode (H := H)) := fun j j' e => by
  have := congrArg Fin.val e
  simp only [leafNode] at this
  exact Fin.ext (by omega)

theorem isRegLayer_mulLayer (s : S) (t : ℕ) : IsRegLayer swapFlagSupp (mulLayer (h := h) s t) := by
  unfold mulLayer
  split_ifs with ht
  · refine List.pairwise_map.2 ((List.nodup_finRange _).pairwise_of_forall_ne
      fun i _ i' _ hne => ?_)
    have hii : i.val ≠ i'.val := fun e => hne (Fin.ext e)
    have hi := i.isLt
    have hi' := i'.isLt
    have h2 := two_mul_two_pow_sub_le ht
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    simp only [swapFlagSupp, swapGateSupp, Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl | rfl <;>
      rcases hq' with e | e | e <;>
      · have := congrArg Fin.val (SwapReg.node_injective s e)
        simp only [innerNode, childLo, childHi] at this
        omega
  · exact List.Pairwise.nil

theorem isRegCircuit_computeCircuit (s : S) :
    IsRegCircuit swapFlagSupp (computeCircuit (h := h) s) := by
  intro l hl
  simp only [computeCircuit, List.mem_cons, List.mem_map, List.mem_range] at hl
  rcases hl with rfl | ⟨t, _, rfl⟩
  · refine isRegLayer_testLayer s _ fun j j' hne => ?_
    refine Finset.disjoint_left.2 fun q hq hq' => ?_
    simp only [swapGateSupp, Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with e | e
    · exact hne (leafNode_injective (SwapReg.node_injective s e))
    · cases e
    · cases e
    · exact hne (SwapReg.test_injective s e)
  · exact isRegLayer_mulLayer s t

/-- **Every layer of a stage circuit acts on disjoint registers.** -/
theorem isRegCircuit_swapStageCircuit (s : S) :
    IsRegCircuit swapFlagSupp (swapStageCircuit (h := h) s) := by
  have htest : ∀ g : Fin (2 ^ h s) → SwapGate S h, (∀ j, swapGateSupp (g j) = {.test s j}) →
      IsRegLayer swapFlagSupp (testLayer s g) := fun g hg =>
    isRegLayer_testLayer s g fun j j' hne => by
      rw [hg, hg, Finset.disjoint_singleton]
      exact fun e => hne (SwapReg.test_injective s e)
  have hsingle : ∀ p : SwapGate S h × Bool, IsRegLayer swapFlagSupp [p] :=
    fun p => List.pairwise_singleton _ _
  simp only [swapStageCircuit, isRegCircuit_append]
  refine ⟨⟨⟨⟨⟨?_, isRegCircuit_computeCircuit s⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact htest _ fun _ => rfl
  · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hsingle _
  · exact isRegCircuit_circuitInv swapGateSupp (isRegCircuit_computeCircuit s)
  · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact htest _ fun _ => rfl
  · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact hsingle _

variable (S) in
/-- **Costs of the primitive gates** (for instance their depth or size in one- and two-qubit
gates), per stage. -/
structure SwapGateCost where
  /-- Hadamard and pair-state preparation on one test. -/
  hp : S → ℕ
  /-- Hadamard on one test bit. -/
  hh : S → ℕ
  /-- One controlled transposition into list form ([AN, Claim A.1(2)]). -/
  leaf : S → ℕ
  /-- One composition of two permutations ([AN, Claim A.1(3)]). -/
  mul : S → ℕ
  /-- Applying a permutation to the data registers ([AN, Claim A.1(4)]). -/
  apply : S → ℕ
  /-- The estimate `k̂` from the test bits ([AN, Claim A.1(1)]). -/
  est : S → ℕ
  /-- The phase of the labels (comparison and a sign, [AN, Claim A.1(1)]). -/
  phase : ℕ

/-- The cost of a (daggered) gate. -/
def swapGateCost (c : SwapGateCost S) (p : SwapGate S h × Bool) : ℕ :=
  match p.1 with
  | .hp s _ => c.hp s
  | .hh s _ => c.hh s
  | .leaf s _ => c.leaf s
  | .mul s _ => c.mul s
  | .apply s => c.apply s
  | .est s => c.est s
  | .phase => c.phase

omit [Fintype S] [DecidableEq S] in
theorem layerCost_testLayer (c : SwapGateCost S) (s : S) (g : Fin (2 ^ h s) → SwapGate S h)
    {a : ℕ} (hg : ∀ j, swapGateCost c (g j, false) = a) :
    ((testLayer s g).map (swapGateCost c)).foldr max 0 = a := by
  refine foldr_max_map_eq_of_forall ?_ fun p hp => ?_
  · simp only [testLayer, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    exact (Nat.two_pow_pos _).ne'
  · simp only [testLayer, List.mem_map] at hp
    obtain ⟨j, _, rfl⟩ := hp
    exact hg j

omit [Fintype S] [DecidableEq S] in
theorem layerCost_mulLayer (c : SwapGateCost S) (s : S) {t : ℕ} (ht : t < h s) :
    ((mulLayer (h := h) s t).map (swapGateCost c)).foldr max 0 = c.mul s := by
  refine foldr_max_map_eq_of_forall ?_ fun p hp => ?_
  · simp only [mulLayer, ht, dite_true, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    have := Nat.one_le_two_pow (n := h s - (t + 1)); omega
  · simp only [mulLayer, ht, dite_true, List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    rfl

omit [Fintype S] [DecidableEq S] in
theorem circuitCostDepth_computeCircuit (c : SwapGateCost S) (s : S) :
    circuitCostDepth (swapGateCost c) (computeCircuit (h := h) s) = c.leaf s + h s * c.mul s := by
  simp only [circuitCostDepth, computeCircuit, List.map_cons, List.sum_cons, List.map_map]
  rw [layerCost_testLayer c s (SwapGate.leaf s) fun _ => rfl]
  congr 1
  rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  · calc _ = ∑ t ∈ Finset.range (h s), c.mul s :=
          Finset.sum_congr rfl fun t ht => layerCost_mulLayer c s (Finset.mem_range.1 ht)
      _ = h s * c.mul s := by simp

omit [Fintype S] [DecidableEq S] in
/-- **Cost depth of a stage**: `c_hp + 2(c_leaf + h c_mul) + c_apply + c_hh + c_est`. -/
theorem circuitCostDepth_swapStageCircuit (c : SwapGateCost S) (s : S) :
    circuitCostDepth (swapGateCost c) (swapStageCircuit (h := h) s) =
      c.hp s + 2 * (c.leaf s + h s * c.mul s) + c.apply s + c.hh s + c.est s := by
  have hinv := circuitCostDepth_circuitInv (fun g : SwapGate S h => swapGateCost c (g, false))
    (computeCircuit (h := h) s)
  have e : (fun p : SwapGate S h × Bool => swapGateCost c (p.1, false)) = swapGateCost c := by
    funext p; rfl
  rw [e] at hinv
  simp only [swapStageCircuit, circuitCostDepth_append, hinv, circuitCostDepth_computeCircuit]
  simp only [circuitCostDepth, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.foldr_cons, List.foldr_nil, add_zero]
  rw [layerCost_testLayer c s (SwapGate.hp s) fun _ => rfl,
    layerCost_testLayer c s (SwapGate.hh s) fun _ => rfl]
  simp only [swapGateCost, max_eq_left (Nat.zero_le _)]
  ring

end Accounting

/-! ### The permutation representation on tensor factors as basis permutations -/

section TensorAct

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **Permutations of tensor factors as permutations of basis states**: `z ↦ z ∘ σ⁻¹`. -/
def tensorPermAct : Perm ι →* Perm (ι → α) where
  toFun σ := Equiv.arrowCongr σ (Equiv.refl α)
  map_one' := by ext z i; rfl
  map_mul' σ τ := by ext z i; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem tensorPermAct_apply (σ : Perm ι) (z : ι → α) :
    tensorPermAct σ z = fun i => z (σ⁻¹ i) := rfl

/-- `regBasisPerm ∘ tensorPermAct = tensorPerm`. -/
theorem regBasisPermHom_comp_tensorPermAct :
    (regBasisPermHom.comp tensorPermAct : Perm ι →* Matrix (ι → α) (ι → α) ℂ) = tensorPerm := by
  ext σ y x
  simp only [MonoidHom.comp_apply, regBasisPermHom_apply, regBasisPerm_apply, tensorPerm_apply,
    tensorPermAct_apply]
  have : (y = fun i => x (σ⁻¹ i)) ↔ (x = y ∘ σ) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h1 : y = fun i => x (σ⁻¹ i)
  · exact (ite_eq_left h1).trans (ite_eq_left (this.1 h1)).symm
  · exact (ite_eq_right h1).trans (ite_eq_right fun h => h1 (this.2 h)).symm

end TensorAct

end NLQC.Math
