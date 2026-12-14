module

public import NLQC.Core.Workspace.LabelInstrumentNet
public import NLQC.Core.Workspace.CommittedBB84Game
public import NLQC.Math.CaratheodoryWeights

@[expose] public section

/-!
# Attacks on the committed parallel BB84 protocol
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication BoundedWorkspace DecoderScore
  CommittedBB84 BB84Game
open scoped Kronecker ComplexOrder

/-- **An attack on the committed parallel BB84 protocol** with bounded quantum input/output
registers and free classical records (`eq:strategy`, before the normal form). -/
structure CommittedParallelStrategy (X Y WA WB SA SB : Type) (KA MA : SA → Type)
    (KB MB : SB → Type) (m : ℕ) [Fintype WA] [Fintype WB] [DecidableEq WA]
    [DecidableEq WB] [∀ s, Fintype (KA s)] [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)]
    [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)]
    [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] where
  /-- Alice's classical instrument record (her complete outcome). -/
  JA : Type
  /-- Bob's classical instrument record. -/
  JB : Type
  [fJA : Fintype JA]
  [fJB : Fintype JB]
  [dJA : DecidableEq JA]
  [dJB : DecidableEq JB]
  /-- The initial state on the attackers' input registers and the verifier's `m` qubits. -/
  state : (WA × WB) × (Fin m → Fin 2) → ℂ
  state_unit : IsUnitVector state
  /-- Alice's commitment after outcome `j` on input `x` (the set `C = {i : c_i = 1}`). -/
  commitA : X → JA → Finset (Fin m)
  /-- Bob's commitment after outcome `l` on input `y`. -/
  commitB : Y → JB → Finset (Fin m)
  /-- Alice's kept/sent split after outcome `j` on input `x`. -/
  splitA : X → JA → SA
  /-- Bob's kept/sent split after outcome `l` on input `y`. -/
  splitB : Y → JB → SB
  /-- Alice's Kraus operators. -/
  krausA : (x : X) → (j : JA) → Matrix (KA (splitA x j) × MA (splitA x j)) WA ℂ
  /-- Bob's Kraus operators. -/
  krausB : (y : Y) → (l : JB) → Matrix (KB (splitB y l) × MB (splitB y l)) WB ℂ
  krausA_complete : ∀ x, ∑ j, (krausA x j)ᴴ * krausA x j = 1
  krausB_complete : ∀ y, ∑ l, (krausB y l)ᴴ * krausB y l = 1
  /-- Alice's final POVM on her kept register and Bob's message. -/
  povmA : (x : X) → (y : Y) → (j : JA) → (l : JB) →
    FinitePOVM (KA (splitA x j) × MB (splitB y l)) (Fin m → Fin 2)
  /-- Bob's final POVM on his kept register and Alice's message. -/
  povmB : (x : X) → (y : Y) → (j : JA) → (l : JB) →
    FinitePOVM (KB (splitB y l) × MA (splitA x j)) (Fin m → Fin 2)

attribute [instance] CommittedParallelStrategy.fJA CommittedParallelStrategy.fJB
  CommittedParallelStrategy.dJA CommittedParallelStrategy.dJB

namespace CommittedParallelStrategy

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {m : ℕ}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

variable (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m)

/-! ### Labels, stacked isometries and branches -/

/-- Alice's label `(c_A(x, j), s_A(x, j))` of the outcome `j`. -/
abbrev labelA (x : X) (j : S.JA) : Finset (Fin m) × SA := (S.commitA x j, S.splitA x j)

/-- Bob's label `(c_B(y, l), s_B(y, l))`. -/
abbrev labelB (y : Y) (l : S.JB) : Finset (Fin m) × SB := (S.commitB y l, S.splitB y l)

/-- **Alice's stacked isometry** `W_A^x = Σ_j |j⟩ ⊗ K_j^x` (`eq:isometry`). -/
def krausStackA (x : X) : Matrix (Σ j : S.JA, KA (S.labelA x j).2 × MA (S.labelA x j).2) WA ℂ :=
  fun p w => S.krausA x p.1 p.2 w

/-- **Bob's stacked isometry** `W_B^y = Σ_l |l⟩ ⊗ L_l^y`. -/
def krausStackB (y : Y) : Matrix (Σ l : S.JB, KB (S.labelB y l).2 × MB (S.labelB y l).2) WB ℂ :=
  fun p w => S.krausB y p.1 p.2 w

theorem isIsometry_krausStackA (x : X) : IsIsometry (S.krausStackA x) := by
  unfold IsIsometry
  rw [← S.krausA_complete x]
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Fintype.sum_sigma,
    krausStackA]

theorem isIsometry_krausStackB (y : Y) : IsIsometry (S.krausStackB y) := by
  unfold IsIsometry
  rw [← S.krausB_complete y]
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Fintype.sum_sigma,
    krausStackB]

/-- **The branch vector** of the outcome pair `(j, l)` on inputs `(x, y)`: the unnormalized
state `σ̃^{xy}_{jl}` after the instruments and the exchange is `|v⟩⟨v|` for this vector. -/
noncomputable def branchVec (x : X) (y : Y) (j : S.JA) (l : S.JB) :
    ((KA (S.splitA x j) × MB (S.splitB y l)) × (KB (S.splitB y l) × MA (S.splitA x j))) ×
      (Fin m → Fin 2) → ℂ :=
  LabelInstrument.labelBlockVec (KA := fun p : Finset (Fin m) × SA => KA p.2)
    (MA := fun p : Finset (Fin m) × SA => MA p.2) (KB := fun p : Finset (Fin m) × SB => KB p.2)
    (MB := fun p : Finset (Fin m) × SB => MB p.2) (S.krausStackA x) (S.krausStackB y) S.state j l

/-- **`eq:joint-outcome-state`**: `v_{jl} = ((K_j ⊗ L_l) ⊗ 1_V)ψ`, with the output registers
assigned to their recipients. -/
theorem branchVec_apply (x : X) (y : Y) (j : S.JA) (l : S.JB) (ka : KA (S.splitA x j))
    (mb : MB (S.splitB y l)) (kb : KB (S.splitB y l)) (ma : MA (S.splitA x j))
    (r : Fin m → Fin 2) :
    S.branchVec x y j l (((ka, mb), (kb, ma)), r) =
      ∑ wa, ∑ wb, S.krausA x j (ka, ma) wa * S.krausB y l (kb, mb) wb * S.state ((wa, wb), r) := by
  simp only [branchVec, LabelInstrument.labelBlockVec, LabelInstrument.labelStackVec,
    LabelInstrument.labelBlockEmb, Function.comp_apply, mulVec, dotProduct, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, krausStackA, krausStackB]
  refine Finset.sum_congr rfl fun wa _ => Finset.sum_congr rfl fun wb _ => ?_
  simp [Finset.sum_ite_eq]

/-- The branch norms add up to one. -/
theorem sum_vecNorm_sq_branchVec (x : X) (y : Y) :
    ∑ j, ∑ l, vecNorm (S.branchVec x y j l) ^ 2 = 1 :=
  LabelInstrument.sum_vecNorm_sq_labelBlockVec (S.isIsometry_krausStackA x)
    (S.isIsometry_krausStackB y) S.state_unit

/-! ### The acceptance probability -/

/-- **The probability of the outcomes** `(j, l)` of the instruments, `v` of the verifier
(basis string `z`) and `a`, `b` of the final POVMs, at inputs `(x, y)`. -/
noncomputable def outcomeProb (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB)
    (v a b : Fin m → Fin 2) : ℝ :=
  effectScore (((S.povmA x y j l).effect a ⊗ₖ (S.povmB x y j l).effect b) ⊗ₖ
    pureState (parallelBB84Vec z v))
    (vecMulVec (S.branchVec x y j l) (star (S.branchVec x y j l)))

theorem outcomeProb_nonneg (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB)
    (v a b : Fin m → Fin 2) : 0 ≤ S.outcomeProb z x y j l v a b :=
  effectScore_nonneg ((((S.povmA x y j l).positive a).kronecker
    ((S.povmB x y j l).positive b)).kronecker (posSemidef_vecMulVec_self_star _))
    (vecMulVec_star_self_posSemidef _)

/-- **The outcome probabilities sum to one** at every input pair. -/
theorem sum_outcomeProb (z : Fin m → Bool) (x : X) (y : Y) :
    ∑ j, ∑ l, ∑ v, ∑ a, ∑ b, S.outcomeProb z x y j l v a b = 1 := by
  have hsum : ∀ j l, ∑ v, ∑ a, ∑ b, S.outcomeProb z x y j l v a b =
      vecNorm (S.branchVec x y j l) ^ 2 := fun j l => by
    simp only [outcomeProb, ← effectScore_finsetSum]
    have h1 : ∑ v, ∑ a, ∑ b, ((S.povmA x y j l).effect a ⊗ₖ (S.povmB x y j l).effect b) ⊗ₖ
        pureState (parallelBB84Vec z v) = 1 := by
      simp only [← NLQC.Core.sum_kronecker, ← NLQC.Core.kronecker_sum,
        (S.povmB x y j l).normalized, (S.povmA x y j l).normalized,
        sum_pureState_parallelBB84Vec, one_kronecker_one]
    rw [h1, effectScore, Matrix.one_mul, re_trace_vecMulVec_star_self_eq_sq]
  simp only [hsum]
  exact S.sum_vecNorm_sq_branchVec x y

/-- The acceptance indicator: matching commitments of size at least `k` and accepted answers. -/
def Accepts (k : ℕ) (γ : ℝ) (cA cB : Finset (Fin m)) (v a b : Fin m → Fin 2) : Prop :=
  cA = cB ∧ k ≤ cA.card ∧ (a, b) ∈ acceptPairs cA γ v

/-- **The acceptance probability** `Pr_{𝒜,f}[acc]` for a basis function `f : X × Y → {0,1}^m`,
inputs uniform: the total probability of the accepted outcomes. -/
noncomputable def acceptProb [Fintype X] [Fintype Y] (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : ℝ :=
  open Classical in
  inputAverage fun x y => ∑ j, ∑ l, ∑ v, ∑ a, ∑ b,
    if Accepts k γ (S.commitA x j) (S.commitB y l) v a b then
      S.outcomeProb (f (x, y)) x y j l v a b else 0

/-- **The acceptance probability of one branch** (`eq:acceptance-normal-form` before the sum):
the accepted outcomes of the branch `(j, l)` have total probability
`Tr(A_{C,z}(P, Q) σ̃_{jl})` if the commitments are admissible and `0` otherwise. -/
theorem sum_accepts_outcomeProb (k : ℕ) (γ : ℝ) (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA)
    (l : S.JB) :
    (open Classical in ∑ v, ∑ a, ∑ b,
      if Accepts k γ (S.commitA x j) (S.commitB y l) v a b then
        S.outcomeProb z x y j l v a b else 0) =
      committedTest m k γ (S.commitA x j) (S.commitB y l) z (S.povmA x y j l, S.povmB x y j l)
        (vecMulVec (S.branchVec x y j l) (star (S.branchVec x y j l))) := by
  classical
  by_cases h : S.commitA x j = S.commitB y l ∧ k ≤ (S.commitA x j).card
  · rw [committedTest, ite_eq_left_of_eq_true _ _ (eq_true h), commitTest, commitAcceptOp]
    simp only [NLQC.Core.sum_kronecker, effectScore_finsetSum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Fintype.sum_prod_type' (f := fun a b => if Accepts k γ (S.commitA x j)
      (S.commitB y l) v a b then S.outcomeProb z x y j l v a b else 0), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun ab _ => rfl
    have hk : k ≤ (S.commitB y l).card := h.1 ▸ h.2
    ext ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Accepts, h.1, hk, Prod.mk.eta]
  · rw [committedTest, ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => ?_
    have : ¬ Accepts k γ (S.commitA x j) (S.commitB y l) v a b := fun hacc =>
      h ⟨hacc.1, hacc.2.1⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]

/-- **`eq:acceptance-normal-form`**: `Pr[acc] = (1/N²) Σ_{x,y} Σ_{(j,l)} Tr(A_{C,f(x,y)}(P, Q)
σ̃^{xy}_{jl})`, the sum restricted to admissible outcome pairs by `committedTest`. -/
theorem acceptProb_eq [Fintype X] [Fintype Y] (k : ℕ) (γ : ℝ) (f : X × Y → (Fin m → Bool)) :
    S.acceptProb k γ f = inputAverage fun x y => ∑ j, ∑ l,
      committedTest m k γ (S.commitA x j) (S.commitB y l) (f (x, y))
        (S.povmA x y j l, S.povmB x y j l)
        (vecMulVec (S.branchVec x y j l) (star (S.branchVec x y j l))) := by
  classical
  unfold acceptProb
  congr 1
  funext x y
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    S.sum_accepts_outcomeProb k γ (f (x, y)) x y j l

/-! ### Scores of the preparation part (`eq:H`, `eq:F`) and `lem:continuation` -/

variable (KA MA KB MB) in
/-- **The committed game family**: for the label pair `((c_A, s_A), (c_B, s_B))` of an outcome
pair, the committed test on the branch register (zero unless `c_A = c_B`, `|c_A| ≥ k`). -/
noncomputable def committedGame (k : ℕ) (γ : ℝ)
    (p : (Finset (Fin m) × SA) × (Finset (Fin m) × SB)) :
    (Fin m → Bool) → ParallelDecoder (KA p.1.2 × MB p.2.2) (KB p.2.2 × MA p.1.2) m →
      Matrix (LabelInstrument.LabelBlockIdx (Fin m → Fin 2)
        (fun p : Finset (Fin m) × SA => KA p.2) (fun p : Finset (Fin m) × SA => MA p.2)
        (fun p : Finset (Fin m) × SB => KB p.2) (fun p : Finset (Fin m) × SB => MB p.2) p)
        (LabelInstrument.LabelBlockIdx (Fin m → Fin 2)
        (fun p : Finset (Fin m) × SA => KA p.2) (fun p : Finset (Fin m) × SA => MA p.2)
        (fun p : Finset (Fin m) × SB => KB p.2) (fun p : Finset (Fin m) × SB => MB p.2) p) ℂ →
      ℝ :=
  committedTest m k γ p.1.1 p.2.1

theorem isDecoderTest_committedGame (k : ℕ) (γ : ℝ)
    (p : (Finset (Fin m) × SA) × (Finset (Fin m) × SB)) (z : Fin m → Bool) :
    IsDecoderTest (committedGame KA MA KB MB k γ p z) :=
  isDecoderTest_committedTest k γ p.1.1 p.2.1 z

/-- **The committed game family has label-game bound `ε = λ_γ^k`** (for `0 ≤ γ ≤ 1/2`,
`λ_γ ≤ 1`): `lem:monogamy` and `eq:mean`. -/
theorem isLabelGameBound_committedGame {k : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hlam : lambdaGamma γ ≤ 1) (p : (Finset (Fin m) × SA) × (Finset (Fin m) × SB)) :
    IsLabelGameBound (committedGame KA MA KB MB k γ p) (lambdaGamma γ ^ k) :=
  isLabelGameBound_committedTest hγ0 hγ hlam p.1.1 p.2.1

/-- **The preparation part as a net description**: the state and, for every input, the labels
`(c, s)` of the outcomes with the stacked isometry. -/
def toNetDesc : LabelInstrument.LabelNetDesc X Y WA WB (Fin m → Fin 2) S.JA S.JB
    (Finset (Fin m) × SA) (Finset (Fin m) × SB) (fun p => KA p.2) (fun p => MA p.2)
    (fun p => KB p.2) (fun p => MB p.2) :=
  (S.state, fun x => ⟨S.labelA x, S.krausStackA x⟩, fun y => ⟨S.labelB y, S.krausStackB y⟩)

theorem isLabelNetCentre_toNetDesc : LabelInstrument.IsLabelNetCentre S.toNetDesc :=
  ⟨S.state_unit, S.isIsometry_krausStackA, S.isIsometry_krausStackB⟩

/-- **`H^S_{xy}(z)`** (`eq:H`): the decoder-optimized acceptance of the preparation part at
inputs `(x, y)` and basis string `z`. -/
noncomputable def scoreH (k : ℕ) (γ : ℝ) (x : X) (y : Y) (z : Fin m → Bool) : ℝ :=
  LabelInstrument.labelNetScore (committedGame KA MA KB MB k γ) S.toNetDesc (x, y) z

/-- `H^S_{xy}(z) = Σ_{(j,l)} G_{C}(z, σ̃_{jl})`, the supremum over the final POVMs taken
separately for every outcome pair (rejected pairs contribute `0`). -/
theorem scoreH_eq (k : ℕ) (γ : ℝ) (x : X) (y : Y) (z : Fin m → Bool) :
    S.scoreH k γ x y z = ∑ j, ∑ l,
      optScore (committedTest m k γ (S.commitA x j) (S.commitB y l) z)
        (vecMulVec (S.branchVec x y j l) (star (S.branchVec x y j l))) :=
  rfl

/-- **`F_f(S)`** (`eq:F`): the input average of `H^S_{xy}(f(x, y))`. -/
noncomputable def scoreF [Fintype X] [Fintype Y] (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : ℝ :=
  inputAverage fun x y => S.scoreH k γ x y (f (x, y))

/-- **`lem:continuation`**: no choice of the final POVMs raises the acceptance probability above
the decoder-optimized score of the preparation part, `Pr_{𝒜,f}[acc] ≤ F_f(S)`. -/
theorem acceptProb_le_scoreF [Fintype X] [Fintype Y] (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : S.acceptProb k γ f ≤ S.scoreF k γ f := by
  rw [acceptProb_eq, scoreF, inputAverage, inputAverage]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
    (by positivity)
  rw [scoreH_eq]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
    (isDecoderTest_committedTest k γ _ _ _).le_optScore _ _

/-! ### The normal form (`lem:strategy-form`) -/

section Reweight

variable {JA' JB' : Type} [Fintype JA'] [Fintype JB'] [DecidableEq JA'] [DecidableEq JB']

/-- **Reweighted outcomes**: Alice's outcome `i` on input `x` is the outcome `g_A x i` of `S`
with Kraus operator `√(w_A x i) K^x_{g_A x i}`, its commitment, split and final POVMs; likewise
Bob. A valid attack when `Σ_i w_A x i K†K = 1` and `Σ_l w_B y l L†L = 1`. -/
noncomputable def reweight (gA : X → JA' → S.JA) (gB : Y → JB' → S.JB) (wA : X → JA' → ℝ)
    (wB : Y → JB' → ℝ) (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
    (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
    (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1) :
    CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m where
  JA := JA'
  JB := JB'
  state := S.state
  state_unit := S.state_unit
  commitA x i := S.commitA x (gA x i)
  commitB y l := S.commitB y (gB y l)
  splitA x i := S.splitA x (gA x i)
  splitB y l := S.splitB y (gB y l)
  krausA x i := ((√(wA x i) : ℝ) : ℂ) • S.krausA x (gA x i)
  krausB y l := ((√(wB y l) : ℝ) : ℂ) • S.krausB y (gB y l)
  krausA_complete x := by
    rw [← hA x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, BoundedIOInstrumentStrategy.ofReal_sqrt_mul_self (hwA x i)]
  krausB_complete y := by
    rw [← hB y]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, BoundedIOInstrumentStrategy.ofReal_sqrt_mul_self (hwB y l)]
  povmA x y i l := S.povmA x y (gA x i) (gB y l)
  povmB x y i l := S.povmB x y (gA x i) (gB y l)

variable (gA : X → JA' → S.JA) (gB : Y → JB' → S.JB) (wA : X → JA' → ℝ) (wB : Y → JB' → ℝ)
  (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
  (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
  (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1)

omit [∀ s, DecidableEq (KA s)] [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)]
  [∀ s, DecidableEq (MB s)] [DecidableEq WA] [DecidableEq WB] [Fintype JA'] [Fintype JB']
  [DecidableEq JA'] [DecidableEq JB'] in
theorem effectScore_vecMulVec_ofReal_smul {ι : Type} [Fintype ι] (E : Matrix ι ι ℂ) (c : ℝ)
    (u : ι → ℂ) : effectScore E (vecMulVec ((c : ℂ) • u) (star ((c : ℂ) • u))) =
      c ^ 2 * effectScore E (vecMulVec u (star u)) := by
  have hv : vecMulVec ((c : ℂ) • u) (star ((c : ℂ) • u)) =
      ((c ^ 2 : ℝ) : ℂ) • vecMulVec u (star u) := by
    ext p q
    simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, Complex.ofReal_pow]
    ring
  rw [hv, effectScore, effectScore, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- Branches of the reweighted attack are the old branches scaled by `√(w_A w_B)`. -/
theorem branchVec_reweight (x : X) (y : Y) (i : JA') (l : JB') :
    (S.reweight gA gB wA wB hwA hwB hA hB).branchVec x y i l =
      ((√(wA x i) * √(wB y l) : ℝ) : ℂ) • S.branchVec x y (gA x i) (gB y l) := by
  funext ⟨⟨⟨ka, mb⟩, ⟨kb, ma⟩⟩, r⟩
  refine ((S.reweight gA gB wA wB hwA hwB hA hB).branchVec_apply x y i l ka mb kb ma r).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => ((√(wA x i) * √(wB y l) : ℝ) : ℂ) * t)
    (S.branchVec_apply x y (gA x i) (gB y l) ka mb kb ma r)).symm
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun wa _ => Finset.sum_congr rfl fun wb _ => ?_
  change (((√(wA x i) : ℝ) : ℂ) • S.krausA x (gA x i)) (ka, ma) wa *
    (((√(wB y l) : ℝ) : ℂ) • S.krausB y (gB y l)) (kb, mb) wb * S.state ((wa, wb), r) = _
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- **Outcome probabilities of the reweighted attack**: `w_A x i w_B y l` times the old ones. -/
theorem outcomeProb_reweight (z : Fin m → Bool) (x : X) (y : Y) (i : JA') (l : JB')
    (v a b : Fin m → Fin 2) :
    (S.reweight gA gB wA wB hwA hwB hA hB).outcomeProb z x y i l v a b =
      wA x i * wB y l * S.outcomeProb z x y (gA x i) (gB y l) v a b := by
  unfold outcomeProb
  rw [branchVec_reweight]
  refine (effectScore_vecMulVec_ofReal_smul _ _ _).trans ?_
  have hc : (√(wA x i) * √(wB y l)) ^ 2 = wA x i * wB y l := by
    rw [mul_pow, Real.sq_sqrt (hwA x i), Real.sq_sqrt (hwB y l)]
  rw [hc]
  rfl

/-- A branch with a vanishing Kraus operator of Alice has probability `0`. -/
theorem outcomeProb_of_krausA_eq_zero (z : Fin m → Bool) {x : X} (y : Y) {j : S.JA}
    (h : S.krausA x j = 0) (l : S.JB) (v a b : Fin m → Fin 2) :
    S.outcomeProb z x y j l v a b = 0 := by
  have h0 : S.branchVec x y j l = 0 := by
    funext ⟨⟨⟨ka, mb⟩, ⟨kb, ma⟩⟩, r⟩
    rw [branchVec_apply, h]
    simp
  simp [outcomeProb, h0, effectScore]

/-- A branch with a vanishing Kraus operator of Bob has probability `0`. -/
theorem outcomeProb_of_krausB_eq_zero (z : Fin m → Bool) (x : X) {y : Y} (j : S.JA)
    {l : S.JB} (h : S.krausB y l = 0) (v a b : Fin m → Fin 2) :
    S.outcomeProb z x y j l v a b = 0 := by
  have h0 : S.branchVec x y j l = 0 := by
    funext ⟨⟨⟨ka, mb⟩, ⟨kb, ma⟩⟩, r⟩
    rw [branchVec_apply, h]
    simp
  simp [outcomeProb, h0, effectScore]

end Reweight

include S in
/-- A unit initial state forces a nonempty input register. -/
theorem nonempty_WA : Nonempty WA := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := S.state_unit
  simp [IsUnitVector] at this

include S in
theorem nonempty_WB : Nonempty WB := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := S.state_unit
  simp [IsUnitVector] at this

theorem nonempty_JA (x : X) : Nonempty S.JA := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨w⟩ := S.nonempty_WA
  have h1 := congrFun (congrFun (S.krausA_complete x) w) w
  simp at h1

theorem nonempty_JB (y : Y) : Nonempty S.JB := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨w⟩ := S.nonempty_WB
  have h1 := congrFun (congrFun (S.krausB_complete y) w) w
  simp at h1

/-- The accepted probability of the branch `(j, l)` at inputs `(x, y)`. -/
noncomputable def branchAccept (k : ℕ) (γ : ℝ) (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA)
    (l : S.JB) : ℝ :=
  open Classical in
  ∑ v, ∑ a, ∑ b, if Accepts k γ (S.commitA x j) (S.commitB y l) v a b then
    S.outcomeProb z x y j l v a b else 0

theorem acceptProb_eq_branchAccept [Fintype X] [Fintype Y] (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) :
    S.acceptProb k γ f = inputAverage fun x y => ∑ j, ∑ l,
      S.branchAccept k γ (f (x, y)) x y j l :=
  rfl

/-- **`lem:strategy-form`** ([EFSS26, Lem. strategy-form and appendix]): for every `f`, every
attack is matched or outperformed by a reweighted attack whose record types are `Fin (|W_A|²)`
and `Fin (|W_B|²)` (at most `d²` outcomes per local input); each new outcome keeps the
commitment, the split and the final POVMs of an old outcome. -/
theorem exists_reweight_normalForm [Fintype X] [Fintype Y] (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) :
    ∃ (gA : X → Fin (Fintype.card WA ^ 2) → S.JA) (gB : Y → Fin (Fintype.card WB ^ 2) → S.JB)
      (wA : X → Fin (Fintype.card WA ^ 2) → ℝ) (wB : Y → Fin (Fintype.card WB ^ 2) → ℝ)
      (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
      (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
      (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1),
      S.acceptProb k γ f ≤ (S.reweight gA gB wA wB hwA hwB hA hB).acceptProb k γ f := by
  classical
  set b : X → Y → S.JA → S.JB → ℝ := fun x y j l => S.branchAccept k γ (f (x, y)) x y j l
    with hbdef
  have hzeroA : ∀ x y j l, S.krausA x j = 0 → b x y j l = 0 := fun x y j l hj => by
    simp only [hbdef, branchAccept, S.outcomeProb_of_krausA_eq_zero _ y hj l, ite_self,
      Finset.sum_const_zero]
  have hzeroB : ∀ x y j l, S.krausB y l = 0 → b x y j l = 0 := fun x y j l hl => by
    simp only [hbdef, branchAccept, S.outcomeProb_of_krausB_eq_zero _ x j hl, ite_self,
      Finset.sum_const_zero]
  -- Alice: reduce each input `x`
  have hAlice : ∀ x, ∃ (g : Fin (Fintype.card WA ^ 2) → S.JA)
      (w : Fin (Fintype.card WA ^ 2) → ℝ), (∀ i, 0 ≤ w i) ∧
      ∑ i, (w i : ℂ) • ((S.krausA x (g i))ᴴ * S.krausA x (g i)) = 1 ∧
      ∑ j, (∑ y, ∑ l, b x y j l) ≤ ∑ i, w i * (∑ y, ∑ l, b x y (g i) l) := fun x => by
    have := S.nonempty_JA x
    obtain ⟨g, w, hw, hsum, hobj⟩ := NLQC.Math.exists_fin_reweight_kraus (S.krausA x)
      (fun j => ∑ y, ∑ l, b x y j l) fun j hj => by
        simp [hzeroA x _ j _ hj]
    exact ⟨g, w, hw, by rw [hsum, S.krausA_complete x], hobj⟩
  choose gA wA hwA hA hobjA using hAlice
  -- Bob: reduce each input `y`, with Alice's reduced weights fixed
  have hBob : ∀ y, ∃ (g : Fin (Fintype.card WB ^ 2) → S.JB)
      (w : Fin (Fintype.card WB ^ 2) → ℝ), (∀ l, 0 ≤ w l) ∧
      ∑ l, (w l : ℂ) • ((S.krausB y (g l))ᴴ * S.krausB y (g l)) = 1 ∧
      ∑ l, (∑ x, ∑ i, wA x i * b x y (gA x i) l) ≤
        ∑ l', w l' * (∑ x, ∑ i, wA x i * b x y (gA x i) (g l')) := fun y => by
    have := S.nonempty_JB y
    obtain ⟨g, w, hw, hsum, hobj⟩ := NLQC.Math.exists_fin_reweight_kraus (S.krausB y)
      (fun l => ∑ x, ∑ i, wA x i * b x y (gA x i) l) fun l hl => by
        simp [hzeroB _ y _ l hl]
    exact ⟨g, w, hw, by rw [hsum, S.krausB_complete y], hobj⟩
  choose gB wB hwB hB hobjB using hBob
  refine ⟨gA, gB, wA, wB, hwA, hwB, hA, hB, ?_⟩
  have hnew : ∀ x y i l, (S.reweight gA gB wA wB hwA hwB hA hB).branchAccept k γ (f (x, y))
      x y i l = wA x i * wB y l * b x y (gA x i) (gB y l) := fun x y i l => by
    simp only [branchAccept, hbdef, Finset.mul_sum, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b' _ => ?_
    change (if Accepts k γ (S.commitA x (gA x i)) (S.commitB y (gB y l)) v a b' then
      (S.reweight gA gB wA wB hwA hwB hA hB).outcomeProb (f (x, y)) x y i l v a b' else 0) = _
    split_ifs
    · exact S.outcomeProb_reweight gA gB wA wB hwA hwB hA hB _ x y i l v a b'
    · rfl
  rw [acceptProb_eq_branchAccept, acceptProb_eq_branchAccept]
  simp only [inputAverage, hnew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change ∑ x, ∑ y, ∑ j, ∑ l, b x y j l ≤ _
  have step1 : ∑ x, ∑ y, ∑ j, ∑ l, b x y j l ≤
      ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l := by
    calc ∑ x, ∑ y, ∑ j, ∑ l, b x y j l = ∑ x, ∑ j, ∑ y, ∑ l, b x y j l := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ ≤ ∑ x, ∑ i, wA x i * ∑ y, ∑ l, b x y (gA x i) l :=
          Finset.sum_le_sum fun x _ => hobjA x
      _ = ∑ x, ∑ i, ∑ y, ∑ l, wA x i * b x y (gA x i) l := by
          simp only [Finset.mul_sum]
      _ = ∑ x, ∑ y, ∑ i, ∑ l, wA x i * b x y (gA x i) l := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ i, ∑ l, wA x i * b x y (gA x i) l := Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ l, ∑ i, wA x i * b x y (gA x i) l := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ = ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact Finset.sum_comm
  have step2 : ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l ≤
      ∑ x, ∑ y, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) := by
    calc ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l ≤
        ∑ y, ∑ l', wB y l' * ∑ x, ∑ i, wA x i * b x y (gA x i) (gB y l') :=
          Finset.sum_le_sum fun y _ => hobjB y
      _ = ∑ y, ∑ l, ∑ x, ∑ i, wA x i * wB y l * b x y (gA x i) (gB y l) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ x, ∑ y, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) := by
          symm
          calc ∑ x, ∑ y, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) =
              ∑ y, ∑ x, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) :=
                Finset.sum_comm
            _ = ∑ y, ∑ x, ∑ l, ∑ i, wA x i * wB y l * b x y (gA x i) (gB y l) := by
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
                exact Finset.sum_comm
            _ = ∑ y, ∑ l, ∑ x, ∑ i, wA x i * wB y l * b x y (gA x i) (gB y l) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                exact Finset.sum_comm
  exact step1.trans step2

end CommittedParallelStrategy

end NLQC.Core
