module

public import NLQC.Core.Games.BroadcastReductions
public import NLQC.Core.Localization.RankOneLocalization

@[expose] public section

/-!
# LOSCC strategies are LOSQC strategies

An LOSCC strategy is simulated by an LOSQC strategy that keeps the Kraus index `(x, e)` of each
instrument as a quantum register, sends a copy of the outcome `x` as a basis state, and
measures the final POVMs controlled on the registers (`LOSCCStrategy.toLOSQC`). The joint
success probabilities agree (`LOSCCStrategy.prob_toLOSQC`), so `Pr_LOSCC ≤ Pr_LOSQC`
(`losccValue_le_losqcValue`) and perfect LOSCC discrimination implies perfect LOSQC
discrimination (`losqcDistinguishable_of_loscc`).
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

theorem mul_pureState_mul_conjTranspose {m n : Type} [Fintype n] (W : Matrix m n ℂ)
    (a : n → ℂ) : W * pureState a * Wᴴ = pureState (W *ᵥ a) := by
  rw [pureState, pureState, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- `Σ_c |c⟩⟨c| = 1`. -/
theorem sum_pureState_single {C : Type} [Fintype C] [DecidableEq C] :
    ∑ c : C, pureState (Pi.single c (1 : ℂ)) = 1 := by
  ext i j
  simp [Matrix.sum_apply, pureState_apply, Pi.single_apply, Matrix.one_apply]

section Simulation

variable {ιA A' X Ea Y K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype A'] [DecidableEq A']
  [Fintype X] [DecidableEq X] [Fintype Ea] [DecidableEq Ea] [Fintype Y] [DecidableEq Y]
  [Fintype K]

/-- The isometry of an instrument with the Kraus index kept and the outcome copied:
`|ψ⟩ ↦ Σ_{x,e} K_{x,e}|ψ⟩ |x, e⟩ |x⟩`. -/
def simU (I : FiniteKrausInstrument ιA A' X Ea) : Matrix ((A' × (X × Ea)) × X) ιA ℂ :=
  of fun p j => if p.2 = p.1.2.1 then I.operator p.1.2.1 p.1.2.2 p.1.1 j else 0

omit [DecidableEq A'] [DecidableEq Ea] in
theorem simU_isometry (I : FiniteKrausInstrument ιA A' X Ea) : IsIsometry (simU I) := by
  unfold IsIsometry
  rw [← I.normalized]
  ext j j'
  simp only [simU, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

omit [DecidableEq A'] [DecidableEq Ea] in
theorem simU_mulVec (I : FiniteKrausInstrument ιA A' X Ea) (a : ιA → ℂ)
    (p : (A' × (X × Ea)) × X) :
    (simU I *ᵥ a) p = if p.2 = p.1.2.1 then (I.operator p.1.2.1 p.1.2.2 *ᵥ a) p.1.1 else 0 := by
  simp only [simU, mulVec, dotProduct, of_apply, ite_mul, zero_mul]
  split_ifs <;> simp

/-- The final measurement controlled on the registers:
`Σ_{c, y} P^{c.1, y}_k ⊗ |c⟩⟨c| ⊗ |y⟩⟨y|`. -/
noncomputable def simPOVM (P : X → Y → FinitePOVM A' K) :
    FinitePOVM ((A' × (X × Ea)) × Y) K where
  effect k := ∑ c : X × Ea, ∑ y : Y,
    (P c.1 y).effect k ⊗ₖ pureState (Pi.single c (1 : ℂ)) ⊗ₖ pureState (Pi.single y (1 : ℂ))
  positive k := posSemidef_sum _ fun c _ => posSemidef_sum _ fun y _ =>
    (((P c.1 y).positive k).kronecker (posSemidef_vecMulVec_self_star _)).kronecker
      (posSemidef_vecMulVec_self_star _)
  normalized := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
    simp only [← sum_kron, (P _ _).normalized]
    simp only [← kron_sum, sum_pureState_single]
    rw [← sum_kron, ← kron_sum, sum_pureState_single, one_kronecker_one, one_kronecker_one]

theorem dot_kron_four {A' B' C D Y X : Type} [Fintype A'] [Fintype B'] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y] [Fintype X]
    [DecidableEq X] (M : Matrix A' A' ℂ) (N : Matrix B' B' ℂ) (c : C) (y : Y) (d : D) (x : X)
    (o : ((A' × C) × Y) × ((B' × D) × X) → ℂ) :
    star o ⬝ᵥ ((((M ⊗ₖ pureState (Pi.single c (1 : ℂ))) ⊗ₖ pureState (Pi.single y (1 : ℂ))) ⊗ₖ
      ((N ⊗ₖ pureState (Pi.single d (1 : ℂ))) ⊗ₖ pureState (Pi.single x (1 : ℂ)))) *ᵥ o) =
    star (fun q : A' × B' => o (((q.1, c), y), ((q.2, d), x))) ⬝ᵥ
      ((M ⊗ₖ N) *ᵥ fun q : A' × B' => o (((q.1, c), y), ((q.2, d), x))) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, pureState_apply,
    Pi.single_apply, ite_mul, mul_ite, Finset.mul_sum]

/-- A positive semidefinite expectation value is real. -/
theorem dot_mulVec_eq_re {n : Type} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (v : n → ℂ) : star v ⬝ᵥ (M *ᵥ v) = ((star v ⬝ᵥ (M *ᵥ v)).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
  exact Complex.ext rfl (by simp [← h.2])

variable {ιA ιB A' B' X Y Ea Eb K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype X]
  [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Ea] [DecidableEq Ea] [Fintype Eb]
  [DecidableEq Eb] [Fintype K]

/-- **The LOSQC simulation of an LOSCC strategy**: each instrument becomes an isometry keeping
its Kraus index and sending a copy of its outcome; the final POVMs are controlled on the
registers. -/
noncomputable def LOSCCStrategy.toLOSQC (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) :
    LOSQCStrategy ιA ιB (A' × (X × Ea)) X (B' × (Y × Eb)) Y K where
  U := simU S.instA
  U_isometry := simU_isometry S.instA
  V := simU S.instB
  V_isometry := simU_isometry S.instB
  alice := simPOVM S.alice
  bob := simPOVM S.bob

omit [DecidableEq X] in
theorem re_trace_branch_pureState {C E : Type} [Fintype C] [DecidableEq C] [Fintype E]
    (I : FiniteKrausInstrument ιA C X E) (x : X) (P : Matrix C C ℂ) (a : ιA → ℂ) :
    trace (P * I.branch x (pureState a)) =
      ∑ e, star (I.operator x e *ᵥ a) ⬝ᵥ (P *ᵥ (I.operator x e *ᵥ a)) := by
  simp only [FiniteKrausInstrument.branch, krausMap_apply, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_pureState_mul_conjTranspose, trace_mul_pureState_eq]

/-- **LOSCC strategies are LOSQC strategies**: the simulation has the same joint success
probabilities. -/
theorem LOSCCStrategy.prob_toLOSQC (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : S.toLOSQC.prob a b k = S.prob a b k := by
  set α : X × Ea → Y → ℂ := fun c y =>
    star (S.instA.operator c.1 c.2 *ᵥ a) ⬝ᵥ ((S.alice c.1 y).effect k *ᵥ
      (S.instA.operator c.1 c.2 *ᵥ a))
  set β : Y × Eb → X → ℂ := fun d x =>
    star (S.instB.operator d.1 d.2 *ᵥ b) ⬝ᵥ ((S.bob d.1 x).effect k *ᵥ
      (S.instB.operator d.1 d.2 *ᵥ b))
  have hα : ∀ c y, (α c y).im = 0 := fun c y =>
    (Complex.nonneg_iff.mp (((S.alice c.1 y).positive k).dotProduct_mulVec_nonneg _)).2.symm
  have hβ : ∀ d x, (β d x).im = 0 := fun d x =>
    (Complex.nonneg_iff.mp (((S.bob d.1 x).positive k).dotProduct_mulVec_nonneg _)).2.symm
  -- the joint expectation, term by term
  have hterm : ∀ (c : X × Ea) (y : Y) (d : Y × Eb) (x : X),
      star (S.toLOSQC.out a b) ⬝ᵥ
        (((((S.alice c.1 y).effect k ⊗ₖ pureState (Pi.single c (1 : ℂ))) ⊗ₖ
            pureState (Pi.single y (1 : ℂ))) ⊗ₖ
          (((S.bob d.1 x).effect k ⊗ₖ pureState (Pi.single d (1 : ℂ))) ⊗ₖ
            pureState (Pi.single x (1 : ℂ)))) *ᵥ S.toLOSQC.out a b) =
        if x = c.1 ∧ y = d.1 then α c y * β d x else 0 := by
    intro c y d x
    rw [dot_kron_four]
    have hw : (fun q : A' × B' => S.toLOSQC.out a b (((q.1, c), y), ((q.2, d), x))) =
        if x = c.1 ∧ y = d.1 then
          prod2 (S.instA.operator c.1 c.2 *ᵥ a) (S.instB.operator d.1 d.2 *ᵥ b) else 0 := by
      funext q
      simp only [LOSQCStrategy.out, LOSCCStrategy.toLOSQC, simU_mulVec]
      split_ifs with h1 h2 h3 <;> simp_all [prod2]
    rw [hw]
    split_ifs
    · rw [kron_mulVec_prod2, star_prod2_dot]
    · simp
  have hsum : star (S.toLOSQC.out a b) ⬝ᵥ
      ((S.toLOSQC.alice.effect k ⊗ₖ S.toLOSQC.bob.effect k) *ᵥ S.toLOSQC.out a b) =
      ∑ c : X × Ea, ∑ d : Y × Eb, α c d.1 * β d c.1 := by
    have hA : S.toLOSQC.alice.effect k = ∑ c : X × Ea, ∑ y : Y,
        (S.alice c.1 y).effect k ⊗ₖ pureState (Pi.single c (1 : ℂ)) ⊗ₖ
          pureState (Pi.single y (1 : ℂ)) := rfl
    have hB : S.toLOSQC.bob.effect k = ∑ d : Y × Eb, ∑ x : X,
        (S.bob d.1 x).effect k ⊗ₖ pureState (Pi.single d (1 : ℂ)) ⊗ₖ
          pureState (Pi.single x (1 : ℂ)) := rfl
    rw [hA, hB]
    simp only [sum_kron, kron_sum, sum_mulVec, dotProduct_sum, hterm, ite_and]
    rw [show (∑ c : X × Ea, ∑ d : Y × Eb, α c d.1 * β d c.1) =
      ∑ d : Y × Eb, ∑ c : X × Ea, α c d.1 * β d c.1 from Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [Finset.sum_ite_irrel]
  unfold LOSQCStrategy.prob
  rw [hsum]
  simp only [Complex.re_sum, Complex.mul_re, hα, hβ, mul_zero, sub_zero]
  simp only [LOSCCStrategy.prob, re_trace_branch_pureState, Complex.re_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]

end Simulation

section Values

variable {ιA ιB K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype K]

/-- **Perfect LOSCC discrimination implies perfect LOSQC discrimination.** -/
theorem losqcDistinguishable_of_loscc {a : K → ιA → ℂ} {b : K → ιB → ℂ}
    (h : LOSCCDistinguishable a b) : LOSQCDistinguishable a b := by
  classical
  obtain ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, hS⟩ := h
  exact ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S.toLOSQC,
    fun k => (S.prob_toLOSQC _ _ k).trans (hS k)⟩

theorem LOSQCStrategy.prob_nonneg {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]
    (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ) (b : ιB → ℂ) (k : K) :
    0 ≤ S.prob a b k :=
  (Complex.nonneg_iff.mp
    (((S.alice.positive k).kronecker (S.bob.positive k)).dotProduct_mulVec_nonneg _)).1

/-- **`Pr_LOSCC ≤ Pr_LOSQC`**. -/
theorem losccValue_le_losqcValue {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) {a : K → ιA → ℂ}
    {b : K → ιB → ℂ} (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1) :
    losccValue p a b ≤ losqcValue p a b := by
  classical
  have h0 : 0 ≤ losqcValue p a b := Real.sSup_nonneg fun s hs => by
    obtain ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩ := hs
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (S.prob_nonneg _ _ k)
  refine Real.sSup_le ?_ h0
  rintro _ ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, rfl⟩
  have := le_losqcValue hp ha hb S.toLOSQC
  simpa only [LOSCCStrategy.prob_toLOSQC] using this

end Values

end NLQC.Core.Broadcast
