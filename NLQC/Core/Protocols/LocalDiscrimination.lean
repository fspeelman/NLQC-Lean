module

public import NLQC.Core.Games.OrthogonalityBroadcasting

@[expose] public section

/-!
# Zero-error LOSQC and LOSCC discrimination of product states
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication
open scoped ComplexOrder Kronecker

/-! ### The two models -/

section Models

variable {ιA ιB K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype K]

/-- **LOSQC** (`eq:optimal-LOSQC-strategy`): isometries `U : ιA → A₀ ⊗ B₁` and
`V : ιB → B₀ ⊗ A₁`, then Alice measures `A₀ ⊗ A₁` and Bob `B₀ ⊗ B₁`. -/
structure LOSQCStrategy (ιA ιB A₀ B₁ B₀ A₁ K : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [Fintype B₀] [DecidableEq B₀]
    [Fintype A₁] [DecidableEq A₁] [DecidableEq B₁] [Fintype K] where
  U : Matrix (A₀ × B₁) ιA ℂ
  U_isometry : IsIsometry U
  V : Matrix (B₀ × A₁) ιB ℂ
  V_isometry : IsIsometry V
  alice : FinitePOVM (A₀ × A₁) K
  bob : FinitePOVM (B₀ × B₁) K

section LOSQC

variable {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁]
  [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]

/-- The joint output `(U ⊗ V)|a⟩|b⟩`, with Alice's systems `A₀A₁` first. -/
def LOSQCStrategy.out (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ) (b : ιB → ℂ) :
    (A₀ × A₁) × (B₀ × B₁) → ℂ :=
  fun p => (S.U *ᵥ a) (p.1.1, p.2.2) * (S.V *ᵥ b) (p.2.1, p.1.2)

/-- The probability that both output `k` on the input `|a⟩|b⟩`. -/
noncomputable def LOSQCStrategy.prob (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : ℝ :=
  (star (S.out a b) ⬝ᵥ ((S.alice.effect k ⊗ₖ S.bob.effect k) *ᵥ S.out a b)).re

end LOSQC

/-- **LOSCC**: instruments `{𝒜_x}` on Alice's input and `{ℬ_y}` on Bob's, the outcome `x` sent
to Bob and `y` to Alice, then POVMs `{Π^{x,y}_k}` on Alice's output and `{τ^{y,x}_k}` on Bob's,
each chosen from the party's own outcome and the received one. -/
structure LOSCCStrategy (ιA ιB A' B' X Y Ea Eb K : Type) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb] [Fintype K] where
  instA : FiniteKrausInstrument ιA A' X Ea
  instB : FiniteKrausInstrument ιB B' Y Eb
  alice : X → Y → FinitePOVM A' K
  bob : Y → X → FinitePOVM B' K

section LOSCC

variable {A' B' X Y Ea Eb : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb]

/-- The probability that both output `k` on the input `|a⟩|b⟩`. -/
noncomputable def LOSCCStrategy.prob (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : ℝ :=
  ∑ x, ∑ y, (trace ((S.alice x y).effect k * S.instA.branch x (pureState a))).re *
    (trace ((S.bob y x).effect k * S.instB.branch y (pureState b))).re

end LOSCC

/-- **Perfect LOSQC discrimination** of `{|a_k⟩|b_k⟩}`. -/
def LOSQCDistinguishable (a : K → ιA → ℂ) (b : K → ιB → ℂ) : Prop :=
  ∃ (A₀ B₁ B₀ A₁ : Type) (_ : Fintype A₀) (_ : DecidableEq A₀) (_ : Fintype B₁)
    (_ : DecidableEq B₁) (_ : Fintype B₀) (_ : DecidableEq B₀) (_ : Fintype A₁)
    (_ : DecidableEq A₁) (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K), ∀ k, S.prob (a k) (b k) k = 1

/-- **Perfect LOSCC discrimination** of `{|a_k⟩|b_k⟩}`. -/
def LOSCCDistinguishable (a : K → ιA → ℂ) (b : K → ιB → ℂ) : Prop :=
  ∃ (A' B' X Y Ea Eb : Type) (_ : Fintype A') (_ : DecidableEq A') (_ : Fintype B')
    (_ : DecidableEq B') (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Ea) (_ : Fintype Eb)
    (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K), ∀ k, S.prob (a k) (b k) k = 1

/-- Weighted joint scores of LOSQC strategies. -/
def losqcSet (p : K → ℝ) (a : K → ιA → ℂ) (b : K → ιB → ℂ) : Set ℝ :=
  {s | ∃ (A₀ B₁ B₀ A₁ : Type) (_ : Fintype A₀) (_ : DecidableEq A₀) (_ : Fintype B₁)
    (_ : DecidableEq B₁) (_ : Fintype B₀) (_ : DecidableEq B₀) (_ : Fintype A₁)
    (_ : DecidableEq A₁) (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K),
      s = ∑ k, p k * S.prob (a k) (b k) k}

/-- Weighted joint scores of LOSCC strategies. -/
def losccSet (p : K → ℝ) (a : K → ιA → ℂ) (b : K → ιB → ℂ) : Set ℝ :=
  {s | ∃ (A' B' X Y Ea Eb : Type) (_ : Fintype A') (_ : DecidableEq A') (_ : Fintype B')
    (_ : DecidableEq B') (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Ea) (_ : Fintype Eb)
    (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K), s = ∑ k, p k * S.prob (a k) (b k) k}

/-- `Pr_LOSQC[S]` (`eq:optimal-LOSQC-strategy`): the supremum of `Σ_k p(k) Pr[both output k]`. -/
noncomputable def losqcValue (p : K → ℝ) (a : K → ιA → ℂ) (b : K → ιB → ℂ) : ℝ :=
  sSup (losqcSet p a b)

/-- `Pr_LOSCC[S]`. -/
noncomputable def losccValue (p : K → ℝ) (a : K → ιA → ℂ) (b : K → ιB → ℂ) : ℝ :=
  sSup (losccSet p a b)

end Models

/-! ### Perfect LOSCC discrimination separates Bob's pairs -/

section Reduction

variable {ι κ σ ε : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ]
  [Fintype ε]

omit [DecidableEq κ] in
theorem branch_psd (K : FiniteKrausInstrument ι κ σ ε) (x : σ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (K.branch x ρ).PosSemidef := by
  simp only [FiniteKrausInstrument.branch, krausMap_apply]
  exact posSemidef_sum _ fun e _ => hρ.mul_mul_conjTranspose_same _

omit [DecidableEq κ] in
theorem sum_re_trace_branch (K : FiniteKrausInstrument ι κ σ ε) (v : ι → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ x, (trace (K.branch x (pureState v))).re = 1 := by
  simp only [trace_branch]
  rw [sum_re_trace_effect, pureState, trace_vecMulVec, dotProduct_comm, hv, Complex.one_re]

theorem one_sub_effect_psd {J : Type} [Fintype J] [DecidableEq J] (P : FinitePOVM κ J) (j : J) :
    (1 - P.effect j).PosSemidef := by
  rw [← P.normalized, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
  exact posSemidef_sum _ fun k _ => P.positive k

end Reduction

variable {ιA ιB Θ I : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype Θ] [DecidableEq Θ] [Fintype I] [DecidableEq I]

/-- **Perfect LOSCC discrimination with `θ`-only states on Alice's side gives a separating
POVM** for Bob's ensemble (hence perfect classical broadcasting of it, by
`classicallyBroadcastable_iff`). -/
theorem hasSeparatingPOVM_of_LOSCC {α : Θ → ιA → ℂ} (hα : ∀ θ, star (α θ) ⬝ᵥ α θ = 1)
    {β : Θ → I → ιB → ℂ} (hβ : ∀ θ i, star (β θ i) ⬝ᵥ β θ i = 1)
    (h : LOSCCDistinguishable (fun k : Θ × I => α k.1) fun k => β k.1 k.2) :
    HasSeparatingPOVM fun θ i => pureState (β θ i) := by
  obtain ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, hS⟩ := h
  classical
  set P := instPOVM S.instB
  refine ⟨Y, inferInstance, P, fun θ y i j hij => ?_⟩
  -- Bob's outcome weights and Alice's conditional guesses
  set t : I → Y → ℝ := fun i y => (trace (P.effect y * pureState (β θ i))).re with ht
  set q : Y → Θ × I → ℝ := fun y k =>
    ∑ x, (trace ((S.alice x y).effect k * S.instA.branch x (pureState (α θ)))).re with hq
  have hpsdα : (pureState (α θ)).PosSemidef := posSemidef_vecMulVec_self_star _
  have hpsdβ : ∀ i, (pureState (β θ i)).PosSemidef := fun i => posSemidef_vecMulVec_self_star _
  have ht0 : ∀ i y, 0 ≤ t i y := fun i y => trace_mul_re_nonneg (P.positive y) (hpsdβ i)
  have ht1 : ∀ i, ∑ y, t i y = 1 := fun i => by
    rw [← sum_re_trace_branch S.instB _ (hβ θ i)]
    exact Finset.sum_congr rfl fun y _ => by rw [trace_branch]
  have hq0 : ∀ y k, 0 ≤ q y k := fun y k => Finset.sum_nonneg fun x _ =>
    trace_mul_re_nonneg ((S.alice x y).positive k) (branch_psd _ x hpsdα)
  have hq1 : ∀ y, ∑ k, q y k = 1 := fun y => by
    simp only [hq]
    rw [Finset.sum_comm]
    simp only [sum_re_trace_effect]
    exact sum_re_trace_branch S.instA _ (hα θ)
  have hqle : ∀ y k, q y k ≤ 1 := fun y k => by
    rw [← hq1 y]
    exact Finset.single_le_sum (fun k _ => hq0 y k) (Finset.mem_univ k)
  -- the joint success is at most `Σ_y t_y q_y`
  have hle : ∀ i, 1 ≤ ∑ y, t i y * q y (θ, i) := by
    intro i
    rw [← hS (θ, i)]
    simp only [LOSCCStrategy.prob, hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm (t i y)]
    refine mul_le_mul_of_nonneg_left ?_
      (trace_mul_re_nonneg ((S.alice x y).positive _) (branch_psd _ x hpsdα))
    have h1 := trace_mul_re_nonneg (one_sub_effect_psd (S.bob y x) (θ, i))
      (branch_psd S.instB y (hpsdβ i))
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, sub_nonneg] at h1
    simpa only [ht, trace_branch] using h1
  -- so `q_y(θ, i) = 1` wherever Bob's outcome `y` has positive weight
  have hone : ∀ i y, t i y ≠ 0 → q y (θ, i) = 1 := by
    intro i y hy
    have hsum : ∑ z, t i z * (1 - q z (θ, i)) ≤ 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht1 i]
      linarith [hle i]
    have hnn : ∀ z ∈ Finset.univ, 0 ≤ t i z * (1 - q z (θ, i)) :=
      fun z _ => mul_nonneg (ht0 i z) (sub_nonneg.mpr (hqle z _))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm hsum (Finset.sum_nonneg hnn)) y (Finset.mem_univ y)
    have := (mul_eq_zero.mp h0).resolve_left hy
    linarith
  have hre : ∀ k, (trace (P.effect y * pureState (β θ k)) : ℂ) = (t k y : ℂ) := fun k =>
    Complex.ext rfl (by
      simp [ht, trace_mul_im_eq_zero (P.positive y).isHermitian (hpsdβ k).isHermitian])
  show trace (P.effect y * pureState (β θ i)) * trace (P.effect y * pureState (β θ j)) = 0
  rw [hre i, hre j, ← Complex.ofReal_mul]
  norm_cast
  by_contra hne
  have hi := hone i y (left_ne_zero_of_mul hne)
  have hj := hone j y (right_ne_zero_of_mul hne)
  have hpair : q y (θ, i) + q y (θ, j) ≤ ∑ k, q y k := by
    rw [← Finset.sum_pair (show (θ, i) ≠ (θ, j) by simp [hij])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ => hq0 y k
  rw [hq1 y, hi, hj] at hpair
  norm_num at hpair

end NLQC.Core.Broadcast
