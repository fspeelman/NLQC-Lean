module

public import NLQC.Core.Workspace.CommittedParallelStrategy

@[expose] public section

/-!
# The committed parallel BB84 protocol against a uniformly random basis function
-/

namespace NLQC.Core

open Matrix NLQC BoundedWorkspace DecoderScore CommittedBB84 LabelInstrument
open scoped Kronecker ComplexOrder

namespace CommittedParallelStrategy

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {m : ℕ}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

theorem branchAccept_nonneg (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m)
    (k : ℕ) (γ : ℝ) (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB) :
    0 ≤ S.branchAccept k γ z x y j l := by
  classical
  unfold branchAccept
  exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact S.outcomeProb_nonneg z x y j l v a b
    · exact le_rfl

theorem sum_branchAccept_le_one (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m)
    (k : ℕ) (γ : ℝ) (z : Fin m → Bool) (x : X) (y : Y) :
    ∑ j, ∑ l, S.branchAccept k γ z x y j l ≤ 1 := by
  classical
  rw [← S.sum_outcomeProb z x y]
  unfold branchAccept
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum
    fun v _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs
  · exact le_rfl
  · exact S.outcomeProb_nonneg z x y j l v a b

theorem acceptProb_nonneg [Fintype X] [Fintype Y]
    (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : 0 ≤ S.acceptProb k γ f := by
  rw [acceptProb_eq_branchAccept, inputAverage]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => S.branchAccept_nonneg k γ _ x y j l)

/-- **Acceptance probabilities are at most one.** -/
theorem acceptProb_le_one [Fintype X] [Fintype Y]
    (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : S.acceptProb k γ f ≤ 1 := by
  rw [acceptProb_eq_branchAccept, inputAverage]
  have h : ∑ x, ∑ y, ∑ j, ∑ l, S.branchAccept k γ (f (x, y)) x y j l ≤
      (Fintype.card X : ℝ) * Fintype.card Y := by
    calc ∑ x, ∑ y, ∑ j, ∑ l, S.branchAccept k γ (f (x, y)) x y j l ≤ ∑ _x : X, ∑ _y : Y, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            S.sum_branchAccept_le_one k γ _ x y
      _ = (Fintype.card X : ℝ) * Fintype.card Y := by simp
  rcases (show (0 : ℝ) ≤ (Fintype.card X : ℝ) * Fintype.card Y by positivity).eq_or_lt with
    h0 | hpos
  · rw [← h0, _root_.inv_zero, zero_mul]
    exact zero_le_one
  · rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h

theorem inputAverage_eq_sum_div [Fintype X] [Fintype Y] (u : X → Y → ℝ) :
    inputAverage u = (∑ i : X × Y, u i.1 i.2) / Fintype.card (X × Y) := by
  rw [inputAverage, Fintype.sum_prod_type, Fintype.card_prod, div_eq_inv_mul]
  push_cast
  rfl

/-- **`lem:uniform`, any register types** (`eq:bad-event-inclusion` and `eq:uniform`): for a
uniformly random `f : X × Y → {0,1}^m`, `0 ≤ γ ≤ 1/2`, `λ_γ ≤ 1`, `ε = λ_γ^k` and `δ > 0`,
`Pr_f[some attack has Pr[acc] > 2ε + 3δ] ≤ M_δ exp(-ε|X||Y|/3)`. -/
theorem labelFunctionProb_exists_acceptProb_gt_le [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype SA] [Fintype SB] [DecidableEq SA] [DecidableEq SB] {k : ℕ}
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (hlam : lambdaGamma γ ≤ 1) {dA dB : ℕ}
    (hdA : ∀ s, Fintype.card (KA s) * Fintype.card (MA s) ≤ dA)
    (hdB : ∀ s, Fintype.card (KB s) * Fintype.card (MB s) ≤ dB) {δ : ℝ} (hδ : 0 < δ) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → (Fin m → Bool) =>
        ∃ S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m,
          2 * lambdaGamma γ ^ k + 3 * δ < S.acceptProb k γ f) ≤
      labelNetBound X Y WA WB (Fin m → Fin 2) (Fin (Fintype.card WA ^ 2))
          (Fin (Fintype.card WB ^ 2)) (Finset (Fin m) × SA) (Finset (Fin m) × SB) dA dB δ *
        Real.exp (-(lambdaGamma γ ^ k * Fintype.card (X × Y) / 3)) := by
  classical
  refine le_trans (ParallelWorkspace.labelFunctionProb_mono fun f hf => ?_)
    (labelFunctionProb_exists_labelNetScore_gt_le (X := X) (Y := Y) (WA := WA) (WB := WB)
      (R := Fin m → Fin 2) (JA := Fin (Fintype.card WA ^ 2)) (JB := Fin (Fintype.card WB ^ 2))
      (KA := fun p : Finset (Fin m) × SA => KA p.2) (MA := fun p : Finset (Fin m) × SA => MA p.2)
      (KB := fun p : Finset (Fin m) × SB => KB p.2) (MB := fun p : Finset (Fin m) × SB => MB p.2)
      (s := committedGame KA MA KB MB k γ) (pow_nonneg (lambdaGamma_nonneg γ) k)
      (fun p => isLabelGameBound_committedGame hγ0 hγ hlam p) (fun s => hdA s.2)
      (fun s => hdB s.2) hδ)
  obtain ⟨S, hS⟩ := hf
  obtain ⟨gA, gB, wA, wB, hwA, hwB, hA, hB, hle⟩ := S.exists_reweight_normalForm k γ f
  set S' := S.reweight gA gB wA wB hwA hwB hA hB
  refine ⟨S'.toNetDesc, S'.isLabelNetCentre_toNetDesc, ?_⟩
  have h1 := S'.acceptProb_le_scoreF k γ f
  rw [scoreF, inputAverage_eq_sum_div] at h1
  exact lt_of_lt_of_le hS (hle.trans h1)

end CommittedParallelStrategy

/-! ### Budget `q` -/

theorem card_instrumentAtBudget_output (q : ℕ) (s : Fin (q + 1)) :
    Fintype.card (Fin (2 ^ (q - s))) * Fintype.card (Fin (2 ^ (s : ℕ))) = 2 ^ q := by
  rw [Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp s.isLt)]

/-- **Committed attacks at budget `q`**: input registers `Fin (2^q)`; after an outcome with
split `s ∈ {0, …, q}` the attacker keeps `Fin (2^(q - s))` and sends `Fin (2^s)`; `m` verifier
qubits; commitments, records and final POVMs unrestricted. -/
abbrev CommittedAtBudget (X Y : Type) (q m : ℕ) : Type 1 :=
  CommittedParallelStrategy X Y (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin (q + 1)) (Fin (q + 1))
    (fun s => Fin (2 ^ (q - s))) (fun s => Fin (2 ^ (s : ℕ))) (fun s => Fin (2 ^ (q - s)))
    (fun s => Fin (2 ^ (s : ℕ))) m

/-- **The committed net exponent** (`eq:netcount` with `Λ = ln(1 + 2/δ)`, `d = 2^q`,
`N = 2^n`): `2 · 2^m d² Λ + 2N (d² (m ln 2 + ln(q + 1)) + 2 d⁴ Λ)`. -/
noncomputable def committedNetExponent (n q m : ℕ) (δ : ℝ) : ℝ :=
  2 * 2 ^ m * ((2 : ℝ) ^ q) ^ 2 * Real.log (1 + 2 / δ) +
    2 * 2 ^ n * (((2 : ℝ) ^ q) ^ 2 * (m * Real.log 2 + Real.log (q + 1)) +
      2 * ((2 : ℝ) ^ q) ^ 4 * Real.log (1 + 2 / δ))

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **The committed net size at budget `q` is `exp(committedNetExponent)`.** -/
theorem labelNetBound_committedAtBudget_eq_exp {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    labelNetBound X Y (Fin (2 ^ q)) (Fin (2 ^ q)) (Fin m → Fin 2)
        (Fin (Fintype.card (Fin (2 ^ q)) ^ 2)) (Fin (Fintype.card (Fin (2 ^ q)) ^ 2))
        (Finset (Fin m) × Fin (q + 1)) (Finset (Fin m) × Fin (q + 1)) (2 ^ q) (2 ^ q) δ =
      Real.exp (committedNetExponent n q m δ) := by
  have hr : 0 < 1 + 2 / δ := by have := div_pos two_pos hδ; linarith
  have hS : (0 : ℝ) < ((2 ^ m * (q + 1) : ℕ) : ℝ) := by positivity
  unfold labelNetBound
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_finset, hX, hY]
  rw [← Real.exp_log hr, ← Real.exp_log hS]
  simp only [← Real.exp_nat_mul, ← Real.exp_add]
  rw [committedNetExponent]
  congr 1
  have hl : Real.log ((2 ^ m * (q + 1) : ℕ) : ℝ) = m * Real.log 2 + Real.log (q + 1) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [hl]
  push_cast
  ring

/-- **`lem:uniform` at budget `q`**: for `|X| = |Y| = 2^n`, `0 ≤ γ ≤ 1/2`, `λ_γ ≤ 1`,
`ε = λ_γ^k`, `δ > 0`: `Pr_f[∃ S, Pr[acc] > 2ε + 3δ] ≤ exp(committedNetExponent n q m δ -
ε 2^(2n)/3)`. -/
theorem labelFunctionProb_committedAtBudget_gt_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q m k : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hlam : CommittedBB84.lambdaGamma γ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ParallelWorkspace.labelFunctionProb (fun f : X × Y → (Fin m → Bool) =>
        ∃ S : CommittedAtBudget X Y q m,
          2 * CommittedBB84.lambdaGamma γ ^ k + 3 * δ < S.acceptProb k γ f) ≤
      Real.exp (committedNetExponent n q m δ -
        CommittedBB84.lambdaGamma γ ^ k * 2 ^ (2 * n) / 3) := by
  have h := CommittedParallelStrategy.labelFunctionProb_exists_acceptProb_gt_le (X := X) (Y := Y)
    (WA := Fin (2 ^ q)) (WB := Fin (2 ^ q)) (SA := Fin (q + 1)) (SB := Fin (q + 1))
    (KA := fun s => Fin (2 ^ (q - s))) (MA := fun s => Fin (2 ^ (s : ℕ)))
    (KB := fun s => Fin (2 ^ (q - s))) (MB := fun s => Fin (2 ^ (s : ℕ))) (m := m) (k := k)
    hγ0 hγ hlam (dA := 2 ^ q) (dB := 2 ^ q) (fun s => (card_instrumentAtBudget_output q s).le)
    (fun s => (card_instrumentAtBudget_output q s).le) hδ
  rw [labelNetBound_committedAtBudget_eq_exp hX hY q m hδ, ← Real.exp_add] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Fintype.card_prod, hX, hY]
  push_cast
  ring

end NLQC.Core
