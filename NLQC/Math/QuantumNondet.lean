module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import NLQC.Math.SupportRank
public import Mathlib.Algebra.BigOperators.Field
public import NLQC.Math.CeilLog

@[expose] public section

/-!
# Nondeterministic quantum communication complexity (de Wolf)
-/

namespace NLQC.Math

open Finset Matrix

/-- **A quantum communication protocol** from workspaces `WA`, `WB`: Alice or Bob sends `m`
qubits (an isometry from the speaker's workspace to a new workspace and the message), or sends
the one-qubit output. -/
inductive QCommProtocol (X Y : Type) : Type → Type → Type 1 where
  | aliceSend {WA WB : Type} (WA' : Type) [Fintype WA'] [DecidableEq WA'] (m : ℕ)
      (U : X → Matrix (WA' × (Fin m → Fin 2)) WA ℂ)
      (next : QCommProtocol X Y WA' ((Fin m → Fin 2) × WB)) : QCommProtocol X Y WA WB
  | bobSend {WA WB : Type} (WB' : Type) [Fintype WB'] [DecidableEq WB'] (m : ℕ)
      (V : Y → Matrix (WB' × (Fin m → Fin 2)) WB ℂ)
      (next : QCommProtocol X Y ((Fin m → Fin 2) × WA) WB') : QCommProtocol X Y WA WB
  | aliceOutput {WA WB : Type} (WA' : Type) [Fintype WA'] [DecidableEq WA']
      (U : X → Matrix (WA' × Fin 2) WA ℂ) : QCommProtocol X Y WA WB
  | bobOutput {WA WB : Type} (WB' : Type) [Fintype WB'] [DecidableEq WB']
      (V : Y → Matrix (WB' × Fin 2) WB ℂ) : QCommProtocol X Y WA WB

namespace QCommProtocol

variable {X Y : Type}

/-- The number of qubits sent. -/
def cost : {WA WB : Type} → QCommProtocol X Y WA WB → ℕ
  | _, _, aliceSend _ m _ next => m + cost next
  | _, _, bobSend _ m _ next => m + cost next
  | _, _, aliceOutput _ _ => 1
  | _, _, bobOutput _ _ => 1

/-- Every round is an isometry. -/
def Valid : {WA WB : Type} → [Fintype WA] → [Fintype WB] → [DecidableEq WA] →
    [DecidableEq WB] → QCommProtocol X Y WA WB → Prop
  | _, _, _, _, _, _, aliceSend _ _ U next => (∀ x, (U x)ᴴ * U x = 1) ∧ Valid next
  | _, _, _, _, _, _, bobSend _ _ V next => (∀ y, (V y)ᴴ * V y = 1) ∧ Valid next
  | _, _, _, _, _, _, aliceOutput _ U => ∀ x, (U x)ᴴ * U x = 1
  | _, _, _, _, _, _, bobOutput _ V => ∀ y, (V y)ᴴ * V y = 1

/-- **The probability of the output `1`** from the global state `ψ` on `W_A × W_B`. -/
noncomputable def accept : {WA WB : Type} → [Fintype WA] → [Fintype WB] →
    QCommProtocol X Y WA WB → X → Y → (WA → WB → ℂ) → ℝ
  | _, _, _, _, aliceSend _ _ U next, x, y, ψ =>
      accept next x y fun a' p => ∑ a, U x (a', p.1) a * ψ a p.2
  | _, _, _, _, bobSend _ _ V next, x, y, ψ =>
      accept next x y fun p b' => ∑ b, V y (b', p.1) b * ψ p.2 b
  | _, _, _, _, aliceOutput _ U, x, _, ψ =>
      ∑ a', ∑ b, Complex.normSq (∑ a, U x (a', 1) a * ψ a b)
  | _, _, _, _, bobOutput _ V, _, y, ψ =>
      ∑ a, ∑ b', Complex.normSq (∑ b, V y (b', 1) b * ψ a b)

/-- The protocol (from trivial workspaces in the state `|0⟩`) outputs `1` with positive
probability exactly on the `1`-inputs. -/
def AcceptsExactly (P : QCommProtocol X Y Unit Unit) (f : X → Y → Bool) : Prop :=
  P.Valid ∧ ∀ x y, f x y = true ↔ 0 < P.accept x y fun _ _ => 1

end QCommProtocol

open QCommProtocol

/-- **de Wolf's nondeterministic quantum communication complexity** `QNP^cc(f)`. -/
noncomputable def qnp {X Y : Type} (f : X → Y → Bool) : ℕ :=
  sInf {c | ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧ P.cost = c}

/-! ### The one-way protocol from a nondeterministic factorization -/

section OneWay

/-- A sum over `W` of a function supported on the range of an embedding `e : O ↪ W`. -/
theorem sum_eq_sum_embedding {O W M : Type*} [Fintype O] [Fintype W] [AddCommMonoid M]
    (e : O ↪ W) (g : W → M) (hg : ∀ w, (∀ o, e o ≠ w) → g w = 0) :
    ∑ w, g w = ∑ o, g (e o) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  intro w _ hw
  refine hg w fun o ho => hw ?_
  rw [← ho]; exact Finset.mem_map_of_mem e (Finset.mem_univ o)

/-- Push a vector on `O` forward along an embedding (zero off the range). -/
noncomputable def pushVec {O W : Type*} (e : O ↪ W) (v : O → ℂ) (w : W) : ℂ := by
  classical
  exact if h : ∃ o, e o = w then v h.choose else 0

theorem pushVec_apply {O W : Type*} (e : O ↪ W) (v : O → ℂ) (o : O) : pushVec e v (e o) = v o := by
  classical
  have h : ∃ o', e o' = e o := ⟨o, rfl⟩
  simp only [pushVec, h, ↓reduceDIte]
  rw [e.injective h.choose_spec]

theorem pushVec_of_not_mem {O W : Type*} (e : O ↪ W) (v : O → ℂ) {w : W} (hw : ∀ o, e o ≠ w) :
    pushVec e v w = 0 := by
  classical
  have h : ¬ ∃ o, e o = w := fun ⟨o, ho⟩ => hw o ho
  simp only [pushVec, h, ↓reduceDIte]

variable {X Y : Type} {r k : ℕ} (U : Matrix X (Fin r) ℂ) (V : Matrix (Fin r) Y ℂ)
  (e : Option (Fin r) ↪ (Fin k → Fin 2))

/-- The norm of Alice's row. -/
noncomputable def rowNorm (x : X) : ℝ := √(∑ i, Complex.normSq (U x i))

/-- The norm of Bob's column. -/
noncomputable def colNorm (y : Y) : ℝ := √(∑ i, Complex.normSq (V i y))

/-- Alice's state on `Option (Fin r)`: the normalized row, or the spare state `none` for a zero
row. -/
noncomputable def aliceVec (x : X) : Option (Fin r) → ℂ := fun o =>
  if rowNorm U x = 0 then (if o = none then 1 else 0) else
    match o with
    | none => 0
    | some i => U x i / (rowNorm U x : ℂ)

/-- Bob's test vector on `Option (Fin r)`: the normalized conjugate column (zero for a zero
column). -/
noncomputable def bobVec (y : Y) : Option (Fin r) → ℂ := fun o =>
  match o with
  | none => 0
  | some i => star (V i y) / (colNorm V y : ℂ)

theorem sum_normSq_div_eq {r : ℕ} (u : Fin r → ℂ) (h : √(∑ i, Complex.normSq (u i)) ≠ 0) :
    ∑ i, Complex.normSq (u i / (√(∑ i, Complex.normSq (u i)) : ℂ)) = 1 := by
  have h0 : 0 ≤ ∑ i, Complex.normSq (u i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hs : 0 < ∑ i, Complex.normSq (u i) := by
    rcases h0.eq_or_lt with h' | h'
    · exact absurd (by rw [← h', Real.sqrt_zero]) h
    · exact h'
  simp only [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt h0, ← Finset.sum_div]
  exact div_self hs.ne'

theorem sum_normSq_aliceVec (x : X) : ∑ o, Complex.normSq (aliceVec U x o) = 1 := by
  rw [Fintype.sum_option]
  by_cases h : rowNorm U x = 0
  · simp [aliceVec, h]
  · simp only [aliceVec, h, ↓reduceIte, map_zero, zero_add]
    exact sum_normSq_div_eq (U x) h

theorem sum_normSq_bobVec (y : Y) :
    ∑ o, Complex.normSq (bobVec V y o) = if colNorm V y = 0 then 0 else 1 := by
  rw [Fintype.sum_option]
  simp only [bobVec, map_zero, zero_add]
  split_ifs with h
  · simp only [h, Complex.ofReal_zero, div_zero, map_zero, Finset.sum_const_zero]
  · have e : ∀ i, star (V i y) = (fun i => star (V i y)) i := fun _ => rfl
    have hn : √(∑ i, Complex.normSq (star (V i y))) ≠ 0 := by
      simpa [colNorm, Complex.normSq_conj] using h
    have := sum_normSq_div_eq (fun i => star (V i y)) hn
    simpa [colNorm, Complex.normSq_conj] using this

/-- `⟨φ_y | ψ_x⟩ = M_{x,y} / (‖U_x‖ ‖V_y‖)`, and `0` on a zero row. -/
theorem inner_bobVec_aliceVec (x : X) (y : Y) :
    ∑ o, star (bobVec V y o) * aliceVec U x o =
      if rowNorm U x = 0 then 0 else (U * V) x y / ((rowNorm U x : ℂ) * (colNorm V y : ℂ)) := by
  rw [Fintype.sum_option]
  by_cases h : rowNorm U x = 0
  · simp [aliceVec, bobVec, h]
  · simp only [aliceVec, bobVec, h, ↓reduceIte, star_zero, zero_mul, zero_add, Matrix.mul_apply,
      star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Alice's state on `k` qubits. -/
noncomputable def aliceState (x : X) : (Fin k → Fin 2) → ℂ := pushVec e (aliceVec U x)

/-- Bob's test vector on `k` qubits. -/
noncomputable def bobState (y : Y) : (Fin k → Fin 2) → ℂ := pushVec e (bobVec V y)

theorem sum_push_mul (v w : Option (Fin r) → ℂ) :
    ∑ z, star (pushVec e v z) * pushVec e w z = ∑ o, star (v o) * w o := by
  rw [sum_eq_sum_embedding e _ (fun z hz => by simp [pushVec_of_not_mem e _ hz])]
  simp only [pushVec_apply]

theorem sum_normSq_push (v : Option (Fin r) → ℂ) :
    ∑ z, Complex.normSq (pushVec e v z) = ∑ o, Complex.normSq (v o) := by
  rw [sum_eq_sum_embedding e _ (fun z hz => by simp [pushVec_of_not_mem e _ hz])]
  simp only [pushVec_apply]

/-- Alice's message: prepare `|ψ_x⟩` and send it. -/
noncomputable def aliceMsg (x : X) : Matrix (Unit × (Fin k → Fin 2)) Unit ℂ :=
  fun p _ => aliceState U e x p.2

/-- Bob's output isometry: `|v⟩ ↦ (1 - P)|v⟩ ⊗ |0⟩ + P|v⟩ ⊗ |1⟩`, `P = |φ_y⟩⟨φ_y|`. -/
noncomputable def bobTest (y : Y) :
    Matrix (((Fin k → Fin 2) × Unit) × Fin 2) ((Fin k → Fin 2) × Unit) ℂ := fun p q =>
  if p.2 = 1 then bobState V e y p.1.1 * star (bobState V e y q.1)
  else (if p.1.1 = q.1 then 1 else 0) - bobState V e y p.1.1 * star (bobState V e y q.1)

theorem normSq_eq_star_mul (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

theorem isometry_aliceMsg (x : X) : (aliceMsg U e x)ᴴ * aliceMsg U e x = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, aliceMsg, Matrix.one_apply,
    Subsingleton.elim u u', ↓reduceIte, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton]
  have h := sum_normSq_push e (aliceVec U x)
  rw [sum_normSq_aliceVec] at h
  have h' : ((∑ z, Complex.normSq (aliceState U e x z) : ℝ) : ℂ) = 1 := by
    rw [aliceState, h]; simp
  rw [← h']
  push_cast
  exact Finset.sum_congr rfl fun z _ => (normSq_eq_star_mul _).symm

theorem bobState_zero_or (y : Y) :
    (∑ z, Complex.normSq (bobState V e y z) = 1) ∨ ∀ z, bobState V e y z = 0 := by
  have h := sum_normSq_push e (bobVec V y)
  rw [sum_normSq_bobVec] at h
  split_ifs at h with hc
  · right
    intro z
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z (_ : z ∈ Finset.univ) =>
      Complex.normSq_nonneg (bobState V e y z))).mp h z (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp hz
  · left; exact h

theorem isometry_bobTest (y : Y) : (bobTest V e y)ᴴ * bobTest V e y = 1 := by
  have hcases := bobState_zero_or V e y
  ext ⟨q, u⟩ ⟨q', u'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bobTest, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.isValue, show (0 : Fin 2) ≠ 1 from by decide, ↓reduceIte, Prod.mk.injEq,
    Subsingleton.elim u u', and_true]
  generalize bobState V e y = φ at hcases ⊢
  have key : ∀ z, star ((if z = q then (1 : ℂ) else 0) - φ z * star (φ q)) *
        ((if z = q' then 1 else 0) - φ z * star (φ q')) +
        star (φ z * star (φ q)) * (φ z * star (φ q')) =
      (if z = q then (if z = q' then 1 else 0) else 0) -
        (if z = q then φ z * star (φ q') else 0) -
        (if z = q' then star (φ z) * φ q else 0) +
        2 * (star (φ z) * φ z) * (φ q * star (φ q')) := by
    intro z
    split_ifs <;> simp only [star_sub, star_mul', star_star, star_one, star_zero] <;> ring
  rw [Finset.sum_congr rfl fun z _ => key z]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases hcases with h1 | h0
  · have hs : ∑ z, star (φ z) * φ z = 1 := by
      have : ((∑ z, Complex.normSq (φ z) : ℝ) : ℂ) = 1 := by rw [h1]; simp
      rw [← this]; push_cast
      exact Finset.sum_congr rfl fun z _ => (normSq_eq_star_mul _).symm
    rw [← Finset.mul_sum, hs]
    by_cases hq : q = q'
    · subst hq; simp only [↓reduceIte]; ring
    · simp only [hq, ↓reduceIte]; ring
  · simp only [h0, star_zero, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]

/-- **The one-way protocol**: Alice sends `|ψ_x⟩`, Bob tests `|φ_y⟩` and sends the outcome. -/
noncomputable def oneWay : QCommProtocol X Y Unit Unit :=
  .aliceSend Unit k (aliceMsg U e) (.bobOutput ((Fin k → Fin 2) × Unit) (bobTest V e))

theorem cost_oneWay : (oneWay U V e).cost = k + 1 := rfl

theorem accept_oneWay (x : X) (y : Y) :
    (oneWay U V e).accept x y (fun _ _ => 1) =
      (∑ z, Complex.normSq (bobState V e y z)) *
        Complex.normSq (∑ z, star (bobState V e y z) * aliceState U e x z) := by
  simp only [oneWay, accept, aliceMsg, bobTest, Finset.univ_unique, Finset.sum_singleton,
    mul_one, ↓reduceIte, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Complex.normSq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

theorem rowNorm_eq_zero {x : X} (h : rowNorm U x = 0) (i : Fin r) : U x i = 0 := by
  have h0 : 0 ≤ ∑ i, Complex.normSq (U x i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [rowNorm, Real.sqrt_eq_zero h0] at h
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => Complex.normSq_nonneg _)).mp h i (Finset.mem_univ _))

theorem colNorm_eq_zero {y : Y} (h : colNorm V y = 0) (i : Fin r) : V i y = 0 := by
  have h0 : 0 ≤ ∑ i, Complex.normSq (V i y) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [colNorm, Real.sqrt_eq_zero h0] at h
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => Complex.normSq_nonneg _)).mp h i (Finset.mem_univ _))

/-- **Acceptance**: the one-way protocol outputs `1` with positive probability iff
`(UV)_{x,y} ≠ 0`. -/
theorem accept_oneWay_pos_iff (x : X) (y : Y) :
    0 < (oneWay U V e).accept x y (fun _ _ => 1) ↔ (U * V) x y ≠ 0 := by
  rw [accept_oneWay, aliceState, bobState, sum_push_mul, sum_normSq_push, sum_normSq_bobVec,
    inner_bobVec_aliceVec]
  have hzero_row : rowNorm U x = 0 → (U * V) x y = 0 := fun h => by
    simp [Matrix.mul_apply, rowNorm_eq_zero U h]
  have hzero_col : colNorm V y = 0 → (U * V) x y = 0 := fun h => by
    simp [Matrix.mul_apply, colNorm_eq_zero V h]
  constructor
  · intro hpos hM
    split_ifs at hpos <;> simp_all
  · intro hM
    have hr : rowNorm U x ≠ 0 := fun h => hM (hzero_row h)
    have hc : colNorm V y ≠ 0 := fun h => hM (hzero_col h)
    simp only [hc, hr, ↓reduceIte, one_mul]
    refine Complex.normSq_pos.mpr (div_ne_zero hM (mul_ne_zero ?_ ?_))
    · exact_mod_cast hr
    · exact_mod_cast hc

end OneWay

section Bound

variable {X Y : Type} [Fintype Y]

/-- **A protocol of cost `⌈log₂(nrank(f) + 1)⌉ + 1`.** -/
theorem exists_qprotocol (f : X → Y → Bool) :
    ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧
      P.cost = Nat.clog 2 (nondetRank f + 1) + 1 := by
  obtain ⟨M, hM, hrank⟩ := exists_nondetRank f
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank M
  have hcard : Fintype.card (Option (Fin M.rank)) ≤
      Fintype.card (Fin (Nat.clog 2 (M.rank + 1)) → Fin 2) := by
    simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_fun]
    exact Nat.le_pow_clog one_lt_two _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨oneWay U V e, ⟨⟨isometry_aliceMsg U e, isometry_bobTest V e⟩, fun x y => ?_⟩, ?_⟩
  · rw [accept_oneWay_pos_iff, ← hUV]
    exact (hM x y).symm
  · rw [cost_oneWay, hrank]

/-- **de Wolf, the upper bound** (the direction used by Asadi–Culf–May):
`QNP(f) ≤ ⌈log₂ (nrank(f) + 1)⌉ + 1`. -/
theorem qnp_le_clog_nondetRank_succ_add_one (f : X → Y → Bool) :
    qnp f ≤ Nat.clog 2 (nondetRank f + 1) + 1 := by
  obtain ⟨P, hP, hc⟩ := exists_qprotocol f
  exact (Nat.sInf_le (s := {c | ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧
    P.cost = c}) ⟨P, hP, rfl⟩).trans (le_of_eq hc)

/-- `QNP(f) ≤ log₂ nrank(f) + 3` for `nrank(f) ≥ 1`. -/
theorem qnp_le_logb_nondetRank_add_three (f : X → Y → Bool) (h : 1 ≤ nondetRank f) :
    (qnp f : ℝ) ≤ Real.logb 2 (nondetRank f) + 3 := by
  have h1 := qnp_le_clog_nondetRank_succ_add_one f
  have h2 : Nat.clog 2 (nondetRank f + 1) ≤ Nat.clog 2 (nondetRank f) + 1 := by
    have := clog_mul_le_add 2 (nondetRank f) 2
    have h22 : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 one_lt_two
    have hm : Nat.clog 2 (nondetRank f + 1) ≤ Nat.clog 2 (nondetRank f * 2) :=
      Nat.clog_mono_right _ (by omega)
    omega
  have h3 := clog_lt_logb_add_one 2 h
  have h4 : (qnp f : ℝ) ≤ Nat.clog 2 (nondetRank f) + 2 := by exact_mod_cast (h1.trans (by omega))
  push_cast at h3
  linarith

end Bound

end NLQC.Math
