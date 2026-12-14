module

public import NLQC.Math.QuantumNondet
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# de Wolf's lower bound `QNP(f) ≥ ⌈log₂ nrank(f)⌉ + 1` and the exact value of `QNP`
-/

namespace NLQC.Math

open Finset Matrix Polynomial

/-! ### A product functional nonzero on finitely many nonzero matrices (de Wolf, Lemma 3.2) -/

section Separating

/-- Finitely many nonzero polynomials have a common non-root. -/
theorem exists_eval_ne_zero_of_family {K : Type*} [Fintype K] (p : K → ℂ[X])
    (hp : ∀ k, p k ≠ 0) : ∃ t : ℂ, ∀ k, (p k).eval t ≠ 0 := by
  classical
  have hQ : (∏ k, p k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hp k
  by_contra h
  push Not at h
  apply hQ
  apply Polynomial.eq_zero_of_infinite_isRoot
  have : {x | IsRoot (∏ k, p k) x} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := h t
    rw [IsRoot, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk
  rw [this]
  exact Set.infinite_univ

/-- **A separating product functional**: for finitely many nonzero matrices `Φ_k` there are
`α`, `β` with `αᵀ Φ_k β ≠ 0` for every `k`. -/
theorem exists_separating_bilinear {K WA WB : Type*} [Fintype K] [Fintype WA] [Fintype WB]
    (Φ : K → WA → WB → ℂ) (hΦ : ∀ k, Φ k ≠ 0) :
    ∃ (α : WA → ℂ) (β : WB → ℂ), ∀ k, ∑ a, ∑ b, α a * Φ k a b * β b ≠ 0 := by
  classical
  set nA := Fintype.card WA
  set eA := Fintype.equivFin WA
  set eB := Fintype.equivFin WB
  let ex : WA → WB → ℕ := fun a b => (eA a : ℕ) + nA * (eB b : ℕ)
  have hinj : ∀ a b a' b', ex a b = ex a' b' → a = a' ∧ b = b' := by
    intro a b a' b' h
    have ha := (eA a).isLt
    have ha' := (eA a').isLt
    have h1 : (eA a : ℕ) = eA a' := by
      have := congrArg (· % nA) h
      simp only [ex, Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    have hpos : 0 < nA := by omega
    have h2 : (eB b : ℕ) = eB b' := by
      have : nA * eB b = nA * eB b' := by simp only [ex] at h; omega
      exact Nat.eq_of_mul_eq_mul_left hpos this
    exact ⟨eA.injective (Fin.ext h1), eB.injective (Fin.ext h2)⟩
  let p : K → ℂ[X] := fun k => ∑ a, ∑ b, C (Φ k a b) * X ^ ex a b
  have hcoeff : ∀ k a b, (p k).coeff (ex a b) = Φ k a b := by
    intro k a b
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      exact ite_eq_right_iff.mpr fun h => absurd (hinj _ _ _ _ h).2.symm hb'
    · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      exact ite_eq_right_iff.mpr fun h => absurd (hinj _ _ _ _ h).1.symm ha'
    · simp
  have hp : ∀ k, p k ≠ 0 := by
    intro k hk
    apply hΦ k
    funext a b
    rw [← hcoeff k a b, hk, coeff_zero]
    rfl
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_family p hp
  refine ⟨fun a => t ^ (eA a : ℕ), fun b => t ^ (nA * (eB b : ℕ)), fun k => ?_⟩
  have e : (p k).eval t = ∑ a, ∑ b, t ^ (eA a : ℕ) * Φ k a b * t ^ (nA * (eB b : ℕ)) := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ex, pow_add]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [← e]
  exact ht k

/-- **de Wolf, Lemma 3.2**: if `Σ_i A_i(x) ⊗ B_i(y)` is the zero vector exactly on a set of
inputs, a matrix `Σ_i u_i(x) v_i(y)` with the same `|I|` terms vanishes exactly there. -/
theorem exists_separating_pair {I X Y WA WB : Type*} [Fintype I] [Fintype X] [Fintype Y]
    [Fintype WA] [Fintype WB] (A : I → X → WA → ℂ) (B : I → Y → WB → ℂ) :
    ∃ (α : WA → ℂ) (β : WB → ℂ), ∀ x y,
      ∑ i, (∑ a, α a * A i x a) * (∑ b, β b * B i y b) ≠ 0 ↔
        ∃ a b, ∑ i, A i x a * B i y b ≠ 0 := by
  classical
  let K := {q : X × Y // ∃ a b, ∑ i, A i q.1 a * B i q.2 b ≠ 0}
  let Φ : K → WA → WB → ℂ := fun q a b => ∑ i, A i q.1.1 a * B i q.1.2 b
  have hΦ : ∀ q, Φ q ≠ 0 := by
    intro q hq
    obtain ⟨a, b, hab⟩ := q.2
    exact hab (congrFun (congrFun hq a) b)
  obtain ⟨α, β, hαβ⟩ := exists_separating_bilinear Φ hΦ
  refine ⟨α, β, fun x y => ?_⟩
  have e : ∑ i, (∑ a, α a * A i x a) * (∑ b, β b * B i y b) =
      ∑ a, ∑ b, α a * (∑ i, A i x a * B i y b) * β b := by
    calc ∑ i, (∑ a, α a * A i x a) * (∑ b, β b * B i y b)
        = ∑ i, ∑ a, ∑ b, α a * A i x a * (β b * B i y b) := by
          simp only [Finset.sum_mul_sum]
      _ = ∑ a, ∑ i, ∑ b, α a * A i x a * (β b * B i y b) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, α a * A i x a * (β b * B i y b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h
    simp [hc]
  · intro h
    exact hαβ ⟨(x, y), h⟩

theorem exists_factor_sum_tensor {I X Y WA WB : Type*} [Fintype I] [Fintype X] [Fintype Y]
    [Fintype WA] [Fintype WB] (A : I → X → WA → ℂ) (B : I → Y → WB → ℂ) :
    ∃ (u : X → I → ℂ) (v : I → Y → ℂ), ∀ x y,
      ∑ i, u x i * v i y ≠ 0 ↔ ∃ a b, ∑ i, A i x a * B i y b ≠ 0 := by
  obtain ⟨α, β, h⟩ := exists_separating_pair A B
  exact ⟨fun x i => ∑ a, α a * A i x a, fun i y => ∑ b, β b * B i y b, h⟩

/-- **The separating factorization with a side constraint** (Bob's vectors never all vanish):
if `Σ_i A_i(x) ⊗ B_i(y₀) = 0` for every `x`, the vectors `u(x) ∈ ℂ^I` lie in a hyperplane. -/
theorem exists_factor_sum_tensor_left {I X Y WA WB : Type*} [Fintype I] [Fintype X]
    [Fintype Y] [Fintype WA] [Fintype WB] (A : I → X → WA → ℂ) (B : I → Y → WB → ℂ)
    (hB : ∀ y, ∃ i b, B i y b ≠ 0) :
    ∃ (u : X → I → ℂ) (v : I → Y → ℂ),
      (∀ x y, ∑ i, u x i * v i y ≠ 0 ↔ ∃ a b, ∑ i, A i x a * B i y b ≠ 0) ∧
      ∀ y₀, (∀ x, ∑ i, u x i * v i y₀ = 0) → ∃ l : I → ℂ, l ≠ 0 ∧ ∀ x, ∑ i, u x i * l i = 0 := by
  obtain ⟨α, β, h⟩ := exists_separating_pair A B
  refine ⟨fun x i => ∑ a, α a * A i x a, fun i y => ∑ b, β b * B i y b, h, fun y₀ hy₀ => ?_⟩
  obtain ⟨i₀, b₀, hb₀⟩ := hB y₀
  refine ⟨fun i => B i y₀ b₀, fun hl => hb₀ (congrFun hl i₀), fun x => ?_⟩
  have hz : ∀ a, ∑ i, A i x a * B i y₀ b₀ = 0 := by
    intro a
    by_contra hne
    exact (h x y₀).mpr ⟨a, b₀, hne⟩ (hy₀ x)
  calc ∑ i, (∑ a, α a * A i x a) * B i y₀ b₀
      = ∑ a, α a * ∑ i, A i x a * B i y₀ b₀ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hz]

/-- The mirror image of `exists_factor_sum_tensor_left` (Alice's vectors never all vanish). -/
theorem exists_factor_sum_tensor_right {I X Y WA WB : Type*} [Fintype I] [Fintype X]
    [Fintype Y] [Fintype WA] [Fintype WB] (A : I → X → WA → ℂ) (B : I → Y → WB → ℂ)
    (hA : ∀ x, ∃ i a, A i x a ≠ 0) :
    ∃ (u : X → I → ℂ) (v : I → Y → ℂ),
      (∀ x y, ∑ i, u x i * v i y ≠ 0 ↔ ∃ a b, ∑ i, A i x a * B i y b ≠ 0) ∧
      ∀ x₀, (∀ y, ∑ i, u x₀ i * v i y = 0) → ∃ l : I → ℂ, l ≠ 0 ∧ ∀ y, ∑ i, l i * v i y = 0 := by
  obtain ⟨α, β, h⟩ := exists_separating_pair A B
  refine ⟨fun x i => ∑ a, α a * A i x a, fun i y => ∑ b, β b * B i y b, h, fun x₀ hx₀ => ?_⟩
  obtain ⟨i₀, a₀, ha₀⟩ := hA x₀
  refine ⟨fun i => A i x₀ a₀, fun hl => ha₀ (congrFun hl i₀), fun y => ?_⟩
  have hz : ∀ b, ∑ i, A i x₀ a₀ * B i y b = 0 := by
    intro b
    by_contra hne
    exact (h x₀ y).mpr ⟨a₀, b, hne⟩ (hx₀ y)
  calc ∑ i, A i x₀ a₀ * ∑ b, β b * B i y b
      = ∑ b, β b * ∑ i, A i x₀ a₀ * B i y b := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hz]

end Separating

/-! ### The Yao–Kremer decomposition -/

section Decomposition

variable {X Y : Type}

/-- `0 < Σ_{a,b} |g(a, b)|²` iff some entry is nonzero. -/
theorem sum_sum_normSq_pos_iff {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℂ) :
    0 < ∑ a, ∑ b, Complex.normSq (g a b) ↔ ∃ a b, g a b ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    simp [hc] at h
  · rintro ⟨a, b, hab⟩
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
      ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun b _ => Complex.normSq_nonneg _)
        ⟨b, Finset.mem_univ _, Complex.normSq_pos.mpr hab⟩⟩

namespace QCommProtocol

theorem one_le_cost {WA WB : Type} (P : QCommProtocol X Y WA WB) : 1 ≤ P.cost := by
  induction P with
  | aliceSend _ m _ _ ih => simp only [cost]; omega
  | bobSend _ m _ _ ih => simp only [cost]; omega
  | aliceOutput => simp [cost]
  | bobOutput => simp [cost]

/-- **Yao–Kremer** (de Wolf, Lemmas 3.1 and 3.2): from a state with `|I|` product terms, a
protocol of cost `c` accepts with positive probability exactly where `Σ_{j ∈ J} u_{x j} v_{j y}`
is nonzero, for some `|J| ≤ |I| 2^{c-1}`. -/
theorem exists_factor_accept [Fintype X] [Fintype Y] {WA WB : Type}
    (P : QCommProtocol X Y WA WB) :
    ∀ [Fintype WA] [Fintype WB] (I : Type) [Fintype I] (A : I → X → WA → ℂ)
      (B : I → Y → WB → ℂ), ∃ (J : Type) (_ : Fintype J),
        Fintype.card J ≤ Fintype.card I * 2 ^ (P.cost - 1) ∧
        ∃ (u : X → J → ℂ) (v : J → Y → ℂ), ∀ x y,
          (0 < P.accept x y fun a b => ∑ i, A i x a * B i y b) ↔ ∑ j, u x j * v j y ≠ 0 := by
  induction P with
  | aliceSend WA' m U next ih =>
    intro _ _ I _ A B
    obtain ⟨J, _, hJ, u, v, huv⟩ := ih (I × (Fin m → Fin 2))
      (fun iq x a' => ∑ a, U x (a', iq.2) a * A iq.1 x a)
      (fun iq y p => if p.1 = iq.2 then B iq.1 y p.2 else 0)
    refine ⟨J, inferInstance, ?_, u, v, fun x y => ?_⟩
    · have h1 := one_le_cost next
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hJ
      simp only [cost]
      rw [show m + next.cost - 1 = m + (next.cost - 1) by omega, pow_add, ← mul_assoc]
      exact hJ
    · rw [← huv x y]
      simp only [accept]
      apply Eq.to_iff
      congr 2
      funext a' p
      rw [Fintype.sum_prod_type]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  | bobSend WB' m V next ih =>
    intro _ _ I _ A B
    obtain ⟨J, _, hJ, u, v, huv⟩ := ih (I × (Fin m → Fin 2))
      (fun iq x p => if p.1 = iq.2 then A iq.1 x p.2 else 0)
      (fun iq y b' => ∑ b, V y (b', iq.2) b * B iq.1 y b)
    refine ⟨J, inferInstance, ?_, u, v, fun x y => ?_⟩
    · have h1 := one_le_cost next
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hJ
      simp only [cost]
      rw [show m + next.cost - 1 = m + (next.cost - 1) by omega, pow_add, ← mul_assoc]
      exact hJ
    · rw [← huv x y]
      simp only [accept]
      apply Eq.to_iff
      congr 2
      funext p b'
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  | aliceOutput WA' U =>
    intro _ _ I _ A B
    obtain ⟨u, v, huv⟩ := exists_factor_sum_tensor
      (fun i x a' => ∑ a, U x (a', 1) a * A i x a) B
    refine ⟨I, inferInstance, by simp [cost], u, v, fun x y => ?_⟩
    rw [huv, accept, ← sum_sum_normSq_pos_iff]
    apply Eq.to_iff
    congr 1
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  | bobOutput WB' V =>
    intro _ _ I _ A B
    obtain ⟨u, v, huv⟩ := exists_factor_sum_tensor A
      (fun i y b' => ∑ b, V y (b', 1) b * B i y b)
    refine ⟨I, inferInstance, by simp [cost], u, v, fun x y => ?_⟩
    rw [huv, accept, ← sum_sum_normSq_pos_iff]
    apply Eq.to_iff
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

end QCommProtocol

open QCommProtocol

/-- **de Wolf's lower bound, rank form**: a protocol of cost `c` accepting exactly `f` gives
`nrank(f) ≤ 2^{c-1}`. -/
theorem nondetRank_le_two_pow_cost [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : QCommProtocol X Y Unit Unit} (hP : P.AcceptsExactly f) :
    nondetRank f ≤ 2 ^ (P.cost - 1) := by
  obtain ⟨J, _, hJ, u, v, huv⟩ := P.exists_factor_accept Unit (fun _ _ _ => 1) (fun _ _ _ => 1)
  let U : Matrix X J ℂ := Matrix.of u
  let V : Matrix J Y ℂ := Matrix.of v
  have hrep : NondetRepresents f (U * V) := by
    intro x y
    rw [hP.2 x y]
    have hs : (fun (a : Unit) (b : Unit) => ∑ _i : Unit, (1 : ℂ) * 1) = fun _ _ => 1 := by
      funext a b
      simp
    rw [hs] at huv
    rw [huv x y]
    rfl
  calc nondetRank f ≤ (U * V).rank := nondetRank_le hrep
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card J := Matrix.rank_le_card_width U
    _ ≤ 2 ^ (P.cost - 1) := by simpa using hJ

/-- **de Wolf's lower bound** for one protocol: `⌈log₂ nrank(f)⌉ + 1 ≤ cost`. -/
theorem clog_nondetRank_add_one_le_cost [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : QCommProtocol X Y Unit Unit} (hP : P.AcceptsExactly f) :
    Nat.clog 2 (nondetRank f) + 1 ≤ P.cost := by
  have h := Nat.clog_le_of_le_pow (nondetRank_le_two_pow_cost hP)
  have := P.one_le_cost
  omega

/-- The infimum defining `qnp` is attained (a protocol exists for finite `Y`). -/
theorem exists_qprotocol_cost_eq_qnp [Fintype Y] (f : X → Y → Bool) :
    ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧ P.cost = qnp f := by
  obtain ⟨P, hP, _⟩ := exists_qprotocol f
  exact Nat.sInf_mem (s := {c | ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧
    P.cost = c}) ⟨_, P, hP, rfl⟩

/-- **de Wolf, Theorem 3.3, lower bound**: `⌈log₂ nrank(f)⌉ + 1 ≤ QNP(f)`. -/
theorem clog_nondetRank_add_one_le_qnp [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    Nat.clog 2 (nondetRank f) + 1 ≤ qnp f := by
  obtain ⟨P, hP, hc⟩ := exists_qprotocol_cost_eq_qnp f
  rw [← hc]
  exact clog_nondetRank_add_one_le_cost hP

/-- `log₂ nrank(f) + 1 ≤ QNP(f)` (`nrank(f) ≥ 1`). -/
theorem logb_nondetRank_add_one_le_qnp [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (h : 1 ≤ nondetRank f) : Real.logb 2 (nondetRank f) + 1 ≤ qnp f := by
  have h1 := clog_nondetRank_add_one_le_qnp f
  have h2 : Real.logb 2 (nondetRank f) ≤ Nat.clog 2 (nondetRank f) := by
    have hp : (nondetRank f : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (nondetRank f) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.le_pow_clog one_lt_two _
    have hpos : (0 : ℝ) < nondetRank f := by exact_mod_cast h
    calc Real.logb 2 (nondetRank f) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 (nondetRank f) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hp
      _ = Nat.clog 2 (nondetRank f) := by rw [Real.logb_rpow (by norm_num) (by norm_num)]
  have h3 : ((Nat.clog 2 (nondetRank f) + 1 : ℕ) : ℝ) ≤ qnp f := by exact_mod_cast h1
  push_cast at h3
  linarith

end Decomposition

/-! ### A one-way protocol without spare basis state -/

section VecOneWay

variable {X Y : Type} {k : ℕ}

/-- Alice prepares `ψ_x` on `k` qubits and sends it. -/
noncomputable def prepMsg (ψ : X → (Fin k → Fin 2) → ℂ) (x : X) :
    Matrix (Unit × (Fin k → Fin 2)) Unit ℂ := fun p _ => ψ x p.2

/-- Bob's projective test `|v⟩ ↦ (1 - P)|v⟩ ⊗ |0⟩ + P|v⟩ ⊗ |1⟩`, `P = |φ_y⟩⟨φ_y|`. -/
noncomputable def projTest (φ : Y → (Fin k → Fin 2) → ℂ) (y : Y) :
    Matrix (((Fin k → Fin 2) × Unit) × Fin 2) ((Fin k → Fin 2) × Unit) ℂ := fun p q =>
  if p.2 = 1 then φ y p.1.1 * star (φ y q.1)
  else (if p.1.1 = q.1 then 1 else 0) - φ y p.1.1 * star (φ y q.1)

/-- **The one-way test protocol**: Alice sends `|ψ_x⟩`, Bob tests `|φ_y⟩` and sends the
outcome. -/
noncomputable def vecOneWay (ψ : X → (Fin k → Fin 2) → ℂ) (φ : Y → (Fin k → Fin 2) → ℂ) :
    QCommProtocol X Y Unit Unit :=
  .aliceSend Unit k (prepMsg ψ) (.bobOutput ((Fin k → Fin 2) × Unit) (projTest φ))

theorem cost_vecOneWay (ψ : X → (Fin k → Fin 2) → ℂ) (φ : Y → (Fin k → Fin 2) → ℂ) :
    (vecOneWay ψ φ).cost = k + 1 := rfl

theorem isometry_prepMsg {ψ : X → (Fin k → Fin 2) → ℂ} {x : X}
    (hψ : ∑ z, Complex.normSq (ψ x z) = 1) : (prepMsg ψ x)ᴴ * prepMsg ψ x = 1 := by
  ext u u'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prepMsg, Matrix.one_apply,
    Subsingleton.elim u u', ↓reduceIte, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton]
  have h' : ((∑ z, Complex.normSq (ψ x z) : ℝ) : ℂ) = 1 := by rw [hψ]; simp
  rw [← h']
  push_cast
  exact Finset.sum_congr rfl fun z _ => (normSq_eq_star_mul _).symm

theorem isometry_projTest {φ : Y → (Fin k → Fin 2) → ℂ} {y : Y}
    (hcases : (∑ z, Complex.normSq (φ y z) = 1) ∨ ∀ z, φ y z = 0) :
    (projTest φ y)ᴴ * projTest φ y = 1 := by
  ext ⟨q, u⟩ ⟨q', u'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, projTest, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
    Fin.isValue, show (0 : Fin 2) ≠ 1 from by decide, ↓reduceIte, Prod.mk.injEq,
    Subsingleton.elim u u', and_true]
  generalize φ y = φ at hcases ⊢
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

theorem accept_vecOneWay (ψ : X → (Fin k → Fin 2) → ℂ) (φ : Y → (Fin k → Fin 2) → ℂ)
    (x : X) (y : Y) :
    (vecOneWay ψ φ).accept x y (fun _ _ => 1) =
      (∑ z, Complex.normSq (φ y z)) * Complex.normSq (∑ z, star (φ y z) * ψ x z) := by
  simp only [vecOneWay, QCommProtocol.accept, prepMsg, projTest, Finset.univ_unique,
    Finset.sum_singleton, mul_one, ↓reduceIte, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Complex.normSq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

theorem sum_normSq_pushVec {O W : Type*} [Fintype O] [Fintype W] (e : O ↪ W) (v : O → ℂ) :
    ∑ z, Complex.normSq (pushVec e v z) = ∑ o, Complex.normSq (v o) := by
  rw [sum_eq_sum_embedding e _ (fun z hz => by simp [pushVec_of_not_mem e _ hz])]
  simp only [pushVec_apply]

theorem sum_star_pushVec_mul {O W : Type*} [Fintype O] [Fintype W] (e : O ↪ W)
    (v w : O → ℂ) : ∑ z, star (pushVec e v z) * pushVec e w z = ∑ o, star (v o) * w o := by
  rw [sum_eq_sum_embedding e _ (fun z hz => by simp [pushVec_of_not_mem e _ hz])]
  simp only [pushVec_apply]

/-- **A protocol of cost `⌈log₂ nrank(f)⌉ + 1` when `f` has no all-zero row**: Alice's
normalized rows need no spare basis state. -/
theorem exists_qprotocol_clog [Fintype Y] (f : X → Y → Bool)
    (hrow : ∀ x, ∃ y, f x y = true) :
    ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧
      P.cost = Nat.clog 2 (nondetRank f) + 1 := by
  obtain ⟨M, hM, hrank⟩ := exists_nondetRank f
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank M
  have hcard : Fintype.card (Fin M.rank) ≤
      Fintype.card (Fin (Nat.clog 2 M.rank) → Fin 2) := by
    simp only [Fintype.card_fin, Fintype.card_fun]
    exact Nat.le_pow_clog one_lt_two _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  set ψ : X → (Fin (Nat.clog 2 M.rank) → Fin 2) → ℂ :=
    fun x => pushVec e fun i => U x i / (rowNorm U x : ℂ)
  set φ : Y → (Fin (Nat.clog 2 M.rank) → Fin 2) → ℂ :=
    fun y => pushVec e fun i => star (V i y) / (colNorm V y : ℂ)
  have hrowNorm : ∀ x, rowNorm U x ≠ 0 := by
    intro x h
    obtain ⟨y, hy⟩ := hrow x
    have := (hM x y).mpr hy
    rw [hUV] at this
    exact this (by simp [Matrix.mul_apply, rowNorm_eq_zero U h])
  have hψ : ∀ x, ∑ z, Complex.normSq (ψ x z) = 1 := fun x => by
    simp only [ψ, sum_normSq_pushVec]
    exact sum_normSq_div_eq (U x) (hrowNorm x)
  have hφ : ∀ y, (∑ z, Complex.normSq (φ y z) = 1 ∧ colNorm V y ≠ 0) ∨
      (∀ z, φ y z = 0) ∧ colNorm V y = 0 := by
    intro y
    by_cases hc : colNorm V y = 0
    · right
      refine ⟨fun z => ?_, hc⟩
      simp only [φ, hc, Complex.ofReal_zero, div_zero]
      by_cases hz : ∃ o, e o = z
      · obtain ⟨o, rfl⟩ := hz
        rw [pushVec_apply]
      · exact pushVec_of_not_mem e _ fun o ho => hz ⟨o, ho⟩
    · left
      refine ⟨?_, hc⟩
      simp only [φ, sum_normSq_pushVec]
      have hn : √(∑ i, Complex.normSq (star (V i y))) ≠ 0 := by
        simpa [colNorm, Complex.normSq_conj] using hc
      have := sum_normSq_div_eq (fun i => star (V i y)) hn
      simpa [colNorm, Complex.normSq_conj] using this
  refine ⟨vecOneWay ψ φ, ⟨⟨fun x => isometry_prepMsg (hψ x), fun y => isometry_projTest ?_⟩,
    fun x y => ?_⟩, ?_⟩
  · rcases hφ y with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rw [← hM x y, accept_vecOneWay, congrFun (congrFun hUV x) y]
    have hin : ∑ z, star (φ y z) * ψ x z =
        (U * V) x y / ((rowNorm U x : ℂ) * (colNorm V y : ℂ)) := by
      simp only [φ, ψ]
      rw [sum_star_pushVec_mul]
      simp only [Matrix.mul_apply, Finset.sum_div, star_div₀, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_conj]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hin]
    rcases hφ y with ⟨h1, hc⟩ | ⟨h0, hc⟩
    · rw [h1, one_mul]
      constructor
      · intro hM0
        refine Complex.normSq_pos.mpr (div_ne_zero hM0 (mul_ne_zero ?_ ?_))
        · exact_mod_cast hrowNorm x
        · exact_mod_cast hc
      · intro h hM0
        rw [hM0, zero_div, map_zero] at h
        exact lt_irrefl 0 h
    · have hz : (U * V) x y = 0 := by simp [Matrix.mul_apply, colNorm_eq_zero V hc]
      simp [h0, hz]
  · rw [cost_vecOneWay, hrank]

end VecOneWay

/-! ### Swapping the roles of Alice and Bob -/

namespace QCommProtocol

variable {X Y : Type}

/-- **Swap the roles** of Alice and Bob. -/
def swap : {WA WB : Type} → QCommProtocol X Y WA WB → QCommProtocol Y X WB WA
  | _, _, aliceSend WA' m U next => bobSend WA' m U (swap next)
  | _, _, bobSend WB' m V next => aliceSend WB' m V (swap next)
  | _, _, aliceOutput WA' U => bobOutput WA' U
  | _, _, bobOutput WB' V => aliceOutput WB' V

theorem cost_swap {WA WB : Type} (P : QCommProtocol X Y WA WB) : P.swap.cost = P.cost := by
  induction P with
  | aliceSend _ m _ _ ih => simp only [swap, cost, ih]
  | bobSend _ m _ _ ih => simp only [swap, cost, ih]
  | aliceOutput => rfl
  | bobOutput => rfl

theorem valid_swap {WA WB : Type} (P : QCommProtocol X Y WA WB) :
    ∀ [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB], P.Valid → P.swap.Valid := by
  induction P with
  | aliceSend _ m _ _ ih => intro _ _ _ _ h; exact ⟨h.1, ih h.2⟩
  | bobSend _ m _ _ ih => intro _ _ _ _ h; exact ⟨h.1, ih h.2⟩
  | aliceOutput => intro _ _ _ _ h; exact h
  | bobOutput => intro _ _ _ _ h; exact h

theorem accept_swap {WA WB : Type} (P : QCommProtocol X Y WA WB) :
    ∀ [Fintype WA] [Fintype WB] (x : X) (y : Y) (ψ : WA → WB → ℂ),
      P.swap.accept y x (fun b a => ψ a b) = P.accept x y ψ := by
  induction P with
  | aliceSend _ m _ _ ih => intro _ _ x y ψ; exact ih x y _
  | bobSend _ m _ _ ih => intro _ _ x y ψ; exact ih x y _
  | aliceOutput => intro _ _ x y ψ; exact Finset.sum_comm
  | bobOutput => intro _ _ x y ψ; exact Finset.sum_comm

end QCommProtocol

/-- `nrank` is invariant under exchanging the inputs. -/
theorem nondetRank_swap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    nondetRank (fun y x => f x y) = nondetRank f := by
  apply le_antisymm
  · obtain ⟨M, hM, hr⟩ := exists_nondetRank f
    rw [← hr, ← Matrix.rank_transpose M]
    exact nondetRank_le fun y x => hM x y
  · obtain ⟨M, hM, hr⟩ := exists_nondetRank (fun y x => f x y)
    rw [← hr, ← Matrix.rank_transpose M]
    exact nondetRank_le fun x y => hM y x

/-- **de Wolf, Theorem 3.3, when `f` has no all-zero row**: `QNP(f) = ⌈log₂ nrank(f)⌉ + 1`. -/
theorem qnp_eq_clog_of_forall_exists_true {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hrow : ∀ x, ∃ y, f x y = true) :
    qnp f = Nat.clog 2 (nondetRank f) + 1 := by
  apply le_antisymm _ (clog_nondetRank_add_one_le_qnp f)
  obtain ⟨P, hP, hc⟩ := exists_qprotocol_clog f hrow
  exact (Nat.sInf_le (s := {c | ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧
    P.cost = c}) ⟨P, hP, rfl⟩).trans (le_of_eq hc)

/-- **de Wolf, Theorem 3.3, when `f` has no all-zero column**:
`QNP(f) = ⌈log₂ nrank(f)⌉ + 1` (Bob sends first). -/
theorem qnp_eq_clog_of_forall_exists_true' {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hcol : ∀ y, ∃ x, f x y = true) :
    qnp f = Nat.clog 2 (nondetRank f) + 1 := by
  apply le_antisymm _ (clog_nondetRank_add_one_le_qnp f)
  obtain ⟨P, hP, hc⟩ := exists_qprotocol_clog (fun y x => f x y) hcol
  have hP' : P.swap.AcceptsExactly f := by
    refine ⟨P.valid_swap hP.1, fun x y => ?_⟩
    rw [hP.2 y x]
    exact Iff.of_eq (congrArg (0 < ·) (P.accept_swap y x fun _ _ => 1)).symm
  rw [nondetRank_swap] at hc
  exact (Nat.sInf_le (s := {c | ∃ P : QCommProtocol X Y Unit Unit, P.AcceptsExactly f ∧
    P.cost = c}) ⟨P.swap, hP', rfl⟩).trans (le_of_eq ((P.cost_swap).trans hc))

/-! ### Cost-one protocols and the erratum -/

section CostOne

variable {X Y : Type}

/-- An isometry preserves `Σ |v|²`. -/
theorem sum_normSq_mulVec_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) (v : n → ℂ) :
    ∑ i, Complex.normSq (∑ j, U i j * v j) = ∑ j, Complex.normSq (v j) := by
  have key : ∀ j k, ∑ i, star (U i j) * U i k = (1 : Matrix n n ℂ) j k := fun j k => by
    rw [← hU, Matrix.mul_apply]
    rfl
  have h : ((∑ i, Complex.normSq (∑ j, U i j * v j) : ℝ) : ℂ) =
      ((∑ j, Complex.normSq (v j) : ℝ) : ℂ) := by
    push_cast
    simp only [normSq_eq_star_mul, star_sum, star_mul', Finset.sum_mul_sum]
    calc ∑ i, ∑ j, ∑ k, star (U i j) * star (v j) * (U i k * v k)
        = ∑ j, ∑ i, ∑ k, star (U i j) * star (v j) * (U i k * v k) := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, star (U i j) * star (v j) * (U i k * v k) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ k, star (v j) * v k * ∑ i, star (U i j) * U i k := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, star (v j) * v j := by
          simp only [key, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
  exact_mod_cast h

/-- **Cost-one protocols** (no qubit is sent before the output): from a product state, the
acceptance probability is `p(x) ‖β_y‖²` if Alice outputs and `‖α_x‖² q(y)` if Bob outputs. -/
theorem QCommProtocol.accept_of_cost_eq_one {WA WB : Type} (P : QCommProtocol X Y WA WB) :
    ∀ [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB], P.cost = 1 → P.Valid →
      ∀ (α : X → WA → ℂ) (β : Y → WB → ℂ),
        (∃ p : X → ℝ, ∀ x y, P.accept x y (fun a b => α x a * β y b) =
            p x * ∑ b, Complex.normSq (β y b)) ∨
        (∃ q : Y → ℝ, ∀ x y, P.accept x y (fun a b => α x a * β y b) =
            (∑ a, Complex.normSq (α x a)) * q y) := by
  induction P with
  | @aliceSend WA WB WA' _ _ m U next ih =>
    intro _ _ _ _ hc hV α β
    have h1 := next.one_le_cost
    simp only [QCommProtocol.cost] at hc
    obtain rfl : m = 0 := by omega
    have hc' : next.cost = 1 := by omega
    have hst : ∀ x y, (fun a' (p : (Fin 0 → Fin 2) × WB) =>
        ∑ a, U x (a', p.1) a * (α x a * β y p.2)) =
        fun a' p => (∑ a, U x (a', default) a * α x a) * β y p.2 := by
      intro x y
      funext a' p
      rw [Subsingleton.elim p.1 default, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hβ : ∀ y, ∑ p : (Fin 0 → Fin 2) × WB, Complex.normSq (β y p.2) =
        ∑ b, Complex.normSq (β y b) := fun y => by
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    have hα : ∀ x, ∑ a', Complex.normSq (∑ a, U x (a', default) a * α x a) =
        ∑ a, Complex.normSq (α x a) := fun x => by
      rw [← sum_normSq_mulVec_of_isometry (hV.1 x) (α x), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Fintype.sum_eq_single (default : Fin 0 → Fin 2)
        (fun p hp => absurd (Subsingleton.elim p default) hp)]
    rcases ih hc' hV.2 (fun x a' => ∑ a, U x (a', default) a * α x a)
      (fun y p => β y p.2) with ⟨p, hp⟩ | ⟨q, hq⟩
    · refine Or.inl ⟨p, fun x y => ?_⟩
      simp only [QCommProtocol.accept]
      rw [hst x y, hp, hβ]
    · refine Or.inr ⟨q, fun x y => ?_⟩
      simp only [QCommProtocol.accept]
      rw [hst x y, hq, hα]
  | @bobSend WA WB WB' _ _ m V next ih =>
    intro _ _ _ _ hc hV α β
    have h1 := next.one_le_cost
    simp only [QCommProtocol.cost] at hc
    obtain rfl : m = 0 := by omega
    have hc' : next.cost = 1 := by omega
    have hst : ∀ x y, (fun (p : (Fin 0 → Fin 2) × WA) b' =>
        ∑ b, V y (b', p.1) b * (α x p.2 * β y b)) =
        fun p b' => α x p.2 * ∑ b, V y (b', default) b * β y b := by
      intro x y
      funext p b'
      rw [Subsingleton.elim p.1 default, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hα : ∀ x, ∑ p : (Fin 0 → Fin 2) × WA, Complex.normSq (α x p.2) =
        ∑ a, Complex.normSq (α x a) := fun x => by
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    have hβ : ∀ y, ∑ b', Complex.normSq (∑ b, V y (b', default) b * β y b) =
        ∑ b, Complex.normSq (β y b) := fun y => by
      rw [← sum_normSq_mulVec_of_isometry (hV.1 y) (β y), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Fintype.sum_eq_single (default : Fin 0 → Fin 2)
        (fun p hp => absurd (Subsingleton.elim p default) hp)]
    rcases ih hc' hV.2 (fun x p => α x p.2)
      (fun y b' => ∑ b, V y (b', default) b * β y b) with ⟨p, hp⟩ | ⟨q, hq⟩
    · refine Or.inl ⟨p, fun x y => ?_⟩
      simp only [QCommProtocol.accept]
      rw [hst x y, hp, hβ]
    · refine Or.inr ⟨q, fun x y => ?_⟩
      simp only [QCommProtocol.accept]
      rw [hst x y, hq, hα]
  | aliceOutput WA' U =>
    intro _ _ _ _ _ _ α β
    refine Or.inl ⟨fun x => ∑ a', Complex.normSq (∑ a, U x (a', 1) a * α x a), fun x y => ?_⟩
    simp only [QCommProtocol.accept, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Complex.normSq_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  | bobOutput WB' V =>
    intro _ _ _ _ _ _ α β
    refine Or.inr ⟨fun y => ∑ b', Complex.normSq (∑ b, V y (b', 1) b * β y b), fun x y => ?_⟩
    simp only [QCommProtocol.accept, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [← Complex.normSq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring

/-- **A `1`-entry, an all-zero row and an all-zero column force two qubits.** -/
theorem two_le_cost_of_zero_row_col {f : X → Y → Bool} {P : QCommProtocol X Y Unit Unit}
    (hP : P.AcceptsExactly f) {x₀ x₁ : X} {y₀ y₁ : Y} (h1 : f x₁ y₁ = true)
    (hr : ∀ y, f x₀ y = false) (hc : ∀ x, f x y₀ = false) : 2 ≤ P.cost := by
  by_contra hlt
  have hc1 : P.cost = 1 := by have := P.one_le_cost; omega
  have hacc : ∀ x y, (0 < P.accept x y fun _ _ => 1) ↔ f x y = true := fun x y => (hP.2 x y).symm
  have hs : (fun (_ : Unit) (_ : Unit) => (1 : ℂ)) = fun a b =>
      (fun (_ : X) (_ : Unit) => (1 : ℂ)) x₁ a * (fun (_ : Y) (_ : Unit) => (1 : ℂ)) y₁ b := by
    funext a b; simp
  rcases P.accept_of_cost_eq_one hc1 hP.1 (fun _ _ => 1) (fun _ _ => 1) with ⟨p, hp⟩ | ⟨q, hq⟩
  · have e : ∀ x y, P.accept x y (fun _ _ => 1) = p x := fun x y => by
      rw [hs, hp]; simp
    have a1 := (hacc x₁ y₁).mpr h1
    have a2 := hacc x₁ y₀
    rw [e] at a1 a2
    rw [hc x₁] at a2
    exact absurd (a2.mp a1) (by simp)
  · have e : ∀ x y, P.accept x y (fun _ _ => 1) = q y := fun x y => by
      rw [hs, hq]; simp
    have a1 := (hacc x₁ y₁).mpr h1
    have a2 := hacc x₀ y₁
    rw [e] at a1 a2
    rw [hr y₁] at a2
    exact absurd (a2.mp a1) (by simp)

theorem two_le_qnp_of_zero_row_col [Fintype Y] {f : X → Y → Bool} {x₀ x₁ : X} {y₀ y₁ : Y}
    (h1 : f x₁ y₁ = true) (hr : ∀ y, f x₀ y = false) (hc : ∀ x, f x y₀ = false) :
    2 ≤ qnp f := by
  obtain ⟨P, hP, hcost⟩ := exists_qprotocol_cost_eq_qnp f
  rw [← hcost]
  exact two_le_cost_of_zero_row_col hP h1 hr hc

/-- `AND` on one bit each. -/
def andBit (x y : Bool) : Bool := x && y

theorem nondetRank_andBit : nondetRank andBit = 1 := by
  apply le_antisymm
  · let U : Matrix Bool (Fin 1) ℂ := Matrix.of fun x _ => if x then 1 else 0
    let V : Matrix (Fin 1) Bool ℂ := Matrix.of fun _ y => if y then 1 else 0
    have hrep : NondetRepresents andBit (U * V) := by
      intro x y
      cases x <;> cases y <;> simp [U, V, andBit, Matrix.mul_apply]
    calc nondetRank andBit ≤ (U * V).rank := nondetRank_le hrep
      _ ≤ U.rank := Matrix.rank_mul_le_left U V
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width U
      _ = 1 := Fintype.card_fin 1
  · obtain ⟨M, hM, hr⟩ := exists_nondetRank andBit
    rw [← hr, Nat.one_le_iff_ne_zero]
    intro h0
    have := (hM true true).mpr rfl
    rw [eq_zero_of_rank_eq_zero h0] at this
    exact this rfl

/-- **Erratum to de Wolf's Theorem 3.3 (as cited by Asadi–Culf–May, `thm:QNPandnrank`)**:
`QNP(AND) = 2` while `nrank(AND) = 1`, so `QNP ≠ ⌈log₂ nrank⌉ + 1 = 1`. -/
theorem qnp_andBit : qnp andBit = 2 := by
  apply le_antisymm
  · have := qnp_le_clog_nondetRank_succ_add_one andBit
    rw [nondetRank_andBit] at this
    have h2 : Nat.clog 2 (1 + 1) = 1 := by simpa using Nat.clog_pow 2 1 one_lt_two
    rw [h2] at this
    exact this
  · exact two_le_qnp_of_zero_row_col (x₀ := false) (x₁ := true) (y₀ := false) (y₁ := true)
      (by decide) (fun y => by simp [andBit]) (fun x => by simp [andBit])

theorem not_forall_qnp_eq_clog_nondetRank_add_one :
    ¬ ∀ f : Bool → Bool → Bool, qnp f = Nat.clog 2 (nondetRank f) + 1 := by
  intro h
  have := h andBit
  rw [qnp_andBit, nondetRank_andBit] at this
  simp at this

/-- **The two possible values**: `QNP(f) ∈ {⌈log₂ nrank⌉ + 1, ⌈log₂ (nrank + 1)⌉ + 1}`. -/
theorem qnp_eq_or [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    qnp f = Nat.clog 2 (nondetRank f) + 1 ∨ qnp f = Nat.clog 2 (nondetRank f + 1) + 1 := by
  have h1 := clog_nondetRank_add_one_le_qnp f
  have h2 := qnp_le_clog_nondetRank_succ_add_one f
  have h3 : Nat.clog 2 (nondetRank f + 1) ≤ Nat.clog 2 (nondetRank f) + 1 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
    have := Nat.le_pow_clog one_lt_two (nondetRank f)
    rcases Nat.eq_zero_or_pos (nondetRank f) with h | h
    · rw [h]; simp
    · have : 1 ≤ 2 ^ Nat.clog 2 (nondetRank f) := Nat.one_le_two_pow
      omega
  omega

end CostOne

/-! ### The exact value of `QNP` -/

section Exact

variable {X Y : Type}

/-- A matrix with a nonzero kernel vector has rank at most the width minus one. -/
theorem rank_add_one_le_card_of_mulVec_eq_zero {m J : Type*} [Fintype J] {U : Matrix m J ℂ}
    {l : J → ℂ} (hl : l ≠ 0) (h : ∀ x, ∑ j, U x j * l j = 0) : U.rank + 1 ≤ Fintype.card J := by
  have hk := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hk
  have hker : 1 ≤ Module.finrank ℂ (LinearMap.ker U.mulVecLin) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    apply hl
    have hmem : l ∈ LinearMap.ker U.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext x
      exact h x
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  unfold Matrix.rank
  omega

/-- A nonzero vector stays nonzero under an isometry. -/
theorem exists_isometry_apply_ne_zero {m n Z : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) {ψ : n → Z → ℂ} {a : n} {b : Z} (h : ψ a b ≠ 0) :
    ∃ i, ∑ j, U i j * ψ j b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := sum_normSq_mulVec_of_isometry hU (fun j => ψ j b)
  simp only [hcon, map_zero, Finset.sum_const_zero] at h1
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) =>
    Complex.normSq_nonneg (ψ j b)).mp h1.symm a (Finset.mem_univ _)
  exact h (Complex.normSq_eq_zero.mp this)

/-- **Yao–Kremer with a side constraint.** For a valid protocol from a state that is nonzero
on every input, the factorization of `exists_factor_accept` can be chosen so that, if the last
party is Alice, every all-zero column forces the rows `u(x)` into a hyperplane, and if it is
Bob, every all-zero row forces the columns `v(y)` into a hyperplane (the other party's part of
the global state never vanishes). -/
theorem QCommProtocol.exists_factor_accept_sided [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y] {WA WB : Type}
    (P : QCommProtocol X Y WA WB) :
    ∀ [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB], P.Valid →
      ∀ (I : Type) [Fintype I] (A : I → X → WA → ℂ) (B : I → Y → WB → ℂ),
        (∀ x y, ∃ a b, ∑ i, A i x a * B i y b ≠ 0) →
        ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ Fintype.card I * 2 ^ (P.cost - 1) ∧
          ∃ (u : X → J → ℂ) (v : J → Y → ℂ),
            (∀ x y, (0 < P.accept x y fun a b => ∑ i, A i x a * B i y b) ↔
              ∑ j, u x j * v j y ≠ 0) ∧
            ((∀ y₀, (∀ x, ∑ j, u x j * v j y₀ = 0) →
                ∃ l : J → ℂ, l ≠ 0 ∧ ∀ x, ∑ j, u x j * l j = 0) ∨
              (∀ x₀, (∀ y, ∑ j, u x₀ j * v j y = 0) →
                ∃ l : J → ℂ, l ≠ 0 ∧ ∀ y, ∑ j, l j * v j y = 0)) := by
  induction P with
  | @aliceSend WA WB WA' _ _ m U next ih =>
    intro _ _ _ _ hV I _ A B hne
    let A' : I × (Fin m → Fin 2) → X → WA' → ℂ :=
      fun iq x a' => ∑ a, U x (a', iq.2) a * A iq.1 x a
    let B' : I × (Fin m → Fin 2) → Y → (Fin m → Fin 2) × WB → ℂ :=
      fun iq y p => if p.1 = iq.2 then B iq.1 y p.2 else 0
    have hst : ∀ x y, (fun a' (p : (Fin m → Fin 2) × WB) =>
        ∑ a, U x (a', p.1) a * ∑ i, A i x a * B i y p.2) =
        fun a' p => ∑ iq, A' iq x a' * B' iq y p := by
      intro x y
      funext a' p
      rw [Fintype.sum_prod_type]
      simp only [A', B', mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
    have hne' : ∀ x y, ∃ a' p, ∑ iq, A' iq x a' * B' iq y p ≠ 0 := by
      intro x y
      obtain ⟨a, b, hab⟩ := hne x y
      obtain ⟨⟨a', q⟩, hq⟩ := exists_isometry_apply_ne_zero (hV.1 x)
        (ψ := fun a b => ∑ i, A i x a * B i y b) hab
      refine ⟨a', (q, b), ?_⟩
      rw [← congrFun (congrFun (hst x y) a') (q, b)]
      exact hq
    obtain ⟨J, _, hJ, u, v, huv, hside⟩ := ih hV.2 (I × (Fin m → Fin 2)) A' B' hne'
    refine ⟨J, inferInstance, ?_, u, v, fun x y => ?_, hside⟩
    · have h1 := one_le_cost next
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hJ
      simp only [cost]
      rw [show m + next.cost - 1 = m + (next.cost - 1) by omega, pow_add, ← mul_assoc]
      exact hJ
    · rw [← huv x y]
      simp only [accept]
      rw [hst x y]
  | @bobSend WA WB WB' _ _ m V next ih =>
    intro _ _ _ _ hV I _ A B hne
    let A' : I × (Fin m → Fin 2) → X → (Fin m → Fin 2) × WA → ℂ :=
      fun iq x p => if p.1 = iq.2 then A iq.1 x p.2 else 0
    let B' : I × (Fin m → Fin 2) → Y → WB' → ℂ :=
      fun iq y b' => ∑ b, V y (b', iq.2) b * B iq.1 y b
    have hst : ∀ x y, (fun (p : (Fin m → Fin 2) × WA) b' =>
        ∑ b, V y (b', p.1) b * ∑ i, A i x p.2 * B i y b) =
        fun p b' => ∑ iq, A' iq x p * B' iq y b' := by
      intro x y
      funext p b'
      rw [Fintype.sum_prod_type]
      simp only [A', B', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    have hne' : ∀ x y, ∃ p b', ∑ iq, A' iq x p * B' iq y b' ≠ 0 := by
      intro x y
      obtain ⟨a, b, hab⟩ := hne x y
      obtain ⟨⟨b', q⟩, hq⟩ := exists_isometry_apply_ne_zero (hV.1 y)
        (ψ := fun b a => ∑ i, A i x a * B i y b) hab
      refine ⟨(q, a), b', ?_⟩
      rw [← congrFun (congrFun (hst x y) (q, a)) b']
      exact hq
    obtain ⟨J, _, hJ, u, v, huv, hside⟩ := ih hV.2 (I × (Fin m → Fin 2)) A' B' hne'
    refine ⟨J, inferInstance, ?_, u, v, fun x y => ?_, hside⟩
    · have h1 := one_le_cost next
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hJ
      simp only [cost]
      rw [show m + next.cost - 1 = m + (next.cost - 1) by omega, pow_add, ← mul_assoc]
      exact hJ
    · rw [← huv x y]
      simp only [accept]
      rw [hst x y]
  | aliceOutput WA' U =>
    intro _ _ _ _ _ I _ A B hne
    have hB : ∀ y, ∃ i b, B i y b ≠ 0 := by
      intro y
      by_contra hcon
      push Not at hcon
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨a, b, hab⟩ := hne x y
      exact hab (by simp [hcon])
    obtain ⟨u, v, huv, hside⟩ := exists_factor_sum_tensor_left
      (fun i x a' => ∑ a, U x (a', 1) a * A i x a) B hB
    refine ⟨I, inferInstance, by simp [cost], u, v, fun x y => ?_, Or.inl hside⟩
    rw [huv, accept, ← sum_sum_normSq_pos_iff]
    apply Eq.to_iff
    congr 1
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  | bobOutput WB' V =>
    intro _ _ _ _ _ I _ A B hne
    have hA : ∀ x, ∃ i a, A i x a ≠ 0 := by
      intro x
      by_contra hcon
      push Not at hcon
      obtain ⟨y⟩ := ‹Nonempty Y›
      obtain ⟨a, b, hab⟩ := hne x y
      exact hab (by simp [hcon])
    obtain ⟨u, v, huv, hside⟩ := exists_factor_sum_tensor_right A
      (fun i y b' => ∑ b, V y (b', 1) b * B i y b) hA
    refine ⟨I, inferInstance, by simp [cost], u, v, fun x y => ?_, Or.inr hside⟩
    rw [huv, accept, ← sum_sum_normSq_pos_iff]
    apply Eq.to_iff
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The refined lower bound**: if `f` has an all-zero row and an all-zero column, every
protocol accepting exactly `f` has cost `≥ ⌈log₂ (nrank(f) + 1)⌉ + 1`. -/
theorem clog_nondetRank_succ_add_one_le_cost [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : QCommProtocol X Y Unit Unit} (hP : P.AcceptsExactly f) {x₀ : X} {y₀ : Y}
    (hr : ∀ y, f x₀ y = false) (hc : ∀ x, f x y₀ = false) :
    Nat.clog 2 (nondetRank f + 1) + 1 ≤ P.cost := by
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨J, _, hJ, u, v, huv, hside⟩ := P.exists_factor_accept_sided hP.1 Unit
    (fun _ _ _ => 1) (fun _ _ _ => 1) fun _ _ => ⟨(), (), by simp⟩
  have hs : (fun (a : Unit) (b : Unit) => ∑ _i : Unit, (1 : ℂ) * 1) = fun _ _ => 1 := by
    funext a b
    simp
  rw [hs] at huv
  have hf : ∀ x y, ∑ j, u x j * v j y ≠ 0 ↔ f x y = true := fun x y => by
    rw [← huv x y, hP.2 x y]
  let U : Matrix X J ℂ := Matrix.of u
  let V : Matrix J Y ℂ := Matrix.of v
  have hrep : NondetRepresents f (U * V) := fun x y => hf x y
  have hcard : nondetRank f + 1 ≤ Fintype.card J := by
    rcases hside with h | h
    · obtain ⟨l, hl, hU⟩ := h y₀ fun x => by
        by_contra hne
        have := (hf x y₀).mp hne
        rw [hc x] at this
        exact absurd this (by simp)
      have := rank_add_one_le_card_of_mulVec_eq_zero (U := U) hl hU
      have := (nondetRank_le hrep).trans (Matrix.rank_mul_le_left U V)
      omega
    · obtain ⟨l, hl, hV⟩ := h x₀ fun y => by
        by_contra hne
        have := (hf x₀ y).mp hne
        rw [hr y] at this
        exact absurd this (by simp)
      have h1 := rank_add_one_le_card_of_mulVec_eq_zero (U := Vᵀ) hl fun y => by
        rw [← hV y]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [Matrix.rank_transpose] at h1
      have := (nondetRank_le hrep).trans (Matrix.rank_mul_le_right U V)
      omega
  have h2 : nondetRank f + 1 ≤ 2 ^ (P.cost - 1) := hcard.trans (by simpa using hJ)
  have := Nat.clog_le_of_le_pow h2
  have := P.one_le_cost
  omega

/-- **The exact value with an all-zero row and an all-zero column**:
`QNP(f) = ⌈log₂ (nrank(f) + 1)⌉ + 1`. -/
theorem qnp_eq_clog_succ_of_zero_row_col [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {x₀ : X} {y₀ : Y} (hr : ∀ y, f x₀ y = false) (hc : ∀ x, f x y₀ = false) :
    qnp f = Nat.clog 2 (nondetRank f + 1) + 1 := by
  apply le_antisymm (qnp_le_clog_nondetRank_succ_add_one f)
  obtain ⟨P, hP, hcost⟩ := exists_qprotocol_cost_eq_qnp f
  rw [← hcost]
  exact clog_nondetRank_succ_add_one_le_cost hP hr hc

/-- **de Wolf's Theorem 3.3, corrected**: `QNP(f) = ⌈log₂ (nrank(f) + 1)⌉ + 1` if `f` has an
all-zero row and an all-zero column, and `QNP(f) = ⌈log₂ nrank(f)⌉ + 1` otherwise. -/
theorem qnp_eq_ite [Fintype X] [Fintype Y] (f : X → Y → Bool) [Decidable
    ((∃ x₀, ∀ y, f x₀ y = false) ∧ ∃ y₀, ∀ x, f x y₀ = false)] :
    qnp f = if (∃ x₀, ∀ y, f x₀ y = false) ∧ ∃ y₀, ∀ x, f x y₀ = false then
      Nat.clog 2 (nondetRank f + 1) + 1 else Nat.clog 2 (nondetRank f) + 1 := by
  split_ifs with h
  · obtain ⟨⟨x₀, hr⟩, ⟨y₀, hc⟩⟩ := h
    exact qnp_eq_clog_succ_of_zero_row_col hr hc
  · rw [not_and_or] at h
    rcases h with h | h
    · refine qnp_eq_clog_of_forall_exists_true f fun x => ?_
      by_contra hx
      push Not at hx
      exact h ⟨x, fun y => by simpa using hx y⟩
    · refine qnp_eq_clog_of_forall_exists_true' f fun y => ?_
      by_contra hy
      push Not at hy
      exact h ⟨y, fun x => by simpa using hy x⟩

end Exact

end NLQC.Math
