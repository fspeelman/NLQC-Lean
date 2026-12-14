module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Polynomial fingerprints and uniform random tables

* `polyHash p x c = Σ_i x_i c^i ∈ ZMod p` for a bit string `x`; two distinct strings of length
  `n` collide for at most `n` values of `c` (`card_polyHash_collision_le`, a nonzero polynomial
  of degree `< n` over the field `ZMod p`).
* `natBits ℓ m`: the `ℓ` low bits of `m`, injective on `m < 2^ℓ` (`natBits_injective`).
* A uniform random table `R : K → Bool` (law `(1/2)^{|K|}`): the value at one point is a fair
  bit (`sum_uniformTable_one`) and the values at two distinct points are independent fair bits
  (`sum_uniformTable_two`).
-/

namespace NLQC.Math

open Finset Polynomial

section PolyHash

variable {p : ℕ}

/-- The polynomial fingerprint `Σ_i x_i c^i` of a bit string. -/
def polyHash (p : ℕ) {n : ℕ} (x : Fin n → Bool) (c : ZMod p) : ZMod p :=
  ∑ i, (if x i then 1 else 0) * c ^ (i : ℕ)

/-- The difference polynomial `Σ_i (x_i - y_i) X^i`. -/
noncomputable def hashPoly (p : ℕ) {n : ℕ} (x y : Fin n → Bool) : (ZMod p)[X] :=
  ∑ i : Fin n, C ((if x i then 1 else 0) - (if y i then 1 else 0)) * X ^ (i : ℕ)

theorem eval_hashPoly {n : ℕ} (x y : Fin n → Bool) (c : ZMod p) :
    (hashPoly p x y).eval c = polyHash p x c - polyHash p y c := by
  simp only [hashPoly, polyHash, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coeff_hashPoly {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    (hashPoly p x y).coeff i = (if x i then 1 else 0) - (if y i then 1 else 0) := by
  simp only [hashPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
    simp [this]
  · simp

theorem hashPoly_ne_zero [Fact p.Prime] {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    hashPoly p x y ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h; push Not at h; exact hxy (funext h)
  intro h0
  have h := coeff_hashPoly (p := p) x y i
  rw [h0, coeff_zero] at h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  cases hx : x i <;> cases hy : y i
  · exact hi (hx.trans hy.symm)
  · rw [hx, hy] at h; simp only [Bool.false_eq_true, ↓reduceIte, zero_sub] at h
    exact h1 (neg_eq_zero.mp h.symm)
  · rw [hx, hy] at h; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at h
    exact h1 h.symm
  · exact hi (hx.trans hy.symm)

theorem natDegree_hashPoly_le [Fact p.Prime] {n : ℕ} (x y : Fin n → Bool) :
    (hashPoly p x y).natDegree ≤ n - 1 := by
  unfold hashPoly
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have := i.isLt
  omega

/-- **Collisions of the polynomial fingerprint**: distinct `n`-bit strings collide for at most
`n` of the `p` values of `c`. -/
theorem card_polyHash_collision_le [Fact p.Prime] {n : ℕ} {x y : Fin n → Bool} (hxy : x ≠ y) :
    (Finset.univ.filter fun c : ZMod p => polyHash p x c = polyHash p y c).card ≤ n := by
  classical
  have hP := hashPoly_ne_zero (p := p) hxy
  have hsub : (Finset.univ.filter fun c : ZMod p => polyHash p x c = polyHash p y c) ⊆
      (hashPoly p x y).roots.toFinset := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_hashPoly, hc, sub_self]
  calc _ ≤ (hashPoly p x y).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (hashPoly p x y).roots := Multiset.toFinset_card_le _
    _ ≤ (hashPoly p x y).natDegree := card_roots' _
    _ ≤ n := (natDegree_hashPoly_le x y).trans (Nat.sub_le n 1)

end PolyHash

section Bits

/-- The `ℓ` low bits of a natural number. -/
def natBits (ℓ m : ℕ) : Fin ℓ → Bool := fun j => m.testBit j

theorem natBits_injective {ℓ m m' : ℕ} (hm : m < 2 ^ ℓ) (hm' : m' < 2 ^ ℓ)
    (h : natBits ℓ m = natBits ℓ m') : m = m' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < ℓ
  · exact congrFun h ⟨j, hj⟩
  · push Not at hj
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right two_pos hj)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm' (Nat.pow_le_pow_right two_pos hj))]

end Bits

section Table

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The weight `(1/2)^{|K|}` of a table under the uniform law. -/
noncomputable def tableWeight (_R : K → Bool) : ℝ := ∏ _k : K, (1 / 2 : ℝ)

theorem sum_prod_bool (F : K → Bool → ℝ) :
    ∑ R : K → Bool, ∏ k, F k (R k) = ∏ k, (F k true + F k false) := by
  rw [← Fintype.prod_sum]
  simp only [Fintype.sum_bool]

/-- **One entry of a uniform table is a fair bit**: `𝔼_R G(R u) = (G 1 + G 0)/2`. -/
theorem sum_uniformTable_one (u : K) (G : Bool → ℝ) :
    ∑ R : K → Bool, tableWeight R * G (R u) = (G true + G false) / 2 := by
  have h : ∀ R : K → Bool, tableWeight R * G (R u) =
      ∏ k, (1 / 2 : ℝ) * (if k = u then G (R k) else 1) := by
    intro R
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ u]
    simp [tableWeight]
  simp only [h]
  rw [sum_prod_bool (fun k b => (1 / 2 : ℝ) * (if k = u then G b else 1))]
  have h2 : ∀ k, (1 / 2 : ℝ) * (if k = u then G true else 1) +
      (1 / 2 : ℝ) * (if k = u then G false else 1) =
        if k = u then (G true + G false) / 2 else 1 := by
    intro k; split_ifs <;> ring
  simp only [h2, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Two entries of a uniform table are independent fair bits**:
`𝔼_R G(R u, R v) = (Σ_{α,β} G α β)/4` for `u ≠ v`. -/
theorem sum_uniformTable_two {u v : K} (huv : u ≠ v) (G : Bool → Bool → ℝ) :
    ∑ R : K → Bool, tableWeight R * G (R u) (R v) =
      (G true true + G true false + G false true + G false false) / 4 := by
  have hind : ∀ α β : Bool, ∑ R : K → Bool, tableWeight R *
      ((if R u = α then 1 else 0) * (if R v = β then 1 else 0)) = 1 / 4 := by
    intro α β
    have h : ∀ R : K → Bool, tableWeight R *
        ((if R u = α then (1 : ℝ) else 0) * (if R v = β then 1 else 0)) =
        ∏ k, (1 / 2 : ℝ) * (if k = u then (if R k = α then 1 else 0)
          else if k = v then (if R k = β then 1 else 0) else 1) := by
      intro R
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      rw [Finset.prod_eq_one]
      · simp [huv.symm]
      · intro k hk
        simp only [Finset.mem_erase] at hk
        simp [hk.1, hk.2.1]
    simp only [h]
    rw [sum_prod_bool (fun k b => (1 / 2 : ℝ) * (if k = u then (if b = α then 1 else 0)
      else if k = v then (if b = β then 1 else 0) else 1))]
    have h2 : ∀ k, (1 / 2 : ℝ) * (if k = u then (if true = α then 1 else 0)
          else if k = v then (if true = β then 1 else 0) else 1) +
        (1 / 2 : ℝ) * (if k = u then (if false = α then 1 else 0)
          else if k = v then (if false = β then 1 else 0) else 1) =
        if k = u then 1 / 2 else if k = v then 1 / 2 else 1 := by
      intro k
      split_ifs <;> cases α <;> cases β <;> simp_all <;> norm_num
    simp only [h2]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), Finset.prod_eq_one]
    · simp [huv.symm]; norm_num
    · intro k hk
      simp only [Finset.mem_erase] at hk
      simp [hk.1, hk.2.1]
  have hG : ∀ R : K → Bool, tableWeight R * G (R u) (R v) =
      G true true * (tableWeight R * ((if R u = true then 1 else 0) *
        (if R v = true then 1 else 0))) +
      G true false * (tableWeight R * ((if R u = true then 1 else 0) *
        (if R v = false then 1 else 0))) +
      G false true * (tableWeight R * ((if R u = false then 1 else 0) *
        (if R v = true then 1 else 0))) +
      G false false * (tableWeight R * ((if R u = false then 1 else 0) *
        (if R v = false then 1 else 0))) := by
    intro R
    cases R u <;> cases R v <;> simp <;> ring
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hind]
  ring

omit [DecidableEq K] in
theorem tableWeight_nonneg (R : K → Bool) : 0 ≤ tableWeight R :=
  Finset.prod_nonneg fun _ _ => by norm_num

theorem sum_tableWeight : ∑ R : K → Bool, tableWeight R = 1 := by
  unfold tableWeight
  rw [sum_prod_bool (fun _ _ => (1 / 2 : ℝ))]
  norm_num

end Table

end NLQC.Math
