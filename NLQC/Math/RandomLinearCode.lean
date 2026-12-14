module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import NLQC.Math.RegularIncidence

@[expose] public section

/-!
# Random binary linear codes with a secret part: a counting existence proof
-/

namespace NLQC.Math

open Finset

/-! ### Volume of Hamming balls in `𝔽₂^M` -/

/-- Every nonzero element of `𝔽₂` is `1`. -/
theorem zmod_two_eq_one_of_ne_zero : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide

/-- **Hamming-ball estimate** (`p = 1/8`): the vectors of `𝔽₂^M` of weight at most `a`
number at most `8^M / 7^{M - a}`. -/
theorem card_hammingNorm_le_mul_pow_le (M a : ℕ) :
    #{w : Fin M → ZMod 2 | hammingNorm w ≤ a} * 7 ^ (M - a) ≤ 8 ^ M := by
  have hsum : ∑ w : Fin M → ZMod 2, ∏ i, (if w i = 0 then 7 else 1 : ℕ) = 8 ^ M := by
    have h := Fintype.prod_sum (fun (_ : Fin M) (b : ZMod 2) => if b = 0 then (7 : ℕ) else 1)
    rw [← h, prod_const, card_univ, Fintype.card_fin]
    rfl
  have hterm : ∀ w : Fin M → ZMod 2, hammingNorm w ≤ a →
      7 ^ (M - a) ≤ ∏ i, (if w i = 0 then 7 else 1 : ℕ) := by
    intro w hw
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    apply Nat.pow_le_pow_right (by norm_num)
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun i => w i = 0)
    rw [card_univ, Fintype.card_fin] at h
    have hn : hammingNorm w = #{i | ¬ w i = 0} := rfl
    omega
  calc #{w : Fin M → ZMod 2 | hammingNorm w ≤ a} * 7 ^ (M - a)
      = ∑ w ∈ univ.filter (fun w : Fin M → ZMod 2 => hammingNorm w ≤ a), 7 ^ (M - a) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ univ.filter (fun w : Fin M → ZMod 2 => hammingNorm w ≤ a),
          ∏ i, (if w i = 0 then 7 else 1 : ℕ) :=
        sum_le_sum fun w hw => hterm w (mem_filter.1 hw).2
    _ ≤ ∑ w : Fin M → ZMod 2, ∏ i, (if w i = 0 then 7 else 1 : ℕ) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = 8 ^ M := hsum

/-! ### Generator families -/

variable {k ℓ M : ℕ}

/-- The codeword `Σ_j x_j G_j` of the generator family `G` (columns `G j ∈ 𝔽₂^M`). -/
def genWord (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (x : Fin k ⊕ Fin ℓ → ZMod 2) :
    Fin M → ZMod 2 :=
  ∑ j, x j • G j

theorem genWord_add (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (x y : Fin k ⊕ Fin ℓ → ZMod 2) :
    genWord G (x + y) = genWord G x + genWord G y := by
  simp only [genWord, Pi.add_apply, add_smul, sum_add_distrib]

theorem genWord_sub (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (x y : Fin k ⊕ Fin ℓ → ZMod 2) :
    genWord G (x - y) = genWord G x - genWord G y := by
  simp only [genWord, Pi.sub_apply, sub_smul, sum_sub_distrib]

/-- `G ↦ Σ_j x_j G_j` as an additive homomorphism. -/
def genWordHom (x : Fin k ⊕ Fin ℓ → ZMod 2) :
    (Fin k ⊕ Fin ℓ → Fin M → ZMod 2) →+ (Fin M → ZMod 2) :=
  AddMonoidHom.mk' (fun G => genWord G x) fun G G' => by
    simp only [genWord, Pi.add_apply, smul_add, sum_add_distrib]

theorem genWordHom_apply (x : Fin k ⊕ Fin ℓ → ZMod 2) (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) :
    genWordHom x G = genWord G x := rfl

/-- For `x ≠ 0` every vector is the codeword of `x` for some generator family. -/
theorem genWordHom_surjective {x : Fin k ⊕ Fin ℓ → ZMod 2} (hx : x ≠ 0) :
    Function.Surjective (genWordHom (M := M) x) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hx
  intro w
  refine ⟨Pi.single j₀ w, ?_⟩
  rw [genWordHom_apply, genWord, Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj])
    (fun h => absurd (mem_univ _) h), Pi.single_eq_same, zmod_two_eq_one_of_ne_zero _ hj₀,
    one_smul]

/-- `G ↦ (Σ_i u_i G(inr l)_i)_l`: the inner products of `u` with the random columns. -/
def dualHom (u : Fin M → ZMod 2) : (Fin k ⊕ Fin ℓ → Fin M → ZMod 2) →+ (Fin ℓ → ZMod 2) :=
  AddMonoidHom.mk' (fun G l => ∑ i, u i * G (Sum.inr l) i) fun G G' => by
    funext l
    simp only [Pi.add_apply, mul_add, sum_add_distrib]

theorem dualHom_apply (u : Fin M → ZMod 2) (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (l : Fin ℓ) :
    dualHom u G l = ∑ i, u i * G (Sum.inr l) i := rfl

/-- For `u ≠ 0` the inner products with the random columns take every value. -/
theorem dualHom_surjective {u : Fin M → ZMod 2} (hu : u ≠ 0) :
    Function.Surjective (dualHom (k := k) (ℓ := ℓ) u) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu
  intro y
  refine ⟨Sum.elim 0 fun l => Pi.single i₀ (y l), funext fun l => ?_⟩
  rw [dualHom_apply, Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi])
    (fun h => absurd (mem_univ _) h)]
  simp [zmod_two_eq_one_of_ne_zero _ hi₀]

/-- **A good generator family** for threshold `a`: codewords with nonzero secret part have
weight `> a`, and no nonzero vector of weight `≤ a` is orthogonal to all random columns. -/
def IsGoodGen (a : ℕ) (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) : Prop :=
  (∀ x : Fin k ⊕ Fin ℓ → ZMod 2, x ∘ Sum.inl ≠ 0 → a < hammingNorm (genWord G x)) ∧
    ∀ u : Fin M → ZMod 2, u ≠ 0 → hammingNorm u ≤ a → dualHom u G ≠ 0

theorem card_fun_zmod_two (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

/-- **Existence of good generator families** (union bound): if
`V(M, a) (2^M + 2^{k+ℓ} 2^ℓ) < 2^{M+ℓ}`, with `V(M, a)` the number of vectors of weight
`≤ a`, some generator family is good. -/
theorem exists_isGoodGen {a : ℕ}
    (h : #{w : Fin M → ZMod 2 | hammingNorm w ≤ a} * (2 ^ M + 2 ^ (k + ℓ) * 2 ^ ℓ) <
      2 ^ (M + ℓ)) :
    ∃ G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2, IsGoodGen a G := by
  classical
  set L := (univ : Finset (Fin M → ZMod 2)).filter (fun w => hammingNorm w ≤ a) with hL
  set U := L.filter (· ≠ 0) with hU
  set X := (univ : Finset (Fin k ⊕ Fin ℓ → ZMod 2)).filter (fun x => x ∘ Sum.inl ≠ 0) with hX
  set N := Fintype.card (Fin k ⊕ Fin ℓ → Fin M → ZMod 2) with hN
  set bad1 := U.biUnion fun u => univ.filter fun G => dualHom u G = 0 with hbad1
  set bad2 := (X ×ˢ L).biUnion fun xw => univ.filter fun G => genWordHom xw.1 G = xw.2
    with hbad2
  have hℓ : Fintype.card (Fin ℓ → ZMod 2) = 2 ^ ℓ := by
    rw [card_fun_zmod_two, Fintype.card_fin]
  have hM : Fintype.card (Fin M → ZMod 2) = 2 ^ M := by
    rw [card_fun_zmod_two, Fintype.card_fin]
  have h1 : bad1.card * 2 ^ ℓ ≤ U.card * N := by
    calc bad1.card * 2 ^ ℓ
        ≤ (∑ u ∈ U, #{G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2 | dualHom u G = 0}) * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ u ∈ U, #{G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2 | dualHom u G = 0} * 2 ^ ℓ :=
          sum_mul _ _ _
      _ = ∑ _u ∈ U, N := sum_congr rfl fun u hu => by
          rw [← hℓ]
          exact card_fiber_mul_card_eq_of_surjective _
            (dualHom_surjective (mem_filter.1 hu).2) 0
      _ = U.card * N := by rw [sum_const, smul_eq_mul]
  have h2 : bad2.card * 2 ^ M ≤ (X.card * L.card) * N := by
    calc bad2.card * 2 ^ M
        ≤ (∑ xw ∈ X ×ˢ L,
            #{G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2 | genWordHom xw.1 G = xw.2}) * 2 ^ M :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ xw ∈ X ×ˢ L,
            #{G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2 | genWordHom xw.1 G = xw.2} * 2 ^ M :=
          sum_mul _ _ _
      _ = ∑ _xw ∈ X ×ˢ L, N := sum_congr rfl fun xw hxw => by
          rw [← hM]
          have hx : xw.1 ∘ Sum.inl ≠ 0 := (mem_filter.1 (mem_product.1 hxw).1).2
          have hx0 : xw.1 ≠ 0 := fun h0 => hx (by rw [h0]; rfl)
          exact card_fiber_mul_card_eq_of_surjective _ (genWordHom_surjective hx0) _
      _ = (X.card * L.card) * N := by rw [sum_const, smul_eq_mul, card_product]
  have hUL : U.card ≤ L.card := card_le_card (filter_subset _ _)
  have hXc : X.card ≤ 2 ^ (k + ℓ) := by
    calc X.card ≤ Fintype.card (Fin k ⊕ Fin ℓ → ZMod 2) := card_le_univ _
      _ = 2 ^ (k + ℓ) := by rw [card_fun_zmod_two, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin]
  have hNpos : 0 < N := Fintype.card_pos
  have hlt : (bad1 ∪ bad2).card < N := by
    have key : (bad1.card + bad2.card) * 2 ^ (M + ℓ) < N * 2 ^ (M + ℓ) := by
      calc (bad1.card + bad2.card) * 2 ^ (M + ℓ)
          = bad1.card * 2 ^ ℓ * 2 ^ M + bad2.card * 2 ^ M * 2 ^ ℓ := by ring
        _ ≤ U.card * N * 2 ^ M + (X.card * L.card) * N * 2 ^ ℓ := by gcongr
        _ ≤ L.card * N * 2 ^ M + (2 ^ (k + ℓ) * L.card) * N * 2 ^ ℓ := by gcongr
        _ = N * (L.card * (2 ^ M + 2 ^ (k + ℓ) * 2 ^ ℓ)) := by ring
        _ < N * 2 ^ (M + ℓ) := Nat.mul_lt_mul_of_pos_left h hNpos
    exact lt_of_le_of_lt (card_union_le _ _) (Nat.lt_of_mul_lt_mul_right key)
  obtain ⟨G, -, hG⟩ := exists_mem_notMem_of_card_lt_card
    (s := bad1 ∪ bad2) (t := univ) (by rw [card_univ]; exact hlt)
  refine ⟨G, fun x hx => ?_, fun u hu hwt h0 => ?_⟩
  · by_contra hle
    apply hG
    refine mem_union_right _ (mem_biUnion.2 ⟨(x, genWord G x), ?_, ?_⟩)
    · exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hx⟩,
        mem_filter.2 ⟨mem_univ _, not_lt.1 hle⟩⟩
    · exact mem_filter.2 ⟨mem_univ _, rfl⟩
  · apply hG
    exact mem_union_left _ (mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hwt⟩, hu⟩,
      mem_filter.2 ⟨mem_univ _, h0⟩⟩)

/-- **Good generator families with `M = 16k`, `ℓ = 7k`, `a = k`** for every `k ≥ 1`:
`V(16k, k) ≤ 2^{6k}` (from `V · 7^{15k} ≤ 8^{16k}` and `2^{42} ≤ 7^{15}`) and
`2^{6k} (2^{16k} + 2^{15k}) < 2^{23k}`. -/
theorem exists_isGoodGen_sixteen {k : ℕ} (hk : 1 ≤ k) :
    ∃ G : Fin k ⊕ Fin (7 * k) → Fin (16 * k) → ZMod 2, IsGoodGen k G := by
  apply exists_isGoodGen
  set V := #{w : Fin (16 * k) → ZMod 2 | hammingNorm w ≤ k}
  set t : ℕ := 2 ^ k with ht
  have ht2 : 2 ≤ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hvol := card_hammingNorm_le_mul_pow_le (16 * k) k
  have e1 : 16 * k - k = 15 * k := by omega
  rw [e1] at hvol
  have h7 : t ^ 42 ≤ 7 ^ (15 * k) := by
    have e5 : t ^ 42 = (2 ^ 42) ^ k := by rw [ht, ← pow_mul, ← pow_mul, mul_comm]
    rw [e5, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) k
  have h8 : (8 : ℕ) ^ (16 * k) = t ^ 6 * t ^ 42 := by
    rw [ht, ← pow_mul, ← pow_mul, ← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    ring_nf
  have hV : V ≤ t ^ 6 := by
    have h : V * t ^ 42 ≤ t ^ 6 * t ^ 42 :=
      (Nat.mul_le_mul_left V h7).trans (hvol.trans h8.le)
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  have e2 : (2 : ℕ) ^ (16 * k) = t ^ 16 := by rw [ht, ← pow_mul, mul_comm]
  have e3 : (2 : ℕ) ^ (k + 7 * k) * 2 ^ (7 * k) = t ^ 15 := by
    rw [ht, ← pow_add, ← pow_mul]; ring_nf
  have e4 : (2 : ℕ) ^ (16 * k + 7 * k) = t ^ 23 := by
    rw [ht, ← pow_mul]; ring_nf
  rw [e2, e3, e4]
  have h21 : t ^ 21 < t ^ 22 := Nat.pow_lt_pow_right ht2 (by norm_num)
  calc V * (t ^ 16 + t ^ 15) ≤ t ^ 6 * (t ^ 16 + t ^ 15) := Nat.mul_le_mul_right _ hV
    _ = t ^ 22 + t ^ 21 := by ring
    _ < t ^ 22 + t ^ 22 := by omega
    _ = 2 * t ^ 22 := by ring
    _ ≤ t * t ^ 22 := Nat.mul_le_mul_right _ ht2
    _ = t ^ 23 := by ring

end NLQC.Math
