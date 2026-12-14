module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.LinearCombination
public import NLQC.Math.RandomLinearCode
public import NLQC.Math.RampCode

@[expose] public section

/-!
# Existence of constant-rate binary robust ramp codes
-/

namespace NLQC.Math

open Finset

/-! ### Exponential tail of the number of flips -/

/-- **Tail of the number of flips through an i.i.d. binary channel**: if every share of `c`
passes independently through `p` with both crossovers `≤ 2^{-E}`, at least `j` positions flip
with probability at most `2^M 2^{-E j}`. -/
theorem sum_prod_channel_le {M : ℕ} (p : Fin 2 → Fin 2 → ℝ) (hp0 : ∀ b t, 0 ≤ p b t)
    (hp1 : ∀ b, p b 0 + p b 1 = 1) {E : ℕ} (hpE : ∀ b, 1 - (1 / 2) ^ E ≤ p b b)
    (c : Fin M → Fin 2) (j : ℕ) :
    ∑ t : Fin M → Fin 2, (if j ≤ hammingDist t c then ∏ i, p (c i) (t i) else 0) ≤
      2 ^ M * (1 / 2) ^ (E * j) := by
  set lam : ℝ := 2 ^ E with hlam
  have hlam1 : 1 ≤ lam := one_le_pow₀ (by norm_num)
  have hlamE : lam * (1 / 2) ^ E = 1 := by rw [hlam, ← mul_pow]; norm_num
  set w : Fin 2 → Fin 2 → ℝ := fun b t => if t = b then 1 else lam with hw
  have hprodw : ∀ t : Fin M → Fin 2, ∏ i, w (c i) (t i) = lam ^ hammingDist t c := by
    intro t
    simp only [hw]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    rfl
  have hpt : ∀ t : Fin M → Fin 2, (if j ≤ hammingDist t c then ∏ i, p (c i) (t i) else 0) ≤
      (1 / 2) ^ (E * j) * ∏ i, (p (c i) (t i) * w (c i) (t i)) := by
    intro t
    have hP : 0 ≤ ∏ i, p (c i) (t i) := prod_nonneg fun i _ => hp0 _ _
    rw [prod_mul_distrib, hprodw]
    split_ifs with hj
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
      have h1 : (1 / 2 : ℝ) ^ (E * j) * lam ^ j = 1 := by
        rw [pow_mul, ← mul_pow, mul_comm, hlamE, one_pow]
      have h2 : 1 ≤ lam ^ n := one_le_pow₀ hlam1
      rw [hn, pow_add]
      calc ∏ i, p (c i) (t i) ≤ (∏ i, p (c i) (t i)) * lam ^ n := le_mul_of_one_le_right hP h2
        _ = (1 / 2 : ℝ) ^ (E * j) * ((∏ i, p (c i) (t i)) * (lam ^ j * lam ^ n)) := by
          linear_combination (-((∏ i, p (c i) (t i)) * lam ^ n)) * h1
    · exact mul_nonneg (pow_nonneg (by norm_num) _)
        (mul_nonneg hP (pow_nonneg (by linarith) _))
  have hwnn : ∀ b t, 0 ≤ w b t := by
    intro b t
    rw [hw]
    dsimp only
    split_ifs <;> linarith
  have hrow : ∀ b, ∑ t, p b t * w b t ≤ 2 := by
    intro b
    have hb := hpE b
    have hle : p b b ≤ 1 := by
      have := hp1 b
      have := hp0 b 0
      have := hp0 b 1
      fin_cases b <;> simp_all <;> linarith
    have hsum : ∑ t, p b t * w b t = p b b + lam * (1 - p b b) := by
      fin_cases b
      · simp [hw, Fin.sum_univ_two]
        linear_combination lam * hp1 0
      · simp [hw, Fin.sum_univ_two]
        linear_combination lam * hp1 1
    rw [hsum]
    have : lam * (1 - p b b) ≤ lam * (1 / 2) ^ E :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc ∑ t : Fin M → Fin 2, (if j ≤ hammingDist t c then ∏ i, p (c i) (t i) else 0)
      ≤ ∑ t : Fin M → Fin 2, (1 / 2) ^ (E * j) * ∏ i, (p (c i) (t i) * w (c i) (t i)) :=
        sum_le_sum fun t _ => hpt t
    _ = (1 / 2) ^ (E * j) * ∏ i, ∑ b, p (c i) b * w (c i) b := by
        rw [← mul_sum, Fintype.prod_sum (fun i b => p (c i) b * w (c i) b)]
    _ ≤ (1 / 2) ^ (E * j) * ∏ _i : Fin M, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun i _ => sum_nonneg fun b _ => mul_nonneg (hp0 _ _) (hwnn _ _))
          (fun i _ => hrow _)) (by positivity)
    _ = 2 ^ M * (1 / 2) ^ (E * j) := by rw [prod_const, card_univ, Fintype.card_fin, mul_comm]

/-- The output distribution of an i.i.d. channel is normalized. -/
theorem sum_prod_channel_eq_one {M : ℕ} (p : Fin 2 → Fin 2 → ℝ) (hp1 : ∀ b, p b 0 + p b 1 = 1)
    (c : Fin M → Fin 2) : ∑ t : Fin M → Fin 2, ∏ i, p (c i) (t i) = 1 := by
  rw [← Fintype.prod_sum (fun i b => p (c i) b)]
  exact prod_eq_one fun i _ => by rw [Fin.sum_univ_two]; exact hp1 _

/-! ### The coset code of a generator family -/

variable {k ℓ M : ℕ}

/-- The randomized coset encoder `enc(s, r) = Σ_j s_j G(inl j) + Σ_l r_l G(inr l)`. -/
def genEnc (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (s : Fin k → ZMod 2) (r : Fin ℓ → ZMod 2) :
    Fin M → ZMod 2 :=
  genWord G (Sum.elim s r)

theorem exists_nearest_genEnc (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (t : Fin M → ZMod 2) :
    ∃ sr ∈ (univ : Finset ((Fin k → ZMod 2) × (Fin ℓ → ZMod 2))),
      ∀ sr' ∈ (univ : Finset ((Fin k → ZMod 2) × (Fin ℓ → ZMod 2))),
        hammingDist t (genEnc G sr.1 sr.2) ≤ hammingDist t (genEnc G sr'.1 sr'.2) :=
  exists_min_image _ _ univ_nonempty

/-- The nearest-codeword decoder: the secret part of a codeword nearest to `t`. -/
noncomputable def genDec (G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2) (t : Fin M → ZMod 2) :
    Fin k → ZMod 2 :=
  (Classical.choose (exists_nearest_genEnc G t)).1

/-- **Decoding radius**: if the decoder errs on `t`, then `t` is more than `a / 2` away from
every codeword of the true secret. -/
theorem lt_two_mul_hammingDist_of_genDec_ne {a : ℕ} {G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2}
    (hG : IsGoodGen a G) {s : Fin k → ZMod 2} (r : Fin ℓ → ZMod 2) {t : Fin M → ZMod 2}
    (hdec : genDec G t ≠ s) : a < 2 * hammingDist t (genEnc G s r) := by
  obtain ⟨-, hmin⟩ := Classical.choose_spec (exists_nearest_genEnc G t)
  set sr := Classical.choose (exists_nearest_genEnc G t)
  have h1 := hmin (s, r) (mem_univ _)
  have hne : sr.1 ≠ s := hdec
  have hfar : a < hammingDist (genEnc G s r) (genEnc G sr.1 sr.2) := by
    rw [hammingDist_eq_hammingNorm, neg_add_eq_sub, genEnc, genEnc, ← genWord_sub]
    refine hG.1 _ fun h0 => hne ?_
    have := congrFun h0
    funext i
    have hi := this i
    simp only [Function.comp_apply, Pi.sub_apply, Sum.elim_inl, Pi.zero_apply] at hi
    exact sub_eq_zero.1 hi
  have htri := hammingDist_triangle (genEnc G s r) t (genEnc G sr.1 sr.2)
  rw [hammingDist_comm (genEnc G s r) t] at htri
  simp only at h1
  omega

/-- **The random columns span every coordinate set of size `≤ a`**: for `|T| ≤ a` every
`y` agrees on `T` with `Σ_l r_l G(inr l)` for some `r`. -/
theorem exists_genWord_eqOn {a : ℕ} {G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2} (hG : IsGoodGen a G)
    {T : Finset (Fin M)} (hT : T.card ≤ a) (y : Fin M → ZMod 2) :
    ∃ r : Fin ℓ → ZMod 2, ∀ i ∈ T, genWord G (Sum.elim 0 r) i = y i := by
  classical
  let v : Fin ℓ ⊕ {i // i ∉ T} → Fin M → ZMod 2 :=
    Sum.elim (fun l => G (Sum.inr l)) fun i j => if i.1 = j then 1 else 0
  have hnlt : ¬ Submodule.span (ZMod 2) (Set.range v) < ⊤ := by
    intro hlt
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    set u : Fin M → ZMod 2 := fun i => f fun j => if i = j then 1 else 0 with hu
    have hfv : ∀ z, f z = ∑ i, z i * u i := fun z => LinearMap.pi_apply_eq_sum_univ f z
    have hvk : ∀ c, f (v c) = 0 := fun c => hf (Submodule.subset_span ⟨c, rfl⟩)
    have hu0 : u ≠ 0 := by
      intro h0
      apply hf0
      refine LinearMap.ext fun z => ?_
      rw [hfv, h0]
      simp
    have huT : ∀ i ∉ T, u i = 0 := fun i hi => hvk (Sum.inr ⟨i, hi⟩)
    have hwt : hammingNorm u ≤ a := by
      refine le_trans (card_le_card fun i hi => ?_) hT
      by_contra hiT
      exact (mem_filter.1 hi).2 (huT i hiT)
    refine hG.2 u hu0 hwt (funext fun l => ?_)
    have h := hvk (Sum.inl l)
    rw [hfv] at h
    rw [dualHom_apply, Pi.zero_apply, ← h]
    exact sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1
    ((not_lt_top_iff.1 hnlt) ▸ Submodule.mem_top : y ∈ Submodule.span (ZMod 2) (Set.range v))
  refine ⟨fun l => c (Sum.inl l), fun i hi => ?_⟩
  have h2 : (∑ i' : {i // i ∉ T}, c (Sum.inr i') • v (Sum.inr i')) i = 0 := by
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i' _ => ?_
    have hne : i'.1 ≠ i := fun h => i'.2 (h ▸ hi)
    simp [v, hne]
  rw [← hc, Fintype.sum_sum_type, Pi.add_apply, h2, add_zero, genWord, Fintype.sum_sum_type]
  simp [v]

/-- **Privacy of the coset code**: for every set `T` of at most `a` positions the shares on `T`
have the same distribution for all secrets. -/
theorem genEnc_privacy {a : ℕ} {G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2} (hG : IsGoodGen a G)
    (s s' : Fin k → ZMod 2) {T : Finset (Fin M)} (hT : T.card ≤ a)
    (φ : (Fin M → ZMod 2) → ℝ) (hφ : ∀ c c', (∀ i ∈ T, c i = c' i) → φ c = φ c') :
    ∑ r, φ (genEnc G s r) = ∑ r, φ (genEnc G s' r) := by
  obtain ⟨r₀, hr₀⟩ := exists_genWord_eqOn hG hT (genWord G (Sum.elim (s' - s) 0))
  rw [← Equiv.sum_comp (Equiv.addRight r₀)]
  refine sum_congr rfl fun r _ => hφ _ _ fun i hi => ?_
  have e1 : Sum.elim s (r + r₀) = Sum.elim s r + Sum.elim (0 : Fin k → ZMod 2) r₀ := by
    funext j; cases j <;> simp
  have e2 : Sum.elim s' r = Sum.elim s r + Sum.elim (s' - s) (0 : Fin ℓ → ZMod 2) := by
    funext j; cases j <;> simp
  simp only [Equiv.coe_addRight, genEnc, e1, e2, genWord_add, Pi.add_apply]
  rw [hr₀ i hi]

/-- `IsRobustRampCode` is monotone in the error. -/
theorem IsRobustRampCode.of_le_error {m k : ℕ} {R : Type*} [Fintype R]
    {enc : (Fin k → Fin 2) → R → Fin m → Fin 2} {dec : (Fin m → Fin 2) → Fin k → Fin 2}
    {d : ℕ} {e η η' : ℝ} (h : IsRobustRampCode enc dec d e η) (hη : η ≤ η') :
    IsRobustRampCode enc dec d e η' :=
  ⟨fun p hp0 hp1 hpe s => le_trans (by linarith) (h.reconstruct p hp0 hp1 hpe s), h.privacy⟩

/-- **Reconstruction from a decoding radius**: if the decoder can err only on words at
distance `≥ j` from the codeword sent, then through every i.i.d. binary channel with both
crossovers `≤ 2^{-E}` it recovers every secret with probability at least `1 - 2^m 2^{-E j}`. -/
theorem reconstruct_of_le_hammingDist {m k : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    {enc : (Fin k → Fin 2) → R → Fin m → Fin 2} {dec : (Fin m → Fin 2) → Fin k → Fin 2}
    {j : ℕ} (hdec : ∀ s r t, dec t ≠ s → j ≤ hammingDist t (enc s r)) {E : ℕ}
    (p : Fin 2 → Fin 2 → ℝ) (hp0 : ∀ b t, 0 ≤ p b t) (hp1 : ∀ b, p b 0 + p b 1 = 1)
    (hpE : ∀ b, 1 - (1 / 2) ^ E ≤ p b b) (s : Fin k → Fin 2) :
    1 - 2 ^ m * (1 / 2) ^ (E * j) ≤ (Fintype.card R : ℝ)⁻¹ *
      ∑ r, ∑ t, if dec t = s then ∏ i, p (enc s r i) (t i) else 0 := by
  set η : ℝ := 2 ^ m * (1 / 2) ^ (E * j)
  have hrow : ∀ r, 1 - η ≤ ∑ t, if dec t = s then ∏ i, p (enc s r i) (t i) else 0 := by
    intro r
    have hsplit : (∑ t, if dec t = s then ∏ i, p (enc s r i) (t i) else 0) =
        1 - ∑ t, if dec t = s then 0 else ∏ i, p (enc s r i) (t i) := by
      rw [← sum_prod_channel_eq_one p hp1 (enc s r), ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by split_ifs <;> ring
    have hbad : ∀ t, (if dec t = s then 0 else ∏ i, p (enc s r i) (t i)) ≤
        if j ≤ hammingDist t (enc s r) then ∏ i, p (enc s r i) (t i) else 0 := by
      intro t
      have hP : 0 ≤ ∏ i, p (enc s r i) (t i) := prod_nonneg fun i _ => hp0 _ _
      by_cases hd : dec t = s
      · rw [ite_eq_left hd]
        split_ifs
        · exact hP
        · exact le_rfl
      · rw [ite_eq_right hd, ite_eq_left (hdec s r t hd)]
    have htail := sum_prod_channel_le p hp0 hp1 hpE (enc s r) j
    rw [hsplit]
    linarith [sum_le_sum fun t (_ : t ∈ univ) => hbad t]
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [le_inv_mul_iff₀ hR]
  calc (Fintype.card R : ℝ) * (1 - η) = ∑ _r : R, (1 - η) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun r _ => hrow r

/-- **The coset code of a good generator family is a robust ramp code**: privacy threshold
`a + 1`, crossover `2^{-E}`, error `2^M 2^{-E (a/2 + 1)}`. -/
theorem isRobustRampCode_genEnc {a : ℕ} {G : Fin k ⊕ Fin ℓ → Fin M → ZMod 2}
    (hG : IsGoodGen a G) (E : ℕ) :
    IsRobustRampCode (k := k) (m := M) (R := Fin ℓ → ZMod 2) (genEnc G) (genDec G) (a + 1)
      ((1 / 2) ^ E) (2 ^ M * (1 / 2) ^ (E * (a / 2 + 1))) := by
  refine ⟨fun p hp0 hp1 hpE s => reconstruct_of_le_hammingDist (fun s r t hd => ?_) p hp0 hp1
    hpE s, fun s s' T hT φ hφ => genEnc_privacy hG s s' (by omega) φ hφ⟩
  have h : a < 2 * hammingDist t (genEnc G s r) := lt_two_mul_hammingDist_of_genDec_ne hG r hd
  omega

/-- **Constant-rate binary robust ramp codes exist** (`c = 16`, `q = 16`, `E = 34`): for every
`k ≥ 1` a robust ramp code for `k`-bit secrets of length `16k`, privacy threshold `k + 1`,
crossover bound `2^{-34}` and error `2^{-k}`. -/
theorem hasRobustRampCodes_sixteen : HasRobustRampCodes 16 16 34 := by
  intro k hk
  have hM : 16 * k = 16 * k - 1 + 1 := by omega
  obtain ⟨G, hG⟩ : ∃ G : Fin k ⊕ Fin (7 * k) → Fin (16 * k - 1 + 1) → ZMod 2, IsGoodGen k G := by
    rw [← hM]
    exact exists_isGoodGen_sixteen hk
  refine ⟨16 * k - 1, k + 1, Fin (7 * k) → ZMod 2, inferInstance, inferInstance, inferInstance,
    genEnc G, genDec G, by omega, by omega, by omega, ?_⟩
  refine (isRobustRampCode_genEnc hG 34).of_le_error ?_
  rw [← hM]
  have hexp : 16 * k + k ≤ 34 * (k / 2 + 1) := by omega
  calc (2 : ℝ) ^ (16 * k) * (1 / 2) ^ (34 * (k / 2 + 1))
      ≤ 2 ^ (16 * k) * (1 / 2) ^ (16 * k + k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)
          (by positivity)
    _ = (1 / 2) ^ k := by
        rw [pow_add, ← mul_assoc, ← mul_pow]
        norm_num

end NLQC.Math
