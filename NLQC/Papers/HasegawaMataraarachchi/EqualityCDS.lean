module

public import NLQC.Papers.HasegawaMataraarachchi.RandomnessLowerBound
public import NLQC.Math.Fingerprint
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# Hasegawa–Mataraarachchi, Appendix A: a matching upper bound for equality
-/

namespace NLQC.Papers.HasegawaMataraarachchi

open Finset NLQC.Core NLQC.Math

variable (n p p' ℓ : ℕ) [Fact p.Prime] [Fact p'.Prime]

/-- The two-level fingerprint `w(x; c, c')`. -/
def fingerprint (x : Fin n → Bool) (c : ZMod p) (c' : ZMod p') : ZMod p' :=
  polyHash p' (natBits ℓ (polyHash p x c).val) c'

/-- The secret bit of `s ∈ Fin 2`. -/
def secretBit (s : Fin 2) : Bool := decide (s = 1)

/-- **The CDS protocol for equality** (`prop:eq-upper`). -/
@[reducible] noncomputable def eqCDS : CDS (Fin n → Bool) (Fin n → Bool) (Fin 2) where
  R := ZMod p × ZMod p' × (ZMod p' → Bool)
  MA := Bool
  MB := Bool
  shared r := (1 / p : ℝ) * (1 / p') * tableWeight r.2.2
  shared_nonneg r := mul_nonneg (by positivity) (tableWeight_nonneg _)
  shared_sum := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hp' : (p' : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p'.Prime).ne_zero
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, sum_tableWeight, mul_one,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  encA x s r a := if a = xor (secretBit s) (r.2.2 (fingerprint n p p' ℓ x r.1 r.2.1)) then 1 else 0
  encA_nonneg _ _ _ _ := by split_ifs <;> norm_num
  encA_sum x s r := by
    rw [Fintype.sum_bool]
    cases xor (secretBit s) (r.2.2 (fingerprint n p p' ℓ x r.1 r.2.1)) <;> simp
  encB y r b := if b = r.2.2 (fingerprint n p p' ℓ y r.1 r.2.1) then 1 else 0
  encB_nonneg _ _ _ := by split_ifs <;> norm_num
  encB_sum y r := by
    rw [Fintype.sum_bool]
    cases r.2.2 (fingerprint n p p' ℓ y r.1 r.2.1) <;> simp

/-- **Perfect correctness**: equal inputs have equal fingerprints. -/
theorem eqCDS_correct : (eqCDS n p p' ℓ).Correct (eqFn n) 0 := by
  intro x y hf
  have hxy : x = y := by simpa [eqFn] using hf
  subst hxy
  refine ⟨fun m => if xor m.1 m.2 then 1 else 0, fun s => le_of_eq ?_⟩
  rw [sub_zero]
  symm
  unfold CDS.successProb CDS.transcript
  have hsplit : ∀ m : Bool × Bool, (if (if xor m.1 m.2 then (1 : Fin 2) else 0) = s then
      ∑ r, (eqCDS n p p' ℓ).shared r * (eqCDS n p p' ℓ).encA x s r m.1 *
        (eqCDS n p p' ℓ).encB x r m.2 else 0) =
      ∑ r, (if (if xor m.1 m.2 then (1 : Fin 2) else 0) = s then
        (eqCDS n p p' ℓ).shared r * (eqCDS n p p' ℓ).encA x s r m.1 *
          (eqCDS n p p' ℓ).encB x r m.2 else 0) := fun m => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_comm, ← (eqCDS n p p' ℓ).shared_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change ∑ m : Bool × Bool, (if (if xor m.1 m.2 then (1 : Fin 2) else 0) = s then
      (1 / p : ℝ) * (1 / p') * tableWeight r.2.2 *
        (if m.1 = xor (secretBit s) (r.2.2 (fingerprint n p p' ℓ x r.1 r.2.1)) then 1 else 0) *
        (if m.2 = r.2.2 (fingerprint n p p' ℓ x r.1 r.2.1) then 1 else 0) else 0) =
    (1 / p : ℝ) * (1 / p') * tableWeight r.2.2
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  fin_cases s <;> cases r.2.2 (fingerprint n p p' ℓ x r.1 r.2.1) <;> simp [secretBit]

/-- **The collision probability** of the fingerprint: `≤ n/p + ℓ/p'` for `x ≠ y` and
`p ≤ 2^ℓ`. -/
theorem fingerprint_collision_le (hpℓ : p ≤ 2 ^ ℓ) {x y : Fin n → Bool} (hxy : x ≠ y) :
    ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
      (if fingerprint n p p' ℓ x c c' = fingerprint n p p' ℓ y c c' then 1 else 0) ≤
        n / p + ℓ / p' := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (0 : ℝ) < p' := by exact_mod_cast (Fact.out : p'.Prime).pos
  have hinner : ∀ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
      (if fingerprint n p p' ℓ x c c' = fingerprint n p p' ℓ y c c' then 1 else 0) ≤
        (1 / p) * (if polyHash p x c = polyHash p y c then (1 : ℝ) else (ℓ : ℝ) / p') := by
    intro c
    rw [← Finset.mul_sum, Finset.sum_boole, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h
    · rw [div_mul_eq_mul_div, one_mul, div_le_one hp']
      have := Finset.card_le_univ (Finset.univ.filter fun c' : ZMod p' =>
        fingerprint n p p' ℓ x c c' = fingerprint n p p' ℓ y c c')
      rw [ZMod.card] at this
      exact_mod_cast this
    · have hbits : natBits ℓ (polyHash p x c).val ≠ natBits ℓ (polyHash p y c).val := by
        intro hb
        exact h (ZMod.val_injective p (natBits_injective
          (lt_of_lt_of_le (ZMod.val_lt _) hpℓ) (lt_of_lt_of_le (ZMod.val_lt _) hpℓ) hb))
      have hc := card_polyHash_collision_le (p := p') hbits
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hp'.le
  refine (Finset.sum_le_sum fun c _ => hinner c).trans ?_
  rw [← Finset.mul_sum]
  have hsplit : ∑ c : ZMod p,
      (if polyHash p x c = polyHash p y c then (1 : ℝ) else (ℓ : ℝ) / p') ≤
      n + p * (ℓ / p') := by
    have e : ∀ c : ZMod p,
        (if polyHash p x c = polyHash p y c then (1 : ℝ) else (ℓ : ℝ) / p') ≤
        (if polyHash p x c = polyHash p y c then 1 else 0) + (ℓ : ℝ) / p' := fun c => by
      split_ifs
      · have : (0 : ℝ) ≤ ℓ / p' := by positivity
        linarith
      · simp
    refine (Finset.sum_le_sum fun c _ => e c).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have := card_polyHash_collision_le (p := p) hxy
    have h' : ((Finset.univ.filter fun c : ZMod p => polyHash p x c = polyHash p y c).card : ℝ)
        ≤ n := by exact_mod_cast this
    linarith
  calc 1 / (p : ℝ) * ∑ c : ZMod p,
        (if polyHash p x c = polyHash p y c then (1 : ℝ) else (ℓ : ℝ) / p')
      ≤ 1 / p * (n + p * (ℓ / p')) := mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = n / p + ℓ / p' := by field_simp

/-- The transcript as an average over the hash keys of the table average. -/
theorem eqCDS_transcript (x y : Fin n → Bool) (s : Fin 2) (a b : Bool) :
    (eqCDS n p p' ℓ).transcript x y s (a, b) = ∑ c : ZMod p, ∑ c' : ZMod p',
      (1 / p : ℝ) * (1 / p') * ∑ R : ZMod p' → Bool, tableWeight R *
        ((if a = xor (secretBit s) (R (fingerprint n p p' ℓ x c c')) then 1 else 0) *
          (if b = R (fingerprint n p p' ℓ y c c') then 1 else 0)) := by
  simp only [CDS.transcript, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun R _ => by ring

/-- The table average: `[a ⊕ b = s]/2` on a collision, `1/4` otherwise. -/
theorem abs_table_sub_quarter_le (u v : ZMod p') (s : Fin 2) (a b : Bool) :
    |∑ R : ZMod p' → Bool, tableWeight R *
        ((if a = xor (secretBit s) (R u) then (1 : ℝ) else 0) * (if b = R v then 1 else 0)) -
      1 / 4| ≤ if u = v then 1 / 4 else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [sum_uniformTable_one u (fun γ => (if a = xor (secretBit s) γ then (1 : ℝ) else 0) *
      (if b = γ then 1 else 0))]
    simp only [↓reduceIte]
    cases a <;> cases b <;> cases secretBit s <;> norm_num
  · rw [sum_uniformTable_two huv (fun α β => (if a = xor (secretBit s) α then (1 : ℝ) else 0) *
      (if b = β then 1 else 0))]
    simp only [huv, ↓reduceIte]
    cases a <;> cases b <;> cases secretBit s <;> norm_num

/-- **`δ`-privacy** with `δ = n/p + ℓ/p'` and the uniform simulator. -/
theorem eqCDS_private (hpℓ : p ≤ 2 ^ ℓ) :
    (eqCDS n p p' ℓ).Private (eqFn n) (n / p + ℓ / p') := by
  intro x y hf
  have hxy : x ≠ y := by simpa [eqFn] using hf
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (0 : ℝ) < p' := by exact_mod_cast (Fact.out : p'.Prime).pos
  refine ⟨fun _ => 1 / 4, fun _ => by norm_num, ?_, fun s => ?_⟩
  · change ∑ _m : Bool × Bool, (1 / 4 : ℝ) = 1
    simp
  have hw : ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  have hab : ∀ a b : Bool, |(eqCDS n p p' ℓ).transcript x y s (a, b) - 1 / 4| ≤
      ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
        (if fingerprint n p p' ℓ x c c' = fingerprint n p p' ℓ y c c' then 1 / 4 else 0) := by
    intro a b
    rw [eqCDS_transcript]
    have e : ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
        ∑ R : ZMod p' → Bool, tableWeight R *
          ((if a = xor (secretBit s) (R (fingerprint n p p' ℓ x c c')) then 1 else 0) *
            (if b = R (fingerprint n p p' ℓ y c c') then 1 else 0)) - 1 / 4 =
        ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
          (∑ R : ZMod p' → Bool, tableWeight R *
            ((if a = xor (secretBit s) (R (fingerprint n p p' ℓ x c c')) then 1 else 0) *
              (if b = R (fingerprint n p p' ℓ y c c') then 1 else 0)) - 1 / 4) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') * (1 / 4) =
        (∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p')) * (1 / 4) by
          simp only [Finset.sum_mul], hw, one_mul]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_table_sub_quarter_le p' _ _ s a b) (by positivity)
  change ∑ m : Bool × Bool, |(eqCDS n p p' ℓ).transcript x y s m - 1 / 4| ≤ _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hcoll := fingerprint_collision_le n p p' ℓ hpℓ hxy
  have e4 : ∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
      (if fingerprint n p p' ℓ x c c' = fingerprint n p p' ℓ y c c' then 1 / 4 else 0) =
      (∑ c : ZMod p, ∑ c' : ZMod p', (1 / p : ℝ) * (1 / p') *
        (if fingerprint n p p' ℓ x c c' = fingerprint n p p' ℓ y c c' then 1 else 0)) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c' _ => ?_
    split_ifs <;> ring
  have := hab true true
  have := hab true false
  have := hab false true
  have := hab false false
  rw [e4] at *
  linarith

/-- **`prop:eq-upper`**: for every `0 < δ < 1` there is a constant `c` such that, for every
`n`, equality on `n`-bit strings has a perfectly correct, `δ`-private one-bit CDS protocol with
one-bit messages and `log₂ |R| ≤ c log₂ (n + 2)` shared random bits (`O(log n)`). -/
theorem prop_eq_upper {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ c : ℝ, ∀ n : ℕ, ∃ C : CDS (Fin n → Bool) (Fin n → Bool) (Fin 2),
      Fintype.card C.MA = 2 ∧ Fintype.card C.MB = 2 ∧ C.Correct (eqFn n) 0 ∧
        C.Private (eqFn n) δ ∧
        Real.logb 2 (Fintype.card C.R) ≤ c * Real.logb 2 (n + 2) := by
  refine ⟨(1 + 12 / δ) * (Real.logb 2 (4 / δ) + 1) + 24 / δ, fun n => ?_⟩
  -- the first prime
  set N := ⌈2 * (n : ℝ) / δ⌉₊ + 1 with hN
  obtain ⟨p, hp, hNp, hp2N⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  have : Fact p.Prime := ⟨hp⟩
  set ℓ := Nat.clog 2 p with hℓ
  -- the second prime
  set N' := ⌈2 * (ℓ : ℝ) / δ⌉₊ + 1 with hN'
  obtain ⟨p', hp', hNp', hp2N'⟩ := Nat.exists_prime_lt_and_le_two_mul N' (by omega)
  have : Fact p'.Prime := ⟨hp'⟩
  have hpℓ : p ≤ 2 ^ ℓ := Nat.le_pow_clog one_lt_two p
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpR' : (0 : ℝ) < p' := by exact_mod_cast hp'.pos
  -- the real bounds on the primes
  have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) / δ)
  have hceil' := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ) / δ)
  have hle := Nat.le_ceil (2 * (n : ℝ) / δ)
  have hle' := Nat.le_ceil (2 * (ℓ : ℝ) / δ)
  have hNpR : (N : ℝ) < p := by exact_mod_cast hNp
  have hNpR' : (N' : ℝ) < p' := by exact_mod_cast hNp'
  have hp2NR : (p : ℝ) ≤ 2 * N := by exact_mod_cast hp2N
  have hp2NR' : (p' : ℝ) ≤ 2 * N' := by exact_mod_cast hp2N'
  have hNR : (N : ℝ) = ⌈2 * (n : ℝ) / δ⌉₊ + 1 := by rw [hN]; push_cast; ring
  have hNR' : (N' : ℝ) = ⌈2 * (ℓ : ℝ) / δ⌉₊ + 1 := by rw [hN']; push_cast; ring
  refine ⟨eqCDS n p p' ℓ, rfl, rfl, eqCDS_correct n p p' ℓ,
    (eqCDS_private n p p' ℓ hpℓ).mono ?_, ?_⟩
  · -- `n/p + ℓ/p' ≤ δ`
    have h1 : (n : ℝ) / p ≤ δ / 2 := by
      rw [div_le_iff₀ hpR]
      have : 2 * (n : ℝ) / δ ≤ p := by linarith
      rw [div_le_iff₀ hδ] at this
      linarith
    have h2 : (ℓ : ℝ) / p' ≤ δ / 2 := by
      rw [div_le_iff₀ hpR']
      have : 2 * (ℓ : ℝ) / δ ≤ p' := by linarith
      rw [div_le_iff₀ hδ] at this
      linarith
    linarith
  · -- the randomness
    have hcard : (Fintype.card (eqCDS n p p' ℓ).R : ℝ) = p * (p' * 2 ^ p') := by
      change (Fintype.card (ZMod p × ZMod p' × (ZMod p' → Bool)) : ℝ) = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ZMod.card,
        ZMod.card]
      push_cast; ring
    rw [hcard, Real.logb_mul hpR.ne' (by positivity), Real.logb_mul hpR'.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    set Lg := Real.logb 2 ((n : ℝ) + 2) with hLg
    set A := Real.logb 2 (4 / δ) with hA
    have hLg1 : 1 ≤ Lg := by
      rw [hLg, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
    have hA0 : 0 ≤ A := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
    -- `p ≤ (4/δ)(n + 2)`
    have hpb : (p : ℝ) ≤ 4 / δ * ((n : ℝ) + 2) := by
      have : (p : ℝ) ≤ 4 * (n : ℝ) / δ + 4 := by
        have : (⌈2 * (n : ℝ) / δ⌉₊ : ℝ) < 2 * n / δ + 1 := hceil
        rw [hNR] at hp2NR
        have e : 4 * (n : ℝ) / δ = 2 * (2 * n / δ) := by ring
        linarith
      have h8 : (4 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
      have e : 4 / δ * ((n : ℝ) + 2) = 4 * n / δ + 8 / δ := by ring
      linarith
    have hlogp : Real.logb 2 p ≤ A + Lg := by
      rw [hA, hLg, ← Real.logb_mul (by positivity) (by positivity)]
      exact Real.logb_le_logb_of_le (by norm_num) hpR hpb
    have hℓb : (ℓ : ℝ) ≤ Real.logb 2 p + 1 := (clog_lt_logb_add_one 2 hp.one_lt.le).le
    -- `p' ≤ (4/δ)(ℓ + 1)`
    have hp'b : (p' : ℝ) ≤ 4 / δ * ((ℓ : ℝ) + 1) := by
      have : (⌈2 * (ℓ : ℝ) / δ⌉₊ : ℝ) < 2 * ℓ / δ + 1 := hceil'
      rw [hNR'] at hp2NR'
      have h4 : (4 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
      have e : 4 / δ * ((ℓ : ℝ) + 1) = 2 * (2 * ℓ / δ) + 4 / δ := by ring
      linarith
    have hlogp' := logb_two_le_two_mul hpR'
    have hδ' : 0 < 12 / δ := by positivity
    calc Real.logb 2 p + (Real.logb 2 p' + p')
        ≤ Real.logb 2 p + 3 * (4 / δ * ((ℓ : ℝ) + 1)) := by linarith
      _ ≤ Real.logb 2 p + 12 / δ * (Real.logb 2 p + 2) := by
          have : 3 * (4 / δ * ((ℓ : ℝ) + 1)) = 12 / δ * ((ℓ : ℝ) + 1) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left (show (ℓ : ℝ) + 1 ≤ Real.logb 2 p + 2 by linarith)
            hδ'.le
          linarith
      _ = (1 + 12 / δ) * Real.logb 2 p + 24 / δ := by ring
      _ ≤ (1 + 12 / δ) * (A + Lg) + 24 / δ := by gcongr
      _ ≤ (1 + 12 / δ) * ((A + 1) * Lg) + 24 / δ * Lg := by
          gcongr
          · nlinarith
          · nlinarith [show (0 : ℝ) < 24 / δ by positivity]
      _ = ((1 + 12 / δ) * (A + 1) + 24 / δ) * Lg := by ring

end NLQC.Papers.HasegawaMataraarachchi
