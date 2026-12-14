module

public import NLQC.Math.DiagonalClifford

@[expose] public section

/-!
# Qubit phase polynomials in the Clifford hierarchy
-/

namespace NLQC.Math

open Matrix Complex

/-! ### `e^{2πi t}` -/

/-- `e^{2πi t}`. -/
noncomputable def expPhase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem expPhase_add (s t : ℝ) : expPhase (s + t) = expPhase s * expPhase t := by
  rw [expPhase, expPhase, expPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expPhase_zero : expPhase 0 = 1 := by
  simp [expPhase]

theorem norm_expPhase (t : ℝ) : ‖expPhase t‖ = 1 := by
  rw [expPhase, Complex.norm_exp]
  simp

theorem star_expPhase (t : ℝ) : star (expPhase t) = expPhase (-t) := by
  rw [expPhase, expPhase, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem expPhase_sub (s t : ℝ) : expPhase (s - t) = expPhase s * star (expPhase t) := by
  rw [star_expPhase, sub_eq_add_neg, expPhase_add]

theorem expPhase_eq_one_iff (t : ℝ) : expPhase t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [expPhase, Complex.exp_eq_one_iff]
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((t : ℂ) - n) * (2 * Real.pi * Complex.I) = 0 := by
      rw [sub_mul]
      linear_combination hn
    rcases mul_eq_zero.mp this with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · exact absurd h hπ
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem expPhase_intCast (n : ℤ) : expPhase n = 1 :=
  (expPhase_eq_one_iff _).mpr ⟨n, rfl⟩

theorem expPhase_pow (t : ℝ) (m : ℕ) : expPhase t ^ m = expPhase (m * t) := by
  induction m with
  | zero => simp [expPhase_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← expPhase_add]
    congr 1
    push_cast
    ring

theorem expPhase_half : expPhase (1 / 2) = -1 := by
  rw [expPhase, show (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I]

/-! ### Bits, monomials and phase gates -/

/-- A bit `t ∈ ℤ/2` read as the real `0` or `1`. -/
def bit (t : ZMod 2) : ℝ := (t.val : ℝ)

theorem bit_zero : bit 0 = 0 := by simp [bit]

theorem bit_one : bit 1 = 1 := by simp [bit, ZMod.val_one]

theorem zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bit_sub_one (t : ZMod 2) : bit (t - 1) = 1 - bit t := by
  rcases zmod_two_cases t with rfl | rfl
  · rw [zero_sub, show (-1 : ZMod 2) = 1 from rfl, bit_one, bit_zero, sub_zero]
  · rw [sub_self, bit_zero, bit_one, sub_self]

/-- `e^{iπ z t} = χ(z t)` for `t ∈ {0, 1}`. -/
theorem expPhase_half_mul_bit (z : ℤ) (t : ZMod 2) :
    expPhase (z / 2 * bit t) = ZMod.stdAddChar ((z : ZMod 2) * t) := by
  rcases zmod_two_cases t with rfl | rfl
  · rw [bit_zero, mul_zero, mul_zero, expPhase_zero, AddChar.map_zero_eq_one]
  · rw [bit_one, mul_one, mul_one, stdAddChar_zmod_two]
    rcases Int.even_or_odd z with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : ((m + m : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [this, ite_eq_left rfl, show (((m + m : ℤ) : ℝ) / 2) = (m : ℝ) by push_cast; ring,
        expPhase_intCast]
    · have : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      rw [this, ite_eq_right one_ne_zero, show (((2 * m + 1 : ℤ) : ℝ) / 2) = (m : ℝ) + 1 / 2 by
        push_cast; ring, expPhase_add, expPhase_intCast, one_mul, expPhase_half]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The monomial `∏_{i ∈ S} x_i`. -/
def mono (S : Finset ι) (x : ι → ZMod 2) : ℝ := ∏ i ∈ S, bit (x i)

omit [Fintype ι] [DecidableEq ι] in
theorem mono_eq_natCast (S : Finset ι) (x : ι → ZMod 2) :
    mono S x = ((∏ i ∈ S, (x i).val : ℕ) : ℝ) := by
  simp [mono, bit]

/-- `D_φ = diag(e^{2πi φ(x)})`. -/
noncomputable def phaseGate (φ : (ι → ZMod 2) → ℝ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  diagonal fun x => expPhase (φ x)

omit [Fintype ι] [DecidableEq ι] in
theorem isUnimodular_expPhase (φ : (ι → ZMod 2) → ℝ) : IsUnimodular fun x => expPhase (φ x) :=
  fun _ => norm_expPhase _

omit [DecidableEq ι] in
theorem phaseGate_add (φ ψ : (ι → ZMod 2) → ℝ) :
    phaseGate (φ + ψ) = diagonal ((fun x => expPhase (φ x)) * fun x => expPhase (ψ x)) := by
  simp only [phaseGate, Pi.add_apply, expPhase_add]
  rfl

omit [DecidableEq ι] in
theorem phaseGate_eq_one {φ : (ι → ZMod 2) → ℝ} (h : ∀ x, ∃ n : ℤ, φ x = n) :
    phaseGate φ = 1 := by
  rw [phaseGate, ← diagonal_one]
  congr 1
  funext x
  obtain ⟨n, hn⟩ := h x
  rw [hn, expPhase_intCast]

/-- **Phase polynomials of level `k`**: finite sums of monomials `q x_S` with `2^p q ∈ ℤ` and
`p + |S| ≤ k + 2` (paper level `(p - 1) + |S| ≤ k + 1`). -/
inductive PhaseLevel (k : ℕ) : ((ι → ZMod 2) → ℝ) → Prop
  | zero : PhaseLevel k 0
  | term (q : ℝ) (p : ℕ) (S : Finset ι) (z : ℤ) (hz : 2 ^ p * q = z) (h : p + S.card ≤ k + 2) :
      PhaseLevel k fun x => q * mono S x
  | const (c : ℝ) : PhaseLevel k fun _ => c
  | int (z : ℤ) (S : Finset ι) : PhaseLevel k fun x => z * mono S x
  | add {φ ψ : (ι → ZMod 2) → ℝ} : PhaseLevel k φ → PhaseLevel k ψ → PhaseLevel k (φ + ψ)

omit [Fintype ι] [DecidableEq ι] in
theorem PhaseLevel.mono_level {k k' : ℕ} (hk : k ≤ k') {φ : (ι → ZMod 2) → ℝ}
    (h : PhaseLevel k φ) : PhaseLevel k' φ := by
  induction h with
  | zero => exact .zero
  | term q p S z hz h => exact .term q p S z hz (by omega)
  | const c => exact .const c
  | int z S => exact .int z S
  | add _ _ ih1 ih2 => exact .add ih1 ih2

omit [Fintype ι] in
/-- `Δ_{e_i}(q x_S)`: zero if `i ∉ S`. -/
theorem mono_sub_single_of_not_mem {S : Finset ι} {i : ι} (hi : i ∉ S) (x : ι → ZMod 2) :
    mono S (x - Pi.single i 1) = mono S x := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [Pi.sub_apply, Pi.single_eq_of_ne hji, sub_zero]

omit [Fintype ι] in
/-- `x_S = x_i x_{S \ i}` and `(x - e_i)_S = (1 - x_i) x_{S \ i}` for `i ∈ S`. -/
theorem mono_sub_single_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ZMod 2) :
    mono S x = bit (x i) * mono (S.erase i) x ∧
      mono S (x - Pi.single i 1) = (1 - bit (x i)) * mono (S.erase i) x := by
  constructor
  · exact (Finset.mul_prod_erase S (fun j => bit (x j)) hi).symm
  · rw [mono, ← Finset.mul_prod_erase S _ hi, Pi.sub_apply, Pi.single_eq_same, bit_sub_one]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), sub_zero]

omit [Fintype ι] in
/-- The single-site difference of a monomial is a phase polynomial one level lower. -/
theorem PhaseLevel.diff_term {k : ℕ} (q : ℝ) (p : ℕ) (S : Finset ι) (z : ℤ)
    (hz : 2 ^ p * q = z) (hp : 1 ≤ p) (h : p + S.card ≤ k + 3) (i : ι) :
    PhaseLevel k fun x => q * mono S x - q * mono S (x - Pi.single i 1) := by
  by_cases hi : i ∈ S
  · have e : (fun x => q * mono S x - q * mono S (x - Pi.single i 1)) =
        (fun x => (2 * q) * mono S x) + fun x => (-q) * mono (S.erase i) x := by
      funext x
      obtain ⟨h1, h2⟩ := mono_sub_single_of_mem hi x
      rw [Pi.add_apply, h2, h1]
      ring
    rw [e]
    have hcard := Finset.card_erase_of_mem hi
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    refine .add (.term (2 * q) (p - 1) S z ?_ (by omega)) (.term (-q) p (S.erase i) (-z) ?_
      (by omega))
    · rw [← hz, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
    · rw [mul_neg, hz, Int.cast_neg]
  · have e : (fun x => q * mono S x - q * mono S (x - Pi.single i 1)) = 0 := by
      funext x
      rw [mono_sub_single_of_not_mem hi, sub_self, Pi.zero_apply]
    rw [e]
    exact .zero

omit [Fintype ι] [DecidableEq ι] in
theorem diagShift_expPhase (φ : (ι → ZMod 2) → ℝ) (a : ι → ZMod 2) :
    diagShift (fun x => expPhase (φ x)) a = fun x => expPhase (φ x - φ (x - a)) := by
  funext x
  rw [diagShift, expPhase_sub]

omit [DecidableEq ι] in
theorem phaseGate_int (z : ℤ) (S : Finset ι) : phaseGate (fun x => z * mono S x) = 1 :=
  phaseGate_eq_one fun x => ⟨z * (∏ i ∈ S, (x i).val : ℕ), by rw [mono_eq_natCast]; push_cast; ring⟩

omit [DecidableEq ι] in
theorem phaseGate_const_mem_weylPhases (c : ℝ) :
    phaseGate (fun _ : ι → ZMod 2 => c) ∈ weylPhases 2 ι := by
  refine ⟨expPhase c, norm_expPhase c, 0, 0, ?_⟩
  rw [piWeyl_zero_zero, phaseGate]
  ext x y
  simp [diagonal_apply, Matrix.one_apply]

/-- **Cui–Gottesman–Krishna, sufficiency** (`eq:refined-level`, `eq:pacid`): a phase
polynomial of level `k` gives a gate in `cliffordLevel k = 𝒞_{k+1}`. -/
theorem phaseGate_mem_cliffordLevel (k : ℕ) {φ : (ι → ZMod 2) → ℝ} (h : PhaseLevel k φ) :
    phaseGate φ ∈ cliffordLevel 2 ι k := by
  induction k generalizing φ with
  | zero =>
    induction h with
    | zero =>
      rw [phaseGate_eq_one fun _ => ⟨0, by simp⟩]
      exact one_mem_cliffordLevel 0
    | term q p S z hz h =>
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp
        have hq : q = z := by simpa using hz
        rw [phaseGate_eq_one fun x => ⟨z * (∏ i ∈ S, (x i).val : ℕ), by
          rw [mono_eq_natCast, hq]; push_cast; ring⟩]
        exact one_mem_cliffordLevel 0
      rcases Nat.eq_zero_or_pos S.card with hS | hS
      · rw [Finset.card_eq_zero] at hS
        subst hS
        simp only [mono, Finset.prod_empty, mul_one]
        exact phaseGate_const_mem_weylPhases q
      · have hp1 : p = 1 := by omega
        have hS1 : S.card = 1 := by omega
        subst hp1
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
        refine (diagonal_mem_weylPhases_iff (isUnimodular_expPhase _)).mpr
          ⟨1, norm_one, Pi.single i (z : ZMod 2), fun x => ?_⟩
        have hq : q = z / 2 := by
          rw [← hz]
          ring
        rw [one_mul, single_dotProduct, hq, mono, Finset.prod_singleton,
          expPhase_half_mul_bit]
    | const c => exact phaseGate_const_mem_weylPhases c
    | int z S =>
      rw [phaseGate_int]
      exact one_mem_cliffordLevel 0
    | add _ _ ih1 ih2 =>
      rw [phaseGate_add]
      exact diagonal_mul_mem_cliffordLevel 0 (isUnimodular_expPhase _)
        (isUnimodular_expPhase _) ih1 ih2
  | succ k ih =>
    induction h with
    | zero =>
      rw [phaseGate_eq_one fun _ => ⟨0, by simp⟩]
      exact one_mem_cliffordLevel _
    | term q p S z hz h =>
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp
        have hq : q = z := by simpa using hz
        rw [phaseGate_eq_one fun x => ⟨z * (∏ i ∈ S, (x i).val : ℕ), by
          rw [mono_eq_natCast, hq]; push_cast; ring⟩]
        exact one_mem_cliffordLevel _
      refine diagonal_mem_cliffordLevel_succ_of_single (isUnimodular_expPhase _) k fun i => ?_
      have e : diagShift (fun x => expPhase (q * mono S x)) (Pi.single i 1) =
          fun x => expPhase (q * mono S x - q * mono S (x - Pi.single i 1)) := by
        funext x
        rw [diagShift, expPhase_sub]
      rw [e]
      exact ih (PhaseLevel.diff_term q p S z hz hp h i)
    | const c =>
      refine diagonal_mem_cliffordLevel_succ_of_single (isUnimodular_expPhase _) k fun i => ?_
      rw [diagShift_expPhase]
      have : (fun _ : ι → ZMod 2 => c - c) = 0 := by
        funext x
        rw [sub_self, Pi.zero_apply]
      exact ih (this ▸ .zero)
    | int z S =>
      rw [phaseGate_int]
      exact one_mem_cliffordLevel _
    | add _ _ ih1 ih2 =>
      rw [phaseGate_add]
      exact diagonal_mul_mem_cliffordLevel _ (isUnimodular_expPhase _)
        (isUnimodular_expPhase _) ih1 ih2

/-! ### Lower bounds -/

/-- **First ratios**: if `D_φ ∈ 𝒞_{k+1}` then `2^{k+1} (φ(x) - φ(0)) ∈ ℤ`. -/
theorem phaseGate_ratio {k : ℕ} {φ : (ι → ZMod 2) → ℝ} (h : phaseGate φ ∈ cliffordLevel 2 ι k)
    (x : ι → ZMod 2) : ∃ n : ℤ, 2 ^ (k + 1) * (φ x - φ 0) = n := by
  have := ratio_pow_eq_one k (isUnimodular_expPhase φ) h x
  rw [← expPhase_sub, expPhase_pow] at this
  obtain ⟨n, hn⟩ := (expPhase_eq_one_iff _).mp this
  exact ⟨n, by rw [← hn]; push_cast; ring⟩

/-- **Second ratios**: if `D_φ ∈ 𝒞_{k+2}` then `2^{k+1}(φ(x) - φ(x + a) - φ(0) + φ(a)) ∈ ℤ`. -/
theorem phaseGate_secondRatio {k : ℕ} {φ : (ι → ZMod 2) → ℝ}
    (h : phaseGate φ ∈ cliffordLevel 2 ι (k + 1)) (a x : ι → ZMod 2) :
    ∃ n : ℤ, 2 ^ (k + 1) * (φ x - φ (x + a) - φ 0 + φ a) = n := by
  have := secondRatio_pow_eq_one k (isUnimodular_expPhase φ) h a x
  have e : expPhase (φ x) * star (expPhase (φ (x + a))) * star (expPhase (φ 0)) *
      expPhase (φ a) = expPhase (φ x - φ (x + a) - φ 0 + φ a) := by
    rw [expPhase_add, expPhase_sub, expPhase_sub]
  rw [e, expPhase_pow] at this
  obtain ⟨n, hn⟩ := (expPhase_eq_one_iff _).mp this
  exact ⟨n, by rw [← hn]; push_cast; ring⟩

/-- An odd multiple of `2^{-p}`, `p ≥ 1`, is not an integer. -/
theorem odd_div_two_pow_ne_int {j : ℤ} (hj : Odd j) {p : ℕ} (hp : 1 ≤ p) (n : ℤ) :
    (j : ℝ) / 2 ^ p ≠ n := by
  intro h
  have h2 : (j : ℝ) = n * 2 ^ p := by
    field_simp at h
    linarith
  have h3 : j = n * 2 ^ p := by exact_mod_cast h2
  obtain ⟨m, hm⟩ := hj
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have : (2 : ℤ) ∣ j := ⟨n * 2 ^ r, by rw [h3, pow_succ]; ring⟩
  rw [hm] at this
  omega

/-! ### Möbius coefficients: the full characterization -/

/-- The indicator `1_U ∈ (ℤ/2)^ι`. -/
def ind (U : Finset ι) : ι → ZMod 2 := fun i => if i ∈ U then 1 else 0

/-- The Möbius (multilinear) coefficient `q_T(φ) = Σ_{U ⊆ T} (-1)^{|T| - |U|} φ(1_U)`. -/
noncomputable def moebius (φ : (ι → ZMod 2) → ℝ) (T : Finset ι) : ℝ :=
  ∑ U ∈ T.powerset, (-1) ^ (T.card - U.card) * φ (ind U)

/-- The iterated difference `Σ_{U ⊆ T} (-1)^{|U|} φ(x - 1_U)`. -/
noncomputable def sdiff (φ : (ι → ZMod 2) → ℝ) (T : Finset ι) (x : ι → ZMod 2) : ℝ :=
  ∑ U ∈ T.powerset, (-1) ^ U.card * φ (x - ind U)

omit [Fintype ι] in
theorem ind_insert {U : Finset ι} {i : ι} (hi : i ∉ U) :
    ind (insert i U) = ind U + Pi.single i 1 := by
  funext j
  simp only [ind, Finset.mem_insert, Pi.add_apply, Pi.single_apply]
  by_cases hj : j = i
  · subst hj
    simp [hi]
  · simp [hj]

omit [Fintype ι] in
/-- Differences commute with the iterated difference: `Δ_{T ∪ i} φ = Δ_T (Δ_i φ)`. -/
theorem sdiff_insert (φ : (ι → ZMod 2) → ℝ) {T : Finset ι} {i : ι} (hi : i ∉ T)
    (x : ι → ZMod 2) :
    sdiff φ (insert i T) x = sdiff (fun y => φ y - φ (y - Pi.single i 1)) T x := by
  rw [sdiff, sdiff, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hiU : i ∉ U := fun h => hi (Finset.mem_powerset.mp hU h)
  rw [Finset.card_insert_of_notMem hiU, ind_insert hiU, pow_succ, sub_add_eq_sub_sub]
  ring

omit [Fintype ι] in
theorem sdiff_empty (φ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : sdiff φ ∅ x = φ x := by
  have : ind (∅ : Finset ι) = 0 := funext fun _ => by simp [ind]
  simp [sdiff, this]

omit [Fintype ι] in
theorem sdiff_int {φ : (ι → ZMod 2) → ℝ} (h : ∀ x, ∃ n : ℤ, φ x = n) (T : Finset ι)
    (x : ι → ZMod 2) : ∃ n : ℤ, sdiff φ T x = n := by
  choose f hf using h
  exact ⟨∑ U ∈ T.powerset, (-1) ^ U.card * f (x - ind U), by simp [sdiff, hf]⟩

omit [Fintype ι] in
theorem neg_ind (U : Finset ι) : -ind U = ind U :=
  funext fun _ => ZMod.neg_eq_self_mod_two _

omit [Fintype ι] in
/-- `Δ_T φ (0) = (-1)^{|T|} q_T(φ)`. -/
theorem sdiff_zero_eq (φ : (ι → ZMod 2) → ℝ) (T : Finset ι) :
    sdiff φ T 0 = (-1) ^ T.card * moebius φ T := by
  rw [sdiff, moebius, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [zero_sub, neg_ind, ← mul_assoc, ← pow_add]
  have hle := Finset.card_le_card (Finset.mem_powerset.mp hU)
  congr 1
  obtain ⟨r, hr⟩ : ∃ r, T.card = U.card + r := ⟨T.card - U.card, by omega⟩
  rw [hr, Nat.add_sub_cancel_left, show U.card + r + r = U.card + 2 * r by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, mul_one]

/-- A level-`0` (Weyl-phase) gate has integral second differences. -/
theorem phaseGate_zero_second {φ : (ι → ZMod 2) → ℝ} (h : phaseGate φ ∈ cliffordLevel 2 ι 0)
    (u v : ι → ZMod 2) : ∃ n : ℤ, φ u + φ v - φ (u + v) - φ 0 = n := by
  obtain ⟨c, hc, b, hb⟩ := (diagonal_mem_weylPhases_iff (isUnimodular_expPhase φ)).mp h
  apply (expPhase_eq_one_iff _).mp
  have hcc : star c * c = 1 := IsMonomialUnitary.star_mul_self_of_norm hc
  have e : (ZMod.stdAddChar (b ⬝ᵥ u) : ℂ) * ZMod.stdAddChar (b ⬝ᵥ v) *
      ZMod.stdAddChar (-(b ⬝ᵥ u + b ⬝ᵥ v)) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have key : expPhase (φ u + φ v - φ (u + v) - φ 0) = (star c * c) * (star c * c) *
      ((ZMod.stdAddChar (b ⬝ᵥ u) : ℂ) * ZMod.stdAddChar (b ⬝ᵥ v) *
        ZMod.stdAddChar (-(b ⬝ᵥ u + b ⬝ᵥ v))) := by
    rw [expPhase_sub, expPhase_sub, expPhase_add, hb u, hb v, hb (u + v), hb 0, star_mul',
      star_mul', dotProduct_zero, AddChar.map_zero_eq_one, star_one, mul_one,
      FourierMonomial.star_stdAddChar, dotProduct_add]
    ring
  rw [key, hcc, e, mul_one, mul_one]

omit [Fintype ι] in
theorem zero_sub_zmod_two {ψ : (ι → ZMod 2) → ℝ} (i : ι) :
    ψ 0 - ψ (0 - Pi.single i 1) = -(ψ (Pi.single i 1) - ψ 0) := by
  rw [zero_sub, show -(Pi.single i 1 : ι → ZMod 2) = Pi.single i 1 from
    funext fun _ => ZMod.neg_eq_self_mod_two _]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem sub_eq_add_zmod_two (y a : ι → ZMod 2) : y - a = y + a := by
  rw [sub_eq_add_neg, show -a = a from funext fun _ => ZMod.neg_eq_self_mod_two _]

theorem sdiff_int_of_mem_aux (k : ℕ) : ∀ {φ : (ι → ZMod 2) → ℝ},
    phaseGate φ ∈ cliffordLevel 2 ι k → ∀ (i : ι) (T : Finset ι), i ∉ T →
      ∃ n : ℤ, 2 ^ (k + 2 - (T.card + 1)) *
        sdiff (fun y => φ y - φ (y - Pi.single i 1)) T 0 = n := by
  induction k with
  | zero =>
    intro φ h i T hiT
    rcases T.eq_empty_or_nonempty with he | ⟨j, hj⟩
    · subst he
      obtain ⟨n, hn⟩ := phaseGate_ratio h (Pi.single i 1)
      refine ⟨-n, ?_⟩
      rw [sdiff_empty, Finset.card_empty, Int.cast_neg, ← hn, zero_sub_zmod_two,
        show 0 + 2 - (0 + 1) = 0 + 1 by omega]
      ring
    · obtain ⟨T', hjT', rfl⟩ : ∃ T', j ∉ T' ∧ T = insert j T' :=
        ⟨T.erase j, Finset.notMem_erase j T, (Finset.insert_erase hj).symm⟩
      rw [sdiff_insert _ hjT', Finset.card_insert_of_notMem hjT',
        show 0 + 2 - (T'.card + 1 + 1) = 0 by omega, pow_zero, one_mul]
      refine sdiff_int (fun y => ?_) T' 0
      obtain ⟨n1, hn1⟩ := phaseGate_zero_second h y (Pi.single j 1)
      obtain ⟨n2, hn2⟩ := phaseGate_zero_second h (y + Pi.single i 1) (Pi.single j 1)
      refine ⟨n1 - n2, ?_⟩
      simp only [sub_eq_add_zmod_two]
      push_cast
      rw [← hn1, ← hn2, add_assoc y (Pi.single i 1) (Pi.single j 1),
        add_comm (Pi.single i 1) (Pi.single j 1), ← add_assoc]
      ring
  | succ k ih =>
    intro φ h i T hiT
    rcases T.eq_empty_or_nonempty with he | ⟨j, hj⟩
    · subst he
      obtain ⟨n, hn⟩ := phaseGate_ratio h (Pi.single i 1)
      refine ⟨-n, ?_⟩
      rw [sdiff_empty, Finset.card_empty, Int.cast_neg, ← hn, zero_sub_zmod_two,
        show k + 1 + 2 - (0 + 1) = k + 1 + 1 by omega]
      ring
    · have h' : phaseGate (fun y => φ y - φ (y - Pi.single i 1)) ∈ cliffordLevel 2 ι k := by
        have := (diagonal_mem_cliffordLevel_succ_iff (isUnimodular_expPhase φ) k).mp h
          (Pi.single i 1)
        rwa [diagShift_expPhase] at this
      obtain ⟨T', hjT', rfl⟩ : ∃ T', j ∉ T' ∧ T = insert j T' :=
        ⟨T.erase j, Finset.notMem_erase j T, (Finset.insert_erase hj).symm⟩
      obtain ⟨n, hn⟩ := ih h' j T' hjT'
      refine ⟨n, ?_⟩
      rw [← hn, sdiff_insert _ hjT', Finset.card_insert_of_notMem hjT',
        show k + 1 + 2 - (T'.card + 1 + 1) = k + 2 - (T'.card + 1) by omega]

/-- **Necessity** (Cui–Gottesman–Krishna): if `D_φ ∈ 𝒞_{k+1}` then for every nonempty `T`,
`2^{k + 2 - |T|} Δ_T φ(0) ∈ ℤ`. -/
theorem sdiff_int_of_mem (k : ℕ) {φ : (ι → ZMod 2) → ℝ}
    (h : phaseGate φ ∈ cliffordLevel 2 ι k) {T : Finset ι} (hT : T.Nonempty) :
    ∃ n : ℤ, 2 ^ (k + 2 - T.card) * sdiff φ T 0 = n := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨T', hiT', rfl⟩ : ∃ T', i ∉ T' ∧ T = insert i T' :=
    ⟨T.erase i, Finset.notMem_erase i T, (Finset.insert_erase hi).symm⟩
  rw [sdiff_insert φ hiT', Finset.card_insert_of_notMem hiT']
  exact sdiff_int_of_mem_aux k h i T' hiT'

/-! ### Möbius inversion -/

omit [Fintype ι] in
theorem bit_ind (U : Finset ι) (i : ι) : bit (ind U i) = if i ∈ U then 1 else 0 := by
  simp only [ind]
  split_ifs
  · exact bit_one
  · exact bit_zero

omit [Fintype ι] in
theorem mono_ind (T V : Finset ι) : mono T (ind V) = if T ⊆ V then 1 else 0 := by
  rw [mono]
  simp only [bit_ind]
  rw [Finset.prod_boole]
  rfl

omit [Fintype ι] in
/-- `Σ_{U ⊆ X ⊆ V} (-1)^{|X|} = (-1)^{|U|} [U = V]`. -/
theorem sum_superset_neg_one_pow {U V : Finset ι} (hUV : U ⊆ V) :
    ∑ X ∈ V.powerset, (if U ⊆ X then (-1 : ℝ) ^ X.card else 0) =
      if U = V then (-1) ^ U.card else 0 := by
  rw [← Finset.sum_filter]
  have hbij : ∑ X ∈ V.powerset.filter (U ⊆ ·), (-1 : ℝ) ^ X.card =
      ∑ W ∈ (V \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ W.card := by
    refine Finset.sum_nbij' (fun X => X \ U) (fun W => U ∪ W) ?_ ?_ ?_ ?_ ?_
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX ⊢
      exact Finset.sdiff_subset_sdiff hX.1 le_rfl
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
      exact ⟨Finset.union_subset hUV (hW.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX
      exact Finset.union_sdiff_of_subset hX.2
    · intro W hW
      simp only [Finset.mem_powerset] at hW
      exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hW
        Finset.disjoint_sdiff)
    · intro X hX
      simp only [Finset.mem_filter, Finset.mem_powerset] at hX
      rw [← pow_add, Finset.card_sdiff_of_subset hX.2,
        Nat.add_sub_cancel' (Finset.card_le_card hX.2)]
  rw [hbij, ← Finset.mul_sum]
  have h1 : ∑ W ∈ (V \ U).powerset, (-1 : ℝ) ^ W.card = if V \ U = ∅ then 1 else 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (x := V \ U)
    exact_mod_cast this
  rw [h1]
  have h2 : V \ U = ∅ ↔ U = V := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hUV h, fun h => h ▸ le_rfl⟩
  by_cases h : U = V
  · rw [ite_eq_left (h2.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun h' => h (h2.mp h')), ite_eq_right h, mul_zero]

theorem neg_one_pow_sub {a b : ℕ} (h : b ≤ a) : (-1 : ℝ) ^ (a - b) = (-1) ^ a * (-1) ^ b := by
  obtain ⟨r, rfl⟩ : ∃ r, a = b + r := ⟨a - b, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℝ) ^ b), mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

omit [Fintype ι] in
theorem moebius_eq_sum (φ : (ι → ZMod 2) → ℝ) (T : Finset ι) (s : Finset (Finset ι))
    (hs : T.powerset ⊆ s) :
    moebius φ T = ∑ U ∈ s, if U ⊆ T then (-1) ^ (T.card - U.card) * φ (ind U) else 0 := by
  rw [← Finset.sum_filter, moebius]
  congr 1
  ext U
  simp only [Finset.mem_powerset, Finset.mem_filter]
  exact ⟨fun h => ⟨hs (Finset.mem_powerset.mpr h), h⟩, fun h => h.2⟩

/-- **Möbius inversion on the Boolean cube**: `φ = Σ_T q_T(φ) x_T`. -/
theorem moebius_inversion (φ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    φ x = ∑ T ∈ (Finset.univ : Finset ι).powerset, moebius φ T * mono T x := by
  set V := Finset.univ.filter fun i => x i = 1
  have hx : x = ind V := by
    funext i
    simp only [ind, V, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_cases (x i) with h | h <;> simp [h]
  rw [hx]
  simp only [mono_ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset ι).powerset.filter (· ⊆ V) = V.powerset := by
    ext X
    simp
  rw [hfilt, Finset.sum_congr rfl fun T _ => moebius_eq_sum φ T (Finset.univ : Finset ι).powerset
    (fun U _ => Finset.mem_powerset.mpr (Finset.subset_univ U)), Finset.sum_comm]
  have hinner : ∀ U ∈ (Finset.univ : Finset ι).powerset,
      ∑ T ∈ V.powerset, (if U ⊆ T then (-1) ^ (T.card - U.card) * φ (ind U) else 0) =
        if U = V then φ (ind V) else 0 := by
    intro U _
    by_cases hUV : U ⊆ V
    · have : ∀ X ∈ V.powerset, (if U ⊆ X then (-1 : ℝ) ^ (X.card - U.card) * φ (ind U) else 0) =
          ((-1) ^ U.card * φ (ind U)) * (if U ⊆ X then (-1 : ℝ) ^ X.card else 0) := by
        intro X _
        split_ifs with hUX
        · rw [neg_one_pow_sub (Finset.card_le_card hUX)]
          ring
        · rw [mul_zero]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_superset_neg_one_pow hUV]
      split_ifs with h
      · subst h
        rw [mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      · rw [mul_zero]
    · rw [ite_eq_right (fun h : U = V => hUV (h ▸ Finset.Subset.refl U))]
      refine Finset.sum_eq_zero fun X hX => ?_
      rw [ite_eq_right (fun h : U ⊆ X => hUV (h.trans (Finset.mem_powerset.mp hX)))]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp

/-- A phase polynomial with real coefficients `q_S`: `Σ_S q_S x_S`. -/
noncomputable def polyPhase (q : Finset ι → ℝ) : (ι → ZMod 2) → ℝ :=
  fun x => ∑ S ∈ (Finset.univ : Finset ι).powerset, q S * mono S x

/-- **Uniqueness of the multilinear coefficients**: `q_T(Σ_S q_S x_S) = q_T`. -/
theorem moebius_polyPhase (q : Finset ι → ℝ) (T : Finset ι) : moebius (polyPhase q) T = q T := by
  rw [moebius]
  simp only [polyPhase, mono_ind, mul_ite, mul_one, mul_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hS : ∀ S ∈ (Finset.univ : Finset ι).powerset,
      ∑ U ∈ T.powerset, (if S ⊆ U then (-1) ^ (T.card - U.card) * q S else 0) =
        if S = T then q T else 0 := by
    intro S _
    by_cases hST : S ⊆ T
    · have : ∀ U ∈ T.powerset, (if S ⊆ U then (-1 : ℝ) ^ (T.card - U.card) * q S else 0) =
          ((-1) ^ T.card * q S) * (if S ⊆ U then (-1 : ℝ) ^ U.card else 0) := by
        intro U hU
        split_ifs
        · rw [neg_one_pow_sub (Finset.card_le_card (Finset.mem_powerset.mp hU))]
          ring
        · rw [mul_zero]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_superset_neg_one_pow hST]
      split_ifs with h
      · subst h
        rw [mul_assoc, mul_comm (q S), ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
          one_pow, one_mul]
      · rw [mul_zero]
    · rw [ite_eq_right (fun h : S = T => hST (h ▸ Finset.Subset.refl S))]
      refine Finset.sum_eq_zero fun U hU => ?_
      rw [ite_eq_right (fun h : S ⊆ U => hST (h.trans (Finset.mem_powerset.mp hU)))]
  rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq']
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem PhaseLevel.sum {k : ℕ} {α : Type*} (s : Finset α) (f : α → (ι → ZMod 2) → ℝ)
    (h : ∀ a ∈ s, PhaseLevel k (f a)) : PhaseLevel k fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (fun x : ι → ZMod 2 => ∑ a ∈ (∅ : Finset α), f a x) = 0 := by
      funext x
      simp
    rw [this]
    exact .zero
  | insert a s ha ih =>
    have : (fun x => ∑ b ∈ insert a s, f b x) = f a + fun x => ∑ b ∈ s, f b x := by
      funext x
      rw [Finset.sum_insert ha, Pi.add_apply]
    rw [this]
    exact .add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- **Cui–Gottesman–Krishna for qubits** (`eq:refined-level`, both directions): `D_φ ∈ 𝒞_{k+1}`
iff `2^{k + 2 - |T|} q_T(φ) ∈ ℤ` for every nonempty `T`. -/
theorem phaseGate_mem_cliffordLevel_iff (k : ℕ) (φ : (ι → ZMod 2) → ℝ) :
    phaseGate φ ∈ cliffordLevel 2 ι k ↔
      ∀ T : Finset ι, T.Nonempty → ∃ n : ℤ, 2 ^ (k + 2 - T.card) * moebius φ T = n := by
  constructor
  · intro h T hT
    obtain ⟨n, hn⟩ := sdiff_int_of_mem k h hT
    rw [sdiff_zero_eq] at hn
    rcases neg_one_pow_eq_or ℝ T.card with h1 | h1
    · exact ⟨n, by rw [← hn, h1]; ring⟩
    · exact ⟨-n, by rw [Int.cast_neg, ← hn, h1]; ring⟩
  · intro h
    have hφ : φ = fun x => ∑ T ∈ (Finset.univ : Finset ι).powerset, moebius φ T * mono T x :=
      funext (moebius_inversion φ)
    rw [hφ]
    refine phaseGate_mem_cliffordLevel k (PhaseLevel.sum _ _ fun T _ => ?_)
    rcases T.eq_empty_or_nonempty with he | hne
    · subst he
      simp only [mono, Finset.prod_empty, mul_one]
      exact .const _
    obtain ⟨n, hn⟩ := h T hne
    by_cases hc : T.card ≤ k + 2
    · exact .term _ (k + 2 - T.card) T n hn (by omega)
    · have h0 : k + 2 - T.card = 0 := by omega
      rw [h0, pow_zero, one_mul] at hn
      rw [hn]
      exact .int n T

/-- **`eq:refined-level` for a phase polynomial with real coefficients `q_S`**:
`D_{Σ q_S x_S} ∈ 𝒞_{k+1}` iff `2^{k+2-|T|} q_T ∈ ℤ` for every nonempty `T`. -/
theorem phaseGate_polyPhase_mem_iff (k : ℕ) (q : Finset ι → ℝ) :
    phaseGate (polyPhase q) ∈ cliffordLevel 2 ι k ↔
      ∀ T : Finset ι, T.Nonempty → ∃ n : ℤ, 2 ^ (k + 2 - T.card) * q T = n := by
  rw [phaseGate_mem_cliffordLevel_iff]
  simp only [moebius_polyPhase]

/-- The paper's phase polynomial `f_m = Σ_S a_S x_S` with integer coefficients and precision
`m`: the gate `D_{f_m} = diag(e^{2πi f_m(x)/2^m})` (`eq:phasepoly`) is `phaseGate (intPoly m a)`. -/
noncomputable def intPoly (m : ℕ) (a : Finset ι → ℤ) : (ι → ZMod 2) → ℝ :=
  polyPhase fun S => (a S : ℝ) / 2 ^ m

theorem exists_int_iff_dvd (e m : ℕ) (z : ℤ) :
    (∃ n : ℤ, (2 : ℝ) ^ e * ((z : ℝ) / 2 ^ m) = n) ↔ (2 ^ m : ℤ) ∣ 2 ^ e * z := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((2 ^ e * z : ℤ) : ℝ) = ((2 ^ m * n : ℤ) : ℝ) := by
      push_cast
      rw [← hn]
      field_simp
    exact_mod_cast this
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : ((2 ^ e * z : ℤ) : ℝ) = ((2 ^ m * c : ℤ) : ℝ) := by rw [hc]
    push_cast at this
    rw [mul_div_assoc', this]
    field_simp

/-- **`eq:refined-level` in divisibility form**: `D_{f_m} ∈ 𝒞_{k+1}` iff
`2^m ∣ 2^{k + 2 - |T|} a_T` for every nonempty `T`; equivalently
`(m - ν₂(a_T) - 1) + |T| ≤ k + 1` for every `a_T ≠ 0 (mod 2^m)`. Decidable for explicit data. -/
theorem phaseGate_intPoly_mem_iff (k m : ℕ) (a : Finset ι → ℤ) :
    phaseGate (intPoly m a) ∈ cliffordLevel 2 ι k ↔
      ∀ T : Finset ι, T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (k + 2 - T.card) * a T := by
  rw [intPoly, phaseGate_polyPhase_mem_iff]
  simp only [exists_int_iff_dvd]

end NLQC.Math