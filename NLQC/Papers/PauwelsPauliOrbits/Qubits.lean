module

public import NLQC.Papers.PauwelsPauliOrbits.TwoQubit

@[expose] public section

/-!
# Pauwels et al.: multi-qubit tetrahedral bases
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math NLQC.Core NLQC Complex

variable {n : ℕ}

/-- The all-ones configuration `1 = (1, …, 1)`. -/
def ones (n : ℕ) : Fin (n + 1) → ZMod 2 := fun _ => 1

theorem ones_add_ones : ones n + ones n = 0 := by
  funext i
  rfl

theorem upperOnes_mulVec_single_last :
    upperOnes 2 n *ᵥ Pi.single (Fin.last n) 1 = ones n := by
  funext i
  rw [mulVec_single_one]
  simp [upperOnes, ones, Fin.le_last]

theorem diffMat_mulVec_ones : diffMat 2 n *ᵥ ones n = Pi.single (Fin.last n) 1 :=
  diffMat_mulVec_const 1

theorem dropLast_last (g : Fin (n + 1) → ZMod 2) : dropLast 2 n g (Fin.last n) = 0 := by
  simp [dropLast]

/-- `b(h) = T h'` (`h' = dropLast h`), the joint eigenvector `Φ_h` is supported on `b(h)` and
`b(h) + 1`. -/
noncomputable def baseVec (h : Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  upperOnes 2 n *ᵥ dropLast 2 n h

theorem baseVec_last (h : Fin (n + 1) → ZMod 2) : baseVec h (Fin.last n) = 0 := by
  rw [baseVec, upperOnes_mulVec_apply, Finset.sum_eq_single (Fin.last n)]
  · simp [dropLast]
  · intro l _ hl
    have : ¬ Fin.last n ≤ l := fun h => hl (le_antisymm (Fin.le_last l) h)
    simp [this]
  · simp

theorem diffMat_mulVec_baseVec (h : Fin (n + 1) → ZMod 2) :
    diffMat 2 n *ᵥ baseVec h = dropLast 2 n h := by
  rw [baseVec, mulVec_mulVec, diffMat_mul_upperOnes, one_mulVec]

/-- The support condition of `Φ_h`: `(D y)_i = h_i` for `i < n` iff `y ∈ {b(h), b(h) + 1}`. -/
theorem support_iff (h y : Fin (n + 1) → ZMod 2) :
    (∀ i : Fin n, y i.castSucc - y i.succ = h i.castSucc) ↔
      y = baseVec h ∨ y = baseVec h + ones n := by
  have hD : ∀ y : Fin (n + 1) → ZMod 2, (∀ i : Fin n, y i.castSucc - y i.succ = h i.castSucc) ↔
      dropLast 2 n (diffMat 2 n *ᵥ y) = dropLast 2 n h := by
    intro y
    constructor
    · intro hy
      funext j
      simp only [dropLast]
      split_ifs with hj
      · rfl
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        rw [diffMat_mulVec_castSucc, hy]
    · intro hy i
      have := congrFun hy i.castSucc
      simp only [dropLast, Fin.castSucc_ne_last i, ↓reduceIte] at this
      rwa [diffMat_mulVec_castSucc] at this
  rw [hD]
  constructor
  · intro hy
    have hDy : diffMat 2 n *ᵥ y = dropLast 2 n h + y (Fin.last n) • Pi.single (Fin.last n) 1 := by
      funext j
      by_cases hj : j = Fin.last n
      · subst hj
        simp [diffMat_mulVec_last, dropLast]
      · have := congrFun hy j
        simp only [dropLast, hj, ↓reduceIte] at this
        simp [this, dropLast, hj]
    have hy' : y = baseVec h + y (Fin.last n) • ones n := by
      have := congrArg (fun v => upperOnes 2 n *ᵥ v) hDy
      simp only [mulVec_mulVec, upperOnes_mul_diffMat, one_mulVec, mulVec_add, mulVec_smul,
        upperOnes_mulVec_single_last] at this
      exact this
    rcases zmod_two_cases (y (Fin.last n)) with h0 | h1
    · left
      rw [hy', h0, zero_smul, add_zero]
    · right
      rw [hy', h1, one_smul]
  · rintro (rfl | rfl)
    · rw [diffMat_mulVec_baseVec]
      funext j
      simp only [dropLast]
      split_ifs <;> rfl
    · rw [mulVec_add, diffMat_mulVec_baseVec, diffMat_mulVec_ones]
      funext j
      simp only [dropLast, Pi.add_apply]
      split_ifs with hj
      · rfl
      · rw [Pi.single_eq_of_ne hj, add_zero]

theorem baseVec_ne {h : Fin (n + 1) → ZMod 2} : baseVec h ≠ baseVec h + ones n := by
  intro e
  have := congrFun e (Fin.last n)
  simp [baseVec_last, ones] at this

/-- **The joint eigenvectors are GHZ pairs**: `⟨Φ_h, ψ⟩ = (ψ(b) + (-1)^{h_n} ψ(b + 1))/√2`. -/
theorem inner_eigenvec_qubit (h : Fin (n + 1) → ZMod 2) (ψ : (Fin (n + 1) → ZMod 2) → ℂ) :
    star (eigenvec 2 n h) ⬝ᵥ ψ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (ψ (baseVec h) + ZMod.stdAddChar (h (Fin.last n)) * ψ (baseVec h + ones n)) := by
  rw [dotProduct, Fintype.sum_eq_add (baseVec h) (baseVec h + ones n) baseVec_ne]
  · simp only [Pi.star_apply, eigenvec_apply]
    have hp : ∀ y, y = baseVec h ∨ y = baseVec h + ones n →
        (∏ i : Fin n, if y i.castSucc - y i.succ = h i.castSucc then (1 : ℂ) else 0) = 1 := by
      intro y hy
      exact Finset.prod_eq_one fun i _ => by rw [ite_eq_left ((support_iff h y).mpr hy i)]
    rw [hp _ (Or.inl rfl), hp _ (Or.inr rfl), baseVec_last]
    simp only [Pi.add_apply, baseVec_last, zero_add, mul_zero, neg_zero,
      AddChar.map_zero_eq_one, one_mul, mul_one, star_mul', FourierMonomial.star_stdAddChar,
      neg_neg, ones, Complex.star_def, map_inv₀, Complex.conj_ofReal, Nat.cast_ofNat]
    ring
  · intro y ⟨hy1, hy2⟩
    have : ¬ ∀ i : Fin n, y i.castSucc - y i.succ = h i.castSucc := fun hy =>
      ((support_iff h y).mp hy).elim hy1 hy2
    push Not at this
    obtain ⟨i, hi⟩ := this
    simp only [Pi.star_apply, eigenvec_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    simp

theorem normSq_add_smul_sign (u v : ℂ) (s : ZMod 2) :
    Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u + ZMod.stdAddChar s * v)) =
      (Complex.normSq u + Complex.normSq v +
        2 * (if s = 0 then 1 else -1) * (star u * v).re) / 2 := by
  rw [Complex.normSq_mul, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num),
    Complex.normSq_add, stdAddChar_zmod_two]
  rcases zmod_two_cases s with rfl | rfl
  · simp only [↓reduceIte, one_mul, mul_one]
    have : (u * (starRingEnd ℂ) v).re = (star u * v).re := by
      rw [Complex.star_def, ← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [this]
    ring
  · simp only [one_ne_zero, ↓reduceIte, neg_one_mul, Complex.normSq_neg, map_neg, mul_neg,
      Complex.neg_re]
    have : (u * (starRingEnd ℂ) v).re = (star u * v).re := by
      rw [Complex.star_def, ← Complex.conj_re, map_mul, Complex.conj_conj]
    rw [this]
    ring

/-- **GHZ-pair criterion for qubit orbits**: the orbit of `ψ` is an orthonormal basis iff
`|ψ(x)|² + |ψ(x̄)|² = 2/2^N` and `Re(ψ(x)* ψ(x̄)) = 0` for all `x`. -/
theorem orbitU_qubit_mem_unitaryGroup_iff (ψ : (Fin (n + 1) → ZMod 2) → ℂ) :
    orbitU 2 n ψ ∈ unitaryGroup (Fin (n + 1) → ZMod 2) ℂ ↔
      ∀ x, Complex.normSq (ψ x) + Complex.normSq (ψ (x + ones n)) =
          2 * (Fintype.card (Fin (n + 1) → ZMod 2) : ℝ)⁻¹ ∧
        (star (ψ x) * ψ (x + ones n)).re = 0 := by
  rw [orbitU_mem_unitaryGroup_iff_normSq]
  simp only [inner_eigenvec_qubit, normSq_add_smul_sign]
  set c := (Fintype.card (Fin (n + 1) → ZMod 2) : ℝ)⁻¹
  -- `x̄ + 1 = x` and the pair condition is symmetric.
  have hsymm : ∀ x, (Complex.normSq (ψ x) + Complex.normSq (ψ (x + ones n)) = 2 * c ∧
      (star (ψ x) * ψ (x + ones n)).re = 0) ↔
      (Complex.normSq (ψ (x + ones n)) + Complex.normSq (ψ (x + ones n + ones n)) = 2 * c ∧
        (star (ψ (x + ones n)) * ψ (x + ones n + ones n)).re = 0) := by
    intro x
    rw [add_assoc, ones_add_ones, add_zero, add_comm (Complex.normSq _)]
    have : (star (ψ (x + ones n)) * ψ x).re = (star (ψ x) * ψ (x + ones n)).re := by
      rw [← Complex.conj_re]
      simp [mul_comm]
    rw [this]
  constructor
  · intro h x
    -- reduce to `x` with last coordinate `0`
    have key : ∀ x : Fin (n + 1) → ZMod 2, x (Fin.last n) = 0 →
        Complex.normSq (ψ x) + Complex.normSq (ψ (x + ones n)) = 2 * c ∧
          (star (ψ x) * ψ (x + ones n)).re = 0 := by
      intro x hx
      have hb : ∀ s : ZMod 2, baseVec (dropLast 2 n (diffMat 2 n *ᵥ x) +
          Pi.single (Fin.last n) s) = x := by
        intro s
        have hd : dropLast 2 n (dropLast 2 n (diffMat 2 n *ᵥ x) + Pi.single (Fin.last n) s) =
            diffMat 2 n *ᵥ x := by
          funext j
          simp only [dropLast, Pi.add_apply]
          split_ifs with hj
          · subst hj
            rw [diffMat_mulVec_last, hx]
          · rw [Pi.single_eq_of_ne hj, add_zero]
        rw [baseVec, hd, mulVec_mulVec, upperOnes_mul_diffMat, one_mulVec]
      have hl : ∀ s : ZMod 2, ((dropLast 2 n (diffMat 2 n *ᵥ x) +
          Pi.single (Fin.last n) s : Fin (n + 1) → ZMod 2)) (Fin.last n) = s := by
        intro s
        simp [dropLast]
      have h0 := h (dropLast 2 n (diffMat 2 n *ᵥ x) + Pi.single (Fin.last n) 0)
      have h1 := h (dropLast 2 n (diffMat 2 n *ᵥ x) + Pi.single (Fin.last n) 1)
      rw [hb, hl] at h0 h1
      simp only [↓reduceIte, one_ne_zero] at h0 h1
      constructor <;> linarith
    rcases zmod_two_cases (x (Fin.last n)) with hx | hx
    · exact key x hx
    · refine (hsymm x).mpr (key _ ?_)
      simp only [Pi.add_apply, hx, ones]
      rfl
  · intro h g
    obtain ⟨h1, h2⟩ := h (baseVec g)
    rw [h1, h2]
    ring

/-! ### The rectangular family -/

/-- **`ψ_rect^{(N)}`**, `N = n + 1`: amplitude `2^{-n/2}` on `|0 1 ⋯ 1⟩` and on `|1 j⟩`, `j ≠ 0`. -/
noncomputable def rectVec (n : ℕ) : (Fin (n + 1) → ZMod 2) → ℂ := fun y =>
  if (y 0 = 0 ∧ ∀ i, i ≠ 0 → y i = 1) ∨ (y 0 = 1 ∧ ∃ i, i ≠ 0 ∧ y i = 1) then
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ else 0

/-- Exactly one of `y`, `ȳ` lies in the support of `ψ_rect`. -/
theorem rect_support_xor (y : Fin (n + 1) → ZMod 2) :
    ((y 0 = 0 ∧ ∀ i, i ≠ 0 → y i = 1) ∨ (y 0 = 1 ∧ ∃ i, i ≠ 0 ∧ y i = 1)) ↔
      ¬ (((y + ones n) 0 = 0 ∧ ∀ i, i ≠ 0 → (y + ones n) i = 1) ∨
        ((y + ones n) 0 = 1 ∧ ∃ i, i ≠ 0 ∧ (y + ones n) i = 1)) := by
  have hflip : ∀ t : ZMod 2, (t + 1 = 0 ↔ t = 1) ∧ (t + 1 = 1 ↔ t = 0) := by
    intro t
    rcases zmod_two_cases t with rfl | rfl <;> decide
  simp only [Pi.add_apply, ones, (hflip _).1, (hflip _).2]
  rcases zmod_two_cases (y 0) with h | h
  · simp only [h, true_and, zero_ne_one, false_and, or_false, false_or]
    constructor
    · intro hall ⟨i, hi, hyi⟩
      rw [hall i hi] at hyi
      exact one_ne_zero hyi
    · intro hn i hi
      rcases zmod_two_cases (y i) with h' | h'
      · exact absurd ⟨i, hi, h'⟩ hn
      · exact h'
  · simp only [h, one_ne_zero, false_and, false_or, true_and, or_false]
    constructor
    · intro ⟨i, hi, hyi⟩ hall
      rw [hall i hi] at hyi
      exact zero_ne_one hyi
    · intro hn
      by_contra hall
      apply hn
      intro i hi
      rcases zmod_two_cases (y i) with h' | h'
      · exact h'
      · exact absurd ⟨i, hi, h'⟩ hall

/-- **The rectangular family is an orthonormal basis for every number of qubits.** -/
theorem rectVec_orthonormal (n : ℕ) :
    orbitU 2 n (rectVec n) ∈ unitaryGroup (Fin (n + 1) → ZMod 2) ℂ := by
  rw [orbitU_qubit_mem_unitaryGroup_iff]
  intro x
  have hcard : (Fintype.card (Fin (n + 1) → ZMod 2) : ℝ) = 2 ^ (n + 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  have hval : Complex.normSq (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹) = 2 * (2 ^ (n + 1) : ℝ)⁻¹ := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity), pow_succ]
    field_simp
  have hx := rect_support_xor x
  simp only [rectVec, hcard]
  by_cases h : (x 0 = 0 ∧ ∀ i, i ≠ 0 → x i = 1) ∨ (x 0 = 1 ∧ ∃ i, i ≠ 0 ∧ x i = 1)
  · rw [ite_eq_left h, ite_eq_right (hx.mp h)]
    simp [hval]
  · rw [ite_eq_right h, ite_eq_left (not_not.mp (mt hx.mpr h))]
    simp [hval]

/-! ### Party-permutation-invariant fiducials (Appendix B) -/

/-- The Hamming weight `|x|`. -/
def wt (x : Fin (n + 1) → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i = 1).card

theorem wt_le (x : Fin (n + 1) → ZMod 2) : wt x ≤ n + 1 := by
  rw [wt]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem wt_add_ones (x : Fin (n + 1) → ZMod 2) : wt (x + ones n) = n + 1 - wt x := by
  have hflip : ∀ i, (x + ones n) i = 1 ↔ ¬ x i = 1 := by
    intro i
    show x i + 1 = 1 ↔ ¬ x i = 1
    rcases zmod_two_cases (x i) with h | h <;> rw [h] <;> decide
  have h1 : wt (x + ones n) = (Finset.univ.filter fun i => ¬ x i = 1).card := by
    rw [wt]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hflip i
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (n + 1) => x i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  rw [h1, wt]
  omega

theorem exists_wt_eq {k : ℕ} (hk : k ≤ n + 1) : ∃ x : Fin (n + 1) → ZMod 2, wt x = k := by
  refine ⟨fun i => if (i : ℕ) < k then 1 else 0, ?_⟩
  rw [wt]
  have : (Finset.univ.filter fun i : Fin (n + 1) => (if (i : ℕ) < k then (1 : ZMod 2) else 0) = 1)
      = Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k := by
    ext i
    by_cases h : (i : ℕ) < k <;> simp [h]
  rw [this, Fin.card_filter_val_lt]
  omega

theorem card_qubits : (Fintype.card (Fin (n + 1) → ZMod 2) : ℝ) = 2 ^ (n + 1) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

/-- **Appendix B, orthonormality of PPI fiducials**: for `ψ(x) = c_{|x|}`, the orbit is an
orthonormal basis iff `|c_k|² + |c_{N-k}|² = 2/2^N` and `Re(c_k* c_{N-k}) = 0` for all
`k ≤ N` (`eq:orth_cstr_PPI`, solved: `q_k = 1/2^{N-1}`, `r_k = 0`). -/
theorem ppi_orthonormal_iff (c : ℕ → ℂ) :
    orbitU 2 n (fun x => c (wt x)) ∈ unitaryGroup (Fin (n + 1) → ZMod 2) ℂ ↔
      ∀ k, k ≤ n + 1 → Complex.normSq (c k) + Complex.normSq (c (n + 1 - k)) =
          2 / 2 ^ (n + 1) ∧ (star (c k) * c (n + 1 - k)).re = 0 := by
  rw [orbitU_qubit_mem_unitaryGroup_iff, card_qubits]
  simp only [wt_add_ones, ← div_eq_mul_inv]
  constructor
  · intro h k hk
    obtain ⟨x, rfl⟩ := exists_wt_eq hk
    exact h x
  · intro h x
    exact h (wt x) (wt_le x)

/-- **No PPI fiducial for an even number of qubits** (Appendix B). -/
theorem ppi_not_orthonormal_of_even (hN : Even (n + 1)) (c : ℕ → ℂ) :
    orbitU 2 n (fun x => c (wt x)) ∉ unitaryGroup (Fin (n + 1) → ZMod 2) ℂ := by
  rw [ppi_orthonormal_iff]
  intro h
  obtain ⟨r, hr⟩ := hN
  obtain ⟨h1, h2⟩ := h r (by omega)
  rw [show n + 1 - r = r by omega] at h1 h2
  have h3 : (star (c r) * c r).re = Complex.normSq (c r) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [h3] at h2
  rw [h2] at h1
  have : (0 : ℝ) < 2 / 2 ^ (n + 1) := by positivity
  linarith

/-- **The PPI family `eq:psiPPI_amplitudes_phases`** for `N = 2r + 1` qubits:
`c_k = cos θ_k e^{iα_k}/2^r`, `c_{N-k} = sin θ_k e^{i(α_k + π/2)}/2^r` for `k ≤ r`. -/
noncomputable def ppiFamily (r : ℕ) (θ α : ℕ → ℝ) : ℕ → ℂ := fun k =>
  if k ≤ r then ((Real.cos (θ k) / 2 ^ r : ℝ) : ℂ) * Complex.exp (α k * I)
  else ((Real.sin (θ (2 * r + 1 - k)) / 2 ^ r : ℝ) : ℂ) *
    Complex.exp ((α (2 * r + 1 - k) + Real.pi / 2 : ℝ) * I)

theorem normSq_ofReal_mul_exp (a t : ℝ) :
    Complex.normSq ((a : ℂ) * Complex.exp (t * I)) = a ^ 2 := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  ring

theorem re_star_mul_exp_quarter (a b α : ℝ) :
    (star ((a : ℂ) * Complex.exp (α * I)) *
      ((b : ℂ) * Complex.exp ((α + Real.pi / 2 : ℝ) * I))).re = 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem star_ofReal_mul_exp (a t : ℝ) :
    star ((a : ℂ) * Complex.exp (t * I)) = (a : ℂ) * Complex.exp (((-t : ℝ) : ℂ) * I) := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg] <;> ring

/-- **Odd `N`: the PPI family is an orthonormal basis.** -/
theorem ppiFamily_orthonormal (r : ℕ) (θ α : ℕ → ℝ) :
    orbitU 2 (2 * r) (fun x => ppiFamily r θ α (wt x)) ∈
      unitaryGroup (Fin (2 * r + 1) → ZMod 2) ℂ := by
  rw [ppi_orthonormal_iff]
  intro k hk
  have hpow : (2 : ℝ) / 2 ^ (2 * r + 1) = 1 / (2 ^ r) ^ 2 := by
    rw [← pow_mul, pow_succ]
    field_simp
    ring
  have hsc : ∀ t : ℝ, (Real.cos t / 2 ^ r) ^ 2 + (Real.sin t / 2 ^ r) ^ 2 = 1 / (2 ^ r) ^ 2 := by
    intro t
    rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]
  by_cases hkr : k ≤ r
  · have hk' : ¬ (2 * r + 1 - k ≤ r) := by omega
    have hkk : 2 * r + 1 - (2 * r + 1 - k) = k := by omega
    simp only [ppiFamily, hkr, hk', ↓reduceIte, hkk]
    refine ⟨?_, re_star_mul_exp_quarter _ _ _⟩
    rw [normSq_ofReal_mul_exp, normSq_ofReal_mul_exp, hpow, hsc]
  · have hk' : 2 * r + 1 - k ≤ r := by omega
    simp only [ppiFamily, hkr, hk', ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [normSq_ofReal_mul_exp, normSq_ofReal_mul_exp, hpow, add_comm, hsc]
    · have := re_star_mul_exp_quarter (Real.cos (θ (2 * r + 1 - k)) / 2 ^ r)
        (Real.sin (θ (2 * r + 1 - k)) / 2 ^ r) (α (2 * r + 1 - k))
      rw [← Complex.conj_re] at this
      rw [← this]
      simp only [map_mul, Complex.star_def, Complex.conj_conj]
      ring_nf

/-- Angles for one pair: `|u|² + |v|² = 1/4^r` and `Re(u* v) = 0` give
`u = cos θ e^{iα}/2^r`, `v = sin θ e^{i(α + π/2)}/2^r`. -/
theorem exists_pair_angles (r : ℕ) {u v : ℂ}
    (h1 : Complex.normSq u + Complex.normSq v = 1 / (2 ^ r) ^ 2) (h2 : (star u * v).re = 0) :
    ∃ θ α : ℝ, u = ((Real.cos θ / 2 ^ r : ℝ) : ℂ) * Complex.exp (α * I) ∧
      v = ((Real.sin θ / 2 ^ r : ℝ) : ℂ) * Complex.exp ((α + Real.pi / 2 : ℝ) * I) := by
  set s : ℝ := 2 ^ r with hs
  have hs0 : (0 : ℝ) < s := by positivity
  set U := (s : ℂ) * u
  set V := (s : ℂ) * v
  have hs0' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0.ne'
  have hU : u = (s : ℂ)⁻¹ * U := by
    simp only [U]
    rw [← mul_assoc, inv_mul_cancel₀ hs0', one_mul]
  have hV : v = (s : ℂ)⁻¹ * V := by
    simp only [V]
    rw [← mul_assoc, inv_mul_cancel₀ hs0', one_mul]
  have hUV : Complex.normSq U + Complex.normSq V = 1 := by
    simp only [U, V, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [← mul_add, h1]
    field_simp
  have hre : (star U * V).re = 0 := by
    simp only [U, V, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [show (s : ℂ) * (starRingEnd ℂ) u * ((s : ℂ) * v) = ((s * s : ℝ) : ℂ) * (star u * v) by
      rw [Complex.star_def]; push_cast; ring, Complex.re_ofReal_mul, h2, mul_zero]
  have hexp : ∀ t : ℝ, Complex.exp ((t + Real.pi / 2 : ℝ) * I) = I * Complex.exp (t * I) := by
    intro t
    rw [show ((t + Real.pi / 2 : ℝ) : ℂ) * I = t * I + ((Real.pi / 2 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_add, Complex.exp_mul_I (Real.pi / 2 : ℝ), ← ofReal_cos,
      ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  by_cases hU0 : U = 0
  · have hVn : ‖V‖ = 1 := by
      rw [hU0, map_zero, zero_add] at hUV
      exact norm_eq_one_of_normSq_eq_one hUV
    refine ⟨Real.pi / 2, Complex.arg V - Real.pi / 2, ?_, ?_⟩
    · rw [hU, hU0, Real.cos_pi_div_two]
      simp
    · have hV' : Complex.exp (Complex.arg V * I) = V := by
        simpa [hVn] using Complex.norm_mul_exp_arg_mul_I V
      rw [Real.sin_pi_div_two, show Complex.arg V - Real.pi / 2 + Real.pi / 2 = Complex.arg V by
        ring, hV]
      push_cast
      rw [hV']
      ring
  · set α := Complex.arg U
    have hUa : U = (‖U‖ : ℂ) * Complex.exp (α * I) := (Complex.norm_mul_exp_arg_mul_I U).symm
    have hUn : (0 : ℝ) < ‖U‖ := norm_pos_iff.mpr hU0
    -- `V e^{-iα}` is purely imaginary
    set w := V * Complex.exp (((-α : ℝ) : ℂ) * I)
    have hw : w.re = 0 := by
      have : star U * V = (‖U‖ : ℂ) * w := by
        calc star U * V = star ((‖U‖ : ℂ) * Complex.exp (α * I)) * V := by rw [← hUa]
          _ = (‖U‖ : ℂ) * w := by rw [star_ofReal_mul_exp]; simp only [w]; ring
      rw [this, Complex.re_ofReal_mul] at hre
      exact (mul_eq_zero.mp hre).resolve_left hUn.ne'
    have hVw : V = I * (w.im : ℂ) * Complex.exp (α * I) := by
      have hw' : w = (w.im : ℂ) * I := by
        apply Complex.ext <;> simp [hw]
      have : V = w * Complex.exp (α * I) := by
        simp only [w]
        rw [mul_assoc, ← Complex.exp_add, show ((-α : ℝ) : ℂ) * I + α * I = 0 by push_cast; ring,
          Complex.exp_zero, mul_one]
      rw [this]
      nth_rewrite 1 [hw']
      ring
    -- `|U|² + (Im w)² = 1`
    have hnorm : ‖U‖ ^ 2 + w.im ^ 2 = 1 := by
      have hVn : Complex.normSq V = w.im ^ 2 := by
        rw [hVw, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
          Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
        ring
      rw [← hUV, hVn, Complex.normSq_eq_norm_sq]
    set z : ℂ := (‖U‖ : ℂ) + (w.im : ℂ) * I
    have hz : ‖z‖ = 1 := by
      apply norm_eq_one_of_normSq_eq_one
      rw [Complex.normSq_apply]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      nlinarith [hnorm]
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
    refine ⟨Complex.arg z, α, ?_, ?_⟩
    · rw [Complex.cos_arg hz0, hz, div_one, hU, hUa]
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im]
      push_cast
      ring
    · rw [Complex.sin_arg, hz, div_one, hexp, hV, hVw]
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      push_cast
      ring

/-- **Odd `N`: every orthonormal PPI fiducial is of the form `eq:psiPPI_amplitudes_phases`.** -/
theorem exists_ppiFamily_of_orthonormal (r : ℕ) (c : ℕ → ℂ)
    (h : orbitU 2 (2 * r) (fun x => c (wt x)) ∈ unitaryGroup (Fin (2 * r + 1) → ZMod 2) ℂ) :
    ∃ θ α : ℕ → ℝ, ∀ k, k ≤ 2 * r + 1 → c k = ppiFamily r θ α k := by
  rw [ppi_orthonormal_iff] at h
  have hpow : (2 : ℝ) / 2 ^ (2 * r + 1) = 1 / (2 ^ r) ^ 2 := by
    rw [← pow_mul, pow_succ]
    field_simp
    ring
  have hpair : ∀ k, ∃ θα : ℝ × ℝ, k ≤ r →
      c k = ((Real.cos θα.1 / 2 ^ r : ℝ) : ℂ) * Complex.exp (θα.2 * I) ∧
        c (2 * r + 1 - k) = ((Real.sin θα.1 / 2 ^ r : ℝ) : ℂ) *
          Complex.exp ((θα.2 + Real.pi / 2 : ℝ) * I) := by
    intro k
    by_cases hk : k ≤ r
    · obtain ⟨h1, h2⟩ := h k (by omega)
      rw [hpow] at h1
      obtain ⟨θ, α, hu, hv⟩ := exists_pair_angles r h1 h2
      exact ⟨(θ, α), fun _ => ⟨hu, hv⟩⟩
    · exact ⟨(0, 0), fun hk' => absurd hk' hk⟩
  choose θα hθα using hpair
  refine ⟨fun k => (θα k).1, fun k => (θα k).2, fun k hk => ?_⟩
  by_cases hkr : k ≤ r
  · simp only [ppiFamily, hkr, ↓reduceIte]
    exact (hθα k hkr).1
  · have hk' : 2 * r + 1 - k ≤ r := by omega
    simp only [ppiFamily, hkr, ↓reduceIte]
    have := (hθα (2 * r + 1 - k) hk').2
    rwa [show 2 * r + 1 - (2 * r + 1 - k) = k by omega] at this

/-! ### Polynomial bases on `N` qubits -/

/-- The orbit basis of the normal-form fiducial of `D_{f_m}`, `f_m = Σ_S a_S x_S mod 2^m`. -/
noncomputable def qubitBasis (n m : ℕ) (a : Finset (Fin (n + 1)) → ℤ) :
    Matrix (Fin (n + 1) → ZMod 2) (Fin (n + 1) → ZMod 2) ℂ :=
  orbitU 2 n (fiducial 2 n fun h => expPhase (intPoly m a h))

/-- **Level of a polynomial basis** (paper level `k + 2 ≥ 2`): decidable divisibility. -/
theorem qubitBasis_mem_iff (n m : ℕ) (a : Finset (Fin (n + 1)) → ℤ) (k : ℕ) :
    qubitBasis n m a ∈ cliffordLevel 2 (Fin (n + 1)) (k + 1) ↔
      ∀ T : Finset (Fin (n + 1)), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (k + 1 + 2 - T.card) * a T := by
  rw [qubitBasis, orbitU_fiducial, fidPrep_mem_cliffordLevel_iff]
  exact phaseGate_intPoly_mem_iff (k + 1) m a

/-- The normal-form fiducial on qubits: `ψ_D(y) = (√(2^N) √2)⁻¹ (d(h₀) + (-1)^{y_n} d(h₁))` with
`h_s = (D y)' + s e_n`. -/
theorem fiducial_qubit_apply (dv : (Fin (n + 1) → ZMod 2) → ℂ) (y : Fin (n + 1) → ZMod 2) :
    fiducial 2 n dv y = ((Real.sqrt (Fintype.card (Fin (n + 1) → ZMod 2)) : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (dv (dropLast 2 n (diffMat 2 n *ᵥ y)) +
        ZMod.stdAddChar (y (Fin.last n)) *
          dv (dropLast 2 n (diffMat 2 n *ᵥ y) + Pi.single (Fin.last n) 1))) := by
  rw [fiducial_eq_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  set h0 := dropLast 2 n (diffMat 2 n *ᵥ y)
  have hne : h0 ≠ h0 + Pi.single (Fin.last n) 1 := by
    intro e
    have := congrFun e (Fin.last n)
    simp [h0, dropLast] at this
  have hsupp : ∀ h : Fin (n + 1) → ZMod 2,
      (∀ i : Fin n, y i.castSucc - y i.succ = h i.castSucc) ↔
        (h = h0 ∨ h = h0 + Pi.single (Fin.last n) 1) := by
    intro h
    constructor
    · intro hy
      have hd : dropLast 2 n h = h0 := by
        funext j
        simp only [h0, dropLast]
        split_ifs with hj
        · rfl
        · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          rw [diffMat_mulVec_castSucc, hy]
      have : h = h0 + Pi.single (Fin.last n) (h (Fin.last n)) := by
        funext j
        by_cases hj : j = Fin.last n
        · subst hj
          simp [h0, dropLast]
        · have := congrFun hd j
          simp only [dropLast, hj, ↓reduceIte] at this
          simp [← this, hj]
      rcases zmod_two_cases (h (Fin.last n)) with hl | hl
      · left
        rw [this, hl, Pi.single_zero, add_zero]
      · right
        rw [this, hl]
    · rintro (rfl | rfl) i
      · simp [h0, dropLast, Fin.castSucc_ne_last, diffMat_mulVec_castSucc]
      · simp [h0, dropLast, Fin.castSucc_ne_last, diffMat_mulVec_castSucc]
  rw [Fintype.sum_eq_add h0 (h0 + Pi.single (Fin.last n) 1) hne]
  · simp only [eigenvec_apply]
    rw [Finset.prod_eq_one fun i _ => ite_eq_left ((hsupp h0).mpr (Or.inl rfl) i),
      Finset.prod_eq_one fun i _ => ite_eq_left ((hsupp _).mpr (Or.inr rfl) i)]
    simp [h0, dropLast]
    ring
  · intro h ⟨h1, h2⟩
    have : ¬ ∀ i : Fin n, y i.castSucc - y i.succ = h i.castSucc := fun hy =>
      ((hsupp h).mp hy).elim h1 h2
    push Not at this
    obtain ⟨i, hi⟩ := this
    simp only [eigenvec_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    simp

/-! ### Localization for groupings of qubits -/

/-- **Paper level 2 on any equal bipartition**: the one-round protocol with the maximally
entangled state of rank `2^{|κ|}` (`|κ|` Bell pairs). -/
theorem qubitBasis_isLocalizable_one {κ : Type} [Fintype κ] [DecidableEq κ]
    (σ : Fin (n + 1) ≃ κ ⊕ κ) {m : ℕ} {a : Finset (Fin (n + 1)) → ℤ}
    (h : ∀ T : Finset (Fin (n + 1)), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (1 + 2 - T.card) * a T) :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis σ (qubitBasis n m a))) (2 ^ Fintype.card κ) :=
  orbitBasis_isLocalizable_one σ (isUnimodular_expPhase _)
    ((phaseGate_intPoly_mem_iff 1 m a).mpr h)

/-- **Paper level 3 on any equal bipartition**: the three-ebit protocol with the maximally
entangled state of rank `2^{3|κ|}` (`3|κ|` Bell pairs). -/
theorem qubitBasis_isLocalizable_two {κ : Type} [Fintype κ] [DecidableEq κ]
    (σ : Fin (n + 1) ≃ κ ⊕ κ) {m : ℕ} {a : Finset (Fin (n + 1)) → ℤ}
    (h : ∀ T : Finset (Fin (n + 1)), T.Nonempty → (2 ^ m : ℤ) ∣ 2 ^ (2 + 2 - T.card) * a T) :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis σ (qubitBasis n m a)))
      ((2 ^ Fintype.card κ) ^ 3) :=
  orbitBasis_isLocalizable_two σ (isUnimodular_expPhase _)
    ((phaseGate_intPoly_mem_iff 2 m a).mpr h)

/-- Four qubits split `{0, 1} | {2, 3}`. -/
def fourSplit : Fin (3 + 1) ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm

/-- `z₁ z₂ z₃ mod 2` on four qubits. -/
def cubicPoly4 : Finset (Fin 4) → ℤ := fun T => if T = {0, 1, 2} then 1 else 0

/-- `z₁ z₂ mod 2` on four qubits (a Clifford phase). -/
def quadPoly4 : Finset (Fin 4) → ℤ := fun T => if T = {0, 1} then 1 else 0

/-- The four-qubit basis of `z₁ z₂ z₃ mod 2` is exactly at level 3. -/
theorem cubicPoly4_level :
    qubitBasis 3 1 cubicPoly4 ∈ cliffordLevel 2 (Fin (3 + 1)) 2 ∧
      qubitBasis 3 1 cubicPoly4 ∉ cliffordLevel 2 (Fin (3 + 1)) 1 :=
  ⟨(qubitBasis_mem_iff 3 1 _ 1).mpr (by decide), by rw [qubitBasis_mem_iff 3 1 _ 0]; decide⟩

/-- **Four qubits, two per party**: the level-3 basis of `z₁ z₂ z₃ mod 2` is localized by the
three-ebit protocol on pairs of qubits, with six Bell pairs (rank `64`). -/
theorem cubicPoly4_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis fourSplit (qubitBasis 3 1 cubicPoly4))) 64 := by
  have := qubitBasis_isLocalizable_two fourSplit (m := 1) (a := cubicPoly4) (by decide)
  simpa using this

/-- **Four qubits, two per party**: the Clifford basis of `z₁ z₂ mod 2` with two Bell pairs. -/
theorem quadPoly4_isLocalizable :
    IsLocalizableWithMaxEnt (pvmProj (splitBasis fourSplit (qubitBasis 3 1 quadPoly4))) 4 := by
  have := qubitBasis_isLocalizable_one fourSplit (m := 1) (a := quadPoly4) (by decide)
  simpa using this

end NLQC.Papers.PauwelsPauliOrbits
