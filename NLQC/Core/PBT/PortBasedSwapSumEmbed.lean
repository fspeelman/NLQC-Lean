module

public import NLQC.Core.PBT.PortBasedSwapSum

@[expose] public section

/-!
# Section 2's reduced model inside the full enlarged registers
-/

namespace NLQC.Core.PortBased

open Matrix Finset Function NLQC.Math
open scoped ComplexOrder MatrixOrder

variable {m N d : ℕ}

/-- The data levels `Fin d ↪ Fin D`. -/
def flagDataEmb (hdD : d ≤ m + 1) : Fin d → Fin (m + 1) := Fin.castLE hdD

theorem flagDataEmb_injective (hdD : d ≤ m + 1) : Injective (flagDataEmb hdD) :=
  Fin.castLE_injective hdD

theorem flagDataEmb_lt (hdD : d ≤ m + 1) (c : Fin d) :
    ((flagDataEmb hdD c : Fin (m + 1)) : ℕ) < d :=
  c.2

/-- **The inclusion `J`** of Section 2's reduced space into the full enlarged registers. -/
noncomputable def flagInclusion (hdD : d ≤ m + 1) (N : ℕ) :
    Matrix (Alice (Fin (m + 1)) N) (Alice (Fin d) N ⊕ PortFlag (Fin d) N) ℂ :=
  of fun p x => Sum.elim
    (fun q => if p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2 then 1 else 0)
    (fun y => ((√((d : ℝ) / N) : ℝ) : ℂ) *
      if d ≤ (p.1 : ℕ) ∧ p.2 y.1 = p.1 ∧ rest y.1 p.2 = flagDataEmb hdD ∘ y.2 then 1 else 0) x

/-- The frame of `S_f` on the full registers: column `(i, w)` is `|β⟩_{CAᵢ} ⊗ |w⟩`. -/
noncomputable def betaFrame (m d N : ℕ) :
    Matrix (Alice (Fin (m + 1)) N) (PortFlag (Fin (m + 1)) N) ℂ :=
  of fun p y => eprFlagBeta (m + 1) d (p.1, p.2 y.1) * if rest y.1 p.2 = y.2 then 1 else 0

/-- The column embedding `(i, w) ↦ (i, w)` of the flag labels. -/
noncomputable def flagColEmb (hdD : d ≤ m + 1) (N : ℕ) :
    Matrix (PortFlag (Fin (m + 1)) N) (PortFlag (Fin d) N) ℂ :=
  of fun y z => if y.1 = z.1 ∧ ∀ k : Fin N, ∀ (h1 : k ≠ y.1) (h2 : k ≠ z.1),
    y.2 ⟨k, h1⟩ = flagDataEmb hdD (z.2 ⟨k, h2⟩) then 1 else 0

theorem eprFlagGram_eq_betaFrame :
    eprFlagGram m d N = betaFrame m d N * (betaFrame m d N)ᴴ := by
  ext p q
  simp only [eprFlagGram, portPairOp, betaFrame, Matrix.sum_apply, of_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_sigma, star_mul', star_ite_one_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (rest i p.2)]
  · by_cases h : rest i p.2 = rest i q.2 <;> simp [h, eq_comm]
  · intro w _ hw; simp [Ne.symm hw]
  · simp

theorem eprFlagBeta_apply (x y : Fin (m + 1)) :
    eprFlagBeta (m + 1) d (x, y) = (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * if x = y then 1 else 0 := by
  simp [eprFlagBeta, levelPairVec]

/-- Summing over Alice's registers with port `i` tied to the input and the other ports fixed. -/
theorem sum_tied_port {α : Type} [Fintype α] [DecidableEq α] (i : Fin N) (v : Rest α N i)
    (g : α → ℂ) :
    ∑ p : Alice α N, (if p.2 i = p.1 ∧ rest i p.2 = v then g p.1 else 0) = ∑ c, g c := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : ∀ a : Fin N → α, (if a i = c ∧ rest i a = v then g c else 0) =
      if a = join i c v then g c else 0 := fun a => by
    simp only [join_eq_iff]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rest_eq_comp_iff (hdD : d ≤ m + 1) (i : Fin N) (w : Rest (Fin d) N i)
    (w' : Rest (Fin d) N i) :
    (flagDataEmb hdD ∘ w = flagDataEmb hdD ∘ w') ↔ w = w' :=
  (flagDataEmb_injective hdD).comp_left.eq_iff

/-- The number of flag levels is `N/d`. -/
theorem sum_flag_levels {d N : ℕ} (hD : m + 1 = d + N / d) :
    ∑ c : Fin (m + 1), (if d ≤ (c : ℕ) then (1 : ℂ) else 0) = ((N / d : ℕ) : ℂ) := by
  rw [Finset.sum_boole]
  have := card_flagLevels (D := m + 1) d
  rw [show m + 1 - d = N / d by rw [hD, Nat.add_sub_cancel_left]] at this
  rw [← this]
  rfl

/-- **`J` is an isometry** (`d ∣ N`, `D = d + N/d`). -/
theorem conjTranspose_flagInclusion_mul_self (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) :
    (flagInclusion hdD N)ᴴ * flagInclusion hdD N = 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcf : ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√((d : ℝ) / N) : ℝ) : ℂ) * ((N / d : ℕ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    have hcast : ((N / d : ℕ) : ℝ) = (N : ℝ) / d := Nat.cast_div hdN hdR.ne'
    rw [show ((N / d : ℕ) : ℂ) = (((N / d : ℕ) : ℝ) : ℂ) by push_cast; rfl, hcast,
      ← Complex.ofReal_mul, div_mul_div_comm, mul_comm (d : ℝ) N, div_self (by positivity)]
    simp
  ext x y
  rw [Matrix.mul_apply]
  rcases x with q | ⟨i, w⟩ <;> rcases y with q' | ⟨j, w'⟩
  · -- data, data
    simp only [flagInclusion, conjTranspose_apply, of_apply, Sum.elim_inl, star_ite_one_zero,
      Matrix.one_apply, Sum.inl.injEq]
    rw [Finset.sum_eq_single (flagDataEmb hdD q.1, flagDataEmb hdD ∘ q.2)]
    · simp only [true_and, ite_true, one_mul]
      have : (flagDataEmb hdD q.1 = flagDataEmb hdD q'.1 ∧
          flagDataEmb hdD ∘ q.2 = flagDataEmb hdD ∘ q'.2) ↔ q = q' := by
        rw [(flagDataEmb_injective hdD).eq_iff, (flagDataEmb_injective hdD).comp_left.eq_iff,
          Prod.ext_iff]
      simp only [this]
    · rintro p _ hp
      have : ¬ (p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2) := fun h =>
        hp (Prod.ext h.1 h.2)
      simp [this]
    · simp
  · -- data, flag
    simp only [flagInclusion, conjTranspose_apply, of_apply, Sum.elim_inl, Sum.elim_inr,
      star_ite_one_zero, Matrix.one_apply, reduceCtorEq, ite_false]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h : p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨rfl, rfl⟩ := h
      have : ¬ d ≤ ((flagDataEmb hdD q.1 : Fin (m + 1)) : ℕ) :=
        not_le.mpr (flagDataEmb_lt hdD _)
      simp [this]
    · simp [h]
  · -- flag, data
    simp only [flagInclusion, conjTranspose_apply, of_apply, Sum.elim_inl, Sum.elim_inr,
      star_mul', star_ite_one_zero, Matrix.one_apply, reduceCtorEq, ite_false]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h : p.1 = flagDataEmb hdD q'.1 ∧ p.2 = flagDataEmb hdD ∘ q'.2
    · obtain ⟨p1, p2⟩ := p
      obtain ⟨rfl, rfl⟩ := h
      have : ¬ d ≤ ((flagDataEmb hdD q'.1 : Fin (m + 1)) : ℕ) :=
        not_le.mpr (flagDataEmb_lt hdD _)
      simp [this]
    · simp [h]
  · -- flag, flag
    simp only [flagInclusion, conjTranspose_apply, of_apply, Sum.elim_inr, star_mul',
      star_ite_one_zero, Matrix.one_apply, Sum.inr.injEq, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      by_cases hww : w = w'
      · subst hww
        simp only [ite_true]
        have e1 : ∀ p : Alice (Fin (m + 1)) N,
            (((√((d : ℝ) / N) : ℝ) : ℂ) * (if d ≤ (p.1 : ℕ) ∧ p.2 i = p.1 ∧
              rest i p.2 = flagDataEmb hdD ∘ w then 1 else 0)) *
            (((√((d : ℝ) / N) : ℝ) : ℂ) * (if d ≤ (p.1 : ℕ) ∧ p.2 i = p.1 ∧
              rest i p.2 = flagDataEmb hdD ∘ w then 1 else 0)) =
            if p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w then
              ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√((d : ℝ) / N) : ℝ) : ℂ) *
                (if d ≤ (p.1 : ℕ) then 1 else 0) else 0 := by
          intro p
          by_cases h1 : d ≤ (p.1 : ℕ) <;> by_cases h2 : p.2 i = p.1 ∧
            rest i p.2 = flagDataEmb hdD ∘ w <;> simp [h1, h2]
        simp only [e1]
        rw [show (∑ p : Alice (Fin (m + 1)) N, if p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w
            then ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√((d : ℝ) / N) : ℝ) : ℂ) *
              (if d ≤ (p.1 : ℕ) then 1 else 0) else 0) =
            ∑ c : Fin (m + 1), ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√((d : ℝ) / N) : ℝ) : ℂ) *
              (if d ≤ (c : ℕ) then 1 else 0) from sum_tied_port i (flagDataEmb hdD ∘ w)
            (fun c => ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√((d : ℝ) / N) : ℝ) : ℂ) *
              (if d ≤ (c : ℕ) then 1 else 0)),
          ← Finset.mul_sum, sum_flag_levels hD, hcf]
      · have hne : ¬ (⟨i, w⟩ : PortFlag (Fin d) N) = ⟨i, w'⟩ := by
          rw [Sigma.mk.inj_iff]; simp [hww]
        simp only [hne, ite_false]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h1 : d ≤ (p.1 : ℕ) ∧ p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w
        · have : ¬ (d ≤ (p.1 : ℕ) ∧ p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w') := by
            rintro ⟨-, -, h3⟩
            exact hww ((rest_eq_comp_iff hdD i w w').mp (h1.2.2.symm.trans h3))
          simp only [this, ite_false, mul_zero]
        · simp [h1]
    · have hne : ¬ (⟨i, w⟩ : PortFlag (Fin d) N) = ⟨j, w'⟩ := by
        rw [Sigma.mk.inj_iff]; simp [hij]
      simp only [hne, ite_false]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : d ≤ (p.1 : ℕ) ∧ p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w
      · have : ¬ (d ≤ (p.1 : ℕ) ∧ p.2 j = p.1 ∧ rest j p.2 = flagDataEmb hdD ∘ w') := by
          rintro ⟨-, h2, -⟩
          have h3 := congrFun h1.2.2 ⟨j, Ne.symm hij⟩
          simp only [rest, Function.comp_apply] at h3
          have := flagDataEmb_lt hdD (w ⟨j, Ne.symm hij⟩)
          rw [← h3, h2] at this
          exact absurd h1.1 (not_le.mpr this)
        simp only [this, ite_false, mul_zero]
      · simp [h1]

/-! ### The two frames -/

theorem rest_comp {α β : Type} (f : α → β) (i : Fin N) (b : Fin N → α) :
    rest i (f ∘ b) = f ∘ rest i b := rfl

theorem forall_rest_eq_iff (hdD : d ≤ m + 1) (i : Fin N) (w' : Rest (Fin (m + 1)) N i)
    (w : Rest (Fin d) N i) :
    (∀ k : Fin N, ∀ (h1 : k ≠ i) (h2 : k ≠ i), w' ⟨k, h1⟩ = flagDataEmb hdD (w ⟨k, h2⟩)) ↔
      w' = flagDataEmb hdD ∘ w := by
  constructor
  · intro h; funext k; exact h k.1 k.2 k.2
  · rintro rfl k h1 h2; rfl

/-- The data part of `J B`: `∑_q [p = (e q.1, e ∘ q.2)] [q.2 = join j q.1 w]`. -/
theorem sum_flagInclusion_data (hdD : d ≤ m + 1) (p : Alice (Fin (m + 1)) N) (j : Fin N)
    (w : Rest (Fin d) N j) :
    ∑ q : Alice (Fin d) N,
      (if p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2 then (1 : ℂ) else 0) *
        (if q.2 = join j q.1 w then 1 else 0) =
      if (p.1 : ℕ) < d ∧ p.2 j = p.1 ∧ rest j p.2 = flagDataEmb hdD ∘ w then 1 else 0 := by
  by_cases hC : (p.1 : ℕ) < d ∧ p.2 j = p.1 ∧ rest j p.2 = flagDataEmb hdD ∘ w
  · set c0 : Fin d := ⟨p.1, hC.1⟩
    have hc0 : flagDataEmb hdD c0 = p.1 := Fin.ext rfl
    have hp2 : p.2 = flagDataEmb hdD ∘ join j c0 w := by
      rw [eq_iff_apply_rest p.2 _ j]
      refine ⟨?_, ?_⟩
      · rw [Function.comp_apply, join_apply_self, hc0, hC.2.1]
      · rw [rest_comp, rest_join, hC.2.2]
    rw [Finset.sum_eq_single (c0, join j c0 w)]
    · simp [hc0, hp2, hC, rest_comp, rest_join]
    · rintro ⟨c, a⟩ _ hq
      by_cases h1 : p.1 = flagDataEmb hdD c ∧ p.2 = flagDataEmb hdD ∘ a
      · have hc : c = c0 := (flagDataEmb_injective hdD) (by rw [hc0, h1.1])
        subst hc
        have ha : a ≠ join j c0 w := fun h => hq (by rw [h])
        simp [ha]
      · simp [h1]
    · simp
  · refine (Finset.sum_eq_zero fun q _ => ?_).trans (by simp [hC])
    by_cases h1 : p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2
    · by_cases h2 : q.2 = join j q.1 w
      · exfalso
        apply hC
        refine ⟨by rw [h1.1]; exact flagDataEmb_lt hdD _, ?_, ?_⟩
        · rw [h1.2, h1.1, Function.comp_apply, h2, join_apply_self]
        · rw [h1.2, rest_comp, h2, rest_join]
      · simp [h2]
    · simp [h1]

theorem flag_const_mul_sqrt_weight {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√(reflectionWeight (Fin d) N) : ℝ) : ℂ) =
      (((√(d : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Complex.ofReal_mul, reflectionWeight, Fintype.card_fin, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 2
  field_simp

theorem flag_const_sq_mul {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N) :
    ((√((d : ℝ) / N) : ℝ) : ℂ) * ((√((d : ℝ) / N) : ℝ) : ℂ) * ((N / d : ℕ) : ℂ) = 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hcast : ((N / d : ℕ) : ℝ) = (N : ℝ) / d := Nat.cast_div hdN hdR.ne'
  rw [show ((N / d : ℕ) : ℂ) = (((N / d : ℕ) : ℝ) : ℂ) by push_cast; rfl, hcast,
    ← Complex.ofReal_mul, div_mul_div_comm, mul_comm (d : ℝ) N, div_self (by positivity)]
  simp

/-- **`J B = B_f P`**: `J` maps Section 2's flagged frame to the `β`-frame. -/
theorem flagInclusion_mul_flaggedFrame (hd : 0 < d) (hN : 0 < N) (hdD : d ≤ m + 1) :
    flagInclusion hdD N * flaggedFrame (bellFrame (Fin d) N) (reflectionWeight (Fin d) N) =
      betaFrame m d N * flagColEmb hdD N := by
  ext p ⟨j, w⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [flagInclusion, flaggedFrame, betaFrame, flagColEmb, of_apply, Sum.elim_inl,
    Sum.elim_inr, fromRows_apply_inl, fromRows_apply_inr, bellFrame, portVec, Fintype.card_fin,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eprFlagBeta_apply]
  have h1 : ∑ q : Alice (Fin d) N,
      (if p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2 then (1 : ℂ) else 0) *
        ((((√(d : ℝ))⁻¹ : ℝ) : ℂ) * if q.2 = join j q.1 w then 1 else 0) =
      (((√(d : ℝ))⁻¹ : ℝ) : ℂ) *
        if (p.1 : ℕ) < d ∧ p.2 j = p.1 ∧ rest j p.2 = flagDataEmb hdD ∘ w then 1 else 0 := by
    rw [← sum_flagInclusion_data hdD p j w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h1, Finset.sum_eq_single ⟨j, w⟩, Finset.sum_eq_single ⟨j, rest j p.2⟩]
  · simp only [ite_true, mul_one, true_and, forall_rest_eq_iff]
    rw [← flag_const_mul_sqrt_weight hd hN]
    by_cases hC : p.2 j = p.1 ∧ rest j p.2 = flagDataEmb hdD ∘ w
    · rw [ite_eq_left hC.2]
      by_cases hlt : (p.1 : ℕ) < d
      · have : ¬ d ≤ (p.1 : ℕ) := not_le.mpr hlt
        simp [hlt, this, hC]
      · have : d ≤ (p.1 : ℕ) := le_of_not_gt hlt
        simp [hlt, this, hC]
    · by_cases h2 : p.2 j = p.1
      · have h3 : ¬ rest j p.2 = flagDataEmb hdD ∘ w := fun h3 => hC ⟨h2, h3⟩
        simp [h2, h3]
      · have h2' : ¬ p.1 = p.2 j := fun h => h2 h.symm
        simp [h2, h2']
  · rintro ⟨i, w'⟩ _ hne
    by_cases hi : i = j
    · subst hi
      by_cases hw : rest i p.2 = w'
      · exact absurd (by rw [hw]) hne
      · simp [hw]
    · simp [hi]
  · simp
  · rintro y _ hy
    simp [hy]
  · simp

/-- **`J† B_f = B Pᴴ`**: the `β`-frame columns outside the range of `P` are orthogonal to the
range of `J`. -/
theorem conjTranspose_flagInclusion_mul_betaFrame (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) :
    (flagInclusion hdD N)ᴴ * betaFrame m d N =
      flaggedFrame (bellFrame (Fin d) N) (reflectionWeight (Fin d) N) *
        (flagColEmb hdD N)ᴴ := by
  ext x ⟨i, w'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases x with q | ⟨j, w⟩
  · simp only [flagInclusion, flaggedFrame, betaFrame, flagColEmb, of_apply, Sum.elim_inl,
      fromRows_apply_inl, bellFrame, portVec, Fintype.card_fin, conjTranspose_apply,
      star_ite_one_zero, eprFlagBeta_apply]
    rw [Finset.sum_eq_single (flagDataEmb hdD q.1, flagDataEmb hdD ∘ q.2),
      Finset.sum_eq_single ⟨i, rest i q.2⟩]
    · simp only [true_and, ite_true, one_mul, forall_rest_eq_iff, rest_comp, Function.comp_apply,
        (flagDataEmb_injective hdD).eq_iff]
      have hj : (q.2 = join i q.1 (rest i q.2)) ↔ q.1 = q.2 i := by
        rw [join_eq_iff]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩
      have hw : (w' = flagDataEmb hdD ∘ rest i q.2) ↔ (flagDataEmb hdD ∘ rest i q.2 = w') :=
        eq_comm
      simp only [hj, hw]
      congr
    · rintro ⟨k, w⟩ _ hne
      by_cases hk : k = i
      · subst hk
        have : ¬ q.2 = join k q.1 w := by
          rw [join_eq_iff]
          exact fun h => hne (by rw [h.2])
        simp [this]
      · simp [Ne.symm hk]
    · simp
    · rintro p _ hp
      have : ¬ (p.1 = flagDataEmb hdD q.1 ∧ p.2 = flagDataEmb hdD ∘ q.2) := fun h =>
        hp (Prod.ext h.1 h.2)
      simp [this]
    · simp
  · simp only [flagInclusion, flaggedFrame, betaFrame, flagColEmb, of_apply, Sum.elim_inr,
      fromRows_apply_inr, conjTranspose_apply, star_ite_one_zero, eprFlagBeta_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    conv_rhs => rw [Finset.sum_eq_single ⟨j, w⟩ (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    simp only [ite_true, mul_one]
    by_cases hij : i = j
    · subst hij
      simp only [true_and, forall_rest_eq_iff]
      have e1 : ∀ p : Alice (Fin (m + 1)) N,
          ((√((d : ℝ) / N) : ℝ) : ℂ) * (if d ≤ (p.1 : ℕ) ∧ p.2 i = p.1 ∧
            rest i p.2 = flagDataEmb hdD ∘ w then 1 else 0) *
          ((((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (if p.1 = p.2 i then 1 else 0) *
            (if rest i p.2 = w' then 1 else 0)) =
          if p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w then
            ((√((d : ℝ) / N) : ℝ) : ℂ) * (((√(d : ℝ))⁻¹ : ℝ) : ℂ) *
              (if flagDataEmb hdD ∘ w = w' then 1 else 0) * (if d ≤ (p.1 : ℕ) then 1 else 0)
          else 0 := by
        intro p
        by_cases h2 : p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w
        · by_cases h4 : d ≤ (p.1 : ℕ) <;> simp [h2, h4]
        · simp [h2]
      simp only [e1]
      rw [show (∑ p : Alice (Fin (m + 1)) N, if p.2 i = p.1 ∧ rest i p.2 = flagDataEmb hdD ∘ w
          then ((√((d : ℝ) / N) : ℝ) : ℂ) * (((√(d : ℝ))⁻¹ : ℝ) : ℂ) *
            (if flagDataEmb hdD ∘ w = w' then 1 else 0) * (if d ≤ (p.1 : ℕ) then 1 else 0)
          else 0) = ∑ c : Fin (m + 1), ((√((d : ℝ) / N) : ℝ) : ℂ) *
            (((√(d : ℝ))⁻¹ : ℝ) : ℂ) * (if flagDataEmb hdD ∘ w = w' then 1 else 0) *
            (if d ≤ (c : ℕ) then 1 else 0) from sum_tied_port i (flagDataEmb hdD ∘ w)
          (fun c => ((√((d : ℝ) / N) : ℝ) : ℂ) * (((√(d : ℝ))⁻¹ : ℝ) : ℂ) *
            (if flagDataEmb hdD ∘ w = w' then 1 else 0) * (if d ≤ (c : ℕ) then 1 else 0)),
        ← Finset.mul_sum, sum_flag_levels hD, ← flag_const_mul_sqrt_weight hd hN]
      have hsq := flag_const_sq_mul hd hN hdN
      by_cases h5 : flagDataEmb hdD ∘ w = w'
      · simp only [h5, ite_true, mul_one]
        linear_combination ((√(reflectionWeight (Fin d) N) : ℝ) : ℂ) * hsq
      · have h5' : ¬ w' = flagDataEmb hdD ∘ w := fun h => h5 h.symm
        simp [h5, h5']
    · simp only [hij, false_and, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : d ≤ (p.1 : ℕ) ∧ p.2 j = p.1 ∧ rest j p.2 = flagDataEmb hdD ∘ w
      · have : ¬ p.1 = p.2 i := by
          intro h
          have h3 := congrFun h1.2.2 ⟨i, hij⟩
          simp only [rest, Function.comp_apply] at h3
          have := flagDataEmb_lt hdD (w ⟨i, hij⟩)
          rw [← h3, ← h] at this
          exact absurd h1.1 (not_le.mpr this)
        simp only [this, ite_false, mul_zero, zero_mul]
      · simp [h1]

/-- The flagged Gram operator on the full registers is the Gram operator of the `β`-frame. -/
theorem eprFlagGram_mul_flagInclusion (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) :
    eprFlagGram m d N * flagInclusion hdD N =
      flagInclusion hdD N * flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N) := by
  have hb : (betaFrame m d N)ᴴ * flagInclusion hdD N =
      flagColEmb hdD N * (flaggedFrame (bellFrame (Fin d) N) (reflectionWeight (Fin d) N))ᴴ := by
    rw [← conjTranspose_conjTranspose (flagInclusion hdD N), ← conjTranspose_mul,
      conjTranspose_flagInclusion_mul_betaFrame hd hN hdN hD hdD, conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [eprFlagGram_eq_betaFrame, Matrix.mul_assoc, hb, ← Matrix.mul_assoc,
    ← flagInclusion_mul_flaggedFrame hd hN hdD, Matrix.mul_assoc, flaggedGram]

theorem posSemidef_eprFlagGram : (eprFlagGram m d N).PosSemidef := by
  rw [eprFlagGram_eq_betaFrame]
  exact posSemidef_self_mul_conjTranspose _

/-- **`R_f J = J R_f^{red}`**: Section 2's reflection is the restriction of the full-register
support reflection of `S_f`. -/
theorem suppReflection_eprFlagGram_mul_flagInclusion (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) :
    suppReflection (eprFlagGram m d N) * flagInclusion hdD N =
      flagInclusion hdD N *
        suppReflection (flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)) := by
  have hred := posSemidef_flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)
  rw [suppReflection_eq_cfc_posPhase posSemidef_eprFlagGram,
    suppReflection_eq_cfc_posPhase hred]
  exact cfc_mul_of_mul_eq_mul posSemidef_eprFlagGram.isHermitian hred.isHermitian
    (eprFlagGram_mul_flagInclusion hd hN hdN hD hdD) _

/-- `W J` is an isometry. -/
theorem conjTranspose_swapEncode_flagInclusion_mul_self (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) :
    (swapEncode m N * flagInclusion hdD N)ᴴ * (swapEncode m N * flagInclusion hdD N) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (swapEncode m N)ᴴ,
    conjTranspose_swapEncode_mul_self, Matrix.one_mul,
    conjTranspose_flagInclusion_mul_self hd hN hdN hD hdD]

/-- **The swap-sum reflection on Section 2's model** ([AN, Figure 3] composed with
[AN, Figure 2]): for every phase rule `g` agreeing with `posPhase` on the integers,
`g(X) (W J) = (W J) R_f^{red}`, where `R_f^{red}` is the support reflection used by
`reflectionInstrument` (Lemma 3). -/
theorem cfc_swapSumOperator_mul_swapEncode_flagInclusion (hd : 0 < d) (hN : 0 < N)
    (hdN : d ∣ N) (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) {g : ℝ → ℝ}
    (hg : ∀ z : ℤ, g z = posPhase z) :
    cfc g (swapSumOperator m N) * (swapEncode m N * flagInclusion hdD N) =
      swapEncode m N * flagInclusion hdD N *
        suppReflection (flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)) := by
  rw [← Matrix.mul_assoc, cfc_swapSumOperator_mul_swapEncode_eq_eprFlagGram hd hg,
    Matrix.mul_assoc, suppReflection_eprFlagGram_mul_flagInclusion hd hN hdN hD hdD,
    Matrix.mul_assoc]

/-- The compressed form: `(W J)† g(X) (W J) = R_f^{red}`. -/
theorem swapCircuitReflection_restrict (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) {g : ℝ → ℝ} (hg : ∀ z : ℤ, g z = posPhase z) :
    (swapEncode m N * flagInclusion hdD N)ᴴ * cfc g (swapSumOperator m N) *
        (swapEncode m N * flagInclusion hdD N) =
      suppReflection (flaggedGram (bellFrame (Fin d) N) (reflectionWeight (Fin d) N)) := by
  rw [Matrix.mul_assoc, cfc_swapSumOperator_mul_swapEncode_flagInclusion hd hN hdN hD hdD hg,
    ← Matrix.mul_assoc, conjTranspose_swapEncode_flagInclusion_mul_self hd hN hdN hD hdD,
    Matrix.one_mul]

/-- **The reflected input of Section 2 from the swap sums**: on the encoded data,
`g(X) (W J J_data) = (W J) (R_f^{red} J_data)`, the operator `flaggedIsometry` whose readout is
the Kraus family of `reflectionInstrument`. -/
theorem cfc_swapSumOperator_mul_encoded_data (hd : 0 < d) (hN : 0 < N) (hdN : d ∣ N)
    (hD : m + 1 = d + N / d) (hdD : d ≤ m + 1) {g : ℝ → ℝ} (hg : ∀ z : ℤ, g z = posPhase z) :
    cfc g (swapSumOperator m N) *
        (swapEncode m N * flagInclusion hdD N *
          flaggedEmbed (Alice (Fin d) N) (PortFlag (Fin d) N)) =
      swapEncode m N * flagInclusion hdD N *
        flaggedIsometry (bellFrame (Fin d) N) (reflectionWeight (Fin d) N) := by
  rw [← Matrix.mul_assoc, cfc_swapSumOperator_mul_swapEncode_flagInclusion hd hN hdN hD hdD hg,
    Matrix.mul_assoc, flaggedIsometry]

end NLQC.Core.PortBased
