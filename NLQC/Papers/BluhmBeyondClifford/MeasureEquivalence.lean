module

public import NLQC.Papers.BluhmBeyondClifford.BackToH

@[expose] public section

/-!
# All non-trivial single-qubit `f`-measure tasks are approximately equivalent
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core

variable {X Y : Type}

/-! ### Dyadic angles -/

/-- **`R_Y(π/2^{k+1})` from `f`-measure`(I, H)`** by `k` splittings. -/
noncomputable def dyadicRY (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) : ℕ → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)
  | 0 => transform P 1 isIsometry_one2 (fun _ k => k) f
  | k + 1 => splitAngle (Real.pi / 2 ^ (k + 2)) (dyadicRY P f k) P P f

theorem dyadicRY_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f hTask δ) (k : ℕ) :
    ImplementsControlled (dyadicRY P f k) f (ryTask (Real.pi / 2 ^ (k + 1)))
      ((2 * k + 1) * δ) := by
  induction k with
  | zero =>
    simpa [dyadicRY] using h_to_ry_half_pi hP
  | succ k ih =>
    have h2 : 2 * (Real.pi / 2 ^ (k + 2)) = Real.pi / 2 ^ (k + 1) := by
      rw [pow_succ]
      field_simp
    rw [← h2] at ih
    have h := splitAngle_implements ih hP hP
    rw [dyadicRY]
    convert h using 1
    push_cast
    ring

/-- **`R_X(π/2^{k+1})` from `f`-measure`(I, H)`.** -/
noncomputable def dyadicRX (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) (k : ℕ) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  transform (dyadicRY P f k) sGate isIsometry_sGate (fun _ k => k) f

theorem dyadicRX_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f hTask δ) (k : ℕ) :
    ImplementsControlled (dyadicRX P f k) f (rxTask (Real.pi / 2 ^ (k + 1)))
      ((2 * k + 1) * δ) :=
  ry_to_rx (dyadicRY_implements hP k)

theorem rxPair_zero : rxPair 0 = fun _ => compVec := by
  funext b i q
  cases b <;> simp [rxPair, rxVecs, compVec]

theorem compOracle_rx_zero (f : X → Y → Bool) :
    ImplementsControlled (compOracle (X := X) (Y := Y)) f (rxTask 0) 0 := by
  rw [rxTask, rxPair_zero]
  exact compOracle_implements f

/-! ### Synthesis of dyadic multiples -/

/-- One binary digit: the angle `π/2^{t+1}` if the digit is one, the trivial task otherwise. -/
noncomputable def digitRX (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) (t j : ℕ) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  if j % 2 = 1 then dyadicRX P f t else compOracle

theorem digitRX_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hδ : 0 ≤ δ) (hP : ImplementsControlled P f hTask δ)
    (t j : ℕ) :
    ImplementsControlled (digitRX P f t j) f (rxTask ((j % 2 : ℕ) * Real.pi / 2 ^ (t + 1)))
      ((2 * t + 1) * δ) := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [digitRX, h]
    simp only [zero_ne_one, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div]
    exact fun x y => (compOracle_rx_zero f x y).trans (by positivity)
  · rw [digitRX, h]
    simpa using dyadicRX_implements hP t

/-- **The dyadic angle `(j mod 2^{t+1}) π / 2^{t+1}`** by angle addition over the binary digits
of `j`. -/
noncomputable def synthRX (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) : ℕ → ℕ → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)
  | 0, j => digitRX P f 0 j
  | t + 1, j => addAngles (digitRX P f (t + 1) j) (synthRX P f t (j / 2)) f

theorem synthRX_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hδ : 0 ≤ δ) (hP : ImplementsControlled P f hTask δ) (t : ℕ) :
    ∀ j, ImplementsControlled (synthRX P f t j) f
      (rxTask ((j % 2 ^ (t + 1) : ℕ) * Real.pi / 2 ^ (t + 1))) ((t + 1) ^ 2 * δ) := by
  induction t with
  | zero =>
    intro j
    rw [synthRX]
    simpa using digitRX_implements hδ hP 0 j
  | succ t ih =>
    intro j
    have hd := digitRX_implements hδ hP (t + 1) j
    have hj : ((j % 2 ^ (t + 1 + 1) : ℕ) : ℝ) * Real.pi / 2 ^ (t + 1 + 1) =
        (j % 2 : ℕ) * Real.pi / 2 ^ (t + 1 + 1) +
          ((j / 2) % 2 ^ (t + 1) : ℕ) * Real.pi / 2 ^ (t + 1) := by
      have e : j % 2 ^ (t + 1 + 1) = j % 2 + 2 * (j / 2 % 2 ^ (t + 1)) := by
        rw [pow_succ', Nat.mod_mul]
      rw [e]
      push_cast
      rw [pow_succ]
      field_simp
      ring
    have h := addAngles_implements hd (ih (j / 2))
    rw [synthRX, hj]
    refine fun x y => (h x y).trans ?_
    push_cast
    nlinarith

/-! ### Approximating an angle -/

theorem frame_rx_unit (θ : ℝ) :
    ∀ p p' : Fin 2 × Unit, ∑ i, rxVecs θ i p.1 * star (rxVecs θ i p'.1) =
      if p = p' then 1 else 0 := fun p p' => by
  simpa [Prod.ext_iff] using (isONB_rxVecs θ).1 p.1 p'.1

/-- **Nearby angles give nearby tasks**: `diamondError ≤ |θ' - θ|`. -/
theorem diamondError_rxTask_le (θ θ' : ℝ) (b : Bool) :
    diamondError (rxTask θ' b) (rxTask θ b) ≤ |θ' - θ| := by
  cases b
  · have : rxTask θ' false = rxTask θ false := rfl
    rw [this, diamondError_self]
    exact abs_nonneg _
  · show diamondError (measTask (rxPair θ') true) (measTask (rxPair θ) true) ≤ _
    rw [measTask_eq, measTask_eq, measureCopy_eq_measureMap, measureCopy_eq_measureMap]
    refine (diamondError_measureMap_le _ (frame_rx_unit θ') (frame_rx_unit θ)).trans ?_
    have hc := Real.abs_cos_sub_cos_le (θ' / 2) (θ / 2)
    have hs := Real.abs_sin_sub_sin_le (θ' / 2) (θ / 2)
    have hd : |θ' / 2 - θ / 2| = |θ' - θ| / 2 := by
      rw [show θ' / 2 - θ / 2 = (θ' - θ) / 2 by ring, abs_div, abs_two]
    have e : ∑ l : Fin 2, ∑ p : Fin 2 × Unit,
        ‖rxVecs θ' l p.1 - rxVecs θ l p.1‖ ^ 2 =
        2 * (Real.cos (θ' / 2) - Real.cos (θ / 2)) ^ 2 +
          2 * (Real.sin (θ' / 2) - Real.sin (θ / 2)) ^ 2 := by
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
        Fin.sum_univ_two, rxVecs, ↓reduceIte]
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, ← mul_sub,
        ← Complex.ofReal_sub, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [e]
    calc √(2 * (Real.cos (θ' / 2) - Real.cos (θ / 2)) ^ 2 +
          2 * (Real.sin (θ' / 2) - Real.sin (θ / 2)) ^ 2)
        ≤ √(|θ' - θ| ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [hd] at hc hs
          have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
          have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
          have h4 : (|θ' - θ| / 2) ^ 2 = (θ' - θ) ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
          rw [h4, sq_abs] at hc' hs'
          rw [sq_abs]
          linarith
      _ = |θ' - θ| := Real.sqrt_sq (abs_nonneg _)

/-- An implementation of `f`-measure`(I, R_X(θ'))` is one of `f`-measure`(I, R_X(θ))` with the
extra error `|θ' - θ|`. -/
theorem implements_rx_of_close {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {θ θ' δ : ℝ} (hP : ImplementsControlled P f (rxTask θ') δ) :
    ImplementsControlled P f (rxTask θ) (δ + |θ' - θ|) := fun x y =>
  (diamondError_triangle _ _ _).trans (add_le_add (hP x y) (diamondError_rxTask_le θ θ' _))

theorem measureCopy_neg {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] (v : I → Q → ℂ) :
    measureCopy (fun i => -v i) = measureCopy v := by
  rw [measureCopy_eq_measureMap]
  refine measureMap_eq_measureCopy _ v id (fun _ => -1) (fun l => by simp) (fun i => ?_)
  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- **`f`-measure`(I, R_X(θ))` has period `2π`** (`R_X(θ + 2π) = -R_X(θ)`). -/
theorem rxTask_add_two_pi (θ : ℝ) : rxTask (θ + 2 * Real.pi) = rxTask θ := by
  funext b
  cases b
  · rfl
  · have : rxVecs (θ + 2 * Real.pi) = fun i => -rxVecs θ i := by
      funext i q
      have hc : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
      simp only [Pi.neg_apply, rxVecs, hc, Real.cos_add_pi, Real.sin_add_pi, Complex.ofReal_neg]
      split_ifs <;> ring
    simp only [measTask, rxPair, ↓reduceIte, this, measureCopy_neg]

theorem rxTask_add_int_mul_two_pi (θ : ℝ) (n : ℤ) :
    rxTask (θ + n * (2 * Real.pi)) = rxTask θ := by
  have hp : Function.Periodic rxTask (2 * Real.pi) := rxTask_add_two_pi
  exact (hp.int_mul n) θ

/-! ### Arbitrary angles from `f`-measure`(I, H)` -/

/-- **The dyadic angle `j π / 2^{t+1}` for `j < 2^{t+2}`**: `synthRX`, followed by the relabeling
`R_X(θ) ↦ R_X(θ + π)` when `j ≥ 2^{t+1}`. -/
noncomputable def synthNat (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) (t j : ℕ) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  if j < 2 ^ (t + 1) then synthRX P f t j
  else transform (synthRX P f t j) 1 isIsometry_one2 flipOne f

theorem synthNat_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hδ : 0 ≤ δ) (hP : ImplementsControlled P f hTask δ)
    {t j : ℕ} (hj : j < 2 ^ (t + 2)) :
    ImplementsControlled (synthNat P f t j) f (rxTask (j * Real.pi / 2 ^ (t + 1)))
      ((t + 1) ^ 2 * δ) := by
  have h := synthRX_implements hδ hP t j
  unfold synthNat
  split_ifs with hlt
  · rwa [Nat.mod_eq_of_lt hlt] at h
  · have hge : 2 ^ (t + 1) ≤ j := Nat.le_of_not_lt hlt
    have hj' : j - 2 ^ (t + 1) < 2 ^ (t + 1) := by
      rw [pow_succ] at hj
      omega
    have e : j % 2 ^ (t + 1) = j - 2 ^ (t + 1) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hj']
    rw [e] at h
    have h' := rx_to_rx_add_pi h
    have ha : ((j - 2 ^ (t + 1) : ℕ) : ℝ) * Real.pi / 2 ^ (t + 1) + Real.pi =
        j * Real.pi / 2 ^ (t + 1) := by
      rw [Nat.cast_sub hge]
      push_cast
      field_simp
      ring
    rwa [ha] at h'

/-- The dyadic grid point below `θ` at resolution `π/2^{t+1}`, reduced modulo `2^{t+2}`. -/
noncomputable def gridIndex (θ : ℝ) (t : ℕ) : ℕ :=
  (⌊θ * 2 ^ (t + 1) / Real.pi⌋ % (2 ^ (t + 2) : ℤ)).toNat

/-- **`f`-measure`(I, H)` ⇒ `f`-measure`(I, R_X(θ))`** for every real `θ`, with error
`(t+1)² δ + π/2^{t+1}`. -/
theorem h_to_rx_approx {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hδ : 0 ≤ δ) (hP : ImplementsControlled P f hTask δ)
    (θ : ℝ) (t : ℕ) :
    ImplementsControlled (synthNat P f t (gridIndex θ t)) f (rxTask θ)
      ((t + 1) ^ 2 * δ + Real.pi / 2 ^ (t + 1)) := by
  set n : ℤ := ⌊θ * 2 ^ (t + 1) / Real.pi⌋ with hn
  have hM : (0 : ℤ) < 2 ^ (t + 2) := by positivity
  have hr0 : 0 ≤ n % (2 ^ (t + 2) : ℤ) := Int.emod_nonneg _ hM.ne'
  have hr1 : n % (2 ^ (t + 2) : ℤ) < 2 ^ (t + 2) := Int.emod_lt_of_pos _ hM
  have hjz : (gridIndex θ t : ℤ) = n % (2 ^ (t + 2) : ℤ) := Int.toNat_of_nonneg hr0
  have hj : gridIndex θ t < 2 ^ (t + 2) := by
    have : (gridIndex θ t : ℤ) < (2 ^ (t + 2) : ℕ) := by rw [hjz]; push_cast; exact hr1
    exact_mod_cast this
  have h := synthNat_implements hδ hP hj
  have hp : (0 : ℝ) < 2 ^ (t + 1) := by positivity
  -- the grid angle, up to a multiple of `2π`
  have hjr : (gridIndex θ t : ℝ) = n - 2 ^ (t + 2) * (n / (2 ^ (t + 2) : ℤ) : ℤ) := by
    have e : ((n % (2 ^ (t + 2) : ℤ) + 2 ^ (t + 2) * (n / (2 ^ (t + 2) : ℤ)) : ℤ) : ℝ) =
        (n : ℝ) := by rw [Int.emod_add_mul_ediv]
    have : ((gridIndex θ t : ℤ) : ℝ) = ((n % (2 ^ (t + 2) : ℤ) : ℤ) : ℝ) := by rw [hjz]
    push_cast at this e
    rw [this]
    linarith
  have hshift : (gridIndex θ t : ℝ) * Real.pi / 2 ^ (t + 1) =
      n * Real.pi / 2 ^ (t + 1) + (-(n / (2 ^ (t + 2) : ℤ)) : ℤ) * (2 * Real.pi) := by
    rw [hjr]
    push_cast
    rw [pow_succ _ (t + 1)]
    field_simp
    ring
  rw [hshift, rxTask_add_int_mul_two_pi] at h
  refine fun x y => ((implements_rx_of_close (θ := θ) h) x y).trans ?_
  gcongr
  -- `|n π / 2^{t+1} - θ| ≤ π / 2^{t+1}`
  have hpi := Real.pi_pos
  have hf1 := Int.floor_le (θ * 2 ^ (t + 1) / Real.pi)
  have hf2 := Int.lt_floor_add_one (θ * 2 ^ (t + 1) / Real.pi)
  rw [← hn] at hf1 hf2
  have e1 : (n : ℝ) * Real.pi / 2 ^ (t + 1) ≤ θ := by
    rw [div_le_iff₀ hp]
    rw [le_div_iff₀ hpi] at hf1
    linarith
  have e2 : θ < (n : ℝ) * Real.pi / 2 ^ (t + 1) + Real.pi / 2 ^ (t + 1) := by
    rw [← add_div, lt_div_iff₀ hp]
    rw [div_lt_iff₀ hpi] at hf2
    linarith
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-! ### Theorem 2 -/

section Equivalence

variable {U₁ V₁ U₂ V₂ : Matrix (Fin 2) (Fin 2) ℂ}

theorem isIsometry_nfGate_conj (hU : U₁ ∈ unitaryGroup (Fin 2) ℂ)
    (hV : V₁ ∈ unitaryGroup (Fin 2) ℂ) : IsIsometry (nfGate hU hV)ᴴ := by
  rw [IsIsometry, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.mp (nfGate_unitary hU hV)

/-- **The construction of `thm:fmeasureEquivalence`**: `m` copies of `f`-measure`(U₁, V₁)`,
brought to `f`-measure`(I, R_Y(θ₁))` (`lemma:anglecharacterization`), give `f`-measure`(I, H)`
(`lemma:backtofH`); `(t + 1)²` copies of that give `f`-measure`(I, R_X(θ₂))` up to
`π/2^{t+1}` (splitting and addition), which is brought to `f`-measure`(U₂, V₂)`. -/
noncomputable def fmeasureConvert (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ)
    (hV₁ : V₁ ∈ unitaryGroup (Fin 2) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ)
    (hV₂ : V₂ ∈ unitaryGroup (Fin 2) ℂ) (t : ℕ) {m : ℕ} (hm : 0 < m)
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (f : X → Y → Bool) :
    ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  transform (synthNat (backToH hm (fun _ => transform
      (transform P (nfGate hU₁ hV₁) (mem_unitaryGroup_iff'.mp (nfGate_unitary hU₁ hV₁))
        (fun _ k => k) f) sdGate isIsometry_sdGate (fun _ k => k) f) f) f t
      (gridIndex (nfAngle U₂ V₂) t))
    (nfGate hU₂ hV₂)ᴴ (isIsometry_nfGate_conj hU₂ hV₂) (fun _ k => k) f

/-- A non-trivial pair (`0 < |⟨U₁ 0, V₁ 0⟩| < 1`) has `sin θ₁ > 0` for its normal-form angle. -/
theorem sin_nfAngle_pos (hU : U₁ ∈ unitaryGroup (Fin 2) ℂ) (hV : V₁ ∈ unitaryGroup (Fin 2) ℂ)
    (h0 : 0 < ‖(U₁ᴴ * V₁) 0 0‖) (h1 : ‖(U₁ᴴ * V₁) 0 0‖ < 1) :
    0 < Real.sin (nfAngle U₁ V₁) := by
  obtain ⟨hc, hs⟩ := cos_half_nfAngle hU hV
  have hn := (nf_facts hU hV).1
  have e : nfAngle U₁ V₁ = 2 * (nfAngle U₁ V₁ / 2) := by ring
  rw [e, Real.sin_two_mul, hc, hs]
  have : 0 < ‖(U₁ᴴ * V₁) 1 0‖ := by
    rcases (norm_nonneg ((U₁ᴴ * V₁) 1 0)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hn
      nlinarith
  positivity

/-- **Theorem 2 (`thm:fmeasureEquivalence`), explicit form.** If `P` implements
`f`-measure`(U₁, V₁)` with error `δ`, then `fmeasureConvert … t hm P f` implements
`f`-measure`(U₂, V₂)` with error `(t+1)² (m δ + 2/(sin θ₁ √m)) + π/2^{t+1}`. -/
theorem fmeasureConvert_implements (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ)
    (hV₁ : V₁ ∈ unitaryGroup (Fin 2) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ)
    (hV₂ : V₂ ∈ unitaryGroup (Fin 2) ℂ) (hθ : 0 < Real.sin (nfAngle U₁ V₁)) (t : ℕ) {m : ℕ}
    (hm : 0 < m) {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {δ : ℝ} (hδ : 0 ≤ δ) (hP : ImplementsControlled P f (uTask U₁ V₁) δ) :
    ImplementsControlled (fmeasureConvert hU₁ hV₁ hU₂ hV₂ t hm P f) f (uTask U₂ V₂)
      ((t + 1) ^ 2 * (m * δ + 2 / (Real.sin (nfAngle U₁ V₁) * Real.sqrt m)) +
        Real.pi / 2 ^ (t + 1)) := by
  have hQ := rx_to_ry (uTask_to_rx hU₁ hV₁ hP)
  have hH := backToH_implements hθ hm (fun _ : Fin m => hQ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hH
  have hH0 : 0 ≤ m * δ + 2 / (Real.sin (nfAngle U₁ V₁) * Real.sqrt m) := by positivity
  exact rx_to_uTask hU₂ hV₂ (h_to_rx_approx hH0 hH (nfAngle U₂ V₂) t)

/-- **Theorem 2 (`thm:fmeasureEquivalence`).** For a non-trivial `f`-measure`(U₁, V₁)`
(`0 < |⟨U₁ 0, V₁ 0⟩| < 1`) and any `f`-measure`(U₂, V₂)`, for every `ε > 0` there is an oracle
reduction using `N` copies, with `N` depending only on `ε` and the two tasks (not on `f` or the
input sizes): any `δ`-implementation of `f`-measure`(U₁, V₁)` gives an `(N δ + ε)`-implementation
of `f`-measure`(U₂, V₂)`. -/
theorem fmeasureEquivalence (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ)
    (hV₁ : V₁ ∈ unitaryGroup (Fin 2) ℂ) (hU₂ : U₂ ∈ unitaryGroup (Fin 2) ℂ)
    (hV₂ : V₂ ∈ unitaryGroup (Fin 2) ℂ) (h0 : 0 < ‖(U₁ᴴ * V₁) 0 0‖)
    (h1 : ‖(U₁ᴴ * V₁) 0 0‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N t m : ℕ) (hm : 0 < m), ∀ {X Y : Type} {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
      {f : X → Y → Bool} {δ : ℝ}, 0 ≤ δ → ImplementsControlled P f (uTask U₁ V₁) δ →
      ImplementsControlled (fmeasureConvert hU₁ hV₁ hU₂ hV₂ t hm P f) f (uTask U₂ V₂)
        (N * δ + ε) := by
  have hs := sin_nfAngle_pos hU₁ hV₁ h0 h1
  set s := Real.sin (nfAngle U₁ V₁)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (2 * Real.pi / ε) one_lt_two
  set K : ℝ := 4 * (t + 1) ^ 2 / (s * ε) with hK
  have hK0 : 0 < K := by positivity
  set m : ℕ := ⌈K ^ 2⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨(t + 1) ^ 2 * m, t, m, hm, fun {X Y P f δ} hδ hP => ?_⟩
  refine fun x y => (fmeasureConvert_implements hU₁ hV₁ hU₂ hV₂ hs t hm hδ hP x y).trans ?_
  have hpi := Real.pi_pos
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  -- the angle approximation
  have e1 : Real.pi / 2 ^ (t + 1) ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at ht
    rw [div_le_iff₀ (by positivity), pow_succ]
    nlinarith
  -- the Hadamard reconstruction
  have hKm : K ≤ Real.sqrt m := by
    rw [Real.le_sqrt hK0.le (by positivity)]
    have := Nat.le_ceil (K ^ 2)
    have : ((⌈K ^ 2⌉₊ : ℕ) : ℝ) ≤ m := by
      simp only [m]
      push_cast
      linarith
    linarith
  have e2 : (t + 1) ^ 2 * (2 / (s * Real.sqrt m)) ≤ ε / 2 := by
    have hsq : 0 < Real.sqrt m := hK0.trans_le hKm
    have : 2 / (s * Real.sqrt m) ≤ 2 / (s * K) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hKm hs.le)
    calc (t + 1) ^ 2 * (2 / (s * Real.sqrt m)) ≤ (t + 1) ^ 2 * (2 / (s * K)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 2 := by
          rw [hK]
          field_simp
          ring
  push_cast
  nlinarith

end Equivalence

/-! ### Theorem 4 from `f`-measure`(I, H)` alone -/

section BeyondCliffordH

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- **Theorem 4 (`thm:beyondClifford`) from `f`-measure`(I, H)` alone**: the rotation oracles
`f`-measure`(I, R_X(θ_S))` are synthesized from `f`-measure`(I, H)` (`h_to_rx_approx`), so a
`δ`-implementation of `f`-measure`(I, H)` gives an implementation of the `f`-controlled
`C₁ diag(d) C₀` with error `(3 n + 2^n ((t+1)²)) δ + 2^n π / 2^{t+1}` (`n` qubits), for every
`t`. -/
theorem fBB84_to_beyondClifford
    {C₀ C₁ : Matrix (Qb ιA ιB → Fin 2) (Qb ιA ιB → Fin 2) ℂ} (hC₀ : IsClifford C₀)
    (hC₁ : IsClifford C₁) {d : (Qb ιA ιB → Fin 2) → ℂ} (hd : ∀ p, ‖d p‖ = 1)
    {f : X → Y → Bool} {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hP : ImplementsControlled P f (measureIH Unit) δ) (t : ℕ) :
    ImplementsControlled (beyondClifford hC₀ hC₁
        (cliffUnitary (hC₀.conjTranspose.mul hC₁.conjTranspose) isClifford_one
          (cliffMeasure isClifford_bellSwitch0 isClifford_bellSwitch1
            (bellFamily (ι := Kb ιA ιB) (bellUnitBob (fBellOfMeasure f P))) f) f)
        (fun s => synthNat P f t (gridIndex (-fourierAngle d s) t)) f) f
      (unitaryTarget 1 (C₁ * diagonal d * C₀))
      (3 * (Fintype.card ιA + Fintype.card ιB) * δ +
        Fintype.card (Sub ιA ιB) * ((t + 1) ^ 2 * δ + Real.pi / 2 ^ (t + 1))) := by
  have hH : ImplementsControlled P f hTask δ := by rwa [hTask_eq]
  have h := fBB84_rotations_to_beyondClifford hC₀ hC₁ hd hP
    (R := fun s => synthNat P f t (gridIndex (-fourierAngle d s) t))
    (fun s => by rw [measureRX_eq]; exact h_to_rx_approx hδ hH _ t)
  refine fun x y => (h x y).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end BeyondCliffordH

end NLQC.Papers.BluhmBeyondClifford
