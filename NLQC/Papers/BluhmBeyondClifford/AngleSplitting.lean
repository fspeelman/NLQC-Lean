module

public import NLQC.Papers.BluhmBeyondClifford.AngleAddition

@[expose] public section

/-!
# Splitting the measurement angle
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core

variable {X Y : Type}

/-- `1/√2`, as in `hadVec`. -/
noncomputable abbrev rt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)

/-- The entries of the splitting isometry, on bits `x₀ x₁ x₂` and input `q`. -/
noncomputable def splitEntry (α : ℝ) (x₀ x₁ x₂ q : Fin 2) : ℂ :=
  if q = 0 then
    (if x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 then (Real.cos α : ℂ) * rt2
      else if x₀ = 0 ∧ x₁ = 1 ∧ x₂ = 0 then rt2
      else if x₀ = 1 ∧ x₁ = 0 ∧ x₂ = 0 then (Real.sin α : ℂ) * rt2 else 0)
  else
    (if x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 1 then (Real.sin α : ℂ) * rt2
      else if x₀ = 1 ∧ x₁ = 0 ∧ x₂ = 1 then -(Real.cos α : ℂ) * rt2
      else if x₀ = 1 ∧ x₁ = 1 ∧ x₂ = 0 then rt2 else 0)

/-- **The splitting isometry** (the circuit of Figure `fig:splittingangle`, conjugated by `S` on
the first qubit). -/
noncomputable def splitIso (α : ℝ) : Matrix (Fin 3 → Fin 2) (Fin 2) ℂ :=
  fun x q => splitEntry α (x 0) (x 1) (x 2) q

theorem isIsometry_splitIso (α : ℝ) : IsIsometry (splitIso α) := by
  have h := sqrt_two_inv_mul_self
  have hcs := cos_sq_add_sin_sq_complex α
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, splitIso, sum_fin3]
  fin_cases q <;> fin_cases q' <;>
    simp [splitEntry, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    linear_combination (1 + (Real.cos α : ℂ) * Real.cos α + Real.sin α * Real.sin α) * h +
      (1 / 2 : ℂ) * hcs

/-- The output rule: `(1 - f)[(1 - b)c + b a] + f[b ⊕ a c]` for outcomes `l = (a, b, c)`. -/
def splitOut (f : Bool) (l : Fin 3 → Fin 2) : Fin 2 :=
  if f then l 1 + l 0 * l 2 else if l 1 = 0 then l 2 else l 0

/-- The oracles: the `R_Y(2α)` measurement and two `f`-measure`(I, H)` protocols. -/
noncomputable def splitOracles (R H₁ H₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    Fin 3 → ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  ![R, H₁, H₂]

/-- **The construction of `lemma:anglesplitting`.** -/
noncomputable def splitAngle (α : ℝ) (R H₁ H₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  combine (splitOracles R H₁ H₂) (splitIso α) (isIsometry_splitIso α) splitOut f

/-- The bases of the oracles. -/
noncomputable def splitBases (α : ℝ) : Fin 3 → Bool → Fin 2 → Fin 2 → ℂ :=
  ![ryPair (2 * α), hPair, hPair]

theorem splitVec_orth (α : ℝ) (b : Bool) (l : Fin 3 → Fin 2) (j : Fin 2)
    (hj : splitOut b l ≠ j) :
    ∑ q, star (ryPair α b j q) * combineVec (splitBases α) (splitIso α) b l q = 0 := by
  have hcs : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
    have := cos_sq_add_sin_sq_complex (α / 2)
    linear_combination this
  have h2 : 2 * α / 2 = α := by ring
  have hca : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    rw [← Real.cos_two_mul', show 2 * (α / 2) = α by ring]
  have hsa : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    rw [← Real.sin_two_mul, show 2 * (α / 2) = α by ring]
  obtain ⟨a₀, a₁, a₂, rfl⟩ : ∃ a₀ a₁ a₂, l = ![a₀, a₁, a₂] :=
    ⟨l 0, l 1, l 2, (fin3Equiv.left_inv l).symm⟩
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, splitIso,
    sum_fin3, Fin.prod_univ_three, splitBases]
  set c : ℂ := (Real.cos (α / 2) : ℂ)
  set s : ℂ := (Real.sin (α / 2) : ℂ)
  cases b
  · fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases j <;>
      simp_all [splitOut, splitEntry, ryPair, hPair, compVec]
  · fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases j <;>
      (try (exfalso; simp [splitOut] at hj; done)) <;>
      simp only [splitEntry, ryPair, ryVecs, hPair, hadVec, Fin.sum_univ_two, h2, hca, hsa,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Fin.isValue, Matrix.head_cons, Matrix.tail_cons] <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination -rt2 ^ 3 * s * (c ^ 2 + s ^ 2) * hcs
    · linear_combination -rt2 ^ 3 * s * (c ^ 2 + s ^ 2) * hcs
    · linear_combination rt2 ^ 3 * c * (c ^ 2 + s ^ 2) * hcs
    · linear_combination rt2 ^ 3 * c * (c ^ 2 + s ^ 2) * hcs
    · linear_combination -rt2 ^ 3 * c * (c ^ 2 + s ^ 2) * hcs
    · linear_combination rt2 ^ 3 * s * (c ^ 2 + s ^ 2) * hcs
    · linear_combination -rt2 ^ 3 * s * (c ^ 2 + s ^ 2) * hcs
    · linear_combination rt2 ^ 3 * c * (c ^ 2 + s ^ 2) * hcs

/-- **`lemma:anglesplitting`** (`R_Y` form): an `f`-measure`(I, R_Y(2α))` protocol with error `δ`
and two `f`-measure`(I, H)` protocols with errors `δ₁`, `δ₂` give `f`-measure`(I, R_Y(α))` with
error `δ + δ₁ + δ₂`, exactly (one use of each). -/
theorem splitAngle_implements {R H₁ H₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {α δ δ₁ δ₂ : ℝ} (hR : ImplementsControlled R f (ryTask (2 * α)) δ)
    (h₁ : ImplementsControlled H₁ f hTask δ₁) (h₂ : ImplementsControlled H₂ f hTask δ₂) :
    ImplementsControlled (splitAngle α R H₁ H₂ f) f (ryTask α) (δ + δ₁ + δ₂) := by
  have hv : ∀ j b, IsONB (splitBases α j b) := fun j b => by
    fin_cases j
    · exact isONB_ryPair (2 * α) b
    · exact isONB_hPair b
    · exact isONB_hPair b
  have hP : ∀ j, ImplementsControlled (splitOracles R H₁ H₂ j) f (measTask (splitBases α j))
      ((![δ, δ₁, δ₂] : Fin 3 → ℝ) j) := fun j => by
    fin_cases j
    · exact hR
    · exact h₁
    · exact h₂
  have h := combine_implements_of_orth (isIsometry_splitIso α) hv hP (isONB_ryPair α)
    (out := splitOut) (fun b i => by
      cases b
      · exact ⟨![0, 0, i], by simp [splitOut]⟩
      · exact ⟨![0, i, 0], by simp [splitOut]⟩) (splitVec_orth α)
  unfold splitAngle
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- **`f`-measure`(I, R_Y(θ))` ⇒ `f`-measure`(I, R_X(θ))`** (pre-processing `S`). -/
theorem ry_to_rx {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {θ δ : ℝ} (hP : ImplementsControlled P f (ryTask θ) δ) :
    ImplementsControlled (transform P sGate isIsometry_sGate (fun _ k => k) f) f
      (rxTask θ) δ := by
  refine transform_implements isIsometry_sGate (isONB_ryPair θ) (isONB_rxPair θ) hP surj_id ?_
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [rxPair, ryPair, rxVecs, ryVecs, compVec, sGate, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;> qring

/-- **`f`-measure`(I, H)` is `f`-measure`(I, R_Y(π/2))`** (`R_Y(π/2)|0⟩ = |+⟩`,
`R_Y(π/2)|1⟩ = -|-⟩`): one oracle, no pre-processing. -/
theorem h_to_ry_half_pi {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f hTask δ) :
    ImplementsControlled (transform P 1 isIsometry_one2 (fun _ k => k) f) f
      (ryTask (Real.pi / 2)) δ := by
  refine transform_implements isIsometry_one2 isONB_hPair (isONB_ryPair _) hP surj_id ?_
  have hc : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [ryPair, hPair, ryVecs, hadVec, compVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- **`lemma:anglesplitting`** (the paper's `R_X` form): `f`-measure`(I, R_X(2α))` and two
`f`-measure`(I, H)` protocols give `f`-measure`(I, R_X(α))`, errors adding. -/
noncomputable def splitAngleX (α : ℝ) (R H₁ H₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  transform (splitAngle α (transform R sdGate isIsometry_sdGate (fun _ k => k) f) H₁ H₂ f)
    sGate isIsometry_sGate (fun _ k => k) f

theorem splitAngleX_implements {R H₁ H₂ : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {α δ δ₁ δ₂ : ℝ} (hR : ImplementsControlled R f (rxTask (2 * α)) δ)
    (h₁ : ImplementsControlled H₁ f hTask δ₁) (h₂ : ImplementsControlled H₂ f hTask δ₂) :
    ImplementsControlled (splitAngleX α R H₁ H₂ f) f (rxTask α) (δ + δ₁ + δ₂) :=
  ry_to_rx (splitAngle_implements (rx_to_ry hR) h₁ h₂)

end NLQC.Papers.BluhmBeyondClifford
