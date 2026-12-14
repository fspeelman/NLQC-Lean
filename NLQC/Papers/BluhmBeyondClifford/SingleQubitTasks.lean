module

public import NLQC.Papers.BluhmBeyondClifford.MeasureCombine

@[expose] public section

/-!
# Single-qubit `f`-measure tasks and one-oracle transformations
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core

variable {X Y : Type}

/-- Close a polynomial identity in real casts and `i`. -/
macro "qring" : tactic => `(tactic| first
  | ring1
  | (ring_nf; done)
  | (ring_nf; simp only [Complex.I_sq]; ring1)
  | (ring_nf; simp only [Complex.I_pow_three]; ring1)
  | (ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring1)
  | (ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring1)
  | (ring_nf; simp only [Complex.I_sq, map_ofNat]; ring1))

/-- `R_X(θ)|i⟩ = cos(θ/2)|i⟩ - i sin(θ/2)|1-i⟩`. -/
noncomputable def rxVecs (θ : ℝ) (i q : Fin 2) : ℂ :=
  if q = i then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- `R_Y(θ)|0⟩ = (cos(θ/2), sin(θ/2))`, `R_Y(θ)|1⟩ = (-sin(θ/2), cos(θ/2))`. -/
noncomputable def ryVecs (θ : ℝ) (i q : Fin 2) : ℂ :=
  if q = i then (Real.cos (θ / 2) : ℂ)
    else if i = 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)

/-- The bases of `f`-measure`(I, R_X(θ))`. -/
noncomputable def rxPair (θ : ℝ) (b : Bool) : Fin 2 → Fin 2 → ℂ :=
  if b then rxVecs θ else compVec

/-- The bases of `f`-measure`(I, R_Y(θ))`. -/
noncomputable def ryPair (θ : ℝ) (b : Bool) : Fin 2 → Fin 2 → ℂ :=
  if b then ryVecs θ else compVec

/-- The bases of `f`-measure`(I, H)`. -/
noncomputable def hPair (b : Bool) : Fin 2 → Fin 2 → ℂ :=
  if b then hadVec else compVec

/-- **`f`-measure`(I, R_X(θ))`.** -/
noncomputable abbrev rxTask (θ : ℝ) := measTask (rxPair θ)

/-- **`f`-measure`(I, R_Y(θ))`.** -/
noncomputable abbrev ryTask (θ : ℝ) := measTask (ryPair θ)

/-- **`f`-measure`(I, H)`.** -/
noncomputable abbrev hTask := measTask hPair

theorem hTask_eq : hTask = measureIH Unit := by
  funext b
  cases b <;> rfl

theorem measureRX_eq (θ : ℝ) : measureRX θ = rxTask (-θ) := by
  funext b
  simp only [measureRX, measTask, rxPair]
  congr 2
  funext i q
  cases b
  · rfl
  · simp only [measBasis, ↓reduceIte, rxVecs, neg_div, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, eq_comm (a := q)]

/-! ### Orthonormal bases -/

theorem isONB_compVec : IsONB compVec :=
  ⟨compVec_complete, fun i j => by fin_cases i <;> fin_cases j <;> simp [compVec]⟩

theorem isONB_hadVec : IsONB hadVec := by
  have h := sqrt_two_inv_mul_self
  refine ⟨hadVec_complete, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hadVec, Fin.sum_univ_two] <;> linear_combination 2 * h

theorem cos_sq_add_sin_sq_complex (θ : ℝ) :
    (Real.cos θ : ℂ) * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
  exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq θ] : Real.cos θ * Real.cos θ +
    Real.sin θ * Real.sin θ = 1)

theorem isONB_rxVecs (θ : ℝ) : IsONB (rxVecs θ) := by
  have h := cos_sq_add_sin_sq_complex (θ / 2)
  refine ⟨fun q q' => ?_, fun i j => ?_⟩ <;>
  [fin_cases q <;> fin_cases q'; fin_cases i <;> fin_cases j] <;>
  simp [rxVecs, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
  first
    | linear_combination h - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_mul_I
    | ring

theorem isONB_ryVecs (θ : ℝ) : IsONB (ryVecs θ) := by
  have h := cos_sq_add_sin_sq_complex (θ / 2)
  refine ⟨fun q q' => ?_, fun i j => ?_⟩ <;>
  [fin_cases q <;> fin_cases q'; fin_cases i <;> fin_cases j] <;>
  simp [ryVecs, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
  first
    | linear_combination h
    | ring

theorem isONB_rxPair (θ : ℝ) (b : Bool) : IsONB (rxPair θ b) := by
  cases b
  · exact isONB_compVec
  · exact isONB_rxVecs θ

theorem isONB_ryPair (θ : ℝ) (b : Bool) : IsONB (ryPair θ b) := by
  cases b
  · exact isONB_compVec
  · exact isONB_ryVecs θ

theorem isONB_hPair (b : Bool) : IsONB (hPair b) := by
  cases b
  · exact isONB_compVec
  · exact isONB_hadVec

/-! ### Alice's local measurement -/

/-- Alice measures in the computational basis and sends the outcome: an exact oracle for the
trivial task `f`-measure`(I, I)` at no cost. -/
noncomputable def compOracle : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  measureLocal compVec compVec_complete

theorem compOracle_implements (f : X → Y → Bool) :
    ImplementsControlled compOracle f (measTask fun _ => compVec) 0 := by
  intro x y
  rw [compOracle, channel_measureLocal]
  exact le_of_eq (diamondError_self _)

/-! ### One-oracle transformations -/

/-- The single qubit `Unit → Fin 2` of a one-element family. -/
abbrev oneQ : (Unit → Fin 2) ≃ Fin 2 := Equiv.funUnique Unit (Fin 2)

theorem isIsometry_submatrix_oneQ {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) :
    IsIsometry (W.submatrix oneQ id) :=
  hW.submatrix_equiv oneQ (Equiv.refl _)

/-- **One oracle with local pre- and post-processing**: Alice applies `W`, the oracle measures,
and both parties output `out (f x y)` of the outcome. -/
noncomputable def transform (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : IsIsometry W) (out : Bool → Fin 2 → Fin 2)
    (f : X → Y → Bool) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  combine (fun _ : Unit => P) (W.submatrix oneQ id) (isIsometry_submatrix_oneQ hW)
    (fun b l => out b (l ())) f

theorem combineVec_unit (v : Bool → Fin 2 → Fin 2 → ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Bool) (l : Unit → Fin 2) :
    combineVec (fun _ : Unit => v) (W.submatrix oneQ id) b l = Wᴴ *ᵥ v b (l ()) := by
  funext q
  simp only [combineVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id_eq, Finset.univ_unique, Finset.prod_singleton]
  exact Fintype.sum_equiv oneQ _ _ fun x => rfl

/-- **One-oracle transformations preserve the error**: if `W† v_b(i)` is orthogonal to the target
basis vectors other than `t_b(out b i)`, the transformed protocol implements the target task. -/
theorem transform_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : IsIsometry W) {out : Bool → Fin 2 → Fin 2}
    {f : X → Y → Bool} {v t : Bool → Fin 2 → Fin 2 → ℂ} (hv : ∀ b, IsONB (v b))
    (ht : ∀ b, IsONB (t b)) {δ : ℝ} (hP : ImplementsControlled P f (measTask v) δ)
    (hs : ∀ b i, ∃ j, out b j = i)
    (horth : ∀ b i j, out b i ≠ j → ∑ q, star (t b j q) * (Wᴴ *ᵥ v b i) q = 0) :
    ImplementsControlled (transform P W hW out f) f (measTask t) δ := by
  have h := combine_implements_of_orth (J := Unit)
    (isIsometry_submatrix_oneQ hW) (out := fun b l => out b (l ())) (f := f)
    (fun _ b => hv b) (δ := fun _ => δ) (fun _ => hP) ht
    (fun b i => by
      obtain ⟨j, hj⟩ := hs b i
      exact ⟨fun _ => j, hj⟩)
    (fun b l i hl => by rw [combineVec_unit]; exact horth b (l ()) i hl)
  unfold transform
  simpa only [Finset.univ_unique, Finset.sum_singleton] using h

/-! ### Elementary equivalences (`lemma:anglecharacterization`) -/

theorem surj_id (b : Bool) (i : Fin 2) : ∃ j, (fun (_ : Bool) (k : Fin 2) => k) b j = i := ⟨i, rfl⟩

/-- `S = diag(1, i)`. -/
def sGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- `S† = diag(1, -i)`. -/
def sdGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]

/-- `Z = diag(1, -1)`. -/
def zGate : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem isIsometry_sGate : IsIsometry sGate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem isIsometry_sdGate : IsIsometry sdGate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sdGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem isIsometry_zGate : IsIsometry zGate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem isIsometry_one2 : IsIsometry (1 : Matrix (Fin 2) (Fin 2) ℂ) := isIsometry_one

/-- **`f`-measure`(I, H)` ⇒ `f`-measure`(I, R_X(π/2))`** (pre-processing `S`, one oracle). -/
theorem h_to_rx_half_pi {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f hTask δ) :
    ImplementsControlled (transform P sGate isIsometry_sGate (fun _ k => k) f) f
      (rxTask (Real.pi / 2)) δ := by
  refine transform_implements isIsometry_sGate isONB_hPair (isONB_rxPair _) hP surj_id ?_
  have hc : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [rxPair, hPair, rxVecs, hadVec, compVec, sGate, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Real.cos_pi_div_four,
      Real.sin_pi_div_four] <;>
    qring

/-- **`f`-measure`(I, R_X(θ))` ⇒ `f`-measure`(I, R_Y(θ))`** (pre-processing `S†`). -/
theorem rx_to_ry {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {θ δ : ℝ} (hP : ImplementsControlled P f (rxTask θ) δ) :
    ImplementsControlled (transform P sdGate isIsometry_sdGate (fun _ k => k) f) f
      (ryTask θ) δ := by
  refine transform_implements isIsometry_sdGate (isONB_rxPair θ) (isONB_ryPair θ) hP surj_id ?_
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [rxPair, ryPair, rxVecs, ryVecs, compVec, sdGate, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;>
    qring

/-- **`f`-measure`(I, R_X(θ))` ⇒ `f`-measure`(I, R_X(-θ))`** (pre-processing `Z`). -/
theorem rx_to_rx_neg {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {θ δ : ℝ} (hP : ImplementsControlled P f (rxTask θ) δ) :
    ImplementsControlled (transform P zGate isIsometry_zGate (fun _ k => k) f) f
      (rxTask (-θ)) δ := by
  refine transform_implements isIsometry_zGate (isONB_rxPair θ) (isONB_rxPair (-θ)) hP surj_id
    ?_
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [rxPair, rxVecs, compVec, zGate, Matrix.mulVec, dotProduct, neg_div,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;> qring

/-- The relabelling `i ↦ 1 - i` for `f = 1`. -/
def flipOne (b : Bool) (k : Fin 2) : Fin 2 := if b then 1 - k else k

theorem surj_flipOne (b : Bool) (i : Fin 2) : ∃ j, flipOne b j = i := by
  cases b
  · exact ⟨i, rfl⟩
  · exact ⟨1 - i, by simp [flipOne]⟩

/-- **`f`-measure`(I, R_X(θ))` ⇒ `f`-measure`(I, R_X(θ + π))`** (relabel the outcome when
`f = 1`, since `R_X(θ + π) = -i R_X(θ) X`). -/
theorem rx_to_rx_add_pi {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {θ δ : ℝ} (hP : ImplementsControlled P f (rxTask θ) δ) :
    ImplementsControlled (transform P 1 isIsometry_one2 flipOne f) f
      (rxTask (θ + Real.pi)) δ := by
  refine transform_implements isIsometry_one2 (isONB_rxPair θ) (isONB_rxPair _) hP
    surj_flipOne ?_
  have hc : (θ + Real.pi) / 2 = θ / 2 + Real.pi / 2 := by ring
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [flipOne, rxPair, rxVecs, compVec, Matrix.mulVec, dotProduct, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> qring

/-- **`f`-measure`(I, R_X(θ))` ⇒ `f`-measure`(I, R_X(θ - π))`**. -/
theorem rx_to_rx_sub_pi {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {θ δ : ℝ} (hP : ImplementsControlled P f (rxTask θ) δ) :
    ImplementsControlled (transform P 1 isIsometry_one2 flipOne f) f
      (rxTask (θ - Real.pi)) δ := by
  refine transform_implements isIsometry_one2 (isONB_rxPair θ) (isONB_rxPair _) hP
    surj_flipOne ?_
  have hc : (θ - Real.pi) / 2 = θ / 2 - Real.pi / 2 := by ring
  intro b i j hij
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [flipOne, rxPair, rxVecs, compVec, Matrix.mulVec, dotProduct, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;> qring

/-! ### The normal form `f`-measure`(U₀, U₁)` ⇔ `f`-measure`(I, R_X(θ))` -/

/-- The bases `U_b |i⟩` of `f`-measure`(U₀, U₁)`. -/
def uPair (U₀ U₁ : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) : Fin 2 → Fin 2 → ℂ :=
  fun i q => (if b then U₁ else U₀) q i

/-- **`f`-measure`(U₀, U₁)`**: measure in the basis `U₀|i⟩` (`f = 0`) or `U₁|i⟩` (`f = 1`). -/
noncomputable abbrev uTask (U₀ U₁ : Matrix (Fin 2) (Fin 2) ℂ) := measTask (uPair U₀ U₁)

theorem isONB_cols {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    IsONB (fun i q => U q i) := by
  have h1 := mem_unitaryGroup_iff.mp hU
  have h2 := mem_unitaryGroup_iff'.mp hU
  refine ⟨fun q q' => ?_, fun i j => ?_⟩
  · have := congrFun (congrFun h1 q) q'
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this
  · have := congrFun (congrFun h2 i) j
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using this

theorem isONB_uPair {U₀ U₁ : Matrix (Fin 2) (Fin 2) ℂ} (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ)
    (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) (b : Bool) : IsONB (uPair U₀ U₁ b) := by
  cases b
  · exact isONB_cols hU₀
  · exact isONB_cols hU₁

/-- **The phase choice** behind the `ZXZ` decomposition: for the columns `(a, b)`, `(c, d)` of a
qubit unitary there is a phase `β` making `diag(1, β̄) V` have the columns of `R_X(θ)`,
`cos(θ/2) = |a|`, `sin(θ/2) = |b|`, up to phases. -/
theorem exists_nf_phase {a b c d : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (horth : star a * c + star b * d = 0) (hc : ‖c‖ = ‖b‖) (hd : ‖d‖ = ‖a‖) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ Complex.I * (‖b‖ : ℂ) * a + (‖a‖ : ℂ) * star β * b = 0 ∧
      (‖a‖ : ℂ) * c + Complex.I * (‖b‖ : ℂ) * star β * d = 0 := by
  by_cases h0 : a = 0 ∨ b = 0
  · refine ⟨1, by simp, ?_, ?_⟩
    · rcases h0 with rfl | rfl <;> simp
    · rcases h0 with rfl | rfl
      · rw [norm_zero] at hd
        rw [norm_eq_zero.mp hd]
        simp
      · rw [norm_zero] at hc
        rw [norm_eq_zero.mp hc]
        simp
  · rw [not_or] at h0
    obtain ⟨ha, hb⟩ := h0
    have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
    have hnb : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb
    refine ⟨star (-Complex.I * (‖b‖ : ℂ) * a / ((‖a‖ : ℂ) * b)), ?_, ?_, ?_⟩
    · have h1 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      have h2 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      simp only [norm_star, norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        norm_norm, one_mul]
      field_simp
    · rw [star_star]
      field_simp
      ring
    · rw [star_star]
      have hsa : (‖a‖ : ℂ) ^ 2 = star a * a := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      have hsb : (‖b‖ : ℂ) ^ 2 = star b * b := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        push_cast
        ring
      field_simp
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (a * b) * horth + (c * b) * hsa + (a * d) * hsb -
        (‖b‖ : ℂ) ^ 2 * a * d * hI

/-- The angle of the normal form: `cos(θ/2) = |(U₀† U₁)₀₀|`, `θ ∈ [0, π]`. -/
noncomputable def nfAngle (U₀ U₁ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  2 * Real.arccos ‖(U₀ᴴ * U₁) 0 0‖

section NormalForm

variable {U₀ U₁ : Matrix (Fin 2) (Fin 2) ℂ}

theorem nf_facts (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ) (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) :
    ‖(U₀ᴴ * U₁) 0 0‖ ^ 2 + ‖(U₀ᴴ * U₁) 1 0‖ ^ 2 = 1 ∧
      star ((U₀ᴴ * U₁) 0 0) * (U₀ᴴ * U₁) 0 1 + star ((U₀ᴴ * U₁) 1 0) * (U₀ᴴ * U₁) 1 1 = 0 ∧
      ‖(U₀ᴴ * U₁) 0 1‖ = ‖(U₀ᴴ * U₁) 1 0‖ ∧ ‖(U₀ᴴ * U₁) 1 1‖ = ‖(U₀ᴴ * U₁) 0 0‖ := by
  have hU₀' : U₀ᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
    exact mem_unitaryGroup_iff'.mp hU₀
  have hV : U₀ᴴ * U₁ ∈ unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hU₀' hU₁
  set V := U₀ᴴ * U₁
  have h1 := mem_unitaryGroup_iff'.mp hV
  have h2 := mem_unitaryGroup_iff.mp hV
  have e : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have e' : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, e]
  have c00 := congrFun (congrFun h1 0) 0
  have c01 := congrFun (congrFun h1 0) 1
  have c11 := congrFun (congrFun h1 1) 1
  have r00 := congrFun (congrFun h2 0) 0
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), e, e'] at c00 c01 c11 r00
  have c00' : ‖V 0 0‖ ^ 2 + ‖V 1 0‖ ^ 2 = 1 := by exact_mod_cast c00
  have c11' : ‖V 0 1‖ ^ 2 + ‖V 1 1‖ ^ 2 = 1 := by exact_mod_cast c11
  have r00' : ‖V 0 0‖ ^ 2 + ‖V 0 1‖ ^ 2 = 1 := by exact_mod_cast r00
  refine ⟨c00', c01, ?_, ?_⟩
  · have : ‖V 0 1‖ ^ 2 = ‖V 1 0‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  · have : ‖V 1 1‖ ^ 2 = ‖V 0 0‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

/-- The phase of the normal form. -/
noncomputable def nfPhase (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ)
    (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) : ℂ :=
  (exists_nf_phase (nf_facts hU₀ hU₁).1 (nf_facts hU₀ hU₁).2.1 (nf_facts hU₀ hU₁).2.2.1
    (nf_facts hU₀ hU₁).2.2.2).choose

theorem nfPhase_spec (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ) (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) :
    ‖nfPhase hU₀ hU₁‖ = 1 ∧
      Complex.I * (‖(U₀ᴴ * U₁) 1 0‖ : ℂ) * (U₀ᴴ * U₁) 0 0 +
        (‖(U₀ᴴ * U₁) 0 0‖ : ℂ) * star (nfPhase hU₀ hU₁) * (U₀ᴴ * U₁) 1 0 = 0 ∧
      (‖(U₀ᴴ * U₁) 0 0‖ : ℂ) * (U₀ᴴ * U₁) 0 1 +
        Complex.I * (‖(U₀ᴴ * U₁) 1 0‖ : ℂ) * star (nfPhase hU₀ hU₁) * (U₀ᴴ * U₁) 1 1 = 0 :=
  (exists_nf_phase (nf_facts hU₀ hU₁).1 (nf_facts hU₀ hU₁).2.1 (nf_facts hU₀ hU₁).2.2.1
    (nf_facts hU₀ hU₁).2.2.2).choose_spec

/-- The pre-processing of the normal form: `U₀ diag(1, β)`. -/
noncomputable def nfGate (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ)
    (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U₀ * !![1, 0; 0, nfPhase hU₀ hU₁]

theorem nfGate_unitary (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ)
    (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) : nfGate hU₀ hU₁ ∈ unitaryGroup (Fin 2) ℂ := by
  refine Submonoid.mul_mem _ hU₀ ?_
  have hβ := (nfPhase_spec hU₀ hU₁).1
  have e : (starRingEnd ℂ) (nfPhase hU₀ hU₁) * nfPhase hU₀ hU₁ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hβ]
    norm_num
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e]

theorem cos_half_nfAngle (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ)
    (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ) :
    Real.cos (nfAngle U₀ U₁ / 2) = ‖(U₀ᴴ * U₁) 0 0‖ ∧
      Real.sin (nfAngle U₀ U₁ / 2) = ‖(U₀ᴴ * U₁) 1 0‖ := by
  have h := (nf_facts hU₀ hU₁).1
  have hn0 := norm_nonneg ((U₀ᴴ * U₁) 0 0)
  have hn1 := norm_nonneg ((U₀ᴴ * U₁) 1 0)
  have hle : ‖(U₀ᴴ * U₁) 0 0‖ ≤ 1 := by nlinarith
  have hθ : nfAngle U₀ U₁ / 2 = Real.arccos ‖(U₀ᴴ * U₁) 0 0‖ := by
    rw [nfAngle]
    ring
  rw [hθ, Real.cos_arccos (by linarith) hle, Real.sin_arccos]
  refine ⟨rfl, ?_⟩
  rw [show 1 - ‖(U₀ᴴ * U₁) 0 0‖ ^ 2 = ‖(U₀ᴴ * U₁) 1 0‖ ^ 2 by linarith]
  exact Real.sqrt_sq (norm_nonneg _)

theorem sum_star_mul_mulVec (A B : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) (j : Fin 2) :
    ∑ q, star (A q j) * (B *ᵥ x) q = ((Aᴴ * B) *ᵥ x) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  ring

theorem conjTranspose_mulVec_col (G U : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    (Gᴴ *ᵥ fun q => U q i) = fun q => (Gᴴ * U) q i := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem unitary_conjTranspose_mul_self {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) : Uᴴ * U = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.mp hU

/-- **`f`-measure`(U₀, U₁)` ⇒ `f`-measure`(I, R_X(θ))`**, `θ = nfAngle U₀ U₁`
(`lemma:anglecharacterization`): one oracle, pre-processing `U₀ diag(1, β)`. -/
theorem uTask_to_rx (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ) (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ)
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (hP : ImplementsControlled P f (uTask U₀ U₁) δ) :
    ImplementsControlled (transform P (nfGate hU₀ hU₁)
      (mem_unitaryGroup_iff'.mp (nfGate_unitary hU₀ hU₁)) (fun _ k => k) f) f
      (rxTask (nfAngle U₀ U₁)) δ := by
  refine transform_implements _ (isONB_uPair hU₀ hU₁) (isONB_rxPair _) hP surj_id ?_
  obtain ⟨hc, hs⟩ := cos_half_nfAngle hU₀ hU₁
  obtain ⟨_, e1, e2⟩ := nfPhase_spec hU₀ hU₁
  have hG : ∀ b : Bool, (nfGate hU₀ hU₁)ᴴ * (if b then U₁ else U₀) =
      (!![1, 0; 0, nfPhase hU₀ hU₁])ᴴ * (if b then U₀ᴴ * U₁ else 1) := fun b => by
    rw [nfGate, conjTranspose_mul, Matrix.mul_assoc]
    cases b
    · simp [unitary_conjTranspose_mul_self hU₀]
    · rfl
  intro b i j hij
  rw [show uPair U₀ U₁ b i = fun q => (if b then U₁ else U₀) q i from rfl,
    conjTranspose_mulVec_col, hG]
  set V := U₀ᴴ * U₁ with hV
  rw [Complex.star_def] at e1 e2
  cases b
  · fin_cases i <;> fin_cases j <;>
      simp_all [rxPair, compVec, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [rxPair, rxVecs, ↓reduceIte, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply, hc, hs]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination e1
    · simp only [rxPair, rxVecs, ↓reduceIte, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.conjTranspose_apply, hc, hs]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination e2
    · exact absurd rfl hij

/-- **`f`-measure`(I, R_X(θ))` ⇒ `f`-measure`(U₀, U₁)`**, `θ = nfAngle U₀ U₁`
(`lemma:anglecharacterization`, the reverse direction): one oracle, pre-processing
`(U₀ diag(1, β))†`. -/
theorem rx_to_uTask (hU₀ : U₀ ∈ unitaryGroup (Fin 2) ℂ) (hU₁ : U₁ ∈ unitaryGroup (Fin 2) ℂ)
    {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool} {δ : ℝ}
    (hP : ImplementsControlled P f (rxTask (nfAngle U₀ U₁)) δ) :
    ImplementsControlled (transform P (nfGate hU₀ hU₁)ᴴ
      (by
        rw [IsIsometry, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
        exact mem_unitaryGroup_iff.mp (nfGate_unitary hU₀ hU₁)) (fun _ k => k) f) f
      (uTask U₀ U₁) δ := by
  refine transform_implements _ (isONB_rxPair _) (isONB_uPair hU₀ hU₁) hP surj_id ?_
  obtain ⟨hc, hs⟩ := cos_half_nfAngle hU₀ hU₁
  obtain ⟨_, e1, e2⟩ := nfPhase_spec hU₀ hU₁
  have hG : ∀ b : Bool, (if b then U₁ else U₀)ᴴ * nfGate hU₀ hU₁ =
      (if b then (U₀ᴴ * U₁)ᴴ else 1) * !![1, 0; 0, nfPhase hU₀ hU₁] := fun b => by
    rw [nfGate, ← Matrix.mul_assoc]
    cases b
    · simp [unitary_conjTranspose_mul_self hU₀]
    · simp [conjTranspose_mul]
  intro b i j hij
  have hu : ∀ q, uPair U₀ U₁ b j q = (if b then U₁ else U₀) q j := fun q => rfl
  simp only [hu]
  rw [conjTranspose_conjTranspose, sum_star_mul_mulVec, hG]
  set V := U₀ᴴ * U₁ with hV
  have e1' := congrArg (starRingEnd ℂ) e1
  have e2' := congrArg (starRingEnd ℂ) e2
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.star_def,
    Complex.conj_conj, map_zero] at e1' e2'
  cases b
  · fin_cases i <;> fin_cases j <;>
      simp_all [rxPair, compVec, Matrix.mulVec, dotProduct]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [rxPair, rxVecs, ↓reduceIte, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hc, hs]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination e2'
    · simp only [rxPair, rxVecs, ↓reduceIte, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hc, hs]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination e1'
    · exact absurd rfl hij

end NormalForm

end NLQC.Papers.BluhmBeyondClifford
