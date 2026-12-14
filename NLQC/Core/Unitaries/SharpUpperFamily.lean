module

public import NLQC.Core.Channels.MixtureLowerBound
public import NLQC.Core.Channels.UnitaryIdentities
public import NLQC.Core.Unitaries.ProbabilisticSynthesis
public import NLQC.Core.Unitaries.UnitaryError
public import NLQC.Core.Unitaries.UnitaryNet

@[expose] public section

/-!
# The family that makes the upper bound `ε²` of unitary synthesis sharp
-/

namespace NLQC.Core

open Matrix Complex NLQC Real
open scoped Kronecker ComplexOrder

section Householder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A unitary with a prescribed column** (a phase times a Householder reflection). -/
theorem exists_unitary_col_eq (i₀ : n) {f : n → ℂ} (hf : star f ⬝ᵥ f = 1) :
    ∃ V ∈ unitaryGroup n ℂ, ∀ k, V k i₀ = f k := by
  obtain ⟨ω, hω, hωf⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ f i₀ = ω * r := by
    by_cases h0 : f i₀ = 0
    · exact ⟨1, by simp, 0, le_rfl, by simp [h0]⟩
    · refine ⟨f i₀ / ‖f i₀‖, ?_, ‖f i₀‖, norm_nonneg _, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      · rw [div_mul_cancel₀]; exact_mod_cast norm_ne_zero_iff.mpr h0
  obtain ⟨r, hr0, hfr⟩ := hωf
  have hωω : star ω * ω = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω]
    simp
  set g : n → ℂ := Pi.single i₀ 1
  set f' : n → ℂ := star ω • f
  have hf' : star f' ⬝ᵥ f' = 1 := by
    simp only [f', star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_star, hf]
    linear_combination hωω
  have hf'i : f' i₀ = (r : ℂ) := by
    simp only [f', Pi.smul_apply, smul_eq_mul, hfr]
    linear_combination (r : ℂ) * hωω
  -- it suffices to map `g` to `f'` by a unitary `H`
  suffices hH : ∃ H ∈ unitaryGroup n ℂ, H *ᵥ g = f' by
    obtain ⟨H, hH, hHg⟩ := hH
    refine ⟨ω • H, ?_, fun k => ?_⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.mp hH,
        mul_comm, hωω, one_smul]
    · have := congrFun hHg k
      simp only [g, mulVec_single_one, col_apply] at this
      rw [Matrix.smul_apply, this, smul_eq_mul]
      simp only [f', Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      rw [mul_comm ω, hωω, one_mul]
  by_cases hfg : f' = g
  · exact ⟨1, Submonoid.one_mem _, by rw [one_mulVec, hfg]⟩
  set w : n → ℂ := g - f'
  have hgg : star g ⬝ᵥ g = 1 := by simp [g]
  have hgf : star g ⬝ᵥ f' = (r : ℂ) := by simp [g, hf'i]
  have hfg' : star f' ⬝ᵥ g = (r : ℂ) := by
    simp only [g, dotProduct_single, mul_one, Pi.star_apply, hf'i, Complex.star_def,
      Complex.conj_ofReal]
  have hww : star w ⬝ᵥ w = ((2 - 2 * r : ℝ) : ℂ) := by
    simp only [w, star_sub, sub_dotProduct, dotProduct_sub, hgg, hgf, hfg', hf']
    push_cast; ring
  have hwg : star w ⬝ᵥ g = ((1 - r : ℝ) : ℂ) := by
    simp only [w, star_sub, sub_dotProduct, hgg, hfg']
    push_cast; ring
  have hw0 : (2 - 2 * r : ℝ) ≠ 0 := by
    intro h
    have hww0 : star w ⬝ᵥ w = 0 := by rw [hww, h, Complex.ofReal_zero]
    have hw : w = 0 := dotProduct_star_self_eq_zero.mp hww0
    exact hfg (by rw [← sub_eq_zero, ← neg_sub, show g - f' = w from rfl, hw, neg_zero])
  set c : ℂ := ((2 / (2 - 2 * r) : ℝ) : ℂ)
  set H : Matrix n n ℂ := 1 - c • vecMulVec w (star w)
  have hcw : c * star w ⬝ᵥ w = 2 := by
    rw [hww, ← Complex.ofReal_mul, div_mul_cancel₀ _ hw0]; norm_num
  have hHh : Hᴴ = H := by
    simp only [H, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      conjTranspose_vecMulVec, star_star, c, Complex.star_def, Complex.conj_ofReal]
  have hHH : H * H = 1 := by
    simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec_star, smul_smul]
    rw [hcw, show vecMulVec w (star w) - (2 : ℂ) • vecMulVec w (star w) =
      -vecMulVec w (star w) by rw [two_smul]; abel, smul_neg, sub_neg_eq_add, sub_add_cancel]
  refine ⟨H, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hHh, hHH]
  · have hc1 : c * ((1 - r : ℝ) : ℂ) = 1 := by
      have h2 : (2 - 2 * r : ℝ) = 2 * (1 - r) := by ring
      have h1 : (1 - r : ℝ) ≠ 0 := fun h => hw0 (by rw [h2, h, mul_zero])
      simp only [c, ← Complex.ofReal_mul]
      rw [h2, div_mul_eq_mul_div, mul_div_mul_right _ _ h1]
      norm_num
    have hv : vecMulVec w (star w) *ᵥ g = (star w ⬝ᵥ g) • w := by
      funext k
      simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [sub_mulVec, one_mulVec, smul_mulVec, hv, hwg, smul_smul, hc1, one_smul]
    simp only [w, sub_sub_cancel]

end Householder

section Blocks

variable {κ : Type}

/-- `1 ⊕ A` on `Option (Option κ)`: the identity on `|0⟩ = none` and `A` on the rest. -/
def oplusOne (A : Matrix (Option κ) (Option κ) ℂ) :
    Matrix (Option (Option κ)) (Option (Option κ)) ℂ :=
  Matrix.of fun i j => Option.elim i (Option.elim j 1 fun _ => 0) fun a =>
    Option.elim j 0 fun b => A a b

@[simp] theorem oplusOne_none_none (A : Matrix (Option κ) (Option κ) ℂ) :
    oplusOne A none none = 1 := rfl
@[simp] theorem oplusOne_none_some (A : Matrix (Option κ) (Option κ) ℂ) (b : Option κ) :
    oplusOne A none (some b) = 0 := rfl
@[simp] theorem oplusOne_some_none (A : Matrix (Option κ) (Option κ) ℂ) (a : Option κ) :
    oplusOne A (some a) none = 0 := rfl
@[simp] theorem oplusOne_some_some (A : Matrix (Option κ) (Option κ) ℂ) (a b : Option κ) :
    oplusOne A (some a) (some b) = A a b := rfl

variable [DecidableEq κ]

/-- `R(θ) ⊕ 1`: the real rotation by `θ` on `|0⟩ = none`, `|1⟩ = some none`. -/
noncomputable def rotBlock (θ : ℝ) : Matrix (Option (Option κ)) (Option (Option κ)) ℂ :=
  Matrix.of fun i j => Option.elim i
    (Option.elim j (Real.cos θ : ℂ) fun b => Option.elim b (-(Real.sin θ : ℂ)) fun _ => 0)
    fun a => Option.elim a
      (Option.elim j (Real.sin θ : ℂ) fun b => Option.elim b (Real.cos θ : ℂ) fun _ => 0)
      fun a' => Option.elim j 0 fun b => Option.elim b 0 fun b' => if a' = b' then 1 else 0

section RotApply
variable (θ : ℝ) (a b : κ)
@[simp] theorem rotBlock_none_none : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) none none =
    (Real.cos θ : ℂ) := rfl
@[simp] theorem rotBlock_none_one : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) none
    (some none) = -(Real.sin θ : ℂ) := rfl
@[simp] theorem rotBlock_none_two : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) none
    (some (some b)) = 0 := rfl
@[simp] theorem rotBlock_one_none : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) (some none)
    none = (Real.sin θ : ℂ) := rfl
@[simp] theorem rotBlock_one_one : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) (some none)
    (some none) = (Real.cos θ : ℂ) := rfl
@[simp] theorem rotBlock_one_two : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) (some none)
    (some (some b)) = 0 := rfl
@[simp] theorem rotBlock_two_none : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ)
    (some (some a)) none = 0 := rfl
@[simp] theorem rotBlock_two_one : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ)
    (some (some a)) (some none) = 0 := rfl
@[simp] theorem rotBlock_two_two : (rotBlock θ : Matrix (Option (Option κ)) _ ℂ)
    (some (some a)) (some (some b)) = if a = b then 1 else 0 := rfl
end RotApply

variable [Fintype κ]

omit [DecidableEq κ] in
theorem oplusOne_mul (A B : Matrix (Option κ) (Option κ) ℂ) :
    oplusOne A * oplusOne B = oplusOne (A * B) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.mul_apply, Fintype.sum_option]

omit [Fintype κ] in
theorem oplusOne_one : oplusOne (1 : Matrix (Option κ) (Option κ) ℂ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

omit [DecidableEq κ] [Fintype κ] in
theorem star_oplusOne (A : Matrix (Option κ) (Option κ) ℂ) :
    star (oplusOne A) = oplusOne (star A) := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.star_apply]

theorem oplusOne_mem {A : Matrix (Option κ) (Option κ) ℂ} (hA : A ∈ unitaryGroup (Option κ) ℂ) :
    oplusOne A ∈ unitaryGroup (Option (Option κ)) ℂ := by
  rw [mem_unitaryGroup_iff, star_oplusOne, oplusOne_mul, mem_unitaryGroup_iff.mp hA, oplusOne_one]

/-- A unitary fixing `|0⟩` is `1 ⊕ V₂` for a unitary `V₂`. -/
theorem exists_eq_oplusOne {M : Matrix (Option (Option κ)) (Option (Option κ)) ℂ}
    (hM : M ∈ unitaryGroup _ ℂ) (hcol : ∀ i, M i none = if i = none then 1 else 0) :
    ∃ V₂ ∈ unitaryGroup (Option κ) ℂ, M = oplusOne V₂ := by
  have hrow : ∀ b, M none (some b) = 0 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hM) none) none
    simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.star_apply, one_apply_eq, hcol,
      ite_true] at h
    have h' : ∑ b, Complex.normSq (M none (some b)) = 0 := by
      have e : ∀ b, (Complex.normSq (M none (some b)) : ℂ) = M none (some b) *
          star (M none (some b)) := fun b => by
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
      have : ((∑ b, Complex.normSq (M none (some b)) : ℝ) : ℂ) = 0 := by
        push_cast
        simp only [e]
        simpa using h
      exact_mod_cast this
    intro b
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp h' b
      (Finset.mem_univ b)
    exact Complex.normSq_eq_zero.mp this
  set V₂ : Matrix (Option κ) (Option κ) ℂ := Matrix.of fun a b => M (some a) (some b)
  have hMV : M = oplusOne V₂ := by
    ext i j
    cases i <;> cases j
    · simpa using hcol none
    · simp [hrow]
    · simpa using hcol (some _)
    · rfl
  refine ⟨V₂, ?_, hMV⟩
  have h := mem_unitaryGroup_iff'.mp hM
  rw [hMV, star_oplusOne, oplusOne_mul] at h
  rw [mem_unitaryGroup_iff']
  ext a b
  have := congrFun (congrFun h (some a)) (some b)
  simpa [Matrix.one_apply] using this


theorem conjTranspose_rotBlock_mul (θ θ' : ℝ) :
    (rotBlock θ : Matrix (Option (Option κ)) _ ℂ)ᴴ * rotBlock θ' = rotBlock (θ' - θ) := by
  ext i j
  rcases i with _ | _ | a <;> rcases j with _ | _ | b <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option,
      rotBlock_none_none, rotBlock_none_one, rotBlock_none_two, rotBlock_one_none,
      rotBlock_one_one, rotBlock_one_two, rotBlock_two_none, rotBlock_two_one,
      rotBlock_two_two, RCLike.star_def, Complex.conj_ofReal, mul_zero, map_zero, map_neg,
      zero_mul, add_zero, zero_add, Finset.sum_const_zero, Real.cos_sub, Real.sin_sub,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  all_goals first
    | ring1
    | (by_cases hab : a = b
       · subst hab; simp [apply_ite (starRingEnd ℂ), Finset.sum_ite_eq']
       · simp [apply_ite (starRingEnd ℂ), Finset.sum_ite_eq', hab, Ne.symm hab])

omit [Fintype κ] in
theorem rotBlock_zero : (rotBlock 0 : Matrix (Option (Option κ)) _ ℂ) = 1 := by
  ext i j
  rcases i with _ | _ | a <;> rcases j with _ | _ | b <;> simp [Matrix.one_apply]

theorem rotBlock_mem (θ : ℝ) :
    (rotBlock θ : Matrix (Option (Option κ)) _ ℂ) ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_rotBlock_mul, sub_self,
    rotBlock_zero]

omit [Fintype κ] [DecidableEq κ] in
theorem star_dotProduct_kronecker_one_mulVec {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] (A : Matrix ι ι ℂ) (χ : ι × β → ℂ) :
    star χ ⬝ᵥ ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) =
      ∑ k, ∑ i, ∑ j, star (χ (i, k)) * A i j * χ (j, k) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Pi.star_apply, Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Re ⟨χ, (R(φ) ⊕ 1 ⊗ 1) χ⟩ ≥ cos φ` for a unit vector `χ`. -/
theorem cos_le_norm_inner_rotBlock {β : Type} [Fintype β] [DecidableEq β] (φ : ℝ)
    (χ : Option (Option κ) × β → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    Real.cos φ ≤ ‖star χ ⬝ᵥ ((rotBlock φ ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)‖ := by
  set N : Option (Option κ) × β → ℝ := fun q => Complex.normSq (χ q)
  have hN : ∑ q, N q = 1 := by
    have : ((∑ q, N q : ℝ) : ℂ) = star χ ⬝ᵥ χ := by
      simp only [N, dotProduct, Complex.ofReal_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    exact_mod_cast this.trans hχ
  have hre : (star χ ⬝ᵥ ((rotBlock φ ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)).re =
      ∑ k, (Real.cos φ * (N (none, k) + N (some none, k)) + ∑ a, N (some (some a), k)) := by
    rw [star_dotProduct_kronecker_one_mulVec, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : ∑ i, ∑ j, star (χ (i, k)) * rotBlock φ i j * χ (j, k) =
        (Real.cos φ : ℂ) * (star (χ (none, k)) * χ (none, k) +
          star (χ (some none, k)) * χ (some none, k)) +
        (Real.sin φ : ℂ) * (star (χ (some none, k)) * χ (none, k) -
          star (χ (none, k)) * χ (some none, k)) +
        ∑ a, star (χ (some (some a), k)) * χ (some (some a), k) := by
      simp only [Fintype.sum_option, rotBlock_none_none, rotBlock_none_one, rotBlock_none_two,
        rotBlock_one_none, rotBlock_one_one, rotBlock_one_two, rotBlock_two_none,
        rotBlock_two_one, rotBlock_two_two, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero, zero_add]
      ring1
    rw [hk]
    have hns : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have him : (star (χ (some none, k)) * χ (none, k) -
        star (χ (none, k)) * χ (some none, k)).re = 0 := by
      simp only [Complex.sub_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    simp only [Complex.add_re, Complex.re_ofReal_mul, hns, him, mul_zero, add_zero,
      Complex.re_sum, N]

  have hsplit : ∑ q, N q = ∑ k, (N (none, k) + N (some none, k) + ∑ a, N (some (some a), k)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_option, Fintype.sum_option]
    ring
  have hNn : ∀ q, 0 ≤ N q := fun q => Complex.normSq_nonneg _
  have hc : Real.cos φ ≤ 1 := Real.cos_le_one φ
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [hre]
  calc Real.cos φ =
      ∑ k, Real.cos φ * (N (none, k) + N (some none, k) + ∑ a, N (some (some a), k)) := by
        rw [← Finset.mul_sum, ← hsplit, hN, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have h0 : 0 ≤ ∑ a, N (some (some a), k) := Finset.sum_nonneg fun a _ => hNn _
        nlinarith

end Blocks

section Family

variable (κ : Type) [Fintype κ] [DecidableEq κ]

/-- **The set `𝐕_ε^{(d)}` of [AKT, Appendix C]**:
`{(1 ⊕ V₁)(R(θ) ⊕ 1)(1 ⊕ V₂) | V₁, V₂ ∈ U(d - 1), 0 ≤ θ ≤ arccos ε}`. -/
def sharpUpperSet (ε : ℝ) : Set (Matrix (Option (Option κ)) (Option (Option κ)) ℂ) :=
  {V | ∃ V₁ ∈ unitaryGroup (Option κ) ℂ, ∃ V₂ ∈ unitaryGroup (Option κ) ℂ, ∃ θ : ℝ,
    0 ≤ θ ∧ θ ≤ arccos ε ∧ V = oplusOne V₁ * rotBlock θ * oplusOne V₂}

variable {κ}

theorem mem_unitaryGroup_of_mem_sharpUpperSet {ε : ℝ} {V : Matrix _ _ ℂ}
    (hV : V ∈ sharpUpperSet κ ε) : V ∈ unitaryGroup (Option (Option κ)) ℂ := by
  obtain ⟨V₁, hV₁, V₂, hV₂, θ, -, -, rfl⟩ := hV
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (oplusOne_mem hV₁) (rotBlock_mem θ))
    (oplusOne_mem hV₂)

theorem one_mem_sharpUpperSet {ε : ℝ} : (1 : Matrix _ _ ℂ) ∈ sharpUpperSet κ ε :=
  ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, 0, le_rfl, Real.arccos_nonneg ε, by
    rw [oplusOne_one, rotBlock_zero, Matrix.one_mul, Matrix.one_mul]⟩

/-- Every element of `𝐕_ε` has `(0, 0)` entry `cos θ ≥ ε` and `|⟨1|V|0⟩|² ≤ 1 - ε²`. -/
theorem normSq_one_none_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {V : Matrix _ _ ℂ}
    (hV : V ∈ sharpUpperSet κ ε) : Complex.normSq (V (some none) none) ≤ 1 - ε ^ 2 := by
  have hU := mem_unitaryGroup_of_mem_sharpUpperSet hV
  obtain ⟨V₁, -, V₂, -, θ, hθ0, hθ, rfl⟩ := hV
  have h00 : (oplusOne V₁ * rotBlock θ * oplusOne V₂ :
      Matrix (Option (Option κ)) (Option (Option κ)) ℂ) none none = (Real.cos θ : ℂ) := by
    simp only [Matrix.mul_apply, Fintype.sum_option, oplusOne_none_none, oplusOne_none_some,
      oplusOne_some_none, rotBlock_none_none, mul_one, one_mul, mul_zero, zero_mul, add_zero,
      Finset.sum_const_zero]
  have hcos : ε ≤ Real.cos θ := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (Real.arccos_le_pi ε) hθ
    rwa [Real.cos_arccos (by linarith) hε1] at this
  set W := oplusOne V₁ * rotBlock θ * oplusOne V₂
  have hcol := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) none) none
  simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.star_apply, one_apply_eq] at hcol
  have hsum : Complex.normSq (W none none) + Complex.normSq (W (some none) none) +
      ∑ a, Complex.normSq (W (some (some a)) none) = 1 := by
    have e : ∀ q, (Complex.normSq (W q none) : ℂ) = star (W q none) * W q none := fun q => by
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
    have : ((Complex.normSq (W none none) + Complex.normSq (W (some none) none) +
        ∑ a, Complex.normSq (W (some (some a)) none) : ℝ) : ℂ) = 1 := by
      push_cast
      simp only [e]
      rw [← hcol]; ring
    exact_mod_cast this
  have h0 : 0 ≤ ∑ a, Complex.normSq (W (some (some a)) none) :=
    Finset.sum_nonneg fun a _ => Complex.normSq_nonneg _
  rw [h00, Complex.normSq_ofReal] at hsum
  nlinarith

/-- **The decomposition `eq:CU_dec`**: a unitary whose `(0, 0)` entry is a real `a ≥ 0` is
`(1 ⊕ V₁)(R(arccos a) ⊕ 1)(1 ⊕ V₂)` with unitaries `V₁`, `V₂`. -/
theorem eq_oplusOne_mul_rotBlock_mul {W : Matrix (Option (Option κ)) (Option (Option κ)) ℂ}
    (hW : W ∈ unitaryGroup _ ℂ) {a : ℝ} (ha : 0 ≤ a) (hWa : W none none = a) :
    ∃ V₁ ∈ unitaryGroup (Option κ) ℂ, ∃ V₂ ∈ unitaryGroup (Option κ) ℂ,
      W = oplusOne V₁ * rotBlock (arccos a) * oplusOne V₂ := by
  -- the first column of `W`
  have hcol := congrFun (congrFun (mem_unitaryGroup_iff'.mp hW) none) none
  simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.star_apply, one_apply_eq] at hcol
  set r : Option κ → ℂ := fun k => W (some k) none
  have hr : star r ⬝ᵥ r = ((1 - a ^ 2 : ℝ) : ℂ) := by
    have : star r ⬝ᵥ r = star (W (some none) none) * W (some none) none +
        ∑ b, star (W (some (some b)) none) * W (some (some b)) none := by
      simp [r, dotProduct, Fintype.sum_option]
    rw [this]
    have h2 : star (W none none) * W none none = (a : ℂ) ^ 2 := by
      rw [hWa, Complex.star_def, Complex.conj_ofReal]; ring
    push_cast
    linear_combination hcol - h2
  have ha1 : a ≤ 1 := by
    have h0 : 0 ≤ (star r ⬝ᵥ r).re := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      exact Finset.sum_nonneg fun k _ => by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
    rw [hr, Complex.ofReal_re] at h0
    nlinarith
  set s := √(1 - a ^ 2)
  have hs : Real.sin (arccos a) = s := Real.sin_arccos a
  have hca : Real.cos (arccos a) = a := Real.cos_arccos (by linarith) ha1
  have hs2 : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  -- a unit vector `f` with `r = s f`
  obtain ⟨f, hf, hrf⟩ : ∃ f : Option κ → ℂ, star f ⬝ᵥ f = 1 ∧ r = (s : ℂ) • f := by
    by_cases hs0 : s = 0
    · refine ⟨Pi.single none 1, by simp, ?_⟩
      have hr0 : star r ⬝ᵥ r = 0 := by
        rw [hr, ← hs2, hs0]; norm_num
      rw [dotProduct_star_self_eq_zero.mp hr0, hs0, Complex.ofReal_zero, zero_smul]
    · refine ⟨(s : ℂ)⁻¹ • r, ?_, ?_⟩
      · simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hr, star_inv₀,
          Complex.star_def, Complex.conj_ofReal]
        rw [← hs2]
        have : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
        field_simp
        push_cast; ring
      · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs0), one_smul]
  obtain ⟨V₁, hV₁, hV₁f⟩ := exists_unitary_col_eq none hf
  set T := oplusOne V₁ * rotBlock (arccos a)
  have hT : T ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ (oplusOne_mem hV₁) (rotBlock_mem _)
  have hTcol : ∀ i, T i none = W i none := by
    intro i
    rcases i with _ | k
    · simp only [T, Matrix.mul_apply, Fintype.sum_option, oplusOne_none_none,
        oplusOne_none_some, rotBlock_none_none, hca, hWa, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero]
    · have := congrFun hrf k
      simp only [r, Pi.smul_apply, smul_eq_mul] at this
      simp only [T, Matrix.mul_apply, Fintype.sum_option, oplusOne_some_none,
        oplusOne_some_some, rotBlock_one_none, rotBlock_two_none, hs, hV₁f, zero_mul,
        mul_zero, Finset.sum_const_zero, add_zero, zero_add, this]
      ring
  set M := star T * W
  have hM : M ∈ unitaryGroup _ ℂ := Submonoid.mul_mem _ (Unitary.star_mem hT) hW
  have hMcol : ∀ i, M i none = if i = none then 1 else 0 := by
    intro i
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hT) i) none
    simp only [M, Matrix.mul_apply] at h ⊢
    simp only [← hTcol]
    rw [h, Matrix.one_apply]
  obtain ⟨V₂, hV₂, hMV⟩ := exists_eq_oplusOne hM hMcol
  refine ⟨V₁, hV₁, V₂, hV₂, ?_⟩
  rw [← hMV]
  simp only [M, ← Matrix.mul_assoc, mem_unitaryGroup_iff.mp hT, Matrix.one_mul, T]

/-- `diamondError` between `(1 ⊕ V₁)(R(θ) ⊕ 1)(1 ⊕ V₂)` and `(1 ⊕ V₁)(R(θ') ⊕ 1)(1 ⊕ V₂)` is at
most `√(1 - cos²(θ' - θ))` when `cos(θ' - θ) ≥ 0`. -/
theorem diamondError_rotBlock_sandwich_le {V₁ V₂ : Matrix (Option κ) (Option κ) ℂ}
    (hV₁ : V₁ ∈ unitaryGroup _ ℂ) (hV₂ : V₂ ∈ unitaryGroup _ ℂ) {θ θ' : ℝ}
    (hc : 0 ≤ Real.cos (θ' - θ)) :
    diamondError (adConj (oplusOne V₁ * rotBlock θ * oplusOne V₂))
      (adConj (oplusOne V₁ * rotBlock θ' * oplusOne V₂)) ≤ √(1 - Real.cos (θ' - θ) ^ 2) := by
  have hmem : ∀ φ, oplusOne V₁ * rotBlock φ * oplusOne V₂ ∈ unitaryGroup (Option (Option κ)) ℂ :=
    fun φ => Submonoid.mul_mem _ (Submonoid.mul_mem _ (oplusOne_mem hV₁) (rotBlock_mem φ))
      (oplusOne_mem hV₂)
  refine diamondError_adConj_le_sqrt (mem_unitaryGroup_iff'.mp (hmem θ))
    (mem_unitaryGroup_iff'.mp (hmem θ')) hc fun β _ _ χ hχ => ?_
  rw [inner_kronecker_one_mulVec]
  have hprod : (oplusOne V₁ * rotBlock θ * oplusOne V₂)ᴴ * (oplusOne V₁ * rotBlock θ' * oplusOne V₂)
      = (oplusOne V₂)ᴴ * rotBlock (θ' - θ) * oplusOne V₂ := by
    have h1 : (oplusOne V₁)ᴴ * oplusOne V₁ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (oplusOne_mem hV₁)
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (oplusOne V₁)ᴴ, h1, Matrix.one_mul, ← Matrix.mul_assoc (rotBlock θ)ᴴ,
      conjTranspose_rotBlock_mul]
  rw [hprod, Matrix.mul_assoc, ← inner_kronecker_one_mulVec,
    show (rotBlock (θ' - θ) * oplusOne V₂) ⊗ₖ (1 : Matrix β β ℂ) =
      (rotBlock (θ' - θ) ⊗ₖ (1 : Matrix β β ℂ)) * (oplusOne V₂ ⊗ₖ (1 : Matrix β β ℂ)) by
      rw [← mul_kronecker_mul, Matrix.mul_one], ← mulVec_mulVec]
  refine cos_le_norm_inner_rotBlock _ _ ?_
  have hB : IsIsometry (oplusOne V₂) := mem_unitaryGroup_iff'.mp (oplusOne_mem hV₂)
  rw [dotProduct_isometry_mulVec (hB.kronecker isIsometry_one), hχ]

/-- **[AKT, Appendix C], the cover**: every unitary `W` has some `V ∈ 𝐕_ε` with
`diamondError(Ad_W, Ad_V) ≤ ε` (`0 ≤ ε ≤ 1`). -/
theorem exists_mem_sharpUpperSet_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {W : Matrix (Option (Option κ)) (Option (Option κ)) ℂ} (hW : W ∈ unitaryGroup _ ℂ) :
    ∃ V ∈ sharpUpperSet κ ε, diamondError (adConj W) (adConj V) ≤ ε := by
  -- remove the phase of the `(0, 0)` entry
  obtain ⟨ω, hω, a, ha, hWa⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∃ a : ℝ, 0 ≤ a ∧ W none none = ω * a := by
    by_cases h0 : W none none = 0
    · exact ⟨1, by simp, 0, le_rfl, by simp [h0]⟩
    · refine ⟨W none none / ‖W none none‖, ?_, ‖W none none‖, norm_nonneg _, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      · rw [div_mul_cancel₀]; exact_mod_cast norm_ne_zero_iff.mpr h0
  have hωω : star ω * ω = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hω]
    simp
  set W' := star ω • W
  have hW' : W' ∈ unitaryGroup (Option (Option κ)) ℂ := by
    rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.mp hW,
      star_star, hωω, one_smul]
  have hW'a : W' none none = a := by
    simp only [W', Matrix.smul_apply, smul_eq_mul, hWa, ← mul_assoc, hωω, one_mul]
  have hWW' : W = ω • W' := by
    simp only [W', smul_smul]; rw [mul_comm, hωω, one_smul]
  obtain ⟨V₁, hV₁, V₂, hV₂, hdec⟩ := eq_oplusOne_mul_rotBlock_mul hW' ha hW'a
  set θ := arccos a
  set θ' := min θ (arccos ε)
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg a
  have hθπ : θ ≤ π / 2 := Real.arccos_le_pi_div_two.mpr ha
  have hθ'0 : 0 ≤ θ' := le_min hθ0 (Real.arccos_nonneg ε)
  have hθ'θ : θ' ≤ θ := min_le_left _ _
  refine ⟨oplusOne V₁ * rotBlock θ' * oplusOne V₂,
    ⟨V₁, hV₁, V₂, hV₂, θ', hθ'0, min_le_right _ _, rfl⟩, ?_⟩
  rw [hWW', adConj_smul_of_norm_eq_one hω, hdec]
  have hc : 0 ≤ Real.cos (θ' - θ) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  refine (diamondError_rotBlock_sandwich_le hV₁ hV₂ hc).trans ?_
  have hsq : 1 - Real.cos (θ' - θ) ^ 2 = Real.sin (θ - θ') ^ 2 := by
    rw [← neg_sub θ θ', Real.cos_neg]; linarith [Real.sin_sq_add_cos_sq (θ - θ')]
  rw [hsq, Real.sqrt_sq_eq_abs]
  have hs0 : 0 ≤ Real.sin (θ - θ') :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hs0]
  rcases le_total θ (arccos ε) with h | h
  · rw [show θ' = θ from min_eq_left h, sub_self, Real.sin_zero]; exact hε0
  · rw [show θ' = arccos ε from min_eq_right h]
    calc Real.sin (θ - arccos ε) ≤ Real.sin (π / 2 - arccos ε) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.arccos_nonneg ε])
            (by linarith [Real.arccos_nonneg ε]) (by linarith)
      _ = ε := by rw [Real.sin_pi_div_two_sub, Real.cos_arccos (by linarith) hε1]

end Family

section InputTest

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A projector test with an arbitrary pure input** (generalizing the Choi-state test
`one_sub_le_diamondError_mixture`): for a unit `χ` on `ι × β`,
`1 - ∑ₓ pₓ |⟨(U ⊗ 1)χ, (Vₓ ⊗ 1)χ⟩|² ≤ diamondError(Ad_U, ∑ₓ pₓ Ad_{Vₓ})`. -/
theorem one_sub_le_diamondError_mixture_of_input {X β : Type} [Fintype X] [Fintype β]
    [DecidableEq β] {U : Matrix ι ι ℂ} (hU : IsIsometry U) {V : X → Matrix ι ι ℂ}
    (hV : ∀ x, IsIsometry (V x)) (p : X → ℝ) (hp1 : ∑ x, p x = 1) (χ : ι × β → ℂ)
    (hχ : star χ ⬝ᵥ χ = 1) :
    1 - ∑ x, p x * ‖star ((U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ) ⬝ᵥ
        ((V x ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ)‖ ^ 2 ≤
      diamondError (adConj U) (∑ x, (p x : ℂ) • adConj (V x)) := by
  set a := (U ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ
  set b : X → ι × β → ℂ := fun x => (V x ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ χ
  have ha : star a ⬝ᵥ a = 1 := by
    rw [dotProduct_isometry_mulVec (hU.kronecker isIsometry_one), hχ]
  have hb : ∀ x, star (b x) ⬝ᵥ b x = 1 := fun x => by
    simp only [b]; rw [dotProduct_isometry_mulVec ((hV x).kronecker isIsometry_one), hχ]
  have hX : traceNorm (vecMulVec χ (star χ)) ≤ 1 := by
    rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star χ), trace_vecMulVec,
      dotProduct_comm, hχ, Complex.one_re]
  set Y := amplify (adConj U - ∑ x, (p x : ℂ) • adConj (V x)) β (vecMulVec χ (star χ))
  have h1 := traceNorm_amplify_le_diamondNorm (adConj U - ∑ x, (p x : ℂ) • adConj (V x)) _ hX
  have hY : Y = vecMulVec a (star a) - ∑ x, (p x : ℂ) • vecMulVec (b x) (star (b x)) := by
    simp only [Y, amplify_sub, amplify_sum_smul, amplify_adConj_vecMulVec, a, b]
  obtain ⟨P, hPdef⟩ : ∃ P, P = vecMulVec a (star a) := ⟨_, rfl⟩
  have hP : P.IsHermitian := hPdef ▸ isHermitian_vecMulVec_star a
  have hPP : P * P = P := by
    rw [hPdef, vecMulVec_mul_vecMulVec_star, ha, one_smul]
  have hcomm : ∀ u v : ι × β → ℂ, star v ⬝ᵥ u = star (star u ⬝ᵥ v) := fun u v => by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have htrP : ∀ u : ι × β → ℂ, (vecMulVec u (star u)).trace = star u ⬝ᵥ u := fun u => by
    rw [trace_vecMulVec, dotProduct_comm]
  have htr : Y.trace = 0 := by
    rw [hY, trace_sub, trace_sum]
    simp only [trace_smul, htrP, ha, hb, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one, sub_self]
  have hPY : (P * Y).trace = ((1 - ∑ x, p x * ‖star a ⬝ᵥ b x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hY, ← hPdef, Matrix.mul_sub, Matrix.mul_sum, trace_sub, hPP, trace_sum, hPdef]
    simp only [Matrix.mul_smul, vecMulVec_mul_vecMulVec_star, trace_smul, trace_vecMulVec,
      smul_eq_mul]
    have haa : a ⬝ᵥ star a = 1 := by rw [dotProduct_comm]; exact ha
    have hterm : ∀ x, (p x : ℂ) * (star a ⬝ᵥ b x * a ⬝ᵥ star (b x)) =
        ((p x * ‖star a ⬝ᵥ b x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [dotProduct_comm a (star (b x)), hcomm a (b x), Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    simp only [haa, hterm]
    push_cast; ring
  have h2 := re_trace_projection_mul_le_half_traceNorm hP hPP htr
  rw [hPY, Complex.ofReal_re] at h2
  unfold diamondError
  linarith

end InputTest

section Lower

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **[AKT, Appendix C], `ineq:AL_convex`**: for the target `R(π/2) ⊕ 1` (mapping `|0⟩` to
`|1⟩`), every finite mixture of elements of `𝐕_ε` has `diamondError ≥ ε²`. -/
theorem sq_le_diamondError_sharpUpper {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {X : Type}
    [Fintype X] {V : X → Matrix (Option (Option κ)) (Option (Option κ)) ℂ}
    (hV : ∀ x, V x ∈ sharpUpperSet κ ε) (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    ε ^ 2 ≤ diamondError (adConj (rotBlock (π / 2))) (∑ x, (p x : ℂ) • adConj (V x)) := by
  set χ : Option (Option κ) × Unit → ℂ := fun q => if q.1 = none then 1 else 0
  have hχ : star χ ⬝ᵥ χ = 1 := by
    simp [χ, dotProduct, Fintype.sum_prod_type]
  have hVi : ∀ x, IsIsometry (V x) := fun x =>
    mem_unitaryGroup_iff'.mp (mem_unitaryGroup_of_mem_sharpUpperSet (hV x))
  have hT : IsIsometry (rotBlock (π / 2) : Matrix (Option (Option κ)) _ ℂ) :=
    mem_unitaryGroup_iff'.mp (rotBlock_mem _)
  have h := one_sub_le_diamondError_mixture_of_input hT hVi p hp1 χ hχ
  have hval : ∀ x, ‖star ((rotBlock (π / 2) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ χ) ⬝ᵥ
      ((V x ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ χ)‖ ^ 2 = Complex.normSq (V x (some none) none) := by
    intro x
    rw [inner_kronecker_one_mulVec, star_dotProduct_kronecker_one_mulVec]
    simp only [χ, Fintype.sum_unique, Fintype.sum_option, Matrix.mul_apply,
      Matrix.conjTranspose_apply, rotBlock_none_none, rotBlock_one_none, rotBlock_two_none,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [Complex.normSq_eq_norm_sq]
  simp only [hval] at h
  have hle : ∑ x, p x * Complex.normSq (V x (some none) none) ≤ 1 - ε ^ 2 := by
    calc ∑ x, p x * Complex.normSq (V x (some none) none) ≤ ∑ x, p x * (1 - ε ^ 2) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (normSq_one_none_le hε0 hε1 (hV x)) (hp0 x)
      _ = 1 - ε ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  linarith

section Finite

open scoped Matrix.Norms.L2Operator

/-- **[AKT, Appendix C], sharpness of the upper bound with a finite set.** For every `η > 0`
there is a finite nonempty `F ⊆ 𝐕_ε` with cover radius `≤ ε + η` and worst optimal mixture error
`≥ ε²`. With `worstMixtureError_bounds` (`≤ coverRadius²`) the bound `ε²` of `ineq:worstbound`
is attained up to `η`. -/
theorem exists_finite_sharpUpper {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset (Matrix (Option (Option κ)) (Option (Option κ)) ℂ),
      F.Nonempty ∧ (∀ V ∈ F, V ∈ sharpUpperSet κ ε) ∧
      coverRadius (fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) ≤
        ε + η ∧
      ε ^ 2 ≤ worstMixtureError
        (fun V : F => (V : Matrix (Option (Option κ)) (Option (Option κ)) ℂ)) := by
  obtain ⟨F, hFA, -, hnet⟩ := exists_finset_net_of_subset_closedBall
    (E := Matrix (Option (Option κ)) (Option (Option κ)) ℂ) (A := sharpUpperSet κ ε)
    (fun x hx => (CStarRing.norm_of_mem_unitary (mem_unitaryGroup_of_mem_sharpUpperSet hx)).le)
    hη
  have hne : F.Nonempty := by
    obtain ⟨y, hy, -⟩ := hnet 1 one_mem_sharpUpperSet
    exact ⟨y, hy⟩
  have : Nonempty F := hne.coe_sort
  set V : F → Matrix (Option (Option κ)) (Option (Option κ)) ℂ := fun v => v
  have hVu : ∀ v, V v ∈ unitaryGroup (Option (Option κ)) ℂ := fun v =>
    mem_unitaryGroup_of_mem_sharpUpperSet (hFA v v.2)
  have hVi : ∀ v, IsIsometry (V v) := fun v => mem_unitaryGroup_iff'.mp (hVu v)
  have hd : 2 ≤ Fintype.card (Option (Option κ)) := by
    rw [Fintype.card_option, Fintype.card_option]; omega
  have hcov : coverRadius V ≤ ε + η := by
    refine ciSup_le fun W => ?_
    obtain ⟨V₀, hV₀, hWV₀⟩ := exists_mem_sharpUpperSet_le hε0 hε1 W.2
    obtain ⟨y, hy, hyV₀⟩ := hnet V₀ hV₀
    have h1 : diamondError (adConj V₀) (adConj y) ≤ η := by
      refine (diamondError_adConj_le (mem_unitaryGroup_iff'.mp
        (mem_unitaryGroup_of_mem_sharpUpperSet hV₀)) (hVi ⟨y, hy⟩)).trans ?_
      rw [opNorm_eq_l2_opNorm]; exact hyV₀
    have h2 := diamondError_triangle (adConj (W : Matrix _ _ ℂ)) (adConj V₀) (adConj y)
    exact (deterministicError_le _ V ⟨y, hy⟩).trans (by simp only [V]; linarith)
  refine ⟨F, hne, hFA, hcov, ?_⟩
  have hbdd : BddAbove (Set.range fun W : unitaryGroup (Option (Option κ)) ℂ =>
      mixtureError (W : Matrix _ _ ℂ) V) :=
    ⟨coverRadius V ^ 2, by
      rintro _ ⟨W, rfl⟩
      exact (mixtureError_bounds hd W.2 hVu).2⟩
  refine le_ciSup_of_le hbdd ⟨rotBlock (π / 2), rotBlock_mem _⟩ ?_
  exact le_mixtureError fun p hp =>
    sq_le_diamondError_sharpUpper hε0 hε1 (V := V) (fun v : F => hFA v v.2) p hp.1 hp.2

end Finite

end Lower

end NLQC.Core
