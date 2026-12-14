module

public import NLQC.Math.PsdFunctions
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Support reflections and flagged Gram dilations
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder MatrixOrder

section SupportReflection

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}

theorem supp_mul_supp : supp T * supp T = supp T := by
  rw [supp, cfc_mul_cfc]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> norm_num

theorem commute_supp_self : Commute (supp T) T :=
  Commute.cfc_real (Commute.refl T) _

theorem mul_supp_self (hT : T.PosSemidef) : T * supp T = T := by
  rw [← commute_supp_self.eq, supp_mul_self hT]

theorem supp_eq_pinv_mul (hT : T.PosSemidef) : supp T = pinv T * T := by
  rw [← mul_pinv hT]
  exact (Commute.cfc_real (Commute.refl T) _).eq.symm

/-- The kernel of `T` is annihilated by its support projector. -/
theorem supp_mul_eq_zero_of_mul_eq_zero (hT : T.PosSemidef) {m : Type*} {Z : Matrix n m ℂ}
    (h : T * Z = 0) : supp T * Z = 0 := by
  rw [supp_eq_pinv_mul hT, Matrix.mul_assoc, h, Matrix.mul_zero]

/-- The support reflection `R_T = 2Π_T - 1`. -/
noncomputable def suppReflection (T : Matrix n n ℂ) : Matrix n n ℂ := (2 : ℂ) • supp T - 1

theorem suppReflection_isHermitian : (suppReflection T).IsHermitian := by
  unfold suppReflection IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, supp_isHermitian.eq, conjTranspose_one]
  norm_num

theorem suppReflection_mul_self : suppReflection T * suppReflection T = 1 := by
  unfold suppReflection
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, supp_mul_supp]
  module

theorem conjTranspose_suppReflection_mul_self :
    (suppReflection T)ᴴ * suppReflection T = 1 := by
  rw [suppReflection_isHermitian.eq, suppReflection_mul_self]

theorem suppReflection_mem_unitaryGroup : suppReflection T ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_suppReflection_mul_self]

omit [DecidableEq n] in
/-- **Exact reflection transfer** ([Anshu–Nguyen, Fact 2.1]): a matrix fixing `X + Y` and
negating `X - Y` maps `X` to `Y`. -/
theorem mul_eq_of_mul_add_of_mul_sub {m : Type*} {R : Matrix n n ℂ} {X Y : Matrix n m ℂ}
    (hp : R * (X + Y) = X + Y) (hm : R * (X - Y) = -(X - Y)) : R * X = Y := by
  have h2 : (2 : ℂ) • (R * X) = (2 : ℂ) • Y := by
    have : (2 : ℂ) • (R * X) = R * (X + Y) + R * (X - Y) := by
      rw [Matrix.mul_add, Matrix.mul_sub]; module
    rw [this, hp, hm]; module
  exact smul_right_injective _ two_ne_zero h2

/-- **Support-reflection transfer**: if `T (X - Y) = 0`, then for every `c`,
`R_T X - Y = (1 - Π_T)(c T - 1)(X + Y)`. -/
theorem suppReflection_mul_sub_eq (hT : T.PosSemidef) {m : Type*} {X Y : Matrix n m ℂ}
    (h : T * (X - Y) = 0) (c : ℂ) :
    suppReflection T * X - Y = (1 - supp T) * ((c • T - 1) * (X + Y)) := by
  have hk : supp T * X = supp T * Y := by
    have := supp_mul_eq_zero_of_mul_eq_zero hT h
    rwa [Matrix.mul_sub, sub_eq_zero] at this
  have hz : (1 - supp T) * T = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, supp_mul_self hT, sub_self]
  rw [← Matrix.mul_assoc, Matrix.mul_sub (1 - supp T), Matrix.mul_smul, hz, smul_zero, zero_sub,
    Matrix.mul_one, Matrix.neg_mul]
  simp only [suppReflection, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
    hk]
  module

omit [DecidableEq n] in
/-- Compressing by `1 - P` for an orthogonal projector `P` does not increase the
Hilbert–Schmidt norm. -/
theorem re_trace_one_sub_mul_le {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    {m : Type*} [Fintype m] [DecidableEq n] (Z : Matrix n m ℂ) :
    (trace (((1 - P) * Z)ᴴ * ((1 - P) * Z))).re ≤ (trace (Zᴴ * Z)).re := by
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  have e : ((1 - P) * Z)ᴴ * ((1 - P) * Z) = Zᴴ * Z - (P * Z)ᴴ * (P * Z) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (1 - P), hQ, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP.eq, hPP, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub]
  rw [e, trace_sub, Complex.sub_re]
  have h0 : 0 ≤ (trace ((P * Z)ᴴ * (P * Z))).re :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (P * Z)).trace_nonneg).1
  linarith

/-- **Support-reflection transfer, norm form**: if `T (X - Y) = 0`, then
`‖R_T X - Y‖₂ ≤ ‖(c T - 1)(X + Y)‖₂` for every `c`. -/
theorem re_trace_suppReflection_transfer_le (hT : T.PosSemidef) {m : Type*} [Fintype m]
    {X Y : Matrix n m ℂ} (h : T * (X - Y) = 0) (c : ℂ) :
    (trace ((suppReflection T * X - Y)ᴴ * (suppReflection T * X - Y))).re ≤
      (trace (((c • T - 1) * (X + Y))ᴴ * ((c • T - 1) * (X + Y)))).re := by
  rw [suppReflection_mul_sub_eq hT h c]
  exact re_trace_one_sub_mul_le supp_isHermitian supp_mul_supp _

end SupportReflection

section CauchySchwarz

variable {k m : Type*} [Fintype k] [Fintype m]

/-- Hilbert–Schmidt Cauchy–Schwarz for rectangular matrices:
`|Tr(A†B)|² ≤ Re Tr(A†A) · Re Tr(B†B)`. -/
theorem norm_trace_conjTranspose_mul_sq_le_re (A B : Matrix k m ℂ) :
    ‖trace (Aᴴ * B)‖ ^ 2 ≤ (trace (Aᴴ * A)).re * (trace (Bᴴ * B)).re := by
  classical
  set u : EuclideanSpace ℂ (k × m) := WithLp.toLp 2 fun p => A p.1 p.2
  set v : EuclideanSpace ℂ (k × m) := WithLp.toLp 2 fun p => B p.1 p.2
  have hinner : ∀ C D : Matrix k m ℂ, trace (Cᴴ * D) = ∑ p : k × m, star (C p.1 p.2) * D p.1 p.2 :=
    fun C D => by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
  have huv : inner ℂ u v = trace (Aᴴ * B) := by
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, u, v]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hnorm : ∀ C : Matrix k m ℂ,
      ‖(WithLp.toLp 2 fun p : k × m => C p.1 p.2 : EuclideanSpace ℂ (k × m))‖ ^ 2 =
        (trace (Cᴴ * C)).re := fun C => by
    rw [EuclideanSpace.norm_sq_eq, hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have h := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [huv] at h
  calc ‖trace (Aᴴ * B)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by gcongr
    _ = (trace (Aᴴ * A)).re * (trace (Bᴴ * B)).re := by rw [mul_pow, hnorm, hnorm]

/-- **Cauchy–Schwarz against a block decomposition**: if `K = ∑ᵢ Pᵢ K Qᵢ` for orthogonal
projectors `Pᵢ`, `Qᵢ`, then `|Tr(K†Z)|² ≤ Re Tr(K†K) · ∑ᵢ ‖Pᵢ Z Qᵢ‖₂²` for every `Z`. -/
theorem norm_trace_sq_le_of_eq_sum {ι : Type*} [Fintype ι] {P : ι → Matrix k k ℂ}
    {Q : ι → Matrix m m ℂ} (hP : ∀ i, (P i).IsHermitian) (hPP : ∀ i, P i * P i = P i)
    (hQ : ∀ i, (Q i).IsHermitian) (hQQ : ∀ i, Q i * Q i = Q i) {K : Matrix k m ℂ}
    (hK : ∑ i, P i * K * Q i = K) (Z : Matrix k m ℂ) :
    ‖trace (Kᴴ * Z)‖ ^ 2 ≤
      (trace (Kᴴ * K)).re * ∑ i, (trace ((P i * Z * Q i)ᴴ * (P i * Z * Q i))).re := by
  classical
  -- `Tr((Pᵢ K Qᵢ)† (Pᵢ W Qᵢ)) = Tr((Pᵢ K Qᵢ)† W)` for every `W`
  have hblock : ∀ (W : Matrix k m ℂ) (i : ι),
      trace ((P i * K * Q i)ᴴ * (P i * W * Q i)) = trace ((P i * K * Q i)ᴴ * W) := by
    intro W i
    simp only [conjTranspose_mul, (hP i).eq, (hQ i).eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P i) (P i), hPP, trace_mul_comm (Q i), trace_mul_comm (Q i)]
    simp only [Matrix.mul_assoc, hQQ]
  have hsum : ∀ W : Matrix k m ℂ,
      ∑ i, trace ((P i * K * Q i)ᴴ * (P i * W * Q i)) = trace (Kᴴ * W) := by
    intro W
    simp only [hblock]
    rw [← trace_sum, ← Matrix.sum_mul, ← conjTranspose_sum, hK]
  -- stack the blocks
  have hstack : ∀ (F G : ι → Matrix k m ℂ),
      trace ((of fun (p : ι × k) c => F p.1 p.2 c)ᴴ * of fun (p : ι × k) c => G p.1 p.2 c) =
        ∑ i, trace ((F i)ᴴ * G i) := by
    intro F G
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hAB := norm_trace_conjTranspose_mul_sq_le_re
    (of fun (p : ι × k) c => (P p.1 * K * Q p.1) p.2 c)
    (of fun (p : ι × k) c => (P p.1 * Z * Q p.1) p.2 c)
  have h1 := hstack (fun i => P i * K * Q i) (fun i => P i * Z * Q i)
  have h2 := hstack (fun i => P i * K * Q i) (fun i => P i * K * Q i)
  have h3 := hstack (fun i => P i * Z * Q i) (fun i => P i * Z * Q i)
  beta_reduce at h1 h2 h3
  rw [h1, h2, h3, hsum Z, hsum K, Complex.re_sum] at hAB
  simpa only [Complex.re_sum] using hAB

end CauchySchwarz

section RowBlocks

variable {m₁ m₂ l : Type*}

theorem fromRows_add_fromRows (A₁ B₁ : Matrix m₁ l ℂ) (A₂ B₂ : Matrix m₂ l ℂ) :
    fromRows A₁ A₂ + fromRows B₁ B₂ = fromRows (A₁ + B₁) (A₂ + B₂) := by
  ext (_ | _) _ <;> simp

theorem fromRows_sub_fromRows (A₁ B₁ : Matrix m₁ l ℂ) (A₂ B₂ : Matrix m₂ l ℂ) :
    fromRows A₁ A₂ - fromRows B₁ B₂ = fromRows (A₁ - B₁) (A₂ - B₂) := by
  ext (_ | _) _ <;> simp

theorem smul_fromRows (c : ℂ) (A₁ : Matrix m₁ l ℂ) (A₂ : Matrix m₂ l ℂ) :
    c • fromRows A₁ A₂ = fromRows (c • A₁) (c • A₂) := by
  ext (_ | _) _ <;> simp

theorem sum_fromRows {ι : Type*} (s : Finset ι) (A₁ : ι → Matrix m₁ l ℂ)
    (A₂ : ι → Matrix m₂ l ℂ) :
    ∑ i ∈ s, fromRows (A₁ i) (A₂ i) = fromRows (∑ i ∈ s, A₁ i) (∑ i ∈ s, A₂ i) := by
  ext (_ | _) _ <;> simp [Matrix.sum_apply]

end RowBlocks

section FlaggedDilation

variable {n g : Type*} [Fintype n] [DecidableEq n] [Fintype g] [DecidableEq g]

/-- The flagged frame `B = [e; √μ 𝟙]`: columns `β_x = e_x ⊕ √μ |x⟩`. -/
noncomputable def flaggedFrame (e : Matrix n g ℂ) (μ : ℝ) : Matrix (n ⊕ g) g ℂ :=
  fromRows e (((√μ : ℝ) : ℂ) • (1 : Matrix g g ℂ))

/-- The flagged Gram operator `S_f = B B† = ∑ₓ |βₓ⟩⟨βₓ|`. -/
noncomputable def flaggedGram (e : Matrix n g ℂ) (μ : ℝ) : Matrix (n ⊕ g) (n ⊕ g) ℂ :=
  flaggedFrame e μ * (flaggedFrame e μ)ᴴ

/-- The embedding `J = [𝟙; 0]` of the data space into the flagged space. -/
def flaggedEmbed (n g : Type*) [DecidableEq n] : Matrix (n ⊕ g) n ℂ := fromRows 1 0

/-- The target `K = [0; e†/√μ]` (`d/√N · L` in the port-based application). -/
noncomputable def flaggedTarget (e : Matrix n g ℂ) (μ : ℝ) : Matrix (n ⊕ g) n ℂ :=
  fromRows 0 ((((√μ)⁻¹ : ℝ) : ℂ) • eᴴ)

variable (e : Matrix n g ℂ) (μ : ℝ)

omit [Fintype n] [DecidableEq n] in
theorem posSemidef_flaggedGram : (flaggedGram e μ).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

omit [Fintype n] [DecidableEq n] [Fintype g] in
theorem conjTranspose_flaggedFrame :
    (flaggedFrame e μ)ᴴ = fromCols eᴴ (((√μ : ℝ) : ℂ) • (1 : Matrix g g ℂ)) := by
  rw [flaggedFrame, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_smul,
    conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq g] in
theorem conjTranspose_flaggedEmbed_mul_self :
    (flaggedEmbed n g)ᴴ * flaggedEmbed n g = 1 := by
  rw [flaggedEmbed, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  simp

theorem conjTranspose_flaggedFrame_mul_flaggedEmbed :
    (flaggedFrame e μ)ᴴ * flaggedEmbed n g = eᴴ := by
  rw [conjTranspose_flaggedFrame, flaggedEmbed, fromCols_mul_fromRows]
  simp

omit [DecidableEq n] in
theorem conjTranspose_flaggedFrame_mul_flaggedTarget (hμ : 0 < μ) :
    (flaggedFrame e μ)ᴴ * flaggedTarget e μ = eᴴ := by
  have h : ((√μ : ℝ) : ℂ) * (((√μ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hμ).ne', Complex.ofReal_one]
  rw [conjTranspose_flaggedFrame, flaggedTarget, fromCols_mul_fromRows, Matrix.mul_zero,
    zero_add, Matrix.smul_mul, Matrix.one_mul, smul_smul, h, one_smul]

/-- **The difference is in the kernel**: `S_f (J - K) = 0` (`[AN, Claim 2.3]`, first line). -/
theorem flaggedGram_mul_sub (hμ : 0 < μ) :
    flaggedGram e μ * (flaggedEmbed n g - flaggedTarget e μ) = 0 := by
  rw [flaggedGram, Matrix.mul_assoc, Matrix.mul_sub,
    conjTranspose_flaggedFrame_mul_flaggedEmbed,
    conjTranspose_flaggedFrame_mul_flaggedTarget e μ hμ, sub_self, Matrix.mul_zero]

/-- **The sum is almost in the range**: `((2μ)⁻¹ S_f - 1)(J + K) = J (e e†/μ - 1)`
(`[AN, Claim 2.3]`, second line, before taking norms). -/
theorem flaggedGram_mul_add (hμ : 0 < μ) :
    ((((2 * μ)⁻¹ : ℝ) : ℂ) • flaggedGram e μ - 1) * (flaggedEmbed n g + flaggedTarget e μ) =
      flaggedEmbed n g * ((((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ)) - 1) := by
  have hs : (0 : ℝ) < √μ := Real.sqrt_pos.mpr hμ
  have hsq : (√μ) * (√μ) = μ := Real.mul_self_sqrt hμ.le
  have hB : flaggedGram e μ * (flaggedEmbed n g + flaggedTarget e μ) =
      flaggedFrame e μ * ((2 : ℂ) • eᴴ) := by
    rw [flaggedGram, Matrix.mul_assoc, Matrix.mul_add,
      conjTranspose_flaggedFrame_mul_flaggedEmbed,
      conjTranspose_flaggedFrame_mul_flaggedTarget e μ hμ, two_smul]
  rw [Matrix.sub_mul, Matrix.smul_mul, hB, Matrix.one_mul, flaggedFrame, fromRows_mul,
    flaggedEmbed, flaggedTarget, fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
    fromRows_add_fromRows, smul_fromRows, fromRows_sub_fromRows]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, zero_add]
  have h1 : (((2 * μ)⁻¹ : ℝ) : ℂ) * 2 = ((μ⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have h2 : (((2 * μ)⁻¹ : ℝ) : ℂ) * (2 * ((√μ : ℝ) : ℂ)) = (((√μ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
    nlinarith [hsq]
  rw [h1, h2, sub_self, add_zero]

omit [DecidableEq n] [DecidableEq g] in
/-- `K† K = e e†/μ`: the target is normalized when `Tr e e† = μ |n|`. -/
theorem conjTranspose_flaggedTarget_mul_self (hμ : 0 < μ) :
    (flaggedTarget e μ)ᴴ * flaggedTarget e μ = (((μ⁻¹ : ℝ) : ℂ)) • (e * eᴴ) := by
  rw [flaggedTarget, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, conjTranspose_smul, conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  simp only [conjTranspose_zero, Matrix.zero_mul, zero_add]
  congr 2
  rw [← mul_inv, Real.mul_self_sqrt hμ.le]

omit [DecidableEq g] in
/-- `J† K = 0`: the data embedding and the flagged target are orthogonal ([AN, after
Eq. (`ideal`)]: `Ψ ⊥ Ω`). -/
theorem conjTranspose_flaggedEmbed_mul_flaggedTarget :
    (flaggedEmbed n g)ᴴ * flaggedTarget e μ = 0 := by
  rw [flaggedEmbed, flaggedTarget, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  simp

/-- The isometry `Z = R_{S_f} J` of the protocol: reflect, starting from the data space. -/
noncomputable def flaggedIsometry (e : Matrix n g ℂ) (μ : ℝ) : Matrix (n ⊕ g) n ℂ :=
  suppReflection (flaggedGram e μ) * flaggedEmbed n g

theorem conjTranspose_flaggedIsometry_mul_self :
    (flaggedIsometry e μ)ᴴ * flaggedIsometry e μ = 1 := by
  rw [flaggedIsometry, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (flaggedEmbed n g),
    conjTranspose_suppReflection_mul_self, Matrix.one_mul, conjTranspose_flaggedEmbed_mul_self]

/-- **The coherent error identity** ([AN, proof of Lemma 3]):
`R_{S_f} J - K = (1 - Π_{S_f}) J (e e†/μ - 1)`. -/
theorem flaggedIsometry_sub_flaggedTarget (hμ : 0 < μ) :
    flaggedIsometry e μ - flaggedTarget e μ =
      (1 - supp (flaggedGram e μ)) *
        (flaggedEmbed n g * ((((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ)) - 1)) := by
  rw [flaggedIsometry, suppReflection_mul_sub_eq (posSemidef_flaggedGram e μ)
    (flaggedGram_mul_sub e μ hμ) ((((2 * μ)⁻¹ : ℝ) : ℂ)), flaggedGram_mul_add e μ hμ]

/-- **The coherent error bound** ([AN, Eq. (`idealcoherent`)]): for every `V`,
`‖(R_{S_f} J - K) V‖₂² ≤ ‖(e e†/μ - 1) V‖₂²`. -/
theorem re_trace_flagged_error_le (hμ : 0 < μ) {m : Type*} [Fintype m] (V : Matrix n m ℂ) :
    (trace (((flaggedIsometry e μ - flaggedTarget e μ) * V)ᴴ *
        ((flaggedIsometry e μ - flaggedTarget e μ) * V))).re ≤
      (trace ((((((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ)) - 1) * V)ᴴ *
        (((((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ)) - 1) * V))).re := by
  rw [flaggedIsometry_sub_flaggedTarget e μ hμ, Matrix.mul_assoc, Matrix.mul_assoc]
  refine (re_trace_one_sub_mul_le supp_isHermitian supp_mul_supp _).trans (le_of_eq ?_)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (flaggedEmbed n g)ᴴ,
    conjTranspose_flaggedEmbed_mul_self, Matrix.one_mul]

end FlaggedDilation

section FlaggedReadout

variable {n g : Type*} [Fintype n] [DecidableEq n] [Fintype g] [DecidableEq g]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype n] [DecidableEq n] [Fintype g] in
/-- For orthogonal projectors `P`, `Q`: `Tr(Z† P Z Q) = ‖P Z Q‖₂²`. -/
theorem trace_conjTranspose_mul_proj_mul_proj {k : Type*} [Fintype k] {P : Matrix k k ℂ}
    {Q : Matrix n n ℂ} [Fintype n] (hP : P.IsHermitian) (hPP : P * P = P)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (Z : Matrix k n ℂ) :
    trace (Zᴴ * P * Z * Q) = trace ((P * Z * Q)ᴴ * (P * Z * Q)) := by
  simp only [conjTranspose_mul, hP.eq, hQ.eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P P, hPP, trace_mul_comm Q]
  simp only [Matrix.mul_assoc, hQQ]

omit [Fintype n] [DecidableEq n] [Fintype g] in
theorem re_trace_conjTranspose_mul_proj_mul_proj_nonneg {k : Type*} [Fintype k]
    {P : Matrix k k ℂ} {Q : Matrix n n ℂ} [Fintype n] (hP : P.IsHermitian) (hPP : P * P = P)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (Z : Matrix k n ℂ) :
    0 ≤ (trace (Zᴴ * P * Z * Q)).re := by
  rw [trace_conjTranspose_mul_proj_mul_proj hP hPP hQ hQQ]
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- The indicator `Dᵢ = ∑_{lab x = i} |x⟩⟨x|` of the flags labelled `i`. -/
def flaggedLabelDiag (lab : g → ι) (i : ι) : Matrix g g ℂ :=
  diagonal fun x => if lab x = i then 1 else 0

/-- The flag sector `Pᵢ = 0 ⊕ Dᵢ` of label `i`. -/
def flaggedSector (n : Type*) (lab : g → ι) (i : ι) : Matrix (n ⊕ g) (n ⊕ g) ℂ :=
  fromBlocks 0 0 0 (flaggedLabelDiag lab i)

/-- **The completed flag readout** `P'ᵢ = Pᵢ + [i = i₀](𝟙 ⊕ 0)`: a flag labelled `i` was read,
or no flag was read and `i` is the default label `i₀`. -/
def flaggedReadout (n : Type*) [DecidableEq n] (lab : g → ι) (i₀ i : ι) :
    Matrix (n ⊕ g) (n ⊕ g) ℂ :=
  fromBlocks (if i = i₀ then 1 else 0) 0 0 (flaggedLabelDiag lab i)

omit [Fintype g] [Fintype ι] in
theorem flaggedLabelDiag_isHermitian (lab : g → ι) (i : ι) :
    (flaggedLabelDiag lab i).IsHermitian := by
  unfold flaggedLabelDiag IsHermitian
  rw [diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : lab x = i <;> simp [h]

omit [Fintype ι] in
theorem flaggedLabelDiag_mul_self (lab : g → ι) (i : ι) :
    flaggedLabelDiag lab i * flaggedLabelDiag lab i = flaggedLabelDiag lab i := by
  unfold flaggedLabelDiag
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

omit [Fintype g] in
theorem sum_flaggedLabelDiag (lab : g → ι) : ∑ i, flaggedLabelDiag lab i = 1 := by
  ext x y
  simp [flaggedLabelDiag, Matrix.sum_apply, diagonal_apply, Matrix.one_apply]

omit [Fintype n] [DecidableEq n] [Fintype g] [Fintype ι] in
theorem flaggedSector_isHermitian (lab : g → ι) (i : ι) :
    (flaggedSector n lab i).IsHermitian := by
  unfold flaggedSector IsHermitian
  rw [fromBlocks_conjTranspose, (flaggedLabelDiag_isHermitian lab i).eq]
  simp

omit [DecidableEq n] [Fintype ι] in
theorem flaggedSector_mul_self (lab : g → ι) (i : ι) :
    flaggedSector n lab i * flaggedSector n lab i = flaggedSector n lab i := by
  unfold flaggedSector
  rw [fromBlocks_multiply, flaggedLabelDiag_mul_self]
  simp

omit [Fintype n] [Fintype g] [Fintype ι] in
theorem flaggedReadout_isHermitian (lab : g → ι) (i₀ i : ι) :
    (flaggedReadout n lab i₀ i).IsHermitian := by
  unfold flaggedReadout IsHermitian
  rw [fromBlocks_conjTranspose, (flaggedLabelDiag_isHermitian lab i).eq]
  split_ifs <;> simp

omit [Fintype ι] in
theorem flaggedReadout_mul_self (lab : g → ι) (i₀ i : ι) :
    flaggedReadout n lab i₀ i * flaggedReadout n lab i₀ i = flaggedReadout n lab i₀ i := by
  unfold flaggedReadout
  rw [fromBlocks_multiply, flaggedLabelDiag_mul_self]
  split_ifs <;> simp

omit [Fintype n] [Fintype g] in
theorem sum_flaggedReadout (lab : g → ι) (i₀ : ι) : ∑ i, flaggedReadout n lab i₀ i = 1 := by
  have h : ∀ i, flaggedReadout n lab i₀ i =
      fromBlocks (if i = i₀ then 1 else 0) 0 0 0 + flaggedSector n lab i := fun i => by
    rw [flaggedReadout, flaggedSector, fromBlocks_add]
    simp
  have h1 : ∑ i, fromBlocks (if i = i₀ then (1 : Matrix n n ℂ) else 0) (0 : Matrix n g ℂ) 0
      (0 : Matrix g g ℂ) = fromBlocks 1 0 0 0 := by
    rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have h2 : ∑ i, flaggedSector n lab i = fromBlocks 0 0 0 1 := by
    ext (a | a) (b | b) <;> simp [flaggedSector, Matrix.sum_apply, ← sum_flaggedLabelDiag lab]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, h1, h2, fromBlocks_add]
  simp

omit [Fintype n] [Fintype g] [Fintype ι] in
/-- The completed readout splits as the flag sector plus the unflagged block. -/
theorem flaggedReadout_eq (lab : g → ι) (i₀ i : ι) :
    flaggedReadout n lab i₀ i =
      flaggedSector n lab i + fromBlocks (if i = i₀ then 1 else 0) 0 0 0 := by
  rw [flaggedReadout, flaggedSector, fromBlocks_add]
  simp

variable (e : Matrix n g ℂ) (μ : ℝ) (lab : g → ι) (i₀ : ι)

/-- **The flagged-reflection POVM**: `Eᵢ = (R J)† P'ᵢ (R J)`: reflect, read the flag. -/
noncomputable def flaggedEffect (i : ι) : Matrix n n ℂ :=
  (flaggedIsometry e μ)ᴴ * flaggedReadout n lab i₀ i * flaggedIsometry e μ

omit [Fintype ι] in
theorem flaggedEffect_eq_conjTranspose_mul_self (i : ι) :
    flaggedEffect e μ lab i₀ i =
      (flaggedReadout n lab i₀ i * flaggedIsometry e μ)ᴴ *
        (flaggedReadout n lab i₀ i * flaggedIsometry e μ) := by
  rw [flaggedEffect, conjTranspose_mul, (flaggedReadout_isHermitian lab i₀ i).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flaggedReadout n lab i₀ i) (flaggedReadout n lab i₀ i),
    flaggedReadout_mul_self]

omit [Fintype ι] in
theorem posSemidef_flaggedEffect (i : ι) : (flaggedEffect e μ lab i₀ i).PosSemidef := by
  rw [flaggedEffect_eq_conjTranspose_mul_self]
  exact posSemidef_conjTranspose_mul_self _

theorem sum_flaggedEffect : ∑ i, flaggedEffect e μ lab i₀ i = 1 := by
  simp only [flaggedEffect, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_flaggedReadout,
    Matrix.mul_one, conjTranspose_flaggedIsometry_mul_self]

/-- The Kraus operators `P'ᵢ R J` form a normalized instrument. -/
theorem sum_conjTranspose_flaggedReadout_mul :
    ∑ i, (flaggedReadout n lab i₀ i * flaggedIsometry e μ)ᴴ *
      (flaggedReadout n lab i₀ i * flaggedIsometry e μ) = 1 := by
  simp only [← flaggedEffect_eq_conjTranspose_mul_self, sum_flaggedEffect]

omit [Fintype ι] in
theorem flaggedSector_mul_flaggedTarget (i : ι) :
    flaggedSector n lab i * flaggedTarget e μ =
      fromRows 0 ((((√μ)⁻¹ : ℝ) : ℂ) • (flaggedLabelDiag lab i * eᴴ)) := by
  rw [flaggedSector, flaggedTarget, fromBlocks_mul_fromRows]
  simp

/-- **Reflection PBT fidelity, abstract form.** Let `Prᵢ` be orthogonal projectors with
`Pr_{lab x} eₓ = eₓ`, and normalize `Tr e e† = μ |n|`. Then the flagged-reflection POVM satisfies
`∑ᵢ Re Tr(Eᵢ Prᵢ) ≥ |n| - ‖e e†/μ - 1‖₂²`. -/
theorem flagged_sum_re_trace_effect_ge (hμ : 0 < μ) (Pr : ι → Matrix n n ℂ)
    (hPr : ∀ i, (Pr i).IsHermitian) (hPrPr : ∀ i, Pr i * Pr i = Pr i)
    (hPre : ∀ i, flaggedLabelDiag lab i * eᴴ * Pr i = flaggedLabelDiag lab i * eᴴ)
    (hnorm : (trace (e * eᴴ)).re = μ * Fintype.card n) :
    (Fintype.card n : ℝ) - (trace ((((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ) - 1)ᴴ *
        (((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ) - 1))).re ≤
      ∑ i, (trace (flaggedEffect e μ lab i₀ i * Pr i)).re := by
  set Z := flaggedIsometry e μ with hZdef
  set K := flaggedTarget e μ with hKdef
  set Δ := (trace ((((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ) - 1)ᴴ *
        (((μ⁻¹ : ℝ) : ℂ) • (e * eᴴ) - 1))).re
  set nn : ℝ := (Fintype.card n : ℝ)
  have hZ : (trace (Zᴴ * Z)).re = nn := by
    rw [conjTranspose_flaggedIsometry_mul_self, trace_one]; simp [nn]
  have hKK : (trace (Kᴴ * K)).re = nn := by
    rw [hKdef, conjTranspose_flaggedTarget_mul_self e μ hμ, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, hnorm]
    field_simp
  have hD : (trace ((Z - K)ᴴ * (Z - K))).re ≤ Δ := by
    have := re_trace_flagged_error_le e μ hμ (1 : Matrix n n ℂ)
    simpa only [Matrix.mul_one] using this
  have hcross : (trace (Zᴴ * K)).re = (trace (Kᴴ * Z)).re := by
    rw [show Zᴴ * K = (Kᴴ * Z)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose],
      trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have hexp : (trace ((Z - K)ᴴ * (Z - K))).re =
      (trace (Zᴴ * Z)).re + (trace (Kᴴ * K)).re - 2 * (trace (Kᴴ * Z)).re := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
      trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hcross]
    ring
  have hre : nn - Δ / 2 ≤ (trace (Kᴴ * Z)).re := by
    rw [hexp, hZ, hKK] at hD; linarith
  -- the decomposition `K = ∑ᵢ Pᵢ K Prᵢ`
  have hdec : ∑ i, flaggedSector n lab i * K * Pr i = K := by
    simp only [hKdef, flaggedSector_mul_flaggedTarget, fromRows_mul, Matrix.zero_mul,
      Matrix.smul_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, hPre]
    rw [sum_fromRows, Finset.sum_const_zero, ← Finset.smul_sum, ← Matrix.sum_mul,
      sum_flaggedLabelDiag, Matrix.one_mul, flaggedTarget]
  have hCS := norm_trace_sq_le_of_eq_sum (flaggedSector_isHermitian (n := n) lab)
    (flaggedSector_mul_self lab) hPr hPrPr hdec Z
  rw [hKK] at hCS
  -- each block is dominated by the effect
  have hblock : ∀ i, (trace ((flaggedSector n lab i * Z * Pr i)ᴴ *
      (flaggedSector n lab i * Z * Pr i))).re ≤ (trace (flaggedEffect e μ lab i₀ i * Pr i)).re := by
    intro i
    rw [← trace_conjTranspose_mul_proj_mul_proj (flaggedSector_isHermitian lab i)
      (flaggedSector_mul_self lab i) (hPr i) (hPrPr i), flaggedEffect, flaggedReadout_eq,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, Complex.add_re]
    have h0 : 0 ≤ (trace (Zᴴ * fromBlocks (if i = i₀ then (1 : Matrix n n ℂ) else 0)
        (0 : Matrix n g ℂ) 0 (0 : Matrix g g ℂ) * Z * Pr i)).re := by
      refine re_trace_conjTranspose_mul_proj_mul_proj_nonneg ?_ ?_ (hPr i) (hPrPr i) Z
      · unfold IsHermitian; rw [fromBlocks_conjTranspose]; split_ifs <;> simp
      · rw [fromBlocks_multiply]; split_ifs <;> simp
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hblock i
  have hsum_nonneg : 0 ≤ ∑ i, (trace ((flaggedSector n lab i * Z * Pr i)ᴴ *
      (flaggedSector n lab i * Z * Pr i))).re :=
    Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  set T := ∑ i, (trace ((flaggedSector n lab i * Z * Pr i)ᴴ *
      (flaggedSector n lab i * Z * Pr i))).re
  have hΔ : 0 ≤ Δ := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have hre2 : ((trace (Kᴴ * Z)).re) ^ 2 ≤ ‖trace (Kᴴ * Z)‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  by_cases hy : nn - Δ / 2 ≤ 0
  · linarith
  · push Not at hy
    have hpos : 0 < nn := by linarith
    have hsq : (nn - Δ / 2) ^ 2 ≤ nn * T := by nlinarith
    have hT : nn - Δ ≤ T := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

omit [Fintype ι] in
/-- **Covariance of the flagged-reflection POVM**: if `A e = e Y` for unitaries `A`, `Y` and `Y`
preserves every label class, then `A` commutes with every effect. (`A ⊕ Y` commutes with the
flagged Gram operator, hence with its support reflection, and with the readout.) -/
theorem commute_flaggedEffect {A : Matrix n n ℂ} {Y : Matrix g g ℂ}
    (hA : A ∈ unitaryGroup n ℂ) (hY : Y ∈ unitaryGroup g ℂ) (hAe : A * e = e * Y)
    (hYD : ∀ i, Commute Y (flaggedLabelDiag lab i)) (i : ι) :
    Commute A (flaggedEffect e μ lab i₀ i) := by
  set W : Matrix (n ⊕ g) (n ⊕ g) ℂ := fromBlocks A 0 0 Y with hWdef
  set B := flaggedFrame e μ with hBdef
  set R := suppReflection (flaggedGram e μ) with hRdef
  set J := flaggedEmbed n g with hJdef
  set P := flaggedReadout n lab i₀ i with hPdef
  have hAA : Aᴴ * A = 1 := by
    have := mem_unitaryGroup_iff'.mp hA; rwa [star_eq_conjTranspose] at this
  have hYY : Y * Yᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hY; rwa [star_eq_conjTranspose] at this
  have hAe' : Aᴴ * e = e * Yᴴ := by
    calc Aᴴ * e = Aᴴ * e * (Y * Yᴴ) := by rw [hYY, Matrix.mul_one]
      _ = Aᴴ * (A * e) * Yᴴ := by rw [hAe]; simp only [Matrix.mul_assoc]
      _ = e * Yᴴ := by rw [← Matrix.mul_assoc, hAA, Matrix.one_mul]
  have hWB : W * B = B * Y := by
    rw [hWdef, hBdef, flaggedFrame, fromBlocks_mul_fromRows, fromRows_mul, hAe]
    simp
  have hWB' : Wᴴ * B = B * Yᴴ := by
    rw [hWdef, hBdef, flaggedFrame, fromBlocks_conjTranspose, fromBlocks_mul_fromRows,
      fromRows_mul, hAe']
    simp
  have hWG : Commute W (flaggedGram e μ) := by
    have h2 : B * Bᴴ * W = B * (Y * Bᴴ) := by
      rw [Matrix.mul_assoc, ← conjTranspose_conjTranspose W, ← conjTranspose_mul, hWB',
        conjTranspose_mul, conjTranspose_conjTranspose]
    change W * (B * Bᴴ) = B * Bᴴ * W
    rw [h2, ← Matrix.mul_assoc, hWB, Matrix.mul_assoc]
  have hWR : ∀ M : Matrix (n ⊕ g) n ℂ, W * (R * M) = R * (W * M) := by
    have hc : Commute W R := by
      rw [hRdef, suppReflection]
      exact ((Commute.cfc_real hWG.symm _).symm.smul_right 2).sub_right (Commute.one_right W)
    intro M
    rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]
  have hWP : ∀ M : Matrix (n ⊕ g) n ℂ, W * (P * M) = P * (W * M) := by
    have hc : W * P = P * W := by
      rw [hWdef, hPdef, flaggedReadout, fromBlocks_multiply, fromBlocks_multiply, (hYD i).eq]
      split_ifs <;> simp
    intro M
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hWJ : W * J = J * A := by
    rw [hWdef, hJdef, flaggedEmbed, fromBlocks_mul_fromRows, fromRows_mul]
    simp
  have hJW : A * Jᴴ = Jᴴ * W := by
    rw [hWdef, hJdef, flaggedEmbed, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, mul_fromCols]
    simp
  change A * ((R * J)ᴴ * P * (R * J)) = (R * J)ᴴ * P * (R * J) * A
  rw [conjTranspose_mul, hRdef, suppReflection_isHermitian.eq, ← hRdef]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A, hJW, Matrix.mul_assoc, hWR, hWP, hWR, hWJ]

end FlaggedReadout

section ClosedForm

variable {k g : Type*} [Fintype k] [DecidableEq k] [Fintype g] [DecidableEq g]

/-- **Support projector of a Gram-type operator**: if `B† B` is invertible, then
`Π_{B B†} = B (B† B)⁻¹ B†`. -/
theorem supp_mul_conjTranspose_eq {B : Matrix k g ℂ} (h : IsUnit (Bᴴ * B).det) :
    supp (B * Bᴴ) = B * (Bᴴ * B)⁻¹ * Bᴴ := by
  set H := Bᴴ * B
  have hT : (B * Bᴴ).PosSemidef := posSemidef_self_mul_conjTranspose B
  have hHi : H * H⁻¹ = 1 := mul_nonsing_inv H h
  have hiH : H⁻¹ * H = 1 := nonsing_inv_mul H h
  have hHh : H⁻¹ᴴ = H⁻¹ := by
    rw [conjTranspose_nonsing_inv, show Hᴴ = H by
      simp only [H, conjTranspose_mul, conjTranspose_conjTranspose]]
  set P := B * H⁻¹ * Bᴴ with hPdef
  have hPh : Pᴴ = P := by
    simp only [hPdef, conjTranspose_mul, conjTranspose_conjTranspose, hHh, Matrix.mul_assoc]
  have hTM : B * Bᴴ * (B * H⁻¹ * H⁻¹ * Bᴴ) = P := by
    calc B * Bᴴ * (B * H⁻¹ * H⁻¹ * Bᴴ) = B * (H * H⁻¹) * H⁻¹ * Bᴴ := by
          simp only [H, Matrix.mul_assoc]
      _ = P := by rw [hHi, Matrix.mul_one]
  have hPT : P * (B * Bᴴ) = B * Bᴴ := by
    calc P * (B * Bᴴ) = B * (H⁻¹ * H) * Bᴴ := by simp only [hPdef, H, Matrix.mul_assoc]
      _ = B * Bᴴ := by rw [hiH, Matrix.mul_one]
  have h1 : supp (B * Bᴴ) * P = P := by
    rw [← hTM, ← Matrix.mul_assoc, supp_mul_self hT]
  have h2 : P * supp (B * Bᴴ) = supp (B * Bᴴ) := by
    rw [← mul_pinv hT, ← Matrix.mul_assoc, hPT]
  have h3 : supp (B * Bᴴ) * P = supp (B * Bᴴ) := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, hPh, supp_isHermitian.eq] at this
  rw [← h3, h1]

end ClosedForm

section FlaggedClosedForm

variable {n g : Type*} [Fintype n] [DecidableEq n] [Fintype g] [DecidableEq g]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (e : Matrix n g ℂ) (μ : ℝ) (lab : g → ι) (i₀ : ι)

omit [DecidableEq n] in
theorem conjTranspose_flaggedFrame_mul_self (hμ : 0 ≤ μ) :
    (flaggedFrame e μ)ᴴ * flaggedFrame e μ = eᴴ * e + ((μ : ℝ) : ℂ) • 1 := by
  rw [conjTranspose_flaggedFrame, flaggedFrame, fromCols_mul_fromRows, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hμ]

omit [DecidableEq n] [Fintype g] in
theorem posDef_conjTranspose_mul_add_smul (hμ : 0 < μ) :
    (eᴴ * e + ((μ : ℝ) : ℂ) • (1 : Matrix g g ℂ)).PosDef := by
  refine PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self e) ?_
  rw [show ((μ : ℝ) : ℂ) • (1 : Matrix g g ℂ) = diagonal fun _ => ((μ : ℝ) : ℂ) by
    ext x y; simp [diagonal_apply, Matrix.one_apply]]
  exact PosDef.diagonal fun _ => Complex.zero_lt_real.mpr hμ

/-- **Closed form of the flagged support projector** ([AN, Section 2]):
`Π_{S_f} = B (e†e + μ)⁻¹ B†`. -/
theorem supp_flaggedGram (hμ : 0 < μ) :
    supp (flaggedGram e μ) =
      flaggedFrame e μ * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * (flaggedFrame e μ)ᴴ := by
  rw [flaggedGram, supp_mul_conjTranspose_eq, conjTranspose_flaggedFrame_mul_self e μ hμ.le]
  rw [conjTranspose_flaggedFrame_mul_self e μ hμ.le, ← isUnit_iff_isUnit_det]
  exact (posDef_conjTranspose_mul_add_smul e μ hμ).isUnit

/-- **Closed form of the reflected data**: `R_f J = [2 e G⁻¹ e† - 1; 2√μ G⁻¹ e†]` with
`G = e†e + μ`. -/
theorem flaggedIsometry_eq (hμ : 0 < μ) :
    flaggedIsometry e μ =
      fromRows ((2 : ℂ) • (e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * eᴴ) - 1)
        (((2 * √μ : ℝ) : ℂ) • ((eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * eᴴ)) := by
  rw [flaggedIsometry, suppReflection, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    supp_flaggedGram e μ hμ, Matrix.mul_assoc, conjTranspose_flaggedFrame_mul_flaggedEmbed,
    flaggedFrame, flaggedEmbed]
  simp only [fromRows_mul, smul_fromRows, fromRows_sub_fromRows, Matrix.mul_assoc]
  congr 1
  rw [sub_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  push_cast
  ring_nf

omit [Fintype ι] in
/-- **Closed form of the flagged-reflection POVM**: with `G = e†e + μ` and `Dᵢ` the label
indicator, `Eᵢ = 4μ e G⁻¹ Dᵢ G⁻¹ e† + [i = i₀] (2 e G⁻¹ e† - 1)²`. -/
theorem flaggedEffect_eq (hμ : 0 < μ) (i : ι) :
    flaggedEffect e μ lab i₀ i =
      ((4 * μ : ℝ) : ℂ) • (e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * flaggedLabelDiag lab i *
        ((eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * eᴴ)) +
      if i = i₀ then ((2 : ℂ) • (e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * eᴴ) - 1)ᴴ *
        ((2 : ℂ) • (e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * eᴴ) - 1) else 0 := by
  set G := eᴴ * e + ((μ : ℝ) : ℂ) • (1 : Matrix g g ℂ)
  have hGh : G⁻¹ᴴ = G⁻¹ := by
    rw [conjTranspose_nonsing_inv, show Gᴴ = G by
      simp only [G, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]]
  set Y := G⁻¹ * eᴴ with hY
  set c : ℂ := ((2 * √μ : ℝ) : ℂ)
  rw [flaggedEffect, flaggedReadout, flaggedIsometry_eq e μ hμ,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add, add_comm]
  congr 1
  · simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      rw [show 2 * √μ * (2 * √μ) = 4 * (√μ * √μ) by ring, Real.mul_self_sqrt hμ.le]
    · rw [hY, conjTranspose_mul, conjTranspose_conjTranspose, hGh]
  · split_ifs
    · rw [Matrix.mul_one]
    · simp only [Matrix.mul_zero, Matrix.zero_mul]

/-- **Push-through**: `e (e†e + μ)⁻¹ = (e e† + μ)⁻¹ e`. -/
theorem mul_inv_conjTranspose_mul_add_smul (hμ : 0 < μ) :
    e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ = (e * eᴴ + ((μ : ℝ) : ℂ) • 1)⁻¹ * e := by
  have h1 := posDef_conjTranspose_mul_add_smul e μ hμ
  have h2 := posDef_conjTranspose_mul_add_smul eᴴ μ hμ
  rw [conjTranspose_conjTranspose] at h2
  have hu1 : IsUnit (eᴴ * e + ((μ : ℝ) : ℂ) • (1 : Matrix g g ℂ)).det :=
    (isUnit_iff_isUnit_det _).mp h1.isUnit
  have hu2 : IsUnit (e * eᴴ + ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).det :=
    (isUnit_iff_isUnit_det _).mp h2.isUnit
  have hc : (e * eᴴ + ((μ : ℝ) : ℂ) • 1) * e = e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
  calc e * (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹
      = (e * eᴴ + ((μ : ℝ) : ℂ) • 1)⁻¹ * ((e * eᴴ + ((μ : ℝ) : ℂ) • 1) * e) *
          (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ := by
        rw [← Matrix.mul_assoc _ _ e, nonsing_inv_mul _ hu2, Matrix.one_mul]
    _ = (e * eᴴ + ((μ : ℝ) : ℂ) • 1)⁻¹ * e := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu1, Matrix.mul_one]

omit [DecidableEq n] in
theorem conjTranspose_inv_conjTranspose_mul_add_smul :
    (eᴴ * e + ((μ : ℝ) : ℂ) • (1 : Matrix g g ℂ))⁻¹ᴴ = (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ := by
  rw [conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

/-- **Push-through, adjoint form**: `(e†e + μ)⁻¹ e† = e† (e e† + μ)⁻¹`. -/
theorem inv_conjTranspose_mul_add_smul_mul (hμ : 0 < μ) :
    (eᴴ * e + ((μ : ℝ) : ℂ) • 1)⁻¹ * eᴴ = eᴴ * (e * eᴴ + ((μ : ℝ) : ℂ) • 1)⁻¹ := by
  have h := congrArg conjTranspose (mul_inv_conjTranspose_mul_add_smul e μ hμ)
  have h2 := conjTranspose_inv_conjTranspose_mul_add_smul eᴴ μ
  rw [conjTranspose_conjTranspose] at h2
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_inv_conjTranspose_mul_add_smul, h2]
    at h

omit [Fintype g] [DecidableEq g] in
/-- **A regularized square-root measurement is a PGM only on two-level spectra**: if
`4μ (T + μ)⁻¹ T (T + μ)⁻¹ T = T` for Hermitian `T` and real `μ`, then `T² = μ T`. -/
theorem mul_self_eq_smul_of_flagMass {T : Matrix n n ℂ} (hT : T.IsHermitian)
    (hu : IsUnit (T + ((μ : ℝ) : ℂ) • 1).det)
    (h : ((4 * μ : ℝ) : ℂ) • ((T + ((μ : ℝ) : ℂ) • 1)⁻¹ * T * (T + ((μ : ℝ) : ℂ) • 1)⁻¹) * T = T) :
    T * T = ((μ : ℝ) : ℂ) • T := by
  set B := T + ((μ : ℝ) : ℂ) • (1 : Matrix n n ℂ) with hBdef
  have hB1 : B⁻¹ * B = 1 := nonsing_inv_mul B hu
  have hB2 : B * B⁻¹ = 1 := mul_nonsing_inv B hu
  have hTB : T * B = B * T := by
    simp only [hBdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hBT : B⁻¹ * T = T * B⁻¹ := by
    calc B⁻¹ * T = B⁻¹ * (T * B) * B⁻¹ := by
          rw [Matrix.mul_assoc B⁻¹ (T * B), Matrix.mul_assoc T B, hB2, Matrix.mul_one]
      _ = T * B⁻¹ := by rw [hTB, ← Matrix.mul_assoc B⁻¹ B T, hB1, Matrix.one_mul]
  -- multiply `h` by `B²` on the left
  have h1 : ((4 * μ : ℝ) : ℂ) • (T * T) = B * B * T := by
    calc ((4 * μ : ℝ) : ℂ) • (T * T)
        = B * B * (((4 * μ : ℝ) : ℂ) • (B⁻¹ * T * B⁻¹) * T) := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B B⁻¹, hB2, Matrix.one_mul, ← Matrix.mul_assoc B T, ← hTB,
            Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹, hB2, Matrix.one_mul]
      _ = B * B * T := by rw [h]
  have h2 : T * (T * T) - ((2 * μ : ℝ) : ℂ) • (T * T) + ((μ * μ : ℝ) : ℂ) • T = 0 := by
    have e : B * B * T = T * (T * T) + ((2 * μ : ℝ) : ℂ) • (T * T) + ((μ * μ : ℝ) : ℂ) • T := by
      simp only [hBdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      push_cast
      module
    rw [e] at h1
    push_cast at h1 ⊢
    linear_combination (norm := module) -h1
  set W := T * T - ((μ : ℝ) : ℂ) • T
  have hW : Wᴴ = W := by
    simp only [W, conjTranspose_sub, conjTranspose_mul, hT.eq, conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal]
  have hWW : Wᴴ * W = 0 := by
    rw [hW]
    have e : W * W = T * (T * (T * T) - ((2 * μ : ℝ) : ℂ) • (T * T) + ((μ * μ : ℝ) : ℂ) • T) := by
      simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
      push_cast
      module
    rw [e, h2, Matrix.mul_zero]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hWW)

end FlaggedClosedForm

end NLQC.Math
