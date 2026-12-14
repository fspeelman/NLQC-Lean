module

public import NLQC.Math.FourierBasis
public import NLQC.Math.TailEntropy
public import NLQC.Core.Protocols.BinaryControlled
public import NLQC.Core.Protocols.ProtocolSlices
public import NLQC.Papers.FolkertsmaGrinkoMuussSpeelman.Approx.ChoiProjection
public import NLQC.Core.Protocols.EntropyRank

@[expose] public section

/-!
# The Schmidt-tail inequality for binary controlled gates
-/

namespace NLQC.Core

open Matrix NLQC ClassicalCommunication
open scoped Matrix.Norms.Frobenius

section Helpers

/-- `|w|²` as a complex number. -/
theorem ofReal_norm_sq_eq_star_mul (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]

theorem norm_sq_eq_re_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  rw [← frobInner_eq_trace, frobInner_self_eq_norm_sq, Complex.ofReal_re]

/-- Cauchy–Schwarz in the form used for Gram differences. -/
theorem sum_mul_add_le_sqrt {κ : Type*} [Fintype κ] (f g h : κ → ℝ) :
    ∑ i, f i * (g i + h i) ≤
      Real.sqrt (∑ i, f i ^ 2) * (Real.sqrt (∑ i, g i ^ 2) + Real.sqrt (∑ i, h i ^ 2)) := by
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

end Helpers


section Fourier

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq ι] [DecidableEq n]

/-- `Φ_t = f_t ⊗ I`, with `f_t` the column `t` of `F`. -/
def fourierColumn (F : Matrix ι ι ℂ) (t : ι) : Matrix (ι × n) n ℂ :=
  of fun q l => if q.2 = l then F q.1 t else 0

theorem sum_fourierColumn_mul {F : Matrix ι ι ℂ} (hF : F * Fᴴ = 1) :
    ∑ t, fourierColumn (n := n) F t * (fourierColumn F t)ᴴ = 1 := by
  ext ⟨j, l⟩ ⟨j', l'⟩
  have h := congrFun (congrFun hF j) j'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, fourierColumn, of_apply,
    Matrix.one_apply, Prod.mk.injEq, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases hl : l = l'
  · subst hl
    simpa using h
  · simp [hl]

/-- Parseval for the Fourier columns. -/
theorem sum_norm_sq_mul_fourierColumn {F : Matrix ι ι ℂ} (hF : F * Fᴴ = 1)
    (A : Matrix m (ι × n) ℂ) : ∑ t, ‖A * fourierColumn (n := n) F t‖ ^ 2 = ‖A‖ ^ 2 := by
  simp only [norm_sq_eq_re_trace_mul_conjTranspose]
  rw [← Complex.re_sum, ← trace_sum]
  have : ∑ t, A * fourierColumn (n := n) F t * (A * fourierColumn (n := n) F t)ᴴ =
      A * (∑ t, fourierColumn (n := n) F t * (fourierColumn F t)ᴴ) * Aᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [this, sum_fourierColumn_mul hF, Matrix.mul_one]

omit [DecidableEq ι] in
theorem fourierColumn_sandwich_apply (F : Matrix ι ι ℂ) (t : ι)
    (M : Matrix (ι × n) (ι × n) ℂ) (l l' : n) :
    ((fourierColumn (n := n) F t)ᴴ * M * fourierColumn (n := n) F t) l l' =
      ∑ j, ∑ j', star (F j t) * F j' t * M (j, l) (j', l') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, fourierColumn, of_apply, Fintype.sum_prod_type,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

/-- The phase-inversion weights `T_t = D_t† T(W) D_t`, `D_t = diag(f_t)`. -/
noncomputable def phaseWeights (F : Matrix ι ι ℂ) (z : ι → ℂ) (t : ι) : Matrix ι ι ℂ :=
  of fun j j' => star (F j t) * F j' t * phaseInverse z j j'

theorem opNorm_phaseWeights_le {F : Matrix ι ι ℂ}
    (hflat : ∀ j t, ‖F j t‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹) (z : ι → ℂ) (t : ι) :
    opNorm (phaseWeights F z t) ≤ phaseKappa z / Fintype.card ι := by
  set D : Matrix ι ι ℂ := diagonal fun j => F j t
  have he : phaseWeights F z t = Dᴴ * phaseInverse z * D := by
    ext j j'
    simp [phaseWeights, D, Matrix.mul_apply, diagonal_apply, diagonal_conjTranspose]
    ring
  set c : ℝ := Real.sqrt (Fintype.card ι : ℝ)⁻¹
  have hD : opNorm D ≤ c := by
    refine opNorm_diagonal_le (Real.sqrt_nonneg _) fun j => ?_
    refine le_of_eq ?_
    calc ‖F j t‖ = Real.sqrt (‖F j t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = c := by rw [hflat]
  have hc : c * c = (Fintype.card ι : ℝ)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [he]
  calc opNorm (Dᴴ * phaseInverse z * D) ≤ opNorm Dᴴ * opNorm (phaseInverse z) * opNorm D :=
        (opNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
    _ ≤ c * phaseKappa z * c := by
        have h1 : opNorm Dᴴ * opNorm (phaseInverse z) ≤ c * phaseKappa z :=
          mul_le_mul (by rwa [opNorm_conjTranspose]) le_rfl (opNorm_nonneg _)
            (Real.sqrt_nonneg _)
        exact mul_le_mul h1 hD (opNorm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (phaseKappa_nonneg z))
    _ = phaseKappa z / Fintype.card ι := by
        rw [div_eq_mul_inv, ← hc]; ring

end Fourier

section Flat

/-- Step 4 for one outcome: the Ky Fan sum of `Z† Z` against a comparison `Ω`
whose projections of trace at most `ℓ` see at most `b`, by a Ky Fan projection
and the projection test. -/
theorem schmidtMass_le_of_proj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (ℓ : ℕ) (Z : Matrix m n ℂ) (Ω : Matrix n n ℂ) {b : ℝ}
    (hΩ : ∀ P : Matrix n n ℂ, P.IsHermitian → P * P = P → P.trace.re ≤ ℓ →
      (P * Ω).trace.re ≤ b) :
    schmidtMass ℓ Z ≤ b + traceNorm (Zᴴ * Z - Ω) / 2 + ((Zᴴ * Z).trace.re - Ω.trace.re) / 2 := by
  obtain ⟨P, hP, hPP, htr, heq⟩ := exists_projection_schmidtMass ℓ Z
  have h1 := re_trace_projection_mul_le (A := Zᴴ * Z - Ω) hP hPP
  have hsplit : (P * (Zᴴ * Z)).trace.re = (P * Ω).trace.re + (P * (Zᴴ * Z - Ω)).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]; ring
  rw [trace_sub, Complex.sub_re] at h1
  rw [heq, hsplit]
  linarith [hΩ P hP hPP htr]

theorem sum_comm₃ {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (G : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ c, ∑ a, G a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

end Flat

/-- The final estimate of the tail lemma, from the matrix form with
`e₀ + e₁ = 2s(1 − p)`, in its sharp form:
`Λ_ℓ ≤ ℓ p/s + (1 − p)/2 + √((1 + κ)² + κ²) √(2(1 − p))`. -/
theorem tail_arith_sharp {s m ℓ p κ e₀ e₁ : ℝ} (hs : 0 < s)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hsum : e₀ + e₁ = 2 * s * (1 - p))
    (h : s * m ≤ ℓ * p + s * (1 - p) / 2 + (1 + κ) * Real.sqrt (s * e₀) +
      κ * Real.sqrt (s * e₁)) :
    m ≤ ℓ * p / s + (1 - p) / 2 +
      Real.sqrt ((1 + κ) ^ 2 + κ ^ 2) * Real.sqrt (2 * (1 - p)) := by
  set K := Real.sqrt ((1 + κ) ^ 2 + κ ^ 2)
  set X := Real.sqrt (s * e₀)
  set Y := Real.sqrt (s * e₁)
  have hX2 : X ^ 2 = s * e₀ := Real.sq_sqrt (by positivity)
  have hY2 : Y ^ 2 = s * e₁ := Real.sq_sqrt (by positivity)
  have hXY : (1 + κ) * X + κ * Y ≤ K * Real.sqrt (X ^ 2 + Y ^ 2) := by
    have h1 : ((1 + κ) * X + κ * Y) ^ 2 ≤ ((1 + κ) ^ 2 + κ ^ 2) * (X ^ 2 + Y ^ 2) := by
      nlinarith [sq_nonneg ((1 + κ) * Y - κ * X)]
    rw [← Real.sqrt_mul (by positivity)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  have hsq : Real.sqrt (X ^ 2 + Y ^ 2) = s * Real.sqrt (2 * (1 - p)) := by
    rw [hX2, hY2, show s * e₀ + s * e₁ = s ^ 2 * (2 * (1 - p)) by rw [← mul_add, hsum]; ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hfin : s * m ≤ s * (ℓ * p / s + (1 - p) / 2 + K * Real.sqrt (2 * (1 - p))) := by
    have hl : s * (ℓ * p / s) = ℓ * p := by field_simp
    rw [hsq] at hXY
    rw [mul_add, mul_add, hl]
    nlinarith [hXY]
  exact le_of_mul_le_mul_left hfin hs

/-- The final estimate in the note's form: `Λ_ℓ ≤ ℓ/s + c √(1 − p)`, with
`c = 2 √((1 + κ)² + κ²)`. -/
theorem tail_arith {s m ℓ p κ e₀ e₁ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hℓ : 0 ≤ ℓ) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (hsum : e₀ + e₁ = 2 * s * (1 - p))
    (h : s * m ≤ ℓ * p + s * (1 - p) / 2 + (1 + κ) * Real.sqrt (s * e₀) +
      κ * Real.sqrt (s * e₁)) :
    m ≤ ℓ / s + 2 * Real.sqrt ((1 + κ) ^ 2 + κ ^ 2) * Real.sqrt (1 - p) := by
  have hm := tail_arith_sharp hs he₀ he₁ hsum h
  set δ := 1 - p with hδ
  set K := Real.sqrt ((1 + κ) ^ 2 + κ ^ 2)
  have hK1 : 1 ≤ K := Real.one_le_sqrt.mpr (by nlinarith)
  have hδ0 : 0 ≤ δ := by linarith
  rw [Real.sqrt_mul (by norm_num)] at hm
  have hsd : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hδs : δ ≤ Real.sqrt δ := by
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
      _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left hsd (Real.sqrt_nonneg _)
      _ = Real.sqrt δ := mul_one _
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hA : 1 / 2 ≤ (2 - Real.sqrt 2) * K := by nlinarith
  have hB : δ / 2 ≤ (2 - Real.sqrt 2) * K * Real.sqrt δ := by
    calc δ / 2 ≤ 1 / 2 * Real.sqrt δ := by linarith
      _ ≤ (2 - Real.sqrt 2) * K * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)
  have hlp : ℓ * p / s ≤ ℓ / s := by
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith
  nlinarith [hm, hB, hlp]

/-- `⟨A B, C⟩ = ⟨A, C B†⟩`. -/
theorem frobInner_mul_right' {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (C : Matrix m p ℂ) :
    frobInner (A * B) C = frobInner A (C * Bᴴ) := by
  rw [frobInner_eq_trace, frobInner_eq_trace, conjTranspose_mul, Matrix.mul_assoc,
    trace_mul_comm Bᴴ, Matrix.mul_assoc]

/-- The data of the tail lemma: the resource matrix `R`; Alice's slices
`α x a : (Fin 2 × εA) ← ρA` and Bob's slices `β y j : (ι × εB) ← ρB` (Kraus
operators restricted to an input, followed by a fixed isometric embedding);
the unitary corrections `W x y`, `V x y` on outputs with environments; the
environment matrices `c x y : εA × εB` of the branches; the eigenvalues `z`. -/
structure TailData (ρA ρB σA σB ι εA εB : Type*) [Fintype ρA] [Fintype ρB] [Fintype σA]
    [Fintype σB] [Fintype ι] [Fintype εA] [Fintype εB] [DecidableEq ρA] [DecidableEq ρB]
    [DecidableEq ι] [DecidableEq εA] [DecidableEq εB] where
  R : Matrix ρA ρB ℂ
  α : σA → Fin 2 → Matrix (Fin 2 × εA) ρA ℂ
  β : σB → ι → Matrix (ι × εB) ρB ℂ
  W : σA → σB → Matrix (Fin 2 × εA) (Fin 2 × εA) ℂ
  V : σA → σB → Matrix (ι × εB) (ι × εB) ℂ
  c : σA → σB → Matrix εA εB ℂ
  z : ι → ℂ
  R_norm : ‖R‖ = 1
  α_complete : ∀ a, ∑ x, (α x a)ᴴ * α x a = 1
  β_complete : ∀ j j', ∑ y, (β y j)ᴴ * β y j' = if j = j' then 1 else 0
  W_unitary : ∀ x y, (W x y)ᴴ * W x y = 1
  V_unitary : ∀ x y, (V x y)ᴴ * V x y = 1
  c_sum : ∑ x, ∑ y, ‖c x y‖ ^ 2 ≤ 1
  z_norm : ∀ j, ‖z j‖ = 1
  z_injective : Function.Injective z

namespace TailData

variable {ρA ρB σA σB ι εA εB : Type*} [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
  [Fintype ι] [Fintype εA] [Fintype εB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ι]
  [DecidableEq εA] [DecidableEq εB]
  (D : TailData ρA ρB σA σB ι εA εB)

/-- Bob's side of the branches: `𝒴_y r (j, l) = (R β_{y,j}ᵀ)_{r l}`. -/
def bobBlock (y : σB) : Matrix ρA (ι × (ι × εB)) ℂ :=
  of fun r q => (D.R * (D.β y q.1)ᵀ) r q.2

/-- The rows `conj V_{(j,v), l}` of Bob's corrections, one per environment `v`. -/
def vRows (x : σA) (y : σB) : Matrix εB (ι × (ι × εB)) ℂ :=
  of fun v q => star (D.V x y (q.1, v) q.2)

/-- Block `j` of `vRows`. -/
def vCol (x : σA) (y : σB) (j : ι) : Matrix εB (ι × εB) ℂ :=
  of fun v l => star (D.V x y (j, v) l)

/-- The environment matrix of the ideal branch, `c_{xy}` times Bob's rows. -/
def envMatrix (x : σA) (y : σB) : Matrix εA (ι × (ι × εB)) ℂ := D.c x y * D.vRows x y

/-- The rows `W_{(a,u), k}` of Alice's correction in control block `a`. -/
def rowBlock (x : σA) (y : σB) (a : Fin 2) : Matrix εA (Fin 2 × εA) ℂ :=
  of fun u k => D.W x y (a, u) k

/-- The phases of `C(W)` for control `a`, on Bob's input index. -/
def phaseDiag (a : Fin 2) : Matrix (ι × (ι × εB)) (ι × (ι × εB)) ℂ :=
  diagonal fun q => ctrlPhase D.z a q.1

/-- The ideal slice: Alice's and Bob's corrections undone from `C(W) ⊗ c_{xy}`. -/
def ideal (x : σA) (y : σB) (a : Fin 2) : Matrix (Fin 2 × εA) (ι × (ι × εB)) ℂ :=
  (D.rowBlock x y a)ᴴ * (D.envMatrix x y * D.phaseDiag a)

/-- `Ξ_y`, the part of the ideal Gram matrices common to both controls. -/
def idealGram (y : σB) : Matrix (ι × (ι × εB)) (ι × (ι × εB)) ℂ :=
  ∑ x, (D.envMatrix x y)ᴴ * D.envMatrix x y

/-- The ideal Gram matrix for control `a`. -/
def phasedGram (y : σB) (a : Fin 2) : Matrix (ι × (ι × εB)) (ι × (ι × εB)) ℂ :=
  (D.phaseDiag a)ᴴ * D.idealGram y * D.phaseDiag a

/-- The flat comparison state `Ω_y = Γ_y(I/s)` (the note's `eq:omega-flat`). -/
noncomputable def flat (y : σB) : Matrix (ι × εB) (ι × εB) ℂ :=
  of fun l l' => ((Fintype.card ι : ℂ))⁻¹ * ∑ j, D.idealGram y (j, l) (j, l')

/-- The squared distance to the ideal slices in control sector `a`. -/
noncomputable def sectorError (a : Fin 2) : ℝ :=
  ∑ x, ∑ y, ‖D.α x a * D.bobBlock y - D.ideal x y a‖ ^ 2

/-- The weight `p_y = ∑ₓ ‖c_{xy}‖²`. -/
noncomputable def weight (y : σB) : ℝ := ∑ x, ‖D.c x y‖ ^ 2

theorem W_mul_conjTranspose (x : σA) (y : σB) : D.W x y * (D.W x y)ᴴ = 1 :=
  mul_eq_one_comm.mp (D.W_unitary x y)

theorem V_mul_conjTranspose (x : σA) (y : σB) : D.V x y * (D.V x y)ᴴ = 1 :=
  mul_eq_one_comm.mp (D.V_unitary x y)

theorem rowBlock_mul_conjTranspose (x : σA) (y : σB) (a : Fin 2) :
    D.rowBlock x y a * (D.rowBlock x y a)ᴴ = 1 := by
  ext u u'
  have h := congrFun (congrFun (D.W_mul_conjTranspose x y) (a, u)) (a, u')
  simpa [rowBlock, Matrix.mul_apply, Matrix.one_apply] using h

theorem phaseDiag_mul_conjTranspose (a : Fin 2) : D.phaseDiag a * (D.phaseDiag a)ᴴ = 1 := by
  rw [phaseDiag, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext q
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', norm_ctrlPhase D.z_norm]
  simp

theorem vRows_mul_conjTranspose (x : σA) (y : σB) :
    D.vRows x y * (D.vRows x y)ᴴ = (Fintype.card ι : ℂ) • (1 : Matrix εB εB ℂ) := by
  ext v v'
  have hV : ∀ j, ∑ l, star (D.V x y (j, v) l) * D.V x y (j, v') l =
      if v = v' then 1 else 0 := by
    intro j
    have h := congrFun (congrFun (D.V_mul_conjTranspose x y) (j, v')) (j, v)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, true_and] at h
    rw [Finset.sum_congr rfl fun l _ => mul_comm _ _, h]
    by_cases hv : v = v'
    · simp [hv]
    · simp [hv, Ne.symm hv]
  simp only [Matrix.mul_apply, vRows, conjTranspose_apply, of_apply, star_star, Fintype.sum_prod_type,
    hV, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp

theorem sum_vCol (x : σA) (y : σB) : ∑ j, (D.vCol x y j)ᴴ * D.vCol x y j = 1 := by
  ext l l'
  have h := congrFun (congrFun (D.V_unitary x y) l') l
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, vCol, of_apply, star_star,
    Matrix.one_apply]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => mul_comm _ _, h]
  by_cases hl : l = l'
  · simp [hl]
  · simp [hl, Ne.symm hl]

theorem norm_sq_envMatrix (x : σA) (y : σB) :
    ‖D.envMatrix x y‖ ^ 2 = Fintype.card ι * ‖D.c x y‖ ^ 2 := by
  rw [norm_sq_eq_re_trace_mul_conjTranspose, envMatrix, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (D.vRows x y), vRows_mul_conjTranspose, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
    ← norm_sq_eq_re_trace_mul_conjTranspose]

theorem norm_sq_ideal (x : σA) (y : σB) (a : Fin 2) :
    ‖D.ideal x y a‖ ^ 2 = Fintype.card ι * ‖D.c x y‖ ^ 2 := by
  have hJ : IsIsometry (D.rowBlock x y a)ᴴ := by
    unfold IsIsometry; rw [conjTranspose_conjTranspose, rowBlock_mul_conjTranspose]
  rw [ideal, hJ.frobNorm_mul_eq, ← D.norm_sq_envMatrix x y,
    norm_sq_eq_re_trace_mul_conjTranspose, norm_sq_eq_re_trace_mul_conjTranspose,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D.phaseDiag a),
    phaseDiag_mul_conjTranspose, Matrix.one_mul]

theorem sum_norm_sq_ideal (a : Fin 2) :
    ∑ x, ∑ y, ‖D.ideal x y a‖ ^ 2 ≤ Fintype.card ι := by
  simp only [norm_sq_ideal, ← Finset.mul_sum]
  calc (Fintype.card ι : ℝ) * ∑ x, ∑ y, ‖D.c x y‖ ^ 2 ≤ Fintype.card ι * 1 := by
        gcongr; exact D.c_sum
    _ = _ := mul_one _

/-- The Gram matrices of the ideal slices. -/
theorem sum_ideal_gram (y : σB) (a : Fin 2) :
    ∑ x, (D.ideal x y a)ᴴ * D.ideal x y a = D.phasedGram y a := by
  have h : ∀ x, (D.ideal x y a)ᴴ * D.ideal x y a =
      (D.phaseDiag a)ᴴ * ((D.envMatrix x y)ᴴ * D.envMatrix x y) * D.phaseDiag a := by
    intro x
    simp only [ideal, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.rowBlock x y a), rowBlock_mul_conjTranspose, Matrix.one_mul]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Matrix.sum_mul, ← Matrix.mul_sum, phasedGram,
    idealGram]

theorem phasedGram_apply (y : σB) (a : Fin 2) (q q' : ι × (ι × εB)) :
    D.phasedGram y a q q' =
      star (ctrlPhase D.z a q.1) * D.idealGram y q q' * ctrlPhase D.z a q'.1 := by
  simp [phasedGram, phaseDiag, diagonal_conjTranspose]

/-- Alice's completeness: the Gram matrix of Bob's side splits over her outcomes. -/
theorem gram_eq (a : Fin 2) (y : σB) :
    (D.bobBlock y)ᴴ * D.bobBlock y =
      ∑ x, (D.α x a * D.bobBlock y)ᴴ * (D.α x a * D.bobBlock y) := by
  have h : ∀ x, (D.α x a * D.bobBlock y)ᴴ * (D.α x a * D.bobBlock y) =
      (D.bobBlock y)ᴴ * ((D.α x a)ᴴ * D.α x a) * D.bobBlock y := by
    intro x; simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun x _ => h x, ← Matrix.sum_mul, ← Matrix.mul_sum, D.α_complete,
    Matrix.mul_one]

theorem norm_sq_bobBlock (y : σB) : ‖D.bobBlock y‖ ^ 2 = ∑ j, ‖D.R * (D.β y j)ᵀ‖ ^ 2 := by
  simp only [frobNorm_sq, bobBlock, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Bob's completeness, transposed. -/
theorem sum_transpose_mul (j : ι) : ∑ y, (D.β y j)ᵀ * ((D.β y j)ᵀ)ᴴ = 1 := by
  have h : ∀ y, (D.β y j)ᵀ * ((D.β y j)ᵀ)ᴴ = ((D.β y j)ᴴ * D.β y j)ᵀ := by
    intro y; rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [Finset.sum_congr rfl fun y _ => h y, ← transpose_sum, D.β_complete]
  simp

theorem sum_norm_sq_bobBlock : ∑ y, ‖D.bobBlock y‖ ^ 2 = Fintype.card ι := by
  simp only [norm_sq_bobBlock]
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ y, ‖D.R * (D.β y j)ᵀ‖ ^ 2 = 1 := by
    intro j
    have hs : ∑ y, D.R * (D.β y j)ᵀ * (D.R * (D.β y j)ᵀ)ᴴ =
        D.R * (∑ y, (D.β y j)ᵀ * ((D.β y j)ᵀ)ᴴ) * D.Rᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    simp only [norm_sq_eq_re_trace_mul_conjTranspose]
    rw [← Complex.re_sum, ← trace_sum, hs, D.sum_transpose_mul, Matrix.mul_one,
      ← norm_sq_eq_re_trace_mul_conjTranspose, D.R_norm, one_pow]
  simp [h]

theorem sum_norm_sq_actual (a : Fin 2) :
    ∑ x, ∑ y, ‖D.α x a * D.bobBlock y‖ ^ 2 = Fintype.card ι := by
  rw [Finset.sum_comm, ← D.sum_norm_sq_bobBlock]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [norm_sq_eq_re_trace_conjTranspose_mul]
  rw [← Complex.re_sum, ← trace_sum, ← D.gram_eq a y]

/-- **Step 2 of the note**: the Gram matrix of Bob's side is close to the
ideal Gram matrix of each control, in trace norm summed over `y`. -/
theorem sum_traceNorm_gram_sub_le (a : Fin 2) :
    ∑ y, traceNorm ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y a) ≤
      2 * Real.sqrt (Fintype.card ι * D.sectorError a) := by
  set s : ℝ := (Fintype.card ι : ℝ)
  have hterm : ∀ y, traceNorm ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y a) ≤
      ∑ x, ‖D.α x a * D.bobBlock y - D.ideal x y a‖ *
        (‖D.α x a * D.bobBlock y‖ + ‖D.ideal x y a‖) := by
    intro y
    rw [D.gram_eq a, ← D.sum_ideal_gram y a, ← Finset.sum_sub_distrib]
    exact (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => traceNorm_gram_sub_le _ _)
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  rw [Finset.sum_comm]
  have hcs := sum_mul_add_le_sqrt (fun q : σA × σB => ‖D.α q.1 a * D.bobBlock q.2 -
      D.ideal q.1 q.2 a‖) (fun q => ‖D.α q.1 a * D.bobBlock q.2‖) (fun q => ‖D.ideal q.1 q.2 a‖)
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  rw [← sectorError, D.sum_norm_sq_actual a]
  have hn : Real.sqrt (∑ x, ∑ y, ‖D.ideal x y a‖ ^ 2) ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (D.sum_norm_sq_ideal a)
  calc Real.sqrt (D.sectorError a) * (Real.sqrt s + Real.sqrt (∑ x, ∑ y, ‖D.ideal x y a‖ ^ 2))
      ≤ Real.sqrt (D.sectorError a) * (Real.sqrt s + Real.sqrt s) := by gcongr
    _ = 2 * Real.sqrt (s * D.sectorError a) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

theorem bobBlock_mul_fourierColumn (F : Matrix ι ι ℂ) (y : σB) (t : ι) :
    D.bobBlock y * fourierColumn (n := ι × εB) F t = D.R * (∑ j, F j t • D.β y j)ᵀ := by
  ext r l
  simp only [Matrix.mul_apply, bobBlock, fourierColumn, of_apply, Fintype.sum_prod_type, transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r' _ => by ring

/-- Bob's instrument on `f_t ⊗ ψ`: the Alice marginals of the outcomes sum to
`R R†` (the first equality of the note's `eq:kyfan`). -/
theorem sum_fourier_gram {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) (t : ι) :
    ∑ y, (D.bobBlock y * fourierColumn (n := ι × εB) F t) * (D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ =
      D.R * D.Rᴴ := by
  set G : σB → Matrix (ι × εB) ρB ℂ := fun y => ∑ j, F j t • D.β y j
  have hcol : ∑ j, star (F j t) * F j t = 1 := by
    have h := congrFun (congrFun hF t) t
    simpa [Matrix.mul_apply] using h
  have hG : ∑ y, (G y)ᴴ * G y = 1 := by
    calc ∑ y, (G y)ᴴ * G y
        = ∑ y, ∑ j, ∑ j', (star (F j t) * F j' t) • ((D.β y j)ᴴ * D.β y j') := by
          simp only [G, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
            Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [mul_comm]
      _ = ∑ j, ∑ j', (star (F j t) * F j' t) • ∑ y, (D.β y j)ᴴ * D.β y j' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j' _ => (Finset.smul_sum ..).symm
      _ = ∑ j, (star (F j t) * F j t) • (1 : Matrix ρB ρB ℂ) := by
          simp only [D.β_complete, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
      _ = 1 := by rw [← Finset.sum_smul, hcol, one_smul]
  have hT : ∑ y, (G y)ᵀ * ((G y)ᵀ)ᴴ = 1 := by
    have h : ∀ y, (G y)ᵀ * ((G y)ᵀ)ᴴ = ((G y)ᴴ * G y)ᵀ := by
      intro y; rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
    rw [Finset.sum_congr rfl fun y _ => h y, ← transpose_sum, hG, transpose_one]
  simp only [D.bobBlock_mul_fourierColumn, conjTranspose_mul]
  calc ∑ y, D.R * (G y)ᵀ * (((G y)ᵀ)ᴴ * D.Rᴴ)
      = D.R * (∑ y, (G y)ᵀ * ((G y)ᵀ)ᴴ) * D.Rᴴ := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = D.R * D.Rᴴ := by rw [hT, Matrix.mul_one]

theorem one_sub_star_mul_ne_zero {j j' : ι} (h : j ≠ j') : 1 - star (D.z j) * D.z j' ≠ 0 := by
  intro h0
  have h1 : star (D.z j) * D.z j' = 1 := (sub_eq_zero.mp h0).symm
  have h2 : D.z j * star (D.z j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', D.z_norm]; simp
  apply h
  apply D.z_injective
  calc D.z j = D.z j * (star (D.z j) * D.z j') := by rw [h1, mul_one]
    _ = (D.z j * star (D.z j)) * D.z j' := by ring
    _ = D.z j' := by rw [h2, one_mul]

/-- **The phase inversion**: in the flat basis
`F`, the ideal Gram matrix of control `0` minus the flat comparison state is a
block contraction of the difference of the ideal Gram matrices of the two
controls. -/
theorem fourier_sub_flat_eq_blockContract {F : Matrix ι ι ℂ}
    (hflat : ∀ j t, ‖F j t‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹) (y : σB) (t : ι) :
    (fourierColumn (n := ι × εB) F t)ᴴ * D.phasedGram y 0 * fourierColumn (n := ι × εB) F t - D.flat y =
      blockContract (phaseWeights F D.z t) (D.phasedGram y 0 - D.phasedGram y 1) := by
  ext l l'
  rw [Matrix.sub_apply, fourierColumn_sandwich_apply, blockContract, of_apply]
  have key : ∀ j j', star (F j t) * F j' t * D.phasedGram y 0 (j, l) (j', l') =
      phaseWeights F D.z t j j' * (D.phasedGram y 0 - D.phasedGram y 1) (j, l) (j', l') +
        if j = j' then ((Fintype.card ι : ℂ))⁻¹ * D.idealGram y (j, l) (j, l') else 0 := by
    intro j j'
    by_cases hj : j = j'
    · subst hj
      have hF := ofReal_norm_sq_eq_star_mul (F j t)
      rw [hflat] at hF
      simp only [phaseWeights, phaseInverse, of_apply, ite_true, mul_zero, zero_mul, zero_add,
        phasedGram_apply, ctrlPhase_zero, star_one, one_mul, mul_one, ← hF]
      push_cast
      rfl
    · have hne := D.one_sub_star_mul_ne_zero hj
      simp only [phaseWeights, phaseInverse, of_apply, Matrix.sub_apply, phasedGram_apply,
        ctrlPhase_zero, ctrlPhase_one, star_one, one_mul, mul_one, hj, ite_false, add_zero]
      field_simp
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [flat, of_apply, Finset.mul_sum]
  ring

theorem weight_nonneg (y : σB) : 0 ≤ D.weight y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_weight : ∑ y, D.weight y = ∑ x, ∑ y, ‖D.c x y‖ ^ 2 := Finset.sum_comm

theorem flat_eq (y : σB) : D.flat y = ((Fintype.card ι : ℂ))⁻¹ •
    ∑ x, ∑ j, (D.c x y * D.vCol x y j)ᴴ * (D.c x y * D.vCol x y j) := by
  ext l l'
  simp only [flat, idealGram, of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply, envMatrix, vRows, vCol]
  congr 1
  exact Finset.sum_comm

/-- `Tr(P G† G) = ‖G P‖²` for an orthogonal projection `P`. -/
theorem re_trace_proj_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (G : Matrix m n ℂ) :
    (P * (Gᴴ * G)).trace.re = ‖G * P‖ ^ 2 := by
  rw [norm_sq_eq_re_trace_mul_conjTranspose]
  congr 1
  calc (P * (Gᴴ * G)).trace = (Gᴴ * G * P).trace := trace_mul_comm _ _
    _ = (G * P * Gᴴ).trace := by rw [Matrix.mul_assoc, trace_mul_comm]
    _ = (G * P * (G * P)ᴴ).trace := by
        rw [conjTranspose_mul, hP.eq, ← Matrix.mul_assoc, Matrix.mul_assoc G P P, hPP]

/-- The flat comparison state is at most `(p_y/s) I` (the note's
`eq:omega-flat`), tested against projections. -/
theorem re_trace_mul_flat_le {P : Matrix (ι × εB) (ι × εB) ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) (y : σB) :
    (P * D.flat y).trace.re ≤ P.trace.re * D.weight y / Fintype.card ι := by
  have hcol : ∀ x, ∑ j, ‖D.vCol x y j * P‖ ^ 2 = P.trace.re := by
    intro x
    simp only [← re_trace_proj_gram hP hPP]
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, D.sum_vCol, Matrix.mul_one]
  have hx : ∀ x, ∑ j, ‖D.c x y * D.vCol x y j * P‖ ^ 2 ≤ ‖D.c x y‖ ^ 2 * P.trace.re := by
    intro x
    rw [← hcol x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_assoc, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (frobNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_le_frobNorm _) (norm_nonneg _))
  have h1 : (P * D.flat y).trace.re =
      (Fintype.card ι : ℝ)⁻¹ * ∑ x, ∑ j, ‖D.c x y * D.vCol x y j * P‖ ^ 2 := by
    rw [flat_eq, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [Matrix.mul_sum, trace_sum]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    simp only [Complex.re_sum, re_trace_proj_gram hP hPP]
  rw [h1, div_eq_inv_mul, weight]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc ∑ x, ∑ j, ‖D.c x y * D.vCol x y j * P‖ ^ 2 ≤ ∑ x, ‖D.c x y‖ ^ 2 * P.trace.re :=
        Finset.sum_le_sum fun x _ => hx x
    _ = P.trace.re * ∑ x, ‖D.c x y‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

theorem trace_flat [Nonempty ι] (y : σB) : (D.flat y).trace.re = D.weight y := by
  have hs : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (D.flat y).trace = ((Fintype.card ι : ℂ))⁻¹ * (D.idealGram y).trace := by
    simp only [trace, diag, flat, of_apply, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type (f := fun q => D.idealGram y q q), Finset.sum_comm]
  have h2 : (D.idealGram y).trace.re = Fintype.card ι * D.weight y := by
    rw [idealGram, trace_sum, Complex.re_sum, weight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← norm_sq_eq_re_trace_conjTranspose_mul, norm_sq_envMatrix]
  rw [h1, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, h2]
  field_simp

/-- Step 4 for one Fourier column `t`. -/
theorem schmidtMass_le_of_column [Nonempty ι] {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) (ℓ : ℕ)
    (t : ι) :
    schmidtMass ℓ D.R ≤ ℓ * (∑ y, D.weight y) / Fintype.card ι + (1 - ∑ y, D.weight y) / 2 +
      (∑ y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y)) / 2 := by
  have hK := schmidtMass_le_sum_of_gram ℓ D.R
    (fun y => D.bobBlock y * fourierColumn (n := ι × εB) F t) (D.sum_fourier_gram hF t)
  have hy := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
    schmidtMass_le_of_proj ℓ (D.bobBlock y * fourierColumn (n := ι × εB) F t) (D.flat y)
      (b := ℓ * D.weight y / Fintype.card ι) fun P hP hPP htr => by
        refine (D.re_trace_mul_flat_le hP hPP y).trans ?_
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right htr (D.weight_nonneg y)
  have htr : ∑ y, ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
      (D.bobBlock y * fourierColumn (n := ι × εB) F t)).trace.re = 1 := by
    simp only [← norm_sq_eq_re_trace_conjTranspose_mul, norm_sq_eq_re_trace_mul_conjTranspose]
    rw [← Complex.re_sum, ← trace_sum, D.sum_fourier_gram hF t,
      ← norm_sq_eq_re_trace_mul_conjTranspose, D.R_norm, one_pow]
  simp only [Finset.sum_add_distrib, D.trace_flat] at hy
  have hd : ∑ y, (ℓ : ℝ) * D.weight y / Fintype.card ι =
      ℓ * (∑ y, D.weight y) / Fintype.card ι := by
    rw [Finset.mul_sum]; simp only [div_eq_mul_inv, Finset.sum_mul]
  have hd2 : ∑ y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y) / 2 =
      (∑ y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y)) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hd3 : ∑ y, (((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t)).trace.re - D.weight y) / 2 =
      (1 - ∑ y, D.weight y) / 2 := by
    rw [← htr, ← Finset.sum_sub_distrib]; simp only [div_eq_mul_inv, Finset.sum_mul]
  linarith

/-- The first part of Step 3: averaged over the Fourier columns, the Gram
matrix of Bob's side is close to the ideal Gram matrix of control `0`. -/
theorem sum_traceNorm_sandwich_le {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1) :
    ∑ t, ∑ y, traceNorm ((fourierColumn (n := ι × εB) F t)ᴴ *
        ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0) * fourierColumn (n := ι × εB) F t) ≤
      2 * Real.sqrt (Fintype.card ι * D.sectorError 0) := by
  set s : ℝ := (Fintype.card ι : ℝ)
  have hF' : F * Fᴴ = 1 := mul_eq_one_comm.mp hF
  set Φ := fourierColumn (n := ι × εB) F
  set M : σA → σB → Matrix (Fin 2 × εA) (ι × (ι × εB)) ℂ := fun x y => D.α x 0 * D.bobBlock y
  set N : σA → σB → Matrix (Fin 2 × εA) (ι × (ι × εB)) ℂ := fun x y => D.ideal x y 0
  have hterm : ∀ t y, traceNorm ((Φ t)ᴴ * ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0) *
      Φ t) ≤ ∑ x, ‖(M x y - N x y) * Φ t‖ * (‖M x y * Φ t‖ + ‖N x y * Φ t‖) := by
    intro t y
    have he : (Φ t)ᴴ * ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0) * Φ t =
        ∑ x, ((M x y * Φ t)ᴴ * (M x y * Φ t) - (N x y * Φ t)ᴴ * (N x y * Φ t)) := by
      rw [D.gram_eq 0, ← D.sum_ideal_gram y 0, ← Finset.sum_sub_distrib, Matrix.mul_sum,
        Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [M, N, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [he]
    refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Matrix.sub_mul]
    exact traceNorm_gram_sub_le _ _
  refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => hterm t y).trans ?_
  have hswap : ∀ G : ι → σB → σA → ℝ, ∑ t, ∑ y, ∑ x, G t y x = ∑ t, ∑ x, ∑ y, G t y x :=
    fun G => Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hswap]
  have hcs := sum_mul_add_le_sqrt
    (fun q : ι × (σA × σB) => ‖(M q.2.1 q.2.2 - N q.2.1 q.2.2) * Φ q.1‖)
    (fun q => ‖M q.2.1 q.2.2 * Φ q.1‖) (fun q => ‖N q.2.1 q.2.2 * Φ q.1‖)
  simp only [Fintype.sum_prod_type] at hcs
  refine hcs.trans ?_
  rw [sum_comm₃ (fun t x y => ‖(M x y - N x y) * Φ t‖ ^ 2),
    sum_comm₃ (fun t x y => ‖M x y * Φ t‖ ^ 2), sum_comm₃ (fun t x y => ‖N x y * Φ t‖ ^ 2)]
  simp only [Φ, sum_norm_sq_mul_fourierColumn hF']
  rw [← sectorError]
  have hm : ∑ x, ∑ y, ‖M x y‖ ^ 2 = s := D.sum_norm_sq_actual 0
  have hn : Real.sqrt (∑ x, ∑ y, ‖N x y‖ ^ 2) ≤ Real.sqrt s :=
    Real.sqrt_le_sqrt (D.sum_norm_sq_ideal 0)
  rw [hm]
  calc Real.sqrt (D.sectorError 0) * (Real.sqrt s + Real.sqrt (∑ x, ∑ y, ‖N x y‖ ^ 2))
      ≤ Real.sqrt (D.sectorError 0) * (Real.sqrt s + Real.sqrt s) := by gcongr
    _ = 2 * Real.sqrt (s * D.sectorError 0) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- **The tail inequality in matrix form.** For a flat unitary `F`,
`s Λ_ℓ(R) ≤ ℓ p + s (1 − p)/2 + (1 + κ) √(s e₀) + κ √(s e₁)`, where
`p = ∑ ‖c_{xy}‖²`, `κ = ‖T(W)‖_∞` and `e_a = sectorError a`. -/
theorem mul_schmidtMass_le [Nonempty ι] {F : Matrix ι ι ℂ} (hF : Fᴴ * F = 1)
    (hflat : ∀ j t, ‖F j t‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹) (ℓ : ℕ) :
    Fintype.card ι * schmidtMass ℓ D.R ≤
      ℓ * (∑ y, D.weight y) + Fintype.card ι * (1 - ∑ y, D.weight y) / 2 +
        (1 + phaseKappa D.z) * Real.sqrt (Fintype.card ι * D.sectorError 0) +
          phaseKappa D.z * Real.sqrt (Fintype.card ι * D.sectorError 1) := by
  have hs : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hκ : 0 ≤ phaseKappa D.z := phaseKappa_nonneg _
  have hτ : ∀ t y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y) ≤
      traceNorm ((fourierColumn (n := ι × εB) F t)ᴴ *
          ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0) * fourierColumn (n := ι × εB) F t) +
        phaseKappa D.z / Fintype.card ι *
          (traceNorm ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 1) +
            traceNorm ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0)) := by
    intro t y
    have he : (D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y =
        (fourierColumn (n := ι × εB) F t)ᴴ * ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0) *
          fourierColumn (n := ι × εB) F t +
          blockContract (phaseWeights F D.z t) (D.phasedGram y 0 - D.phasedGram y 1) := by
      rw [← D.fourier_sub_flat_eq_blockContract hflat y t]
      simp only [conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have hd : D.phasedGram y 0 - D.phasedGram y 1 =
        ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 1) -
          ((D.bobBlock y)ᴴ * D.bobBlock y - D.phasedGram y 0) := by abel
    rw [he]
    refine (traceNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (traceNorm_blockContract_le _ _).trans ?_
    rw [hd]
    exact mul_le_mul (opNorm_phaseWeights_le hflat D.z t) (traceNorm_sub_le _ _)
      (traceNorm_nonneg _) (div_nonneg hκ hs.le)
  have hsum : ∑ t, ∑ y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y) ≤
      2 * Real.sqrt (Fintype.card ι * D.sectorError 0) + phaseKappa D.z *
        (2 * Real.sqrt (Fintype.card ι * D.sectorError 1) +
          2 * Real.sqrt (Fintype.card ι * D.sectorError 0)) := by
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun y _ => hτ t y).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have h0 := D.sum_traceNorm_sandwich_le hF
    have h12 := mul_le_mul_of_nonneg_left (add_le_add (D.sum_traceNorm_gram_sub_le 1)
      (D.sum_traceNorm_gram_sub_le 0)) hκ
    have hκs : ∀ B1 B0 : ℝ, phaseKappa D.z / Fintype.card ι *
        ((Fintype.card ι : ℝ) * B1 + (Fintype.card ι : ℝ) * B0) = phaseKappa D.z * (B1 + B0) := by
      intro B1 B0; field_simp
    rw [hκs]
    linarith
  have hcol := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => D.schmidtMass_le_of_column hF ℓ t
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hcol
  have hd : ∑ t : ι, (∑ y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y)) / 2 =
      (∑ t, ∑ y, traceNorm ((D.bobBlock y * fourierColumn (n := ι × εB) F t)ᴴ *
        (D.bobBlock y * fourierColumn (n := ι × εB) F t) - D.flat y)) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hid : (Fintype.card ι : ℝ) * (ℓ * (∑ y, D.weight y) / Fintype.card ι +
      (1 - ∑ y, D.weight y) / 2) =
      ℓ * (∑ y, D.weight y) + Fintype.card ι * (1 - ∑ y, D.weight y) / 2 := by
    field_simp
  linarith

/-- The overlap of the ideal with the actual slices, in matrix form: Alice's
rows of the correction, a stack of slices `M j`, and Bob's phased rows give the
diagonal of the corrected branches. -/
theorem rowBlock_stack_apply (x : σA) (y : σB) (a : Fin 2)
    (M : ι → Matrix (Fin 2 × εA) (ι × εB) ℂ) (u : εA) (v : εB) :
    (D.rowBlock x y a * (of fun k (q : ι × (ι × εB)) => M q.1 k q.2) *
        (D.vRows x y * D.phaseDiag a)ᴴ) u v =
      ∑ j, star (ctrlPhase D.z a j) * (D.W x y * M j * (D.V x y)ᵀ) (a, u) (j, v) := by
  simp only [Matrix.mul_apply, rowBlock, vRows, phaseDiag, of_apply, conjTranspose_apply,
    diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, star_mul', star_star, transpose_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ =>
    Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring

theorem alpha_mul_bobBlock (x : σA) (y : σB) (a : Fin 2) :
    D.α x a * D.bobBlock y =
      of fun k (q : ι × (ι × εB)) => (D.α x a * D.R * (D.β y q.1)ᵀ) k q.2 := by
  ext k q
  simp only [of_apply]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, bobBlock, of_apply]

/-- The overlap of an ideal slice with the actual slice. -/
theorem frobInner_ideal (x : σA) (y : σB) (a : Fin 2) :
    frobInner (D.ideal x y a) (D.α x a * D.bobBlock y) = ∑ u, ∑ v, star (D.c x y u v) *
      ∑ j, star (ctrlPhase D.z a j) *
        (D.W x y * (D.α x a * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (a, u) (j, v) := by
  rw [ideal, frobInner_mul_left, conjTranspose_conjTranspose, envMatrix, Matrix.mul_assoc,
    frobInner_mul_right', alpha_mul_bobBlock]
  simp only [frobInner]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact D.rowBlock_stack_apply x y a (fun j => D.α x a * D.R * (D.β y j)ᵀ) u v

/-- **The error identity.** If `c_{xy}` is the normalized overlap of the
corrected branch with `C(W)`, the two sector errors add up to `2s (1 − p)`. -/
theorem sectorError_add (hc : ∀ x y u v, D.c x y u v = ((2 * Fintype.card ι : ℕ) : ℂ)⁻¹ *
      ∑ a, ∑ j, star (ctrlPhase D.z a j) *
        (D.W x y * (D.α x a * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (a, u) (j, v)) :
    D.sectorError 0 + D.sectorError 1 =
      2 * Fintype.card ι * (1 - ∑ x, ∑ y, ‖D.c x y‖ ^ 2) := by
  set s : ℝ := (Fintype.card ι : ℝ)
  have hexp : ∀ a, D.sectorError a = s + s * (∑ x, ∑ y, ‖D.c x y‖ ^ 2) -
      2 * ∑ x, ∑ y, (frobInner (D.ideal x y a) (D.α x a * D.bobBlock y)).re := by
    intro a
    have h1 : ∀ x y, ‖D.α x a * D.bobBlock y - D.ideal x y a‖ ^ 2 =
        ‖D.α x a * D.bobBlock y‖ ^ 2 + s * ‖D.c x y‖ ^ 2 -
          2 * (frobInner (D.ideal x y a) (D.α x a * D.bobBlock y)).re := fun x y => by
      rw [frobNorm_sub_sq, norm_sq_ideal]
    simp only [sectorError, h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      D.sum_norm_sq_actual a]
    rfl
  have hre : ∀ x y, (frobInner (D.ideal x y 0) (D.α x 0 * D.bobBlock y)).re +
      (frobInner (D.ideal x y 1) (D.α x 1 * D.bobBlock y)).re = 2 * s * ‖D.c x y‖ ^ 2 := by
    intro x y
    rw [← Complex.add_re, D.frobInner_ideal, D.frobInner_ideal, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [s]
    · have hN : ((2 * Fintype.card ι : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := Fintype.card_pos (α := ι); omega)
      have hS : ∀ u v, ∑ j, (star (ctrlPhase D.z 0 j) *
            (D.W x y * (D.α x 0 * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (0, u) (j, v) +
          star (ctrlPhase D.z 1 j) *
            (D.W x y * (D.α x 1 * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (1, u) (j, v)) =
          ((2 * Fintype.card ι : ℕ) : ℂ) * D.c x y u v := by
        intro u v
        rw [Finset.sum_add_distrib, hc x y u v, Fin.sum_univ_two]; field_simp
      have hterm : ∀ u v, star (D.c x y u v) * ∑ j, (star (ctrlPhase D.z 0 j) *
            (D.W x y * (D.α x 0 * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (0, u) (j, v) +
          star (ctrlPhase D.z 1 j) *
            (D.W x y * (D.α x 1 * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (1, u) (j, v)) =
          ((2 * (Fintype.card ι : ℝ) * ‖D.c x y u v‖ ^ 2 : ℝ) : ℂ) := by
        intro u v
        rw [hS u v, mul_left_comm, ← ofReal_norm_sq_eq_star_mul]
        push_cast
        ring
      simp only [hterm, Complex.re_sum, Complex.ofReal_re, ← Finset.mul_sum, frobNorm_sq]
      rfl
  rw [hexp, hexp]
  have := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hre x y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  linarith

end TailData

section Protocol

/-- The unitary score is additive over finite sums of channels. -/
theorem scoreU_sum {κ ι' n' : Type*} [Fintype κ] [Fintype ι'] [DecidableEq ι'] [Fintype n']
    (U : Matrix κ ι' ℂ) (𝒩 : n' → Matrix ι' ι' ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    scoreU U (∑ k, 𝒩 k) = ∑ k, scoreU U (𝒩 k) := by
  simpa using scoreU_sum_smul U (fun _ => 1) 𝒩

/-- A finite Kraus instrument on a nonempty input has an outcome. -/
theorem nonempty_outcome_of_instrument {ι' κ σ ε : Type*} [Fintype ι'] [Fintype κ]
    [Fintype σ] [Fintype ε] [DecidableEq ι'] [Nonempty ι']
    (I : FiniteKrausInstrument ι' κ σ ε) : Nonempty σ := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨i⟩ := ‹Nonempty ι'›
  have := congrFun (congrFun I.normalized i) i
  simp at this

variable {ι ρA ρB κA κB σA σB ηA ηB εA εB : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB]
  [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
  [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol (Fin 2) ι ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2) ι εA εB)
  (z : ι → ℂ)

/-- The environment matrix of the overlap of branch `(x, e, y, f)` with `C(W)`:
`c_{uv} = ⟨C(W), K_{xyef}^{uv}⟩_F / (2s)`. -/
noncomputable def branchCoeff (x : σA) (e : ηA) (y : σB) (f : ηB) : Matrix εA εB ℂ :=
  of fun u v => ((2 * Fintype.card ι : ℕ) : ℂ)⁻¹ * ∑ a, ∑ j, star (ctrlPhase z a j) *
    P.branchAmplitude x y e f ((a, u), (j, v)) (a, j)

omit [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB] [DecidableEq εA]
  [DecidableEq εB] in
/-- The Choi fidelity with `C(W)` is the total weight of the branch overlaps. -/
theorem scoreU_eq_sum_branchCoeff :
    scoreU (binaryControlledDiag z) P.operationalChannel =
      ∑ x, ∑ e, ∑ y, ∑ f, ‖branchCoeff P z x e y f‖ ^ 2 := by
  rw [FiniteClassicalProtocol.operationalChannel, scoreU_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [scoreU_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [scoreU_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [scoreU_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [scoreU_channelOf, Fintype.sum_prod_type, frobNorm_sq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.normSq_eq_norm_sq, Fintype.card_prod, Fintype.card_fin]
  congr 2
  simp only [branchCoeff, of_apply]
  congr 1
  simp only [frobInner, binaryControlledDiag, sliceAt, of_apply, submatrix_apply,
    outputRegroup_apply, id, diagonal_apply, apply_ite star, star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_prod_type]

theorem scoreU_le_one_of_protocol [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1) :
    scoreU (binaryControlledDiag z) P.operationalChannel ≤ 1 := by
  rw [← P.coherentProtocol_operationalChannel]
  exact scoreU_le_one (isIsometry_binaryControlledDiag hz)
    (P.coherentProtocol.isIsometry_globalIsometry.submatrix_equiv
      (outputRegroup _ _ _ _) (Equiv.refl _))

/-- The tail data of a protocol, with the decoders written as unitaries after a
fixed isometric embedding (the note's Step 1). -/
theorem exists_tailData [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1) (hinj : Function.Injective z) :
    ∃ D : TailData ρA ρB (σA × ηA) (σB × ηB) ι εA εB,
      D.R = resourceMatrix P.resource ∧ D.z = z ∧
      (∀ x y, D.c x y = branchCoeff P z x.1 x.2 y.1 y.2) ∧
      (∀ x y u v, D.c x y u v = ((2 * Fintype.card ι : ℕ) : ℂ)⁻¹ *
        ∑ a, ∑ j, star (ctrlPhase D.z a j) *
          (D.W x y * (D.α x a * D.R * (D.β y j)ᵀ) * (D.V x y)ᵀ) (a, u) (j, v)) := by
  have hρ : Nonempty (ρA × ρB) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := P.resource_unit
    simp [IsUnitVector] at this
  obtain ⟨⟨r₀, r₀'⟩⟩ := hρ
  have : Nonempty (Fin 2 × ρA) := ⟨(0, r₀)⟩
  have : Nonempty (ι × ρB) := ⟨(Classical.arbitrary ι, r₀')⟩
  obtain ⟨x₀⟩ := nonempty_outcome_of_instrument P.instrumentA
  obtain ⟨y₀⟩ := nonempty_outcome_of_instrument P.instrumentB
  have hcA := card_le_of_isIsometry (P.decA_isometry x₀ y₀)
  have hcB := card_le_of_isIsometry (P.decB_isometry x₀ y₀)
  choose WA hWA using fun x y => exists_unitary_mul_eq hcA (P.decA_isometry x y)
  choose WB hWB using fun x y => exists_unitary_mul_eq hcB (P.decB_isometry x y)
  set JA := canonicalInclusion hcA
  set JB := canonicalInclusion hcB
  have hJA : JAᴴ * JA = 1 := isIsometry_canonicalInclusion hcA
  have hJB : JBᴴ * JB = 1 := isIsometry_canonicalInclusion hcB
  have hK : ∀ x e y f a j, WA x y * (JA * instrSliceA P x e a * resourceMatrix P.resource *
      (JB * instrSliceB P y f j)ᵀ) * (WB x y)ᵀ =
      P.decA x y * (instrSliceA P x e a * resourceMatrix P.resource *
        (instrSliceB P y f j)ᵀ) * (P.decB x y)ᵀ := by
    intro x e y f a j
    rw [← (hWA x y).2, ← (hWB x y).2]
    simp only [transpose_mul, Matrix.mul_assoc]
  refine ⟨{
    R := resourceMatrix P.resource
    α := fun x a => JA * instrSliceA P x.1 x.2 a
    β := fun y j => JB * instrSliceB P y.1 y.2 j
    W := fun x y => WA x.1 y.1
    V := fun x y => WB x.1 y.1
    c := fun x y => branchCoeff P z x.1 x.2 y.1 y.2
    z := z
    R_norm := (isUnitVector_iff_norm_resourceMatrix _).mp P.resource_unit
    α_complete := fun a => ?_
    β_complete := fun j j' => ?_
    W_unitary := fun x y => (hWA x.1 y.1).1
    V_unitary := fun x y => (hWB x.1 y.1).1
    c_sum := ?_
    z_norm := hz
    z_injective := hinj }, rfl, rfl, fun _ _ => rfl, fun x y u v => ?_⟩
  · simp only [Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc JAᴴ, hJA, Matrix.one_mul]
    simpa using sum_instrSliceA_mul P a a
  · simp only [Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc JBᴴ, hJB, Matrix.one_mul]
    exact sum_instrSliceB_mul P j j'
  · have h := scoreU_le_one_of_protocol P z hz
    rw [scoreU_eq_sum_branchCoeff] at h
    simpa only [Fintype.sum_prod_type, Finset.sum_comm (γ := σB)] using h
  · simp only [branchCoeff, of_apply, hK, ← branchAmplitude_eq_instrSlices]

end Protocol

section Tail

variable {ι ρA ρB κA κB σA σB ηA ηB εA εB : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB]
  [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
  [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol (Fin 2) ι ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2) ι εA εB)
  (z : ι → ℂ)

/-- The matrix form of the tail lemma for a protocol, with `p` its Choi
fidelity: `s Λ_ℓ ≤ ℓ p + s(1 − p)/2 + (1 + κ) √(s e₀) + κ √(s e₁)` with
`e₀ + e₁ = 2s(1 − p)`. -/
theorem exists_sectorErrors [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1) (hinj : Function.Injective z)
    (ℓ : ℕ) :
    ∃ e₀ e₁ : ℝ, 0 ≤ e₀ ∧ 0 ≤ e₁ ∧
      e₀ + e₁ = 2 * Fintype.card ι * (1 - scoreU (binaryControlledDiag z) P.operationalChannel) ∧
      Fintype.card ι * schmidtMass ℓ (resourceMatrix P.resource) ≤
        ℓ * scoreU (binaryControlledDiag z) P.operationalChannel +
          Fintype.card ι * (1 - scoreU (binaryControlledDiag z) P.operationalChannel) / 2 +
            (1 + phaseKappa z) * Real.sqrt (Fintype.card ι * e₀) +
              phaseKappa z * Real.sqrt (Fintype.card ι * e₁) := by
  obtain ⟨D, hR, hz', hc, hc'⟩ := exists_tailData P z hz hinj
  obtain ⟨F, hF, hflat⟩ := NLQC.Math.exists_flat_unitary ι
  have hscore : ∑ x, ∑ y, ‖D.c x y‖ ^ 2 =
      scoreU (binaryControlledDiag z) P.operationalChannel := by
    rw [scoreU_eq_sum_branchCoeff]
    simp only [hc, Fintype.sum_prod_type]
  refine ⟨D.sectorError 0, D.sectorError 1,
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _,
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _, ?_, ?_⟩
  · rw [D.sectorError_add hc', hscore]
  · have h := D.mul_schmidtMass_le hF hflat ℓ
    rw [D.sum_weight, hscore, hR, hz'] at h
    exact h

/-- **The sharp tail bound**: with Choi infidelity `δ`,
`Λ_ℓ ≤ ℓ (1 − δ)/s + δ/2 + √((1 + κ)² + κ²) √(2δ)`. For small `δ` the leading
error term is `c(W) √δ / √2`, a factor `√2` below the note's. -/
theorem schmidtMass_le_tail_sharp [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1)
    (hinj : Function.Injective z) (ℓ : ℕ) :
    schmidtMass ℓ (resourceMatrix P.resource) ≤
      ℓ * (1 - choiInfidelity (binaryControlledDiag z) P.operationalChannel) / Fintype.card ι +
        choiInfidelity (binaryControlledDiag z) P.operationalChannel / 2 +
          Real.sqrt ((1 + phaseKappa z) ^ 2 + phaseKappa z ^ 2) *
            Real.sqrt (2 * choiInfidelity (binaryControlledDiag z) P.operationalChannel) := by
  obtain ⟨e₀, e₁, h₀, h₁, hsum, h⟩ := exists_sectorErrors P z hz hinj ℓ
  have := tail_arith_sharp (Nat.cast_pos.mpr Fintype.card_pos) h₀ h₁ hsum h
  unfold choiInfidelity
  simpa only [sub_sub_cancel] using this

/-- **[note, `lem:tail`].** For an LOSCC protocol with a pure resource (any
Kraus labels and decoder environments): if the eigenvalues `z` of `W` are
distinct and of unit modulus, the top-`ℓ` mass of the squared Schmidt
coefficients of the resource is at most `ℓ/s + c(W) √δ`, with `δ` the Choi
infidelity of the implemented channel with `C(W)`. -/
theorem schmidtMass_le_tail [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1) (hinj : Function.Injective z)
    (ℓ : ℕ) :
    schmidtMass ℓ (resourceMatrix P.resource) ≤
      ℓ / Fintype.card ι + tailConstant z *
        Real.sqrt (choiInfidelity (binaryControlledDiag z) P.operationalChannel) := by
  obtain ⟨e₀, e₁, h₀, h₁, hsum, h⟩ := exists_sectorErrors P z hz hinj ℓ
  obtain ⟨D, -, -, hc, -⟩ := exists_tailData P z hz hinj
  have hp0 : 0 ≤ scoreU (binaryControlledDiag z) P.operationalChannel := by
    rw [scoreU_eq_sum_branchCoeff]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := tail_arith (Nat.cast_pos.mpr Fintype.card_pos) (phaseKappa_nonneg z) hp0
    (scoreU_le_one_of_protocol P z hz) (Nat.cast_nonneg ℓ) h₀ h₁ hsum h
  unfold tailConstant choiInfidelity
  linarith [this]

end Tail

/-- **[note, `lem:tail`] proved** for every pure-resource LOSCC protocol in the
full finite model. -/
theorem schmidtTailBound : SchmidtTailBound := by
  intro s z hz hinj ρA ρB κA κB σA σB ηA ηB εA εB _ _ _ _ _ _ _ _ _ _ _ _ _ _ P ℓ
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · -- no target inputs: the Choi score vanishes and `c(W) ≥ 2`
    have hscore : scoreU (binaryControlledDiag z) P.operationalChannel = 0 := by
      simp [scoreU]
    have hm : schmidtMass ℓ (resourceMatrix P.resource) ≤ 1 := by
      calc schmidtMass ℓ (resourceMatrix P.resource)
          ≤ ∑ i, schmidtWeights (resourceMatrix P.resource) i :=
            topWeightMass_le_sum _ _ (schmidtWeights_nonneg _)
        _ = 1 := by
            rw [sum_schmidtWeights,
              (isUnitVector_iff_norm_resourceMatrix _).mp P.resource_unit, one_pow]
    have h2 := two_le_tailConstant z
    simp only [choiInfidelity, hscore, sub_zero, Real.sqrt_one, mul_one, CharP.cast_eq_zero,
      div_zero, zero_add]
    linarith
  · have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    simpa using schmidtMass_le_tail P z hz hinj ℓ

section Entropy

variable {ι ρA ρB κA κB σA σB ηA ηB εA εB : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype σA] [Fintype σB]
  [Fintype ηA] [Fintype ηB] [Fintype εA] [Fintype εB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB]
  [DecidableEq σA] [DecidableEq σB] [DecidableEq ηA] [DecidableEq ηB]
  [DecidableEq εA] [DecidableEq εB]
  (P : FiniteClassicalProtocol (Fin 2) ι ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2) ι εA εB)
  (z : ι → ℂ)

/-- **A robust entropy bound** from the tail lemma at `ℓ = 1`: every Schmidt
weight is at most `1/s + c(W) √δ`, so the resource entropy is at least
`−log₂(1/s + c(W) √δ) = log₂ s − log₂(1 + s c(W) √δ)`. At `δ = 0` this is
Gonzales–Chitambar's Theorem 3 for every distinct unit-modulus spectrum. -/
theorem neg_logb_le_resourceEntropy_of_tail [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1)
    (hinj : Function.Injective z) :
    -Real.logb 2 (1 / Fintype.card ι + tailConstant z *
        Real.sqrt (choiInfidelity (binaryControlledDiag z) P.operationalChannel)) ≤
      resourceEntropy P.resource := by
  set b := 1 / (Fintype.card ι : ℝ) + tailConstant z *
    Real.sqrt (choiInfidelity (binaryControlledDiag z) P.operationalChannel)
  have hw : ∀ i, schmidtWeights (resourceMatrix P.resource) i ≤ 1 / b⁻¹ := by
    intro i
    rw [one_div, inv_inv]
    calc schmidtWeights (resourceMatrix P.resource) i
        = ∑ k ∈ {i}, schmidtWeights (resourceMatrix P.resource) k := by simp
      _ ≤ schmidtMass 1 (resourceMatrix P.resource) :=
          sum_le_topWeightMass _ (by simp)
      _ ≤ b := by
          have h := schmidtMass_le_tail P z hz hinj 1
          rwa [Nat.cast_one] at h
  have h := logb_le_resourceEntropy P.resource_unit hw
  rwa [Real.logb_inv] at h

/-- **Entropy from the tail lemma**: for every `K`
with `2^K ≤ s`, the resource entropy is at least `K (1 − c(W) √δ) − 2` bits.
With `K = ⌊log₂ s⌋` this is `log₂ s − O(1)` once `c(W) √δ` is small, uniformly in
the resource dimension. -/
theorem entropy_ge_of_tail [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1) (hinj : Function.Injective z)
    {K : ℕ} (hK : (2 : ℝ) ^ K ≤ Fintype.card ι) :
    K * (1 - tailConstant z *
        Real.sqrt (choiInfidelity (binaryControlledDiag z) P.operationalChannel)) - 2 ≤
      resourceEntropy P.resource := by
  refine NLQC.Math.ge_of_tails_bits (schmidtWeights_nonneg _)
    (sum_schmidtWeights_resourceMatrix P.resource_unit) (fun T => ?_) hK
  calc ∑ i ∈ T, schmidtWeights (resourceMatrix P.resource) i
      ≤ schmidtMass T.card (resourceMatrix P.resource) := sum_le_topWeightMass _ le_rfl
    _ ≤ _ := schmidtMass_le_tail P z hz hinj T.card

/-- `entropy_ge_of_tail` at `K = ⌊log₂ s⌋`. -/
theorem entropy_ge_log_of_tail [Nonempty ι] (hz : ∀ j, ‖z j‖ = 1)
    (hinj : Function.Injective z) :
    Nat.log 2 (Fintype.card ι) * (1 - tailConstant z *
        Real.sqrt (choiInfidelity (binaryControlledDiag z) P.operationalChannel)) - 2 ≤
      resourceEntropy P.resource :=
  entropy_ge_of_tail P z hz hinj (by
    exact_mod_cast Nat.pow_log_le_self 2 Fintype.card_ne_zero)

end Entropy

end NLQC.Core
