module

public import NLQC.Math.PrettyGoodMeasurement
public import NLQC.Core.Models.ClassicalCommunication.FiniteInstruments
public import NLQC.Core.Unitaries.UnitaryError
public import NLQC.Core.Channels.ChannelAlgebra
public import NLQC.Core.Models.ChoiMetrics

@[expose] public section

/-!
# A Heisenberg-limited lower bound on program dimension
-/

namespace NLQC.Core

open Matrix
open scoped Kronecker

variable {β K : Type} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- Appending a program state: `X ↦ X ⊗ ρ`. -/
def tensorRight (ρ : Matrix K K ℂ) : Matrix β β ℂ →ₗ[ℂ] Matrix (β × K) (β × K) ℂ where
  toFun X := X ⊗ₖ ρ
  map_add' X Y := add_kronecker X Y ρ
  map_smul' c X := smul_kronecker c X ρ

omit [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K] in
@[simp] theorem tensorRight_apply (ρ : Matrix K K ℂ) (X : Matrix β β ℂ) :
    tensorRight ρ X = X ⊗ₖ ρ := rfl

end NLQC.Core

namespace NLQC.Core.ProgramLower

open Matrix NLQC NLQC.Math
open scoped ComplexOrder Kronecker

variable {ι P E : Type} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [Fintype E]

/-- `Jψ = 𝟙 ⊗ |ψ⟩ : ℂ^ι → ℂ^ι ⊗ ℂ^P`. -/
def programColumn (ψ : P → ℂ) : Matrix (ι × P) ι ℂ :=
  Matrix.of fun q x => if q.1 = x then ψ q.2 else 0

omit [Fintype P] [DecidableEq P] [Fintype E] in
theorem programColumn_mul_mul_conjTranspose (ψ : P → ℂ) (X : Matrix ι ι ℂ) :
    programColumn ψ * X * (programColumn ψ)ᴴ = X ⊗ₖ vecMulVec ψ (star ψ) := by
  ext q r
  simp only [programColumn, Matrix.mul_apply, of_apply, conjTranspose_apply, kroneckerMap_apply,
    vecMulVec_apply, Pi.star_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, apply_ite (star : ℂ → ℂ), star_zero, mul_ite, mul_zero]
  ring

omit [DecidableEq P] in
/-- A processor applied to a pure program is the channel of `F Jψ`. -/
theorem channelOf_comp_tensorRight (F : Matrix (ι × E) (ι × P) ℂ) (ψ : P → ℂ) :
    (channelOf F).comp (tensorRight (vecMulVec ψ (star ψ))) = channelOf (F * programColumn ψ) := by
  ext X : 1
  simp only [LinearMap.comp_apply, tensorRight_apply, channelOf_apply]
  rw [← programColumn_mul_mul_conjTranspose, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq P] [Fintype E] in
theorem programColumn_conj_mul (ψ φ : P → ℂ) :
    (programColumn (ι := ι) ψ)ᴴ * programColumn φ = (star ψ ⬝ᵥ φ) • (1 : Matrix ι ι ℂ) := by
  ext x y
  simp only [programColumn, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp
    · simp [h]
  · intro k _ hk; simp [hk]
  · simp

/-- `U ⊗ |e⟩ : ℂ^ι → ℂ^ι ⊗ ℂ^E`. -/
def tensorVec (U : Matrix ι ι ℂ) (e : E → ℂ) : Matrix (ι × E) ι ℂ :=
  Matrix.of fun q x => U q.1 x * e q.2

/-- The environment vector `e = d⁻¹ ⟨U, A_e⟩_F` of `A` against the target `U`. -/
noncomputable def envVec (U : Matrix ι ι ℂ) (A : Matrix (ι × E) ι ℂ) : E → ℂ :=
  fun e => (Fintype.card ι : ℂ)⁻¹ * frobInner U (sliceAt A e)

theorem sum_normSq_envVec (U : Matrix ι ι ℂ) (A : Matrix (ι × E) ι ℂ) :
    ∑ e, Complex.normSq (envVec U A e) = scoreU U (channelOf A) := by
  rw [scoreU_channelOf]; rfl

omit [Fintype ι] in
/-- Column sums of squares of an isometry are one. -/
theorem sum_normSq_isometry_col {κ : Type} [Fintype κ] {A : Matrix κ ι ℂ} (hA : IsIsometry A)
    (x : ι) : ∑ q, Complex.normSq (A q x) = 1 := by
  have h := congrFun (congrFun hA x) x
  simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at h
  have : (∑ q, (Complex.normSq (A q x) : ℂ)) = 1 := by
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  exact_mod_cast this

/-- **Stinespring closeness** (step 2): `‖A - U ⊗ e‖²_F = d (1 - q_U(channelOf A))`. -/
theorem sum_normSq_sub_tensorVec [Nonempty ι] {A : Matrix (ι × E) ι ℂ} (hA : IsIsometry A)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    ∑ q, ∑ x, Complex.normSq ((A - tensorVec U (envVec U A)) q x) =
      Fintype.card ι * (1 - scoreU U (channelOf A)) := by
  set e := envVec U A with he
  set s := scoreU U (channelOf A) with hs
  have hUiso : IsIsometry U := by
    unfold IsIsometry; rw [← Matrix.star_eq_conjTranspose]; exact (mem_unitaryGroup_iff'.mp hU)
  have hA2 : ∑ q, ∑ x, Complex.normSq (A q x) = Fintype.card ι := by
    rw [Finset.sum_comm]; simp [sum_normSq_isometry_col hA]
  have hU2 : ∑ k, ∑ x, Complex.normSq (U k x) = Fintype.card ι := by
    rw [Finset.sum_comm]; simp [sum_normSq_isometry_col hUiso]
  have he2 : ∑ i, Complex.normSq (e i) = s := sum_normSq_envVec U A
  have hB2 : ∑ q, ∑ x, Complex.normSq (tensorVec U e q x) = Fintype.card ι * s := by
    simp only [tensorVec, of_apply, Complex.normSq_mul, Fintype.sum_prod_type]
    rw [← hU2, ← he2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hfrob : ∀ i, ∑ k, ∑ x, star (U k x) * A (k, i) x = (Fintype.card ι : ℂ) * e i := fun i => by
    rw [he, envVec, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, frobInner]
    rfl
  have hAB : ∑ q, ∑ x, (A q x * (starRingEnd ℂ) (tensorVec U e q x)).re =
      Fintype.card ι * s := by
    have h1 : ∑ q, ∑ x, A q x * (starRingEnd ℂ) (tensorVec U e q x) =
        ∑ i, (starRingEnd ℂ) (e i) * ((Fintype.card ι : ℂ) * e i) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hfrob i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [tensorVec, of_apply, map_mul, Complex.star_def]
      ring
    have h2 : (∑ i, (starRingEnd ℂ) (e i) * ((Fintype.card ι : ℂ) * e i)).re =
        Fintype.card ι * s := by
      rw [← he2, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← h2, ← h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.re_sum]
  have hexp : ∀ q x, Complex.normSq ((A - tensorVec U e) q x) = Complex.normSq (A q x) +
      Complex.normSq (tensorVec U e q x) - 2 * (A q x * (starRingEnd ℂ) (tensorVec U e q x)).re :=
    fun q x => by rw [Matrix.sub_apply, Complex.normSq_sub]
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA2, hB2,
    hAB]
  ring

omit [DecidableEq ι] [Fintype ι] [Fintype P] [DecidableEq P] [Fintype E] in
/-- Cauchy–Schwarz in `ℂ^κ`. -/
theorem norm_sum_star_mul_le {κ : Type} [Fintype κ] (a b : κ → ℂ) :
    ‖∑ q, star (a q) * b q‖ ≤
      √(∑ q, Complex.normSq (a q)) * √(∑ q, Complex.normSq (b q)) := by
  have h1 : ‖∑ q, star (a q) * b q‖ ≤ ∑ q, ‖a q‖ * ‖b q‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => by
      rw [norm_mul, norm_star]))
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun q => ‖a q‖) (fun q => ‖b q‖)
  simp only [← Complex.normSq_eq_norm_sq] at h2
  exact h1.trans h2

theorem isIsometry_mul_programColumn {F : Matrix (ι × E) (ι × P) ℂ} (hF : IsIsometry F)
    {ψ : P → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : IsIsometry (F * programColumn ψ) := by
  unfold IsIsometry at *
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul,
    programColumn_conj_mul, hψ, one_smul]

/-- The Gram relation `(F Jψ)†(F Jφ) = ⟨ψ, φ⟩ 𝟙`. -/
theorem programColumn_gram {F : Matrix (ι × E) (ι × P) ℂ} (hF : IsIsometry F) (ψ φ : P → ℂ) :
    (F * programColumn (ι := ι) ψ)ᴴ * (F * programColumn φ) =
      (star ψ ⬝ᵥ φ) • (1 : Matrix ι ι ℂ) := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul,
    programColumn_conj_mul]

omit [DecidableEq ι] in
theorem tensorVec_gram (U V : Matrix ι ι ℂ) (e f : E → ℂ) (x y : ι) :
    ((tensorVec U e)ᴴ * tensorVec V f) x y = (star e ⬝ᵥ f) * (Uᴴ * V) x y := by
  simp only [tensorVec, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type,
    dotProduct, Pi.star_apply, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Approximate no-programming, pairwise** (step 3). If programs `ψ, φ` realize `U, V` with
unitary infidelity at most `ε`, then `|⟨ψ, φ⟩| · |W_bb - W_aa| ≤ 4 √(d ε)` for `W = U†V`. -/
theorem norm_inner_mul_le [Nonempty ι] {F : Matrix (ι × E) (ι × P) ℂ} (hF : IsIsometry F)
    {ψ φ : P → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) {U V : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) {ε : ℝ}
    (hεU : 1 - scoreU U (channelOf (F * programColumn ψ)) ≤ ε)
    (hεV : 1 - scoreU V (channelOf (F * programColumn φ)) ≤ ε) (a b : ι) :
    ‖star ψ ⬝ᵥ φ‖ * ‖(Uᴴ * V) b b - (Uᴴ * V) a a‖ ≤ 4 * √(Fintype.card ι * ε) := by
  set A := F * programColumn (ι := ι) ψ
  set B := F * programColumn (ι := ι) φ
  have hA : IsIsometry A := isIsometry_mul_programColumn hF hψ
  have hB : IsIsometry B := isIsometry_mul_programColumn hF hφ
  set TU := tensorVec U (envVec U A)
  set TV := tensorVec V (envVec V B)
  set g := star ψ ⬝ᵥ φ
  set h := star (envVec U A) ⬝ᵥ envVec V B
  set W := Uᴴ * V
  set d : ℝ := (Fintype.card ι : ℝ)
  have hUiso : IsIsometry U := by
    unfold IsIsometry; rw [← Matrix.star_eq_conjTranspose]; exact (mem_unitaryGroup_iff'.mp hU)
  have hViso : IsIsometry V := by
    unfold IsIsometry; rw [← Matrix.star_eq_conjTranspose]; exact (mem_unitaryGroup_iff'.mp hV)
  -- the two Frobenius estimates
  have hdA := sum_normSq_sub_tensorVec hA hU
  have hdB := sum_normSq_sub_tensorVec hB hV
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hcolA : ∀ x, ∑ q, Complex.normSq ((A - TU) q x) ≤ d * ε := fun x => by
    have : ∑ q, Complex.normSq ((A - TU) q x) ≤ ∑ q, ∑ x', Complex.normSq ((A - TU) q x') :=
      Finset.sum_le_sum fun q _ => Finset.single_le_sum (f := fun x' =>
        Complex.normSq ((A - TU) q x')) (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
    rw [hdA] at this
    exact this.trans (mul_le_mul_of_nonneg_left hεU hd0)
  have hcolB : ∀ x, ∑ q, Complex.normSq ((B - TV) q x) ≤ d * ε := fun x => by
    have : ∑ q, Complex.normSq ((B - TV) q x) ≤ ∑ q, ∑ x', Complex.normSq ((B - TV) q x') :=
      Finset.sum_le_sum fun q _ => Finset.single_le_sum (f := fun x' =>
        Complex.normSq ((B - TV) q x')) (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
    rw [hdB] at this
    exact this.trans (mul_le_mul_of_nonneg_left hεV hd0)
  have hsU : scoreU U (channelOf A) ≤ 1 := by
    have : 0 ≤ d * (1 - scoreU U (channelOf A)) := by
      rw [← hdA]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Complex.normSq_nonneg _
    have hd1 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hcolTU : ∀ x, ∑ q, Complex.normSq (TU q x) ≤ 1 := fun x => by
    simp only [TU, tensorVec, of_apply, Complex.normSq_mul, Fintype.sum_prod_type]
    rw [← Finset.sum_mul_sum, sum_normSq_isometry_col hUiso x, sum_normSq_envVec, one_mul]
    exact hsU
  have hsplit : Aᴴ * B - TUᴴ * TV = (A - TU)ᴴ * B + TUᴴ * (B - TV) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hΔ : ∀ x, ‖g - h * W x x‖ ≤ 2 * √(d * ε) := fun x => by
    have e1 : g - h * W x x = (Aᴴ * B - TUᴴ * TV) x x := by
      rw [Matrix.sub_apply, programColumn_gram hF ψ φ, tensorVec_gram]
      simp [g, h, W]
    rw [e1, hsplit, Matrix.add_apply]
    have t1 : ‖((A - TU)ᴴ * B) x x‖ ≤ √(d * ε) := by
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply]
      refine (norm_sum_star_mul_le (fun q => (A - TU) q x) (fun q => B q x)).trans ?_
      rw [sum_normSq_isometry_col hB x, Real.sqrt_one, mul_one]
      exact Real.sqrt_le_sqrt (hcolA x)
    have t2 : ‖(TUᴴ * (B - TV)) x x‖ ≤ √(d * ε) := by
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply]
      refine (norm_sum_star_mul_le (fun q => TU q x) (fun q => (B - TV) q x)).trans ?_
      calc √(∑ q, Complex.normSq (TU q x)) * √(∑ q, Complex.normSq ((B - TV) q x))
          ≤ 1 * √(d * ε) := by
            gcongr
            · exact Real.sqrt_le_one.mpr (hcolTU x)
            · exact hcolB x
        _ = √(d * ε) := one_mul _
    calc ‖((A - TU)ᴴ * B) x x + (TUᴴ * (B - TV)) x x‖
        ≤ ‖((A - TU)ᴴ * B) x x‖ + ‖(TUᴴ * (B - TV)) x x‖ := norm_add_le _ _
      _ ≤ 2 * √(d * ε) := by linarith
  have hW : ∀ x, ‖W x x‖ ≤ 1 := fun x => by
    simp only [W, Matrix.mul_apply, conjTranspose_apply]
    refine (norm_sum_star_mul_le (fun k => U k x) (fun k => V k x)).trans ?_
    rw [sum_normSq_isometry_col hUiso x, sum_normSq_isometry_col hViso x, Real.sqrt_one, one_mul]
  have key : g * (W b b - W a a) = W b b * (g - h * W a a) - W a a * (g - h * W b b) := by ring
  calc ‖g‖ * ‖W b b - W a a‖ = ‖W b b * (g - h * W a a) - W a a * (g - h * W b b)‖ := by
        rw [← key, norm_mul]
    _ ≤ ‖W b b‖ * ‖g - h * W a a‖ + ‖W a a‖ * ‖g - h * W b b‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_sub_le _ _
    _ ≤ 1 * (2 * √(d * ε)) + 1 * (2 * √(d * ε)) := by
        gcongr
        · exact hW b
        · exact hΔ a
        · exact hW a
        · exact hΔ b
    _ = 4 * √(d * ε) := by ring

omit [DecidableEq ι] [Fintype ι] [DecidableEq P] [Fintype E] in
/-- **Gram–rank bound** (step 4): `M` unit vectors fixed by a projection `Π` satisfy
`M² ≤ Tr Π · ∑_{jk} |⟨ψⱼ, ψₖ⟩|²`. -/
theorem sq_card_le_trace_mul {M : ℕ} (ψ : Fin M → P → ℂ) (hψ : ∀ j, star (ψ j) ⬝ᵥ ψ j = 1)
    {Pi : Matrix P P ℂ} (hPi : Pi.IsHermitian) (hPP : Pi * Pi = Pi)
    (hfix : ∀ j, Pi *ᵥ ψ j = ψ j) :
    (M : ℝ) ^ 2 ≤ (trace Pi).re * ∑ j, ∑ k, Complex.normSq (star (ψ j) ⬝ᵥ ψ k) := by
  set A := ∑ j, vecMulVec (ψ j) (star (ψ j)) with hAdef
  have hAh : Aᴴ = A := by
    rw [hAdef, conjTranspose_sum]
    simp [conjTranspose_vecMulVec]
  have hPA : Pi * A = A := by
    rw [hAdef, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_vecMulVec, hfix]
  have htrA : trace A = M := by
    simp only [hAdef, trace_sum, trace_vecMulVec]
    simp [dotProduct_comm (ψ _), hψ]
  have htrAA : (trace (A * Aᴴ)).re = ∑ j, ∑ k, Complex.normSq (star (ψ j) ⬝ᵥ ψ k) := by
    rw [hAh, hAdef, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
    have hc : ψ j ⬝ᵥ star (ψ k) = star (star (ψ j) ⬝ᵥ ψ k) := by
      rw [star_dotProduct, star_star, dotProduct_comm]
    rw [hc, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hcs := norm_trace_mul_sq_le Pi A
  rw [hPA, htrA, hPi.eq, hPP, htrAA] at hcs
  simpa using hcs

/-- `∑_{t=1}^{m} 1/t² ≤ 2`. -/
theorem sum_Icc_inv_sq_le_two (m : ℕ) : ∑ t ∈ Finset.Icc 1 m, 1 / (t : ℝ) ^ 2 ≤ 2 := by
  have key : ∀ m : ℕ, ∑ t ∈ Finset.Icc 1 (m + 1), 1 / (t : ℝ) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < n + 1 := by positivity
      have e : 1 / ((↑(n + 1 + 1) : ℝ)) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((↑(n + 1) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at e ⊢
      linarith
  rcases m with _ | m
  · simp
  · have := key m
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- `∑_{k < n, k ≠ j} 1/(k - j)² ≤ 4`. -/
theorem sum_inv_sq_sub_le_four (n j : ℕ) :
    ∑ k ∈ (Finset.range n).filter (· ≠ j), 1 / ((k : ℝ) - j) ^ 2 ≤ 4 := by
  set f : ℕ → ℝ := fun k => 1 / ((k : ℝ) - j) ^ 2
  set S₁ := (Finset.range n).filter (· < j)
  set S₂ := (Finset.range n).filter (j < ·)
  have hsplit : (Finset.range n).filter (· ≠ j) = S₁ ∪ S₂ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, S₁, S₂]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_filter, S₁, S₂] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ S₁, f k ≤ 2 := by
    have hinj : Set.InjOn (fun k => j - k) S₁ := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S₁] at hx hy
      simp only at hxy; omega
    have himg : ∑ k ∈ S₁, f k = ∑ t ∈ S₁.image (fun k => j - k), 1 / (t : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, S₁] at hk
      simp only [f]
      rw [Nat.cast_sub hk.2.le]
      ring
    rw [himg]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (sum_Icc_inv_sq_le_two j)
    intro t ht
    simp only [Finset.mem_image, Finset.mem_filter, S₁] at ht
    obtain ⟨k, ⟨_, hk⟩, rfl⟩ := ht
    simp only [Finset.mem_Icc]; omega
  have h2 : ∑ k ∈ S₂, f k ≤ 2 := by
    have hinj : Set.InjOn (fun k => k - j) S₂ := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, S₂] at hx hy
      simp only at hxy; omega
    have himg : ∑ k ∈ S₂, f k = ∑ t ∈ S₂.image (fun k => k - j), 1 / (t : ℝ) ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, S₂] at hk
      simp only [f]
      rw [Nat.cast_sub hk.2.le]
    rw [himg]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      (sum_Icc_inv_sq_le_two n)
    intro t ht
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, S₂] at ht
    obtain ⟨k, ⟨hk1, hk⟩, rfl⟩ := ht
    simp only [Finset.mem_Icc]; omega
  linarith

/-! ### The one-parameter family `S_t = diag(e^{-it}, e^{it})` -/

/-- `S_t = diag(e^{-it}, e^{it})` on the basis states `a, b`, identity elsewhere; a special
unitary for `a ≠ b` (`phaseSU_mem_specialUnitaryGroup`). -/
noncomputable def phaseSU (a b : ι) (t : ℝ) : Matrix ι ι ℂ :=
  diagonal fun x => if x = a then Complex.exp (-(t * Complex.I))
    else if x = b then Complex.exp (t * Complex.I) else 1

omit [Fintype ι] in
theorem phaseSU_apply_a (a b : ι) (t : ℝ) :
    phaseSU a b t a a = Complex.exp (-(t * Complex.I)) := by
  simp [phaseSU]

omit [Fintype ι] in
theorem phaseSU_apply_b {a b : ι} (hab : a ≠ b) (t : ℝ) :
    phaseSU a b t b b = Complex.exp (t * Complex.I) := by
  simp [phaseSU, Ne.symm hab]

theorem phaseSU_mem_unitaryGroup (a b : ι) (t : ℝ) : phaseSU a b t ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff', phaseSU, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp [← Complex.exp_conj, ← Complex.exp_add, Complex.conj_ofReal]

theorem phaseSU_mem_specialUnitaryGroup {a b : ι} (hab : a ≠ b) (t : ℝ) :
    phaseSU a b t ∈ specialUnitaryGroup ι ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨phaseSU_mem_unitaryGroup a b t, ?_⟩
  rw [phaseSU, det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
  have hrest : ∏ x ∈ (Finset.univ.erase a).erase b, (if x = a then Complex.exp (-(t * Complex.I))
      else if x = b then Complex.exp (t * Complex.I) else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    simp only [Finset.mem_erase] at hx
    simp [hx.1, hx.2.1]
  rw [hrest]
  simp [Ne.symm hab, ← Complex.exp_add]

theorem phaseSU_gram_sub {a b : ι} (hab : a ≠ b) (s t : ℝ) :
    ‖((phaseSU a b s)ᴴ * phaseSU a b t) b b - ((phaseSU a b s)ᴴ * phaseSU a b t) a a‖ =
      2 * |Real.sin (t - s)| := by
  have hdiag : ∀ x, ((phaseSU a b s)ᴴ * phaseSU a b t) x x =
      star (phaseSU a b s x x) * phaseSU a b t x x := fun x => by
    simp [phaseSU, diagonal_conjTranspose]
  rw [hdiag, hdiag, phaseSU_apply_a, phaseSU_apply_a, phaseSU_apply_b hab,
    phaseSU_apply_b hab, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  have e1 : (starRingEnd ℂ) ((s : ℂ) * Complex.I) + t * Complex.I =
      ((t - s : ℝ) : ℂ) * Complex.I := by
    simp [Complex.conj_ofReal]; ring
  have e2 : (starRingEnd ℂ) (-((s : ℂ) * Complex.I)) + -(t * Complex.I) =
      -(((t - s : ℝ) : ℂ) * Complex.I) := by
    simp [Complex.conj_ofReal]; ring
  rw [e1, e2, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  have : (Real.cos (t - s) : ℂ) + (Real.sin (t - s) : ℂ) * Complex.I -
      ((Real.cos (t - s) : ℂ) + ((-Real.sin (t - s) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin (t - s) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_two]

/-- `|sin x| ≥ 2|x|/π` for `|x| ≤ π/2` (Jordan). -/
theorem two_div_pi_mul_abs_le_abs_sin {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    2 / Real.pi * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin h hx
  · rw [abs_of_nonpos h] at hx ⊢
    have h' : 0 ≤ -x := by linarith
    have := Real.mul_le_sin h' hx
    rw [Real.sin_neg] at this
    rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [Real.pi_pos]))]
    linarith

/-- **Heisenberg-limited program lower bound** (core form). Let `F` be a Stinespring isometry
of the processor and let unit programs `ψ_t` realize `S_t = diag(e^{-it}, e^{it})` within
normalized diamond error `ε > 0` for every `t`. Then every projection `Π` fixing all programs has
`Tr Π ≥ 1/(8√(dε)) - 1/2`. -/
theorem le_trace_of_phase_programs_stine [Nonempty ι] [DecidableEq E] {a b : ι} (hab : a ≠ b)
    {F : Matrix (ι × E) (ι × P) ℂ} (hF : IsIsometry F) (ψ : ℝ → P → ℂ)
    (hψ : ∀ t, star (ψ t) ⬝ᵥ ψ t = 1) {Pi : Matrix P P ℂ} (hPi : Pi.IsHermitian)
    (hPP : Pi * Pi = Pi) (hfix : ∀ t, Pi *ᵥ ψ t = ψ t) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ∀ t, diamondError (channelOf (F * programColumn (ψ t))) (adConj (phaseSU a b t)) ≤ ε) :
    1 / (8 * √(Fintype.card ι * ε)) - 1 / 2 ≤ (trace Pi).re := by
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set r : ℝ := √(d * ε) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hd0 hε0)
  have hrr : r * r = d * ε := Real.mul_self_sqrt (mul_pos hd0 hε0).le
  have hPpsd : Pi.PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose Pi
    rwa [hPi.eq, hPP] at h
  have htr0 : 0 ≤ (trace Pi).re := re_trace_nonneg_of_posSemidef hPpsd
  set M : ℕ := ⌊1 / (4 * r)⌋₊ with hM
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · -- `1/(4r) < 1`, so the bound is negative
    have hlt : 1 / (4 * r) < 1 := by
      have := Nat.lt_floor_add_one (1 / (4 * r))
      rw [← hM, hM0] at this; simpa using this
    have : 1 / (8 * r) - 1 / 2 ≤ 0 := by
      have e : 1 / (8 * r) = (1 / (4 * r)) / 2 := by field_simp; ring
      rw [e]; linarith
    linarith
  -- the family `t_j = j π/(2M)`
  set h : ℝ := Real.pi / (2 * M) with hh
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hh0 : 0 < h := by positivity
  have hMle : (M : ℝ) ≤ 1 / (4 * r) := Nat.floor_le (by positivity)
  have hMsq : 16 * (d * ε) * (M : ℝ) ^ 2 ≤ 1 := by
    rw [← hrr]
    have : (M : ℝ) * (4 * r) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hMle; exact hMle
    have h2 := mul_le_mul this this (by positivity) zero_le_one
    nlinarith [h2]
  set φ : Fin M → P → ℂ := fun j => ψ ((j : ℝ) * h)
  have hscore : ∀ t, 1 - scoreU (phaseSU a b t) (channelOf (F * programColumn (ψ t))) ≤ ε :=
    fun t => (one_sub_scoreU_channelOf_le_diamondError
      (by unfold IsIsometry; rw [← Matrix.star_eq_conjTranspose]
          exact mem_unitaryGroup_iff'.mp (phaseSU_mem_unitaryGroup a b t))
      (isIsometry_mul_programColumn hF (hψ t))).trans (hε t)
  -- pairwise overlaps
  have hpair : ∀ j k : Fin M, j ≠ k →
      Complex.normSq (star (φ j) ⬝ᵥ φ k) ≤ 4 * (d * ε) * M ^ 2 / ((k : ℝ) - j) ^ 2 := by
    intro j k hjk
    have hjk' : ((k : ℝ) - j) ≠ 0 := by
      intro h0; apply hjk; ext; exact_mod_cast (sub_eq_zero.mp h0).symm
    have hb := norm_inner_mul_le hF (hψ _) (hψ _) (phaseSU_mem_unitaryGroup a b ((j : ℝ) * h))
      (phaseSU_mem_unitaryGroup a b ((k : ℝ) * h)) (hscore _) (hscore _) a b
    rw [phaseSU_gram_sub hab] at hb
    have hk : (k : ℝ) < M := by exact_mod_cast k.2
    have hj : (j : ℝ) < M := by exact_mod_cast j.2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have habsM : |(k : ℝ) - j| ≤ M := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hsub : |(k : ℝ) * h - j * h| = |(k : ℝ) - j| * h := by
      rw [← sub_mul, abs_mul, abs_of_pos hh0]
    have hΔ : |(k : ℝ) * h - j * h| ≤ Real.pi / 2 := by
      rw [hsub]
      calc |(k : ℝ) - j| * h ≤ M * h := by gcongr
        _ = Real.pi / 2 := by rw [hh]; field_simp
    have hsin := two_div_pi_mul_abs_le_abs_sin hΔ
    rw [hsub, hh] at hsin
    -- `‖⟨φⱼ, φₖ⟩‖ · 2|k - j|/M ≤ 4 r`
    have hlow : 2 * |(k : ℝ) - j| / M ≤ 2 * |Real.sin ((k : ℝ) * h - j * h)| := by
      have e : 2 / Real.pi * (|(k : ℝ) - j| * (Real.pi / (2 * M))) = |(k : ℝ) - j| / M := by
        field_simp
      rw [e] at hsin
      calc 2 * |(k : ℝ) - j| / M = 2 * (|(k : ℝ) - j| / M) := by ring
        _ ≤ _ := by gcongr
    have hg0 : 0 ≤ ‖star (φ j) ⬝ᵥ φ k‖ := norm_nonneg _
    have hkey : ‖star (φ j) ⬝ᵥ φ k‖ * (2 * |(k : ℝ) - j| / M) ≤ 4 * r :=
      (mul_le_mul_of_nonneg_left hlow hg0).trans hb
    have habs : 0 < |(k : ℝ) - j| := abs_pos.mpr hjk'
    have hnorm : ‖star (φ j) ⬝ᵥ φ k‖ ≤ 2 * r * M / |(k : ℝ) - j| := by
      rw [le_div_iff₀ habs]
      have e : ‖star (φ j) ⬝ᵥ φ k‖ * (2 * |(k : ℝ) - j| / M) * M =
          2 * (‖star (φ j) ⬝ᵥ φ k‖ * |(k : ℝ) - j|) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hkey hMr.le]
    rw [Complex.normSq_eq_norm_sq]
    calc ‖star (φ j) ⬝ᵥ φ k‖ ^ 2 ≤ (2 * r * M / |(k : ℝ) - j|) ^ 2 := by gcongr
      _ = 4 * (r * r) * M ^ 2 / ((k : ℝ) - j) ^ 2 := by rw [div_pow, sq_abs]; ring
      _ = 4 * (d * ε) * M ^ 2 / ((k : ℝ) - j) ^ 2 := by rw [hrr]
  -- the Gram sum
  have hrow : ∀ j : Fin M, ∑ k, Complex.normSq (star (φ j) ⬝ᵥ φ k) ≤
      1 + 4 * (d * ε) * M ^ 2 * 4 := by
    intro j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hψ, map_one]
    have hsum : ∑ k ∈ Finset.univ.erase j, Complex.normSq (star (φ j) ⬝ᵥ φ k) ≤
        4 * (d * ε) * M ^ 2 * ∑ k ∈ Finset.univ.erase j, 1 / ((k : ℝ) - j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have := hpair j k (Finset.ne_of_mem_erase hk).symm
      rwa [mul_one_div]
    have hfour : ∑ k ∈ Finset.univ.erase j, 1 / ((k : ℝ) - j) ^ 2 ≤ 4 := by
      have e : ∑ k ∈ Finset.univ.erase j, 1 / ((k : ℝ) - j) ^ 2 =
          ∑ k ∈ (Finset.range M).filter (· ≠ (j : ℕ)), 1 / ((k : ℝ) - (j : ℕ)) ^ 2 := by
        rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range
          (fun k => if k ≠ (j : ℕ) then 1 / ((k : ℝ) - (j : ℕ)) ^ 2 else 0)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        have : (k : ℕ) ≠ j := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
        simp [this]
      rw [e]
      exact sum_inv_sq_sub_le_four M j
    have hc : 0 ≤ 4 * (d * ε) * (M : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hfour hc]
  have hgram := sq_card_le_trace_mul φ (fun j => hψ _) hPi hPP (fun j => hfix _)
  have htot : ∑ j : Fin M, ∑ k, Complex.normSq (star (φ j) ⬝ᵥ φ k) ≤
      M * (1 + 4 * (d * ε) * M ^ 2 * 4) := by
    calc ∑ j : Fin M, ∑ k, Complex.normSq (star (φ j) ⬝ᵥ φ k)
        ≤ ∑ _j : Fin M, (1 + 4 * (d * ε) * M ^ 2 * 4) := Finset.sum_le_sum fun j _ => hrow j
      _ = M * (1 + 4 * (d * ε) * M ^ 2 * 4) := by simp; ring
  have h2 : (M : ℝ) ^ 2 ≤ (trace Pi).re * (M * 2) := by
    refine hgram.trans (mul_le_mul_of_nonneg_left (htot.trans ?_) htr0)
    have : 1 + 4 * (d * ε) * (M : ℝ) ^ 2 * 4 ≤ 2 := by linarith
    nlinarith
  have hM2 : (M : ℝ) ≤ 2 * (trace Pi).re := by nlinarith
  have hfl : 1 / (4 * r) < M + 1 := by rw [hM]; exact Nat.lt_floor_add_one _
  have e : 1 / (8 * r) = (1 / (4 * r)) / 2 := by field_simp; ring
  show 1 / (8 * r) - 1 / 2 ≤ (trace Pi).re
  rw [e]
  linarith

/-- **Heisenberg-limited program lower bound for the family `S_t`.** A fixed channel
`C : M(ℂ^ι ⊗ ℂ^P) → M(ℂ^ι)` that realizes every `S_t = diag(e^{-it}, e^{it})` (`a ≠ b`) within
normalized diamond error `ε > 0` on unit programs `ψ_t` needs `Tr Π ≥ 1/(8√(dε)) - 1/2` for every
projection `Π` fixing all programs (in particular `d_P = dim span{ψ_t}`). -/
theorem le_trace_of_phase_programs [Nonempty ι] {a b : ι} (hab : a ≠ b)
    {C : Matrix (ι × P) (ι × P) ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hC : IsChannel C) (ψ : ℝ → P → ℂ)
    (hψ : ∀ t, star (ψ t) ⬝ᵥ ψ t = 1) {Pi : Matrix P P ℂ} (hPi : Pi.IsHermitian)
    (hPP : Pi * Pi = Pi) (hfix : ∀ t, Pi *ᵥ ψ t = ψ t) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ∀ t, diamondError (C.comp (tensorRight (vecMulVec (ψ t) (star (ψ t)))))
      (adConj (phaseSU a b t)) ≤ ε) :
    1 / (8 * √(Fintype.card ι * ε)) - 1 / 2 ≤ (trace Pi).re := by
  obtain ⟨n, F, hF, rfl⟩ := hC
  refine le_trace_of_phase_programs_stine hab hF ψ hψ hPi hPP hfix hε0 fun t => ?_
  rw [← channelOf_comp_tensorRight]
  exact hε t

/-- **Logarithmic form.** For `0 < ε ≤ 1/(64 d)`:
`log₂ Tr Π ≥ ½ log₂(1/ε) - ½ log₂ d - 4`. -/
theorem logb_trace_ge_of_phase_programs [Nonempty ι] {a b : ι} (hab : a ≠ b)
    {C : Matrix (ι × P) (ι × P) ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hC : IsChannel C) (ψ : ℝ → P → ℂ)
    (hψ : ∀ t, star (ψ t) ⬝ᵥ ψ t = 1) {Pi : Matrix P P ℂ} (hPi : Pi.IsHermitian)
    (hPP : Pi * Pi = Pi) (hfix : ∀ t, Pi *ᵥ ψ t = ψ t) {ε : ℝ} (hε0 : 0 < ε)
    (hεd : ε ≤ 1 / (64 * Fintype.card ι))
    (hε : ∀ t, diamondError (C.comp (tensorRight (vecMulVec (ψ t) (star (ψ t)))))
      (adConj (phaseSU a b t)) ≤ ε) :
    Real.logb 2 (1 / ε) / 2 - Real.logb 2 (Fintype.card ι) / 2 - 4 ≤
      Real.logb 2 (trace Pi).re := by
  have h := le_trace_of_phase_programs hab hC ψ hψ hPi hPP hfix hε0 hε
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set r : ℝ := √(d * ε) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hd0 hε0)
  have hr8 : 8 * r ≤ 1 := by
    have : d * ε ≤ 1 / 64 := by
      rw [le_div_iff₀ (by positivity)] at hεd ⊢
      nlinarith
    have : r ≤ 1 / 8 := by
      rw [hr, Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  have hlow : 1 / (16 * r) ≤ (trace Pi).re := by
    have : 1 / (16 * r) ≤ 1 / (8 * r) - 1 / 2 := by
      rw [div_sub' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hpos : 0 < 1 / (16 * r) := by positivity
  have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hlow
  refine le_trans (le_of_eq ?_) hmono
  have e2 : Real.logb 2 (1 / (16 * r)) = -4 - Real.logb 2 r := by
    rw [one_div, Real.logb_inv, Real.logb_mul (by norm_num) hr0.ne',
      show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have e3 : Real.logb 2 r = (Real.logb 2 d + Real.logb 2 ε) / 2 := by
    simp only [Real.logb, hr]
    rw [Real.log_sqrt (mul_pos hd0 hε0).le, Real.log_mul hd0.ne' hε0.ne']
    ring
  have e4 : Real.logb 2 (1 / ε) = -Real.logb 2 ε := by rw [one_div, Real.logb_inv]
  rw [e2, e3, e4]
  ring

end NLQC.Core.ProgramLower
