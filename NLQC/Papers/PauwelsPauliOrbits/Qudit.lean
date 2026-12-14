module

public import NLQC.Papers.PauwelsPauliOrbits.Localizability

@[expose] public section

/-!
# Pauwels et al.: higher dimensions, the Czartowski et al. bases
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math Complex

variable {d : ℕ} [NeZero d]

/-- `(X^p Z^q v)(t) = χ(q (t - p)) v(t - p)`. -/
theorem weylOp_mulVec_apply (p q : ZMod d) (v : ZMod d → ℂ) (t : ZMod d) :
    (weylOp d p q *ᵥ v) t = ZMod.stdAddChar (q * (t - p)) * v (t - p) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (t - p)]
  · simp [weylOp]
  · intro y _ hy
    have : ¬ t = y + p := fun h => hy (by rw [h]; abel)
    simp [weylOp, this]
  · simp

theorem weylOp_norm (p q : ZMod d) (φ : ZMod d → ℂ) :
    star (weylOp d p q *ᵥ φ) ⬝ᵥ (weylOp d p q *ᵥ φ) = star φ ⬝ᵥ φ := by
  rw [star_mulVec_dotProduct_mulVec, (mem_unitaryGroup_iff').mp
    (isMonomialUnitary_weylOp d p q).mem_unitaryGroup, one_mulVec]

/-- `Φ⁺_d = d^{-1/2} Σ_j |j j⟩`. -/
noncomputable def phiPlus (d : ℕ) [NeZero d] : (Fin 2 → ZMod d) → ℂ := fun x =>
  if x 0 = x 1 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0

/-- **The Czartowski et al. vectors** `ψ_{j,k} = A φ_{j,k} ⊗ φ_{j,k}^* - B Φ⁺_d`. -/
noncomputable def czartowskiVec (φ : ZMod d → ℂ) (A B : ℂ) (s : ZMod d × ZMod d) :
    (Fin 2 → ZMod d) → ℂ := fun x =>
  A * ((weylOp d s.1 s.2 *ᵥ φ) (x 0) * star ((weylOp d s.1 s.2 *ᵥ φ) (x 1))) - B * phiPlus d x

omit [NeZero d] in
theorem zPart_one (g : Fin 2 → ZMod d) : zPart d 1 g = ![g 0, -g 0] := by
  funext j
  fin_cases j <;>
    simp [zPart, dropLast, vecMul, dotProduct, diffMat, Fin.sum_univ_two]

/-- **`eq:czartowski-orbit`**: `U_{(k, j)} ψ_{0,0} = (X^j Z^k ⊗ (X^j Z^k)^*) ψ_{0,0} = ψ_{j,k}`. -/
theorem tetraOp_mulVec_czartowskiVec (φ : ZMod d → ℂ) (A B : ℂ) (g : Fin 2 → ZMod d) :
    tetraOp d 1 g *ᵥ czartowskiVec φ A B (0, 0) = czartowskiVec φ A B (g 1, g 0) := by
  have hW0 : weylOp d 0 0 = 1 := by
    ext i j
    simp [weylOp, Matrix.one_apply]
  funext x
  rw [tetraOp_eq, piWeyl_mulVec_apply, zPart_one, show (Fin.last 1 : Fin (1 + 1)) = 1 from rfl]
  simp only [czartowskiVec, hW0, one_mulVec, weylOp_mulVec_apply]
  have hdot : ![g 0, -g 0] ⬝ᵥ (x - fun _ => g 1) = g 0 * (x 0 - g 1) - g 0 * (x 1 - g 1) := by
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [hdot]
  simp only [Pi.sub_apply]
  have hphi : phiPlus d (x - fun _ => g 1) = phiPlus d x := by
    simp only [phiPlus, Pi.sub_apply, sub_left_inj]
  rw [hphi, mul_sub]
  congr 1
  · rw [sub_eq_add_neg, AddChar.map_add_eq_mul, star_mul', FourierMonomial.star_stdAddChar]
    ring
  · simp only [phiPlus]
    split_ifs with h
    · rw [h, sub_self, AddChar.map_zero_eq_one, one_mul]
    · simp

theorem sum_pairs (f : (Fin 2 → ZMod d) → ℂ) : ∑ x, f x = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv (ZMod d)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Inner products**: `⟨ψ_s, ψ_t⟩ = A² |⟨φ_s, φ_t⟩|² - 2 (A/√d) Re B + |B|²`. -/
theorem inner_czartowskiVec {φ : ZMod d → ℂ} (hφ : star φ ⬝ᵥ φ = 1) (A : ℝ) (B : ℂ)
    (s t : ZMod d × ZMod d) :
    star (czartowskiVec φ A B s) ⬝ᵥ czartowskiVec φ A B t =
      ((A ^ 2 * Complex.normSq (star (weylOp d s.1 s.2 *ᵥ φ) ⬝ᵥ (weylOp d t.1 t.2 *ᵥ φ)) -
        2 * (A / Real.sqrt d) * B.re + Complex.normSq B : ℝ) : ℂ) := by
  set u := weylOp d s.1 s.2 *ᵥ φ
  set v := weylOp d t.1 t.2 *ᵥ φ
  have hu : star u ⬝ᵥ u = 1 := by rw [weylOp_norm, hφ]
  have hv : star v ⬝ᵥ v = 1 := by rw [weylOp_norm, hφ]
  have hd : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hdd : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = d := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    push_cast
    ring
  -- the four sums
  have h1 : ∑ x : Fin 2 → ZMod d, star (u (x 0) * star (u (x 1))) * (v (x 0) * star (v (x 1))) =
      (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) := by
    rw [sum_pairs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct,
      star_sum, Finset.sum_mul_sum, Pi.star_apply, star_mul', star_star]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : ∑ x : Fin 2 → ZMod d, star (u (x 0) * star (u (x 1))) * phiPlus d x =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
    rw [sum_pairs]
    simp only [phiPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul]
    have : ∑ a, star (u a * star (u a)) = 1 := by
      rw [← hu, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul', star_star, Pi.star_apply, mul_comm]
    rw [this, one_mul]
  have h3 : ∑ x : Fin 2 → ZMod d, star (phiPlus d x) * (v (x 0) * star (v (x 1))) =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
    rw [sum_pairs]
    simp only [phiPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      apply_ite star, star_zero, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have : ∑ a, v a * (starRingEnd ℂ) (v a) = 1 := by
      rw [← hv, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def]
    rw [this, mul_one]
  have h4 : ∑ x : Fin 2 → ZMod d, star (phiPlus d x) * phiPlus d x = 1 := by
    rw [sum_pairs]
    simp only [phiPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Complex.star_def, map_inv₀,
      Complex.conj_ofReal]
    rw [← mul_inv, hdd]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  -- expand
  have hexp : star (czartowskiVec φ A B s) ⬝ᵥ czartowskiVec φ A B t =
      (A : ℂ) ^ 2 * ∑ x : Fin 2 → ZMod d, star (u (x 0) * star (u (x 1))) *
        (v (x 0) * star (v (x 1))) -
      (A : ℂ) * B * ∑ x : Fin 2 → ZMod d, star (u (x 0) * star (u (x 1))) * phiPlus d x -
      (A : ℂ) * star B * ∑ x : Fin 2 → ZMod d, star (phiPlus d x) * (v (x 0) * star (v (x 1))) +
      star B * B * ∑ x : Fin 2 → ZMod d, star (phiPlus d x) * phiPlus d x := by
    simp only [dotProduct, czartowskiVec, Pi.star_apply, star_sub, star_mul', Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [u, v]
    ring
  rw [hexp, h1, h2, h3, h4]
  have hnorm : (star u ⬝ᵥ v) * star (star u ⬝ᵥ v) =
      ((Complex.normSq (star u ⬝ᵥ v) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hB : (A : ℂ) * B * ((Real.sqrt d : ℝ) : ℂ)⁻¹ + (A : ℂ) * star B *
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ = ((2 * (A / Real.sqrt d) * B.re : ℝ) : ℂ) := by
    have : B + star B = ((2 * B.re : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]
    rw [show (A : ℂ) * B * ((Real.sqrt d : ℝ) : ℂ)⁻¹ + (A : ℂ) * star B *
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (A : ℂ) * (B + star B) * ((Real.sqrt d : ℝ) : ℂ)⁻¹ by ring,
      this]
    push_cast
    field_simp
  have hBB : star B * B = ((Complex.normSq B : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  rw [hnorm, hBB]
  push_cast at hB ⊢
  linear_combination -hB

/-- **A Weyl–Heisenberg covariant SIC fiducial**: `φ` is a unit vector and
`|⟨X^j Z^k φ, X^{j'} Z^{k'} φ⟩|² = 1/(d + 1)` for `(j, k) ≠ (j', k')`. -/
def IsWHSIC (φ : ZMod d → ℂ) : Prop :=
  star φ ⬝ᵥ φ = 1 ∧ ∀ s t : ZMod d × ZMod d, s ≠ t →
    Complex.normSq (star (weylOp d s.1 s.2 *ᵥ φ) ⬝ᵥ (weylOp d t.1 t.2 *ᵥ φ)) = 1 / ((d : ℝ) + 1)

/-- The columns of the orbit matrix of `ψ_{0,0}` are the vectors `ψ_{j,k}`. -/
theorem orbitU_czartowskiVec_apply (φ : ZMod d → ℂ) (A B : ℂ) (x g : Fin 2 → ZMod d) :
    orbitU d 1 (czartowskiVec φ A B (0, 0)) x g = czartowskiVec φ A B (g 1, g 0) x := by
  rw [orbitU, orbitMatrix_apply, tetraOp_mulVec_czartowskiVec]

/-- **`eq:czartowski-coeffs`**: for a WH-covariant SIC, `q > 0` and `d ≥ 2`, the vectors `ψ_{j,k}`
(with `A = √((d+1)/d)`, `B = q e^{iα}`) form an orthonormal basis iff
`cos α = (d q² + 1)/(2 q √(d+1))`. -/
theorem czartowski_orthonormal_iff (hd2 : 2 ≤ d) {φ : ZMod d → ℂ} (hφ : IsWHSIC φ) {q : ℝ}
    (hq : 0 < q) (α : ℝ) :
    orbitU d 1 (czartowskiVec φ (Real.sqrt ((d + 1) / d) : ℝ)
      ((q : ℂ) * Complex.exp (α * I)) (0, 0)) ∈ unitaryGroup (Fin (1 + 1) → ZMod d) ℂ ↔
      Real.cos α = (d * q ^ 2 + 1) / (2 * q * Real.sqrt (d + 1)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set A := Real.sqrt ((d + 1) / d)
  have hA2 : A ^ 2 = (d + 1) / d := Real.sq_sqrt (by positivity)
  have hAd : A / Real.sqrt d = Real.sqrt (d + 1) / d := by
    show Real.sqrt ((d + 1) / d) / Real.sqrt d = _
    rw [Real.sqrt_div' _ hd.le, div_div, ← sq, Real.sq_sqrt hd.le]
  have hBre : ((q : ℂ) * Complex.exp (α * I)).re = q * Real.cos α := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hBn : Complex.normSq ((q : ℂ) * Complex.exp (α * I)) = q ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    ring
  -- the Gram entries
  have hgram : ∀ g h : Fin 2 → ZMod d,
      (star (orbitU d 1 (czartowskiVec φ A ((q : ℂ) * Complex.exp (α * I)) (0, 0))) *
        orbitU d 1 (czartowskiVec φ A ((q : ℂ) * Complex.exp (α * I)) (0, 0))) g h =
      ((A ^ 2 * (if g = h then (1 : ℝ) else 1 / ((d : ℝ) + 1)) -
        2 * (Real.sqrt (d + 1) / d) * (q * Real.cos α) + q ^ 2 : ℝ) : ℂ) := by
    intro g h
    rw [Matrix.mul_apply]
    have : ∑ x, star (orbitU d 1 (czartowskiVec φ A ((q : ℂ) * Complex.exp (α * I)) (0, 0))) g x *
        orbitU d 1 (czartowskiVec φ A ((q : ℂ) * Complex.exp (α * I)) (0, 0)) x h =
        star (czartowskiVec φ A ((q : ℂ) * Complex.exp (α * I)) (g 1, g 0)) ⬝ᵥ
          czartowskiVec φ A ((q : ℂ) * Complex.exp (α * I)) (h 1, h 0) := by
      simp only [star_apply, orbitU_czartowskiVec_apply, dotProduct, Pi.star_apply]
    rw [this, inner_czartowskiVec hφ.1, hAd, hBre, hBn]
    congr 2
    by_cases hgh : g = h
    · subst hgh
      rw [ite_eq_left rfl, weylOp_norm, hφ.1]
      simp
    · have hne : (g 1, g 0) ≠ (h 1, h 0) := by
        intro e
        apply hgh
        funext i
        fin_cases i
        · exact (Prod.ext_iff.mp e).2
        · exact (Prod.ext_iff.mp e).1
      rw [ite_eq_right hgh, hφ.2 _ _ hne]
  have hsq : Real.sqrt (d + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (d + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [mem_unitaryGroup_iff']
  constructor
  · intro hU
    -- two distinct labels
    have h01 : (![0, 0] : Fin 2 → ZMod d) ≠ ![1, 0] := by
      intro e
      have := congrFun e 0
      simp only [Matrix.cons_val_zero] at this
      have h1 : (1 : ZMod d) ≠ 0 := by
        have : Fact (1 < d) := ⟨by omega⟩
        exact one_ne_zero
      exact h1 this.symm
    have := congrFun (congrFun hU ![0, 0]) ![1, 0]
    rw [hgram, Matrix.one_apply, ite_eq_right h01, ite_eq_right h01] at this
    have hr : A ^ 2 * (1 / ((d : ℝ) + 1)) - 2 * (Real.sqrt (d + 1) / d) * (q * Real.cos α) +
        q ^ 2 = 0 := by exact_mod_cast this
    rw [hA2] at hr
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp at hr ⊢
    nlinarith [hr]
  · intro hcos
    have hkey : 2 * (Real.sqrt (d + 1) / d) * (q * Real.cos α) = q ^ 2 + 1 / d := by
      rw [hcos]
      field_simp
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd0 : (d : ℝ) ≠ 0 := hd.ne'
    have e1 : ((d : ℝ) + 1) / d * 1 - 2 * (Real.sqrt (d + 1) / d) * (q * Real.cos α) + q ^ 2 =
        1 := by
      rw [hkey]
      field_simp
      ring
    have e0 : ((d : ℝ) + 1) / d * (1 / ((d : ℝ) + 1)) -
        2 * (Real.sqrt (d + 1) / d) * (q * Real.cos α) + q ^ 2 = 0 := by
      rw [hkey]
      field_simp
      ring
    ext g h
    rw [hgram, Matrix.one_apply, hA2]
    split_ifs with hgh
    · rw [e1, ofReal_one]
    · rw [e0, ofReal_zero]

/-- The ranges stated with `eq:czartowski-coeffs`. -/
theorem czartowski_coeff_bounds {q : ℝ} (hq : 0 < q) {α : ℝ}
    (hcos : Real.cos α = (d * q ^ 2 + 1) / (2 * q * Real.sqrt (d + 1))) :
    (Real.sqrt (d + 1) - 1) / d ≤ q ∧ q ≤ (Real.sqrt (d + 1) + 1) / d ∧
      Real.sqrt (d / (d + 1)) ≤ Real.cos α := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hs0 : 0 < Real.sqrt (d + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (d + 1) ^ 2 = d + 1 := Real.sq_sqrt (by positivity)
  have hle : (d * q ^ 2 + 1) / (2 * q * Real.sqrt (d + 1)) ≤ 1 := hcos ▸ Real.cos_le_one α
  rw [div_le_one (by positivity)] at hle
  have hquad : (d * q - Real.sqrt (d + 1)) ^ 2 ≤ 1 := by nlinarith [hsq]
  have habs := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hquad)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hd]
    linarith [habs.1]
  · rw [le_div_iff₀ hd]
    linarith [habs.2]
  · rw [hcos, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ d + 1),
      div_le_div_iff₀ hs0 (by positivity)]
    have hsd := Real.sq_sqrt hd.le
    have key : 0 ≤ (d * q ^ 2 - 2 * Real.sqrt d * q + 1) * Real.sqrt (d + 1) := by
      apply mul_nonneg _ hs0.le
      nlinarith [sq_nonneg (Real.sqrt d * q - 1)]
    nlinarith [key]

/-- **The Czartowski et al. basis is a tetrahedral basis**: under `eq:czartowski-coeffs`, `ψ_{0,0}`
is a normal-form fiducial of `G_d^{(2)}` (`eq:genFid`). -/
theorem czartowski_isFiducial (hd2 : 2 ≤ d) {φ : ZMod d → ℂ} (hφ : IsWHSIC φ) {q : ℝ}
    (hq : 0 < q) {α : ℝ}
    (hcos : Real.cos α = (d * q ^ 2 + 1) / (2 * q * Real.sqrt (d + 1))) :
    ∃ dv, IsUnimodular dv ∧ czartowskiVec φ (Real.sqrt ((d + 1) / d) : ℝ)
      ((q : ℂ) * Complex.exp (α * I)) (0, 0) = fiducial d 1 dv :=
  (orbitU_mem_unitaryGroup_iff _).mp ((czartowski_orthonormal_iff hd2 hφ hq α).mpr hcos)

end NLQC.Papers.PauwelsPauliOrbits
