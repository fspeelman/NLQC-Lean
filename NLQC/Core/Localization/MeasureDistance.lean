module

public import NLQC.Core.Localization.MeasureAlgebra
public import NLQC.Core.Unitaries.UnitaryError

@[expose] public section

/-!
# Diamond distance between measurement channels

* `opNorm_le_sqrt_sum_normSq`: the operator norm is at most the Frobenius norm.
* `diamondError_adConj_le'`, `diamondError_channelOf_le`: for isometries (Stinespring matrices)
  `F`, `G`, `diamondError (Ad_F) (Ad_G) ≤ ‖F - G‖_op`, hence the same bound for `channelOf`.
* `diamondError_measureMap_le`: two measurement maps with the same outcome assignment differ by
  at most `√(Σ_l ‖u_l - w_l‖²)`.
* `diamondError_measureMap_measureCopy_le`: a measurement `{u_l}` whose outcomes are coarse-grained
  by `h` is close to the measure-and-copy channel of an orthonormal basis `{v_i}` when the
  weights `p_i = Σ_{h l = i} |⟨v_i, u_l⟩|²` are close to one:
  `diamondError ≤ √(2 Σ_i (1 - p_i))`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section OpNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **The operator norm is at most the Frobenius norm.** -/
theorem opNorm_le_sqrt_sum_normSq (A : Matrix m n ℂ) :
    opNorm A ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  rw [toCLM_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, A i j * (WithLp.ofLp x) j‖ ^ 2
      ≤ (∑ j, ‖A i j‖ * ‖(WithLp.ofLp x) j‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖(WithLp.ofLp x) j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖)
          (fun j => ‖(WithLp.ofLp x) j‖)

end OpNorm

section Stinespring

variable {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq ε]

/-- `diamondError (Ad_U) (Ad_V) ≤ ‖U - V‖_op` for isometries `U, V : ι → κ`. -/
theorem diamondError_adConj_le' {U V : Matrix κ ι ℂ} (hU : IsIsometry U) (hV : IsIsometry V) :
    diamondError (adConj U) (adConj V) ≤ opNorm (U - V) := by
  suffices h : diamondNorm (adConj U - adConj V) ≤ 2 * opNorm (U - V) by
    unfold diamondError
    linarith
  apply diamondNorm_le
  intro a X hX
  rw [amplify_sub', ClassicalCommunication.amplify_adConj, ClassicalCommunication.amplify_adConj]
  set A := U ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  set B := V ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)
  have hD : A - B = (U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [A, B, sub_mul]
  have hsplit : A * X * Aᴴ - B * X * Bᴴ = (A - B) * X * Aᴴ + B * X * (A - B)ᴴ := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit, hD]
  have hDn : opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) ≤ opNorm (U - V) :=
    opNorm_kronecker_one_le _
  have hA : opNorm Aᴴ ≤ 1 := by
    rw [opNorm_conjTranspose]
    exact (opNorm_kronecker_one_le U).trans hU.opNorm_le_one
  have hB : opNorm B ≤ 1 := (opNorm_kronecker_one_le V).trans hV.opNorm_le_one
  have h0 := opNorm_nonneg (U - V)
  have hX0 := traceNorm_nonneg X
  calc traceNorm (((U - V) ⊗ₖ 1) * X * Aᴴ + B * X * ((U - V) ⊗ₖ 1)ᴴ)
      ≤ traceNorm (((U - V) ⊗ₖ 1) * X * Aᴴ) + traceNorm (B * X * ((U - V) ⊗ₖ 1)ᴴ) :=
        traceNorm_add_le _ _
    _ ≤ opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ)) * traceNorm X * opNorm Aᴴ +
          opNorm B * traceNorm X * opNorm ((U - V) ⊗ₖ (1 : Matrix (Fin a) (Fin a) ℂ))ᴴ :=
        add_le_add (traceNorm_mul_mul_le _ _ _) (traceNorm_mul_mul_le _ _ _)
    _ ≤ opNorm (U - V) * 1 * 1 + 1 * 1 * opNorm (U - V) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul hDn hX hX0 h0) hA (opNorm_nonneg _)
            (mul_nonneg h0 zero_le_one)
        · refine mul_le_mul (mul_le_mul hB hX hX0 zero_le_one) ?_ (opNorm_nonneg _)
            (by norm_num)
          rw [opNorm_conjTranspose]
          exact hDn
    _ = 2 * opNorm (U - V) := by ring

/-- **Close Stinespring isometries give close channels.** -/
theorem diamondError_channelOf_le {F G : Matrix (κ × ε) ι ℂ} (hF : IsIsometry F)
    (hG : IsIsometry G) : diamondError (channelOf F) (channelOf G) ≤ opNorm (F - G) := by
  rw [channelOf_eq_comp, channelOf_eq_comp]
  have hP : IsChannel (ptraceB κ ε) := by
    rw [ptraceB_eq_channelOf]
    exact isChannel_channelOf isIsometry_one
  exact (diamondError_channel_comp_le hP _ _).trans (diamondError_adConj_le' hF hG)

end Stinespring

section Measure

variable {L O Q I : Type} [Fintype L] [Fintype O] [Fintype Q] [Fintype I] [DecidableEq L]
  [DecidableEq O] [DecidableEq Q] [DecidableEq I]

/-- **Measurement maps with the same outcomes**: the distance is at most the `ℓ²` distance of the
measurement vectors. -/
theorem diamondError_measureMap_le {u w : L → Q → ℂ} (g : L → O)
    (hu : ∀ q q', ∑ l, u l q * star (u l q') = if q = q' then 1 else 0)
    (hw : ∀ q q', ∑ l, w l q * star (w l q') = if q = q' then 1 else 0) :
    diamondError (measureMap u g) (measureMap w g) ≤ √(∑ l, ∑ q, ‖u l q - w l q‖ ^ 2) := by
  rw [measureMap_eq_channelOf, measureMap_eq_channelOf]
  refine (diamondError_channelOf_le (isIsometry_measureMapStine g hu)
    (isIsometry_measureMapStine g hw)).trans ((opNorm_le_sqrt_sum_normSq _).trans
      (le_of_eq ?_))
  congr 1
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (g l)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Matrix.sub_apply, measureMapStine, ↓reduceIte, ← star_sub, norm_star]
  · intro o _ ho
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [Matrix.sub_apply, measureMapStine, ho]
  · simp

omit [DecidableEq L] in
/-- The squared norms of a Parseval frame add up to the dimension. -/
theorem frame_sum_normSq {u : L → Q → ℂ}
    (hu : ∀ q q', ∑ l, u l q * star (u l q') = if q = q' then 1 else 0) :
    ∑ l, ∑ q, ‖u l q‖ ^ 2 = Fintype.card Q := by
  have h : ∀ q, ∑ l, ‖u l q‖ ^ 2 = 1 := fun q => by
    have := hu q q
    simp only [↓reduceIte] at this
    apply Complex.ofReal_injective
    push_cast
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm,
      Complex.star_def]
  rw [Finset.sum_comm]
  simp [h]

omit [DecidableEq L] in
/-- The overlaps of a Parseval frame with a vector: `Σ_l |⟨x, u_l⟩|² = ‖x‖²`. -/
theorem frame_sum_overlap {u : L → Q → ℂ}
    (hu : ∀ q q', ∑ l, u l q * star (u l q') = if q = q' then 1 else 0) (x : Q → ℂ) :
    ∑ l, ‖∑ q, star (x q) * u l q‖ ^ 2 = ∑ q, ‖x q‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum,
    map_mul, Finset.sum_mul_sum]
  have e : ∀ i j, ∑ l, (starRingEnd ℂ) (star (x i)) * (starRingEnd ℂ) (u l i) *
      (star (x j) * u l j) = (starRingEnd ℂ) (x j) * x i * (if j = i then 1 else 0) :=
    fun i j => by
      rw [← hu j i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Complex.star_def, Complex.conj_conj]
      ring
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [Fintype L] [DecidableEq L] [DecidableEq Q] in
theorem sum_norm_sub_smul_sq (x y : Q → ℂ) (c : ℂ) :
    ∑ q, ‖x q - c * y q‖ ^ 2 =
      ∑ q, ‖x q‖ ^ 2 - 2 * (star c * ∑ q, star (y q) * x q).re + ‖c‖ ^ 2 * ∑ q, ‖y q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Complex.re_sum]
  rw [sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Complex.mul_re, Complex.star_def, map_mul, Complex.conj_re, Complex.conj_im,
    Complex.mul_im]
  ring

/-- **Coarse-grained measurement against a basis measurement.** Let `{u_l}` be a Parseval frame
(a rank-one POVM), `h` a surjective outcome assignment and `{v_i}` an orthonormal basis. With
`p_i = Σ_{h l = i} |⟨v_i, u_l⟩|²` (the probability of reporting `i` on input `v_i`), the
measure-and-copy channels are `√(2 Σ_i (1 - p_i))`-close. -/
theorem diamondError_measureMap_measureCopy_le {u : L → Q → ℂ}
    (hu : ∀ q q', ∑ l, u l q * star (u l q') = if q = q' then 1 else 0) {v : I → Q → ℂ}
    (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0)
    (hvo : ∀ i j, ∑ q, star (v i q) * v j q = if i = j then 1 else 0) (h : L → I)
    (hs : ∀ i, ∃ l, h l = i) :
    diamondError (measureMap u (fun l => (h l, h l))) (measureCopy v) ≤
      √(2 * ∑ i, (1 - ∑ l, if h l = i then ‖∑ q, star (v i q) * u l q‖ ^ 2 else 0)) := by
  classical
  set a : L → ℂ := fun l => ∑ q, star (v (h l) q) * u l q with ha
  set P : I → ℝ := fun i => ∑ l, if h l = i then ‖∑ q, star (v i q) * u l q‖ ^ 2 else 0
    with hP
  have hPa : ∀ i, P i = ∑ l, if h l = i then ‖a l‖ ^ 2 else 0 := fun i =>
    Finset.sum_congr rfl fun l _ => by
      by_cases hl : h l = i
      · simp only [hl, ↓reduceIte, a]
      · simp only [hl, ↓reduceIte]
  have hP0 : ∀ i, 0 ≤ P i := fun i =>
    Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
  have hP1 : ∀ i, P i ≤ 1 := fun i => by
    have hov := frame_sum_overlap hu (v i)
    have hn : ∑ q, ‖v i q‖ ^ 2 = 1 := by
      have := hvo i i
      simp only [↓reduceIte] at this
      apply Complex.ofReal_injective
      push_cast
      rw [← this]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
        Complex.star_def]
    rw [hn] at hov
    rw [← hov]
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  choose l₀ hl₀ using hs
  set c : L → ℂ := fun l => if P (h l) = 0 then (if l = l₀ (h l) then 1 else 0)
    else a l / ((√(P (h l)) : ℝ) : ℂ) with hc
  have ha0 : ∀ l, P (h l) = 0 → a l = 0 := fun l hl => by
    have hle : ‖a l‖ ^ 2 ≤ P (h l) := by
      rw [hPa]
      have := Finset.single_le_sum (f := fun l' => if h l' = h l then ‖a l'‖ ^ 2 else 0)
        (fun l' _ => by split_ifs <;> positivity) (Finset.mem_univ l)
      simpa using this
    rw [hl] at hle
    have : ‖a l‖ = 0 := by nlinarith [norm_nonneg (a l)]
    exact norm_eq_zero.mp this
  have hcsum : ∀ i, ∑ l, (if h l = i then star (c l) * c l else 0) = 1 := fun i => by
    by_cases hPi : P i = 0
    · rw [Finset.sum_eq_single (l₀ i)]
      · simp [hc, hl₀ i, hPi]
      · intro l _ hl
        by_cases hli : h l = i
        · simp [hc, hli, hPi, hl]
        · simp [hli]
      · simp
    · have hs0 : (√(P i)) ^ 2 = P i := Real.sq_sqrt (hP0 i)
      have hsne : (√(P i) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (hP0 i) (Ne.symm hPi))).ne'
      have e : ∀ l, (if h l = i then star (c l) * c l else 0) =
          (((if h l = i then ‖a l‖ ^ 2 else 0) / P i : ℝ) : ℂ) := fun l => by
        by_cases hli : h l = i
        · simp only [hc, hli, hPi, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
          rw [div_mul_div_comm, mul_comm (starRingEnd ℂ (a l)), Complex.mul_conj,
            ← Complex.ofReal_mul, ← sq, hs0, Complex.normSq_eq_norm_sq]
          push_cast
          rfl
        · simp [hli]
      rw [Finset.sum_congr rfl fun l _ => e l, ← Complex.ofReal_sum, ← Finset.sum_div, ← hPa,
        div_self hPi, Complex.ofReal_one]
  set w : L → Q → ℂ := fun l => c l • v (h l) with hw
  have hmc : measureCopy v = measureMap w (fun l => (h l, h l)) :=
    (measureMap_eq_measureCopy w v h c (fun _ => rfl) hcsum).symm
  have hwf : ∀ q q', ∑ l, w l q * star (w l q') = if q = q' then 1 else 0 := fun q q' => by
    rw [← hv q q', ← Finset.sum_fiberwise Finset.univ h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ l ∈ Finset.univ.filter (fun l => h l = i), w l q * star (w l q') =
        (star (c l) * c l) * (v i q * star (v i q')) := fun l hl => by
      rw [(Finset.mem_filter.mp hl).2.symm]
      simp only [hw, Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, Finset.sum_filter, hcsum, one_mul]
  rw [hmc]
  refine (diamondError_measureMap_le _ hu hwf).trans (Real.sqrt_le_sqrt ?_)
  -- the `ℓ²` distance
  have hvn : ∀ i, ∑ q, ‖v i q‖ ^ 2 = 1 := fun i => by
    have := hvo i i
    simp only [↓reduceIte] at this
    apply Complex.ofReal_injective
    push_cast
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hexp : ∀ l, ∑ q, ‖u l q - w l q‖ ^ 2 =
      ∑ q, ‖u l q‖ ^ 2 - 2 * (star (c l) * a l).re + ‖c l‖ ^ 2 := fun l => by
    have := sum_norm_sub_smul_sq (u l) (v (h l)) (c l)
    simp only [hw, Pi.smul_apply, smul_eq_mul]
    rw [this, hvn, mul_one]
  have hcard : (Fintype.card I : ℝ) = Fintype.card Q := by
    have h1 := frame_sum_normSq hv
    rw [← h1]
    simp [hvn]
  have hcn : ∑ l, ‖c l‖ ^ 2 = Fintype.card I := by
    rw [← Finset.sum_fiberwise Finset.univ h]
    have : ∀ i, ∑ l ∈ Finset.univ.filter (fun l => h l = i), ‖c l‖ ^ 2 = 1 := fun i => by
      have := hcsum i
      apply Complex.ofReal_injective
      push_cast
      rw [← this, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
          Complex.star_def]
      · rfl
    simp [this]
  have hre : ∑ l, (star (c l) * a l).re = ∑ i, √(P i) := by
    rw [← Finset.sum_fiberwise Finset.univ h]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hPi : P i = 0
    · rw [hPi, Real.sqrt_zero]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [ha0 l ((Finset.mem_filter.mp hl).2 ▸ hPi), mul_zero, Complex.zero_re]
    · have hsq : √(P i) * √(P i) = P i := Real.mul_self_sqrt (hP0 i)
      have hsne : √(P i) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (hP0 i) (Ne.symm hPi))).ne'
      have e : ∀ l ∈ Finset.univ.filter (fun l => h l = i), (star (c l) * a l).re =
          ‖a l‖ ^ 2 / √(P i) := fun l hl => by
        have hli := (Finset.mem_filter.mp hl).2
        simp only [hc, hli, hPi, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [show ((‖a l‖ ^ 2 : ℝ) : ℂ) / ((√(P i) : ℝ) : ℂ) = ((‖a l‖ ^ 2 / √(P i) : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re]
      rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_filter, ← hPa]
      field_simp
      linarith
  have hsqrt : ∀ i, P i ≤ √(P i) := fun i => by
    have := Real.sqrt_le_sqrt (hP1 i)
    rw [Real.sqrt_one] at this
    calc P i = √(P i) * √(P i) := (Real.mul_self_sqrt (hP0 i)).symm
      _ ≤ √(P i) * 1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = √(P i) := mul_one _
  rw [Finset.sum_congr rfl fun l _ => hexp l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    frame_sum_normSq hu, ← Finset.mul_sum, hre, hcn, hcard]
  have : ∑ i, (1 - P i) = Fintype.card I - ∑ i, P i := by
    simp [Finset.sum_sub_distrib]
  rw [this, hcard]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsqrt i
  linarith

end Measure

end NLQC.Core
