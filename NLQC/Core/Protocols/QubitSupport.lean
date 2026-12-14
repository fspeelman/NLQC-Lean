module

public import NLQC.Core.Unitaries.QubitMixedUnitary
public import NLQC.Core.Channels.MixtureLowerBound
public import NLQC.Core.Channels.UnitaryIdentities
public import NLQC.Core.Unitaries.ProbabilisticSynthesis
public import NLQC.Math.RankOneMinimax

@[expose] public section

/-!
# Support of the optimal mixture of qubit unitaries
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.Math

section Magic

/-- **Real magic coordinates.** Every qubit unitary is `z • magicUnitary u` with `|z| = 1` and a
real unit vector `u`. -/
theorem exists_magicUnitary_eq {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (z : ℂ) (u : Fin 4 → ℝ), ‖z‖ = 1 ∧ u ⬝ᵥ u = 1 ∧ U = z • magicUnitary u := by
  obtain ⟨z, hz2⟩ := IsAlgClosed.exists_pow_nat_eq U.det two_pos
  have hδ := star_det_mul_det hU
  have hzn : ‖z‖ = 1 := by
    have hd : ‖U.det‖ = 1 := by
      have h := congrArg (fun t : ℂ => ‖t‖) hδ
      simp only [norm_mul, norm_star, norm_one] at h
      nlinarith [norm_nonneg U.det]
    have h2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz2, hd]
    nlinarith [norm_nonneg z]
  have hz : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hzn]
    simp
  obtain ⟨h11, h10⟩ := unitary_fin_two_entries hU
  rw [← hz2] at h11 h10
  set a := star z * U 0 0
  set b := star z * U 0 1
  refine ⟨z, ![a.re, a.im, b.im, b.re], hzn, ?_, ?_⟩
  · have hrow : Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 := by
      have := congrFun (congrFun (mem_unitaryGroup_iff.mp hU) 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, one_apply_eq] at this
      have h' : ((Complex.normSq (U 0 0) + Complex.normSq (U 0 1) : ℝ) : ℂ) = 1 := by
        push_cast
        rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, ← this]
        simp only [Complex.star_def]
        ring
      exact_mod_cast h'
    have hz1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hzn]; norm_num
    have ha : Complex.normSq a = Complex.normSq (U 0 0) := by
      simp only [a, map_mul, Complex.star_def, Complex.normSq_conj, hz1, one_mul]
    have hb : Complex.normSq b = Complex.normSq (U 0 1) := by
      simp only [b, map_mul, Complex.star_def, Complex.normSq_conj, hz1, one_mul]
    rw [Complex.normSq_apply, Complex.normSq_apply] at ha hb hrow
    simp [dotProduct, Fin.sum_univ_four]
    linarith
  · have hza : z * a = U 0 0 := by simp only [a]; linear_combination (U 0 0) * hz
    have hzb : z * b = U 0 1 := by simp only [b]; linear_combination (U 0 1) * hz
    have hra : (a.re : ℂ) + (a.im : ℂ) * I = a := Complex.re_add_im a
    have hrb : (b.re : ℂ) + (b.im : ℂ) * I = b := Complex.re_add_im b
    have hac : (a.re : ℂ) - (a.im : ℂ) * I = star a := by apply Complex.ext <;> simp
    have hbc : (b.re : ℂ) - (b.im : ℂ) * I = star b := by apply Complex.ext <;> simp
    have hsa : star a = z * star (U 0 0) := by simp only [a, star_mul', star_star]
    have hsb : star b = z * star (U 0 1) := by simp only [b, star_mul', star_star]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [magicUnitary, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    · linear_combination -hza - z * hra
    · linear_combination -hzb - z * hrb
    · linear_combination h10 + z * hbc + z * hsb
    · linear_combination h11 - z * hac - z * hsa

theorem magicUnitary_mem' {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1) :
    magicUnitary u ∈ unitaryGroup (Fin 2) ℂ :=
  magicUnitary_mem (by simpa [dotProduct, sq] using hu)

theorem matVec_magicUnitary (o : Fin 4 → ℝ) :
    matVec (magicUnitary o) = ((√2 : ℝ) : ℂ) • (magic *ᵥ fun k => (o k : ℂ)) := by
  rw [magic_mulVec_ofReal, smul_smul]
  have : ((√2 : ℝ) : ℂ) * invSqrtTwo = 1 := by
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    simp only [invSqrtTwo]
    exact mul_inv_cancel₀ (by exact_mod_cast h2)
  rw [this, one_smul]

/-- The Choi matrix of `Ad_{m(o)}` in the magic basis is `o oᵀ`. -/
theorem choiMatrix_adConj_magicUnitary (o : Fin 4 → ℝ) :
    choiMatrix (adConj (magicUnitary o)) =
      magic * (vecMulVec o o).map (fun t : ℝ => (t : ℂ)) * magicᴴ := by
  rw [choiMatrix_adConj_qubit, matVec_magicUnitary]
  set sq2 : ℂ := ((√2 : ℝ) : ℂ)
  have h2 : ((1 / 2 : ℂ)) * (sq2 * star sq2) = 1 := by
    simp only [sq2]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hv : vecMulVec (sq2 • (magic *ᵥ fun k => (o k : ℂ)))
      (star (sq2 • (magic *ᵥ fun k => (o k : ℂ)))) =
      (sq2 * star sq2) • (magic * vecMulVec (fun k => (o k : ℂ)) (star fun k => (o k : ℂ)) *
        magicᴴ) := by
    rw [mul_vecMulVec_mul_conjTranspose]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, star_smul, smul_eq_mul, Pi.star_apply,
      Matrix.smul_apply]
    ring
  rw [hv, smul_smul, h2, one_smul]
  congr 2
  ext i j
  simp [vecMulVec_apply, Complex.conj_ofReal]

/-- **The diamond norm in magic coordinates**: `‖∑ᵧ cᵧ Ad_{m(wᵧ)}‖⋄ = ∑ₖ |μₖ|` for an
orthonormal eigenbasis `O`, `μ` of the real symmetric matrix `∑ᵧ cᵧ wᵧ wᵧᵀ`. -/
theorem diamondNorm_sum_magicUnitary {Y : Type*} [Fintype Y] (c : Y → ℝ) {w : Y → Fin 4 → ℝ}
    (hw : ∀ y, w y ⬝ᵥ w y = 1) {O : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hO : Oᵀ * O = 1) (hS : (∑ y, c y • vecMulVec (w y) (w y)) * O = O * diagonal μ) :
    diamondNorm (∑ y, (c y : ℂ) • adConj (magicUnitary (w y))) = ∑ k, |μ k| := by
  rw [diamondNorm_eq_traceNorm_choiMatrix c fun y => magicUnitary_mem' (hw y),
    choiMatrix_sum_smul]
  set S := ∑ y, c y • vecMulVec (w y) (w y)
  have hch : ∑ y, (c y : ℂ) • choiMatrix (adConj (magicUnitary (w y))) =
      magic * S.map (fun t : ℝ => (t : ℂ)) * magicᴴ := by
    have hmap : S.map (fun t : ℝ => (t : ℂ)) =
        ∑ y, (c y : ℂ) • (vecMulVec (w y) (w y)).map (fun t : ℝ => (t : ℂ)) := by
      ext i j
      simp [S, Matrix.sum_apply]
    rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [choiMatrix_adConj_magicUnitary, Matrix.mul_smul, Matrix.smul_mul]
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hSO : S = O * diagonal μ * Oᵀ := by
    rw [← hS, Matrix.mul_assoc, hO', Matrix.mul_one]
  set Oc : Matrix (Fin 4) (Fin 4) ℂ := O.map (fun t : ℝ => (t : ℂ))
  have hSc : S.map (fun t : ℝ => (t : ℂ)) = Oc * diagonal (fun k => (μ k : ℂ)) * Ocᴴ := by
    rw [hSO]
    ext i j
    simp [Oc, Matrix.mul_apply, diagonal_apply, Complex.conj_ofReal]
  have hOc : Ocᴴ * Oc = 1 := by
    ext i j
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => ((A i j : ℝ) : ℂ)) hO
    simp only [Matrix.mul_apply, transpose_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] at this
    have e : (Ocᴴ * Oc) i j = ∑ x, (O x i : ℂ) * (O x j : ℂ) := by
      simp [Oc, Matrix.mul_apply, Complex.conj_ofReal]
    rw [e, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hM : IsIsometry (magic * Oc) := by
    unfold IsIsometry
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc magicᴴ,
      magic_conjTranspose_mul_self, Matrix.one_mul, hOc]
  rw [hch, hSc]
  have e : magic * (Oc * diagonal (fun k => (μ k : ℂ)) * Ocᴴ) * magicᴴ =
      (magic * Oc) * diagonal (fun k => (μ k : ℂ)) * (magic * Oc)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hM.traceNorm_mul_adjoint_eq, hM.traceNorm_mul_eq, traceNorm_diagonal_real]

end Magic

section Mixture

variable {X : Type*} [Fintype X]

/-- The mixture error in magic coordinates is half the trace norm `∑ₖ |μₖ|` of
`u uᵀ - ∑ₓ pₓ vₓ vₓᵀ`. -/
theorem diamondError_magicUnitary_mixture_eq {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {v : X → Fin 4 → ℝ} (hv : ∀ x, v x ⬝ᵥ v x = 1) (p : X → ℝ)
    {O : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ} (hO : Oᵀ * O = 1)
    (hA : rankOneSub u v p * O = O * diagonal μ) :
    diamondError (adConj (magicUnitary u)) (∑ x, (p x : ℂ) • adConj (magicUnitary (v x))) =
      (∑ k, |μ k|) / 2 := by
  set c : Option X → ℝ := fun o => o.elim 1 fun x => -p x
  set w : Option X → Fin 4 → ℝ := fun o => o.elim u v
  have hw : ∀ o, w o ⬝ᵥ w o = 1 := fun o => by cases o <;> simp [w, hu, hv]
  have hS : ∑ o, c o • vecMulVec (w o) (w o) = rankOneSub u v p := by
    rw [Fintype.sum_option]
    simp only [c, w, Option.elim_none, Option.elim_some, one_smul, neg_smul,
      Finset.sum_neg_distrib, rankOneSub, sub_eq_add_neg]
  have hΔ : adConj (magicUnitary u) - ∑ x, (p x : ℂ) • adConj (magicUnitary (v x)) =
      ∑ o, (c o : ℂ) • adConj (magicUnitary (w o)) := by
    rw [Fintype.sum_option]
    simp only [c, w, Option.elim_none, Option.elim_some, Complex.ofReal_one, one_smul,
      Complex.ofReal_neg, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => (neg_smul _ _).symm
  unfold diamondError
  rw [hΔ, diamondNorm_sum_magicUnitary c hw hO (by rw [hS]; exact hA)]

/-- `½ ∑ₖ |μₖ| = ∑ₖ max(μₖ, 0)` when `∑ₖ μₖ = 0`. -/
theorem sum_abs_div_two_eq {ι : Type*} [Fintype ι] {μ : ι → ℝ} (h : ∑ k, μ k = 0) :
    (∑ k, |μ k|) / 2 = ∑ k, max (μ k) 0 := by
  have e : ∀ k, |μ k| = 2 * max (μ k) 0 - μ k := fun k => by
    rcases le_total (μ k) 0 with hk | hk
    · rw [abs_of_nonpos hk, max_eq_right hk]; ring
    · rw [abs_of_nonneg hk, max_eq_left hk]; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

theorem sum_eigen_rankOneSub {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1) {v : X → Fin 4 → ℝ}
    (hv : ∀ x, v x ⬝ᵥ v x = 1) {p : X → ℝ} (hp1 : ∑ x, p x = 1)
    {O : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ} (hO : Oᵀ * O = 1)
    (hA : rankOneSub u v p * O = O * diagonal μ) : ∑ k, μ k = 0 := by
  have h := trace_mul_eq_sum_eigen (ρ := 1) hO hA
  rw [Matrix.one_mul] at h
  have h1 : ∀ k, (fun i => O i k) ⬝ᵥ (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ (fun i => O i k) = 1 :=
    fun k => by rw [one_mulVec]; exact col_dotProduct_col_self hO k
  have h2 : ∑ k, μ k * ((fun i => O i k) ⬝ᵥ (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ
      fun i => O i k) = ∑ k, μ k := Finset.sum_congr rfl fun k _ => by rw [h1 k, mul_one]
  have ht : trace (rankOneSub u v p) = 0 := by
    simp [rankOneSub, trace_sub, trace_sum, trace_smul, trace_vecMulVec, hu, hv, hp1]
  linarith

/-- **Weak duality in magic coordinates**: every unit `w ∈ ℝ⁴` gives
`(u·w)² - ∑ₓ pₓ (vₓ·w)² ≤ diamondError(Ad_{m(u)}, ∑ₓ pₓ Ad_{m(vₓ)})`. -/
theorem le_diamondError_magicUnitary_mixture {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {v : X → Fin 4 → ℝ} (hv : ∀ x, v x ⬝ᵥ v x = 1) {p : X → ℝ} (hp1 : ∑ x, p x = 1)
    {w : Fin 4 → ℝ} (hw : w ⬝ᵥ w = 1) :
    (u ⬝ᵥ w) ^ 2 - ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤
      diamondError (adConj (magicUnitary u)) (∑ x, (p x : ℂ) • adConj (magicUnitary (v x))) := by
  obtain ⟨O, μ, hO, hA⟩ := exists_orthogonal_mul_eq_mul_diagonal (rankOneSub_transpose u v p)
  rw [diamondError_magicUnitary_mixture_eq hu hv p hO hA,
    sum_abs_div_two_eq (sum_eigen_rankOneSub hu hv hp1 hO hA)]
  have h := trace_mul_eq_sum_eigen (ρ := vecMulVec w w) hO hA
  rw [trace_mul_rankOneSub, quad_vecMulVec] at h
  have hq : ∀ x, v x ⬝ᵥ vecMulVec w w *ᵥ v x = (v x ⬝ᵥ w) ^ 2 := fun x => by
    rw [quad_vecMulVec, dotProduct_comm]
  simp only [hq, quad_vecMulVec] at h
  rw [dotProduct_comm w u] at h
  rw [h]
  have hsum := sum_col_dotProduct_sq hO w
  rw [hw] at hsum
  refine Finset.sum_le_sum fun k _ => ?_
  have hk1 : ((w ⬝ᵥ fun i => O i k)) ^ 2 ≤ 1 := by
    rw [← hsum, dotProduct_comm]
    exact Finset.single_le_sum (f := fun l => ((fun i => O i l) ⬝ᵥ w) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  rcases le_total (μ k) 0 with hμ | hμ
  · rw [max_eq_right hμ]; exact mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg _)
  · rw [max_eq_left hμ]
    calc μ k * (w ⬝ᵥ fun i => O i k) ^ 2 ≤ μ k * 1 := mul_le_mul_of_nonneg_left hk1 hμ
      _ = μ k := mul_one _

/-- **Upper bound in magic coordinates**: if `(u·w)² - ∑ₓ pₓ (vₓ·w)² ≤ c` for all unit `w`
(`c ≥ 0`, `p ≥ 0`), the mixture error is at most `c`. -/
theorem diamondError_magicUnitary_mixture_le {u : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1)
    {v : X → Fin 4 → ℝ} (hv : ∀ x, v x ⬝ᵥ v x = 1) {p : X → ℝ} (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : Fin 4 → ℝ, w ⬝ᵥ w = 1 → (u ⬝ᵥ w) ^ 2 - ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤ c) :
    diamondError (adConj (magicUnitary u)) (∑ x, (p x : ℂ) • adConj (magicUnitary (v x))) ≤
      c := by
  obtain ⟨O, μ, hO, hA⟩ := exists_orthogonal_mul_eq_mul_diagonal (rankOneSub_transpose u v p)
  rw [diamondError_magicUnitary_mixture_eq hu hv p hO hA,
    sum_abs_div_two_eq (sum_eigen_rankOneSub hu hv hp1 hO hA)]
  refine sum_max_eigen_le hp0 hO hA hc fun k => ?_
  have h1 := h _ (col_dotProduct_col_self hO k)
  have hk := mulVec_col_of_mul_eq hA k
  have h2 : (fun i => O i k) ⬝ᵥ rankOneSub u v p *ᵥ (fun i => O i k) = μ k := by
    rw [hk, dotProduct_smul, col_dotProduct_col_self hO, smul_eq_mul, mul_one]
  rw [quad_rankOneSub] at h2
  linarith

/-- **Distance in magic coordinates**: `diamondError(Ad_{m(u)}, Ad_{m(v)}) = √(1 - (u·v)²)`. -/
theorem diamondError_magicUnitary {u v : Fin 4 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    diamondError (adConj (magicUnitary u)) (adConj (magicUnitary v)) = √(1 - (u ⬝ᵥ v) ^ 2) := by
  have hsum : ∑ _x : Unit, ((1 : ℝ) : ℂ) • adConj (magicUnitary ((fun _ => v) _x)) =
      adConj (magicUnitary v) := by simp
  have hv' : ∀ _x : Unit, (fun _ => v) _x ⬝ᵥ (fun _ => v) _x = 1 := fun _ => hv
  have hp1 : ∑ _x : Unit, (1 : ℝ) = 1 := by simp
  refine le_antisymm ?_ ?_
  · rw [← hsum]
    refine diamondError_magicUnitary_mixture_le hu hv' (fun _ => zero_le_one) hp1
      (Real.sqrt_nonneg _) fun w hw => ?_
    simpa using sq_dot_sub_sq_dot_le hu hv hw
  · obtain ⟨w, hw, hval⟩ := exists_sq_dot_sub_sq_dot_eq hu hv
    rw [← hval, ← hsum]
    have := le_diamondError_magicUnitary_mixture hu hv' hp1 hw
    simpa using this

end Mixture

section Support

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem sum_eq_sum_subtype_of_zero {M : Type*} [AddCommMonoid M] [Fintype X] (P : X → Prop)
    [DecidablePred P] (f : X → M) (hf : ∀ x, ¬ P x → f x = 0) :
    ∑ x, f x = ∑ y : Subtype P, f y := by
  rw [← Finset.sum_filter_of_ne (p := P) fun x _ hx => by_contra fun h => hx (hf x h)]
  exact Finset.sum_subtype _ (fun x => by simp) f

/-- **[AKT, `lemma:support`], one distribution at a time.** If the qubit unitaries `Vₓ` form an
`ε`-cover of all qubit unitaries, then for every target `U` and probability vector `p` some
probability vector `q` supported on `X̂ = {x | diamondError(Ad_U, Ad_{Vₓ}) ≤ 2ε}` has mixture
error at most that of `p`. -/
theorem exists_mixture_supported_le [Nonempty X] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) {V : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) {ε : ℝ}
    (hcover : ∀ W ∈ unitaryGroup (Fin 2) ℂ, ∃ x, diamondError (adConj W) (adConj (V x)) ≤ ε)
    {p : X → ℝ} (hp : p ∈ probSimplex X) :
    ∃ q ∈ probSimplex X, (∀ x, q x ≠ 0 → diamondError (adConj U) (adConj (V x)) ≤ 2 * ε) ∧
      mixtureDiamondError U V q ≤ mixtureDiamondError U V p := by
  classical
  obtain ⟨z, u, hz, hu, hUe⟩ := exists_magicUnitary_eq hU
  choose zv v hzv hv hVe using fun x => exists_magicUnitary_eq (hV x)
  have hAU : adConj U = adConj (magicUnitary u) := by rw [hUe, adConj_smul_of_norm_eq_one hz]
  have hAV : ∀ x, adConj (V x) = adConj (magicUnitary (v x)) := fun x => by
    rw [hVe x, adConj_smul_of_norm_eq_one (hzv x)]
  have hmix : ∀ q : X → ℝ, mixtureDiamondError U V q =
      diamondError (adConj (magicUnitary u)) (∑ x, (q x : ℂ) • adConj (magicUnitary (v x))) := by
    intro q
    simp only [mixtureDiamondError, hAU, hAV]
  have hdist : ∀ {a b : Fin 4 → ℝ}, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 →
      diamondError (adConj (magicUnitary a)) (adConj (magicUnitary b)) = √(1 - (a ⬝ᵥ b) ^ 2) :=
    fun ha hb => diamondError_magicUnitary ha hb
  set c := mixtureDiamondError U V p
  have hc0 : 0 ≤ c := mixtureDiamondError_nonneg U V p
  have hweak : ∀ w : Fin 4 → ℝ, w ⬝ᵥ w = 1 → (u ⬝ᵥ w) ^ 2 - ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤ c := by
    intro w hw
    change _ ≤ mixtureDiamondError U V p
    rw [hmix]
    exact le_diamondError_magicUnitary_mixture hu hv hp.2 hw
  -- the cover in magic coordinates
  have hcov : ∀ a : Fin 4 → ℝ, a ⬝ᵥ a = 1 → ∃ x, √(1 - (a ⬝ᵥ v x) ^ 2) ≤ ε := by
    intro a ha
    obtain ⟨x, hx⟩ := hcover _ (magicUnitary_mem' ha)
    exact ⟨x, by rwa [hAV, hdist ha (hv x)] at hx⟩
  have hε0 : 0 ≤ ε := by
    obtain ⟨x, hx⟩ := hcov u hu
    exact (Real.sqrt_nonneg _).trans hx
  have htri : ∀ {a b x}, a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → √(1 - (a ⬝ᵥ b) ^ 2) ≤ ε →
      √(1 - (b ⬝ᵥ v x) ^ 2) ≤ ε → √(1 - (a ⬝ᵥ v x) ^ 2) ≤ 2 * ε := by
    intro a b x ha hb hab hbx
    have h := diamondError_triangle (adConj (magicUnitary a)) (adConj (magicUnitary b))
      (adConj (magicUnitary (v x)))
    rw [hdist ha hb, hdist hb (hv x), hdist ha (hv x)] at h
    linarith
  set P : X → Prop := fun x => diamondError (adConj U) (adConj (V x)) ≤ 2 * ε
  have hP : ∀ x, P x ↔ √(1 - (u ⬝ᵥ v x) ^ 2) ≤ 2 * ε := fun x => by
    simp only [P, hAU, hAV, hdist hu (hv x)]
  have : Nonempty (Subtype P) := by
    obtain ⟨x, hx⟩ := hcov u hu
    exact ⟨⟨x, (hP x).mpr (by linarith)⟩⟩
  -- every pure test is won inside `X̂`
  have htest : ∀ w : Fin 4 → ℝ, w ⬝ᵥ w = 1 →
      ∃ y : Subtype P, (u ⬝ᵥ w) ^ 2 - (v y ⬝ᵥ w) ^ 2 ≤ c := by
    intro w hw
    by_cases hcase : 1 - ε ^ 2 ≤ (u ⬝ᵥ w) ^ 2
    · -- `w` is within `ε` of `u`: the best cover element for `w` lies in `X̂`
      obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => (v x ⬝ᵥ w) ^ 2
      obtain ⟨x₁, hx₁⟩ := hcov w hw
      have huw : √(1 - (u ⬝ᵥ w) ^ 2) ≤ ε := by
        rw [Real.sqrt_le_left hε0]; linarith
      have hw₀ : √(1 - (w ⬝ᵥ v x₀) ^ 2) ≤ ε := by
        refine le_trans (Real.sqrt_le_sqrt ?_) hx₁
        have := hx₀ x₁
        rw [dotProduct_comm w, dotProduct_comm w]
        linarith
      refine ⟨⟨x₀, (hP x₀).mpr (htri hu hw huw hw₀)⟩, ?_⟩
      have hle : ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤ (v x₀ ⬝ᵥ w) ^ 2 := by
        calc ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤ ∑ x, p x * (v x₀ ⬝ᵥ w) ^ 2 :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx₀ x) (hp.1 x)
          _ = (v x₀ ⬝ᵥ w) ^ 2 := by rw [← Finset.sum_mul, hp.2, one_mul]
      have := hweak w hw
      change (u ⬝ᵥ w) ^ 2 - (v x₀ ⬝ᵥ w) ^ 2 ≤ c
      linarith
    · -- `w` is farther than `ε` from `u`: the cap lemma
      push Not at hcase
      set C := √(1 - ε ^ 2)
      have hC0 : 0 ≤ C := Real.sqrt_nonneg _
      have hε1 : ε ^ 2 < 1 := by nlinarith [sq_nonneg (u ⬝ᵥ w)]
      have hC2 : C ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by linarith)
      have hC1 : C ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [sq_nonneg ε]
      set s : ℝ := if 0 ≤ u ⬝ᵥ w then 1 else -1
      have hs2 : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
      set w' := s • w
      have hw' : w' ⬝ᵥ w' = 1 := by
        simp only [w', smul_dotProduct, dotProduct_smul, smul_eq_mul, hw]
        nlinarith
      have ha0 : 0 ≤ u ⬝ᵥ w' := by
        simp only [w', dotProduct_smul, smul_eq_mul, s]
        split_ifs with h <;> linarith
      have haC : u ⬝ᵥ w' < C := by
        have h1 : (u ⬝ᵥ w') ^ 2 < C ^ 2 := by
          simp only [w', dotProduct_smul, smul_eq_mul, mul_pow, hs2, one_mul, hC2]
          exact hcase
        nlinarith
      -- transfer to Euclidean space
      have hn : ∀ a : Fin 4 → ℝ, a ⬝ᵥ a = 1 → ‖WithLp.toLp 2 a‖ = 1 := by
        intro a ha
        have h := real_inner_self_eq_norm_sq (WithLp.toLp 2 a)
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, ha] at h
        nlinarith [norm_nonneg (WithLp.toLp 2 a)]
      have hinner : ∀ a b : Fin 4 → ℝ,
          inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = a ⬝ᵥ b := by
        intro a b
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      obtain ⟨vE, hvE, huvE, hcap⟩ := inner_le_inner_of_cap (hn u hu) (hn w' hw') hC0 hC1
        (by rwa [hinner]) (by rwa [hinner])
      set vh : Fin 4 → ℝ := WithLp.ofLp vE
      have hvE' : vE = WithLp.toLp 2 vh := rfl
      have hvh : vh ⬝ᵥ vh = 1 := by
        have h := real_inner_self_eq_norm_sq vE
        rw [hvE', hinner, ← hvE', hvE] at h
        simpa using h
      have huvh : u ⬝ᵥ vh = C := by rw [← hinner, ← hvE']; exact huvE
      obtain ⟨x, hx⟩ := hcov vh hvh
      have hsq : C ^ 2 ≤ (vh ⬝ᵥ v x) ^ 2 := by
        have h1 : 1 - (vh ⬝ᵥ v x) ^ 2 ≤ ε ^ 2 := by
          have := Real.sqrt_le_left hε0 |>.mp hx
          linarith
        linarith
      set t : ℝ := if 0 ≤ vh ⬝ᵥ v x then 1 else -1
      have ht2 : t ^ 2 = 1 := by simp only [t]; split_ifs <;> norm_num
      set y := t • v x
      have hy : y ⬝ᵥ y = 1 := by
        simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv x]
        nlinarith
      have hvy : C ≤ vh ⬝ᵥ y := by
        have habs : vh ⬝ᵥ y = |vh ⬝ᵥ v x| := by
          simp only [y, dotProduct_smul, smul_eq_mul, t]
          split_ifs with h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg (lt_of_not_ge h)]; ring
        rw [habs]
        exact (sq_le_sq₀ hC0 (abs_nonneg _)).mp (by rw [sq_abs]; exact hsq)
      have hcapy := hcap (WithLp.toLp 2 y) (hn y hy) (by rw [hvE', hinner]; exact hvy)
      rw [hinner, hinner] at hcapy
      -- `x ∈ X̂` by the triangle inequality through `vh`
      have hvhx : √(1 - (u ⬝ᵥ vh) ^ 2) ≤ ε := by
        rw [huvh, hC2, show 1 - (1 - ε ^ 2) = ε ^ 2 by ring, Real.sqrt_sq hε0]
      refine ⟨⟨x, (hP x).mpr (htri hu hvh hvhx hx)⟩, ?_⟩
      change (u ⬝ᵥ w) ^ 2 - (v x ⬝ᵥ w) ^ 2 ≤ c
      have e1 : (u ⬝ᵥ w) ^ 2 = (u ⬝ᵥ w') ^ 2 := by
        simp only [w', dotProduct_smul, smul_eq_mul, mul_pow, hs2, one_mul]
      have e2 : (v x ⬝ᵥ w) ^ 2 = (w' ⬝ᵥ y) ^ 2 := by
        simp only [w', y, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_pow, hs2, ht2,
          one_mul, dotProduct_comm w (v x)]
      rw [e1, e2]
      nlinarith
  obtain ⟨q', hq0, hq1, hq⟩ := exists_simplex_sq_sub_le u (fun y : Subtype P => v y) hc0 htest
  set q : X → ℝ := fun x => if h : P x then q' ⟨x, h⟩ else 0
  have hqz : ∀ x, ¬ P x → q x = 0 := fun x h => by simp [q, h]
  have hqsum : ∀ (f : X → ℝ), ∑ x, q x * f x = ∑ y : Subtype P, q' y * f y := by
    intro f
    rw [sum_eq_sum_subtype_of_zero P _ fun x hx => by rw [hqz x hx, zero_mul]]
    exact Finset.sum_congr rfl fun y _ => by simp [q, y.2]
  have hqs : q ∈ probSimplex X := by
    refine ⟨fun x => ?_, ?_⟩
    · simp only [q]; split_ifs <;> simp [hq0]
    · have := hqsum fun _ => 1
      simp only [mul_one] at this
      rw [this, hq1]
  refine ⟨q, hqs, fun x hx => by_contra fun h => hx (hqz x h), ?_⟩
  rw [hmix]
  refine diamondError_magicUnitary_mixture_le hu hv hqs.1 hqs.2 hc0 fun w hw => ?_
  rw [hqsum fun x => (v x ⬝ᵥ w) ^ 2]
  exact hq w hw

open scoped Classical in
/-- **[AKT, `lemma:support`]** For an `ε`-cover `Vₓ` of the qubit unitaries and a qubit target
`U`, the optimal mixture over `X` equals the optimal mixture over
`X̂ = {x | diamondError(Ad_U, Ad_{Vₓ}) ≤ 2ε}` (which is nonempty). -/
theorem mixtureError_support_eq [Nonempty X] {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) {V : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) {ε : ℝ}
    (hcover : ∀ W ∈ unitaryGroup (Fin 2) ℂ, ∃ x, diamondError (adConj W) (adConj (V x)) ≤ ε) :
    Nonempty {x // diamondError (adConj U) (adConj (V x)) ≤ 2 * ε} ∧
      mixtureError U (fun y : {x // diamondError (adConj U) (adConj (V x)) ≤ 2 * ε} => V y) =
        mixtureError U V := by
  set P : X → Prop := fun x => diamondError (adConj U) (adConj (V x)) ≤ 2 * ε
  have hne : Nonempty (Subtype P) := by
    obtain ⟨x, hx⟩ := hcover U hU
    have h0 := diamondError_nonneg (adConj U) (adConj (V x))
    exact ⟨⟨x, show _ ≤ 2 * ε by linarith⟩⟩
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp, hpe⟩ := exists_mixtureError_eq U fun x => mem_unitaryGroup_iff'.mp (hV x)
    obtain ⟨q, hq, hqP, hqle⟩ := exists_mixture_supported_le hU hV hcover hp
    have hqz : ∀ x, ¬ P x → q x = 0 := fun x hx => by_contra fun h => hx (hqP x h)
    set q' : Subtype P → ℝ := fun y => q y
    have hq' : q' ∈ probSimplex (Subtype P) := by
      refine ⟨fun y => hq.1 y, ?_⟩
      rw [← hq.2, sum_eq_sum_subtype_of_zero P q hqz]
    have heq : mixtureDiamondError U (fun y : Subtype P => V y) q' =
        mixtureDiamondError U V q := by
      simp only [mixtureDiamondError]
      rw [sum_eq_sum_subtype_of_zero P (fun x => (q x : ℂ) • adConj (V x))
        fun x hx => by rw [hqz x hx, Complex.ofReal_zero, zero_smul]]
    calc mixtureError U (fun y : Subtype P => V y) ≤ mixtureDiamondError U _ q' :=
          mixtureError_le hq'
      _ = mixtureDiamondError U V q := heq
      _ ≤ mixtureDiamondError U V p := hqle
      _ = mixtureError U V := hpe
  · refine le_mixtureError fun q' hq' => ?_
    set q : X → ℝ := fun x => if h : P x then q' ⟨x, h⟩ else 0
    have hqz : ∀ x, ¬ P x → q x = 0 := fun x h => by simp [q, h]
    have hq : q ∈ probSimplex X := by
      refine ⟨fun x => ?_, ?_⟩
      · simp only [q]; split_ifs <;> simp [hq'.1]
      · rw [sum_eq_sum_subtype_of_zero P q hqz, ← hq'.2]
        exact Finset.sum_congr rfl fun y _ => by simp [q, y.2]
    have heq : mixtureDiamondError U V q =
        mixtureDiamondError U (fun y : Subtype P => V y) q' := by
      simp only [mixtureDiamondError]
      rw [sum_eq_sum_subtype_of_zero P (fun x => (q x : ℂ) • adConj (V x))
        fun x hx => by rw [hqz x hx, Complex.ofReal_zero, zero_smul]]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => by simp [q, y.2])
    rw [← heq]
    exact mixtureError_le hq

end Support

end NLQC.Core
