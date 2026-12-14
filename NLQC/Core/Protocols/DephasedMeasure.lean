module

public import NLQC.Core.Protocols.StateTests
public import NLQC.Core.Localization.MeasureCopy

@[expose] public section

/-!
# Dephased channels close to a basis measurement

A channel `Φ` that reads out an orthonormal basis `w_a` almost perfectly (output `g a` with
total failure probability `F = Σ_a (1 - ⟨g a| Φ(|w_a⟩⟨w_a|) |g a⟩)`) is, after dephasing its
output, close in diamond norm to the measurement `measureMap w g`:

* `diamondError_dephased_le`: `D⋄(Dph ∘ Φ, measureMap w g) ≤ F + |L| (|L| - 1) √F` for any map
  `Dph` that keeps exactly the diagonal of its input and an injective labelling `g`.

Ingredients:
* `traceNorm_vecMulVec_le`: `‖x y†‖₁ ≤ ‖x‖ ‖y‖`;
* `traceNorm_le_sum_basis`: `‖K‖₁ ≤ Σ_{a,b} |⟨w̄_a| K |w̄_b⟩|` for an orthonormal basis;
* `diamondNorm_le_sum_diagBlock`: for a map with diagonal outputs, the Choi bound
  (`diamondNorm_le_card_mul_traceNorm_choiMatrix`) gives `‖Δ‖⋄ ≤ Σ_o ‖Δ_o‖₁`, where
  `Δ_o = (Δ(|i⟩⟨j|)_{oo})_{ij}`;
* `norm_channel_vecMulVec_le`: Cauchy–Schwarz,
  `|Φ(|x⟩⟨y|)_{oo}| ≤ √Φ(|x⟩⟨x|)_{oo} √Φ(|y⟩⟨y|)_{oo}` for a channel.

Used for the success-probability form of `f`-measure (`def:qubitfbb84` of arXiv:2505.23893v3).
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Core.Broadcast
open scoped ComplexOrder Matrix.Norms.Frobenius Kronecker

section RankOne

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Rank-one operators**: `‖x y†‖₁ ≤ ‖x‖ ‖y‖`. -/
theorem traceNorm_vecMulVec_le (x y : n → ℂ) :
    traceNorm (vecMulVec x (star y)) ≤ √(∑ i, ‖x i‖ ^ 2) * √(∑ i, ‖y i‖ ^ 2) := by
  have h := traceNorm_kronecker_vecMulVec_le (1 : Matrix Unit Unit ℂ) x y
  have e : (1 : Matrix Unit Unit ℂ) ⊗ₖ vecMulVec x (star y) =
      (vecMulVec x (star y)).submatrix (Equiv.punitProd n) (Equiv.punitProd n) := by
    ext p q
    simp [kroneckerMap_apply]
  have h1 : traceNorm (1 : Matrix Unit Unit ℂ) = 1 := by
    rw [show (1 : Matrix Unit Unit ℂ) = Matrix.single () () 1 by
      ext i j
      simp]
    exact traceNorm_single_self ()
  have hcol : ∀ z : n → ℂ, ‖(Matrix.of fun i (_ : Unit) => z i)‖ = √(∑ i, ‖z i‖ ^ 2) :=
    fun z => by
      rw [← Real.sqrt_sq (norm_nonneg _), frobNorm_sq]
      simp
  rw [e, traceNorm_submatrix_equiv, h1, one_mul, hcol, hcol] at h
  exact h

end RankOne

section Basis

variable {L ι : Type} [Fintype L] [Fintype ι] [DecidableEq ι]

/-- **Trace norm from the entries in an orthonormal basis**:
`‖K‖₁ ≤ Σ_{a,b} |Σ_{ij} w_a(i) K_{ij} w̄_b(j)|`. -/
theorem traceNorm_le_sum_basis {w : L → ι → ℂ}
    (hc : ∀ q q', ∑ a, w a q * star (w a q') = if q = q' then 1 else 0)
    (hn : ∀ a, ∑ q, ‖w a q‖ ^ 2 = 1) (K : Matrix ι ι ℂ) :
    traceNorm K ≤ ∑ a, ∑ b, ‖∑ i, ∑ j, w a i * K i j * star (w b j)‖ := by
  obtain ⟨W, hWdef⟩ : ∃ W : Matrix L ι ℂ, W = Matrix.of w := ⟨_, rfl⟩
  have hWe : ∀ a i, W a i = w a i := fun a i => by rw [hWdef]; rfl
  have hW : Wᴴ * W = 1 := by
    ext q q'
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert hc q' q using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_apply, hWe, hWe, mul_comm]
    · simp only [eq_comm]
  obtain ⟨C, hC⟩ : ∃ C, C = W * K * Wᴴ := ⟨_, rfl⟩
  have hCab : ∀ a b, C a b = ∑ i, ∑ j, w a i * K i j * star (w b j) := fun a b => by
    rw [hC]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hWe, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hK : K = ∑ a, ∑ b, C a b • vecMulVec (star (w a)) (w b) := by
    calc K = Wᴴ * C * W := by
          rw [hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc,
            hW, Matrix.mul_one]
      _ = _ := by
          ext k l
          simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
            Pi.star_apply, smul_eq_mul, Matrix.conjTranspose_apply, hWe, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
  have hr : ∀ a b, traceNorm (vecMulVec (star (w a)) (w b)) ≤ 1 := fun a b => by
    have h := traceNorm_vecMulVec_le (star (w a)) (star (w b))
    rw [star_star] at h
    refine h.trans (le_of_eq ?_)
    simp only [Pi.star_apply, norm_star, hn, Real.sqrt_one, mul_one]
  conv_lhs => rw [hK]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [traceNorm_smul, ← hCab]
  calc ‖C a b‖ * traceNorm (vecMulVec (star (w a)) (w b)) ≤ ‖C a b‖ * 1 :=
        mul_le_mul_of_nonneg_left (hr a b) (norm_nonneg _)
    _ = ‖C a b‖ := mul_one _

end Basis

section Diagonal

variable {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O]

/-- The diagonal block `Δ_o = (Δ(|i⟩⟨j|)_{oo})_{ij}` of a map at the output `o`. -/
def diagBlock (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix O O ℂ) (o : O) : Matrix ι ι ℂ :=
  Matrix.of fun i j => Δ (Matrix.single i j 1) o o

/-- **Diamond norm of a map with diagonal outputs**: `‖Δ‖⋄ ≤ Σ_o ‖Δ_o‖₁`. -/
theorem diamondNorm_le_sum_diagBlock [Nonempty ι] (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix O O ℂ)
    (hΔ : ∀ X o o', o ≠ o' → Δ X o o' = 0) :
    diamondNorm Δ ≤ ∑ o, traceNorm (diagBlock Δ o) := by
  have hJ : choiMatrix Δ =
      ∑ o, ((Fintype.card ι : ℂ)⁻¹) • (Matrix.single o o 1 ⊗ₖ diagBlock Δ o) := by
    ext ⟨o, i⟩ ⟨o', j⟩
    simp only [choiMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
      Matrix.single_apply, diagBlock, Matrix.of_apply, smul_eq_mul]
    by_cases h : o = o'
    · subst h
      rw [Finset.sum_eq_single o (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · rw [hΔ _ _ _ h, mul_zero]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      by_cases hb : b = o
      · subst hb
        simp [h]
      · simp [hb]
  have h := diamondNorm_le_card_mul_traceNorm_choiMatrix Δ
  rw [hJ] at h
  refine h.trans ?_
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn : ‖((Fintype.card ι : ℂ))⁻¹‖ = (Fintype.card ι : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  calc (Fintype.card ι : ℝ) * traceNorm (∑ o, ((Fintype.card ι : ℂ)⁻¹) •
        (Matrix.single o o 1 ⊗ₖ diagBlock Δ o))
      ≤ Fintype.card ι * ∑ o, (Fintype.card ι : ℝ)⁻¹ * traceNorm (diagBlock Δ o) := by
        refine mul_le_mul_of_nonneg_left ((traceNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun o _ => ?_)) hd.le
        rw [traceNorm_smul, hn]
        refine mul_le_mul_of_nonneg_left ((traceNorm_kronecker_le_mul _ _).trans ?_)
          (by positivity)
        rw [traceNorm_single_self, one_mul]
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

omit [Fintype O] [DecidableEq O] in
/-- The basis entries of a diagonal block are the diagonal outputs on rank-one inputs. -/
theorem sum_mul_diagBlock (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix O O ℂ) (o : O) (x y : ι → ℂ) :
    ∑ i, ∑ j, x i * diagBlock Δ o i j * star (y j) = Δ (vecMulVec x (star y)) o o := by
  have e : vecMulVec x (star y) = ∑ i, ∑ j, (x i * star (y j)) • Matrix.single i j (1 : ℂ) := by
    ext k l
    simp [Matrix.sum_apply, vecMulVec_apply, Matrix.single_apply, ite_and]
  rw [e]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagBlock,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Diagonal

section CauchySchwarz

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A rank-one input `|x⟩⟨y|` gives `(F x)(F y)†` before the partial trace. -/
theorem channelOf_vecMulVec_apply {ε : Type} [Fintype ε] (F : Matrix (κ × ε) ι ℂ)
    (x y : ι → ℂ) (o : κ) :
    channelOf F (vecMulVec x (star y)) o o =
      ∑ e, (∑ i, F (o, e) i * x i) * star (∑ i, F (o, e) i * y i) := by
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, vecMulVec_apply,
    Matrix.conjTranspose_apply, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq κ] in
/-- **Cauchy–Schwarz for channels**: `|Φ(|x⟩⟨y|)_{oo}| ≤ √Φ(|x⟩⟨x|)_{oo} √Φ(|y⟩⟨y|)_{oo}`. -/
theorem norm_channel_vecMulVec_le {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ)
    (x y : ι → ℂ) (o : κ) :
    ‖Φ (vecMulVec x (star y)) o o‖ ≤
      √(Φ (vecMulVec x (star x)) o o).re * √(Φ (vecMulVec y (star y)) o o).re := by
  obtain ⟨n, F, -, rfl⟩ := hΦ
  simp only [channelOf_vecMulVec_apply]
  set α : Fin n → ℂ := fun e => ∑ i, F (o, e) i * x i
  set β : Fin n → ℂ := fun e => ∑ i, F (o, e) i * y i
  have hre : ∀ γ : Fin n → ℂ, (∑ e, γ e * star (γ e)).re = ∑ e, ‖γ e‖ ^ 2 := fun γ => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  change ‖∑ e, α e * star (β e)‖ ≤ √(∑ e, α e * star (α e)).re * √(∑ e, β e * star (β e)).re
  rw [hre, hre]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end CauchySchwarz

section Dephased

variable {ι O L : Type} [Fintype ι] [DecidableEq ι] [Fintype O] [DecidableEq O] [Fintype L]
  [DecidableEq L]

omit [DecidableEq ι] [Fintype O] in
/-- The measurement's output on `|w_a⟩⟨w_b|` for an orthonormal family. -/
theorem measureMap_vecMulVec_basis {w : L → ι → ℂ}
    (ho : ∀ a b, ∑ q, star (w a q) * w b q = if a = b then 1 else 0) (g : L → O) (a b : L)
    (o : O) :
    measureMap w g (vecMulVec (w a) (star (w b))) o o = if a = b ∧ g a = o then 1 else 0 := by
  have hq : ∀ l, qform (w l) (vecMulVec (w a) (star (w b))) =
      (if l = a then 1 else 0) * (if b = l then 1 else 0) := fun l => by
    rw [← ho l a, ← ho b l]
    simp only [qform, dotProduct, Matrix.mulVec, vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [measureMap_apply, ↓reduceIte, hq]
  rw [Finset.sum_eq_single a (fun l _ hl => by simp [hl]) (by simp)]
  by_cases hab : a = b <;> by_cases hg : g a = o <;> simp [hab, hg, Ne.symm]

/-- **A dephased channel that reads out a basis is close to the basis measurement**: with
total failure probability `F = Σ_a (1 - ⟨g a| Φ(|w_a⟩⟨w_a|) |g a⟩)`,
`D⋄(Dph ∘ Φ, measureMap w g) ≤ F + |L| (|L| - 1) √F`. -/
theorem diamondError_dephased_le [Nonempty ι] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix O O ℂ}
    (hΦ : IsChannel Φ) {Dph : Matrix O O ℂ →ₗ[ℂ] Matrix O O ℂ}
    (hD : ∀ Y o o', Dph Y o o' = if o = o' then Y o o else 0) {w : L → ι → ℂ}
    (hc : ∀ q q', ∑ a, w a q * star (w a q') = if q = q' then 1 else 0)
    (ho : ∀ a b, ∑ q, star (w a q) * w b q = if a = b then 1 else 0) {g : L → O}
    (hg : Function.Injective g) :
    diamondError (Dph.comp Φ) (measureMap w g) ≤
      (∑ a, (1 - (Φ (vecMulVec (w a) (star (w a))) (g a) (g a)).re)) +
        (Fintype.card L * (Fintype.card L - 1) : ℝ) *
          √(∑ a, (1 - (Φ (vecMulVec (w a) (star (w a))) (g a) (g a)).re)) := by
  obtain ⟨p, hpdef⟩ : ∃ p : L → O → ℝ, p = fun a o => (Φ (vecMulVec (w a) (star (w a))) o o).re :=
    ⟨_, rfl⟩
  have hpe : ∀ a o, (Φ (vecMulVec (w a) (star (w a))) o o).re = p a o := fun a o => by rw [hpdef]
  simp only [hpe]
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ a, (1 - p a (g a)) := ⟨_, rfl⟩
  rw [← hF]
  have hn : ∀ a, ∑ q, ‖w a q‖ ^ 2 = 1 := fun a => by
    have h := congrArg Complex.re (ho a a)
    simp only [↓reduceIte, Complex.one_re, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hρ1 : ∀ a, trace (vecMulVec (w a) (star (w a))) = 1 := fun a => by
    have h := ho a a
    simp only [↓reduceIte] at h
    rw [← h]
    simp only [trace, diag, vecMulVec_apply, Pi.star_apply]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hΦρ := fun a => hΦ.posSemidef (posSemidef_vecMulVec_self_star (w a))
  have hΦρ1 : ∀ a, trace (Φ (vecMulVec (w a) (star (w a)))) = 1 := fun a => by
    rw [hΦ.trace_eq, hρ1]
  have hp : ∀ a o, 0 ≤ p a o ∧ p a o ≤ 1 := fun a o => by
    rw [← hpe]
    exact ⟨(re_diag_le_one (hΦρ a) (hΦρ1 a) o).1, (re_diag_le_one (hΦρ a) (hΦρ1 a) o).2.1⟩
  have hpsum : ∀ a, ∑ o, p a o = 1 := fun a => by
    have h := congrArg Complex.re (hΦρ1 a)
    rw [trace, Complex.re_sum, Complex.one_re] at h
    simpa only [diag, hpe] using h
  have hfail0 : ∀ a, 0 ≤ 1 - p a (g a) := fun a => sub_nonneg.mpr (hp a (g a)).2
  have hfailF : ∀ a, 1 - p a (g a) ≤ F := fun a => by
    rw [hF]
    exact Finset.single_le_sum (f := fun a => 1 - p a (g a)) (fun b _ => hfail0 b)
      (Finset.mem_univ a)
  have hF0 : 0 ≤ F := hF ▸ Finset.sum_nonneg fun a _ => hfail0 a
  have hrest : ∀ a, ∑ o ∈ Finset.univ.erase (g a), p a o = 1 - p a (g a) := fun a => by
    have := Finset.add_sum_erase Finset.univ (p a) (Finset.mem_univ (g a))
    linarith [hpsum a]
  -- off-diagonal outputs
  have hoff : ∀ a b, a ≠ b →
      ∑ o, ‖Φ (vecMulVec (w a) (star (w b))) o o‖ ≤ 2 * √F := by
    intro a b hab
    have hgab : g a ≠ g b := fun h => hab (hg h)
    have hpb : p b (g a) ≤ 1 - p b (g b) := by
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {g a, g b})
        (fun o _ _ => (hp b o).1)
      rw [Finset.sum_pair hgab, hpsum b] at h2
      linarith
    have hsub : ∑ o ∈ Finset.univ.erase (g a), p b o ≤ 1 := by
      rw [← hpsum b]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun o _ _ => (hp b o).1)
    have h1 : √(p a (g a)) * √(p b (g a)) ≤ √F := by
      rw [← one_mul √F]
      exact mul_le_mul ((Real.sqrt_le_sqrt (hp a (g a)).2).trans_eq Real.sqrt_one)
        (Real.sqrt_le_sqrt (hpb.trans (hfailF b))) (Real.sqrt_nonneg _) zero_le_one
    have h2 : ∑ o ∈ Finset.univ.erase (g a), √(p a o) * √(p b o) ≤ √F := by
      refine (Real.sum_sqrt_mul_sqrt_le _ (fun o => (hp a o).1) (fun o => (hp b o).1)).trans ?_
      rw [hrest a, ← mul_one √F]
      exact mul_le_mul (Real.sqrt_le_sqrt (hfailF a))
        ((Real.sqrt_le_sqrt hsub).trans_eq Real.sqrt_one) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    calc ∑ o, ‖Φ (vecMulVec (w a) (star (w b))) o o‖ ≤ ∑ o, √(p a o) * √(p b o) :=
          Finset.sum_le_sum fun o _ => by
            have := norm_channel_vecMulVec_le hΦ (w a) (w b) o
            rwa [hpe, hpe] at this
      _ = √(p a (g a)) * √(p b (g a)) +
            ∑ o ∈ Finset.univ.erase (g a), √(p a o) * √(p b o) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      _ ≤ √F + √F := add_le_add h1 h2
      _ = 2 * √F := by ring
  -- the difference map
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = Dph.comp Φ - measureMap w g := ⟨_, rfl⟩
  have hΔ : ∀ X o o', o ≠ o' → Δ X o o' = 0 := fun X o o' h => by
    rw [hΔdef, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.sub_apply, hD,
      measureMap_apply]
    simp [h]
  have hentry : ∀ a b o, Δ (vecMulVec (w a) (star (w b))) o o =
      Φ (vecMulVec (w a) (star (w b))) o o - if a = b ∧ g a = o then 1 else 0 := fun a b o => by
    rw [hΔdef, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.sub_apply, hD,
      measureMap_vecMulVec_basis ho]
    simp only [↓reduceIte]
  have hdiag : ∀ a, ∑ o, ‖Δ (vecMulVec (w a) (star (w a))) o o‖ = 2 * (1 - p a (g a)) :=
    fun a => by
      have h := sum_norm_diag_sub_single (hΦρ a) (hΦρ1 a) (g a)
      rw [hpe] at h
      rw [← h]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hentry]
      simp only [true_and, eq_comm (a := g a)]
  have hblock : ∀ o, traceNorm (diagBlock Δ o) ≤
      ∑ a, ∑ b, ‖Δ (vecMulVec (w a) (star (w b))) o o‖ := fun o =>
    (traceNorm_le_sum_basis hc hn _).trans_eq (by simp only [sum_mul_diagBlock])
  have hsum : ∑ o, ∑ a, ∑ b, ‖Δ (vecMulVec (w a) (star (w b))) o o‖ ≤
      ∑ _a : L, (2 * (1 - p _a (g _a)) + (Fintype.card L - 1 : ℝ) * (2 * √F)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag]
    refine add_le_add le_rfl ?_
    have hcard : ((Finset.univ.erase a).card : ℝ) = Fintype.card L - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨a⟩)]
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b hb => ?_
    have hab : a ≠ b := fun h => (Finset.ne_of_mem_erase hb) h.symm
    refine le_of_eq_of_le (Finset.sum_congr rfl fun o _ => ?_) (hoff a b hab)
    rw [hentry]
    simp only [hab, false_and, ↓reduceIte, sub_zero]
  unfold diamondError
  rw [← hΔdef]
  have h1 := (diamondNorm_le_sum_diagBlock Δ hΔ).trans (Finset.sum_le_sum fun o _ => hblock o)
  have h2 := h1.trans hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← hF] at h2
  nlinarith [Real.sqrt_nonneg F]

end Dephased

end NLQC.Core
