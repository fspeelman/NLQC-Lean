module

public import NLQC.Core.Unitaries.QubitMixedUnitary
public import NLQC.Core.Protocols.FiniteTable

@[expose] public section

/-!
# Pure inputs suffice for real combinations of unitary conjugations

Source: the tester reduction behind Akibue–Kato–Tani, arXiv:2301.06307v2, `prop:SDP` and
Appendix `appendix:tester`.

For `Δ = ∑ₖ cₖ Ad_{Vₖ}` with real `cₖ`, the all-ancilla diamond norm (whose tests are all
inputs of trace norm at most one) is attained on pure inputs: if
`‖(Δ ⊗ id_β)(|w⟩⟨w|)‖₁ ≤ S` for every unit vector `w` and every finite ancilla `β`, then
`‖Δ‖⋄ ≤ S` (`diamondNorm_le_of_pure`). Two steps:

* every matrix is a combination `∑ₖ sₖ |uₖ⟩⟨vₖ|` of rank-one matrices with unit `uₖ`,
  `‖vₖ‖ ≤ 1` and `∑ sₖ = ‖X‖₁` (`exists_rankOne_decomposition`, from the Schmidt
  coordinates);
* the off-diagonal block `B` of a Hermitian `M = [[A, B], [B†, C]]` has
  `‖B‖₁ ≤ ‖M‖₁ / 2` (`traceNorm_offDiag_le`), and `(Δ ⊗ id)(|u⟩⟨v|)` is twice the
  off-diagonal block of `(Δ ⊗ id ⊗ id₂)(|w⟩⟨w|)` with `w = (u ⊗ |0⟩ + v ⊗ |1⟩)/√2`.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker ComplexOrder

section OffDiagonal

variable {p : Type} [Fintype p] [DecidableEq p]

/-- The selection of the block `a` of `p × Fin 2`. -/
def blockSel (a : Fin 2) : Matrix p (p × Fin 2) ℂ := of fun i q => if q = (i, a) then 1 else 0

/-- The block anti-diagonal `[[0, c T], [c̄ T†, 0]]`. -/
def kAntidiag (T : Matrix p p ℂ) (c : ℂ) : Matrix (p × Fin 2) (p × Fin 2) ℂ := of fun x y =>
  if x.2 = 0 ∧ y.2 = 1 then c * T x.1 y.1
  else if x.2 = 1 ∧ y.2 = 0 then star c * star (T y.1 x.1) else 0

theorem sub_kAntidiag_posSemidef (T : Matrix p p ℂ) (hT : opNorm T ≤ 1) (c : ℂ)
    (hc : star c * c = 1) :
    ((1 : ℝ) ^ 2 • (1 : Matrix (p × Fin 2) (p × Fin 2) ℂ) -
      (kAntidiag T c)ᴴ * kAntidiag T c).PosSemidef := by
  have h1 := sub_conjTranspose_mul_self_posSemidef (c := 1) T hT
  have h2 := sub_conjTranspose_mul_self_posSemidef (c := 1) Tᴴ
    (by rw [opNorm_conjTranspose]; exact hT)
  rw [one_pow, one_smul] at h1 h2 ⊢
  have hsum := (h2.conjTranspose_mul_mul_same (blockSel 0)).add
    (h1.conjTranspose_mul_mul_same (blockSel 1))
  convert hsum using 1
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [kAntidiag, blockSel, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
    conjTranspose_conjTranspose]
  have hc' : (starRingEnd ℂ) c * c = 1 := hc
  fin_cases a <;> fin_cases b <;> simp [Prod.ext_iff, star_mul', Finset.sum_ite_eq]
  · exact Finset.sum_congr rfl fun x _ => by
      linear_combination (T i x * (starRingEnd ℂ) (T j x)) * hc'
  · exact Finset.sum_congr rfl fun x _ => by
      linear_combination ((starRingEnd ℂ) (T x i) * T x j) * hc'

omit [DecidableEq p] in
theorem frobInner_kAntidiag (T : Matrix p p ℂ) (c : ℂ) (M : Matrix (p × Fin 2) (p × Fin 2) ℂ)
    (hM : M.IsHermitian) :
    frobInner (kAntidiag T c) M =
      star c * frobInner T (of fun i j => M (i, 0) (j, 1)) +
        c * star (frobInner T (of fun i j => M (i, 0) (j, 1))) := by
  have hM' : ∀ i j, M (i, 1) (j, 0) = star (M (j, 0) (i, 1)) := fun i j => by
    rw [← hM.apply]
  simp only [frobInner, kAntidiag, of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hM',
    star_sum, star_mul', star_star, Finset.mul_sum]
  simp
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **Off-diagonal blocks of Hermitian matrices**: `‖B‖₁ ≤ ‖[[A, B], [B†, C]]‖₁ / 2`. -/
theorem traceNorm_offDiag_le (M : Matrix (p × Fin 2) (p × Fin 2) ℂ) (hM : M.IsHermitian) :
    traceNorm (of fun i j => M (i, 0) (j, 1)) ≤ traceNorm M / 2 := by
  apply traceNorm_le
  intro T hT
  set z := frobInner T (of fun i j => M (i, 0) (j, 1))
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact div_nonneg (traceNorm_nonneg _) (by norm_num)
  have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  set c : ℂ := z / ‖z‖
  have hzz : star z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hcz : star c = star z / ‖z‖ := by
    simp only [c, star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hc : star c * c = 1 := by
    rw [hcz]
    simp only [c]
    rw [div_mul_div_comm, hzz, ← sq, div_self (pow_ne_zero 2 hzn)]
  have hK : opNorm (kAntidiag T c) ≤ 1 :=
    opNorm_le_of_conjTranspose_mul_self_le _ zero_le_one (sub_kAntidiag_posSemidef T hT c hc)
  have h := norm_frobInner_le_traceNorm M (kAntidiag T c) hK
  rw [frobInner_kAntidiag T c M hM] at h
  have he : star c * z + c * star z = 2 * (‖z‖ : ℂ) := by
    rw [hcz]
    simp only [c]
    have h2 : z * star z = (‖z‖ : ℂ) ^ 2 := by rw [mul_comm]; exact hzz
    field_simp
    rw [hzz]
    ring
  rw [he] at h
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, norm_norm] at h
  linarith

end OffDiagonal

section RankOne

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Rank-one decomposition with trace-norm weights**: `A = ∑ₖ sₖ |uₖ⟩⟨vₖ|` with unit
`uₖ`, `‖vₖ‖ ≤ 1`, `sₖ ≥ 0` and `∑ₖ sₖ = ‖A‖₁`. -/
theorem exists_rankOne_decomposition (A : Matrix m n ℂ) :
    ∃ (s : m → ℝ) (u : m → m → ℂ) (v : m → n → ℂ), (∀ k, 0 ≤ s k) ∧
      ∑ k, s k = traceNorm A ∧ (∀ k, star (u k) ⬝ᵥ u k = 1) ∧
      (∀ k, (star (v k) ⬝ᵥ v k).re ≤ 1) ∧
      A = ∑ k, (s k : ℂ) • vecMulVec (u k) (star (v k)) := by
  obtain ⟨V, hV, hV', hg⟩ := exists_schmidt_coordinates A
  set N := Vᴴ * A
  set w := schmidtWeights A
  have hrow : ∀ k, ∑ j, N k j * star (N k j) = (w k : ℂ) := by
    intro k
    have := congrFun (congrFun hg k) k
    simpa [Matrix.mul_apply, conjTranspose_apply] using this
  have hzero : ∀ k, w k = 0 → ∀ j, N k j = 0 := by
    intro k hk j
    have h := hrow k
    rw [hk, Complex.ofReal_zero] at h
    have hre : ∑ j, Complex.normSq (N k j) = 0 := by
      have := congrArg Complex.re h
      simpa [Complex.mul_conj, Complex.re_sum] using this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hre j
      (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp this
  have hA : A = V * N := by
    rw [← Matrix.mul_assoc, show V * Vᴴ = 1 by simpa [IsIsometry] using hV', Matrix.one_mul]
  refine ⟨fun k => √(w k), fun k i => V i k,
    fun k j => if w k = 0 then 0 else star (N k j) / (√(w k) : ℂ), fun k => Real.sqrt_nonneg _,
    (traceNorm_eq_sum_sqrt_schmidtWeights A).symm, fun k => ?_, fun k => ?_, ?_⟩
  · have := congrFun (congrFun hV k) k
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct] using this
  · by_cases hk : w k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hpos : 0 < w k := lt_of_le_of_ne (schmidtWeights_nonneg A k) (Ne.symm hk)
      have hs : ((√(w k) : ℝ) : ℂ) ^ 2 = (w k : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
      have hsne : ((√(w k) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      have : star (fun j => star (N k j) / ((√(w k) : ℝ) : ℂ)) ⬝ᵥ
          (fun j => star (N k j) / ((√(w k) : ℝ) : ℂ)) = 1 := by
        simp only [dotProduct, Pi.star_apply, star_div₀, Complex.star_def,
          Complex.conj_ofReal]
        rw [show (∑ j, (starRingEnd ℂ) ((starRingEnd ℂ) (N k j)) / ((√(w k) : ℝ) : ℂ) *
            ((starRingEnd ℂ) (N k j) / ((√(w k) : ℝ) : ℂ))) =
            (∑ j, N k j * star (N k j)) / ((√(w k) : ℝ) : ℂ) ^ 2 by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by simp; ring]
        rw [hrow, hs, div_self (by exact_mod_cast hpos.ne')]
      rw [this, Complex.one_re]
  · rw [hA]
    ext i j
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : w k = 0
    · simp [hk, hzero k hk j]
    · have hsne : ((√(w k) : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < w k := lt_of_le_of_ne (schmidtWeights_nonneg A k) (Ne.symm hk)
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      simp only [hk, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
      field_simp

end RankOne

section Pure

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(u ⊗ |0⟩ + v ⊗ |1⟩)/√2`, with the qubit flag last in the ancilla. -/
noncomputable def blockVec {α : Type} (u v : ι × α → ℂ) : ι × (α × Fin 2) → ℂ :=
  fun q => invSqrtTwo * (if q.2.2 = 0 then u (q.1, q.2.1) else v (q.1, q.2.1))

omit [DecidableEq ι] in
theorem re_dotProduct_blockVec {α : Type} [Fintype α] (u v : ι × α → ℂ) :
    (star (blockVec u v) ⬝ᵥ blockVec u v).re =
      ((star u ⬝ᵥ u).re + (star v ⬝ᵥ v).re) / 2 := by
  have hs : star invSqrtTwo * invSqrtTwo = 1 / 2 := by rw [star_invSqrtTwo, invSqrtTwo_sq]
  have h : star (blockVec u v) ⬝ᵥ blockVec u v = (star u ⬝ᵥ u + star v ⬝ᵥ v) / 2 := by
    simp only [dotProduct, blockVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
    have e : ∀ x y : ℂ, star invSqrtTwo * star x * (invSqrtTwo * y) = (star x * y) / 2 :=
      fun x y => by linear_combination (star x * y) * hs
    simp only [e, ← Finset.sum_div]
    ring
  rw [h]
  simp [Complex.add_re]

/-- **The off-diagonal block trick**: `‖(Δ ⊗ id)(|u⟩⟨v|)‖₁ ≤ ‖(Δ ⊗ id ⊗ id₂)(|w⟩⟨w|)‖₁`
for `w = blockVec u v`, provided the latter output is Hermitian. -/
theorem traceNorm_amplify_rankOne_le (Δ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) {α : Type}
    [Fintype α] [DecidableEq α] (u v : ι × α → ℂ)
    (hH : (amplify Δ (α × Fin 2) (vecMulVec (blockVec u v) (star (blockVec u v)))).IsHermitian) :
    traceNorm (amplify Δ α (vecMulVec u (star v))) ≤
      traceNorm (amplify Δ (α × Fin 2) (vecMulVec (blockVec u v) (star (blockVec u v)))) := by
  set Y := amplify Δ (α × Fin 2) (vecMulVec (blockVec u v) (star (blockVec u v)))
  set e : (ι × α) × Fin 2 ≃ ι × (α × Fin 2) := Equiv.prodAssoc ι α (Fin 2)
  set M := Y.submatrix e e
  have hM : M.IsHermitian := hH.submatrix e
  have hB : amplify Δ α (vecMulVec u (star v)) = (2 : ℂ) • of fun q q' => M (q, 0) (q', 1) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [amplify_apply, M, Y, e, submatrix_apply, Equiv.prodAssoc_apply, of_apply,
      Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, blockVec, Pi.star_apply, star_mul',
      Fin.isValue, ↓reduceIte, one_ne_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [star_invSqrtTwo]
    linear_combination (-2 * Δ (single k l 1) i j * (u (k, a) * star (v (l, b)))) *
      invSqrtTwo_sq
  rw [hB, traceNorm_smul, ← traceNorm_submatrix_equiv Y e e]
  have := traceNorm_offDiag_le M hM
  simp only [Complex.norm_ofNat]
  linarith

theorem isHermitian_vecMulVec_star {n : Type*} (w : n → ℂ) :
    (vecMulVec w (star w)).IsHermitian := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem isHermitian_amplify_sum_adConj {X : Type*} [Fintype X] (c : X → ℝ)
    (V : X → Matrix ι ι ℂ) {β : Type} [Fintype β] [DecidableEq β]
    {Y : Matrix (ι × β) (ι × β) ℂ} (hY : Y.IsHermitian) :
    (amplify (∑ x, (c x : ℂ) • adConj (V x)) β Y).IsHermitian := by
  rw [amplify_sum_smul]
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_smul, ClassicalCommunication.amplify_adConj,
    (isHermitian_mul_mul_conjTranspose _ hY).eq, Complex.star_def, Complex.conj_ofReal]

/-- **Pure inputs attain the diamond norm** of a real combination of unitary conjugations. -/
theorem diamondNorm_le_of_pure {X : Type*} [Fintype X] (c : X → ℝ) (V : X → Matrix ι ι ℂ)
    {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ (β : Type) [Fintype β] [DecidableEq β] (w : ι × β → ℂ), (star w ⬝ᵥ w).re ≤ 1 →
      traceNorm (amplify (∑ x, (c x : ℂ) • adConj (V x)) β (vecMulVec w (star w))) ≤ S) :
    diamondNorm (∑ x, (c x : ℂ) • adConj (V x)) ≤ S := by
  apply diamondNorm_le
  intro a Y hY
  obtain ⟨s, u, v, hs, hsum, hu, hv, hdec⟩ := exists_rankOne_decomposition Y
  rw [hdec, map_sum]
  refine (traceNorm_sum_le _ _).trans ?_
  have hk : ∀ k, traceNorm (amplify (∑ x, (c x : ℂ) • adConj (V x)) (Fin a)
      ((s k : ℂ) • vecMulVec (u k) (star (v k)))) ≤ s k * S := by
    intro k
    rw [map_smul, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hs k)]
    refine mul_le_mul_of_nonneg_left ?_ (hs k)
    refine (traceNorm_amplify_rankOne_le _ (u k) (v k)
      (isHermitian_amplify_sum_adConj c V (isHermitian_vecMulVec_star _))).trans (hS _ _ ?_)
    rw [re_dotProduct_blockVec, hu k, Complex.one_re]
    linarith [hv k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [← Finset.sum_mul, hsum]
  nlinarith

end Pure

end NLQC.Core
