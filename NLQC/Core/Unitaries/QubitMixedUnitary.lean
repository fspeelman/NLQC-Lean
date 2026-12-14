module

public import NLQC.Core.Unitaries.MagicBasis
public import NLQC.Core.Localization.NiceBellLocalization
public import NLQC.Core.Models.ChoiMetrics
public import NLQC.Core.Models.StinespringDiamondContractivity

@[expose] public section

/-!
# Real combinations of qubit unitary channels

Source: Akibue–Kato–Tani, arXiv:2301.06307v2, `lemma:1QMES` and `lemma:1Qdiamondnorm`.

* `exists_phase_magic_real`: in the magic basis the vectorization of a `2 × 2` unitary is a
  real vector up to a global phase (the magic basis turns maximally entangled two-qubit vectors
  into real vectors).
* `exists_unitary_eigenbasis` (`lemma:1QMES`): a real combination `∑ₓ rₓ |Uₓ⟩⟩⟨⟨Uₓ|` of
  vectorized qubit unitaries is `∑ᵢ μᵢ |Wᵢ⟩⟩⟨⟨Wᵢ|/2` for four unitaries `Wᵢ` with orthogonal
  vectorizations: Hermitian combinations of maximally entangled projectors have a maximally
  entangled eigenbasis.
* `diamondNorm_eq_traceNorm_choiMatrix` (`lemma:1Qdiamondnorm`): for every real combination
  `Δ = ∑ₓ cₓ Ad_{Uₓ}` of qubit unitary channels, the diamond norm equals the trace norm of the
  normalized Choi matrix; in particular the maximally entangled input is optimal. For
  probability vectors `p`, `q` this is the paper's
  `‖∑ (p(x) - q(x)) Υₓ‖⋄ = ½‖∑ (p(x) - q(x)) J(Υₓ)‖₁` with its unnormalized Choi operator.

The restriction to real combinations of unitary channels on one qubit is essential; the
equality fails for general channel differences.
-/

namespace NLQC.Core

open Matrix Complex NLQC
open scoped Kronecker

section SpecialUnitary

/-- A `2 × 2` unitary with determinant `δ` satisfies `U₁₁ = δ Ū₀₀` and `U₁₀ = -δ Ū₀₁`. -/
theorem unitary_fin_two_entries {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    U 1 1 = U.det * star (U 0 0) ∧ U 1 0 = -(U.det * star (U 0 1)) := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hU
  have hadj : U.adjugate = U.det • Uᴴ := by
    calc U.adjugate = Uᴴ * U * U.adjugate := by rw [hUU, Matrix.one_mul]
      _ = U.det • Uᴴ := by rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h00 := congrFun (congrFun hadj 0) 0
  have h10 := congrFun (congrFun hadj 1) 0
  rw [adjugate_fin_two] at h00 h10
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Matrix.smul_apply, conjTranspose_apply, smul_eq_mul] at h00 h10
  exact ⟨h00, by rw [← h10, neg_neg]⟩

theorem star_det_mul_det {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    star U.det * U.det = 1 := by
  have h := congrArg det (mem_unitaryGroup_iff'.mp hU)
  rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at h

/-- **Magic coordinates of a qubit unitary are real up to a phase.** -/
theorem exists_phase_magic_real {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ z : ℂ, star z * z = 1 ∧ ∃ u : Fin 4 → ℝ,
      magicᴴ *ᵥ matVec U = fun k => z * (u k : ℂ) := by
  obtain ⟨z, hz2⟩ := IsAlgClosed.exists_pow_nat_eq U.det two_pos
  have hδ := star_det_mul_det hU
  have hz : star z * z = 1 := by
    have hd : Complex.normSq U.det = 1 := by
      have := Complex.normSq_eq_conj_mul_self (z := U.det)
      rw [← Complex.star_def, hδ] at this
      exact_mod_cast this
    have h2 : Complex.normSq z ^ 2 = 1 := by rw [← map_pow, hz2, hd]
    have h1 := (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) two_ne_zero).mp h2
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, h1, Complex.ofReal_one]
  obtain ⟨h11, h10⟩ := unitary_fin_two_entries hU
  rw [← hz2] at h11 h10
  have hz' : (starRingEnd ℂ) z * z = 1 := hz
  set w : Fin 4 → ℂ := fun k => (magicᴴ *ᵥ matVec U) k * star z
  have hw : ∀ k, star (w k) = w k := by
    intro k
    simp only [w]
    fin_cases k <;>
      simp [magic, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, matVec, h11, h10,
        star_invSqrtTwo, conj_invSqrtTwo]
    · linear_combination (invSqrtTwo * U 0 0 * (starRingEnd ℂ) z -
        invSqrtTwo * (starRingEnd ℂ) (U 0 0) * z) * hz'
    · linear_combination (-(I * invSqrtTwo * U 0 0 * (starRingEnd ℂ) z) -
        I * invSqrtTwo * (starRingEnd ℂ) (U 0 0) * z) * hz'
    · linear_combination (-(I * invSqrtTwo * U 0 1 * (starRingEnd ℂ) z) -
        I * invSqrtTwo * (starRingEnd ℂ) (U 0 1) * z) * hz'
    · linear_combination (invSqrtTwo * U 0 1 * (starRingEnd ℂ) z -
        invSqrtTwo * (starRingEnd ℂ) (U 0 1) * z) * hz'
  refine ⟨z, hz, fun k => (w k).re, funext fun k => ?_⟩
  have hk : ((w k).re : ℂ) = w k := Complex.conj_eq_iff_re.mp (hw k)
  rw [hk]
  simp only [w]
  linear_combination -(magicᴴ *ᵥ matVec U) k * hz

/-- The qubit unitary with real magic coordinates `o`:
`[[o₀ + i o₁, o₃ + i o₂], [-o₃ + i o₂, o₀ - i o₁]]`. -/
def magicUnitary (o : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![o 0 + o 1 * I, o 3 + o 2 * I; -o 3 + o 2 * I, o 0 - o 1 * I]

theorem magic_mulVec_ofReal (o : Fin 4 → ℝ) :
    magic *ᵥ (fun k => (o k : ℂ)) = invSqrtTwo • matVec (magicUnitary o) := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [magic, magicUnitary, Matrix.mulVec, dotProduct, Fin.sum_univ_four, matVec] <;> ring

theorem magicUnitary_mem {o : Fin 4 → ℝ} (ho : ∑ k, o k ^ 2 = 1) :
    magicUnitary o ∈ unitaryGroup (Fin 2) ℂ := by
  have h : ((o 0 : ℂ)) ^ 2 + (o 1 : ℂ) ^ 2 + (o 2 : ℂ) ^ 2 + (o 3 : ℂ) ^ 2 = 1 := by
    rw [Fin.sum_univ_four] at ho; exact_mod_cast ho
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicUnitary, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [I_sq] <;> linear_combination h

end SpecialUnitary

section Eigenbasis

variable {X : Type*} [Fintype X]

omit [Fintype X] in
theorem mul_vecMulVec_mul_conjTranspose {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (a b : n → ℂ) : A * vecMulVec a (star b) * Aᴴ = vecMulVec (A *ᵥ a) (star (A *ᵥ b)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem mul_diagonal_mul_conjTranspose {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (d : n → ℂ) :
    M * diagonal d * Mᴴ = ∑ i, d i • vecMulVec (fun p => M p i) (star fun p => M p i) := by
  ext p q
  simp only [Matrix.mul_apply, diagonal, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **[AKT, `lemma:1QMES`]** A real combination of the projectors onto vectorized qubit
unitaries is diagonal in an orthonormal basis `M` (`Mᴴ M = 1`) whose columns are vectorized
unitaries `Wᵢ/√2`, i.e. maximally entangled vectors. -/
theorem exists_unitary_eigenbasis (r : X → ℝ) {U : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ x, U x ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (M : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ) (μ : Fin 4 → ℝ)
      (W : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ),
      Mᴴ * M = 1 ∧ (∀ i, W i ∈ unitaryGroup (Fin 2) ℂ) ∧
      (∀ p i, M p i = invSqrtTwo * W i p.1 p.2) ∧
      ∑ x, (r x : ℂ) • vecMulVec (matVec (U x)) (star (matVec (U x))) =
        M * diagonal (fun i => (μ i : ℂ)) * Mᴴ := by
  choose z hz u hu using fun x => exists_phase_magic_real (hU x)
  set S : Matrix (Fin 4) (Fin 4) ℝ := ∑ x, r x • vecMulVec (u x) (u x)
  have hS : S.IsHermitian := by
    simp only [S, IsHermitian, conjTranspose_sum, conjTranspose_smul, star_trivial]
    refine Finset.sum_congr rfl fun x _ => ?_
    ext i j; simp [vecMulVec_apply]
  set O : Matrix (Fin 4) (Fin 4) ℝ := (hS.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  have hOO : Oᵀ * O = 1 := by
    have := Unitary.coe_star_mul_self hS.eigenvectorUnitary
    simpa [O, star_eq_conjTranspose] using this
  have hSO : S = O * diagonal hS.eigenvalues * Oᵀ := by
    conv_lhs => rw [hS.spectral_theorem]
    simp [O, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  set Oc : Matrix (Fin 4) (Fin 4) ℂ := O.map (↑)
  set M := magic * Oc
  have hOc : Ocᴴ * Oc = 1 := by
    ext i j
    have := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => ((A i j : ℝ) : ℂ)) hOO
    simp only [Matrix.mul_apply, transpose_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] at this
    have e : (Ocᴴ * Oc) i j = ∑ x, (O x i : ℂ) * (O x j : ℂ) := by
      simp [Oc, Matrix.mul_apply, Complex.conj_ofReal]
    rw [e, this]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hcols : ∀ i, ∑ k, O k i ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hOO i) i
    simpa [Matrix.mul_apply, sq] using this
  refine ⟨M, hS.eigenvalues, fun i => magicUnitary fun k => O k i, ?_, fun i =>
    magicUnitary_mem (hcols i), ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc magicᴴ,
      magic_conjTranspose_mul_self, Matrix.one_mul, hOc]
  · intro p i
    have h := congrFun (magic_mulVec_ofReal fun k => O k i) p
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, matVec] at h
    simp only [M, Oc, Matrix.mul_apply, Matrix.map_apply]
    exact h
  · -- the magic-basis conjugate of the left side is the real symmetric `S`
    set H := ∑ x, (r x : ℂ) • vecMulVec (matVec (U x)) (star (matVec (U x)))
    have hK : magicᴴ * H * magic = S.map (↑) := by
      have h1 : ∀ x, magicᴴ * vecMulVec (matVec (U x)) (star (matVec (U x))) * magic =
          vecMulVec (fun k => (u x k : ℂ)) (star fun k => (u x k : ℂ)) := by
        intro x
        have h := mul_vecMulVec_mul_conjTranspose magicᴴ (matVec (U x)) (matVec (U x))
        rw [conjTranspose_conjTranspose, hu x] at h
        rw [h]
        ext i j
        simp only [vecMulVec_apply, Pi.star_apply, star_mul']
        linear_combination (u x i : ℂ) * star (u x j : ℂ) * hz x
      simp only [H, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h1]
      ext i j
      simp [S, Matrix.sum_apply, vecMulVec_apply]
    have hH : H = magic * (magicᴴ * H * magic) * magicᴴ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, magic_mul_conjTranspose_self, Matrix.one_mul,
        Matrix.mul_assoc, magic_mul_conjTranspose_self, Matrix.mul_one]
    have hSc : S.map (↑) = Oc * diagonal (fun i => (hS.eigenvalues i : ℂ)) * Ocᴴ := by
      ext i j
      have e := congrFun (congrFun hSO i) j
      simp only [Matrix.map_apply]
      rw [e]
      simp [Oc, Matrix.mul_apply, diagonal]
    rw [hH, hK, hSc]
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Eigenbasis

section Diamond

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- A linear map on matrices is determined by its normalized Choi matrix. -/
theorem eq_of_choiMatrix_eq {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (h : choiMatrix Φ = choiMatrix Ψ) : Φ = Ψ := by
  ext X k l
  rw [linearMap_matrix_apply Φ X k l, linearMap_matrix_apply Ψ X k l]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e := congrFun (congrFun h (k, i)) (l, j)
  simp only [choiMatrix_apply] at e
  have : Nonempty ι := ⟨i⟩
  have hd : (Fintype.card ι : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  rw [mul_left_cancel₀ hd e]

omit [Fintype κ] [DecidableEq κ] in
theorem choiMatrix_sum_smul {X : Type*} [Fintype X] (c : X → ℂ)
    (Φ : X → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    choiMatrix (∑ x, c x • Φ x) = ∑ x, c x • choiMatrix (Φ x) := by
  ext p q
  simp [choiMatrix_apply, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

omit [Fintype κ] [DecidableEq κ] in
theorem amplify_sum_smul {X : Type*} [Fintype X] (c : X → ℂ)
    (Φ : X → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) {α : Type*} [Fintype α] [DecidableEq α]
    (Y : Matrix (ι × α) (ι × α) ℂ) :
    amplify (∑ x, c x • Φ x) α Y = ∑ x, c x • amplify (Φ x) α Y := by
  ext p q
  simp [amplify_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- A real combination of unitary channels has diamond norm at most `∑ |cₓ|`. -/
theorem diamondNorm_sum_smul_adConj_le {X : Type*} [Fintype X] (c : X → ℝ)
    {V : X → Matrix ι ι ℂ} (hV : ∀ x, IsIsometry (V x)) :
    diamondNorm (∑ x, (c x : ℂ) • adConj (V x)) ≤ ∑ x, |c x| := by
  apply diamondNorm_le
  intro a Y hY
  rw [amplify_sum_smul]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [traceNorm_smul, traceNorm_amplify_adConj_isometry (hV x), Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hY

end Diamond

section QubitDiamond

variable {X : Type*} [Fintype X]

theorem choiMatrix_adConj_qubit (U : Matrix (Fin 2) (Fin 2) ℂ) :
    choiMatrix (adConj U) = (1 / 2 : ℂ) • vecMulVec (matVec U) (star (matVec U)) := by
  rw [choiMatrix_adConj_eq_outer]
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_div]
  rfl

/-- **[AKT, `lemma:1Qdiamondnorm`]** For every real combination `Δ = ∑ₓ cₓ Ad_{Uₓ}` of qubit
unitary channels, `‖Δ‖⋄ = ‖J(Δ)‖₁` with the normalized Choi matrix `J`. -/
theorem diamondNorm_eq_traceNorm_choiMatrix (c : X → ℝ) {U : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ x, U x ∈ unitaryGroup (Fin 2) ℂ) :
    diamondNorm (∑ x, (c x : ℂ) • adConj (U x)) =
      traceNorm (choiMatrix (∑ x, (c x : ℂ) • adConj (U x))) := by
  refine le_antisymm ?_ (traceNorm_choiMatrix_le_diamondNorm _)
  obtain ⟨M, μ, W, hM, hW, hMW, hdec⟩ := exists_unitary_eigenbasis (fun x => c x / 2) hU
  have hchoi : choiMatrix (∑ x, (c x : ℂ) • adConj (U x)) =
      M * diagonal (fun i => (μ i : ℂ)) * Mᴴ := by
    rw [choiMatrix_sum_smul, ← hdec]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [choiMatrix_adConj_qubit, smul_smul]
    congr 1
    push_cast; ring
  have hchoiW : choiMatrix (∑ i, (μ i : ℂ) • adConj (W i)) =
      M * diagonal (fun i => (μ i : ℂ)) * Mᴴ := by
    rw [choiMatrix_sum_smul, mul_diagonal_mul_conjTranspose]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [choiMatrix_adConj_qubit, smul_smul]
    ext p q
    simp only [vecMulVec_apply, Pi.star_apply, matVec, Matrix.smul_apply, smul_eq_mul, hMW,
      star_mul', star_invSqrtTwo]
    linear_combination (-(μ i : ℂ) * W i p.1 p.2 * star (W i q.1 q.2)) * invSqrtTwo_sq
  have hΔ := eq_of_choiMatrix_eq (hchoi.trans hchoiW.symm)
  have htr : traceNorm (M * diagonal (fun i => (μ i : ℂ)) * Mᴴ) = ∑ i, |μ i| := by
    have hMi : IsIsometry M := hM
    rw [hMi.traceNorm_mul_adjoint_eq, hMi.traceNorm_mul_eq, traceNorm_diagonal_real]
  rw [hchoi, htr, hΔ]
  exact diamondNorm_sum_smul_adConj_le μ fun i => mem_unitaryGroup_iff'.mp (hW i)

end QubitDiamond

end NLQC.Core
