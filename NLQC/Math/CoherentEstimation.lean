module

public import NLQC.Math.RandomSwapTest
public import NLQC.Math.CfcIntertwining

@[expose] public section

/-!
# Coherent eigenvalue extraction with retained records
-/

namespace NLQC.Math

open Matrix Finset
open scoped ComplexOrder

/-! ### Squared norms of vectors -/

section VecNorm

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The squared Euclidean norm `‖v‖² = Re ⟨v, v⟩`. -/
noncomputable def vecNormSq (v : n → ℂ) : ℝ := (star v ⬝ᵥ v).re

theorem vecNormSq_nonneg (v : n → ℂ) : 0 ≤ vecNormSq v := by
  have := (Complex.le_def.1 (dotProduct_star_self_nonneg v)).1
  simpa [vecNormSq] using this

theorem star_dotProduct_self_eq_vecNormSq (v : n → ℂ) : star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [vecNormSq]
  · simp only [vecNormSq, Complex.ofReal_im, dotProduct, Complex.im_sum, Pi.star_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

@[simp] theorem vecNormSq_zero : vecNormSq (0 : n → ℂ) = 0 := by simp [vecNormSq]

@[simp] theorem vecNormSq_neg (v : n → ℂ) : vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]

theorem star_mulVec_dotProduct_mulVec_gram (A : Matrix m n ℂ) (u v : n → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = star u ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  symm
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

theorem vecNormSq_mulVec_of_isometry [DecidableEq n] {A : Matrix m n ℂ} (hA : Aᴴ * A = 1)
    (v : n → ℂ) : vecNormSq (A *ᵥ v) = vecNormSq v := by
  rw [vecNormSq, star_mulVec_dotProduct_mulVec_gram, hA, one_mulVec, vecNormSq]

/-- The parallelogram bound `‖u + v‖² ≤ 2‖u‖² + 2‖v‖²`. -/
theorem vecNormSq_add_le (u v : n → ℂ) :
    vecNormSq (u + v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have h : star (u + v) ⬝ᵥ (u + v) + star (u - v) ⬝ᵥ (u - v) =
      2 * (star u ⬝ᵥ u) + 2 * (star v ⬝ᵥ v) := by
    simp only [star_sub, star_add, sub_dotProduct, dotProduct_sub, add_dotProduct,
      dotProduct_add]
    ring
  have h2 := vecNormSq_nonneg (u - v)
  have h3 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at h3
  simp only [vecNormSq] at h2 ⊢
  linarith

theorem vecNormSq_sub_le (u v : n → ℂ) :
    vecNormSq (u - v) ≤ 2 * vecNormSq u + 2 * vecNormSq v := by
  have := vecNormSq_add_le u (-v)
  rwa [← sub_eq_add_neg, vecNormSq_neg] at this

theorem vecNormSq_eq_sum_normSq (v : n → ℂ) : vecNormSq v = ∑ i, Complex.normSq (v i) := by
  simp only [vecNormSq, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.normSq_apply]

theorem vecNormSq_real_smul (c : ℝ) (v : n → ℂ) :
    vecNormSq ((c : ℂ) • v) = c ^ 2 * vecNormSq v := by
  simp only [vecNormSq, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

/-- `Re Tr(M |y⟩⟨y| M†) = ‖M y‖²`. -/
theorem re_trace_mul_vecMulVec_mul_conjTranspose (M : Matrix m n ℂ) (y : n → ℂ) :
    (trace (M * vecMulVec y (star y) * Mᴴ)).re = vecNormSq (M *ᵥ y) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_conjTranspose, star_star, trace_vecMulVec,
    dotProduct_comm, vecNormSq]

/-- **Block decomposition** of `‖V x‖²` for `V : n × E → m`. -/
theorem vecNormSq_mulVec_prod {E : Type*} [Fintype E] (V : Matrix (n × E) m ℂ) (x : m → ℂ) :
    vecNormSq (V *ᵥ x) = ∑ e, vecNormSq (V.submatrix (fun i => (i, e)) id *ᵥ x) := by
  unfold vecNormSq
  rw [← Complex.re_sum]
  congr 1
  simp only [dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype m] in
/-- **Block decomposition** of `F† G` for `F, G : n × E → m`. -/
theorem conjTranspose_mul_eq_sum_submatrix {E : Type*} [Fintype E] (F G : Matrix (n × E) m ℂ) :
    Fᴴ * G = ∑ e, (F.submatrix (fun i => (i, e)) id)ᴴ * G.submatrix (fun i => (i, e)) id := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, submatrix_apply, id]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- `∑_w ‖K_w x‖² = ‖x‖²` for a complete Kraus family. -/
theorem sum_vecNormSq_mulVec_of_sum_eq_one [DecidableEq n] {R : Type*} [Fintype R]
    {K : R → Matrix m n ℂ} (hK : ∑ w, (K w)ᴴ * K w = 1) (x : n → ℂ) :
    ∑ w, vecNormSq (K w *ᵥ x) = vecNormSq x := by
  simp only [vecNormSq, star_mulVec_dotProduct_mulVec_gram]
  rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hK, one_mulVec]

/-- **Operator bound from a vector bound**: `‖A x‖² ≤ c ‖x‖²` for all `x` gives
`c - A†A ≥ 0`. -/
theorem posSemidef_smul_one_sub_of_vecNormSq_le [DecidableEq n] {A : Matrix m n ℂ} {c : ℝ}
    (h : ∀ x, vecNormSq (A *ᵥ x) ≤ c * vecNormSq x) :
    (c • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, star_trivial]
  · have e : star x ⬝ᵥ ((c • (1 : Matrix n n ℂ) - Aᴴ * A) *ᵥ x) =
        (((c * vecNormSq x - vecNormSq (A *ᵥ x)) : ℝ) : ℂ) := by
      rw [sub_mulVec, dotProduct_sub, ← star_mulVec_dotProduct_mulVec_gram, smul_mulVec,
        one_mulVec, dotProduct_smul, star_dotProduct_self_eq_vecNormSq,
        star_dotProduct_self_eq_vecNormSq]
      push_cast
      rw [Complex.real_smul]
    rw [e, Complex.zero_le_real]
    linarith [h x]

end VecNorm

/-! ### Orthogonal resolutions of the identity -/

section PVM

variable {n Λ : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [DecidableEq Λ]

/-- **An orthogonal resolution of the identity** (a projection-valued measure): Hermitian,
mutually orthogonal projections `P_λ` summing to `1`. -/
structure IsPVM (P : Λ → Matrix n n ℂ) : Prop where
  isHermitian : ∀ l, (P l).IsHermitian
  mul_eq : ∀ l l', P l * P l' = if l = l' then P l else 0
  sum_eq : ∑ l, P l = 1

namespace IsPVM

variable {P : Λ → Matrix n n ℂ} (hP : IsPVM P)
include hP

theorem mul_self (l : Λ) : P l * P l = P l := by simpa using hP.mul_eq l l

theorem vecNormSq_mulVec (l : Λ) (u : n → ℂ) :
    vecNormSq (P l *ᵥ u) = (star u ⬝ᵥ (P l *ᵥ u)).re := by
  rw [vecNormSq, star_mulVec_dotProduct_mulVec_gram, (hP.isHermitian l).eq, hP.mul_self]

/-- **Pythagoras for a PVM**: `∑_λ ‖P_λ u‖² = ‖u‖²`. -/
theorem sum_vecNormSq_mulVec (u : n → ℂ) : ∑ l, vecNormSq (P l *ᵥ u) = vecNormSq u := by
  simp only [hP.vecNormSq_mulVec]
  rw [← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hP.sum_eq, one_mulVec, vecNormSq]

/-- `‖u - P_e u‖² = ∑_{λ ≠ e} ‖P_λ u‖²`. -/
theorem vecNormSq_sub_mulVec (e : Λ) (u : n → ℂ) :
    vecNormSq (u - P e *ᵥ u) = ∑ l, if e ≠ l then vecNormSq (P l *ᵥ u) else 0 := by
  rw [← hP.sum_vecNormSq_mulVec (u - P e *ᵥ u)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mulVec_sub, mulVec_mulVec, hP.mul_eq]
  by_cases h : l = e
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The extraction error on one record: `∑_λ ‖δ_{eλ} u - P_λ u‖² = 2 ∑_{λ ≠ e} ‖P_λ u‖²`. -/
theorem sum_vecNormSq_ite_sub (e : Λ) (u : n → ℂ) :
    ∑ l, vecNormSq ((if e = l then u else 0) - P l *ᵥ u) =
      2 * ∑ l, if e ≠ l then vecNormSq (P l *ᵥ u) else 0 := by
  have h : ∀ l, vecNormSq ((if e = l then u else 0) - P l *ᵥ u) =
      (if e = l then vecNormSq (u - P e *ᵥ u) else 0) +
        (if e ≠ l then vecNormSq (P l *ᵥ u) else 0) := by
    intro l
    by_cases h : e = l
    · subst h; simp
    · simp [h]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hP.vecNormSq_sub_mulVec]
  ring

/-- **Commuting PVMs give a joint PVM** `P_a Q_b`. -/
theorem prod_of_commute {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] {Q : Λ' → Matrix n n ℂ}
    (hQ : IsPVM Q)
    (hPQ : ∀ a b, Commute (P a) (Q b)) : IsPVM fun l : Λ × Λ' => P l.1 * Q l.2 where
  isHermitian l := by
    unfold IsHermitian
    rw [conjTranspose_mul, (hP.isHermitian _).eq, (hQ.isHermitian _).eq, (hPQ _ _).eq]
  mul_eq l l' := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q l.2), ← (hPQ l'.1 l.2).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc, hP.mul_eq, hQ.mul_eq]
    rcases l with ⟨a, b⟩
    rcases l' with ⟨a', b'⟩
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  sum_eq := by
    rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_sum, ← Matrix.sum_mul, hP.sum_eq, hQ.sum_eq, Matrix.one_mul]

end IsPVM

/-- `∑_λ g(λ) P_λ`, block diagonal for the PVM `P`. -/
noncomputable def pvmSum (P : Λ → Matrix n n ℂ) (g : Λ → ℂ) : Matrix n n ℂ := ∑ l, g l • P l

theorem IsPVM.mul_pvmSum {P : Λ → Matrix n n ℂ} (hP : IsPVM P) (g : Λ → ℂ) (l : Λ) :
    P l * pvmSum P g = g l • P l := by
  simp only [pvmSum, Matrix.mul_sum, Matrix.mul_smul, hP.mul_eq, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- For unimodular `g`, `∑_λ g(λ) P_λ` is unitary. -/
theorem IsPVM.conjTranspose_pvmSum_mul_self {P : Λ → Matrix n n ℂ} (hP : IsPVM P)
    {g : Λ → ℂ} (hg : ∀ l, star (g l) * g l = 1) : (pvmSum P g)ᴴ * pvmSum P g = 1 := by
  have h : (pvmSum P g)ᴴ = pvmSum P (star g) := by
    simp only [pvmSum, conjTranspose_sum, conjTranspose_smul, (hP.isHermitian _).eq,
      Pi.star_apply]
  rw [h, pvmSum, Finset.sum_mul]
  simp only [Matrix.smul_mul, hP.mul_pvmSum, smul_smul, Pi.star_apply, hg, one_smul, hP.sum_eq]

end PVM

/-! ### Kraus records -/

section Kraus

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- The Kraus operator of a record `w = (w₀, …, w_{L-1})`: `A(w_{L-1}) ⋯ A(w₀)` (the first
round acts first). -/
noncomputable def krausProd (A : Ω → Matrix n n ℂ) : (L : ℕ) → (Fin L → Ω) → Matrix n n ℂ
  | 0, _ => 1
  | L + 1, w => krausProd A L (Fin.tail w) * A (w 0)

@[simp] theorem krausProd_zero (A : Ω → Matrix n n ℂ) (w : Fin 0 → Ω) : krausProd A 0 w = 1 :=
  rfl

@[simp] theorem krausProd_cons (A : Ω → Matrix n n ℂ) {L : ℕ} (ω : Ω) (w : Fin L → Ω) :
    krausProd A (L + 1) (Fin.cons ω w) = krausProd A L w * A ω := by
  simp [krausProd]

theorem sum_pi_fin_succ_cons [Fintype Ω] {β : Type*} [AddCommMonoid β] {L : ℕ}
    (f : (Fin (L + 1) → Ω) → β) :
    ∑ w, f w = ∑ ω, ∑ w : Fin L → Ω, f (Fin.cons ω w) := by
  rw [← (Fin.consEquiv fun _ => Ω).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Completeness of record Kraus operators.** -/
theorem sum_conjTranspose_krausProd_mul [Fintype Ω] {A : Ω → Matrix n n ℂ}
    (hA : ∑ ω, (A ω)ᴴ * A ω = 1) :
    ∀ L, ∑ w, (krausProd A L w)ᴴ * krausProd A L w = 1
  | 0 => by simp
  | L + 1 => by
    rw [sum_pi_fin_succ_cons]
    simp only [krausProd_cons, conjTranspose_mul]
    calc ∑ ω, ∑ w : Fin L → Ω, (A ω)ᴴ * (krausProd A L w)ᴴ * (krausProd A L w * A ω)
        = ∑ ω, (A ω)ᴴ * (∑ w : Fin L → Ω, (krausProd A L w)ᴴ * krausProd A L w) * A ω := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by rw [sum_conjTranspose_krausProd_mul hA L]; simpa using hA

theorem commute_krausProd {A : Ω → Matrix n n ℂ} {X : Matrix n n ℂ}
    (hA : ∀ ω, Commute (A ω) X) : ∀ L (w : Fin L → Ω), Commute (krausProd A L w) X
  | 0, _ => by simp
  | L + 1, w => by
    rw [krausProd]
    exact (commute_krausProd hA L _).mul_left (hA _)

/-- The outcome record of `w`, most recent outcome first (the convention of
`seqOutcomeExpect`). -/
def recordList {X : Type*} (f : Ω → X) {L : ℕ} (w : Fin L → Ω) : List X :=
  (List.ofFn fun i => f (w i)).reverse

theorem recordList_cons_append {X : Type*} (f : Ω → X) {L : ℕ} (ω : Ω) (w : Fin L → Ω)
    (h : List X) :
    recordList f (Fin.cons ω w : Fin (L + 1) → Ω) ++ h = recordList f w ++ (f ω :: h) := by
  simp [recordList, List.ofFn_succ]

/-- **Born rule through Kraus records**: for instruments `Φ_x(σ) = ∑_j A_{x,j} σ A_{x,j}†`,
the expectation of a function of the outcome record of `L` sequential rounds is
`∑_w F(record of w) Re Tr(K_w σ K_w†)`. -/
theorem seqOutcomeExpect_eq_sum_krausProd {X J : Type*} [Fintype X] [Fintype J]
    {Φ : X → Matrix n n ℂ → Matrix n n ℂ} {A : X × J → Matrix n n ℂ}
    (hΦ : ∀ x σ, Φ x σ = ∑ j, A (x, j) * σ * (A (x, j))ᴴ) (L : ℕ) (F : List X → ℝ)
    (σ : Matrix n n ℂ) (h : List X) :
    seqOutcomeExpect Φ L F σ h = ∑ w : Fin L → X × J,
      F (recordList Prod.fst w ++ h) * (trace (krausProd A L w * σ * (krausProd A L w)ᴴ)).re := by
  induction L generalizing σ h with
  | zero => simp [seqOutcomeExpect, recordList]
  | succ L ih =>
    rw [seqOutcomeExpect, sum_pi_fin_succ_cons, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [recordList_cons_append, krausProd_cons, hΦ, Matrix.sum_mul,
      trace_sum, Complex.re_sum, Finset.mul_sum, conjTranspose_mul, Matrix.mul_assoc]

end Kraus

/-! ### The coherent extraction and its ideal -/

section Extraction

variable {n R Λ : Type*} [Fintype n] [DecidableEq n] [Fintype R] [Fintype Λ] [DecidableEq Λ]

/-- **The coherent extraction isometry** `x ↦ ∑_w K_w x ⊗ |w⟩ ⊗ |est w⟩`: run the process
coherently, keep every record `w` and write the estimate `est w` into a label register. -/
noncomputable def coherentExtract (K : R → Matrix n n ℂ) (est : R → Λ) :
    Matrix (n × (R × Λ)) n ℂ :=
  of fun p j => if est p.2.1 = p.2.2 then K p.2.1 p.1 j else 0

/-- **The ideal spectral-label isometry with the same records**
`x ↦ ∑_{w,λ} K_w P_λ x ⊗ |w⟩ ⊗ |λ⟩`. -/
noncomputable def labelExtract (K : R → Matrix n n ℂ) (P : Λ → Matrix n n ℂ) :
    Matrix (n × (R × Λ)) n ℂ :=
  of fun p j => (K p.2.1 * P p.2.2) p.1 j

/-- **The extraction error functional** `∑_{w,λ} ‖K_w (δ_{est w,λ} x - P_λ x)‖²`. -/
noncomputable def extractErr (K : R → Matrix n n ℂ) (est : R → Λ) (P : Λ → Matrix n n ℂ)
    (x : n → ℂ) : ℝ :=
  ∑ w, ∑ l, vecNormSq (K w *ᵥ ((if est w = l then x else 0) - P l *ᵥ x))

variable {K : R → Matrix n n ℂ} {est : R → Λ} {P : Λ → Matrix n n ℂ}

omit [Fintype n] [Fintype R] [Fintype Λ] [DecidableEq n] in
theorem submatrix_coherentExtract (e : R × Λ) :
    (coherentExtract K est).submatrix (fun i => (i, e)) id =
      if est e.1 = e.2 then K e.1 else 0 := by
  ext i j
  by_cases h : est e.1 = e.2 <;> simp [coherentExtract, h]

omit [Fintype R] [Fintype Λ] [DecidableEq n] [DecidableEq Λ] in
theorem submatrix_labelExtract (e : R × Λ) :
    (labelExtract K P).submatrix (fun i => (i, e)) id = K e.1 * P e.2 := by
  ext i j
  simp [labelExtract]

/-- `V` is an isometry. -/
theorem conjTranspose_coherentExtract_mul_self (hK : ∑ w, (K w)ᴴ * K w = 1) :
    (coherentExtract K est)ᴴ * coherentExtract K est = 1 := by
  rw [conjTranspose_mul_eq_sum_submatrix, Fintype.sum_prod_type, ← hK]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : ∀ l, (coherentExtract K est).submatrix (fun i => (i, (w, l))) id =
      if est w = l then K w else 0 := fun l => submatrix_coherentExtract (w, l)
  have h2 : ∀ l, ((if est w = l then K w else 0) : Matrix n n ℂ)ᴴ *
      (if est w = l then K w else 0) = if est w = l then (K w)ᴴ * K w else 0 := by
    intro l; split_ifs <;> simp
  simp only [h, h2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `V₀` is an isometry. -/
theorem conjTranspose_labelExtract_mul_self (hK : ∑ w, (K w)ᴴ * K w = 1) (hP : IsPVM P) :
    (labelExtract K P)ᴴ * labelExtract K P = 1 := by
  rw [conjTranspose_mul_eq_sum_submatrix, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [submatrix_labelExtract, conjTranspose_mul, (hP.isHermitian _).eq]
  calc ∑ l, ∑ w, P l * (K w)ᴴ * (K w * P l) = ∑ l, P l * (∑ w, (K w)ᴴ * K w) * P l := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [hK, Matrix.mul_one, hP.mul_self, hP.sum_eq]

omit [DecidableEq n] in
/-- **`‖(V - V₀) x‖²` is the extraction error functional.** -/
theorem vecNormSq_coherentExtract_sub_labelExtract (x : n → ℂ) :
    vecNormSq ((coherentExtract K est - labelExtract K P) *ᵥ x) = extractErr K est P x := by
  rw [vecNormSq_mulVec_prod, Fintype.sum_prod_type, extractErr]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun l _ => ?_
  have hs : (coherentExtract K est - labelExtract K P).submatrix (fun i => (i, (w, l))) id =
      (if est w = l then K w else 0) - K w * P l := by
    ext i j
    by_cases h : est w = l <;> simp [coherentExtract, labelExtract, h]
  rw [hs, sub_mulVec, mulVec_sub, mulVec_mulVec]
  by_cases h : est w = l <;> simp [h]

/-- **Extraction error of a commuting process** ([AN, proof of Claim `claim:estimate`],
"errors from distinct eigenspaces are orthogonal"): if every `K_w` commutes with every `P_λ`
and the failure probability `∑_{est w ≠ λ} ‖K_w y‖²` is at most `p ‖y‖²` on the range of each
`P_λ`, then `‖(V - V₀) x‖² ≤ 2p ‖x‖²`. -/
theorem extractErr_le_of_commute (hP : IsPVM P) (hcomm : ∀ w l, Commute (K w) (P l)) {p : ℝ}
    (hfail : ∀ l (y : n → ℂ), P l *ᵥ y = y →
      ∑ w, (if est w ≠ l then vecNormSq (K w *ᵥ y) else 0) ≤ p * vecNormSq y)
    (x : n → ℂ) : extractErr K est P x ≤ 2 * p * vecNormSq x := by
  have h1 : ∀ w l, K w *ᵥ ((if est w = l then x else 0) - P l *ᵥ x) =
      (if est w = l then K w *ᵥ x else 0) - P l *ᵥ (K w *ᵥ x) := by
    intro w l
    rw [mulVec_sub, mulVec_mulVec, (hcomm w l).eq, ← mulVec_mulVec]
    by_cases h : est w = l <;> simp [h]
  have h2 : extractErr K est P x =
      2 * ∑ l, ∑ w, if est w ≠ l then vecNormSq (K w *ᵥ (P l *ᵥ x)) else 0 := by
    simp only [extractErr, h1, hP.sum_vecNormSq_ite_sub, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [mulVec_mulVec, (hcomm w l).eq]
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ (univ : Finset Λ)) =>
    hfail l (P l *ᵥ x) (by rw [mulVec_mulVec, hP.mul_self])
  rw [← Finset.mul_sum, hP.sum_vecNormSq_mulVec] at h3
  rw [h2]
  linarith

/-- **Sequential composition of two extractions.** Run `N` (records `v`, estimate `a`) and then
`M` (records `w`, estimate `b`). If `N_v` commutes with the second PVM `Q` and the two PVMs
commute, the errors add: `extractErr ≤ 2(η₁ + η₂) ‖x‖²` for the joint label `(a, b)` and the
joint PVM `P_a Q_b`. -/
theorem extractErr_comp_le {R' Λ' : Type*} [Fintype R'] [Fintype Λ'] [DecidableEq Λ']
    {N : R → Matrix n n ℂ} {estN : R → Λ} {M : R' → Matrix n n ℂ} {estM : R' → Λ'}
    {Q : Λ' → Matrix n n ℂ} (hN : ∑ v, (N v)ᴴ * N v = 1) (hM : ∑ w, (M w)ᴴ * M w = 1)
    (hQ : IsPVM Q) (hNQ : ∀ v b, Commute (N v) (Q b)) (hPQ : ∀ a b, Commute (P a) (Q b))
    {η₁ η₂ : ℝ} (h₁ : ∀ x, extractErr N estN P x ≤ η₁ * vecNormSq x)
    (h₂ : ∀ x, extractErr M estM Q x ≤ η₂ * vecNormSq x) (x : n → ℂ) :
    extractErr (fun q : R × R' => M q.2 * N q.1) (fun q => (estN q.1, estM q.2))
      (fun l : Λ × Λ' => P l.1 * Q l.2) x ≤ 2 * (η₁ + η₂) * vecNormSq x := by
  set y : R → Λ → n → ℂ := fun v a => if estN v = a then N v *ᵥ x else 0
  set z : R → Λ → n → ℂ := fun v a => N v *ᵥ ((if estN v = a then x else 0) - P a *ᵥ x)
  have hsplit : ∀ v w a b,
      (M w * N v) *ᵥ ((if (estN v, estM w) = (a, b) then x else 0) - (P a * Q b) *ᵥ x) =
        M w *ᵥ ((if estM w = b then y v a else 0) - Q b *ᵥ y v a) +
          M w *ᵥ (Q b *ᵥ z v a) := by
    intro v w a b
    have hc : N v * (P a * Q b) = Q b * (N v * P a) := by
      rw [(hPQ a b).eq, ← Matrix.mul_assoc, (hNQ v b).eq, Matrix.mul_assoc]
    have eL : (M w * N v) *ᵥ ((P a * Q b) *ᵥ x) = M w *ᵥ (Q b *ᵥ (N v *ᵥ (P a *ᵥ x))) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc, hc]
    have eM : (M w * N v) *ᵥ x = M w *ᵥ (N v *ᵥ x) := (mulVec_mulVec _ _ _).symm
    by_cases ha : estN v = a <;> by_cases hb : estM w = b <;>
      simp only [y, z, Prod.mk.injEq, ha, hb, and_true, and_false, ite_true, ite_false, mulVec_sub,
        mulVec_zero, zero_sub, sub_zero, mulVec_neg, eL, eM] <;> abel
  have hy : ∑ v, ∑ a, vecNormSq (y v a) = vecNormSq x := by
    simp only [y]
    rw [← sum_vecNormSq_mulVec_of_sum_eq_one hN x]
    refine Finset.sum_congr rfl fun v _ => ?_
    have : ∀ a, vecNormSq (if estN v = a then N v *ᵥ x else 0) =
        if estN v = a then vecNormSq (N v *ᵥ x) else 0 := fun a => by split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hz : ∑ v, ∑ a, ∑ w, ∑ b, vecNormSq (M w *ᵥ (Q b *ᵥ z v a)) = extractErr N estN P x := by
    rw [extractErr]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [sum_vecNormSq_mulVec_of_sum_eq_one hM, hQ.sum_vecNormSq_mulVec, z]
  have e : extractErr (fun q : R × R' => M q.2 * N q.1) (fun q => (estN q.1, estM q.2))
      (fun l : Λ × Λ' => P l.1 * Q l.2) x = ∑ v, ∑ a, ∑ w, ∑ b,
        vecNormSq (M w *ᵥ ((if estM w = b then y v a else 0) - Q b *ᵥ y v a) +
          M w *ᵥ (Q b *ᵥ z v a)) := by
    rw [extractErr, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [hsplit]
  have hbound : extractErr (fun q : R × R' => M q.2 * N q.1) (fun q => (estN q.1, estM q.2))
      (fun l : Λ × Λ' => P l.1 * Q l.2) x ≤
      ∑ v, ∑ a, (2 * extractErr M estM Q (y v a) +
        2 * ∑ w, ∑ b, vecNormSq (M w *ᵥ (Q b *ᵥ z v a))) := by
    rw [e]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ => ?_
    rw [extractErr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => vecNormSq_add_le _ _
  refine hbound.trans ?_
  have hM' : ∑ v, ∑ a, extractErr M estM Q (y v a) ≤ η₂ * vecNormSq x := by
    rw [← hy, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => h₂ _
  have hsum : ∑ v, ∑ a, (2 * extractErr M estM Q (y v a) +
      2 * ∑ w, ∑ b, vecNormSq (M w *ᵥ (Q b *ᵥ z v a))) =
      2 * ∑ v, ∑ a, extractErr M estM Q (y v a) + 2 * extractErr N estN P x := by
    rw [← hz]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum]
  have := h₁ x
  linarith

end Extraction

/-! ### Uncomputation -/

section Sandwich

variable {n n' B B' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

/-- **Uncomputation lemma.** Let `V ≈ V₀ : n → B` and `V' ≈ V₀' : n' → B'` with
`‖(V - V₀)x‖² ≤ η ‖x‖²` and `‖(V' - V₀')y‖² ≤ η' ‖y‖²`, let `A : B → B'` and `S : n → n'` be
isometries with `A V₀ = V₀' S`, and let `U'` be any unitary with `U' J' = V'`. Then the circuit
`U'† A V` (compute, act, uncompute) is close to `J' S`:
`‖(U'† A V - J' S) x‖² ≤ 2(η + η') ‖x‖²`. -/
theorem vecNormSq_sandwich_sub_le {V V₀ : Matrix B n ℂ} {V' V₀' : Matrix B' n' ℂ}
    {A : Matrix B' B ℂ} {S : Matrix n' n ℂ} {U' : Matrix B' B' ℂ} {J' : Matrix B' n' ℂ}
    (hA : Aᴴ * A = 1) (hS : Sᴴ * S = 1) (hU' : U'ᴴ * U' = 1) (hUJ : U' * J' = V')
    (hAV : A * V₀ = V₀' * S) {η η' : ℝ}
    (hV : ∀ x, vecNormSq ((V - V₀) *ᵥ x) ≤ η * vecNormSq x)
    (hV' : ∀ y, vecNormSq ((V' - V₀') *ᵥ y) ≤ η' * vecNormSq y) (x : n → ℂ) :
    vecNormSq ((U'ᴴ * A * V - J' * S) *ᵥ x) ≤ 2 * (η + η') * vecNormSq x := by
  have hU'' : U' * U'ᴴ = 1 := mul_eq_one_comm.mp hU'
  have hiso : (U'ᴴ)ᴴ * U'ᴴ = 1 := by rw [conjTranspose_conjTranspose, hU'']
  have heq : U'ᴴ * A * V - J' * S = U'ᴴ * (A * (V - V₀) - (V' - V₀') * S) := by
    have hJ : J' * S = U'ᴴ * (V' * S) := by
      rw [← hUJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [hJ, Matrix.mul_assoc, ← Matrix.mul_sub, Matrix.mul_sub A, Matrix.sub_mul, hAV]
    congr 1
    abel
  rw [heq, ← mulVec_mulVec, vecNormSq_mulVec_of_isometry hiso, sub_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]
  refine (vecNormSq_sub_le _ _).trans ?_
  rw [vecNormSq_mulVec_of_isometry hA]
  have h1 := hV x
  have h2 := hV' (S *ᵥ x)
  rw [vecNormSq_mulVec_of_isometry hS] at h2
  nlinarith

end Sandwich

/-! ### Phase on the label and the implemented reflection -/

section Phase

variable {n R Λ : Type*} [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R] [Fintype Λ]
  [DecidableEq Λ]

/-- **The phase `G = diag(g(λ))` on the label register.** -/
noncomputable def labelPhase (g : Λ → ℂ) : Matrix (n × (R × Λ)) (n × (R × Λ)) ℂ :=
  diagonal fun p => g p.2.2

theorem conjTranspose_labelPhase_mul_self {g : Λ → ℂ} (hg : ∀ l, star (g l) * g l = 1) :
    (labelPhase (n := n) (R := R) g)ᴴ * labelPhase g = 1 := by
  rw [labelPhase, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext p
  exact hg _

/-- **The phase commutes through the ideal extraction**: `G V₀ = V₀ (∑ g(λ) P_λ)`. -/
theorem labelPhase_mul_labelExtract {K : R → Matrix n n ℂ} {P : Λ → Matrix n n ℂ}
    (hP : IsPVM P) (g : Λ → ℂ) :
    labelPhase g * labelExtract K P = labelExtract K P * pvmSum P g := by
  ext ⟨i, w, l⟩ j
  have h : (K w * P l * pvmSum P g) i j = g l * (K w * P l) i j := by
    rw [Matrix.mul_assoc, hP.mul_pvmSum, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  simp only [labelPhase, diagonal_mul, labelExtract, of_apply]
  rw [← h, Matrix.mul_apply, Matrix.mul_apply]
  rfl

/-- **Extract, phase, uncompute** ([AN, Figure 3]): if `‖(V - V₀) x‖² ≤ η ‖x‖²` for the
coherent extraction `V` and its ideal `V₀`, `g` is unimodular and `U` is any unitary with
`U J = V`, then `U† G U J` implements `R = ∑ g(λ) P_λ` with
`‖(U† G U J - J R) x‖² ≤ 4η ‖x‖²`. -/
theorem vecNormSq_extractPhase_sub_le {K : R → Matrix n n ℂ} {est : R → Λ}
    {P : Λ → Matrix n n ℂ} (hP : IsPVM P) {g : Λ → ℂ} (hg : ∀ l, star (g l) * g l = 1)
    {U : Matrix (n × (R × Λ)) (n × (R × Λ)) ℂ} {J : Matrix (n × (R × Λ)) n ℂ}
    (hU : Uᴴ * U = 1) (hUJ : U * J = coherentExtract K est) {η : ℝ}
    (hη : ∀ x, extractErr K est P x ≤ η * vecNormSq x) (x : n → ℂ) :
    vecNormSq ((Uᴴ * labelPhase g * U * J - J * pvmSum P g) *ᵥ x) ≤ 4 * η * vecNormSq x := by
  have hV : ∀ x, vecNormSq ((coherentExtract K est - labelExtract K P) *ᵥ x) ≤
      η * vecNormSq x := fun x => by
    rw [vecNormSq_coherentExtract_sub_labelExtract]; exact hη x
  have h := vecNormSq_sandwich_sub_le (conjTranspose_labelPhase_mul_self hg)
    (hP.conjTranspose_pvmSum_mul_self hg) hU hUJ (labelPhase_mul_labelExtract hP g) hV hV x
  rw [Matrix.mul_assoc _ U J, hUJ]
  linarith

end Phase

/-! ### Real spectral projections -/

section EigenProj

variable {n Λ : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [DecidableEq Λ]

/-- **The spectral projection `1_{c}(H)`** of a matrix, through the real continuous functional
calculus (for self-adjoint `H` the projection onto the `c`-eigenspace). -/
noncomputable def eigenProj (H : Matrix n n ℂ) (c : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = c then (1 : ℝ) else 0) H

theorem isHermitian_eigenProj (H : Matrix n n ℂ) (c : ℝ) : (eigenProj H c).IsHermitian :=
  IsSelfAdjoint.cfc

theorem eigenProj_mul_eigenProj (H : Matrix n n ℂ) (c c' : ℝ) :
    eigenProj H c * eigenProj H c' = if c = c' then eigenProj H c else 0 := by
  rw [eigenProj, eigenProj, ← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  split_ifs with h
  · subst h
    congr 1
    funext x
    split_ifs <;> simp
  · rw [← cfc_zero ℝ H]
    congr 1
    funext x
    split_ifs with h1 h2 <;> simp_all

/-- `H P_c = c P_c`. -/
theorem mul_eigenProj {H : Matrix n n ℂ} (hH : IsSelfAdjoint H) (c : ℝ) :
    H * eigenProj H c = c • eigenProj H c := by
  calc H * eigenProj H c = cfc id H * eigenProj H c := by rw [cfc_id ℝ H hH]
    _ = cfc (fun x => id x * if x = c then (1 : ℝ) else 0) H :=
        (cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
          (H.finite_real_spectrum.continuousOn _)).symm
    _ = cfc (fun x => c * if x = c then (1 : ℝ) else 0) H := by
        congr 1
        funext x
        split_ifs with h
        · subst h; simp
        · simp
    _ = c • eigenProj H c := cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)

/-- Spectral projections commute with everything commuting with `H`. -/
theorem commute_eigenProj {H M : Matrix n n ℂ} (hH : IsSelfAdjoint H) (hM : Commute M H)
    (c : ℝ) : Commute M (eigenProj H c) :=
  (cfc_mul_of_mul_eq_mul hH hH hM.eq.symm _).symm

/-- **Spectral PVM**: for self-adjoint `H` whose spectrum lies in the range of an injective
labelling `ℓ : Λ → ℝ`, the projections `1_{ℓ λ}(H)` form a PVM. -/
theorem isPVM_eigenProj {H : Matrix n n ℂ} (hH : IsSelfAdjoint H) {ℓ : Λ → ℝ}
    (hℓ : Function.Injective ℓ) (hspec : ∀ x ∈ spectrum ℝ H, ∃ l, ℓ l = x) :
    IsPVM fun l => eigenProj H (ℓ l) where
  isHermitian l := isHermitian_eigenProj H _
  mul_eq l l' := by rw [eigenProj_mul_eigenProj]; simp [hℓ.eq_iff]
  sum_eq := by
    simp only [eigenProj]
    rw [← cfc_sum _ H _ (fun _ _ => H.finite_real_spectrum.continuousOn _), ← cfc_one ℝ H hH]
    refine cfc_congr fun x hx => ?_
    obtain ⟨l, rfl⟩ := hspec x hx
    rw [Finset.sum_apply, Pi.one_apply]
    simp [hℓ.eq_iff]

end EigenProj

/-! ### A readout after compression by an isometry -/

section CompressedReadout

open scoped Kronecker

variable {s b E ι : Type*} [Fintype s] [DecidableEq s] [Fintype b] [DecidableEq b] [Fintype E]
  [DecidableEq E] [Fintype ι] [DecidableEq ι]

theorem conjTranspose_fromRows_mul_fromRows {m₁ m₂ l l' : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ l ℂ) (B : Matrix m₂ l ℂ) (A' : Matrix m₁ l' ℂ) (B' : Matrix m₂ l' ℂ) :
    (fromRows A B)ᴴ * fromRows A' B' = Aᴴ * A' + Bᴴ * B' := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]

/-- **The compressed readout** on `b × E`: compress by an isometry `W : s → b`, read out the
projections `Q_i` on `s` (keeping `E`); the part orthogonal to the range of `W` is assigned to
the default outcome `i₀`. -/
noncomputable def compressReadout (W : Matrix b s ℂ) (Q : ι → Matrix s s ℂ) (i₀ : ι)
    (E : Type*) [Fintype E] [DecidableEq E] (i : ι) : Matrix ((s × E) ⊕ (b × E)) (b × E) ℂ :=
  fromRows ((Q i * Wᴴ) ⊗ₖ (1 : Matrix E E ℂ))
    (if i = i₀ then (1 - W * Wᴴ) ⊗ₖ (1 : Matrix E E ℂ) else 0)

omit [Fintype b] [DecidableEq b] [Fintype E] [DecidableEq ι] in
theorem sum_kroneckerMap_one {X : ι → Matrix b b ℂ} :
    ∑ i, X i ⊗ₖ (1 : Matrix E E ℂ) = (∑ i, X i) ⊗ₖ (1 : Matrix E E ℂ) := by
  ext ⟨x, e⟩ ⟨y, f⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

/-- **The compressed readout is a complete instrument**: `∑_i M_i† M_i = 1`. -/
theorem sum_conjTranspose_compressReadout_mul {W : Matrix b s ℂ} (hW : Wᴴ * W = 1)
    {Q : ι → Matrix s s ℂ} (hQh : ∀ i, (Q i)ᴴ = Q i) (hQ2 : ∀ i, Q i * Q i = Q i)
    (hQs : ∑ i, Q i = 1) (i₀ : ι) :
    ∑ i, (compressReadout W Q i₀ E i)ᴴ * compressReadout W Q i₀ E i = 1 := by
  have hP : (1 - W * Wᴴ)ᴴ * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul]
    abel
  have hterm : ∀ i, (compressReadout W Q i₀ E i)ᴴ * compressReadout W Q i₀ E i =
      (W * Q i * Wᴴ) ⊗ₖ (1 : Matrix E E ℂ) +
        if i = i₀ then (1 - W * Wᴴ) ⊗ₖ (1 : Matrix E E ℂ) else 0 := by
    intro i
    rw [compressReadout, conjTranspose_fromRows_mul_fromRows, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc (Q i), hQ2,
      ← Matrix.mul_assoc]
    split_ifs
    · rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, hP]
    · simp
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sum_kroneckerMap_one]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hQs, Matrix.mul_one, ← add_kronecker, add_sub_cancel,
    one_kronecker_one]

end CompressedReadout

end NLQC.Math
