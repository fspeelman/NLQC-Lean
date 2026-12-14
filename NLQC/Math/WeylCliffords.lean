module

public import NLQC.Math.CliffordHierarchy

@[expose] public section

/-!
# Clifford unitaries of `(ℤ/N)^ι`: tensor products, linear permutations, partial Fourier

* The Weyl operators are tensor products of the single-site Weyl operators
  (`piWeyl_eq_piKron`: `W(a, b) = ⊗_i W(a_i, b_i)`), so conjugating by a tensor product
  `⊗_i A_i` acts site by site (`piKron_mul_piWeyl_mul_conjTranspose`).
* **Linear permutations.** For an invertible matrix `A` over `ℤ/N` (inverse `B`) the
  permutation matrix `P_A e_x = e_{A x}` (`linearPerm`) is unitary, `P_A† = P_B`, and
  `P_A† W(a, b) P_A = W(B a, bᵀA)` (`star_linearPerm_mul_piWeyl_mul_linearPerm`), so `P_A` is a
  Clifford (`linearPerm_mem_cliffordLevel_one`). The SUM (CNOT) gates and their products are of
  this form.
* **Partial Fourier transforms.** `siteFourier T = ⊗_i (F if i ∈ T else I)` is unitary and
  Clifford (`siteFourier_mem_cliffordLevel_one`): on the sites in `T` it maps
  `W(a_i, b_i) ↦ χ(-a_i b_i) W(-b_i, a_i)`.
-/

namespace NLQC.Math

open Matrix Complex FourierMonomial

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Tensor products -/

omit [DecidableEq ι] in
/-- `W(a, b) = ⊗_i W(a_i, b_i)`. -/
theorem piWeyl_eq_piKron (a b : ι → ZMod N) :
    piWeyl N ι a b = piKron fun i => weylOp N (a i) (b i) := by
  ext x y
  rw [piWeyl_apply, piKron_apply]
  simp only [weylOp, of_apply]
  rw [Fintype.prod_ite_zero]
  have hxy : (x = y + a) ↔ ∀ i, x i = y i + a i := funext_iff
  by_cases h : ∀ i, x i = y i + a i
  · rw [ite_eq_left (hxy.mpr h), ite_eq_left h, dotProduct, stdAddChar_finsetSum]
  · rw [ite_eq_right (fun h' => h (hxy.mp h')), ite_eq_right h]

/-- **Site-wise conjugation**: if `A_i W(a_i, b_i) A_i† = c_i W(a'_i, b'_i)` then
`(⊗ A) W(a, b) (⊗ A)† = (∏ c) W(a', b')`. -/
theorem piKron_mul_piWeyl_mul_conjTranspose (A : ι → Matrix (ZMod N) (ZMod N) ℂ)
    (a b a' b' : ι → ZMod N) (c : ι → ℂ)
    (h : ∀ i, A i * weylOp N (a i) (b i) * (A i)ᴴ = c i • weylOp N (a' i) (b' i)) :
    piKron A * piWeyl N ι a b * (piKron A)ᴴ = (∏ i, c i) • piWeyl N ι a' b' := by
  rw [piWeyl_eq_piKron, piWeyl_eq_piKron, conjTranspose_piKron, piKron_mul, piKron_mul,
    ← piKron_smul]
  congr 1
  funext i
  exact h i

theorem piKron_mem_unitaryGroup {A : ι → Matrix (ZMod N) (ZMod N) ℂ}
    (hA : ∀ i, A i ∈ unitaryGroup (ZMod N) ℂ) : piKron A ∈ unitaryGroup (ι → ZMod N) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_piKron, piKron_mul]
  have : (fun i => A i * (A i)ᴴ) = fun _ => (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
    funext i
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff).mp (hA i)
  rw [this, piKron_one]

/-! ### Linear permutations -/

/-- The permutation matrix `P_A e_x = e_{A x}` of a matrix `A` over `ℤ/N`. -/
def linearPerm (A : Matrix ι ι (ZMod N)) : Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  of fun y x => if y = A *ᵥ x then 1 else 0

omit [NeZero N] [DecidableEq ι] in
theorem linearPerm_apply (A : Matrix ι ι (ZMod N)) (y x : ι → ZMod N) :
    linearPerm A y x = if y = A *ᵥ x then 1 else 0 := rfl

theorem linearPerm_mul (A B : Matrix ι ι (ZMod N)) :
    linearPerm A * linearPerm B = linearPerm (A * B) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (B *ᵥ x)]
  · simp only [linearPerm_apply, ↓reduceIte, mul_one, mulVec_mulVec]
  · intro z _ hz
    rw [linearPerm_apply B z x, ite_eq_right hz, mul_zero]
  · simp

omit [NeZero N] in
theorem linearPerm_one : linearPerm (1 : Matrix ι ι (ZMod N)) = 1 := by
  ext y x
  simp only [linearPerm_apply, one_mulVec, Matrix.one_apply]

omit [NeZero N] in
theorem star_linearPerm {A B : Matrix ι ι (ZMod N)} (hAB : A * B = 1) (hBA : B * A = 1) :
    star (linearPerm A) = linearPerm B := by
  ext x y
  rw [star_apply, linearPerm_apply, linearPerm_apply]
  have : y = A *ᵥ x ↔ x = B *ᵥ y := by
    constructor
    · rintro rfl
      rw [mulVec_mulVec, hBA, one_mulVec]
    · rintro rfl
      rw [mulVec_mulVec, hAB, one_mulVec]
  by_cases h : x = B *ᵥ y
  · rw [ite_eq_left (this.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h, star_zero]

theorem linearPerm_mem_unitaryGroup {A B : Matrix ι ι (ZMod N)} (hAB : A * B = 1)
    (hBA : B * A = 1) : linearPerm A ∈ unitaryGroup (ι → ZMod N) ℂ := by
  rw [mem_unitaryGroup_iff', star_linearPerm hAB hBA, linearPerm_mul, hBA, linearPerm_one]

/-- `(P_A† M P_A)_{x x'} = M_{A x, A x'}`. -/
theorem star_linearPerm_mul_mul_linearPerm_apply {A B : Matrix ι ι (ZMod N)} (hAB : A * B = 1)
    (hBA : B * A = 1) (M : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) (x x' : ι → ZMod N) :
    (star (linearPerm A) * M * linearPerm A) x x' = M (A *ᵥ x) (A *ᵥ x') := by
  rw [star_linearPerm hAB hBA, Matrix.mul_apply, Finset.sum_eq_single (A *ᵥ x')]
  · rw [linearPerm_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (A *ᵥ x)]
    · rw [linearPerm_apply, ite_eq_left (by rw [mulVec_mulVec, hBA, one_mulVec]), one_mul]
    · intro z _ hz
      rw [linearPerm_apply, ite_eq_right, zero_mul]
      rintro rfl
      exact hz (by rw [mulVec_mulVec, hAB, one_mulVec])
    · simp
  · intro z _ hz
    rw [linearPerm_apply, ite_eq_right hz, mul_zero]
  · simp

/-- **Linear permutations conjugate Weyl operators**: `P_A† W(a, b) P_A = W(B a, bᵀ A)`. -/
theorem star_linearPerm_mul_piWeyl_mul_linearPerm {A B : Matrix ι ι (ZMod N)}
    (hAB : A * B = 1) (hBA : B * A = 1) (a b : ι → ZMod N) :
    star (linearPerm A) * piWeyl N ι a b * linearPerm A = piWeyl N ι (B *ᵥ a) (b ᵥ* A) := by
  ext x x'
  rw [star_linearPerm_mul_mul_linearPerm_apply hAB hBA, piWeyl_apply, piWeyl_apply,
    dotProduct_mulVec]
  have : A *ᵥ x = A *ᵥ x' + a ↔ x = x' + B *ᵥ a := by
    constructor
    · intro h
      have := congrArg (fun v => B *ᵥ v) h
      simpa only [mulVec_mulVec, hBA, one_mulVec, mulVec_add] using this
    · rintro rfl
      rw [mulVec_add, mulVec_mulVec, hAB, one_mulVec]
  by_cases h : x = x' + B *ᵥ a
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]

/-- Linear permutations are Cliffords. -/
theorem linearPerm_mem_cliffordLevel_one {A B : Matrix ι ι (ZMod N)} (hAB : A * B = 1)
    (hBA : B * A = 1) : linearPerm A ∈ cliffordLevel N ι 1 := by
  refine ⟨linearPerm_mem_unitaryGroup hAB hBA, fun a b => ?_⟩
  have h := star_linearPerm_mul_piWeyl_mul_linearPerm hBA hAB a b
  rw [star_linearPerm hBA hAB, ← star_linearPerm hAB hBA] at h
  rw [h]
  exact piWeyl_mem_weylPhases _ _

/-! ### Partial Fourier transforms -/

/-- The Fourier transform on the sites in `T`: `⊗_i (F if T i else I)`. -/
noncomputable def siteFourier (T : ι → Prop) [DecidablePred T] :
    Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  piKron fun i => if T i then zmodFourier N else 1

theorem siteFourier_mem_unitaryGroup (T : ι → Prop) [DecidablePred T] :
    siteFourier (N := N) T ∈ unitaryGroup (ι → ZMod N) ℂ := by
  refine piKron_mem_unitaryGroup fun i => ?_
  split_ifs
  · exact zmodFourier_mem_unitaryGroup N
  · exact one_mem _

/-- `F_T W(a, b) F_T† = (∏_{i ∈ T} χ(-a_i b_i)) W(a', b')` with `(a'_i, b'_i) = (-b_i, a_i)` on
`T` and `(a_i, b_i)` elsewhere. -/
theorem siteFourier_mul_piWeyl_mul_conjTranspose (T : ι → Prop) [DecidablePred T]
    (a b : ι → ZMod N) :
    siteFourier T * piWeyl N ι a b * (siteFourier T)ᴴ =
      (∏ i, if T i then (ZMod.stdAddChar (-(a i * b i)) : ℂ) else 1) •
        piWeyl N ι (fun i => if T i then -b i else a i) (fun i => if T i then a i else b i) := by
  refine piKron_mul_piWeyl_mul_conjTranspose _ _ _ _ _ _ fun i => ?_
  by_cases h : T i
  · simp only [h, ↓reduceIte]
    exact zmodFourier_mul_weylOp_mul_conjTranspose N (a i) (b i)
  · simp only [h, ↓reduceIte, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, one_smul]

theorem siteFourier_mem_cliffordLevel_one (T : ι → Prop) [DecidablePred T] :
    siteFourier (N := N) T ∈ cliffordLevel N ι 1 := by
  refine ⟨siteFourier_mem_unitaryGroup T, fun a b => ?_⟩
  rw [star_eq_conjTranspose, siteFourier_mul_piWeyl_mul_conjTranspose]
  refine weylPhases_smul (piWeyl_mem_weylPhases _ _) ?_
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp

end NLQC.Math
