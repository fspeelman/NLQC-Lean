module

public import NLQC.Core.Protocols.QuasigroupApproximation
public import NLQC.Core.Games.MoEGames

@[expose] public section

/-!
# Yu, Section IV: the approximate protocol for arbitrary controlled unitaries
-/

namespace NLQC.Papers.YuControlled

open Matrix NLQC NLQC.Core NLQC.Math
open scoped Kronecker

/-! ## Theorem 2 -/

section TheoremTwo

variable {Q I ιB : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype I] [DecidableEq I]
  [Fintype ιB] [DecidableEq ιB]

/-- **[Yu, Theorem 2]** (`eqn43`): for `𝒯 = ∑ᵢ |i⟩⟨i| ⊗ Wᵢ` with unitaries `Wᵢ`, labels
`k : I → Q` with `‖Wᵢ − V_{k(i)}‖ ≤ ζ` (`eqn37`), and an `(η, δ)`-approximate unitary
representation `V` of the right quasigroup `Q`, the protocol of Fig. 2 for
`𝒰 = ∑ᵢ |i⟩⟨i| ⊗ V_{k(i)}` (`eqn38`) has `‖ℰ − ℰ_𝒯‖⋄ ≤ 2(ζ + √(η² + 4δ))`. -/
theorem theoremTwo_redundant (q : RightQuasigroup Q) (V : Q → Matrix ιB ιB ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup ιB ℂ) (k : I → Q) {W : I → Matrix ιB ιB ℂ}
    (hW : ∀ i, W i ∈ unitaryGroup ιB ℂ) {ζ η δ : ℝ} (hζ : 0 ≤ ζ)
    (happrox : ∀ i, opNorm (W i - V (k i)) ≤ ζ) (hrep : IsApproxUnitaryRep q V η δ)
    (lab : Q ≃ Fin (Fintype.card Q)) :
    diamondNorm ((quasigroupProtocol q V hV (computationalBasis I) k
        (FlatReadout.fourier lab)).operationalChannel -
      adConj (∑ i, single i i (1 : ℂ) ⊗ₖ W i)) ≤ 2 * (ζ + √(η ^ 2 + 4 * δ)) := by
  rw [fullDiamondError_le_iff, mul_div_cancel_left₀ _ two_ne_zero]
  exact diamondError_quasigroupProtocol_approx_le q V hV (computationalBasis I) k _ hW hζ
    happrox hrep

end TheoremTwo

/-! ## The gates of [HRC] and the sets `R_m` -/

/-- `V₁ = 5^{-1/2} [[1, 2i], [2i, 1]]` ([Yu, `eqn59`], [HRC, Eq. (16)]). -/
noncomputable def lpsV₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 5 : ℂ)⁻¹) • !![1, 2 * Complex.I; 2 * Complex.I, 1]

/-- `V₂ = 5^{-1/2} [[1, 2], [-2, 1]]`. -/
noncomputable def lpsV₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 5 : ℂ)⁻¹) • !![1, 2; -2, 1]

/-- `V₃ = 5^{-1/2} diag(1 + 2i, 1 − 2i)`. -/
noncomputable def lpsV₃ : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 5 : ℂ)⁻¹) • !![1 + 2 * Complex.I, 0; 0, 1 - 2 * Complex.I]

theorem sqrt_five_inv_sq : ((Real.sqrt 5 : ℂ)⁻¹) * ((Real.sqrt 5 : ℂ)⁻¹) = 1 / 5 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem star_sqrt_five_inv : star ((Real.sqrt 5 : ℂ)⁻¹) = (Real.sqrt 5 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem smul_mem_specialUnitaryGroup_of {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : star M * M = (5 : ℂ) • 1) (hd : M.det = 5) :
    ((Real.sqrt 5 : ℂ)⁻¹) • M ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_smul, star_sqrt_five_inv, Matrix.smul_mul,
      Matrix.mul_smul, hM, smul_smul, smul_smul, sqrt_five_inv_sq]
    norm_num
  · rw [det_smul, Fintype.card_fin, pow_two, sqrt_five_inv_sq, hd]
    norm_num

/-- The three gates of [Yu, `eqn59`] are in `SU(2)`. -/
theorem lpsV_mem_specialUnitaryGroup :
    lpsV₁ ∈ specialUnitaryGroup (Fin 2) ℂ ∧ lpsV₂ ∈ specialUnitaryGroup (Fin 2) ℂ ∧
      lpsV₃ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨smul_mem_specialUnitaryGroup_of ?_ ?_, smul_mem_specialUnitaryGroup_of ?_ ?_,
    smul_mem_specialUnitaryGroup_of ?_ ?_⟩
  all_goals first
    | (ext i j
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num)
    | (simp [det_fin_two_of, Complex.ext_iff]; norm_num)

/-- The six letters `V₁, V₂, V₃, V₁⁻¹, V₂⁻¹, V₃⁻¹` (inverses are adjoints in `SU(2)`). -/
noncomputable def lpsGen : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![lpsV₁, lpsV₂, lpsV₃, star lpsV₁, star lpsV₂, star lpsV₃]

/-- The product of a word of length `m` in the six letters (an element of `W_m(𝒢₂)`). -/
noncomputable def lpsWord {m : ℕ} (w : Fin m → Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun i => lpsGen (w i)).prod

/-- `β_{i+2}(U)` of [Yu, `eqn60`]: the block `U` on the coordinates `i, i + 1` (from `0`),
the identity elsewhere. -/
def twoLevel (d i : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  of fun a b => if h : i ≤ a.val ∧ a.val < i + 2 ∧ i ≤ b.val ∧ b.val < i + 2 then
    U ⟨a.val - i, by omega⟩ ⟨b.val - i, by omega⟩ else if a = b then 1 else 0

/-- The product [Yu, `eqn62`] = [HRC, Eq. (20)], read left to right:
`∏_{i=1}^{d-1} ∏_{j=i+1}^{d} β_j(G^i_j)`; with indices from `0`, the factor for `(i, j)` is
`twoLevel d j (G i j)` for `0 ≤ i ≤ j ≤ d − 2`. -/
def printedProduct (d : ℕ) (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((List.range (d - 1)).map fun i =>
    ((List.range' i (d - 1 - i)).map fun j => twoLevel d j (G i j)).prod).prod

/-- `R_m` of [Yu, App. B] (as a set): the printed products with every block in `W_m(𝒢₂)`. -/
def yuRm (d m : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {U | ∃ w : ℕ → ℕ → Fin m → Fin 6, U = printedProduct d fun i j => lpsWord (w i j)}

/-- `R̃_m = R_m ∪ R_m⁻¹` of [Yu, Sec. IV.A]; the elements of `R_m` are unitary, so their
inverses are their adjoints. -/
def yuTRm (d m : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {U | U ∈ yuRm d m ∨ star U ∈ yuRm d m}

/-! ## The erratum -/

/-- `M` fixes the first basis vector: its first column is `e₀`. -/
def FixesFirst {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : Prop :=
  ∀ a, M a 0 = if a = 0 then 1 else 0

theorem fixesFirst_one {d : ℕ} : FixesFirst (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :=
  fun a => by simp [Matrix.one_apply]

theorem FixesFirst.mul {d : ℕ} {M N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hM : FixesFirst M)
    (hN : FixesFirst N) : FixesFirst (M * N) := by
  intro a
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp only [hN 0, ↓reduceIte, mul_one, hM a]
  · intro c _ hc
    simp only [hN c, hc, ↓reduceIte, mul_zero]
  · simp

theorem fixesFirst_twoLevel {d i : ℕ} (hi : 1 ≤ i) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    FixesFirst (twoLevel (d + 1) i U) := by
  intro a
  have h0 : ¬ (i ≤ a.val ∧ a.val < i + 2 ∧ i ≤ (0 : Fin (d + 1)).val ∧
      (0 : Fin (d + 1)).val < i + 2) := by
    simp only [Fin.val_zero, not_and, not_lt]
    omega
  simp only [twoLevel, of_apply]
  rw [dite_eq_right_of_eq_false (eq_false h0)]

theorem fixesFirst_list_prod {d : ℕ} (l : List (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))
    (h : ∀ M ∈ l, FixesFirst M) : FixesFirst l.prod :=
  List.prod_induction _ (fun _ _ => FixesFirst.mul) fixesFirst_one h

theorem twoLevel_zero_mul_apply {d : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    {R : Matrix (Fin (d + 3)) (Fin (d + 3)) ℂ} (hR : FixesFirst (d := d + 2) R) :
    (twoLevel (d + 3) 0 A * R) ⟨2, by omega⟩ 0 = 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp only [hR 0, ↓reduceIte, mul_one, twoLevel, of_apply]
    split_ifs with h h'
    · simp at h
    · simp at h'
    · rfl
  · intro c _ hc
    simp only [hR c, hc, ↓reduceIte, mul_zero]
  · simp

/-- **The printed `R_m` misses most of `SU(d)`** ([Yu, `eqn62`], [HRC, Eq. (20)]): for
`d ≥ 3` and any blocks, the printed product has entry `(3, 1)` (counted from `1`) equal to
zero, i.e. it maps `e₁` into `span(e₁, e₂)`. -/
theorem printedProduct_apply_two_zero (d : ℕ) (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    printedProduct (d + 3) G ⟨2, by omega⟩ 0 = 0 := by
  have e1 : List.range (d + 3 - 1) = 0 :: List.range' (0 + 1) (d + 1) := by
    rw [show d + 3 - 1 = d + 1 + 1 by omega, List.range_eq_range', List.range'_succ]
  have e2 : List.range' 0 (d + 3 - 1 - 0) = 0 :: List.range' (0 + 1) (d + 1) := by
    rw [show d + 3 - 1 - 0 = d + 1 + 1 by omega, List.range'_succ]
  rw [printedProduct, e1, List.map_cons, List.prod_cons, e2, List.map_cons, List.prod_cons,
    Matrix.mul_assoc]
  refine twoLevel_zero_mul_apply _ (FixesFirst.mul (fixesFirst_list_prod _ ?_)
    (fixesFirst_list_prod _ ?_))
  · intro M hM
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
    exact fixesFirst_twoLevel (by have := (List.mem_range'_1.mp hj).1; omega) _
  · intro M hM
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
    refine fixesFirst_list_prod _ fun N hN => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN
    have := (List.mem_range'_1.mp hi).1
    have := (List.mem_range'_1.mp hj).1
    exact fixesFirst_twoLevel (by omega) _

/-- The rotation `e₁ ↦ −e₃`, `e₃ ↦ e₁` in `SU(3)`. -/
def rotZeroTwo : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 1, 0; -1, 0, 0]

theorem rotZeroTwo_mem_specialUnitaryGroup : rotZeroTwo ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotZeroTwo, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [rotZeroTwo, det_fin_three]

/-- **Counterexample to the printed [Yu, Lemma 1] for `d = 3`**: every element of
`R̃_m = R_m ∪ R_m⁻¹` has operator-norm distance at least `1` from `rotZeroTwo`, for every
`m`. -/
theorem one_le_opNorm_rotZeroTwo_sub {m : ℕ} {V : Matrix (Fin 3) (Fin 3) ℂ}
    (hV : V ∈ yuTRm 3 m) : 1 ≤ opNorm (rotZeroTwo - V) := by
  rcases hV with ⟨w, rfl⟩ | ⟨w, hw⟩
  · have h0 : printedProduct 3 (fun i j => lpsWord (w i j)) 2 0 = 0 :=
      printedProduct_apply_two_zero 0 _
    refine le_trans (le_of_eq ?_) (NLQC.Core.MoE.norm_entry_le_opNorm _ 2 0)
    rw [Matrix.sub_apply, h0]
    simp [rotZeroTwo]
  · have h0 : printedProduct 3 (fun i j => lpsWord (w i j)) 2 0 = 0 :=
      printedProduct_apply_two_zero 0 _
    have hV : V 0 2 = 0 := by
      have := congrFun (congrFun hw 2) 0
      rw [h0, Matrix.star_apply] at this
      simpa using this
    refine le_trans (le_of_eq ?_) (NLQC.Core.MoE.norm_entry_le_opNorm _ 0 2)
    rw [Matrix.sub_apply, hV]
    simp [rotZeroTwo]

/-- [Yu, Lemma 1] (`eqn35`–`eqn36`) as printed, for dimension `d`, word length `m` and
error `ζ`: every `U ∈ SU(d)` is within `ζ` of some element of `R̃_m`. -/
def LemmaOne (d m : ℕ) (ζ : ℝ) : Prop :=
  ∀ U ∈ specialUnitaryGroup (Fin d) ℂ, ∃ V ∈ yuTRm d m, opNorm (U - V) < ζ

/-- **Erratum**: [Yu, Lemma 1] with the printed `R_m` fails for `d = 3`, every word length
`m` and every `ζ ≤ 1`. -/
theorem not_lemmaOne_three (m : ℕ) {ζ : ℝ} (hζ : ζ ≤ 1) : ¬ LemmaOne 3 m ζ := by
  intro h
  obtain ⟨V, hV, hlt⟩ := h rotZeroTwo rotZeroTwo_mem_specialUnitaryGroup
  linarith [one_le_opNorm_rotZeroTwo_sub hV]

end NLQC.Papers.YuControlled
