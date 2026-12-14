module

public import NLQC.Papers.PauwelsPauliOrbits.Qubits

@[expose] public section

/-!
# Pauwels et al.: three-qubit tetrahedral bases
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math NLQC.Core Complex

/-- A vector on three qubits from its eight amplitudes in the order `000, …, 111`. -/
def tri (v : Fin 8 → ℂ) : (Fin 3 → ZMod 2) → ℂ := fun y =>
  if y 0 = 0 then
    (if y 1 = 0 then (if y 2 = 0 then v 0 else v 1) else (if y 2 = 0 then v 2 else v 3))
  else
    (if y 1 = 0 then (if y 2 = 0 then v 4 else v 5) else (if y 2 = 0 then v 6 else v 7))

theorem eq_tri_cases (y : Fin 3 → ZMod 2) :
    ∃ a b c : ZMod 2, y = ![a, b, c] :=
  ⟨y 0, y 1, y 2, by funext i; fin_cases i <;> rfl⟩

theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := rfl

/-- The `X^{⊗3}` partner of `![a, b, c]`. -/
theorem vec_add_ones (a b c : ZMod 2) : ![a, b, c] + ones 2 = ![a + 1, b + 1, c + 1] := by
  funext i
  fin_cases i <;> rfl

/-! ### The PPI example `eq:3qPPI` -/

/-- The Dicke amplitudes of `eq:3qPPI`: `c₀ = 1/2`, `c₁ = (9+3i)/20`, `c₂ = (-1+3i)/20`,
`c₃ = 0`. -/
noncomputable def ppi3 : ℕ → ℂ := fun k =>
  if k = 0 then 1 / 2 else if k = 1 then (9 + 3 * I) / 20 else if k = 2 then (-1 + 3 * I) / 20
  else 0

theorem normSq_div_ofNat (z : ℂ) (m : ℕ) [m.AtLeastTwo] :
    Complex.normSq (z / (OfNat.ofNat m : ℂ)) = Complex.normSq z / (OfNat.ofNat m : ℝ) ^ 2 := by
  rw [Complex.normSq_div, show (OfNat.ofNat m : ℂ) = ((OfNat.ofNat m : ℝ) : ℂ) by push_cast; rfl,
    Complex.normSq_ofReal, sq]

/-- **`eq:3qPPI` gives an orthonormal basis.** -/
theorem ppi3_orthonormal :
    orbitU 2 2 (fun x => ppi3 (wt x)) ∈ unitaryGroup (Fin (2 + 1) → ZMod 2) ℂ := by
  rw [ppi_orthonormal_iff]
  intro k hk
  interval_cases k <;>
    simp [ppi3, Complex.normSq_apply] <;> norm_num

/-- **`eq:3qPPI` is the member `θ₀ = 0`, `θ₁ = α₁ = arctan(1/3)` of `eq:3qubitPPI`.** -/
theorem ppi3_eq_ppiFamily :
    ∀ k, k ≤ 3 → ppi3 k = ppiFamily 1 (fun k => if k = 0 then 0 else Real.arctan (1 / 3))
      (fun k => if k = 0 then 0 else Real.arctan (1 / 3)) k := by
  have hc : Real.cos (Real.arctan (1 / 3)) = 3 / Real.sqrt 10 := by
    rw [Real.cos_arctan]
    rw [show (1 : ℝ) + (1 / 3) ^ 2 = 10 / 9 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
  have hs : Real.sin (Real.arctan (1 / 3)) = 1 / Real.sqrt 10 := by
    rw [Real.sin_arctan]
    rw [show (1 : ℝ) + (1 / 3) ^ 2 = 10 / 9 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 9),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have h10' : (Real.sqrt 10 : ℝ) ≠ 0 := by positivity
  have hexp : Complex.exp ((Real.arctan (1 / 3) : ℝ) * I) = (3 + I) / (Real.sqrt 10 : ℝ) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, hc, hs]
    push_cast
    ring
  have hexp' : Complex.exp ((Real.arctan (1 / 3) + Real.pi / 2 : ℝ) * I) =
      I * ((3 + I) / (Real.sqrt 10 : ℝ)) := by
    rw [show ((Real.arctan (1 / 3) + Real.pi / 2 : ℝ) : ℂ) * I =
      (Real.arctan (1 / 3) : ℝ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add, hexp, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast
    ring
  have h10c : ((Real.sqrt 10 : ℝ) : ℂ) * ((Real.sqrt 10 : ℝ) : ℂ) = 10 := by
    rw [← ofReal_mul, h10]
    push_cast
    ring
  have h10c' : ((Real.sqrt 10 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h10'
  have h10s : ((Real.sqrt 10 : ℝ) : ℂ) ^ 2 = 10 := by rw [sq, h10c]
  intro k hk
  interval_cases k
  · simp [ppi3, ppiFamily]
  · simp only [ppi3, ppiFamily, one_ne_zero, ↓reduceIte, le_refl, hc, hexp]
    push_cast
    field_simp
    linear_combination (18 + 6 * I) * h10s
  · simp only [ppi3, ppiFamily, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
      ↓reduceIte, show ¬ (2 ≤ 1) by norm_num, show 2 * 1 + 1 - 2 = 1 by norm_num, one_ne_zero,
      hs, hexp']
    push_cast
    field_simp
    linear_combination (6 * I - 2) * h10s - 20 * Complex.I_sq
  · simp [ppi3, ppiFamily]

/-! ### The fiducial `eq:ex_psi_both_orient` -/

/-- `(2√10)⁻¹ [3, -3-i, 1, -3i, 1, -3i, 0, -i]`. -/
noncomputable def bothOrientVec : (Fin 3 → ZMod 2) → ℂ := fun y =>
  tri ![3, -3 - I, 1, -3 * I, 1, -3 * I, 0, -I] y / ((2 * Real.sqrt 10 : ℝ) : ℂ)

/-- **`eq:ex_psi_both_orient` gives an orthonormal basis.** -/
theorem bothOrient_orthonormal :
    orbitU 2 2 bothOrientVec ∈ unitaryGroup (Fin (2 + 1) → ZMod 2) ℂ := by
  rw [orbitU_qubit_mem_unitaryGroup_iff, card_qubits]
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hD : (2 * Real.sqrt 10) * (2 * Real.sqrt 10) = 40 := by nlinarith [h10]
  have hD0 : (2 * Real.sqrt 10 : ℝ) ≠ 0 := by positivity
  have hn : ∀ z : ℂ, Complex.normSq (z / ((2 * Real.sqrt 10 : ℝ) : ℂ)) =
      Complex.normSq z / 40 := by
    intro z
    rw [Complex.normSq_div, Complex.normSq_ofReal, hD]
  have hr : ∀ z w : ℂ, (star (z / ((2 * Real.sqrt 10 : ℝ) : ℂ)) *
      (w / ((2 * Real.sqrt 10 : ℝ) : ℂ))).re = (star z * w).re / 40 := by
    intro z w
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← ofReal_mul, hD,
      Complex.div_ofReal_re]
  intro x
  obtain ⟨a, b, c, rfl⟩ := eq_tri_cases x
  rw [vec_add_ones]
  simp only [bothOrientVec, hn, hr]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;>
    simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_add,
      one_add_one_zmod_two, ↓reduceIte, one_ne_zero, Matrix.cons_val] <;>
    simp [Complex.normSq_apply] <;> norm_num

/-! ### Three-qubit hierarchy -/

/-- Exactly at paper level `K + 2`: in `𝒞_{K+2}`, not in `𝒞_{K+1}`. -/
def IsExactLevel {n : ℕ} (M : Matrix (Fin (n + 1) → ZMod 2) (Fin (n + 1) → ZMod 2) ℂ)
    (K : ℕ) : Prop :=
  M ∈ cliffordLevel 2 (Fin (n + 1)) (K + 1) ∧ M ∉ cliffordLevel 2 (Fin (n + 1)) K

/-- `z₁ z₂ z₃ mod 2` (squares). -/
def squaresPoly : Finset (Fin 3) → ℤ := fun T => if T = Finset.univ then 1 else 0

/-- `z₁ + z₂ + z₃ + 4 z₁ z₂ z₃ mod 8`. -/
def mixedPoly : Finset (Fin 3) → ℤ := fun T =>
  if T.card = 1 then 1 else if T = Finset.univ then 4 else 0

/-- `z₁ z₃ + z₁ z₂ z₃ mod 4` (regular tetrahedra, half the size of the EJM). -/
def regularPoly : Finset (Fin 3) → ℤ := fun T =>
  if T = {0, 2} then 1 else if T = Finset.univ then 1 else 0

theorem squares_exactLevel : IsExactLevel (qubitBasis 2 1 squaresPoly) 1 :=
  ⟨(qubitBasis_mem_iff 2 1 _ 1).mpr (by decide), by
    rw [qubitBasis_mem_iff 2 1 _ 0]; decide⟩

theorem mixed_exactLevel : IsExactLevel (qubitBasis 2 3 mixedPoly) 1 :=
  ⟨(qubitBasis_mem_iff 2 3 _ 1).mpr (by decide), by
    rw [qubitBasis_mem_iff 2 3 _ 0]; decide⟩

theorem regular_exactLevel : IsExactLevel (qubitBasis 2 2 regularPoly) 2 :=
  ⟨(qubitBasis_mem_iff 2 2 _ 2).mpr (by decide), by
    rw [qubitBasis_mem_iff 2 2 _ 1]; decide⟩

/-- `f = (z₁ z₃ + z₁ z₂ z₃)/4` as a function of the bits. -/
theorem intPoly_regular (h : Fin 3 → ZMod 2) :
    intPoly 2 regularPoly h = (bit (h 0) * bit (h 2) + bit (h 0) * bit (h 1) * bit (h 2)) / 4 := by
  rw [intPoly, polyPhase, Finset.sum_eq_add ({0, 2} : Finset (Fin 3)) Finset.univ (by decide)]
  · simp only [regularPoly, ↓reduceIte,
      show (Finset.univ : Finset (Fin 3)) ≠ {0, 2} by decide, mono, Fin.prod_univ_three]
    rw [Finset.prod_pair (by decide)]
    push_cast
    ring
  · intro T _ ⟨h1, h2⟩
    simp [regularPoly, h1, h2]
  · intro h'
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h'
  · intro h'
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h'

/-- **The level-4 fiducial is the paper's vector** `½[1, 0, 0, (1-i)/2, (1+i)/2, 1, 1, 0]`. -/
theorem fiducial_regular :
    fiducial 2 2 (fun h => expPhase (intPoly 2 regularPoly h)) =
      tri ![1 / 2, 0, 0, (1 - I) / 4, (1 + I) / 4, 1 / 2, 1 / 2, 0] := by
  have h8 : Real.sqrt (Fintype.card (Fin (2 + 1) → ZMod 2)) * Real.sqrt 2 = 4 := by
    rw [card_qubits, ← Real.sqrt_mul (by norm_num), show (2 : ℝ) ^ (2 + 1) * 2 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hk : ((Real.sqrt (Fintype.card (Fin (2 + 1) → ZMod 2)) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 4 := by
    rw [← mul_inv, ← ofReal_mul, h8]
    push_cast
    ring
  have hchi1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    rw [stdAddChar_zmod_two]
    rfl
  have hq : expPhase (1 / 4) = I := expPhase_quarter
  have hh : expPhase (2 / 4) = -1 := by rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, expPhase_half]
  funext y
  rw [fiducial_qubit_apply, ← mul_assoc, hk]
  obtain ⟨a, b, c, rfl⟩ := eq_tri_cases y
  have hD : ∀ a b c : ZMod 2, diffMat 2 2 *ᵥ ![a, b, c] = ![a - b, b - c, c] := by
    intro a b c
    funext i
    fin_cases i
    · exact diffMat_mulVec_castSucc ![a, b, c] (0 : Fin 2)
    · exact diffMat_mulVec_castSucc ![a, b, c] (1 : Fin 2)
    · exact diffMat_mulVec_last ![a, b, c]
  have hdrop : ∀ u v w : ZMod 2, dropLast 2 2 ![u, v, w] = ![u, v, 0] := by
    intro u v w
    funext i
    fin_cases i <;> rfl
  have hsingle : (![a - b, b - c, 0] + Pi.single (Fin.last 2) 1 : Fin 3 → ZMod 2) =
      ![a - b, b - c, 1] := by
    funext i
    fin_cases i <;> simp [Fin.ext_iff]
  rw [hD, hdrop, hsingle, intPoly_regular, intPoly_regular]
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    rcases zmod_two_cases c with rfl | rfl <;>
    simp only [tri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, sub_self,
      sub_zero, zero_sub, show (-1 : ZMod 2) = 1 from rfl, ↓reduceIte, one_ne_zero,
      bit_zero, bit_one, Matrix.cons_val] <;>
    norm_num [expPhase_zero, hq, hh, bit_zero, bit_one, hchi1, expPhase_half] <;> ring

end NLQC.Papers.PauwelsPauliOrbits
