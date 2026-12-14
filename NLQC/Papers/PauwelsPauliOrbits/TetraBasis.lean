module

public import NLQC.Math.WeylCliffords
public import NLQC.Math.WeylOrbit

@[expose] public section

/-!
# Pauwels et al.: tetrahedral orbit bases and their fiducial normal form
-/

namespace NLQC.Papers.PauwelsPauliOrbits

open Matrix NLQC.Math FourierMonomial

variable (d n : ℕ)

/-! ### The suffix-sum matrix and its inverse -/

/-- `T_{il} = [i ≤ l]`: `(T x)_i = Σ_{l ≥ i} x_l` (the SUM chain on labels). -/
def upperOnes : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod d) :=
  of fun i l => if i ≤ l then 1 else 0

/-- `D_{ij} = [i = j] - [j = i + 1]`: `(D s)_i = s_i - s_{i+1}` (`s_{n+1} = 0`). -/
def diffMat : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod d) :=
  of fun i j => if i = j then 1 else if (j : ℕ) = i + 1 then -1 else 0

variable {d n}

theorem upperOnes_mulVec_apply (x : Fin (n + 1) → ZMod d) (i : Fin (n + 1)) :
    (upperOnes d n *ᵥ x) i = ∑ l, if i ≤ l then x l else 0 := by
  simp only [mulVec, dotProduct, upperOnes, of_apply, ite_mul, one_mul, zero_mul]

theorem upperOnes_mul_diffMat : upperOnes d n * diffMat d n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [upperOnes, diffMat, of_apply]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_single j]
    · have : i ≤ j ↔ i = j := by
        rw [Fin.le_def, Fin.ext_iff]
        omega
      simp only [this, ↓reduceIte, mul_one]
    · intro l _ hl
      have : ¬ (j : ℕ) = l + 1 := by omega
      simp [hl, this]
    · simp
  · obtain ⟨l0, hl0⟩ : ∃ l0 : Fin (n + 1), (l0 : ℕ) + 1 = j :=
      ⟨⟨j - 1, by omega⟩, by simp only; omega⟩
    have hne : j ≠ l0 := by
      intro h
      rw [h] at hl0
      omega
    rw [Fintype.sum_eq_add j l0 hne]
    · have h1 : ¬ l0 = j := Ne.symm hne
      have h2 : i ≤ l0 ↔ i ≤ j ∧ i ≠ j := by
        rw [Fin.le_def, Fin.le_def, Ne, Fin.ext_iff]
        omega
      simp only [↓reduceIte, h1, hl0.symm, mul_one, h2]
      by_cases hij : i = j
      · subst hij
        simp
      · by_cases hle : i ≤ j <;> simp [hij, hle]
    · intro l ⟨hl1, hl2⟩
      have : ¬ (j : ℕ) = l + 1 := by
        intro h
        apply hl2
        rw [Fin.ext_iff]
        omega
      simp [hl1, this]

theorem diffMat_mul_upperOnes : diffMat d n * upperOnes d n = 1 :=
  mul_eq_one_comm.mp upperOnes_mul_diffMat

/-- `D (c, …, c) = c e_n`. -/
theorem diffMat_mulVec_const (c : ZMod d) :
    diffMat d n *ᵥ (fun _ => c) = Pi.single (Fin.last n) c := by
  funext i
  simp only [mulVec, dotProduct, diffMat, of_apply, ite_mul, one_mul, neg_mul, zero_mul]
  by_cases hi : i = Fin.last n
  · subst hi
    rw [Pi.single_eq_same, Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro l _ hl
      have : ¬ (l : ℕ) = n + 1 := by
        have := l.isLt
        omega
      simp [Ne.symm hl, this]
    · simp
  · rw [Pi.single_eq_of_ne hi]
    obtain ⟨l0, hl0⟩ : ∃ l0 : Fin (n + 1), (l0 : ℕ) = i + 1 := by
      have : (i : ℕ) < n := by
        have := i.isLt
        have : (i : ℕ) ≠ n := fun h => hi (Fin.ext (by simp [h]))
        omega
      exact ⟨⟨i + 1, by omega⟩, rfl⟩
    have hne : i ≠ l0 := by
      intro h
      rw [← h] at hl0
      omega
    rw [Fintype.sum_eq_add i l0 hne]
    · have : ¬ l0 = i := Ne.symm hne
      simp [hne, hl0]
    · intro l ⟨hl1, hl2⟩
      have : ¬ (l : ℕ) = i + 1 := fun h => hl2 (Fin.ext (by rw [h, hl0]))
      simp [Ne.symm hl1, this]

/-! ### The group `G_d^{(n)}` -/

variable (d n) [NeZero d]

/-- The configuration with its last label set to `0`. -/
def dropLast (g : Fin (n + 1) → ZMod d) : Fin (n + 1) → ZMod d :=
  fun j => if j = Fin.last n then 0 else g j

/-- The `Z` exponent of `∏_i (Z_i Z_{i+1}^*)^{g_i}`: `(g' D)_j = g_j - g_{j-1}` with
`g' = dropLast g`. -/
def zPart (g : Fin (n + 1) → ZMod d) : Fin (n + 1) → ZMod d :=
  dropLast d n g ᵥ* diffMat d n

/-- The generator `Z_i Z_{i+1}^* = W(0, e_i - e_{i+1})`. -/
noncomputable def genZZ (i : Fin n) : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  piWeyl d (Fin (n + 1)) 0 (Pi.single i.castSucc 1 - Pi.single i.succ 1)

/-- The generator `X^{⊗(n+1)} = W((1, …, 1), 0)`. -/
noncomputable def genX : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  piWeyl d (Fin (n + 1)) (fun _ => 1) 0

/-- **The group element** `U_g = ∏_i (Z_i Z_{i+1}^*)^{g_i} (X^{⊗(n+1)})^{g_n}` of `G_d^{(n)}`. -/
noncomputable def tetraOp (g : Fin (n + 1) → ZMod d) :
    Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  piWeyl d (Fin (n + 1)) 0 (zPart d n g) * piWeyl d (Fin (n + 1)) (fun _ => g (Fin.last n)) 0

variable {d n}

omit [NeZero d] in
theorem dropLast_add (g h : Fin (n + 1) → ZMod d) :
    dropLast d n (g + h) = dropLast d n g + dropLast d n h := by
  funext j
  simp only [dropLast, Pi.add_apply]
  split_ifs <;> simp

omit [NeZero d] in
theorem zPart_add (g h : Fin (n + 1) → ZMod d) :
    zPart d n (g + h) = zPart d n g + zPart d n h := by
  rw [zPart, zPart, zPart, dropLast_add, add_vecMul]

omit [NeZero d] in
/-- `Σ_j (zPart g)_j = 0`. -/
theorem zPart_dotProduct_const (g : Fin (n + 1) → ZMod d) (c : ZMod d) :
    zPart d n g ⬝ᵥ (fun _ => c) = 0 := by
  rw [zPart, ← dotProduct_mulVec, diffMat_mulVec_const, dotProduct_single]
  simp [dropLast]

omit [NeZero d] in
/-- `zPart g T = dropLast g`. -/
theorem zPart_vecMul_upperOnes (g : Fin (n + 1) → ZMod d) :
    zPart d n g ᵥ* upperOnes d n = dropLast d n g := by
  rw [zPart, vecMul_vecMul, diffMat_mul_upperOnes, vecMul_one]

/-- `U_g = W((g_n, …, g_n), zPart g)`. -/
theorem tetraOp_eq (g : Fin (n + 1) → ZMod d) :
    tetraOp d n g = piWeyl d (Fin (n + 1)) (fun _ => g (Fin.last n)) (zPart d n g) := by
  rw [tetraOp, piWeyl_mul_piWeyl, zPart_dotProduct_const, AddChar.map_zero_eq_one, one_smul,
    zero_add, add_zero]

/-- `U_{g + h} = U_g U_h`: a representation of `(ℤ/d)^{n+1}`. -/
theorem tetraOp_add (g h : Fin (n + 1) → ZMod d) :
    tetraOp d n (g + h) = tetraOp d n g * tetraOp d n h := by
  rw [tetraOp_eq, tetraOp_eq, tetraOp_eq, piWeyl_mul_piWeyl, zPart_dotProduct_const,
    AddChar.map_zero_eq_one, one_smul, zPart_add]
  rfl

theorem tetraOp_zero : tetraOp d n 0 = 1 := by
  rw [tetraOp_eq]
  have h1 : zPart d n 0 = 0 := by
    have := zPart_add (d := d) (n := n) 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  rw [h1]
  exact piWeyl_zero_zero d _

omit [NeZero d] in
/-- Row `i < n` of `D` is `e_i - e_{i+1}`. -/
theorem single_castSucc_vecMul_diffMat (i : Fin n) :
    Pi.single i.castSucc 1 ᵥ* diffMat d n = Pi.single i.castSucc 1 - Pi.single i.succ 1 := by
  rw [single_one_vecMul]
  funext j
  simp only [row_apply, diffMat, of_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The basis vector `e_i` (`i < n`) gives the generator `Z_i Z_{i+1}^*`. -/
theorem tetraOp_single_castSucc (i : Fin n) :
    tetraOp d n (Pi.single i.castSucc 1) = genZZ d n i := by
  rw [tetraOp, genZZ, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
  have h1 : (fun _ : Fin (n + 1) => (0 : ZMod d)) = 0 := rfl
  have h2 : dropLast d n (Pi.single i.castSucc 1) = Pi.single i.castSucc 1 := by
    funext j
    simp only [dropLast]
    split_ifs with h
    · subst h
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
    · rfl
  rw [h1, piWeyl_zero_zero, Matrix.mul_one, zPart, h2, single_castSucc_vecMul_diffMat]

/-- The basis vector `e_n` gives the generator `X^{⊗(n+1)}`. -/
theorem tetraOp_single_last : tetraOp d n (Pi.single (Fin.last n) 1) = genX d n := by
  rw [tetraOp_eq, genX, Pi.single_eq_same]
  have : zPart d n (Pi.single (Fin.last n) 1) = 0 := by
    have h2 : dropLast d n (Pi.single (Fin.last n) 1) = 0 := by
      funext j
      simp only [dropLast, Pi.zero_apply]
      split_ifs with h
      · rfl
      · exact Pi.single_eq_of_ne h _
    rw [zPart, h2, zero_vecMul]
  rw [this]

/-! ### The SUM chain, the last-site Fourier transform and `C_diag` -/

variable (d n)

/-- **The SUM chain** `S_d(n)`: `|j⟩ ↦ |T j⟩`, `(T j)_i = Σ_{l ≥ i} j_l`. -/
def sumChain : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  linearPerm (upperOnes d n)

/-- `H_d^{(n)}`: the Fourier transform on the last site. -/
noncomputable def lastFourier : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  siteFourier (· = Fin.last n)

/-- `C_diag = H_d^{(n)} S_d(n)†`. -/
noncomputable def cDiag : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  lastFourier d n * star (sumChain d n)

variable {d n}

omit [NeZero d] in
theorem star_sumChain : star (sumChain d n) = linearPerm (diffMat d n) :=
  star_linearPerm upperOnes_mul_diffMat diffMat_mul_upperOnes

theorem sumChain_mem_cliffordLevel_one : sumChain d n ∈ cliffordLevel d (Fin (n + 1)) 1 :=
  linearPerm_mem_cliffordLevel_one upperOnes_mul_diffMat diffMat_mul_upperOnes

theorem lastFourier_mem_cliffordLevel_one : lastFourier d n ∈ cliffordLevel d (Fin (n + 1)) 1 :=
  siteFourier_mem_cliffordLevel_one _

/-- `C_diag` is a Clifford. -/
theorem cDiag_mem_cliffordLevel_one : cDiag d n ∈ cliffordLevel d (Fin (n + 1)) 1 :=
  clifford_mul_mem lastFourier_mem_cliffordLevel_one
    (clifford_star_mem sumChain_mem_cliffordLevel_one)

theorem cDiag_mem_unitaryGroup : cDiag d n ∈ unitaryGroup (Fin (n + 1) → ZMod d) ℂ :=
  cDiag_mem_cliffordLevel_one.1

/-- `S† W(a, b) S = W(D a, b T)`. -/
theorem star_sumChain_conj (a b : Fin (n + 1) → ZMod d) :
    star (sumChain d n) * piWeyl d (Fin (n + 1)) a b * sumChain d n =
      piWeyl d (Fin (n + 1)) (diffMat d n *ᵥ a) (b ᵥ* upperOnes d n) :=
  star_linearPerm_mul_piWeyl_mul_linearPerm upperOnes_mul_diffMat diffMat_mul_upperOnes a b

/-- **`C_diag` diagonalizes the group**: `C_diag U_g C_diag† = Z^g = W(0, g)`. -/
theorem cDiag_conj_tetraOp (g : Fin (n + 1) → ZMod d) :
    cDiag d n * tetraOp d n g * star (cDiag d n) = piWeyl d (Fin (n + 1)) 0 g := by
  have e : cDiag d n * tetraOp d n g * star (cDiag d n) = lastFourier d n *
      (star (sumChain d n) * tetraOp d n g * sumChain d n) * (lastFourier d n)ᴴ := by
    simp only [cDiag, star_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [e, tetraOp_eq, star_sumChain_conj, diffMat_mulVec_const, zPart_vecMul_upperOnes,
    lastFourier, siteFourier_mul_piWeyl_mul_conjTranspose]
  have hphase : (∏ i : Fin (n + 1), if i = Fin.last n then
      (ZMod.stdAddChar (-(Pi.single (Fin.last n) (g (Fin.last n)) i * dropLast d n g i)) : ℂ)
        else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with h
    · subst h
      simp [dropLast]
    · rfl
  rw [hphase, one_smul]
  congr 1
  · funext i
    split_ifs with h
    · subst h
      simp [dropLast]
    · simp [Pi.single_eq_of_ne h]
  · funext i
    split_ifs with h
    · subst h
      simp
    · simp [dropLast, h]

/-- `eq:change_group_rep`: `S_d(n) Z_i S_d(n)† = Z_i Z_{i+1}^*` for `i < n`. -/
theorem sumChain_conj_single (i : Fin n) :
    sumChain d n * piWeyl d (Fin (n + 1)) 0 (Pi.single i.castSucc 1) * star (sumChain d n) =
      genZZ d n i := by
  have h := star_linearPerm_mul_piWeyl_mul_linearPerm (diffMat_mul_upperOnes (d := d) (n := n))
    upperOnes_mul_diffMat 0 (Pi.single i.castSucc 1)
  rw [← star_sumChain, star_star, mulVec_zero] at h
  rw [h, genZZ, single_castSucc_vecMul_diffMat]

/-- `eq:change_group_rep`: `S_d(n) X_n S_d(n)† = X^{⊗(n+1)}`. -/
theorem sumChain_conj_last :
    sumChain d n * piWeyl d (Fin (n + 1)) (Pi.single (Fin.last n) 1) 0 * star (sumChain d n) =
      genX d n := by
  have h := star_linearPerm_mul_piWeyl_mul_linearPerm (diffMat_mul_upperOnes (d := d) (n := n))
    upperOnes_mul_diffMat (Pi.single (Fin.last n) 1) 0
  rw [← star_sumChain, star_star, zero_vecMul] at h
  rw [h, genX]
  congr 1
  funext i
  rw [upperOnes_mulVec_apply, Finset.sum_eq_single (Fin.last n)]
  · simp [Fin.le_last]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

/-! ### Joint eigenbasis, fiducial normal form and orbit bases -/

variable (d n)

/-- **The joint eigenvectors** `Φ_h = C_diag† e_h = S_d(n) (⊗_{i<n} |h_i⟩ ⊗ H†|h_n⟩)`. -/
noncomputable def eigenvec (h : Fin (n + 1) → ZMod d) : (Fin (n + 1) → ZMod d) → ℂ :=
  fun y => star (cDiag d n) y h

/-- **Fiducial preparation** `V = S_d(n) H^{(n)†} D H^{⊗(n+1)}` (`eq:GenFidPhase`). -/
noncomputable def fidPrep (D : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ) :
    Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  sumChain d n * star (lastFourier d n) * D * piFourier d (Fin (n + 1))

/-- **The fiducial state** `ψ_D = V |0⟩^{⊗(n+1)}` for a diagonal `D = diag(e^{i α})`. -/
noncomputable def fiducial (dv : (Fin (n + 1) → ZMod d) → ℂ) : (Fin (n + 1) → ZMod d) → ℂ :=
  fidPrep d n (diagonal dv) *ᵥ Pi.single 0 1

/-- **The orbit basis** `M_ψ = Σ_g U_g |ψ⟩⟨g|` (columns `U_g ψ`). -/
noncomputable def orbitU (ψ : (Fin (n + 1) → ZMod d) → ℂ) :
    Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ :=
  orbitMatrix (tetraOp d n) ψ

variable {d n}

theorem fidPrep_eq (D : Matrix (Fin (n + 1) → ZMod d) (Fin (n + 1) → ZMod d) ℂ) :
    fidPrep d n D = star (cDiag d n) * D * piFourier d (Fin (n + 1)) := by
  simp only [fidPrep, cDiag, star_mul, star_star]

omit [NeZero d] in
/-- `(D y)_i = y_i - y_{i+1}` for `i < n`. -/
theorem diffMat_mulVec_castSucc (y : Fin (n + 1) → ZMod d) (i : Fin n) :
    (diffMat d n *ᵥ y) i.castSucc = y i.castSucc - y i.succ := by
  simp only [mulVec, dotProduct, diffMat, of_apply, ite_mul, one_mul, neg_mul, zero_mul]
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [Fintype.sum_eq_add i.castSucc i.succ hlt.ne]
  · have h1 : ¬ (i.castSucc = i.succ) := hlt.ne
    have h2 : ((i.succ : Fin (n + 1)) : ℕ) = (i.castSucc : ℕ) + 1 := by simp
    simp only [↓reduceIte, h1, h2]
    ring
  · intro l ⟨hl1, hl2⟩
    have : ¬ (l : ℕ) = (i : ℕ) + 1 := fun h => hl2 (Fin.ext (by simp [h]))
    simp [Ne.symm hl1, this]

omit [NeZero d] in
/-- `(D y)_n = y_n`. -/
theorem diffMat_mulVec_last (y : Fin (n + 1) → ZMod d) :
    (diffMat d n *ᵥ y) (Fin.last n) = y (Fin.last n) := by
  simp only [mulVec, dotProduct, diffMat, of_apply, ite_mul, one_mul, neg_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro l _ hl
    have : ¬ (l : ℕ) = n + 1 := by have := l.isLt; omega
    simp [Ne.symm hl, this]
  · simp

/-- **Appendix A, explicit eigenvectors**:
`Φ_h(y) = [y_i - y_{i+1} = h_i for i < n] χ(-h_n y_n)/√d`, i.e.
`Φ_h = d^{-1/2} Σ_k ω^{-k h_n} |s_0 + k, …, s_{n-1} + k, k⟩` with `s_i = Σ_{l ≥ i} h_l`. -/
theorem eigenvec_apply (h y : Fin (n + 1) → ZMod d) :
    eigenvec d n h y = (∏ i : Fin n, if y i.castSucc - y i.succ = h i.castSucc then (1 : ℂ)
      else 0) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ *
        ZMod.stdAddChar (-(h (Fin.last n) * y (Fin.last n)))) := by
  have hstar : star (cDiag d n) = sumChain d n * (lastFourier d n)ᴴ := by
    rw [cDiag, star_mul, star_star, star_eq_conjTranspose]
  rw [eigenvec, hstar, sumChain, Matrix.mul_apply, Finset.sum_eq_single (diffMat d n *ᵥ y)]
  · rw [linearPerm_apply, ite_eq_left (by rw [mulVec_mulVec, upperOnes_mul_diffMat,
      one_mulVec]), one_mul, lastFourier, siteFourier, conjTranspose_piKron, piKron_apply,
      Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [ite_eq_right (Fin.castSucc_ne_last i), conjTranspose_one, Matrix.one_apply,
        diffMat_mulVec_castSucc]
    · rw [ite_eq_left rfl, conjTranspose_apply, zmodFourier_apply, star_mul', star_sqrt_inv,
        star_stdAddChar, diffMat_mulVec_last, mul_comm (h (Fin.last n))]
  · intro z _ hz
    rw [linearPerm_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hz (by rw [mulVec_mulVec, diffMat_mul_upperOnes, one_mulVec])
  · simp

/-- `U_g Φ_h = χ(g · h) Φ_h`. -/
theorem tetraOp_mulVec_eigenvec (g h : Fin (n + 1) → ZMod d) :
    tetraOp d n g *ᵥ eigenvec d n h = (ZMod.stdAddChar (g ⬝ᵥ h) : ℂ) • eigenvec d n h := by
  have hC := (mem_unitaryGroup_iff').mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  have hU : tetraOp d n g = star (cDiag d n) * piWeyl d (Fin (n + 1)) 0 g * cDiag d n := by
    rw [← cDiag_conj_tetraOp]
    simp only [Matrix.mul_assoc, hC, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hC, Matrix.one_mul]
  have hcol : eigenvec d n h = star (cDiag d n) *ᵥ Pi.single h 1 := by
    funext y
    rw [mulVec_single_one]
    rfl
  have hC' := (mem_unitaryGroup_iff).mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  have hZ : piWeyl d (Fin (n + 1)) 0 g *ᵥ Pi.single h 1 =
      (ZMod.stdAddChar (g ⬝ᵥ h) : ℂ) • Pi.single h 1 := by
    rw [piWeyl_zero_mulVec]
    funext x
    by_cases hx : x = h
    · subst hx
      simp
    · simp [Pi.single_eq_of_ne hx]
  rw [hU, hcol, mulVec_mulVec, Matrix.mul_assoc _ (cDiag d n), hC', Matrix.mul_one,
    ← mulVec_mulVec, hZ, mulVec_smul]

/-- `C_diag ψ_D = D F e₀`. -/
theorem cDiag_mulVec_fiducial (dv : (Fin (n + 1) → ZMod d) → ℂ) :
    cDiag d n *ᵥ fiducial d n dv = diagonal dv *ᵥ fun x => piFourier d (Fin (n + 1)) x 0 := by
  have hC := (mem_unitaryGroup_iff).mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  rw [fiducial, fidPrep_eq, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC,
    Matrix.one_mul, ← mulVec_mulVec, mulVec_single_one]
  rfl

/-- `eq:genFid`: `ψ_D = |G|^{-1/2} Σ_h d_h Φ_h`. -/
theorem fiducial_eq_sum (dv : (Fin (n + 1) → ZMod d) → ℂ) :
    fiducial d n dv = ((Real.sqrt (Fintype.card (Fin (n + 1) → ZMod d)) : ℝ) : ℂ)⁻¹ •
      ∑ h, dv h • eigenvec d n h := by
  have hC := (mem_unitaryGroup_iff').mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  have : fiducial d n dv = star (cDiag d n) *ᵥ (cDiag d n *ᵥ fiducial d n dv) := by
    rw [mulVec_mulVec, hC, one_mulVec]
  rw [this, cDiag_mulVec_fiducial]
  funext y
  simp only [Pi.smul_apply, Finset.sum_apply, eigenvec, smul_eq_mul]
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mulVec_diagonal, piFourier_apply_zero]
  ring

/-- **The orbit basis of a normal-form fiducial is `V`**: `M_{ψ_D} = V`; equivalently
`C_diag M_{ψ_D} = D H^{⊗(n+1)}` (the proof of [PBPG] `lem:localizability`). -/
theorem orbitU_fiducial (dv : (Fin (n + 1) → ZMod d) → ℂ) :
    orbitU d n (fiducial d n dv) = fidPrep d n (diagonal dv) := by
  have hC := (mem_unitaryGroup_iff').mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  have hC' := (mem_unitaryGroup_iff).mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  have key : cDiag d n * orbitU d n (fiducial d n dv) =
      diagonal dv * piFourier d (Fin (n + 1)) := by
    rw [orbitU, mul_orbitMatrix, orbitMatrix_conj hC]
    simp only [cDiag_conj_tetraOp]
    rw [cDiag_mulVec_fiducial, orbitMatrix_diagonal_fourier]
  rw [fidPrep_eq, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hC, Matrix.one_mul]

/-- `C_diag M_ψ` is the diagonal-Weyl orbit of `C_diag ψ`. -/
theorem cDiag_mul_orbitU (ψ : (Fin (n + 1) → ZMod d) → ℂ) :
    cDiag d n * orbitU d n ψ =
      orbitMatrix (fun g => piWeyl d (Fin (n + 1)) 0 g) (cDiag d n *ᵥ ψ) := by
  have hC := (mem_unitaryGroup_iff').mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  rw [orbitU, mul_orbitMatrix, orbitMatrix_conj hC]
  simp only [cDiag_conj_tetraOp]

theorem orbitU_mem_unitaryGroup_iff_cDiag (ψ : (Fin (n + 1) → ZMod d) → ℂ) :
    orbitU d n ψ ∈ unitaryGroup (Fin (n + 1) → ZMod d) ℂ ↔
      orbitMatrix (fun g => piWeyl d (Fin (n + 1)) 0 g) (cDiag d n *ᵥ ψ) ∈
        unitaryGroup (Fin (n + 1) → ZMod d) ℂ := by
  rw [← cDiag_mul_orbitU]
  have hC := cDiag_mem_unitaryGroup (d := d) (n := n)
  constructor
  · exact fun h => mul_mem hC h
  · intro h
    have := mul_mem (Unitary.star_mem hC) h
    rwa [← Matrix.mul_assoc, (mem_unitaryGroup_iff').mp hC, Matrix.one_mul] at this

/-- **Orthonormal orbits, equal weights**: `M_ψ` is unitary iff `|⟨Φ_h, ψ⟩|² = 1/|G|` for
every joint eigenvector `Φ_h`. -/
theorem orbitU_mem_unitaryGroup_iff_normSq (ψ : (Fin (n + 1) → ZMod d) → ℂ) :
    orbitU d n ψ ∈ unitaryGroup (Fin (n + 1) → ZMod d) ℂ ↔
      ∀ h, Complex.normSq (star (eigenvec d n h) ⬝ᵥ ψ) =
        (Fintype.card (Fin (n + 1) → ZMod d) : ℝ)⁻¹ := by
  rw [orbitU_mem_unitaryGroup_iff_cDiag, orbitMatrix_piWeyl_zero_mem_unitaryGroup_iff]
  have e : ∀ h, (cDiag d n *ᵥ ψ) h = star (eigenvec d n h) ⬝ᵥ ψ := by
    intro h
    simp only [mulVec, dotProduct, eigenvec, Pi.star_apply, star_apply, star_star]
  simp only [e]

/-- **Orthonormal orbits are exactly the normal-form fiducials** (`eq:genFid`, Observation
`eq:GenFidPhase`): `M_ψ` is unitary iff `ψ = V e₀` for a diagonal unitary `D = diag(d)`. -/
theorem orbitU_mem_unitaryGroup_iff (ψ : (Fin (n + 1) → ZMod d) → ℂ) :
    orbitU d n ψ ∈ unitaryGroup (Fin (n + 1) → ZMod d) ℂ ↔
      ∃ dv, IsUnimodular dv ∧ ψ = fiducial d n dv := by
  have hC := (mem_unitaryGroup_iff').mp (cDiag_mem_unitaryGroup (d := d) (n := n))
  constructor
  · intro h
    rw [orbitU_mem_unitaryGroup_iff_cDiag] at h
    obtain ⟨dv, hdv, hv⟩ := exists_unimodular_of_orbitMatrix_mem_unitaryGroup h
    refine ⟨dv, hdv, ?_⟩
    have : ψ = star (cDiag d n) *ᵥ (cDiag d n *ᵥ ψ) := by
      rw [mulVec_mulVec, hC, one_mulVec]
    rw [this, hv, ← cDiag_mulVec_fiducial, mulVec_mulVec, hC, one_mulVec]
  · rintro ⟨dv, hdv, rfl⟩
    rw [orbitU_fiducial, fidPrep_eq]
    exact mul_mem (mul_mem (Unitary.star_mem (cDiag_mem_unitaryGroup)) (diagonal_mem_unitaryGroup
      hdv)) (piFourier_mem_unitaryGroup d)

/-- **Completeness** (`eq:completeness`, `eq:completeness-EJM`):
`Σ_g U_g |ψ⟩⟨ψ| U_g† = 1` iff the orbit of `ψ` is an orthonormal basis. -/
theorem sum_orbit_projectors_eq_one_iff (ψ : (Fin (n + 1) → ZMod d) → ℂ) :
    ∑ g, vecMulVec (tetraOp d n g *ᵥ ψ) (star (tetraOp d n g *ᵥ ψ)) = 1 ↔
      orbitU d n ψ ∈ unitaryGroup (Fin (n + 1) → ZMod d) ℂ := by
  have e : ∑ g, vecMulVec (tetraOp d n g *ᵥ ψ) (star (tetraOp d n g *ᵥ ψ)) =
      orbitU d n ψ * star (orbitU d n ψ) := by
    ext i j
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, star_apply, Pi.star_apply, orbitU,
      orbitMatrix_apply]
  rw [e, mem_unitaryGroup_iff]

end NLQC.Papers.PauwelsPauliOrbits
