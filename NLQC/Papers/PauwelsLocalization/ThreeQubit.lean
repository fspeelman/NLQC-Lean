module

public import NLQC.Core.Localization.BlindTeleportationExact

@[expose] public section

/-!
# Pauwels et al.: three-qubit measurements in the finite Vaidman scheme (`app:3qubit`)
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix NLQC NLQC.Core
open scoped Kronecker

/-- Three qubits (Alice, Bob, Cindy). -/
abbrev Qubit3 := (Fin 2 × Fin 2) × Fin 2

/-! ### Operators on three qubits -/

section Operators

variable {R : Type} [CommRing R]

/-- A single-qubit operator acting on party `p` (`0` = Alice, `1` = Bob, `2` = Cindy). -/
def onParty (p : Fin 3) (A : Matrix (Fin 2) (Fin 2) R) : Matrix Qubit3 Qubit3 R :=
  match p with
  | 0 => (A ⊗ₖ 1) ⊗ₖ 1
  | 1 => (1 ⊗ₖ A) ⊗ₖ 1
  | 2 => (1 ⊗ₖ 1) ⊗ₖ A

theorem onParty_mul (p : Fin 3) (A B : Matrix (Fin 2) (Fin 2) R) :
    onParty p (A * B) = onParty p A * onParty p B := by
  fin_cases p <;> simp [onParty, ← mul_kronecker_mul]

theorem onParty_one (p : Fin 3) : onParty p (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  fin_cases p <;> simp [onParty]

theorem onParty_map (f : R →+* ℂ) (p : Fin 3) (A : Matrix (Fin 2) (Fin 2) R) :
    (onParty p A).map f = onParty p (A.map f) := by
  fin_cases p <;>
    simp [onParty, kronecker_map, Matrix.map_one _ (map_zero f) (map_one f)]

end Operators

/-- `1 ⊗ σ_b ⊗ σ_c`, the teleportation distortion of Bob and Cindy. -/
def bcPauli (b c : Fin 2 × Fin 2) : Matrix Qubit3 Qubit3 ℂ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW b) ⊗ₖ pauliW c

/-- The three-qubit Pauli `σ_a ⊗ σ_b ⊗ σ_c`. -/
def pauli3 (a b c : Fin 2 × Fin 2) : Matrix Qubit3 Qubit3 ℂ :=
  (pauliW a ⊗ₖ pauliW b) ⊗ₖ pauliW c

theorem pauli3_eq (a b c : Fin 2 × Fin 2) :
    pauli3 a b c = onParty 0 (pauliW a) * onParty 1 (pauliW b) * onParty 2 (pauliW c) := by
  simp only [pauli3, onParty, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- The single-qubit generators `X` (`kind = 0`) and `Z` (`kind = 1`) on party `p`. -/
def gen3 (p : Fin 3) (kind : Fin 2) : Matrix Qubit3 Qubit3 ℂ :=
  onParty p (pauliW (if kind = 0 then (1, 0) else (0, 1)))

/-! ### The hierarchy conditions -/

/-- `𝓜_{bc} = M† (1 ⊗ σ_b ⊗ σ_c) M`. -/
def calM (M : Matrix Qubit3 Qubit3 ℂ) (b c : Fin 2 × Fin 2) : Matrix Qubit3 Qubit3 ℂ :=
  star M * bcPauli b c * M

/-- **[PPDG, `eq:3party`]**: the first level of the three-party Vaidman scheme (two ebits). -/
def ThreePartyLevelOne (M : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  M ∈ unitaryGroup Qubit3 ℂ ∧ ∀ b c, IsRowMonomial (calM M b c)

/-- **[PPDG, `eq:2ndlevel3qubit`]**: the second level of the three-party Vaidman scheme
(17 ebits): `𝓜_{bc} σ 𝓜_{bc}†` is monomial for all `b, c` and all three-qubit Paulis `σ`. -/
def ThreePartyLevelTwo (M : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  M ∈ unitaryGroup Qubit3 ℂ ∧
    ∀ b c a₁ a₂ a₃, IsRowMonomial (calM M b c * pauli3 a₁ a₂ a₃ * star (calM M b c))

theorem calM_mem {M : Matrix Qubit3 Qubit3 ℂ} (hM : M ∈ unitaryGroup Qubit3 ℂ)
    (b c : Fin 2 × Fin 2) : calM M b c ∈ unitaryGroup Qubit3 ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM)
    (kronecker_mem_unitaryGroup (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (pauliBasis.mem b)) (pauliBasis.mem c))) hM

theorem isRowMonomial_pauliW (s : Fin 2 × Fin 2) : IsRowMonomial (pauliW s) := by
  intro i
  refine ⟨i - s.1, fun w hw => ?_⟩
  have hne : i ≠ w + s.1 := fun h => hw (by rw [h]; abel)
  simp only [pauliW, of_apply, hne, ite_false]

theorem isRowMonomial_pauli3 (a b c : Fin 2 × Fin 2) : IsRowMonomial (pauli3 a b c) :=
  ((isRowMonomial_pauliW a).kronecker (isRowMonomial_pauliW b)).kronecker (isRowMonomial_pauliW c)

/-- Level one implies level two. -/
theorem threePartyLevelTwo_of_levelOne {M : Matrix Qubit3 Qubit3 ℂ}
    (h : ThreePartyLevelOne M) : ThreePartyLevelTwo M :=
  ⟨h.1, fun b c a₁ a₂ a₃ => ((h.2 b c).mul (isRowMonomial_pauli3 a₁ a₂ a₃)).mul
    ((h.2 b c).star_of_unitary (calM_mem h.1 b c))⟩

theorem conj_mul_of_mem {N : Matrix Qubit3 Qubit3 ℂ} (hN : N ∈ unitaryGroup Qubit3 ℂ)
    (A B : Matrix Qubit3 Qubit3 ℂ) :
    N * (A * B) * star N = (N * A * star N) * (N * B * star N) := by
  have h : star N * N = 1 := (mem_unitaryGroup_iff').mp hN
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star N) N, h, Matrix.one_mul]

/-- **Reduction to generators**: monomiality of `N σ N†` for every three-qubit Pauli follows
from the six generators. -/
theorem isRowMonomial_conj_pauli3 {N : Matrix Qubit3 Qubit3 ℂ} (hN : N ∈ unitaryGroup Qubit3 ℂ)
    (h : ∀ p kind, IsRowMonomial (N * gen3 p kind * star N)) (a₁ a₂ a₃ : Fin 2 × Fin 2) :
    IsRowMonomial (N * pauli3 a₁ a₂ a₃ * star N) := by
  have hone : IsRowMonomial (N * 1 * star N) := by
    rw [Matrix.mul_one, (mem_unitaryGroup_iff).mp hN]
    exact isRowMonomial_one
  have hx : ∀ (p : Fin 3) (kind x : Fin 2),
      IsRowMonomial (N * onParty p (pauliW (if kind = 0 then (x, 0) else (0, x))) * star N) := by
    intro p kind x
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · have h0 : (if kind = 0 then ((0 : Fin 2), (0 : Fin 2)) else (0, 0)) = (0, 0) := by
        split_ifs <;> rfl
      rw [h0, pauliW_zero, onParty_one]
      exact hone
    · exact h p kind
  have hs : ∀ (p : Fin 3) (s : Fin 2 × Fin 2),
      IsRowMonomial (N * onParty p (pauliW s) * star N) := by
    intro p s
    have h0 := hx p 0 s.1
    have h1 := hx p 1 s.2
    simp only [ite_true, one_ne_zero, ite_false] at h0 h1
    rw [pauliW_split, onParty_mul, conj_mul_of_mem hN]
    exact h0.mul h1
  rw [pauli3_eq, conj_mul_of_mem hN, conj_mul_of_mem hN]
  exact ((hs 0 a₁).mul (hs 1 a₂)).mul (hs 2 a₃)

/-- **Level two from the six generators.** -/
theorem threePartyLevelTwo_of_gen {M : Matrix Qubit3 Qubit3 ℂ} (hM : M ∈ unitaryGroup Qubit3 ℂ)
    (h : ∀ b c p kind, IsRowMonomial (calM M b c * gen3 p kind * star (calM M b c))) :
    ThreePartyLevelTwo M :=
  ⟨hM, fun b c => isRowMonomial_conj_pauli3 (calM_mem hM b c) (h b c)⟩

/-! ### Exact data -/

section Exact

variable {R : Type} [CommRing R]

/-- `1 ⊗ σ_b ⊗ σ_c` over `R`. -/
def bcPauliR (b c : Fin 2 × Fin 2) : Matrix Qubit3 Qubit3 R :=
  ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ pauliWR b) ⊗ₖ pauliWR c

/-- The generators over `R`. -/
def gen3R (p : Fin 3) (kind : Fin 2) : Matrix Qubit3 Qubit3 R :=
  onParty p (pauliWR (if kind = 0 then (1, 0) else (0, 1)))

theorem bcPauliR_map (f : R →+* ℂ) (b c : Fin 2 × Fin 2) :
    (bcPauliR b c).map f = bcPauli b c := by
  simp [bcPauliR, bcPauli, kronecker_map, pauliWR_map, Matrix.map_one _ (map_zero f) (map_one f)]

theorem gen3R_map (f : R →+* ℂ) (p : Fin 3) (kind : Fin 2) :
    (gen3R p kind).map f = gen3 p kind := by
  rw [gen3R, onParty_map, pauliWR_map, gen3]

/-- `(t A)† G (t A) = t² (A_R† G_R A_R)` for a real scalar `t`. -/
theorem star_smul_map_mul_mul3 (C : ConjEmbedding R) (t : ℝ) (A G : Matrix Qubit3 Qubit3 R) :
    star ((t : ℂ) • A.map C.toComplex) * G.map C.toComplex * ((t : ℂ) • A.map C.toComplex) =
      ((t * t : ℝ) : ℂ) • (cTR C.conj A * G * A).map C.toComplex := by
  rw [Matrix.map_mul, Matrix.map_mul, map_cTR, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_eq_conjTranspose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.ofReal_mul]

/-- `(t A) G (t A)† = t² (A_R G_R A_R†)` for a real scalar `t`. -/
theorem smul_map_mul_mul_star3 (C : ConjEmbedding R) (t : ℝ) (A G : Matrix Qubit3 Qubit3 R) :
    ((t : ℂ) • A.map C.toComplex) * G.map C.toComplex * star ((t : ℂ) • A.map C.toComplex) =
      ((t * t : ℝ) : ℂ) • (A * G * cTR C.conj A).map C.toComplex := by
  rw [Matrix.map_mul, Matrix.map_mul, map_cTR, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_eq_conjTranspose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.ofReal_mul]

/-- `N_R(b, c) = M_R† (1 ⊗ σ_b ⊗ σ_c) M_R`. -/
def calMR (conj : R → R) (Mz : Matrix Qubit3 Qubit3 R) (b c : Fin 2 × Fin 2) :
    Matrix Qubit3 Qubit3 R :=
  cTR conj Mz * bcPauliR b c * Mz

/-- The complex matrix `t M_R`. -/
noncomputable def exactMat (C : ConjEmbedding R) (t : ℝ) (Mz : Matrix Qubit3 Qubit3 R) :
    Matrix Qubit3 Qubit3 ℂ :=
  (t : ℂ) • Mz.map C.toComplex

theorem calM_exactMat (C : ConjEmbedding R) (t : ℝ) (Mz : Matrix Qubit3 Qubit3 R)
    (b c : Fin 2 × Fin 2) :
    calM (exactMat C t Mz) b c = ((t * t : ℝ) : ℂ) • (calMR C.conj Mz b c).map C.toComplex := by
  rw [calM, ← bcPauliR_map C.toComplex, exactMat, star_smul_map_mul_mul3, calMR]

theorem mem_unitary_exactMat (C : ConjEmbedding R) {t : ℝ} {n : ℕ} (ht : t * t * n = 1)
    {Mz : Matrix Qubit3 Qubit3 R} (h : cTR C.conj Mz * Mz = (n : R) • 1) :
    exactMat C t Mz ∈ unitaryGroup Qubit3 ℂ := by
  rw [mem_unitaryGroup_iff']
  have := star_smul_map_mul_mul3 C t Mz 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_one, h] at this
  have hmap : ((n : R) • (1 : Matrix Qubit3 Qubit3 R)).map C.toComplex =
      (n : ℂ) • (1 : Matrix Qubit3 Qubit3 ℂ) := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [exactMat, this, hmap, smul_smul]
  have hs : ((t * t : ℝ) : ℂ) * (n : ℂ) = 1 := by exact_mod_cast ht
  rw [hs, one_smul]

/-- Exact level-two data: `N_R G_R N_R†` is monomial for every `b, c` and generator `G`. -/
def LevelTwoR (conj : R → R) (Mz : Matrix Qubit3 Qubit3 R) : Prop :=
  ∀ b c p kind, IsRowMonomialR (calMR conj Mz b c * gen3R p kind * cTR conj (calMR conj Mz b c))

/-- Exact level-one data: `N_R` is monomial for every `b, c`. -/
def LevelOneR (conj : R → R) (Mz : Matrix Qubit3 Qubit3 R) : Prop :=
  ∀ b c, IsRowMonomialR (calMR conj Mz b c)

instance [DecidableEq R] (conj : R → R) (Mz : Matrix Qubit3 Qubit3 R) :
    Decidable (LevelTwoR conj Mz) := by
  unfold LevelTwoR; infer_instance

instance [DecidableEq R] (conj : R → R) (Mz : Matrix Qubit3 Qubit3 R) :
    Decidable (LevelOneR conj Mz) := by
  unfold LevelOneR; infer_instance

theorem levelTwo_exactMat (C : ConjEmbedding R) {t : ℝ} {n : ℕ} (ht : t * t * n = 1)
    {Mz : Matrix Qubit3 Qubit3 R} (hU : cTR C.conj Mz * Mz = (n : R) • 1)
    (h : LevelTwoR C.conj Mz) : ThreePartyLevelTwo (exactMat C t Mz) := by
  refine threePartyLevelTwo_of_gen (mem_unitary_exactMat C ht hU) fun b c p kind => ?_
  rw [calM_exactMat, ← gen3R_map C.toComplex]
  have := smul_map_mul_mul_star3 C (t * t) (calMR C.conj Mz b c) (gen3R p kind)
  rw [this]
  exact ((h b c p kind).map C.toComplex).smul _

theorem levelOne_exactMat (C : ConjEmbedding R) {t : ℝ} {n : ℕ} (ht : t * t * n = 1)
    {Mz : Matrix Qubit3 Qubit3 R} (hU : cTR C.conj Mz * Mz = (n : R) • 1)
    (h : LevelOneR C.conj Mz) : ThreePartyLevelOne (exactMat C t Mz) := by
  refine ⟨mem_unitary_exactMat C ht hU, fun b c => ?_⟩
  rw [calM_exactMat]
  exact ((h b c).map C.toComplex).smul _

/-- A row of `u P_R` with two nonzero entries is not monomial. -/
theorem not_isRowMonomial_smul_map (f : R →+* ℂ) {u : ℂ} (hu : u ≠ 0) {P : Matrix Qubit3 Qubit3 R}
    (z w₁ w₂ : Qubit3) (hw : w₁ ≠ w₂) (h₁ : f (P z w₁) ≠ 0) (h₂ : f (P z w₂) ≠ 0) :
    ¬ IsRowMonomial (u • P.map f) := by
  intro h
  obtain ⟨z', hz'⟩ := h z
  have key : ∀ w, f (P z w) ≠ 0 → w = z' := fun w hw' => by
    by_contra hne
    have := hz' w hne
    rw [Matrix.smul_apply, map_apply, smul_eq_mul] at this
    exact hw' ((mul_eq_zero.mp this).resolve_left hu)
  exact hw ((key w₁ h₁).trans (key w₂ h₂).symm)

/-- `adjoint (t M_R) = t M_R†`. -/
theorem star_exactMat (C : ConjEmbedding R) (t : ℝ) (Mz : Matrix Qubit3 Qubit3 R) :
    star (exactMat C t Mz) = exactMat C t (cTR C.conj Mz) := by
  rw [exactMat, exactMat, star_smul, Complex.star_def, Complex.conj_ofReal, star_eq_conjTranspose,
    map_cTR]

end Exact

/-! ### Data of `app:3qubit` -/

/-- The row index `4a + 2b + c` of `((a, b), c)`. -/
def qubit3Idx (p : Qubit3) : ℕ := 4 * p.1.1.val + 2 * p.1.2.val + p.2.val

/-- A matrix on three qubits from its rows in the order `000, 001, …, 111`. -/
def matOfList3 {R : Type} [Zero R] (L : List (List R)) : Matrix Qubit3 Qubit3 R :=
  Matrix.of fun i j => (L.getD (qubit3Idx i) []).getD (qubit3Idx j) 0

/-- The integers with the trivial conjugation. -/
noncomputable def intEmbedding : ConjEmbedding ℤ :=
  ⟨id, Int.castRingHom ℂ, fun x => by simp⟩

/-- `2 M_106` as printed in `app:3qubit`. -/
def m106Z : Matrix Qubit3 Qubit3 ℤ := matOfList3
  [[0, 0, 0, 0, -1, 1, 1, -1],
   [0, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 1, 1, -1, -1],
   [1, 1, 1, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, -1, 1, -1],
   [1, -1, -1, 1, 0, 0, 0, 0],
   [1, -1, 1, -1, 0, 0, 0, 0],
   [-1, -1, 1, 1, 0, 0, 0, 0]]

/-- `a + c i ∈ ℤ[√2, i]`. -/
def zi (a c : ℤ) : ZsqrtI 2 := ⟨a, 0, c, 0⟩

/-- `2 M_98` as printed in `app:3qubit`. -/
def m98Z : Matrix Qubit3 Qubit3 (ZsqrtI 2) := matOfList3
  [[0, 0, 0, 0, 1, 1, 1, 1],
   [0, 0, 0, 0, 1, -1, 1, -1],
   [0, 0, 0, 0, 1, 1, -1, -1],
   [1, 1, 1, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, zi 0 (-1), zi 0 1, zi 0 1, zi 0 (-1)],
   [1, -1, 1, -1, 0, 0, 0, 0],
   [zi 0 1, zi 0 1, zi 0 (-1), zi 0 (-1), 0, 0, 0, 0],
   [1, -1, -1, 1, 0, 0, 0, 0]]

/-- `M_106` of `app:3qubit` (columns are the basis vectors). -/
noncomputable def M106 : Matrix Qubit3 Qubit3 ℂ := exactMat intEmbedding (1 / 2) m106Z

/-- `M_98` of `app:3qubit` as printed (columns are the basis vectors). -/
noncomputable def M98 : Matrix Qubit3 Qubit3 ℂ := exactMat (ZsqrtI.embedding 2) (1 / 2) m98Z

theorem m106Z_unitary : cTR intEmbedding.conj m106Z * m106Z = ((4 : ℕ) : ℤ) • 1 := by
  decide +kernel

theorem m106Z_levelTwo : LevelTwoR intEmbedding.conj m106Z := by
  decide +kernel

theorem m98Z_unitary : cTR (ZsqrtI.embedding 2).conj m98Z * m98Z = ((4 : ℕ) : ZsqrtI 2) • 1 := by
  decide +kernel

theorem half_mul_half_mul_four : (1 / 2 : ℝ) * (1 / 2) * ((4 : ℕ) : ℝ) = 1 := by norm_num

/-- **[PPDG, `app:3qubit`]: `M_106` solves `eq:2ndlevel3qubit`.** -/
theorem app3qubit_m106_levelTwo : ThreePartyLevelTwo M106 :=
  levelTwo_exactMat intEmbedding half_mul_half_mul_four m106Z_unitary m106Z_levelTwo

theorem m106Z_calMR_entries :
    calMR intEmbedding.conj m106Z (0, 0) (1, 0) ((0, 0), 0) ((0, 0), 0) = -2 ∧
      calMR intEmbedding.conj m106Z (0, 0) (1, 0) ((0, 0), 0) ((0, 1), 1) = 2 := by
  decide +kernel

/-- `M_106` is not at the first level `eq:3party` (`𝓜_{1,X}` is not monomial). -/
theorem app3qubit_m106_not_levelOne : ¬ ThreePartyLevelOne M106 := by
  intro h
  have := h.2 (0, 0) (1, 0)
  rw [M106, calM_exactMat] at this
  refine not_isRowMonomial_smul_map intEmbedding.toComplex (by norm_num) ((0, 0), 0) ((0, 0), 0)
    ((0, 1), 1) (by decide) ?_ ?_ this
  · rw [m106Z_calMR_entries.1]; simp [intEmbedding]
  · rw [m106Z_calMR_entries.2]; simp [intEmbedding]

/-- `N_R G_R N_R†` for `M_98`, `b₀ = 1`, `c₀ = X`, `G = X ⊗ 1 ⊗ 1`. -/
def m98Witness : Matrix Qubit3 Qubit3 (ZsqrtI 2) :=
  calMR ZsqrtI.conj m98Z (0, 0) (1, 0) * gen3R 0 0 *
    cTR ZsqrtI.conj (calMR ZsqrtI.conj m98Z (0, 0) (1, 0))

theorem m98Z_witness :
    m98Witness ((0, 0), 0) ((0, 0), 0) = zi 8 0 ∧ m98Witness ((0, 0), 0) ((0, 0), 1) = zi 0 8 := by
  decide +kernel

/-- **Erratum ([PPDG, `app:3qubit`]): the printed `M_98` does not solve
`eq:2ndlevel3qubit`.** For `b₀ = 1`, `c₀ = X` and `σ = X ⊗ 1 ⊗ 1` the first row of
`𝓜 σ 𝓜†` has the two nonzero entries `1/2` and `i/2`. -/
theorem app3qubit_m98_not_levelTwo : ¬ ThreePartyLevelTwo M98 := by
  intro h
  have h2 := h.2 (0, 0) (1, 0) (1, 0) (0, 0) (0, 0)
  have hgen : pauli3 (1, 0) (0, 0) (0, 0) = gen3 0 0 := by
    rw [pauli3_eq, pauliW_zero, onParty_one, onParty_one, Matrix.mul_one, Matrix.mul_one, gen3]
    rfl
  rw [hgen, M98, calM_exactMat, ← gen3R_map (ZsqrtI.embedding 2).toComplex,
    smul_map_mul_mul_star3] at h2
  change IsRowMonomial (_ • m98Witness.map _) at h2
  refine not_isRowMonomial_smul_map (ZsqrtI.embedding 2).toComplex (by norm_num)
    ((0, 0), 0) ((0, 0), 0) ((0, 0), 1) (by decide) ?_ ?_ h2
  · rw [m98Z_witness.1]
    simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply, zi]
  · rw [m98Z_witness.2]
    simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply, zi]

theorem m98Z_star_levelOne :
    LevelOneR (ZsqrtI.embedding 2).conj (cTR (ZsqrtI.embedding 2).conj m98Z) := by
  decide +kernel

theorem m98Z_star_unitary :
    cTR (ZsqrtI.embedding 2).conj (cTR (ZsqrtI.embedding 2).conj m98Z) *
      cTR (ZsqrtI.embedding 2).conj m98Z = ((4 : ℕ) : ZsqrtI 2) • 1 := by
  decide +kernel

/-- The adjoint of the printed `M_98` is at the first level `eq:3party` (its columns, the
conjugated rows of `M_98`, are product states). -/
theorem app3qubit_m98_star_levelOne : ThreePartyLevelOne (star M98) := by
  rw [M98, star_exactMat]
  exact levelOne_exactMat _ half_mul_half_mul_four m98Z_star_unitary m98Z_star_levelOne

/-! ### Single-party Bloch vectors and iso-entanglement -/

/-- `⟨ψ_j| σ_s^{(p)} |ψ_j⟩` for the `j`-th basis vector: `s = (1, 0)` gives the `x`, `s = (0, 1)`
the `z` and `s = (1, 1)` (`XZ = -iY`) `-i` times the `y` component of the Bloch vector of
party `p`. -/
def blochEntry (M : Matrix Qubit3 Qubit3 ℂ) (p : Fin 3) (s : Fin 2 × Fin 2) (j : Qubit3) : ℂ :=
  (star M * onParty p (pauliW s) * M) j j

/-- `M_R† σ_s^{(p)} M_R`; its diagonal gives the Bloch components (`blochEntry_exactMat`). -/
def blochMatR {R : Type} [CommRing R] (conj : R → R) (Mz : Matrix Qubit3 Qubit3 R) (p : Fin 3)
    (s : Fin 2 × Fin 2) : Matrix Qubit3 Qubit3 R :=
  cTR conj Mz * onParty p (pauliWR s) * Mz

theorem blochEntry_exactMat {R : Type} [CommRing R] (C : ConjEmbedding R) (t : ℝ)
    (Mz : Matrix Qubit3 Qubit3 R) (p : Fin 3) (s : Fin 2 × Fin 2) (j : Qubit3) :
    blochEntry (exactMat C t Mz) p s j =
      ((t * t : ℝ) : ℂ) * C.toComplex (blochMatR C.conj Mz p s j j) := by
  rw [blochEntry, ← pauliWR_map C.toComplex, ← onParty_map, exactMat, star_smul_map_mul_mul3]
  rfl

theorem m106Z_bloch : ∀ p : Fin 3, ∀ j : Qubit3,
    (blochMatR intEmbedding.conj m106Z p (1, 0) j j = 2 ∨
      blochMatR intEmbedding.conj m106Z p (1, 0) j j = -2) ∧
    blochMatR intEmbedding.conj m106Z p (1, 1) j j = 0 ∧
    (blochMatR intEmbedding.conj m106Z p (0, 1) j j = 2 ∨
      blochMatR intEmbedding.conj m106Z p (0, 1) j j = -2) := by
  decide +kernel

theorem m106Z_bloch_vertices : ∀ p : Fin 3, ∀ ex ez : Bool, ∃ j : Qubit3,
    blochMatR intEmbedding.conj m106Z p (1, 0) j j =
      (if ex then 2 else -2) ∧
    blochMatR intEmbedding.conj m106Z p (0, 1) j j =
      (if ez then 2 else -2) := by
  decide +kernel

theorem intEmbedding_toComplex (x : ℤ) : intEmbedding.toComplex x = x := rfl

/-- **[PPDG, `app:3qubit`]: the Bloch vectors of `M_106` lie on one square.** For every party
and basis vector the Bloch vector is `(±1/2, 0, ±1/2)`. -/
theorem app3qubit_m106_bloch (p : Fin 3) (j : Qubit3) :
    (blochEntry M106 p (1, 0) j = 1 / 2 ∨ blochEntry M106 p (1, 0) j = -1 / 2) ∧
      blochEntry M106 p (1, 1) j = 0 ∧
      (blochEntry M106 p (0, 1) j = 1 / 2 ∨ blochEntry M106 p (0, 1) j = -1 / 2) := by
  obtain ⟨hx, hy, hz⟩ := m106Z_bloch p j
  simp only [M106, blochEntry_exactMat, intEmbedding_toComplex]
  refine ⟨?_, ?_, ?_⟩
  · rcases hx with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> norm_num
  · rw [hy]; push_cast; ring
  · rcases hz with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> norm_num

/-- Every vertex `(±1/2, 0, ±1/2)` of the square occurs for every party. -/
theorem app3qubit_m106_bloch_vertices (p : Fin 3) (ex ez : Bool) : ∃ j : Qubit3,
    blochEntry M106 p (1, 0) j = (if ex then 1 / 2 else -1 / 2) ∧
      blochEntry M106 p (0, 1) j = (if ez then 1 / 2 else -1 / 2) := by
  obtain ⟨j, hx, hz⟩ := m106Z_bloch_vertices p ex ez
  refine ⟨j, ?_, ?_⟩ <;>
    simp only [M106, blochEntry_exactMat, intEmbedding_toComplex, hx, hz] <;>
    split_ifs <;> push_cast <;> norm_num

/-- `σ_a ⊗ σ_b ⊗ σ_c` over `R`. -/
def pauli3R {R : Type} [CommRing R] (a b c : Fin 2 × Fin 2) : Matrix Qubit3 Qubit3 R :=
  (pauliWR a ⊗ₖ pauliWR b) ⊗ₖ pauliWR c

theorem m106Z_localPauli : ∀ j : Qubit3, ∃ a b c : Fin 2 × Fin 2, ∃ e : Bool, ∀ i : Qubit3,
    m106Z i j = (if e then 1 else -1) *
      (pauli3R a b c * m106Z : Matrix Qubit3 Qubit3 ℤ) i ((0, 0), 0) := by
  decide +kernel

/-- **[PPDG, `app:3qubit`]: `M_106` is iso-entangled.** Every basis vector is, up to a sign, the
image of the first one under a local Pauli `σ_a ⊗ σ_b ⊗ σ_c`. -/
theorem app3qubit_m106_isoEntangled (j : Qubit3) : ∃ a b c : Fin 2 × Fin 2, ∃ e : ℂ,
    (e = 1 ∨ e = -1) ∧ ∀ i, M106 i j = e * (pauli3 a b c * M106) i ((0, 0), 0) := by
  obtain ⟨a, b, c, e, h⟩ := m106Z_localPauli j
  refine ⟨a, b, c, if e then 1 else -1, by split_ifs <;> simp, fun i => ?_⟩
  have hP : pauli3 a b c = (pauli3R a b c).map intEmbedding.toComplex := by
    simp [pauli3, pauli3R, kronecker_map, pauliWR_map]
  rw [hP, M106, exactMat, Matrix.mul_smul, ← Matrix.map_mul, Matrix.smul_apply, Matrix.smul_apply,
    map_apply, map_apply, h i]
  split_ifs <;> simp

theorem m98Z_bloch_bob : ∀ j : Qubit3,
    (blochMatR (ZsqrtI.embedding 2).conj m98Z 1 (1, 0) j j = zi 2 0 ∨
      blochMatR (ZsqrtI.embedding 2).conj m98Z 1 (1, 0) j j = zi (-2) 0) ∧
    blochMatR (ZsqrtI.embedding 2).conj m98Z 1 (1, 1) j j = 0 ∧
    (blochMatR (ZsqrtI.embedding 2).conj m98Z 1 (0, 1) j j = zi 2 0 ∨
      blochMatR (ZsqrtI.embedding 2).conj m98Z 1 (0, 1) j j = zi (-2) 0) := by
  decide +kernel

/-- **Erratum ([PPDG, `app:3qubit`])**: for the printed `M_98` the second party's Bloch vectors
are `(±1/2, 0, ±1/2)`, coplanar vertices of a square rather than of a tetrahedron. -/
theorem app3qubit_m98_bloch_bob (j : Qubit3) :
    (blochEntry M98 1 (1, 0) j = 1 / 2 ∨ blochEntry M98 1 (1, 0) j = -1 / 2) ∧
      blochEntry M98 1 (1, 1) j = 0 ∧
      (blochEntry M98 1 (0, 1) j = 1 / 2 ∨ blochEntry M98 1 (0, 1) j = -1 / 2) := by
  obtain ⟨hx, hy, hz⟩ := m98Z_bloch_bob j
  simp only [M98, blochEntry_exactMat]
  refine ⟨?_, ?_, ?_⟩
  · rcases hx with h | h <;> [left; right] <;> rw [h] <;>
      simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply, zi, neg_div, one_div]
  · rw [hy]; simp
  · rcases hz with h | h <;> [left; right] <;> rw [h] <;>
      simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply, zi, neg_div, one_div]

end NLQC.Papers.PauwelsLocalization
