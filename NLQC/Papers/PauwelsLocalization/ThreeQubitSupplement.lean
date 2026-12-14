module

public import NLQC.Papers.PauwelsLocalization.ThreeQubit
public import NLQC.Core.Localization.NiceBellLocalization

@[expose] public section

-- The kernel certificate checks are split into small declarations and checked one at a time,
-- which keeps the memory of this module low.
set_option Elab.async false

/-!
# Pauwels et al.: the intended `M_98` from the computational appendix
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix NLQC NLQC.Core
open scoped Kronecker

/-! ### Invariance under Alice's unitaries -/

theorem onParty_zero_mul_bcPauli (U : Matrix (Fin 2) (Fin 2) ℂ) (b c : Fin 2 × Fin 2) :
    onParty 0 U * bcPauli b c = bcPauli b c * onParty 0 U := by
  simp only [onParty, bcPauli, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `𝓜_{bc}` does not change when Alice applies a unitary to her qubit. -/
theorem calM_onParty_zero_mul {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (M : Matrix Qubit3 Qubit3 ℂ) (b c : Fin 2 × Fin 2) :
    calM (onParty 0 U * M) b c = calM M b c := by
  have hU' : star (onParty 0 U) * onParty 0 U = 1 := by
    rw [onParty, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, ← star_eq_conjTranspose,
      (mem_unitaryGroup_iff').mp hU]
    simp
  calc calM (onParty 0 U * M) b c
      = star M * (star (onParty 0 U) * (bcPauli b c * onParty 0 U)) * M := by
        rw [calM, star_mul]; simp only [Matrix.mul_assoc]
    _ = star M * (star (onParty 0 U) * onParty 0 U * bcPauli b c) * M := by
        rw [← onParty_zero_mul_bcPauli]; simp only [Matrix.mul_assoc]
    _ = calM M b c := by rw [hU', Matrix.one_mul, calM]

theorem onParty_mem_unitaryGroup (p : Fin 3) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) : onParty p U ∈ unitaryGroup Qubit3 ℂ := by
  fin_cases p <;> simp only [onParty] <;>
    exact kronecker_mem_unitaryGroup (kronecker_mem_unitaryGroup (by first | exact hU |
      exact one_mem _) (by first | exact hU | exact one_mem _)) (by first | exact hU |
      exact one_mem _)

/-- **Alice's unitaries preserve `eq:2ndlevel3qubit`.** -/
theorem threePartyLevelTwo_onParty_zero_mul {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) {M : Matrix Qubit3 Qubit3 ℂ} (h : ThreePartyLevelTwo M) :
    ThreePartyLevelTwo (onParty 0 U * M) :=
  ⟨Submonoid.mul_mem _ (onParty_mem_unitaryGroup 0 hU) h.1, fun b c a₁ a₂ a₃ => by
    rw [calM_onParty_zero_mul hU]; exact h.2 b c a₁ a₂ a₃⟩

/-! ### Phase Paulis and their normalizers -/

/-- A phase times a three-qubit Pauli `σ_{a₁} ⊗ σ_{a₂} ⊗ σ_{a₃}`. -/
def IsPhasePauli3 (A : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  ∃ (c : ℂ) (a₁ a₂ a₃ : Fin 2 × Fin 2), A = c • pauli3 a₁ a₂ a₃

theorem pauli3_mul_pauli3 (a₁ a₂ a₃ b₁ b₂ b₃ : Fin 2 × Fin 2) :
    ∃ s : ℂ, pauli3 a₁ a₂ a₃ * pauli3 b₁ b₂ b₃ = s • pauli3 (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) := by
  simp only [pauli3, ← mul_kronecker_mul, pauliW_mul, smul_kronecker, kronecker_smul, smul_smul]
  exact ⟨_, rfl⟩

theorem IsPhasePauli3.mul {A B : Matrix Qubit3 Qubit3 ℂ} (hA : IsPhasePauli3 A)
    (hB : IsPhasePauli3 B) : IsPhasePauli3 (A * B) := by
  obtain ⟨c, a₁, a₂, a₃, rfl⟩ := hA
  obtain ⟨d, b₁, b₂, b₃, rfl⟩ := hB
  obtain ⟨s, hs⟩ := pauli3_mul_pauli3 a₁ a₂ a₃ b₁ b₂ b₃
  exact ⟨c * d * s, _, _, _, by rw [Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul, smul_smul]⟩

theorem IsPhasePauli3.smul {A : Matrix Qubit3 Qubit3 ℂ} (hA : IsPhasePauli3 A) (c : ℂ) :
    IsPhasePauli3 (c • A) := by
  obtain ⟨d, a₁, a₂, a₃, rfl⟩ := hA
  exact ⟨c * d, a₁, a₂, a₃, by rw [smul_smul]⟩

theorem IsPhasePauli3.isRowMonomial {A : Matrix Qubit3 Qubit3 ℂ} (hA : IsPhasePauli3 A) :
    IsRowMonomial A := by
  obtain ⟨c, a₁, a₂, a₃, rfl⟩ := hA
  exact (isRowMonomial_pauli3 a₁ a₂ a₃).smul c

theorem isPhasePauli3_one : IsPhasePauli3 1 :=
  ⟨1, 0, 0, 0, by simp [pauli3, Prod.zero_eq_mk, pauliW_zero]⟩

/-- `U` normalizes the phase Paulis: `U σ U†` is a phase Pauli for every three-qubit Pauli. -/
def NormalizesPauli3 (U : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  ∀ a₁ a₂ a₃, IsPhasePauli3 (U * pauli3 a₁ a₂ a₃ * star U)

theorem NormalizesPauli3.conj {U : Matrix Qubit3 Qubit3 ℂ} (hU : NormalizesPauli3 U)
    {A : Matrix Qubit3 Qubit3 ℂ} (hA : IsPhasePauli3 A) : IsPhasePauli3 (U * A * star U) := by
  obtain ⟨c, a₁, a₂, a₃, rfl⟩ := hA
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact (hU a₁ a₂ a₃).smul c

theorem normalizesPauli3_one : NormalizesPauli3 1 := fun a₁ a₂ a₃ =>
  ⟨1, a₁, a₂, a₃, by simp⟩

theorem NormalizesPauli3.mul {U V : Matrix Qubit3 Qubit3 ℂ} (hU : NormalizesPauli3 U)
    (hV : NormalizesPauli3 V) : NormalizesPauli3 (U * V) := fun a₁ a₂ a₃ => by
  have := hU.conj (hV a₁ a₂ a₃)
  rw [star_mul]
  simpa only [Matrix.mul_assoc] using this

/-- **Normalizers from the six generators.** -/
theorem normalizesPauli3_of_gen {U : Matrix Qubit3 Qubit3 ℂ} (hU : U ∈ unitaryGroup Qubit3 ℂ)
    (h : ∀ p kind, IsPhasePauli3 (U * gen3 p kind * star U)) : NormalizesPauli3 U := by
  have hone : IsPhasePauli3 (U * 1 * star U) := by
    rw [Matrix.mul_one, (mem_unitaryGroup_iff).mp hU]
    exact isPhasePauli3_one
  have hx : ∀ (p : Fin 3) (kind x : Fin 2),
      IsPhasePauli3 (U * onParty p (pauliW (if kind = 0 then (x, 0) else (0, x))) * star U) := by
    intro p kind x
    obtain rfl | rfl : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    · have h0 : (if kind = 0 then ((0 : Fin 2), (0 : Fin 2)) else (0, 0)) = (0, 0) := by
        split_ifs <;> rfl
      rw [h0, pauliW_zero, onParty_one]
      exact hone
    · exact h p kind
  have hs : ∀ (p : Fin 3) (s : Fin 2 × Fin 2),
      IsPhasePauli3 (U * onParty p (pauliW s) * star U) := by
    intro p s
    have h0 := hx p 0 s.1
    have h1 := hx p 1 s.2
    simp only [ite_true, one_ne_zero, ite_false] at h0 h1
    rw [pauliW_split, onParty_mul, conj_mul_of_mem hU]
    exact h0.mul h1
  intro a₁ a₂ a₃
  rw [pauli3_eq, conj_mul_of_mem hU, conj_mul_of_mem hU]
  exact ((hs 0 a₁).mul (hs 1 a₂)).mul (hs 2 a₃)

/-- If `U G = (c σ) U` for a unitary `U`, then `U G U† = c σ`. -/
theorem isPhasePauli3_conj_of_mul_eq {U G : Matrix Qubit3 Qubit3 ℂ}
    (hU : U ∈ unitaryGroup Qubit3 ℂ) {c : ℂ} {a₁ a₂ a₃ : Fin 2 × Fin 2}
    (h : U * G = (c • pauli3 a₁ a₂ a₃) * U) : IsPhasePauli3 (U * G * star U) :=
  ⟨c, a₁, a₂, a₃, by rw [h, Matrix.mul_assoc, (mem_unitaryGroup_iff).mp hU, Matrix.mul_one]⟩

/-- `1 ⊗ σ_b ⊗ σ_c` is the product of the four generator distortions. -/
theorem bcPauli_split (b c : Fin 2 × Fin 2) :
    bcPauli b c = bcPauli (b.1, 0) (0, 0) * bcPauli (0, b.2) (0, 0) * bcPauli (0, 0) (c.1, 0) *
      bcPauli (0, 0) (0, c.2) := by
  simp only [bcPauli, ← mul_kronecker_mul, pauliW_zero, Matrix.mul_one, Matrix.one_mul]
  rw [← pauliW_split, ← pauliW_split]

/-- `𝓜_{bc}` is the product of the generator `𝓜`'s. -/
theorem calM_split {M : Matrix Qubit3 Qubit3 ℂ} (hM : M ∈ unitaryGroup Qubit3 ℂ)
    (b c : Fin 2 × Fin 2) :
    calM M b c = calM M (b.1, 0) (0, 0) * calM M (0, b.2) (0, 0) * calM M (0, 0) (c.1, 0) *
      calM M (0, 0) (0, c.2) := by
  have hs : star M ∈ unitaryGroup Qubit3 ℂ := Unitary.star_mem hM
  have e := fun A B => conj_mul_of_mem hs A B
  rw [star_star] at e
  simp only [calM]
  rw [bcPauli_split, e, e, e]

theorem calM_zero_zero {M : Matrix Qubit3 Qubit3 ℂ} (hM : M ∈ unitaryGroup Qubit3 ℂ) :
    calM M (0, 0) (0, 0) = 1 := by
  rw [calM, show bcPauli (0, 0) (0, 0) = 1 by simp [bcPauli, pauliW_zero],
    Matrix.mul_one, (mem_unitaryGroup_iff').mp hM]

/-- The four generator pairs `(b, c)` (Bob's `X`, `Z`, Cindy's `X`, `Z`). -/
def genPair3 : Fin 4 → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  ![((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]

/-- **Level two from Clifford generators**: if the four generator `𝓜`'s normalize the three-qubit
Pauli group, then `M` solves `eq:2ndlevel3qubit` (each `𝓜_{bc} σ 𝓜_{bc}†` is a phase Pauli). -/
theorem threePartyLevelTwo_of_normalizesPauli3 {M : Matrix Qubit3 Qubit3 ℂ}
    (hM : M ∈ unitaryGroup Qubit3 ℂ)
    (h : ∀ g : Fin 4, NormalizesPauli3 (calM M (genPair3 g).1 (genPair3 g).2)) :
    ThreePartyLevelTwo M := by
  refine ⟨hM, fun b c a₁ a₂ a₃ => ?_⟩
  have h00 : NormalizesPauli3 (calM M (0, 0) (0, 0)) := by
    rw [calM_zero_zero hM]; exact normalizesPauli3_one
  have h1 : NormalizesPauli3 (calM M (b.1, 0) (0, 0)) := by
    obtain h' | h' : b.1 = 0 ∨ b.1 = 1 := by omega
    · rw [h']; exact h00
    · rw [h']; exact h 0
  have h2 : NormalizesPauli3 (calM M (0, b.2) (0, 0)) := by
    obtain h' | h' : b.2 = 0 ∨ b.2 = 1 := by omega
    · rw [h']; exact h00
    · rw [h']; exact h 1
  have h3 : NormalizesPauli3 (calM M (0, 0) (c.1, 0)) := by
    obtain h' | h' : c.1 = 0 ∨ c.1 = 1 := by omega
    · rw [h']; exact h00
    · rw [h']; exact h 2
  have h4 : NormalizesPauli3 (calM M (0, 0) (0, c.2)) := by
    obtain h' | h' : c.2 = 0 ∨ c.2 = 1 := by omega
    · rw [h']; exact h00
    · rw [h']; exact h 3
  rw [calM_split hM b c]
  exact (((h1.mul h2).mul h3).mul h4 a₁ a₂ a₃).isRowMonomial

/-! ### The exact data -/

/-! `zk = √2 ζ₈^k ∈ ℤ[√2, i]` (`ζ₈ = e^{iπ/4}`, so `z1 = √2 ζ₈ = 1 + i`). -/

/-- `√2 ζ₈^0`. -/
def m98z0 : ZsqrtI 2 := ⟨0, 1, 0, 0⟩
/-- `√2 ζ₈^1`. -/
def m98z1 : ZsqrtI 2 := ⟨1, 0, 1, 0⟩
/-- `√2 ζ₈^2`. -/
def m98z2 : ZsqrtI 2 := ⟨0, 0, 0, 1⟩
/-- `√2 ζ₈^3`. -/
def m98z3 : ZsqrtI 2 := ⟨-1, 0, 1, 0⟩
/-- `√2 ζ₈^4`. -/
def m98z4 : ZsqrtI 2 := ⟨0, -1, 0, 0⟩
/-- `√2 ζ₈^5`. -/
def m98z5 : ZsqrtI 2 := ⟨-1, 0, -1, 0⟩
/-- `√2 ζ₈^6`. -/
def m98z6 : ZsqrtI 2 := ⟨0, 0, 0, -1⟩
/-- `√2 ζ₈^7`. -/
def m98z7 : ZsqrtI 2 := ⟨1, 0, -1, 0⟩

/-- `2√2 M_98` of the computational appendix (`knownM(:,:,98)` with the global and Alice phases
removed): the nonzero entries are `m98zk = √2 ζ₈^k`, on the printed zero pattern. -/
def m98SuppZ : Matrix Qubit3 Qubit3 (ZsqrtI 2) := matOfList3
  [[0, 0, 0, 0, m98z0, m98z0, m98z0, m98z0],
   [0, 0, 0, 0, m98z1, m98z5, m98z1, m98z5],
   [0, 0, 0, 0, m98z0, m98z0, m98z4, m98z4],
   [m98z1, m98z1, m98z1, m98z1, 0, 0, 0, 0],
   [0, 0, 0, 0, m98z0, m98z4, m98z4, m98z0],
   [m98z3, m98z7, m98z3, m98z7, 0, 0, 0, 0],
   [m98z4, m98z4, m98z0, m98z0, 0, 0, 0, 0],
   [m98z3, m98z7, m98z7, m98z3, 0, 0, 0, 0]]

/-- **The intended `M_98`** (columns are the basis vectors): `M98Supp = m98SuppZ / (2√2)`. -/
noncomputable def M98Supp : Matrix Qubit3 Qubit3 ℂ :=
  exactMat (ZsqrtI.embedding 2) (Real.sqrt 2 / 4) m98SuppZ

theorem sqrt_two_div_four_sq : Real.sqrt 2 / 4 * (Real.sqrt 2 / 4) * ((8 : ℕ) : ℝ) = 1 := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  push_cast
  nlinarith

theorem m98SuppZ_unitary :
    cTR (ZsqrtI.embedding 2).conj m98SuppZ * m98SuppZ = ((8 : ℕ) : ZsqrtI 2) • 1 := by
  decide +kernel

/-! Certificate entries: `m98p4 = 4`, `m98n4 = -4`, `m98p8 = 8`, `m98pr = 2√2`, `m98nr = -2√2`,
`m98pi = 2√2 i`, `m98ni = -2√2 i`. -/

/-- `4`. -/
def m98p4 : ZsqrtI 2 := ⟨4, 0, 0, 0⟩
/-- `-4`. -/
def m98n4 : ZsqrtI 2 := ⟨-4, 0, 0, 0⟩
/-- `8`. -/
def m98p8 : ZsqrtI 2 := ⟨8, 0, 0, 0⟩
/-- `2√2`. -/
def m98pr : ZsqrtI 2 := ⟨0, 2, 0, 0⟩
/-- `-2√2`. -/
def m98nr : ZsqrtI 2 := ⟨0, -2, 0, 0⟩
/-- `2√2 i`. -/
def m98pi : ZsqrtI 2 := ⟨0, 0, 0, 2⟩
/-- `-2√2 i`. -/
def m98ni : ZsqrtI 2 := ⟨0, 0, 0, -2⟩

/-- `N_R(b, c) = M_R† (1 ⊗ σ_b ⊗ σ_c) M_R` of `m98SuppZ` for the four generator pairs
(certificate data, checked in `m98SuppZ_calMR_gen`). -/
def m98GenCalMData : List (List (List (ZsqrtI 2))) :=
  [[[m98p4, m98n4, 0, 0, 0, 0, m98p4, m98n4],
     [m98n4, m98p4, 0, 0, 0, 0, m98p4, m98n4],
     [0, 0, m98n4, m98p4, m98p4, m98n4, 0, 0],
     [0, 0, m98p4, m98n4, m98p4, m98n4, 0, 0],
     [0, 0, m98p4, m98p4, m98p4, m98p4, 0, 0],
     [0, 0, m98n4, m98n4, m98p4, m98p4, 0, 0],
     [m98p4, m98p4, 0, 0, 0, 0, m98n4, m98n4],
     [m98n4, m98n4, 0, 0, 0, 0, m98n4, m98n4]],
    [[m98n4, m98n4, m98p4, m98n4, 0, 0, 0, 0],
     [m98n4, m98n4, m98n4, m98p4, 0, 0, 0, 0],
     [m98p4, m98n4, m98n4, m98n4, 0, 0, 0, 0],
     [m98n4, m98p4, m98n4, m98n4, 0, 0, 0, 0],
     [0, 0, 0, 0, m98p4, m98n4, m98p4, m98p4],
     [0, 0, 0, 0, m98n4, m98p4, m98p4, m98p4],
     [0, 0, 0, 0, m98p4, m98p4, m98p4, m98n4],
     [0, 0, 0, 0, m98p4, m98p4, m98n4, m98p4]],
    [[m98pr, m98pi, m98nr, m98ni, m98ni, m98pr, m98pi, m98nr],
     [m98ni, m98nr, m98pi, m98pr, m98pr, m98ni, m98nr, m98pi],
     [m98nr, m98ni, m98pr, m98pi, m98ni, m98pr, m98pi, m98nr],
     [m98pi, m98pr, m98ni, m98nr, m98pr, m98ni, m98nr, m98pi],
     [m98pi, m98pr, m98pi, m98pr, m98pr, m98ni, m98pr, m98ni],
     [m98pr, m98pi, m98pr, m98pi, m98pi, m98nr, m98pi, m98nr],
     [m98ni, m98nr, m98ni, m98nr, m98pr, m98ni, m98pr, m98ni],
     [m98nr, m98ni, m98nr, m98ni, m98pi, m98nr, m98pi, m98nr]],
    [[m98n4, m98p4, m98n4, m98n4, 0, 0, 0, 0],
     [m98p4, m98n4, m98n4, m98n4, 0, 0, 0, 0],
     [m98n4, m98n4, m98n4, m98p4, 0, 0, 0, 0],
     [m98n4, m98n4, m98p4, m98n4, 0, 0, 0, 0],
     [0, 0, 0, 0, m98p4, m98p4, m98n4, m98p4],
     [0, 0, 0, 0, m98p4, m98p4, m98p4, m98n4],
     [0, 0, 0, 0, m98n4, m98p4, m98p4, m98p4],
     [0, 0, 0, 0, m98p4, m98n4, m98p4, m98p4]]]

/-- The certificate matrix of the generator pair `g`. -/
def m98GenCalM (g : Fin 4) : Matrix Qubit3 Qubit3 (ZsqrtI 2) :=
  matOfList3 (m98GenCalMData.getD g.val [])

theorem m98SuppZ_calMR_gen_0 :
    calMR (ZsqrtI.embedding 2).conj m98SuppZ (genPair3 0).1 (genPair3 0).2 = m98GenCalM 0 := by
  decide +kernel

theorem m98SuppZ_calMR_gen_1 :
    calMR (ZsqrtI.embedding 2).conj m98SuppZ (genPair3 1).1 (genPair3 1).2 = m98GenCalM 1 := by
  decide +kernel

theorem m98SuppZ_calMR_gen_2 :
    calMR (ZsqrtI.embedding 2).conj m98SuppZ (genPair3 2).1 (genPair3 2).2 = m98GenCalM 2 := by
  decide +kernel

theorem m98SuppZ_calMR_gen_3 :
    calMR (ZsqrtI.embedding 2).conj m98SuppZ (genPair3 3).1 (genPair3 3).2 = m98GenCalM 3 := by
  decide +kernel

theorem m98SuppZ_calMR_gen : ∀ g : Fin 4,
    calMR (ZsqrtI.embedding 2).conj m98SuppZ (genPair3 g).1 (genPair3 g).2 = m98GenCalM g := by
  intro g
  fin_cases g
  exacts [m98SuppZ_calMR_gen_0, m98SuppZ_calMR_gen_1, m98SuppZ_calMR_gen_2, m98SuppZ_calMR_gen_3]

/-- `i^k` in `ℤ[√2, i]`. -/
def iPowR (k : ℕ) : ZsqrtI 2 :=
  [⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 0, -1, 0⟩].getD (k % 4) 0

/-- Clifford certificate: `N_g G = i^k (σ_{a₁} ⊗ σ_{a₂} ⊗ σ_{a₃}) N_g` for the generator `G` of
party `p` and `kind`, listed by `6 g + 2 p + kind` as `(k, a₁, a₂, a₃)`. -/
def m98CliffordCertData : List (ℕ × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
  [(0, (0, 1), (1, 1), (1, 1)), (2, (0, 0), (0, 0), (1, 0)), (0, (0, 1), (1, 0), (1, 0)),
    (2, (0, 1), (0, 1), (1, 0)), (2, (0, 1), (0, 0), (0, 0)), (2, (1, 1), (1, 1), (1, 0)),
    (2, (1, 0), (1, 0), (1, 0)), (0, (0, 1), (0, 0), (0, 0)), (0, (0, 0), (1, 0), (0, 0)),
    (0, (0, 1), (0, 1), (1, 0)), (0, (0, 0), (0, 0), (1, 0)), (2, (0, 1), (1, 0), (0, 1)),
    (3, (0, 0), (1, 1), (0, 1)), (2, (0, 0), (1, 0), (0, 0)), (2, (0, 1), (0, 0), (0, 0)),
    (2, (1, 1), (1, 0), (1, 1)), (0, (0, 1), (1, 0), (1, 0)), (1, (0, 0), (1, 0), (1, 1)),
    (2, (1, 0), (1, 0), (1, 0)), (0, (0, 1), (0, 0), (0, 0)), (0, (0, 0), (1, 0), (0, 0)),
    (2, (0, 1), (0, 1), (1, 0)), (0, (0, 0), (0, 0), (1, 0)), (0, (0, 1), (1, 0), (0, 1))]

/-- The certificate entry for `(g, p, kind)`. -/
def m98CliffordCert (g : Fin 4) (p : Fin 3) (kind : Fin 2) :
    ℕ × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  m98CliffordCertData.getD (6 * g.val + 2 * p.val + kind.val) (0, 0, 0, 0)

theorem m98GenCalM_clifford_0_0_0 : m98GenCalM 0 * gen3R 0 0 =
    (iPowR (m98CliffordCert 0 0 0).1 • pauli3R (m98CliffordCert 0 0 0).2.1
      (m98CliffordCert 0 0 0).2.2.1 (m98CliffordCert 0 0 0).2.2.2) * m98GenCalM 0 := by
  decide +kernel

theorem m98GenCalM_clifford_0_0_1 : m98GenCalM 0 * gen3R 0 1 =
    (iPowR (m98CliffordCert 0 0 1).1 • pauli3R (m98CliffordCert 0 0 1).2.1
      (m98CliffordCert 0 0 1).2.2.1 (m98CliffordCert 0 0 1).2.2.2) * m98GenCalM 0 := by
  decide +kernel

theorem m98GenCalM_clifford_0_1_0 : m98GenCalM 0 * gen3R 1 0 =
    (iPowR (m98CliffordCert 0 1 0).1 • pauli3R (m98CliffordCert 0 1 0).2.1
      (m98CliffordCert 0 1 0).2.2.1 (m98CliffordCert 0 1 0).2.2.2) * m98GenCalM 0 := by
  decide +kernel

theorem m98GenCalM_clifford_0_1_1 : m98GenCalM 0 * gen3R 1 1 =
    (iPowR (m98CliffordCert 0 1 1).1 • pauli3R (m98CliffordCert 0 1 1).2.1
      (m98CliffordCert 0 1 1).2.2.1 (m98CliffordCert 0 1 1).2.2.2) * m98GenCalM 0 := by
  decide +kernel

theorem m98GenCalM_clifford_0_2_0 : m98GenCalM 0 * gen3R 2 0 =
    (iPowR (m98CliffordCert 0 2 0).1 • pauli3R (m98CliffordCert 0 2 0).2.1
      (m98CliffordCert 0 2 0).2.2.1 (m98CliffordCert 0 2 0).2.2.2) * m98GenCalM 0 := by
  decide +kernel

theorem m98GenCalM_clifford_0_2_1 : m98GenCalM 0 * gen3R 2 1 =
    (iPowR (m98CliffordCert 0 2 1).1 • pauli3R (m98CliffordCert 0 2 1).2.1
      (m98CliffordCert 0 2 1).2.2.1 (m98CliffordCert 0 2 1).2.2.2) * m98GenCalM 0 := by
  decide +kernel

theorem m98GenCalM_clifford_1_0_0 : m98GenCalM 1 * gen3R 0 0 =
    (iPowR (m98CliffordCert 1 0 0).1 • pauli3R (m98CliffordCert 1 0 0).2.1
      (m98CliffordCert 1 0 0).2.2.1 (m98CliffordCert 1 0 0).2.2.2) * m98GenCalM 1 := by
  decide +kernel

theorem m98GenCalM_clifford_1_0_1 : m98GenCalM 1 * gen3R 0 1 =
    (iPowR (m98CliffordCert 1 0 1).1 • pauli3R (m98CliffordCert 1 0 1).2.1
      (m98CliffordCert 1 0 1).2.2.1 (m98CliffordCert 1 0 1).2.2.2) * m98GenCalM 1 := by
  decide +kernel

theorem m98GenCalM_clifford_1_1_0 : m98GenCalM 1 * gen3R 1 0 =
    (iPowR (m98CliffordCert 1 1 0).1 • pauli3R (m98CliffordCert 1 1 0).2.1
      (m98CliffordCert 1 1 0).2.2.1 (m98CliffordCert 1 1 0).2.2.2) * m98GenCalM 1 := by
  decide +kernel

theorem m98GenCalM_clifford_1_1_1 : m98GenCalM 1 * gen3R 1 1 =
    (iPowR (m98CliffordCert 1 1 1).1 • pauli3R (m98CliffordCert 1 1 1).2.1
      (m98CliffordCert 1 1 1).2.2.1 (m98CliffordCert 1 1 1).2.2.2) * m98GenCalM 1 := by
  decide +kernel

theorem m98GenCalM_clifford_1_2_0 : m98GenCalM 1 * gen3R 2 0 =
    (iPowR (m98CliffordCert 1 2 0).1 • pauli3R (m98CliffordCert 1 2 0).2.1
      (m98CliffordCert 1 2 0).2.2.1 (m98CliffordCert 1 2 0).2.2.2) * m98GenCalM 1 := by
  decide +kernel

theorem m98GenCalM_clifford_1_2_1 : m98GenCalM 1 * gen3R 2 1 =
    (iPowR (m98CliffordCert 1 2 1).1 • pauli3R (m98CliffordCert 1 2 1).2.1
      (m98CliffordCert 1 2 1).2.2.1 (m98CliffordCert 1 2 1).2.2.2) * m98GenCalM 1 := by
  decide +kernel

theorem m98GenCalM_clifford_2_0_0 : m98GenCalM 2 * gen3R 0 0 =
    (iPowR (m98CliffordCert 2 0 0).1 • pauli3R (m98CliffordCert 2 0 0).2.1
      (m98CliffordCert 2 0 0).2.2.1 (m98CliffordCert 2 0 0).2.2.2) * m98GenCalM 2 := by
  decide +kernel

theorem m98GenCalM_clifford_2_0_1 : m98GenCalM 2 * gen3R 0 1 =
    (iPowR (m98CliffordCert 2 0 1).1 • pauli3R (m98CliffordCert 2 0 1).2.1
      (m98CliffordCert 2 0 1).2.2.1 (m98CliffordCert 2 0 1).2.2.2) * m98GenCalM 2 := by
  decide +kernel

theorem m98GenCalM_clifford_2_1_0 : m98GenCalM 2 * gen3R 1 0 =
    (iPowR (m98CliffordCert 2 1 0).1 • pauli3R (m98CliffordCert 2 1 0).2.1
      (m98CliffordCert 2 1 0).2.2.1 (m98CliffordCert 2 1 0).2.2.2) * m98GenCalM 2 := by
  decide +kernel

theorem m98GenCalM_clifford_2_1_1 : m98GenCalM 2 * gen3R 1 1 =
    (iPowR (m98CliffordCert 2 1 1).1 • pauli3R (m98CliffordCert 2 1 1).2.1
      (m98CliffordCert 2 1 1).2.2.1 (m98CliffordCert 2 1 1).2.2.2) * m98GenCalM 2 := by
  decide +kernel

theorem m98GenCalM_clifford_2_2_0 : m98GenCalM 2 * gen3R 2 0 =
    (iPowR (m98CliffordCert 2 2 0).1 • pauli3R (m98CliffordCert 2 2 0).2.1
      (m98CliffordCert 2 2 0).2.2.1 (m98CliffordCert 2 2 0).2.2.2) * m98GenCalM 2 := by
  decide +kernel

theorem m98GenCalM_clifford_2_2_1 : m98GenCalM 2 * gen3R 2 1 =
    (iPowR (m98CliffordCert 2 2 1).1 • pauli3R (m98CliffordCert 2 2 1).2.1
      (m98CliffordCert 2 2 1).2.2.1 (m98CliffordCert 2 2 1).2.2.2) * m98GenCalM 2 := by
  decide +kernel

theorem m98GenCalM_clifford_3_0_0 : m98GenCalM 3 * gen3R 0 0 =
    (iPowR (m98CliffordCert 3 0 0).1 • pauli3R (m98CliffordCert 3 0 0).2.1
      (m98CliffordCert 3 0 0).2.2.1 (m98CliffordCert 3 0 0).2.2.2) * m98GenCalM 3 := by
  decide +kernel

theorem m98GenCalM_clifford_3_0_1 : m98GenCalM 3 * gen3R 0 1 =
    (iPowR (m98CliffordCert 3 0 1).1 • pauli3R (m98CliffordCert 3 0 1).2.1
      (m98CliffordCert 3 0 1).2.2.1 (m98CliffordCert 3 0 1).2.2.2) * m98GenCalM 3 := by
  decide +kernel

theorem m98GenCalM_clifford_3_1_0 : m98GenCalM 3 * gen3R 1 0 =
    (iPowR (m98CliffordCert 3 1 0).1 • pauli3R (m98CliffordCert 3 1 0).2.1
      (m98CliffordCert 3 1 0).2.2.1 (m98CliffordCert 3 1 0).2.2.2) * m98GenCalM 3 := by
  decide +kernel

theorem m98GenCalM_clifford_3_1_1 : m98GenCalM 3 * gen3R 1 1 =
    (iPowR (m98CliffordCert 3 1 1).1 • pauli3R (m98CliffordCert 3 1 1).2.1
      (m98CliffordCert 3 1 1).2.2.1 (m98CliffordCert 3 1 1).2.2.2) * m98GenCalM 3 := by
  decide +kernel

theorem m98GenCalM_clifford_3_2_0 : m98GenCalM 3 * gen3R 2 0 =
    (iPowR (m98CliffordCert 3 2 0).1 • pauli3R (m98CliffordCert 3 2 0).2.1
      (m98CliffordCert 3 2 0).2.2.1 (m98CliffordCert 3 2 0).2.2.2) * m98GenCalM 3 := by
  decide +kernel

theorem m98GenCalM_clifford_3_2_1 : m98GenCalM 3 * gen3R 2 1 =
    (iPowR (m98CliffordCert 3 2 1).1 • pauli3R (m98CliffordCert 3 2 1).2.1
      (m98CliffordCert 3 2 1).2.2.1 (m98CliffordCert 3 2 1).2.2.2) * m98GenCalM 3 := by
  decide +kernel

theorem m98GenCalM_clifford : ∀ g p kind, m98GenCalM g * gen3R p kind =
    (iPowR (m98CliffordCert g p kind).1 • pauli3R (m98CliffordCert g p kind).2.1
      (m98CliffordCert g p kind).2.2.1 (m98CliffordCert g p kind).2.2.2) * m98GenCalM g := by
  intro g p kind
  fin_cases g <;> fin_cases p <;> fin_cases kind
  exacts [m98GenCalM_clifford_0_0_0, m98GenCalM_clifford_0_0_1,
    m98GenCalM_clifford_0_1_0, m98GenCalM_clifford_0_1_1,
    m98GenCalM_clifford_0_2_0, m98GenCalM_clifford_0_2_1,
    m98GenCalM_clifford_1_0_0, m98GenCalM_clifford_1_0_1,
    m98GenCalM_clifford_1_1_0, m98GenCalM_clifford_1_1_1,
    m98GenCalM_clifford_1_2_0, m98GenCalM_clifford_1_2_1,
    m98GenCalM_clifford_2_0_0, m98GenCalM_clifford_2_0_1,
    m98GenCalM_clifford_2_1_0, m98GenCalM_clifford_2_1_1,
    m98GenCalM_clifford_2_2_0, m98GenCalM_clifford_2_2_1,
    m98GenCalM_clifford_3_0_0, m98GenCalM_clifford_3_0_1,
    m98GenCalM_clifford_3_1_0, m98GenCalM_clifford_3_1_1,
    m98GenCalM_clifford_3_2_0, m98GenCalM_clifford_3_2_1]

theorem m98SuppZ_mem : M98Supp ∈ unitaryGroup Qubit3 ℂ :=
  mem_unitary_exactMat _ sqrt_two_div_four_sq m98SuppZ_unitary

theorem map_smul_ringHom3 {R : Type} [CommRing R] (f : R →+* ℂ) (r : R)
    (A : Matrix Qubit3 Qubit3 R) : (r • A).map f = f r • A.map f := by
  ext i j
  simp

theorem calM_M98Supp_gen (g : Fin 4) :
    calM M98Supp (genPair3 g).1 (genPair3 g).2 =
      ((1 / 8 : ℝ) : ℂ) • (m98GenCalM g).map (ZsqrtI.embedding 2).toComplex := by
  rw [M98Supp, calM_exactMat, m98SuppZ_calMR_gen]
  congr 2
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

theorem normalizesPauli3_calM_M98Supp (g : Fin 4) :
    NormalizesPauli3 (calM M98Supp (genPair3 g).1 (genPair3 g).2) := by
  refine normalizesPauli3_of_gen (calM_mem m98SuppZ_mem _ _) fun p kind => ?_
  have key := congrArg (fun A => A.map (ZsqrtI.embedding 2).toComplex)
    (m98GenCalM_clifford g p kind)
  generalize m98CliffordCert g p kind = w at key
  have hp : (pauli3R w.2.1 w.2.2.1 w.2.2.2).map (ZsqrtI.embedding 2).toComplex =
      pauli3 w.2.1 w.2.2.1 w.2.2.2 := by
    simp [pauli3, pauli3R, kronecker_map, pauliWR_map]
  simp only [Matrix.map_mul, gen3R_map, map_smul_ringHom3, hp] at key
  refine isPhasePauli3_conj_of_mul_eq (calM_mem m98SuppZ_mem _ _)
    (c := (ZsqrtI.embedding 2).toComplex (iPowR w.1)) (a₁ := w.2.1) (a₂ := w.2.2.1)
    (a₃ := w.2.2.2) ?_
  rw [calM_M98Supp_gen, Matrix.smul_mul, key, Matrix.mul_smul]

/-- **The intended `M_98` solves `eq:2ndlevel3qubit`**; in fact every `𝓜_{bc}` normalizes the
three-qubit Pauli group (certificate on the four generator pairs). -/
theorem app3qubit_m98Supp_levelTwo : ThreePartyLevelTwo M98Supp :=
  threePartyLevelTwo_of_normalizesPauli3 m98SuppZ_mem normalizesPauli3_calM_M98Supp

theorem m98SuppZ_calMR_entries :
    calMR (ZsqrtI.embedding 2).conj m98SuppZ (0, 0) (0, 1) ((0, 0), 0) ((0, 0), 0) =
        ⟨-4, 0, 0, 0⟩ ∧
      calMR (ZsqrtI.embedding 2).conj m98SuppZ (0, 0) (0, 1) ((0, 0), 0) ((0, 0), 1) =
        ⟨4, 0, 0, 0⟩ := by
  have e : calMR (ZsqrtI.embedding 2).conj m98SuppZ (0, 0) (0, 1) = m98GenCalM 3 :=
    m98SuppZ_calMR_gen 3
  rw [e]
  decide +kernel

/-- The intended `M_98` is not at the first level `eq:3party` (`𝓜_{1,Z}` is not monomial). -/
theorem app3qubit_m98Supp_not_levelOne : ¬ ThreePartyLevelOne M98Supp := by
  intro h
  have := h.2 (0, 0) (0, 1)
  rw [M98Supp, calM_exactMat] at this
  refine not_isRowMonomial_smul_map (ZsqrtI.embedding 2).toComplex ?_ ((0, 0), 0) ((0, 0), 0)
    ((0, 0), 1) (by decide) ?_ ?_ this
  · have : 0 < Real.sqrt 2 / 4 * (Real.sqrt 2 / 4) := by positivity
    exact_mod_cast this.ne'
  · rw [m98SuppZ_calMR_entries.1]; simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply]
  · rw [m98SuppZ_calMR_entries.2]; simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply]

/-! ### Relation to the printed matrix -/

/-- `S = diag(1, i)`. -/
noncomputable def sGate : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, Complex.I]

/-- `T = diag(1, e^{iπ/4})`, `e^{iπ/4} = (1 + i)/√2`. -/
noncomputable def tGate : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, (1 + Complex.I) / (Real.sqrt 2 : ℂ)]

/-- `S` over `ℤ[√2, i]`. -/
def sGateR : Matrix (Fin 2) (Fin 2) (ZsqrtI 2) := diagonal ![1, ⟨0, 0, 1, 0⟩]

/-- `√2 T` over `ℤ[√2, i]`. -/
def sqrtTwoTGateR : Matrix (Fin 2) (Fin 2) (ZsqrtI 2) := diagonal ![⟨0, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩]

theorem m98SuppZ_eq_local_mul :
    m98SuppZ = onParty 0 sGateR * onParty 2 sqrtTwoTGateR * m98Z := by
  decide +kernel

theorem sGateR_map : sGateR.map (ZsqrtI.embedding 2).toComplex = sGate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sGateR, sGate, ZsqrtI.embedding, ZsqrtI.toComplex_apply]

theorem sqrtTwoTGateR_map :
    sqrtTwoTGateR.map (ZsqrtI.embedding 2).toComplex = (Real.sqrt 2 : ℂ) • tGate := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sqrtTwoTGateR, tGate, ZsqrtI.embedding, ZsqrtI.toComplex_apply, ZsqrtI.sqrtC]
  field_simp

theorem onParty_smul (p : Fin 3) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onParty p (c • A) = c • onParty p A := by
  fin_cases p <;> simp [onParty, smul_kronecker, kronecker_smul]

/-- **Erratum located: the printed `M_98` misses a `T` phase on Cindy's qubit.**
`M_98^{intended} = (S ⊗ 1 ⊗ T) M_98^{printed}`. -/
theorem app3qubit_m98Supp_eq_local_mul : M98Supp = onParty 0 sGate * onParty 2 tGate * M98 := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [M98Supp, M98, exactMat, exactMat, m98SuppZ_eq_local_mul, Matrix.map_mul, Matrix.map_mul,
    onParty_map, onParty_map, sGateR_map, sqrtTwoTGateR_map, onParty_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (1 / 4 : ℂ) * hs

theorem sGate_mem : sGate ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', sGate, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem tGate_mem : tGate ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', tGate, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  fin_cases i
  · simp
  · simp only [Pi.star_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      star_div₀, Complex.star_def, map_add, map_one, Complex.conj_I,
      Complex.conj_ofReal]
    field_simp
    linear_combination (-1 : ℂ) * hs + (1 : ℂ) * Complex.I_sq * 0 - Complex.I_sq

/-- **The printed `M_98` is locally equivalent to a second-level solution**:
`M_98^{printed} = (S† ⊗ 1 ⊗ T†) M98Supp`. -/
theorem app3qubit_m98_localEquiv :
    M98 = onParty 0 (star sGate) * onParty 2 (star tGate) * M98Supp ∧
      ThreePartyLevelTwo M98Supp := by
  refine ⟨?_, app3qubit_m98Supp_levelTwo⟩
  have hS : star sGate * sGate = 1 := (mem_unitaryGroup_iff').mp sGate_mem
  have hT : star tGate * tGate = 1 := (mem_unitaryGroup_iff').mp tGate_mem
  have hL : onParty 0 (star sGate) * onParty 2 (star tGate) * (onParty 0 sGate * onParty 2 tGate) =
      1 := by
    simp only [onParty, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hS, hT,
      one_kronecker_one]
  rw [app3qubit_m98Supp_eq_local_mul, ← Matrix.mul_assoc (onParty 0 (star sGate) *
    onParty 2 (star tGate)) (onParty 0 sGate * onParty 2 tGate) M98, hL, Matrix.one_mul]

/-! ### Iso-entanglement -/

/-- The local operator `X^x Z^z S^k` over `ℤ[√2, i]`. -/
def localOpR (s : Fin 2 × Fin 2) (k : ℕ) : Matrix (Fin 2) (Fin 2) (ZsqrtI 2) :=
  pauliWR s * sGateR ^ k

/-- The three-qubit local operator with the parameters of each party. -/
def localOp3R (w : ((Fin 2 × Fin 2) × ℕ) × ((Fin 2 × Fin 2) × ℕ) × ((Fin 2 × Fin 2) × ℕ)) :
    Matrix Qubit3 Qubit3 (ZsqrtI 2) :=
  (localOpR w.1.1 w.1.2 ⊗ₖ localOpR w.2.1.1 w.2.1.2) ⊗ₖ localOpR w.2.2.1 w.2.2.2

/-- Witnesses: the local operator taking the first basis vector to the `j`-th. -/
def m98IsoWitness (j : Qubit3) :
    ((Fin 2 × Fin 2) × ℕ) × ((Fin 2 × Fin 2) × ℕ) × ((Fin 2 × Fin 2) × ℕ) :=
  [(((0, 0), 0), ((0, 0), 0), ((0, 0), 0)), (((0, 1), 0), ((0, 0), 0), ((0, 1), 0)),
    (((0, 1), 0), ((0, 1), 0), ((0, 0), 0)), (((0, 0), 0), ((0, 1), 0), ((0, 1), 0)),
    (((1, 0), 3), ((1, 0), 0), ((1, 0), 0)), (((1, 0), 1), ((1, 0), 0), ((1, 1), 0)),
    (((1, 0), 1), ((1, 1), 0), ((1, 0), 0)), (((1, 0), 3), ((1, 1), 0), ((1, 1), 0))].getD
    (qubit3Idx j) (((0, 0), 0), ((0, 0), 0), ((0, 0), 0))

/-- The phases `√2 e_j`: `√2`, `-√2` or `1 - i` (`e = ζ₈^{-1}`). -/
def m98IsoPhase (j : Qubit3) : ZsqrtI 2 :=
  [⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩,
    ⟨1, 0, -1, 0⟩, ⟨1, 0, -1, 0⟩].getD (qubit3Idx j) 0

theorem m98SuppZ_iso : ∀ j i : Qubit3,
    (⟨0, 1, 0, 0⟩ : ZsqrtI 2) * m98SuppZ i j =
      m98IsoPhase j * (localOp3R (m98IsoWitness j) * m98SuppZ) i ((0, 0), 0) := by
  decide +kernel

theorem m98IsoPhase_cases (j : Qubit3) :
    m98IsoPhase j = ⟨0, 1, 0, 0⟩ ∨ m98IsoPhase j = ⟨0, -1, 0, 0⟩ ∨
      m98IsoPhase j = ⟨1, 0, -1, 0⟩ := by
  revert j; decide +kernel

theorem localOpR_map (s : Fin 2 × Fin 2) (k : ℕ) :
    (localOpR s k).map (ZsqrtI.embedding 2).toComplex = pauliW s * sGate ^ k := by
  rw [localOpR, Matrix.map_mul, pauliWR_map, Matrix.map_pow, sGateR_map]

theorem localOpR_map_mem (s : Fin 2 × Fin 2) (k : ℕ) :
    (localOpR s k).map (ZsqrtI.embedding 2).toComplex ∈ unitaryGroup (Fin 2) ℂ := by
  rw [localOpR_map]
  exact Submonoid.mul_mem _ (pauliBasis.mem s) (Submonoid.pow_mem _ sGate_mem k)

/-- **[PPDG, `app:3qubit`]: the intended `M_98` is iso-entangled.** Every basis vector is, up to
a phase, the image of the first one under a product of single-qubit unitaries (each of the
form `X^x Z^z S^k`). -/
theorem app3qubit_m98Supp_isoEntangled (j : Qubit3) :
    ∃ LA LB LC : Matrix (Fin 2) (Fin 2) ℂ, LA ∈ unitaryGroup (Fin 2) ℂ ∧
      LB ∈ unitaryGroup (Fin 2) ℂ ∧ LC ∈ unitaryGroup (Fin 2) ℂ ∧ ∃ e : ℂ, ‖e‖ = 1 ∧
        ∀ i, M98Supp i j = e * (((LA ⊗ₖ LB) ⊗ₖ LC) * M98Supp) i ((0, 0), 0) := by
  set f := (ZsqrtI.embedding 2).toComplex
  set w := m98IsoWitness j
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have hf2 : f ⟨0, 1, 0, 0⟩ = (Real.sqrt 2 : ℂ) := by
    simp [f, ZsqrtI.embedding, ZsqrtI.toComplex_apply, ZsqrtI.sqrtC]
  refine ⟨(localOpR w.1.1 w.1.2).map f, (localOpR w.2.1.1 w.2.1.2).map f,
    (localOpR w.2.2.1 w.2.2.2).map f, localOpR_map_mem _ _, localOpR_map_mem _ _,
    localOpR_map_mem _ _, f (m98IsoPhase j) / (Real.sqrt 2 : ℂ), ?_, fun i => ?_⟩
  · have hn : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [norm_div, hn]
    rcases m98IsoPhase_cases j with h | h | h <;> rw [h]
    · rw [hf2, hn, div_self hpos]
    · have : f ⟨0, -1, 0, 0⟩ = -(Real.sqrt 2 : ℂ) := by
        simp [f, ZsqrtI.embedding, ZsqrtI.toComplex_apply, ZsqrtI.sqrtC]
      rw [this, norm_neg, hn, div_self hpos]
    · have : f ⟨1, 0, -1, 0⟩ = 1 - Complex.I := by
        simp [f, ZsqrtI.embedding, ZsqrtI.toComplex_apply, sub_eq_add_neg]
      have h1 : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [this, h1, div_self hpos]
  · have key := congrArg f (m98SuppZ_iso j i)
    rw [map_mul, map_mul, hf2] at key
    have hmap : ((localOpR w.1.1 w.1.2).map f ⊗ₖ (localOpR w.2.1.1 w.2.1.2).map f ⊗ₖ
        (localOpR w.2.2.1 w.2.2.2).map f) = (localOp3R w).map f := by
      rw [localOp3R, kronecker_map, kronecker_map]
    have e1 : M98Supp i j = ((Real.sqrt 2 / 4 : ℝ) : ℂ) * f (m98SuppZ i j) := by
      rw [M98Supp, exactMat, Matrix.smul_apply, map_apply, smul_eq_mul]
    have e2 : ((localOp3R w).map f * M98Supp) i ((0, 0), 0) =
        ((Real.sqrt 2 / 4 : ℝ) : ℂ) * f ((localOp3R w * m98SuppZ) i ((0, 0), 0)) := by
      rw [M98Supp, exactMat, Matrix.mul_smul, Matrix.smul_apply, ← Matrix.map_mul, map_apply,
        smul_eq_mul]
    rw [hmap, e1, e2, div_mul_eq_mul_div, eq_div_iff hs2]
    linear_combination ((Real.sqrt 2 / 4 : ℝ) : ℂ) * key

/-! ### Bloch vectors -/

theorem m98SuppZ_bloch_alice : ∀ j : Qubit3,
    (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 0) j j = 0 ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (0, 1) j j = ⟨-4, 0, 0, 0⟩ ∧
      (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 1) j j = ⟨0, 0, 4, 0⟩ ∨
        blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 1) j j = ⟨0, 0, -4, 0⟩)) ∨
    (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 1) j j = 0 ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (0, 1) j j = ⟨4, 0, 0, 0⟩ ∧
      (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 0) j j = ⟨4, 0, 0, 0⟩ ∨
        blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 0) j j = ⟨-4, 0, 0, 0⟩)) := by
  decide +kernel

theorem m98SuppZ_bloch_bob : ∀ j : Qubit3,
    (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 1 (1, 0) j j = ⟨4, 0, 0, 0⟩ ∨
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 1 (1, 0) j j = ⟨-4, 0, 0, 0⟩) ∧
    blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 1 (1, 1) j j = 0 ∧
    (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 1 (0, 1) j j = ⟨4, 0, 0, 0⟩ ∨
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 1 (0, 1) j j = ⟨-4, 0, 0, 0⟩) := by
  decide +kernel

theorem m98SuppZ_bloch_cindy : ∀ j : Qubit3,
    (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (0, 1) j j = ⟨-4, 0, 0, 0⟩ ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 1) j j =
        ⟨0, 0, 1, 0⟩ * blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j ∧
      (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j = ⟨0, 2, 0, 0⟩ ∨
        blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j = ⟨0, -2, 0, 0⟩)) ∨
    (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (0, 1) j j = ⟨4, 0, 0, 0⟩ ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 1) j j =
        ⟨0, 0, -1, 0⟩ * blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j ∧
      (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j = ⟨0, 2, 0, 0⟩ ∨
        blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j = ⟨0, -2, 0, 0⟩)) := by
  decide +kernel

theorem m98SuppZ_bloch_alice_vertices : ∀ e : Bool,
    (∃ j : Qubit3, blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (0, 1) j j = ⟨-4, 0, 0, 0⟩ ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 1) j j =
        (if e then ⟨0, 0, 4, 0⟩ else ⟨0, 0, -4, 0⟩)) ∧
    (∃ j : Qubit3, blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (0, 1) j j = ⟨4, 0, 0, 0⟩ ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 0 (1, 0) j j =
        (if e then ⟨4, 0, 0, 0⟩ else ⟨-4, 0, 0, 0⟩)) := by
  decide +kernel

theorem m98SuppZ_bloch_cindy_vertices : ∀ e : Bool,
    (∃ j : Qubit3, blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (0, 1) j j = ⟨-4, 0, 0, 0⟩ ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j =
        (if e then ⟨0, 2, 0, 0⟩ else ⟨0, -2, 0, 0⟩)) ∧
    (∃ j : Qubit3, blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (0, 1) j j = ⟨4, 0, 0, 0⟩ ∧
      blochMatR (ZsqrtI.embedding 2).conj m98SuppZ 2 (1, 0) j j =
        (if e then ⟨0, 2, 0, 0⟩ else ⟨0, -2, 0, 0⟩)) := by
  decide +kernel

theorem blochEntry_M98Supp (p : Fin 3) (s : Fin 2 × Fin 2) (j : Qubit3) :
    blochEntry M98Supp p s j = (1 / 8 : ℂ) *
      (ZsqrtI.embedding 2).toComplex (blochMatR (ZsqrtI.embedding 2).conj m98SuppZ p s j j) := by
  rw [M98Supp, blochEntry_exactMat]
  congr 1
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have : Real.sqrt 2 / 4 * (Real.sqrt 2 / 4) = 1 / 8 := by nlinarith
  rw [this]
  push_cast
  ring

theorem toComplex_zsqrtI_two (a b c d : ℤ) :
    (ZsqrtI.embedding 2).toComplex ⟨a, b, c, d⟩ =
      a + b * (Real.sqrt 2 : ℂ) + (c + d * (Real.sqrt 2 : ℂ)) * Complex.I := by
  simp [ZsqrtI.embedding, ZsqrtI.toComplex_apply, ZsqrtI.sqrtC]

/-- **[PPDG, `app:3qubit`], Alice**: the Bloch vectors `(x, y, z)` of the intended `M_98` are
`(0, ±1/2, -1/2)` or `(±1/2, 0, 1/2)` (`blochEntry … (1, 1) = ⟨XZ⟩ = -i y`). -/
theorem app3qubit_m98Supp_bloch_alice (j : Qubit3) :
    (blochEntry M98Supp 0 (1, 0) j = 0 ∧ blochEntry M98Supp 0 (0, 1) j = -1 / 2 ∧
      (blochEntry M98Supp 0 (1, 1) j = Complex.I / 2 ∨
        blochEntry M98Supp 0 (1, 1) j = -Complex.I / 2)) ∨
    (blochEntry M98Supp 0 (1, 1) j = 0 ∧ blochEntry M98Supp 0 (0, 1) j = 1 / 2 ∧
      (blochEntry M98Supp 0 (1, 0) j = 1 / 2 ∨ blochEntry M98Supp 0 (1, 0) j = -1 / 2)) := by
  simp only [blochEntry_M98Supp]
  rcases m98SuppZ_bloch_alice j with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;>
    simp only [h1, h2, h3, toComplex_zsqrtI_two, map_zero] <;> push_cast <;> ring_nf <;> simp

/-- **[PPDG, `app:3qubit`], Alice**: all four vertices occur. -/
theorem app3qubit_m98Supp_bloch_alice_vertices (e : Bool) :
    (∃ j, blochEntry M98Supp 0 (0, 1) j = -1 / 2 ∧
      blochEntry M98Supp 0 (1, 1) j = (if e then Complex.I / 2 else -Complex.I / 2)) ∧
    (∃ j, blochEntry M98Supp 0 (0, 1) j = 1 / 2 ∧
      blochEntry M98Supp 0 (1, 0) j = (if e then 1 / 2 else -1 / 2)) := by
  obtain ⟨⟨j, h1, h2⟩, ⟨j', h1', h2'⟩⟩ := m98SuppZ_bloch_alice_vertices e
  refine ⟨⟨j, ?_, ?_⟩, ⟨j', ?_, ?_⟩⟩ <;>
    simp only [blochEntry_M98Supp, h1, h2, h1', h2'] <;> cases e <;>
    simp only [toComplex_zsqrtI_two, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;>
    ring

/-- **Erratum ([PPDG, `app:3qubit`]), Bob**: also for the intended `M_98` the second party's
Bloch vectors are `(±1/2, 0, ±1/2)`, coplanar vertices of a square, not of a tetrahedron. -/
theorem app3qubit_m98Supp_bloch_bob (j : Qubit3) :
    (blochEntry M98Supp 1 (1, 0) j = 1 / 2 ∨ blochEntry M98Supp 1 (1, 0) j = -1 / 2) ∧
      blochEntry M98Supp 1 (1, 1) j = 0 ∧
      (blochEntry M98Supp 1 (0, 1) j = 1 / 2 ∨ blochEntry M98Supp 1 (0, 1) j = -1 / 2) := by
  simp only [blochEntry_M98Supp]
  obtain ⟨h1 | h1, h2, h3 | h3⟩ := m98SuppZ_bloch_bob j <;>
    simp only [h1, h2, h3, toComplex_zsqrtI_two, map_zero] <;> push_cast <;> ring_nf <;> simp

/-- **[PPDG, `app:3qubit`], Cindy**: the Bloch vectors are `(±√2/4, ∓√2/4, -1/2)` or
`(±√2/4, ±√2/4, 1/2)` (`⟨XZ⟩ = -i y`, so `y = -x` gives `⟨XZ⟩ = i x`). -/
theorem app3qubit_m98Supp_bloch_cindy (j : Qubit3) :
    (blochEntry M98Supp 2 (0, 1) j = -1 / 2 ∧
      blochEntry M98Supp 2 (1, 1) j = Complex.I * blochEntry M98Supp 2 (1, 0) j ∧
      (blochEntry M98Supp 2 (1, 0) j = (Real.sqrt 2 : ℂ) / 4 ∨
        blochEntry M98Supp 2 (1, 0) j = -(Real.sqrt 2 : ℂ) / 4)) ∨
    (blochEntry M98Supp 2 (0, 1) j = 1 / 2 ∧
      blochEntry M98Supp 2 (1, 1) j = -Complex.I * blochEntry M98Supp 2 (1, 0) j ∧
      (blochEntry M98Supp 2 (1, 0) j = (Real.sqrt 2 : ℂ) / 4 ∨
        blochEntry M98Supp 2 (1, 0) j = -(Real.sqrt 2 : ℂ) / 4)) := by
  simp only [blochEntry_M98Supp]
  rcases m98SuppZ_bloch_cindy j with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;>
    simp only [h1, h2, h3, map_mul, toComplex_zsqrtI_two] <;> push_cast <;> ring_nf <;> simp

/-- **[PPDG, `app:3qubit`], Cindy**: all four vertices occur. -/
theorem app3qubit_m98Supp_bloch_cindy_vertices (e : Bool) :
    (∃ j, blochEntry M98Supp 2 (0, 1) j = -1 / 2 ∧
      blochEntry M98Supp 2 (1, 0) j =
        (if e then (Real.sqrt 2 : ℂ) / 4 else -(Real.sqrt 2 : ℂ) / 4)) ∧
    (∃ j, blochEntry M98Supp 2 (0, 1) j = 1 / 2 ∧
      blochEntry M98Supp 2 (1, 0) j =
        (if e then (Real.sqrt 2 : ℂ) / 4 else -(Real.sqrt 2 : ℂ) / 4)) := by
  obtain ⟨⟨j, h1, h2⟩, ⟨j', h1', h2'⟩⟩ := m98SuppZ_bloch_cindy_vertices e
  refine ⟨⟨j, ?_, ?_⟩, ⟨j', ?_, ?_⟩⟩ <;>
    simp only [blochEntry_M98Supp, h1, h2, h1', h2'] <;> cases e <;>
    simp only [toComplex_zsqrtI_two, Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;>
    ring

end NLQC.Papers.PauwelsLocalization
