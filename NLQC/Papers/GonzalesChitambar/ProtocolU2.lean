module

public import NLQC.Papers.GonzalesChitambar.U2StepFour
public import NLQC.Core.Protocols.QubitBases
public import NLQC.Core.Protocols.ISwap

@[expose] public section

/-!
# Gonzales–Chitambar, protocol U2 and Corollary 1
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix Complex NLQC NLQC.Core
open scoped Kronecker

/-! ### Step 1: CNOT by [GC, Theorem 2], then Alice's Hadamard -/

/-- Alice: GC's `A_x` for `P = |1⟩⟨1|` (`(I-P) ⊗ ⟨x| + P ⊗ ⟨x+1|`), then `H`. -/
noncomputable def gcCnotKrausA (x : Fin 2) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun α' p => hadamardGate α' p.1 * (if p.2 = p.1 + x then 1 else 0)

/-- Bob: GC's `B_y = (I ⊗ ⟨0| + (-1)^y X ⊗ ⟨1|)/√2`. -/
noncomputable def gcCnotKrausB (y : Fin 2) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun β' q => invSqrtTwo * (if q.2 = 1 ∧ y = 1 then -1 else 1) *
    (if β' = q.1 + q.2 then 1 else 0)

theorem gcCnotKrausA_normalized : ∑ x, (gcCnotKrausA x)ᴴ * gcCnotKrausA x = 1 := by
  have hH := mem_unitaryGroup_iff'.mp hadamardGate_mem_unitaryGroup
  ext ⟨α, p⟩ ⟨α', p'⟩
  have hH' := congrFun (congrFun hH α) α'
  simp only [Matrix.mul_apply, star_apply, Fin.sum_univ_two, Matrix.one_apply] at hH'
  fin_cases α <;> fin_cases p <;> fin_cases α' <;> fin_cases p' <;>
    simp [gcCnotKrausA, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two] at hH' ⊢ <;>
    linear_combination hH'

theorem gcCnotKrausB_normalized : ∑ y, (gcCnotKrausB y)ᴴ * gcCnotKrausB y = 1 := by
  ext ⟨β, q⟩ ⟨β', q'⟩
  fin_cases β <;> fin_cases q <;> fin_cases β' <;> fin_cases q' <;>
    simp [gcCnotKrausB, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two, conj_invSqrtTwo,
      invSqrtTwo_sq] <;> norm_num

/-- **Step 1 of protocol U2** (one Bell pair): GC's Theorem 2 measurement for CNOT
without communication, then Alice's Hadamard. -/
noncomputable def gcStepOne : LabStage Unit Unit (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)
    (Fin 2) (Fin 2) where
  resource := maxEntangled (Fin 2)
  resource_unit := isUnitVector_maxEntangled'
  krausA _ x := gcCnotKrausA x
  krausB _ y := gcCnotKrausB y
  normalizedA _ := gcCnotKrausA_normalized
  normalizedB _ := gcCnotKrausB_normalized

/-- **[GC, Step 1]**: the branch `(x, y)` is `(σ_{(y,0)} ⊗ σ_{(x,0)}) (H ⊗ I) CNOT` up to a
scalar: Bob's outcome `y` leaves `X^y` on Alice's qubit, Alice's outcome `x` leaves `X^x`
on Bob's. -/
theorem gcStepOne_branch_eq (x y : Fin 2) :
    gcStepOne.branch () () x y =
      (invSqrtTwo * (invSqrtCard (Fin 2) : ℂ) * (if x = 1 ∧ y = 1 then -1 else 1)) •
        ((pauliW (y, 0) ⊗ₖ pauliW (x, 0)) *
          (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnot) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [LabStage.branch_apply]
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;>
    fin_cases b' <;>
    simp [gcStepOne, gcCnotKrausA, gcCnotKrausB, maxEntangled, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauliW, hadamardGate, cnot, Matrix.one_apply] <;>
    ring

theorem gcStepOne_branch (x y : Fin 2) :
    ∃ c : ℂ, gcStepOne.branch () () x y =
      c • ((pauliW (y, 0) ⊗ₖ pauliW (x, 0)) *
        (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnot) :=
  ⟨_, gcStepOne_branch_eq x y⟩

/-! ### Steps 2 and 3 with the idle qubit -/

/-- **Step 2** on both qubits: Alice's qubit is idle. -/
noncomputable def gcStepTwoFull {cA cB : Type} (γ : ℝ) (eIn : cA → Fin 2 × Fin 2) (M : ℕ) :=
  ((gcStepTwo (cB := cB) γ eIn M).idleA (Fin 2)).mapLab (Equiv.prodPUnit (Fin 2)).symm
    (Equiv.refl _) (Equiv.prodPUnit (Fin 2)).symm (Equiv.refl _)

theorem gcStepTwoFull_branch_of_ok {cA cB : Type} {γ : ℝ} {M : ℕ} (eIn : cA → Fin 2 × Fin 2)
    (c : cA) (d : cB)
    (h : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2)
    (h' : (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit)
    (hok : GCDyadic M γ ∨ ¬ gcFailTwo (gcStateTwoA eIn M c h.1.1)) :
    ∃ (k : ℂ) (ν : Fin 2), (gcStepTwoFull γ eIn M).branch c d h h' =
      k • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (pauliW (gcLastOutTwo h.1.2) * pauliW (0, ν) * gcRz γ * star (pauliW (eIn c)))) := by
  obtain ⟨k, ν, hk⟩ := gcStepTwo_branch_of_ok eIn c d h h' hok
  refine ⟨k, ν, ?_⟩
  rw [gcStepTwoFull, LabStage.branch_mapLab, LabStage.branch_idleA, hk]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [Matrix.one_apply]

theorem gcStepTwoFull_branch {cA cB : Type} {γ : ℝ} {M : ℕ} {p : ℤ}
    (hγ : (2 : ℝ) ^ (M + 1) * γ = 2 * Real.pi * p) (eIn : cA → Fin 2 × Fin 2) (c : cA) (d : cB)
    (h : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2)
    (h' : (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit) :
    ∃ (k : ℂ) (ν : Fin 2), (gcStepTwoFull γ eIn M).branch c d h h' =
      k • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (pauliW (gcLastOutTwo h.1.2) * pauliW (0, ν) * gcRz γ * star (pauliW (eIn c)))) :=
  gcStepTwoFull_branch_of_ok eIn c d h h' (Or.inl ⟨p, hγ⟩)

/-- **Step 3**: Step 2 with the roles exchanged, rotating Alice's qubit by `R_z(α)`;
`eInB` is Bob's knowledge of the Pauli error on Alice's qubit. -/
noncomputable def gcStepThree {cA cB : Type} (α : ℝ) (eInB : cB → Fin 2 × Fin 2) (M : ℕ) :=
  (gcStepTwoFull (cA := cB) (cB := cA) α eInB M).swap

theorem gcStepThree_branch_of_ok {cA cB : Type} {α : ℝ} {M : ℕ} (eInB : cB → Fin 2 × Fin 2)
    (c : cA) (d : cB) (h : (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit)
    (h' : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2)
    (hok : GCDyadic M α ∨ ¬ gcFailTwo (gcStateTwoA eInB M d h'.1.1)) :
    ∃ (k : ℂ) (μ : Fin 2), (gcStepThree α eInB M).branch c d h h' =
      k • ((pauliW (gcLastOutTwo h'.1.2) * pauliW (0, μ) * gcRz α * star (pauliW (eInB d))) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨k, μ, hk⟩ := gcStepTwoFull_branch_of_ok eInB d c h' h hok
  refine ⟨k, μ, ?_⟩
  rw [gcStepThree, LabStage.branch_swap, hk]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [mul_comm]

theorem gcStepThree_branch {cA cB : Type} {α : ℝ} {M : ℕ} {p : ℤ}
    (hα : (2 : ℝ) ^ (M + 1) * α = 2 * Real.pi * p) (eInB : cB → Fin 2 × Fin 2) (c : cA) (d : cB)
    (h : (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit)
    (h' : (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
      (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2) :
    ∃ (k : ℂ) (μ : Fin 2), (gcStepThree α eInB M).branch c d h h' =
      k • ((pauliW (gcLastOutTwo h'.1.2) * pauliW (0, μ) * gcRz α * star (pauliW (eInB d))) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
  gcStepThree_branch_of_ok eInB c d h h' (Or.inl ⟨p, hα⟩)

/-! ### Step 5: Alice applies `CNOT (H ⊗ I)` and teleports the second qubit -/

/-- `CNOT (H ⊗ I)`. -/
noncomputable def gcG5 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  cnot * (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem cnot_mem_unitaryGroup : cnot ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem gcG5_mem_unitaryGroup : gcG5 ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem cnot_mem_unitaryGroup (kronecker_mem_unitaryGroup hadamardGate_mem_unitaryGroup
    (one_mem _))

/-- Alice applies `CNOT (H ⊗ I)`; nothing else happens. -/
noncomputable def gcStepFiveLocal (cA cB : Type) :
    LabStage cA cB (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) Unit Unit Unit Unit Unit :=
  LabStage.noResource (fun _ _ => gcG5) (fun _ _ => (1 : Matrix Unit Unit ℂ))
    (fun _ => by
      rw [Fintype.sum_unique, ← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff'.mp gcG5_mem_unitaryGroup)
    (fun _ => by simp)

/-- Alice Bell-measures her second qubit with her half of one pair (teleportation*); she
keeps the first. -/
noncomputable def gcTeleSecondKraus (a : Fin 2 × Fin 2) :
    Matrix (Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  (pairKraus pauliBasis a).submatrix id (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))

theorem gcTeleSecondKraus_apply (a : Fin 2 × Fin 2) (d : Fin 2) (q : (Fin 2 × Fin 2) × Fin 2) :
    gcTeleSecondKraus a d q =
      if d = q.1.1 then pauliW a q.2 q.1.2 * (invSqrtCard (Fin 2) : ℂ) else 0 := rfl

theorem gcTeleSecondKraus_normalized :
    ∑ a, (gcTeleSecondKraus a)ᴴ * gcTeleSecondKraus a = 1 := by
  have h : ∀ a, (gcTeleSecondKraus a)ᴴ * gcTeleSecondKraus a =
      ((pairKraus (K := Fin 2) pauliBasis a)ᴴ * pairKraus pauliBasis a).submatrix
        (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)) (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)) := by
    intro a
    rw [gcTeleSecondKraus, conjTranspose_submatrix,
      ← submatrix_mul_equiv _ _ _ (Equiv.refl (Fin 2)) _]
    rfl
  simp only [h]
  rw [← submatrix_sum Finset.univ (fun a => (pairKraus (K := Fin 2) pauliBasis a)ᴴ *
    pairKraus pauliBasis a), pairKraus_normalized, submatrix_one_equiv]

/-- Bob's register becomes his half of the pair. -/
def gcReceiveKraus : Matrix (Fin 2) (Unit × Fin 2) ℂ := of fun k q => if k = q.2 then 1 else 0

theorem gcReceiveKraus_normalized : (gcReceiveKraus)ᴴ * gcReceiveKraus = 1 := by
  ext ⟨u, q⟩ ⟨u', q'⟩
  fin_cases q <;> fin_cases q' <;> simp [gcReceiveKraus, Matrix.mul_apply]

/-- Alice teleports* her second qubit to Bob (one Bell pair). -/
noncomputable def gcTeleSecond (cA cB : Type) :
    LabStage cA cB (Fin 2 × Fin 2) Unit (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2 × Fin 2) Unit where
  resource := maxEntangled (Fin 2)
  resource_unit := isUnitVector_maxEntangled'
  krausA _ a := gcTeleSecondKraus a
  krausB _ _ := gcReceiveKraus
  normalizedA _ := gcTeleSecondKraus_normalized
  normalizedB _ := by rw [Fintype.sum_unique]; exact gcReceiveKraus_normalized

theorem gcTeleSecond_branch (cA cB : Type) (c : cA) (d : cB) (a : Fin 2 × Fin 2) (y : Unit) :
    (gcTeleSecond cA cB).branch c d a y =
      ((invSqrtCard (Fin 2) : ℂ) ^ 2) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW a).submatrix id Prod.fst := by
  ext ⟨d', k⟩ ⟨⟨d₁, d₂⟩, u⟩
  rw [LabStage.branch_apply]
  simp only [gcTeleSecond, gcTeleSecondKraus_apply, gcReceiveKraus, maxEntangled, of_apply,
    Matrix.smul_apply, submatrix_apply, id, kronecker_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun p _ hp => Finset.sum_eq_zero fun q _ => by
    by_cases hq : k = q
    · subst hq; simp [hp]
    · simp [hq]) (by simp)]
  rw [Finset.sum_eq_single k (fun q _ hq => by simp [Ne.symm hq]) (by simp)]
  by_cases h1 : d' = d₁ <;> simp [h1]
  ring

/-- **Step 5 of protocol U2** (one Bell pair). -/
noncomputable def gcStepFive (cA cB : Type) :=
  (gcStepFiveLocal cA cB).andThen ((gcTeleSecond cA cB).comap Prod.fst Prod.fst)

theorem gcStepFive_mul_outForm {cA cB I : Type} [Fintype I] (c : cA) (d : cB)
    (x : Unit × (Fin 2 × Fin 2)) (y : Unit × Unit) (k : ℂ)
    (G : Matrix (Fin 2 × Fin 2) I ℂ) :
    (gcStepFive cA cB).branch c d x y * gcOutForm k G =
      ((invSqrtCard (Fin 2) : ℂ) ^ 2 * k) •
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW x.2) * gcG5 * G) := by
  rw [gcStepFive, LabStage.branch_andThen, LabStage.branch_comap, gcTeleSecond_branch,
    gcStepFiveLocal, LabStage.branch_noResource]
  ext p i
  simp only [Matrix.mul_apply, Matrix.smul_apply, submatrix_apply, id, Fintype.sum_prod_type,
    kronecker_apply, gcOutForm, of_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  simp only [Fintype.sum_unique, ite_true, mul_one]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Clifford conjugation of the Pauli frame -/

/-- `H X^a Z^b = (-1)^{ab} X^b Z^a H`. -/
theorem hadamardGate_mul_pauliW (s : Fin 2 × Fin 2) :
    hadamardGate * pauliW s =
      (if s.1 = 1 ∧ s.2 = 1 then (-1 : ℂ) else 1) • (pauliW (s.2, s.1) * hadamardGate) := by
  obtain ⟨a, b⟩ := s
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, pauliW, Matrix.mul_apply, Fin.sum_univ_two]

/-- `CNOT (X^{u₁}Z^{u₂} ⊗ X^{w₁}Z^{w₂}) = (X^{u₁}Z^{u₂+w₂} ⊗ X^{u₁+w₁}Z^{w₂}) CNOT`. -/
theorem pauliW_cnot_entry (a b c d i j k l : Fin 2) :
    pauliW (a, b) i k * pauliW (c, d) (i + j) l =
      pauliW (a, b + d) i k * pauliW (a + c, d) j (k + l) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;>
    fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [pauliW]

theorem fin2_self_add (i : Fin 2) : i + i = 0 := by fin_cases i <;> rfl

theorem cnot_mul_gcP2 (g : GCIdx2) :
    cnot * gcP2 g = gcP2 ((g.1.1, g.1.2 + g.2.2), (g.1.1 + g.2.1, g.2.2)) * cnot := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
  ext ⟨i, j⟩ ⟨k, l⟩
  have hl : (cnot * gcP2 ((a, b), (c, d))) (i, j) (k, l) = pauliW (a, b) i k *
      pauliW (c, d) (i + j) l := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, cnot, gcP2, kronecker_apply]
    rw [Finset.sum_eq_single i (fun m _ hm => Finset.sum_eq_zero fun n _ => by
      simp [Ne.symm hm]) (by simp)]
    rw [Finset.sum_eq_single (i + j) (fun n _ hn => by
      have hne : ¬ j = i + n := fun h => hn (by rw [h, ← add_assoc, fin2_self_add, zero_add])
      simp [hne]) (by simp)]
    have he : j = i + (i + j) := by rw [← add_assoc, fin2_self_add, zero_add]
    simp only [true_and, ← he, ite_true]
    ring
  have hr : (gcP2 ((a, b + d), (a + c, d)) * cnot) (i, j) (k, l) = pauliW (a, b + d) i k *
      pauliW (a + c, d) j (k + l) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, cnot, gcP2, kronecker_apply]
    rw [Finset.sum_eq_single k (fun m _ hm => Finset.sum_eq_zero fun n _ => by
      simp [hm]) (by simp)]
    rw [Finset.sum_eq_single (k + l) (fun n _ hn => by simp [hn]) (by simp)]
    simp
  rw [hl, hr, pauliW_cnot_entry]

/-- `CNOT (H ⊗ I)` maps the Pauli frame to itself. -/
theorem gcG5_mul_gcP2 (g : GCIdx2) :
    ∃ (c : ℂ) (g' : GCIdx2), gcG5 * gcP2 g = c • (gcP2 g' * gcG5) := by
  refine ⟨if g.1.1 = 1 ∧ g.1.2 = 1 then (-1 : ℂ) else 1,
    (((g.1.2, g.1.1).1, (g.1.2, g.1.1).2 + g.2.2), ((g.1.2, g.1.1).1 + g.2.1, g.2.2)), ?_⟩
  have h : (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gcP2 g =
      (if g.1.1 = 1 ∧ g.1.2 = 1 then (-1 : ℂ) else 1) •
        (gcP2 ((g.1.2, g.1.1), g.2) * (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
    rw [gcP2, ← mul_kronecker_mul, hadamardGate_mul_pauliW, Matrix.one_mul, smul_kronecker,
      gcP2, ← mul_kronecker_mul, Matrix.mul_one]
  rw [gcG5, Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, cnot_mul_gcP2,
    Matrix.mul_assoc]

/-! ### The whole protocol -/

/-- GC's `M(α, β, γ) = CNOT (H ⊗ I) T_z(β) (R_z(α) ⊗ R_z(γ)) (H ⊗ I) CNOT` (eq. (mdecomp)). -/
noncomputable def gcM (α β γ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gcG5 * gcTz β * (gcRz α ⊗ₖ gcRz γ) * (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnot

theorem gcM_mem_unitaryGroup (α β γ : ℝ) : gcM α β γ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  mul_mem (mul_mem (mul_mem (mul_mem gcG5_mem_unitaryGroup (gcTz_mem_unitaryGroup β))
    (kronecker_mem_unitaryGroup (gcRz_mem_unitaryGroup α) (gcRz_mem_unitaryGroup γ)))
    (kronecker_mem_unitaryGroup hadamardGate_mem_unitaryGroup (one_mem _))) cnot_mem_unitaryGroup

/-- Alice's outcomes in Step 2 (Bob's in Step 3). -/
abbrev GCOutTwoA (M : ℕ) :=
  (labIterType Unit (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × Fin 2)) M ×
    (((Fin 2 × Fin 2) × Fin 2) ⊕ (Fin 2 × (Fin 2 × Fin 2)))) × Fin 2

/-- Bob's outcomes in Step 2 (Alice's in Step 3). -/
abbrev GCOutTwoB (M : ℕ) := (labIterType Unit (Fin 2 × Fin 2) M × (Fin 2 × Fin 2)) × Unit

set_option synthInstance.maxSize 8192 in
/-- **Protocol U2** with `N = M + 1` rounds per rotation: Steps 1–5 as one stage before the
single exchange. -/
noncomputable def gcProtocolU2 (α β γ : ℝ) (M : ℕ) :=
  (((gcStepOne.andThen (gcStepTwoFull γ (fun p : Unit × Fin 2 => ((p.2, 0) : Fin 2 × Fin 2))
    M)).andThen (gcStepThree α
      (fun q : Unit × (Fin 2 × GCOutTwoB M) => ((q.2.1, 0) : Fin 2 × Fin 2)) M)).andThen
      (gcStepFour β (fun p : Unit × ((Fin 2 × GCOutTwoA M) × GCOutTwoB M) =>
        gcLastOutTwo p.2.1.2.1.2)
        (fun q : Unit × ((Fin 2 × GCOutTwoB M) × GCOutTwoA M) => gcLastOutTwo q.2.2.1.2)
        M)).andThen
    (gcStepFive _ _)

/-! ### All branches of U2 -/

theorem gcOutForm_mul {A I J : Type} [Fintype I] (k : ℂ) (G : Matrix A I ℂ) (Y : Matrix I J ℂ) :
    gcOutForm k G * Y = gcOutForm k (G * Y) := by
  ext p j
  simp [gcOutForm, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem star_pauliW_mul_self (s : Fin 2 × Fin 2) : star (pauliW s) * pauliW s = 1 :=
  mem_unitaryGroup_iff'.mp (pauliW_mem_unitaryGroup s)

theorem kron_mul_kron_assoc {m n o m' n' o' p : Type} [Fintype n] [Fintype n'] [Fintype o]
    [Fintype o'] (A : Matrix m n ℂ) (B : Matrix m' n' ℂ) (C : Matrix n o ℂ) (D : Matrix n' o' ℂ)
    (X : Matrix (o × o') p ℂ) : (A ⊗ₖ B) * ((C ⊗ₖ D) * X) = ((A * C) ⊗ₖ (B * D)) * X := by
  rw [← Matrix.mul_assoc, mul_kronecker_mul]

/-- The Pauli-frame algebra of Steps 1–5 [GC, Steps 1–5]: the product of the branch
operators is a local Pauli frame times `M(α, β, γ)`. -/
theorem gcU2_frame (α β γ : ℝ) (x₁ y₁ ν μ : Fin 2) (a₂ b₃ a₅ : Fin 2 × Fin 2) (g : GCIdx2) :
    ∃ (c : ℂ) (PA PB : Matrix (Fin 2) (Fin 2) ℂ), PA ∈ unitaryGroup (Fin 2) ℂ ∧
      PB ∈ unitaryGroup (Fin 2) ℂ ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW a₅) * gcG5 *
        ((gcP2 g * gcTz β * star (gcP2 (b₃, a₂))) *
          (((pauliW b₃ * pauliW (0, μ) * gcRz α * star (pauliW (y₁, 0))) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                (pauliW a₂ * pauliW (0, ν) * gcRz γ * star (pauliW (x₁, 0)))) *
              ((pauliW (y₁, 0) ⊗ₖ pauliW (x₁, 0)) *
                (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnot)))) =
        c • ((PA ⊗ₖ PB) * gcM α β γ) := by
  obtain ⟨c₁, h3⟩ := gcP2_mul_gcP2 g ((0, μ), (0, ν))
  obtain ⟨c₂, g', h4⟩ := gcG5_mul_gcP2 (g + ((0, μ), (0, ν)))
  refine ⟨c₁ * c₂, pauliW g'.1, pauliW a₅ * pauliW g'.2, pauliW_mem_unitaryGroup _,
    mul_mem (pauliW_mem_unitaryGroup _) (pauliW_mem_unitaryGroup _), ?_⟩
  have hA : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      star (gcP2 (b₃, a₂)) * ((pauliW b₃ * (pauliW (0, μ) * gcRz α)) ⊗ₖ
        (pauliW a₂ * (pauliW (0, ν) * gcRz γ)) * X) =
      gcP2 ((0, μ), (0, ν)) * ((gcRz α ⊗ₖ gcRz γ) * X) := by
    intro X
    rw [gcP2, star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, kron_mul_kron_assoc, gcP2, kron_mul_kron_assoc,
      ← Matrix.mul_assoc (star (pauliW b₃)), ← Matrix.mul_assoc (star (pauliW a₂)),
      star_pauliW_mul_self, star_pauliW_mul_self, Matrix.one_mul, Matrix.one_mul]
  have hZ : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      gcTz β * (gcP2 ((0, μ), (0, ν)) * X) = gcP2 ((0, μ), (0, ν)) * (gcTz β * X) := by
    intro X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gcP2_mul_gcTz,
      show gcSgn2 ((0, μ), (0, ν)) = 1 by simp [gcSgn2, sgnZ], one_mul]
  have h3' : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      gcP2 g * (gcP2 ((0, μ), (0, ν)) * X) = c₁ • (gcP2 (g + ((0, μ), (0, ν))) * X) := by
    intro X; rw [← Matrix.mul_assoc, h3, Matrix.smul_mul]
  have h4' : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      gcG5 * (gcP2 (g + ((0, μ), (0, ν))) * X) = c₂ • (gcP2 g' * (gcG5 * X)) := by
    intro X; rw [← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.mul_assoc]
  have h5 : ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliW a₅) * (gcP2 g' * X) =
        (pauliW g'.1 ⊗ₖ (pauliW a₅ * pauliW g'.2)) * X := by
    intro X; rw [gcP2, kron_mul_kron_assoc, Matrix.one_mul]
  have e3 : (pauliW b₃ * (pauliW (0, μ) * (gcRz α * star (pauliW (y₁, 0))))) *
      (1 * pauliW (y₁, 0)) = pauliW b₃ * (pauliW (0, μ) * gcRz α) := by
    simp only [Matrix.one_mul, Matrix.mul_assoc, star_pauliW_mul_self, Matrix.mul_one]
  have e2 : 1 * ((pauliW a₂ * (pauliW (0, ν) * (gcRz γ * star (pauliW (x₁, 0))))) *
      pauliW (x₁, 0)) = pauliW a₂ * (pauliW (0, ν) * gcRz γ) := by
    simp only [Matrix.one_mul, Matrix.mul_assoc, star_pauliW_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [kron_mul_kron_assoc 1 _ (pauliW (y₁, 0)) (pauliW (x₁, 0)), kron_mul_kron_assoc _ 1, e3,
    e2, hA, hZ, h3', Matrix.mul_smul, Matrix.mul_smul, h4', Matrix.mul_smul, smul_smul, h5]
  simp only [gcM, Matrix.mul_assoc]

/-- Failure of Step 2 of U2: Alice's record `h₂` after her Step-1 outcome `x₁`. -/
def gcU2FailTwo (M : ℕ) (x₁ : Fin 2) (h₂ : GCOutTwoA M) : Prop :=
  gcFailTwo (gcStateTwoA (fun p : Unit × Fin 2 => ((p.2, 0) : Fin 2 × Fin 2)) M ((), x₁) h₂.1.1)

/-- Failure of Step 3 of U2: Bob's record `h₃` after his records `y₁`, `y₂`. -/
def gcU2FailThree (M : ℕ) (y₁ : Fin 2) (y₂ : GCOutTwoB M) (h₃ : GCOutTwoA M) : Prop :=
  gcFailTwo (gcStateTwoA (fun q : Unit × (Fin 2 × GCOutTwoB M) => ((q.2.1, 0) : Fin 2 × Fin 2))
    M ((), (y₁, y₂)) h₃.1.1)

/-- Failure of Step 4 of U2: Alice's record `h₄` after her records `x₁`, `h₂`, `x₃`. -/
def gcU2FailFour (M : ℕ) (x₁ : Fin 2) (h₂ : GCOutTwoA M) (x₃ : GCOutTwoB M)
    (h₄ : labIterType (Fin 2 × Fin 2) ((GCIdx2 × (Fin 2 × Fin 2)) ⊕
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))) M × (Fin 2 × Fin 2)) : Prop :=
  gcFailFour (gcStateFourA (fun p : Unit × ((Fin 2 × GCOutTwoA M) × GCOutTwoB M) =>
    gcLastOutTwo p.2.1.2.1.2) M ((), ((x₁, h₂), x₃)) h₄.1)

set_option synthInstance.maxSize 8192 in
/-- **Every successful branch of protocol U2 is exact**, for all angles: if none of Steps 2–4
failed (for each step: or its angle is dyadic, `2^N θ ∈ 2πℤ`, `N = M + 1` rounds), the branch
is a local Pauli frame times `M(α, β, γ)`. Success is known after the exchange: Steps 2 and 4
are decided by Alice's records, Step 3 by Bob's. -/
theorem gcProtocolU2_branch_of_ok {α β γ : ℝ} {M : ℕ} (x y)
    (h2 : GCDyadic M γ ∨ ¬ gcU2FailTwo M x.1.1.1.1 x.1.1.1.2)
    (h3 : GCDyadic M α ∨ ¬ gcU2FailThree M y.1.1.1.1 y.1.1.1.2 y.1.1.2)
    (h4 : GCDyadic M β ∨ ¬ gcU2FailFour M x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2) :
    ∃ (c : ℂ) (PA PB : Matrix (Fin 2) (Fin 2) ℂ), PA ∈ unitaryGroup (Fin 2) ℂ ∧
      PB ∈ unitaryGroup (Fin 2) ℂ ∧
      (gcProtocolU2 α β γ M).branch () () x y = c • ((PA ⊗ₖ PB) * gcM α β γ) := by
  rw [gcProtocolU2]
  simp only [LabStage.branch_andThen]
  obtain ⟨c₁, hB1⟩ := gcStepOne_branch x.1.1.1.1 y.1.1.1.1
  obtain ⟨k₂, ν, hB2⟩ := gcStepTwoFull_branch_of_ok
    (fun p : Unit × Fin 2 => ((p.2, 0) : Fin 2 × Fin 2))
    ((), x.1.1.1.1) ((), y.1.1.1.1) x.1.1.1.2 y.1.1.1.2 h2
  obtain ⟨k₃, μ, hB3⟩ := gcStepThree_branch_of_ok
    (fun q : Unit × (Fin 2 × GCOutTwoB M) => ((q.2.1, 0) : Fin 2 × Fin 2))
    ((), (x.1.1.1.1, x.1.1.1.2)) ((), (y.1.1.1.1, y.1.1.1.2)) x.1.1.2 y.1.1.2 h3
  obtain ⟨k₄, g, hB4⟩ := gcStepFour_branch_of_ok
    (fun p : Unit × ((Fin 2 × GCOutTwoA M) × GCOutTwoB M) => gcLastOutTwo p.2.1.2.1.2)
    (fun q : Unit × ((Fin 2 × GCOutTwoB M) × GCOutTwoA M) => gcLastOutTwo q.2.2.1.2)
    ((), ((x.1.1.1.1, x.1.1.1.2), x.1.1.2)) ((), ((y.1.1.1.1, y.1.1.1.2), y.1.1.2)) x.1.2 y.1.2
    h4
  dsimp only at hB2 hB3 hB4
  rw [hB1, hB2, hB3, hB4, gcOutForm_mul, gcStepFive_mul_outForm]
  obtain ⟨c, PA, PB, hPA, hPB, hframe⟩ := gcU2_frame α β γ x.1.1.1.1 y.1.1.1.1 ν μ
    (gcLastOutTwo x.1.1.1.2.1.2) (gcLastOutTwo y.1.1.2.1.2) x.2.2 g
  refine ⟨(invSqrtCard (Fin 2) : ℂ) ^ 2 * k₄ * (k₃ * (k₂ * c₁)) * c, PA, PB, hPA, hPB, ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hframe, smul_smul]
  congr 1
  ring

set_option synthInstance.maxSize 8192 in
/-- **Every branch of protocol U2 is exact for dyadic angles**: if `2^N α, 2^N β, 2^N γ ∈ 2πℤ`
(`N = M + 1` rounds), every branch is a local Pauli frame times `M(α, β, γ)`. -/
theorem gcProtocolU2_branch {α β γ : ℝ} {M : ℕ} {l m n : ℤ}
    (hα : (2 : ℝ) ^ (M + 1) * α = 2 * Real.pi * l) (hβ : (2 : ℝ) ^ (M + 1) * β = 2 * Real.pi * m)
    (hγ : (2 : ℝ) ^ (M + 1) * γ = 2 * Real.pi * n) (x y) :
    ∃ (c : ℂ) (PA PB : Matrix (Fin 2) (Fin 2) ℂ), PA ∈ unitaryGroup (Fin 2) ℂ ∧
      PB ∈ unitaryGroup (Fin 2) ℂ ∧
      (gcProtocolU2 α β γ M).branch () () x y = c • ((PA ⊗ₖ PB) * gcM α β γ) :=
  gcProtocolU2_branch_of_ok x y (Or.inl ⟨n, hγ⟩) (Or.inl ⟨l, hα⟩) (Or.inl ⟨m, hβ⟩)

/-! ### `M(α, β, γ)` is the Cartan core `exp(i(α/2 XX + β/2 YY + γ/2 ZZ))` -/

theorem star_gcG5 : star gcG5 = (hadamardGate ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * cnot := by
  rw [gcG5, star_mul, star_eq_conjTranspose (hadamardGate ⊗ₖ _), conjTranspose_kronecker,
    conjTranspose_one]
  congr 1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hadamardGate, conj_invSqrtTwo]
  · ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [cnot]

theorem gcG5_conj_pauliZ_one : gcG5 * (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * star gcG5 =
    pauliXX := by
  rw [star_gcG5]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [gcG5, cnot, hadamardGate, pauliZ, pauliXX, pauliX, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, invSqrtTwo_sq] <;> ring_nf

theorem gcG5_conj_one_pauliZ : gcG5 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * star gcG5 =
    pauliZZ := by
  rw [star_gcG5]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [gcG5, cnot, hadamardGate, pauliZ, pauliZZ, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, invSqrtTwo_sq] <;> ring_nf

theorem gcG5_conj_pauliZZ : gcG5 * pauliZZ * star gcG5 = ((-1 : ℝ) : ℂ) • pauliYY := by
  rw [star_gcG5]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [gcG5, cnot, hadamardGate, pauliZ, pauliZZ, pauliYY, pauliY, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, invSqrtTwo_sq] <;> ring_nf

theorem gcG5_mul_star : gcG5 * star gcG5 = 1 := mem_unitaryGroup_iff.mp gcG5_mem_unitaryGroup

theorem star_gcG5_mul : star gcG5 * gcG5 = 1 := mem_unitaryGroup_iff'.mp gcG5_mem_unitaryGroup

theorem gcRz_kronecker_gcRz (α γ : ℝ) :
    gcRz α ⊗ₖ gcRz γ = involutionRotation (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (α / 2) *
      involutionRotation ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) (γ / 2) := by
  simp only [gcRz, involutionRotation_eq_cos_sin, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← mul_kronecker_mul,
    add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, one_kronecker_one]

/-- **`M(α, β, γ)` is the Cartan core**: `CNOT (H ⊗ I) T_z(β) (R_z(α) ⊗ R_z(γ)) (H ⊗ I) CNOT
= exp(i(α/2 XX + β/2 YY + γ/2 ZZ))`, so GC's angles are twice the Cartan coordinates. -/
theorem gcM_eq_cartanCore (α β γ : ℝ) : gcM α β γ = cartanCore (α / 2) (β / 2) (γ / 2) := by
  have hM : gcM α β γ = gcG5 * (gcTz β * (gcRz α ⊗ₖ gcRz γ)) * star gcG5 := by
    rw [star_gcG5, gcM]
    simp only [Matrix.mul_assoc]
  rw [hM, conj_mul_conj star_gcG5_mul, gcRz_kronecker_gcRz, conj_mul_conj star_gcG5_mul,
    gcTz, conj_involutionRotation gcG5_mul_star, conj_involutionRotation gcG5_mul_star,
    conj_involutionRotation gcG5_mul_star, gcG5_conj_pauliZZ, gcG5_conj_pauliZ_one,
    gcG5_conj_one_pauliZ, involutionRotation_sign_smul _ (Or.inr rfl), cartanCore]
  rw [← Matrix.mul_assoc, ← (commute_involutionRotation commute_pauliXX_pauliYY _ _).eq,
    Matrix.mul_assoc, show (-1 : ℝ) * -(β / 2) = β / 2 by ring]

/-! ### Corollary 1 -/

theorem two_pow_mul_dyadic {N : ℕ} {α : ℝ} {l : ℤ}
    (hα : α = l * Real.pi / 2 ^ (N - 1)) : (2 : ℝ) ^ (N - 1 + 1) * α = 2 * Real.pi * l := by
  rw [hα, pow_succ]
  field_simp

set_option synthInstance.maxSize 8192 in
/-- **Protocol U2 implements `M(α, β, γ)` exactly for dyadic angles**, with `8N + 1` Bell pairs
(Schmidt rank `2^{8N+1}`), and the same for `(V_A ⊗ V_B) M(α, β, γ) (W_A ⊗ W_B)`. -/
theorem gcProtocolU2_hasExactLOSCC {N : ℕ} (hN : 1 ≤ N) {α β γ : ℝ} {l m n : ℤ}
    (hα : α = l * Real.pi / 2 ^ (N - 1)) (hβ : β = m * Real.pi / 2 ^ (N - 1))
    (hγ : γ = n * Real.pi / 2 ^ (N - 1)) {VA VB WA WB : Matrix (Fin 2) (Fin 2) ℂ}
    (hVA : VA ∈ unitaryGroup (Fin 2) ℂ) (hVB : VB ∈ unitaryGroup (Fin 2) ℂ)
    (hWA : WA ∈ unitaryGroup (Fin 2) ℂ) (hWB : WB ∈ unitaryGroup (Fin 2) ℂ) :
    HasExactLOSCC ((VA ⊗ₖ VB) * gcM α β γ * (WA ⊗ₖ WB)) (2 ^ (8 * N + 1)) := by
  have h := (gcProtocolU2 α β γ (N - 1)).hasExactLOSCC_local_of_branch
    (gcM_mem_unitaryGroup α β γ) (gcProtocolU2_branch (two_pow_mul_dyadic hα)
      (two_pow_mul_dyadic hβ) (two_pow_mul_dyadic hγ)) hVA hVB hWA hWB
  refine h.mono (le_of_eq ?_)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Fintype.card_prod, card_labIterType, Fintype.card_unit,
    Fintype.card_fin]
  have h4 : ((2 : ℕ) * 2) ^ M = 2 ^ (2 * M) := by rw [pow_mul]; norm_num
  have h16 : ((2 : ℕ) * 2 * (2 * 2)) ^ M = 2 ^ (4 * M) := by rw [pow_mul]; norm_num
  rw [h4, h16]
  ring

/-- **[GC, Corollary 1]**, `corr:binaryAngles` (tex line 758), in Cartan coordinates: a
two-qubit unitary `U = e^{iφ} (A₁ ⊗ B₁) exp(i(a XX + b YY + c ZZ)) (A₂ ⊗ B₂)` with
`a, b, c ∈ (π / 2^N) ℤ` is implemented exactly (deterministically) by LOSCC with `8N + 1`
Bell pairs. GC's angles are `α = 2a`, `β = 2b`, `γ = 2c` (`gcM_eq_cartanCore`), so their
condition `α, β, γ ∈ 2^{-(N-1)} π ℤ` is this one. -/
def CorollaryOne : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (φ a b c : ℝ),
    A₁ ∈ unitaryGroup (Fin 2) ℂ → B₁ ∈ unitaryGroup (Fin 2) ℂ →
    A₂ ∈ unitaryGroup (Fin 2) ℂ → B₂ ∈ unitaryGroup (Fin 2) ℂ →
    U = Complex.exp (φ * Complex.I) • ((A₁ ⊗ₖ B₁) * cartanCore a b c * (A₂ ⊗ₖ B₂)) →
    (∃ l : ℤ, a = l * Real.pi / 2 ^ N) → (∃ m : ℤ, b = m * Real.pi / 2 ^ N) →
    (∃ n : ℤ, c = n * Real.pi / 2 ^ N) → HasExactLOSCC U (2 ^ (8 * N + 1))

theorem half_dyadic {N : ℕ} (hN : 1 ≤ N) {a : ℝ} {l : ℤ} (ha : a = l * Real.pi / 2 ^ N) :
    2 * a = l * Real.pi / 2 ^ (N - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [ha, Nat.add_sub_cancel, pow_succ]
  field_simp

/-- **[GC, Corollary 1] holds**, by GC's own protocol U2 (`gcProtocolU2`). -/
theorem corollaryOne : CorollaryOne := by
  intro N hN U A₁ B₁ A₂ B₂ φ a b c hA₁ hB₁ hA₂ hB₂ hU ⟨l, ha⟩ ⟨m, hb⟩ ⟨n, hc⟩
  have hM : cartanCore a b c = gcM (2 * a) (2 * b) (2 * c) := by
    rw [gcM_eq_cartanCore]; congr 1 <;> ring
  rw [hU, hM]
  have hφ : ‖Complex.exp (φ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  exact (gcProtocolU2_hasExactLOSCC hN (half_dyadic hN ha) (half_dyadic hN hb)
    (half_dyadic hN hc) hA₁ hB₁ hA₂ hB₂).smul hφ

end NLQC.Papers.GonzalesChitambar
