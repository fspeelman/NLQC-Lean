module

public import NLQC.Papers.CleveMay.CleveMayRobust
public import NLQC.Core.Protocols.ISwap

@[expose] public section

/-!
# Cleve–May for concrete gates and parallel copies
-/

namespace NLQC.Entropy.CleveMay

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math NLQC.Core
open scoped Kronecker ComplexOrder

/-! ## States of the form `½ |0⟩⟨0| ⊗ ρ + ½ |1⟩⟨1| ⊗ σ` -/

section Binary

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem binEnt_half : binEnt (1 / 2) = 1 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [binEnt, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.negMulLog, one_div, Real.log_inv]
  field_simp
  ring

omit [Fintype n] [DecidableEq n] in
theorem mix_self (p : ℝ) (ρ : Matrix n n ℂ) : mix p ρ ρ = ρ := by
  rw [mix, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]

/-- A classical bit independent of the system carries no information:
`I(Q : A) = 0` for `p |0⟩⟨0| ⊗ ρ + (1 − p) |1⟩⟨1| ⊗ ρ`. -/
theorem qmi_cq_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ρ : Matrix n n ℂ} (hρ : IsDensity ρ) :
    qmi (cq p ρ ρ) = 0 := by
  unfold qmi
  rw [ptraceB_cq p hρ.trace_eq hρ.trace_eq, ptraceA_cq, mix_self, vonNeumannEntropy_binary hp0 hp1,
    vonNeumannEntropy_cq hp0 hp1 hρ hρ]
  ring

/-- `S(I/2) = 1`. -/
theorem vonNeumannEntropy_half_one :
    vonNeumannEntropy (diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) = 1 := by
  rw [vonNeumannEntropy_diagonal (fun _ => by norm_num) (by simp), Fin.sum_univ_two]
  have := binEnt_half
  rw [binEnt, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  exact this

/-- A classical bit perfectly encoded in two pure states that mix to `I/2`
carries one bit: `I(Q : A) = 1`. -/
theorem qmi_cq_half_pure {v w : Fin 2 → ℂ} (hv : IsUnitVector v) (hw : IsUnitVector w)
    (hmix : mix (1 / 2) (vecMulVec v (star v)) (vecMulVec w (star w)) =
      diagonal fun _ => ((1 / 2 : ℝ) : ℂ)) :
    qmi (cq (1 / 2) (vecMulVec v (star v)) (vecMulVec w (star w))) = 1 := by
  have hv' := IsDensity.vecMulVec hv
  have hw' := IsDensity.vecMulVec hw
  unfold qmi
  rw [ptraceB_cq _ hv'.trace_eq hw'.trace_eq, ptraceA_cq, hmix,
    vonNeumannEntropy_binary (by norm_num) (by norm_num), vonNeumannEntropy_half_one,
    vonNeumannEntropy_cq (by norm_num) (by norm_num) hv' hw', vonNeumannEntropy_pure hv,
    vonNeumannEntropy_pure hw, binEnt_half]
  ring

end Binary

/-! ## Gates and states (basis `|a b⟩`, `A` first, as in [CM]'s appendix) -/

/-- The maximally classically correlated state `ρ_cc = ½(|00⟩⟨00| + |11⟩⟨11|)`. -/
noncomputable def rhoCC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y => if x = y ∧ x.1 = x.2 then 1 / 2 else 0

attribute [local simp] NLQC.Core.star_invSqrtTwo NLQC.Core.conj_invSqrtTwo

theorem normSq_invSqrtTwo : Complex.normSq invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt zero_le_two, one_div]

/-- `|0⟩`. -/
def ket0 : Fin 2 → ℂ := fun b => if b = 0 then 1 else 0

/-- `|+⟩`. -/
noncomputable def ketPlus : Fin 2 → ℂ := fun _ => invSqrtTwo

theorem isUnitVector_ket0 : IsUnitVector ket0 := by
  simp [IsUnitVector, ket0]

theorem isUnitVector_ketPlus : IsUnitVector ketPlus := by
  have h : Complex.normSq invSqrtTwo = 1 / 2 := normSq_invSqrtTwo
  simp only [IsUnitVector, ketPlus, Fin.sum_univ_two, h]
  norm_num

theorem isDensity_rhoCC : IsDensity rhoCC := by
  have : rhoCC = diagonal fun x => (((if x.1 = x.2 then 1 / 2 else 0 : ℝ)) : ℂ) := by
    ext x y
    by_cases h : x = y
    · subst h; by_cases h' : x.1 = x.2 <;> simp [rhoCC, h']
    · simp [rhoCC, h]
  rw [this]
  refine isDensity_diagonal (fun x => by split_ifs <;> norm_num) ?_
  simp [Fintype.sum_prod_type]

/-! ## iSWAP -/

/-- `iSWAP` with input `|0⟩` on `B`: the reference bit is lost. -/
theorem correlationState_iSWAP_ket0 :
    NLQC.Papers.CleveMay.correlationState iSWAP rhoCC ket0 =
      cq (1 / 2) (vecMulVec ket0 (star ket0)) (vecMulVec ket0 (star ket0)) := by
  ext ⟨q, a⟩ ⟨q', a'⟩
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    simp [NLQC.Papers.CleveMay.correlationState, NLQC.Papers.CleveMay.correlationInput, iSWAP, rhoCC,
      ket0, cq, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, vecMulVec_apply]
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- `(|0⟩ + i|1⟩)/√2`. -/
noncomputable def ketA0 : Fin 2 → ℂ := fun a => if a = 0 then invSqrtTwo else invSqrtTwo * Complex.I

/-- `(i|0⟩ + |1⟩)/√2`. -/
noncomputable def ketA1 : Fin 2 → ℂ := fun a => if a = 0 then invSqrtTwo * Complex.I else invSqrtTwo

/-- `iSWAP` with input `|+⟩` on `B`: the reference bit is copied into two
orthogonal states of `A`. -/
theorem correlationState_iSWAP_ketPlus :
    NLQC.Papers.CleveMay.correlationState iSWAP rhoCC ketPlus =
      cq (1 / 2) (vecMulVec ketA0 (star ketA0)) (vecMulVec ketA1 (star ketA1)) := by
  ext ⟨q, a⟩ ⟨q', a'⟩
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    simp [NLQC.Papers.CleveMay.correlationState, NLQC.Papers.CleveMay.correlationInput, iSWAP, rhoCC,
      ketPlus, ketA0, ketA1, cq, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, vecMulVec_apply]
  all_goals
    first
    | ring1
    | exact Or.inl (by norm_num)

theorem isUnitVector_ketA0 : IsUnitVector ketA0 := by
  have h : Complex.normSq invSqrtTwo = 1 / 2 := normSq_invSqrtTwo
  simp only [IsUnitVector, ketA0, Fin.sum_univ_two]
  simp [Complex.normSq_mul, h]
  norm_num

theorem isUnitVector_ketA1 : IsUnitVector ketA1 := by
  have h : Complex.normSq invSqrtTwo = 1 / 2 := normSq_invSqrtTwo
  simp only [IsUnitVector, ketA1, Fin.sum_univ_two]
  simp [Complex.normSq_mul, h]
  norm_num

theorem mix_ketA0_ketA1 :
    mix (1 / 2) (vecMulVec ketA0 (star ketA0)) (vecMulVec ketA1 (star ketA1)) =
      diagonal fun _ => ((1 / 2 : ℝ) : ℂ) := by
  have hsI : invSqrtTwo ^ 2 * Complex.I ^ 2 = -1 / 2 := by
    rw [invSqrtTwo_pow_two, Complex.I_sq]; ring
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [mix, ketA0, ketA1, vecMulVec_apply]
  all_goals
    first
    | ring1
    | linear_combination (1 / 2 : ℂ) * invSqrtTwo_sq
    | linear_combination (1 / 2 : ℂ) * invSqrtTwo_pow_two + (-1 / 2 : ℂ) * hsI

/-- `λ = 0` for `iSWAP`, `ρ_cc` and `|0⟩`. -/
theorem qmi_iSWAP_ket0 : qmi (NLQC.Papers.CleveMay.correlationState iSWAP rhoCC ket0) = 0 := by
  rw [correlationState_iSWAP_ket0]
  exact qmi_cq_self (by norm_num) (by norm_num) (IsDensity.vecMulVec isUnitVector_ket0)

/-- `λ = 1` for `iSWAP`, `ρ_cc` and `|+⟩`. -/
theorem qmi_iSWAP_ketPlus : qmi (NLQC.Papers.CleveMay.correlationState iSWAP rhoCC ketPlus) = 1 := by
  rw [correlationState_iSWAP_ketPlus]
  exact qmi_cq_half_pure isUnitVector_ketA0 isUnitVector_ketA1 mix_ketA0_ketA1

theorem iSWAP_mem_unitaryGroup : iSWAP ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [iSWAP, Matrix.mul_apply, star_apply]

/-! ## DCNOT -/

/-- The Bell vector `Ψ⁺ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def bellVec : Fin 2 × Fin 2 → ℂ := fun x => if x.1 = x.2 then invSqrtTwo else 0

/-- `|1⟩`. -/
def ket1 : Fin 2 → ℂ := fun b => if b = 1 then 1 else 0

theorem isUnitVector_ket1 : IsUnitVector ket1 := by
  simp [IsUnitVector, ket1]

theorem isUnitVector_bellVec : IsUnitVector bellVec := by
  have h : Complex.normSq invSqrtTwo = 1 / 2 := normSq_invSqrtTwo
  simp only [IsUnitVector, bellVec, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [h]
  norm_num

/-- The Hadamard matrix. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => if i = 1 ∧ j = 1 then -invSqrtTwo else invSqrtTwo

theorem hadamard_isometry : hadamardᴴ * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, invSqrtTwo_sq]
  norm_num

/-- `DCNOT` with input `|0⟩` on `B`: `A` is reset to `|0⟩`. -/
theorem correlationState_DCNOT_ket0 :
    NLQC.Papers.CleveMay.correlationState DCNOT (vecMulVec bellVec (star bellVec)) ket0 =
      cq (1 / 2) (vecMulVec ket0 (star ket0)) (vecMulVec ket0 (star ket0)) := by
  ext ⟨q, a⟩ ⟨q', a'⟩
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    simp [NLQC.Papers.CleveMay.correlationState, NLQC.Papers.CleveMay.correlationInput, DCNOT, bellVec,
      ket0, cq, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, vecMulVec_apply]
  all_goals norm_num [invSqrtTwo_sq]

/-- The state `¼ Σ_{x,y : same parity} |x⟩⟨y|` of `DCNOT` with input `|+⟩`. -/
noncomputable def parityState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  of fun x y => if x.1 + x.2 = y.1 + y.2 then 1 / 4 else 0

theorem correlationState_DCNOT_ketPlus :
    NLQC.Papers.CleveMay.correlationState DCNOT (vecMulVec bellVec (star bellVec)) ketPlus =
      parityState := by
  ext ⟨q, a⟩ ⟨q', a'⟩
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    simp [NLQC.Papers.CleveMay.correlationState, NLQC.Papers.CleveMay.correlationInput, DCNOT, bellVec,
      ketPlus, parityState, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, vecMulVec_apply]
  all_goals norm_num [invSqrtTwo_sq]

theorem parityState_eq :
    parityState = (hadamard ⊗ₖ hadamard) * rhoCC * (hadamard ⊗ₖ hadamard)ᴴ := by
  ext ⟨q, a⟩ ⟨q', a'⟩
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    simp [parityState, hadamard, rhoCC, Matrix.mul_apply, conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  all_goals norm_num [invSqrtTwo_sq]

theorem rhoCC_eq_cq :
    rhoCC = cq (1 / 2) (vecMulVec ket0 (star ket0)) (vecMulVec ket1 (star ket1)) := by
  ext ⟨q, a⟩ ⟨q', a'⟩
  fin_cases q <;> fin_cases a <;> fin_cases q' <;> fin_cases a' <;>
    simp [rhoCC, cq, ket0, ket1, vecMulVec_apply]
  norm_num

/-- `I(Q : A)_{ρ_cc} = 1`. -/
theorem qmi_rhoCC : qmi rhoCC = 1 := by
  rw [rhoCC_eq_cq]
  refine qmi_cq_half_pure isUnitVector_ket0 isUnitVector_ket1 ?_
  ext a a'
  fin_cases a <;> fin_cases a' <;> simp [mix, ket0, ket1, vecMulVec_apply]
  norm_num

/-- `λ = 0` for `DCNOT`, `Ψ⁺` and `|0⟩`. -/
theorem qmi_DCNOT_ket0 :
    qmi (NLQC.Papers.CleveMay.correlationState DCNOT (vecMulVec bellVec (star bellVec)) ket0) = 0 := by
  rw [correlationState_DCNOT_ket0]
  exact qmi_cq_self (by norm_num) (by norm_num) (IsDensity.vecMulVec isUnitVector_ket0)

/-- `λ = 1` for `DCNOT`, `Ψ⁺` and `|+⟩`. -/
theorem qmi_DCNOT_ketPlus :
    qmi (NLQC.Papers.CleveMay.correlationState DCNOT (vecMulVec bellVec (star bellVec)) ketPlus) =
      1 := by
  rw [correlationState_DCNOT_ketPlus, parityState_eq,
    qmi_conj isDensity_rhoCC hadamard_isometry hadamard_isometry, qmi_rhoCC]

theorem DCNOT_mem_unitaryGroup : DCNOT ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [DCNOT, Matrix.mul_apply, star_apply]

/-! ## Tensor products -/

section Tensor

variable {ιA ιB ιA' ιB' : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']

omit [DecidableEq ιB] in
/-- Entries of [CM]'s `ρ_{QA}`:
`Σ_{b, a₁, b₁, a₂, b₂} U_{(a,b),(a₁,b₁)} P_{(q,a₁),(q',a₂)} φ_{b₁} φ̄_{b₂} Ū_{(a',b),(a₂,b₂)}`. -/
theorem correlationState_apply (U : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (φ : ιB → ℂ) (x y : ιA × ιA) :
    NLQC.Papers.CleveMay.correlationState U P φ x y =
      ∑ z : ιB × ((ιA × ιB) × (ιA × ιB)), U (x.2, z.1) z.2.1 *
        (P (x.1, z.2.1.1) (y.1, z.2.2.1) * (φ z.2.1.2 * star (φ z.2.2.2))) *
          star (U (y.2, z.1) z.2.2) := by
  obtain ⟨q, a⟩ := x
  obtain ⟨q', a'⟩ := y
  simp only [NLQC.Papers.CleveMay.correlationState, NLQC.Papers.CleveMay.correlationInput, ptraceB_apply,
    submatrix_apply, Equiv.prodAssoc_apply, Matrix.mul_apply, conjTranspose_apply, kronecker_apply,
    Matrix.one_apply, of_apply, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single q' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  calc _ = ∑ a₂ : ιA, ∑ b₂ : ιB, ∑ a₁ : ιA, ∑ b₁ : ιB, U (a, b) (a₁, b₁) *
        (P (q, a₁) (q', a₂) * (φ b₁ * star (φ b₂))) * star (U (a', b) (a₂, b₂)) := by
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single q (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp only [ite_true]
    _ = ∑ p₂ : ιA × ιB, ∑ p₁ : ιA × ιB, U (a, b) p₁ *
        (P (q, p₁.1) (q', p₂.1) * (φ p₁.2 * star (φ p₂.2))) * star (U (a', b) p₂) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ p₁ : ιA × ιB, ∑ p₂ : ιA × ιB, U (a, b) p₁ *
        (P (q, p₁.1) (q', p₂.1) * (φ p₁.2 * star (φ p₂.2))) * star (U (a', b) p₂) :=
        Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- `U ⊗ U'` acting on `(A × A') × (B × B')`. -/
def gateTensor (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (U' : Matrix (ιA' × ιB') (ιA' × ιB') ℂ) :
    Matrix ((ιA × ιA') × (ιB × ιB')) ((ιA × ιA') × (ιB × ιB')) ℂ :=
  (U ⊗ₖ U').submatrix (Equiv.prodProdProdComm ιA ιA' ιB ιB') (Equiv.prodProdProdComm ιA ιA' ιB ιB')

/-- `P ⊗ P'` on `(Q × Q') × (A × A')`. -/
def stateTensor (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (P' : Matrix (ιA' × ιA') (ιA' × ιA') ℂ) :
    Matrix ((ιA × ιA') × (ιA × ιA')) ((ιA × ιA') × (ιA × ιA')) ℂ :=
  (P ⊗ₖ P').submatrix (Equiv.prodProdProdComm ιA ιA' ιA ιA') (Equiv.prodProdProdComm ιA ιA' ιA ιA')

/-- `φ ⊗ φ'`. -/
def vecTensor (φ : ιB → ℂ) (φ' : ιB' → ℂ) : ιB × ιB' → ℂ := fun b => φ b.1 * φ' b.2

/-- The summation indices of `correlationState_apply` for a tensor product, split. -/
def tensorIndex (ιA ιB ιA' ιB' : Type) :
    (ιB × ιB') × (((ιA × ιA') × (ιB × ιB')) × ((ιA × ιA') × (ιB × ιB'))) ≃
      (ιB × ((ιA × ιB) × (ιA × ιB))) × (ιB' × ((ιA' × ιB') × (ιA' × ιB'))) where
  toFun w := ((w.1.1, ((w.2.1.1.1, w.2.1.2.1), (w.2.2.1.1, w.2.2.2.1))),
    (w.1.2, ((w.2.1.1.2, w.2.1.2.2), (w.2.2.1.2, w.2.2.2.2))))
  invFun v := ((v.1.1, v.2.1), (((v.1.2.1.1, v.2.2.1.1), (v.1.2.1.2, v.2.2.1.2)),
    ((v.1.2.2.1, v.2.2.2.1), (v.1.2.2.2, v.2.2.2.2))))
  left_inv := by rintro ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl

omit [DecidableEq ιB] [DecidableEq ιB'] in
/-- **[CM]'s state for a tensor product of gates** is the tensor product of the states. -/
theorem correlationState_gateTensor (U : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (U' : Matrix (ιA' × ιB') (ιA' × ιB') ℂ) (P : Matrix (ιA × ιA) (ιA × ιA) ℂ)
    (P' : Matrix (ιA' × ιA') (ιA' × ιA') ℂ) (φ : ιB → ℂ) (φ' : ιB' → ℂ) :
    NLQC.Papers.CleveMay.correlationState (gateTensor U U') (stateTensor P P') (vecTensor φ φ') =
      stateTensor (NLQC.Papers.CleveMay.correlationState U P φ)
        (NLQC.Papers.CleveMay.correlationState U' P' φ') := by
  ext ⟨⟨q, q'⟩, ⟨a, a'⟩⟩ ⟨⟨r, r'⟩, ⟨c, c'⟩⟩
  rw [correlationState_apply]
  simp only [stateTensor, submatrix_apply, Equiv.prodProdProdComm_apply, kronecker_apply,
    correlationState_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (tensorIndex ιA ιB ιA' ιB') _ _ fun w => ?_
  simp only [tensorIndex, Equiv.coe_fn_mk, gateTensor, vecTensor, submatrix_apply,
    Equiv.prodProdProdComm_apply, kronecker_apply, star_mul']
  ring

omit [DecidableEq ιA] [DecidableEq ιA'] in
theorem isDensity_stateTensor {P : Matrix (ιA × ιA) (ιA × ιA) ℂ}
    {P' : Matrix (ιA' × ιA') (ιA' × ιA') ℂ} (hP : IsDensity P) (hP' : IsDensity P') :
    IsDensity (stateTensor P P') :=
  (hP.kronecker hP').submatrix _

theorem gateTensor_isometry {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    {U' : Matrix (ιA' × ιB') (ιA' × ιB') ℂ} (hU : Uᴴ * U = 1) (hU' : U'ᴴ * U' = 1) :
    (gateTensor U U')ᴴ * gateTensor U U' = 1 :=
  IsIsometry.submatrix_equiv (show IsIsometry (U ⊗ₖ U') from isometry_kronecker hU hU') _ _

omit [DecidableEq ιB] [DecidableEq ιB'] in
theorem isUnitVector_vecTensor {φ : ιB → ℂ} {φ' : ιB' → ℂ} (hφ : IsUnitVector φ)
    (hφ' : IsUnitVector φ') : IsUnitVector (vecTensor φ φ') := by
  unfold IsUnitVector at hφ hφ' ⊢
  simp only [vecTensor, Complex.normSq_mul, Fintype.sum_prod_type, ← Finset.mul_sum, hφ',
    mul_one, hφ]

/-- **Mutual information is additive on products**: `I(QQ' : AA')_{ρ ⊗ ρ'} = I(Q : A)_ρ + I(Q' : A')_{ρ'}`. -/
theorem qmi_stateTensor {ρ : Matrix (ιA × ιA) (ιA × ιA) ℂ}
    {ρ' : Matrix (ιA' × ιA') (ιA' × ιA') ℂ} (hρ : IsDensity ρ) (hρ' : IsDensity ρ') :
    qmi (stateTensor ρ ρ') = qmi ρ + qmi ρ' := by
  have hB : ptraceB (ιA × ιA') (ιA × ιA') (stateTensor ρ ρ') =
      ptraceB ιA ιA ρ ⊗ₖ ptraceB ιA' ιA' ρ' := by
    ext ⟨q, q'⟩ ⟨r, r'⟩
    simp [stateTensor, ptraceB_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hA : ptraceA (ιA × ιA') (ιA × ιA') (stateTensor ρ ρ') =
      ptraceA ιA ιA ρ ⊗ₖ ptraceA ιA' ιA' ρ' := by
    ext ⟨q, q'⟩ ⟨r, r'⟩
    simp [stateTensor, ptraceA_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  unfold qmi
  rw [hB, hA, stateTensor, vonNeumannEntropy_submatrix (hρ.kronecker hρ'),
    vonNeumannEntropy_kronecker hρ hρ', vonNeumannEntropy_kronecker hρ.ptraceB hρ'.ptraceB,
    vonNeumannEntropy_kronecker hρ.ptraceA hρ'.ptraceA]
  ring

end Tensor

section Relabel

variable {ιA ιB ιA₂ ιB₂ : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιA₂] [DecidableEq ιA₂] [Fintype ιB₂] [DecidableEq ιB₂]

omit [DecidableEq ιB] [DecidableEq ιB₂] in
/-- Relabelling the gate, the state and the input relabels [CM]'s state. -/
theorem correlationState_submatrix (U : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) (φ : ιB → ℂ) (eA : ιA₂ ≃ ιA) (eB : ιB₂ ≃ ιB) :
    NLQC.Papers.CleveMay.correlationState (U.submatrix (Prod.map eA eB) (Prod.map eA eB))
        (P.submatrix (Prod.map eA eA) (Prod.map eA eA)) (φ ∘ eB) =
      (NLQC.Papers.CleveMay.correlationState U P φ).submatrix (Prod.map eA eA) (Prod.map eA eA) := by
  ext x y
  rw [submatrix_apply, correlationState_apply, correlationState_apply]
  exact Fintype.sum_equiv (eB.prodCongr ((eA.prodCongr eB).prodCongr (eA.prodCongr eB))) _ _
    fun z => rfl

end Relabel

/-! ## Parallel copies -/

/-- `(Fin (k+1) → α) ≃ α × (Fin k → α)`: the first copy and the rest. -/
def finSuccSplit (k : ℕ) (α : Type) : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp

section Power

variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- `U^{⊗k}` on `(Fin k → A) × (Fin k → B)`. -/
def gatePow (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (k : ℕ) → Matrix ((Fin k → ιA) × (Fin k → ιB)) ((Fin k → ιA) × (Fin k → ιB)) ℂ
  | 0 => 1
  | k + 1 => (gateTensor U (gatePow U k)).submatrix
      (Prod.map (finSuccSplit k ιA) (finSuccSplit k ιB))
      (Prod.map (finSuccSplit k ιA) (finSuccSplit k ιB))

/-- `P^{⊗k}` on `(Fin k → Q) × (Fin k → A)`. -/
def statePow (P : Matrix (ιA × ιA) (ιA × ιA) ℂ) :
    (k : ℕ) → Matrix ((Fin k → ιA) × (Fin k → ιA)) ((Fin k → ιA) × (Fin k → ιA)) ℂ
  | 0 => 1
  | k + 1 => (stateTensor P (statePow P k)).submatrix
      (Prod.map (finSuccSplit k ιA) (finSuccSplit k ιA))
      (Prod.map (finSuccSplit k ιA) (finSuccSplit k ιA))

/-- `φ^{⊗k}`. -/
def vecPow (φ : ιB → ℂ) (k : ℕ) : (Fin k → ιB) → ℂ := fun b => ∏ i, φ (b i)

omit [Fintype ιB] [DecidableEq ιB] in
theorem vecPow_succ (φ : ιB → ℂ) (k : ℕ) :
    vecPow φ (k + 1) = vecTensor φ (vecPow φ k) ∘ finSuccSplit k ιB := by
  funext b
  simp [vecPow, vecTensor, finSuccSplit, Fin.prod_univ_succ, Fin.tail]

theorem gatePow_isometry {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1) :
    ∀ k, (gatePow U k)ᴴ * gatePow U k = 1
  | 0 => by simp [gatePow]
  | k + 1 => by
    have h : IsIsometry (gateTensor U (gatePow U k)) :=
      gateTensor_isometry hU (gatePow_isometry hU k)
    rw [gatePow]
    exact h.submatrix_equiv (Equiv.prodCongr (finSuccSplit k ιA) (finSuccSplit k ιB))
      (Equiv.prodCongr (finSuccSplit k ιA) (finSuccSplit k ιB))

theorem isDensity_statePow {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) :
    ∀ k, IsDensity (statePow P k)
  | 0 => by
    refine ⟨PosSemidef.one, ?_⟩
    simp [statePow, trace_one]
  | k + 1 => (isDensity_stateTensor hP (isDensity_statePow hP k)).submatrix
      (Equiv.prodCongr (finSuccSplit k ιA) (finSuccSplit k ιA))

omit [DecidableEq ιB] in
theorem isUnitVector_vecPow {φ : ιB → ℂ} (hφ : IsUnitVector φ) : ∀ k, IsUnitVector (vecPow φ k)
  | 0 => by simp [IsUnitVector, vecPow]
  | k + 1 => by
    rw [vecPow_succ]
    unfold IsUnitVector
    rw [Function.comp_def, Equiv.sum_comp (finSuccSplit k ιB) (fun b =>
      Complex.normSq (vecTensor φ (vecPow φ k) b))]
    exact isUnitVector_vecTensor hφ (isUnitVector_vecPow hφ k)

omit [DecidableEq ιA] in
/-- A state on a one-dimensional system has zero entropy. -/
theorem vonNeumannEntropy_eq_zero_of_card_one {n : Type} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 1) {ρ : Matrix n n ℂ} (h : IsDensity ρ) : vonNeumannEntropy ρ = 0 := by
  have h1 := vonNeumannEntropy_le_log h
  rw [hn, Nat.cast_one, Real.log_one, zero_div] at h1
  exact le_antisymm h1 (vonNeumannEntropy_nonneg h)

/-- **Controllable correlation is additive over parallel copies**:
`λ(U^{⊗k}, P^{⊗k}, φ^{⊗k}) = k λ(U, P, φ)`. -/
theorem qmi_correlationState_pow {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : Uᴴ * U = 1)
    {P : Matrix (ιA × ιA) (ιA × ιA) ℂ} (hP : IsDensity P) {φ : ιB → ℂ} (hφ : IsUnitVector φ) :
    ∀ k : ℕ, qmi (NLQC.Papers.CleveMay.correlationState (gatePow U k) (statePow P k) (vecPow φ k)) =
      k * qmi (NLQC.Papers.CleveMay.correlationState U P φ)
  | 0 => by
    have hd := isDensity_correlationState (statePow P 0) (isDensity_statePow hP 0)
      (gatePow_isometry hU 0) (isUnitVector_vecPow hφ 0)
    have hc : Fintype.card (Fin 0 → ιA) = 1 := by simp
    have hc2 : Fintype.card ((Fin 0 → ιA) × (Fin 0 → ιA)) = 1 := by simp
    unfold qmi
    rw [vonNeumannEntropy_eq_zero_of_card_one hc hd.ptraceB,
      vonNeumannEntropy_eq_zero_of_card_one hc hd.ptraceA,
      vonNeumannEntropy_eq_zero_of_card_one hc2 hd]
    simp
  | k + 1 => by
    have hk := qmi_correlationState_pow hU hP hφ k
    have hd := isDensity_correlationState P hP hU hφ
    have hdk := isDensity_correlationState (statePow P k) (isDensity_statePow hP k)
      (gatePow_isometry hU k) (isUnitVector_vecPow hφ k)
    rw [gatePow, statePow, vecPow_succ, correlationState_submatrix, correlationState_gateTensor,
      qmi_submatrix (isDensity_stateTensor hd hdk), qmi_stateTensor hd hdk, hk]
    push_cast
    ring

end Power

/-! ## Lower bounds -/

/-- The loss for `k` qubits on `A`: `Δ(2^k, ε) = 3k √(2ε) + 2 g(√(2ε))`. -/
theorem robustError_card_pow (k : ℕ) (ε : ℝ) :
    robustError (Fintype.card (Fin k → Fin 2)) ε =
      3 * k * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε)) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [robustError]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  field_simp

theorem robustError_card_two (ε : ℝ) :
    robustError (Fintype.card (Fin 2)) ε = 3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε)) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [robustError, Fintype.card_fin, Nat.cast_ofNat, div_self hl]
  ring

theorem gatePow_mem_unitaryGroup {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] {U : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hU : U ∈ unitaryGroup (ιA × ιB) ℂ)
    (k : ℕ) : gatePow U k ∈ unitaryGroup _ ℂ :=
  mem_unitaryGroup_iff'.mpr (gatePow_isometry (mem_unitaryGroup_iff'.mp hU) k)

section Bounds

open ClassicalCommunication

variable {ρA ρB κA κB μA μB εA εB σA σB ηA ηB : Type}
  [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB] [Fintype εA]
  [Fintype εB] [Fintype σA] [Fintype σB] [Fintype ηA] [Fintype ηB]
  [DecidableEq ρA] [DecidableEq ρB] [DecidableEq κA] [DecidableEq κB] [DecidableEq μA]
  [DecidableEq μB] [DecidableEq εA] [DecidableEq εB] [DecidableEq σA] [DecidableEq σB]
  [DecidableEq ηA] [DecidableEq ηB]

/-- **iSWAP** ([CM]'s table: `0.5`): every one-round protocol with quantum
messages implementing `iSWAP` up to diamond error `ε` has
`S(R) ≥ 1/2 − 3√(2ε) − 2 g(√(2ε))`. -/
theorem resourceEntropy_ge_iSWAP
    (Pr : PureProtocol (Fin 2) (Fin 2) ρA ρB κA κB μA μB (Fin 2) (Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj iSWAP) ≤ ε) :
    1 / 2 - (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr rhoCC iSWAP_mem_unitaryGroup hε
    isDensity_rhoCC isUnitVector_ketPlus isUnitVector_ket0
  rw [qmi_iSWAP_ketPlus, qmi_iSWAP_ket0, robustError_card_two] at h
  linarith

/-- **DCNOT** ([CM]'s table: `0.5`): the same bound, with the Bell reference `Ψ⁺`. -/
theorem resourceEntropy_ge_DCNOT
    (Pr : PureProtocol (Fin 2) (Fin 2) ρA ρB κA κB μA μB (Fin 2) (Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj DCNOT) ≤ ε) :
    1 / 2 - (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤ resourceEntropy Pr.resource := by
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr (vecMulVec bellVec (star bellVec))
    DCNOT_mem_unitaryGroup hε (IsDensity.vecMulVec isUnitVector_bellVec) isUnitVector_ketPlus
    isUnitVector_ket0
  rw [qmi_DCNOT_ketPlus, qmi_DCNOT_ket0, robustError_card_two] at h
  linarith

/-- **`k` parallel iSWAPs**: every one-round protocol with quantum messages
implementing `iSWAP^{⊗k}` up to (total) diamond error `ε` has
`S(R) ≥ k/2 − 3k√(2ε) − 2 g(√(2ε))`. -/
theorem resourceEntropy_ge_iSWAP_pow {k : ℕ}
    (Pr : PureProtocol (Fin k → Fin 2) (Fin k → Fin 2) ρA ρB κA κB μA μB (Fin k → Fin 2)
      (Fin k → Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj (gatePow iSWAP k)) ≤ ε) :
    k / 2 - (3 * k * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
      resourceEntropy Pr.resource := by
  have hU := mem_unitaryGroup_iff'.mp iSWAP_mem_unitaryGroup
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr (statePow rhoCC k)
    (gatePow_mem_unitaryGroup iSWAP_mem_unitaryGroup k) hε (isDensity_statePow isDensity_rhoCC k)
    (isUnitVector_vecPow isUnitVector_ketPlus k) (isUnitVector_vecPow isUnitVector_ket0 k)
  rw [qmi_correlationState_pow hU isDensity_rhoCC isUnitVector_ketPlus,
    qmi_correlationState_pow hU isDensity_rhoCC isUnitVector_ket0, qmi_iSWAP_ketPlus,
    qmi_iSWAP_ket0, robustError_card_pow] at h
  linarith

/-- **`k` parallel DCNOTs**: `S(R) ≥ k/2 − 3k√(2ε) − 2 g(√(2ε))`. -/
theorem resourceEntropy_ge_DCNOT_pow {k : ℕ}
    (Pr : PureProtocol (Fin k → Fin 2) (Fin k → Fin 2) ρA ρB κA κB μA μB (Fin k → Fin 2)
      (Fin k → Fin 2) εA εB) {ε : ℝ}
    (hε : diamondError Pr.operationalChannel (adConj (gatePow DCNOT k)) ≤ ε) :
    k / 2 - (3 * k * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
      resourceEntropy Pr.resource := by
  have hU := mem_unitaryGroup_iff'.mp DCNOT_mem_unitaryGroup
  have hP := IsDensity.vecMulVec isUnitVector_bellVec
  have h := resourceEntropy_ge_controllableCorrelation_robust Pr
    (statePow (vecMulVec bellVec (star bellVec)) k)
    (gatePow_mem_unitaryGroup DCNOT_mem_unitaryGroup k) hε (isDensity_statePow hP k)
    (isUnitVector_vecPow isUnitVector_ketPlus k) (isUnitVector_vecPow isUnitVector_ket0 k)
  rw [qmi_correlationState_pow hU hP isUnitVector_ketPlus,
    qmi_correlationState_pow hU hP isUnitVector_ket0, qmi_DCNOT_ketPlus,
    qmi_DCNOT_ket0, robustError_card_pow] at h
  linarith

/-- **`k` parallel iSWAPs, LOSCC with a mixed resource**:
`E_F ≥ k/2 − 3k√(2ε) − 2 g(√(2ε))`. -/
theorem entanglementOfFormation_ge_iSWAP_pow {k : ℕ}
    (Pr : FiniteClassicalProtocol (Fin k → Fin 2) (Fin k → Fin 2) ρA ρB κA κB Unit Unit σA σB
      ηA ηB (Fin k → Fin 2) (Fin k → Fin 2) εA εB) {n : ℕ} (m : MixedResource ρA ρB n) {ε : ℝ}
    (hε : diamondError (Pr.mixedOperationalChannel m) (adConj (gatePow iSWAP k)) ≤ ε) :
    k / 2 - (3 * k * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
      entanglementOfFormation (mixedDensity m) := by
  have hU := mem_unitaryGroup_iff'.mp iSWAP_mem_unitaryGroup
  have h := entanglementOfFormation_ge_controllableCorrelation_robust Pr
    (gatePow_mem_unitaryGroup iSWAP_mem_unitaryGroup k) (isDensity_statePow isDensity_rhoCC k)
    (isUnitVector_vecPow isUnitVector_ketPlus k) (isUnitVector_vecPow isUnitVector_ket0 k) m hε
  rw [qmi_correlationState_pow hU isDensity_rhoCC isUnitVector_ketPlus,
    qmi_correlationState_pow hU isDensity_rhoCC isUnitVector_ket0, qmi_iSWAP_ketPlus,
    qmi_iSWAP_ket0, robustError_card_pow] at h
  linarith

/-- **`k` parallel DCNOTs, LOSCC with a mixed resource**:
`E_F ≥ k/2 − 3k√(2ε) − 2 g(√(2ε))`. -/
theorem entanglementOfFormation_ge_DCNOT_pow {k : ℕ}
    (Pr : FiniteClassicalProtocol (Fin k → Fin 2) (Fin k → Fin 2) ρA ρB κA κB Unit Unit σA σB
      ηA ηB (Fin k → Fin 2) (Fin k → Fin 2) εA εB) {n : ℕ} (m : MixedResource ρA ρB n) {ε : ℝ}
    (hε : diamondError (Pr.mixedOperationalChannel m) (adConj (gatePow DCNOT k)) ≤ ε) :
    k / 2 - (3 * k * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
      entanglementOfFormation (mixedDensity m) := by
  have hU := mem_unitaryGroup_iff'.mp DCNOT_mem_unitaryGroup
  have hP := IsDensity.vecMulVec isUnitVector_bellVec
  have h := entanglementOfFormation_ge_controllableCorrelation_robust Pr
    (gatePow_mem_unitaryGroup DCNOT_mem_unitaryGroup k) (isDensity_statePow hP k)
    (isUnitVector_vecPow isUnitVector_ketPlus k) (isUnitVector_vecPow isUnitVector_ket0 k) m hε
  rw [qmi_correlationState_pow hU hP isUnitVector_ketPlus,
    qmi_correlationState_pow hU hP isUnitVector_ket0, qmi_DCNOT_ketPlus,
    qmi_DCNOT_ket0, robustError_card_pow] at h
  linarith

/-- **iSWAP, two-sided** (LOSCC, pure resource): an exact protocol with resource
entropy at most `2` (`NLQC.Core.hasApproxLOSCCS_iSWAP`), and every protocol with
diamond error `ε` needs `S(R) ≥ 1/2 − 3√(2ε) − 2 g(√(2ε))`. -/
theorem iSWAP_entropy_sandwich :
    HasApproxLOSCCS iSWAP 4 0 2 ∧
      ∀ (Pr : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2)
        (Fin 2) εA εB) {ε : ℝ}, diamondError Pr.operationalChannel (adConj iSWAP) ≤ ε →
        1 / 2 - (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
          resourceEntropy Pr.resource := by
  refine ⟨hasApproxLOSCCS_iSWAP, fun Pr ε hε => ?_⟩
  have h := resourceEntropy_ge_controllableCorrelation_loscc iSWAP_mem_unitaryGroup
    isDensity_rhoCC isUnitVector_ketPlus isUnitVector_ket0 Pr hε
  rw [qmi_iSWAP_ketPlus, qmi_iSWAP_ket0, robustError_card_two] at h
  linarith

/-- **DCNOT, two-sided** (LOSCC, pure resource): exact with entropy at most `2`
(`NLQC.Core.hasApproxLOSCCS_DCNOT`), and at least `1/2 − 3√(2ε) − 2 g(√(2ε))`. -/
theorem DCNOT_entropy_sandwich :
    HasApproxLOSCCS DCNOT 4 0 2 ∧
      ∀ (Pr : FiniteClassicalProtocol (Fin 2) (Fin 2) ρA ρB κA κB Unit Unit σA σB ηA ηB (Fin 2)
        (Fin 2) εA εB) {ε : ℝ}, diamondError Pr.operationalChannel (adConj DCNOT) ≤ ε →
        1 / 2 - (3 * Real.sqrt (2 * ε) + 2 * afwG (Real.sqrt (2 * ε))) ≤
          resourceEntropy Pr.resource := by
  refine ⟨hasApproxLOSCCS_DCNOT, fun Pr ε hε => ?_⟩
  have h := resourceEntropy_ge_controllableCorrelation_loscc DCNOT_mem_unitaryGroup
    (IsDensity.vecMulVec isUnitVector_bellVec) isUnitVector_ketPlus isUnitVector_ket0 Pr hε
  rw [qmi_DCNOT_ketPlus, qmi_DCNOT_ket0, robustError_card_two] at h
  linarith

end Bounds

end NLQC.Entropy.CleveMay
