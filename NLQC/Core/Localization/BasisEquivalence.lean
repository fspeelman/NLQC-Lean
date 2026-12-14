module

public import NLQC.Core.Localization.BlindTeleportationExact
public import NLQC.Core.Protocols.GateTeleportation

@[expose] public section

/-!
# Equivalence of two-qubit measurement bases
-/

namespace NLQC.Core

open Matrix
open scoped Kronecker

/-- Two qubits. -/
local notation "Q2" => Fin 2 × Fin 2

/-! ### Monomial unitaries -/

/-- A monomial unitary: a permutation matrix times a diagonal unitary. -/
def IsMonomialUnitary (Q : Matrix Q2 Q2 ℂ) : Prop :=
  Q ∈ unitaryGroup Q2 ℂ ∧ IsRowMonomial Q

theorem isMonomialUnitary_one : IsMonomialUnitary 1 := ⟨one_mem _, isRowMonomial_one⟩

theorem IsMonomialUnitary.mul {Q Q' : Matrix Q2 Q2 ℂ} (h : IsMonomialUnitary Q)
    (h' : IsMonomialUnitary Q') : IsMonomialUnitary (Q * Q') :=
  ⟨Submonoid.mul_mem _ h.1 h'.1, h.2.mul h'.2⟩

theorem IsMonomialUnitary.adjoint {Q : Matrix Q2 Q2 ℂ} (h : IsMonomialUnitary Q) :
    IsMonomialUnitary (star Q) :=
  ⟨Unitary.star_mem h.1, h.2.star_of_unitary h.1⟩

/-- The columns of a monomial unitary: column `j` is `Q (f j) j` times the basis vector `f j`,
for a permutation `f`, with `|Q (f j) j| = 1`. -/
theorem IsMonomialUnitary.exists_perm {Q : Matrix Q2 Q2 ℂ} (h : IsMonomialUnitary Q) :
    ∃ f : Equiv.Perm Q2, ∀ j, ‖Q (f j) j‖ = 1 ∧ ∀ m, m ≠ f j → Q m j = 0 := by
  have hs := h.adjoint.2
  choose f hf using hs
  -- `f j` is the row of the unique nonzero entry of column `j`.
  have hcol : ∀ j m, m ≠ f j → Q m j = 0 := fun j m hm => by
    have := hf j m hm
    rwa [star_apply, star_eq_zero] at this
  have hQQ : star Q * Q = 1 := (mem_unitaryGroup_iff').mp h.1
  have hnorm : ∀ j, star (Q (f j) j) * Q (f j) j = 1 := fun j => by
    have := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply, Finset.sum_eq_single (f j), Matrix.one_apply_eq] at this
    · simpa [star_apply] using this
    · intro m _ hm; rw [hcol j m hm, mul_zero]
    · simp
  have hne : ∀ j, Q (f j) j ≠ 0 := fun j h0 => by
    have := hnorm j; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hinj : Function.Injective f := fun j k hjk => by
    by_contra hne'
    have := congrFun (congrFun hQQ j) k
    rw [Matrix.one_apply_ne hne', Matrix.mul_apply, Finset.sum_eq_single (f j)] at this
    · rw [star_apply, hjk] at this
      exact mul_ne_zero (star_ne_zero.mpr (by rw [← hjk]; exact hne j)) (hne k) this
    · intro m _ hm; rw [star_apply, hcol j m hm, star_zero, zero_mul]
    · simp
  refine ⟨Equiv.ofBijective f hinj.bijective_of_finite, fun j => ⟨?_, hcol j⟩⟩
  have := hnorm j
  simp only [Equiv.ofBijective_apply]
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self] at this
  have h1 : Complex.normSq (Q (f j) j) = 1 := by exact_mod_cast this
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (Q (f j) j)]

/-! ### The equivalence relation -/

/-- The party swap if `s`, else the identity. -/
def swapIf (s : Bool) : Matrix Q2 Q2 ℂ := if s then swapGate (Fin 2) else 1

theorem swapIf_mul_kronecker (s : Bool) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    swapIf s * (A ⊗ₖ B) = (if s then B ⊗ₖ A else A ⊗ₖ B) * swapIf s := by
  cases s
  · simp [swapIf]
  · simp [swapIf, swapGate_mul_kronecker]

theorem swapGate_mul_self : swapGate (Fin 2) * swapGate (Fin 2) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [swapGate, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [Fin.sum_univ_two]

theorem swapIf_mul_swapIf (s t : Bool) : swapIf s * swapIf t = swapIf (xor s t) := by
  cases s <;> cases t <;> simp [swapIf, swapGate_mul_self]

/-- **Equivalent measurements** (`def:equivalence`, corrected): `M' = (U_A ⊗ U_B) S M Q`. -/
def BasisEquiv (M M' : Matrix Q2 Q2 ℂ) : Prop :=
  ∃ (UA UB : Matrix (Fin 2) (Fin 2) ℂ) (s : Bool) (Q : Matrix Q2 Q2 ℂ),
    UA ∈ unitaryGroup (Fin 2) ℂ ∧ UB ∈ unitaryGroup (Fin 2) ℂ ∧ IsMonomialUnitary Q ∧
      M' = (UA ⊗ₖ UB) * swapIf s * M * Q

theorem BasisEquiv.refl (M : Matrix Q2 Q2 ℂ) : BasisEquiv M M :=
  ⟨1, 1, false, 1, one_mem _, one_mem _, isMonomialUnitary_one, by simp [swapIf]⟩

theorem BasisEquiv.symm {M M' : Matrix Q2 Q2 ℂ} (h : BasisEquiv M M') : BasisEquiv M' M := by
  obtain ⟨UA, UB, s, Q, hA, hB, hQ, rfl⟩ := h
  have hAA : star UA * UA = 1 := (mem_unitaryGroup_iff').mp hA
  have hBB : star UB * UB = 1 := (mem_unitaryGroup_iff').mp hB
  have hQQ : Q * star Q = 1 := (mem_unitaryGroup_iff).mp hQ.1
  refine ⟨if s then star UB else star UA, if s then star UA else star UB, s, star Q, ?_, ?_,
    hQ.adjoint, ?_⟩
  · split_ifs <;> exact Unitary.star_mem (by assumption)
  · split_ifs <;> exact Unitary.star_mem (by assumption)
  · have hk : (if s then star UB else star UA) ⊗ₖ (if s then star UA else star UB) =
        if s then star UB ⊗ₖ star UA else star UA ⊗ₖ star UB := by split_ifs <;> rfl
    rw [hk, ← swapIf_mul_kronecker]
    simp only [Matrix.mul_assoc]
    rw [hQQ, Matrix.mul_one, ← Matrix.mul_assoc (star UA ⊗ₖ star UB), ← mul_kronecker_mul,
      hAA, hBB, one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc, swapIf_mul_swapIf]
    simp [swapIf]

theorem BasisEquiv.trans {M M' M'' : Matrix Q2 Q2 ℂ} (h : BasisEquiv M M')
    (h' : BasisEquiv M' M'') : BasisEquiv M M'' := by
  obtain ⟨UA, UB, s, Q, hA, hB, hQ, rfl⟩ := h
  obtain ⟨VA, VB, t, R, hA', hB', hR, rfl⟩ := h'
  refine ⟨VA * (if t then UB else UA), VB * (if t then UA else UB), xor t s, Q * R,
    Submonoid.mul_mem _ hA' (by split_ifs <;> assumption),
    Submonoid.mul_mem _ hB' (by split_ifs <;> assumption), hQ.mul hR, ?_⟩
  rw [mul_kronecker_mul, ← swapIf_mul_swapIf]
  have hk : (if t then UB else UA) ⊗ₖ (if t then UA else UB) =
      if t then UB ⊗ₖ UA else UA ⊗ₖ UB := by split_ifs <;> rfl
  rw [hk]
  have := swapIf_mul_kronecker t UA UB
  simp only [Matrix.mul_assoc] at this ⊢
  rw [← Matrix.mul_assoc (swapIf t) (UA ⊗ₖ UB), this]
  simp only [Matrix.mul_assoc]

theorem basisEquiv_equivalence : Equivalence BasisEquiv :=
  ⟨BasisEquiv.refl, BasisEquiv.symm, BasisEquiv.trans⟩

/-- Local unitaries give equivalent bases. -/
theorem basisEquiv_local {UA UB : Matrix (Fin 2) (Fin 2) ℂ} (hA : UA ∈ unitaryGroup (Fin 2) ℂ)
    (hB : UB ∈ unitaryGroup (Fin 2) ℂ) (M : Matrix Q2 Q2 ℂ) :
    BasisEquiv M ((UA ⊗ₖ UB) * M) :=
  ⟨UA, UB, false, 1, hA, hB, isMonomialUnitary_one, by simp [swapIf]⟩

/-- Relabelling and rephasing the columns gives an equivalent basis. -/
theorem basisEquiv_monomial {Q : Matrix Q2 Q2 ℂ} (hQ : IsMonomialUnitary Q)
    (M : Matrix Q2 Q2 ℂ) : BasisEquiv M (M * Q) :=
  ⟨1, 1, false, Q, one_mem _, one_mem _, hQ, by simp [swapIf]⟩

/-- The party swap gives an equivalent basis. -/
theorem basisEquiv_swap (M : Matrix Q2 Q2 ℂ) : BasisEquiv M (swapGate (Fin 2) * M) :=
  ⟨1, 1, true, 1, one_mem _, one_mem _, isMonomialUnitary_one, by simp [swapIf]⟩

/-! ### Reduced matrices and overlap invariants -/

/-- The coefficient matrix `V_{ab} = v(a, b)` of a two-qubit vector. -/
def coeffMat (v : Q2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => v (a, b)

/-- Alice's reduced matrix `V V†` of a (not necessarily normalized) vector. -/
def redA (v : Q2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := coeffMat v * (coeffMat v)ᴴ

/-- Bob's reduced matrix `Vᵀ (Vᵀ)†`. -/
def redB (v : Q2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (coeffMat v)ᵀ * ((coeffMat v)ᵀ)ᴴ

/-- Column `j` of `M`. -/
def colOf (M : Matrix Q2 Q2 ℂ) (j : Q2) : Q2 → ℂ := fun p => M p j

/-- `tr ρ_A(ψ_j) ρ_A(ψ_k)` for the columns of `M`. -/
def overlapA (M : Matrix Q2 Q2 ℂ) (j k : Q2) : ℂ := (redA (colOf M j) * redA (colOf M k)).trace

/-- `tr ρ_B(ψ_j) ρ_B(ψ_k)` for the columns of `M`. -/
def overlapB (M : Matrix Q2 Q2 ℂ) (j k : Q2) : ℂ := (redB (colOf M j) * redB (colOf M k)).trace

theorem coeffMat_kronecker_mulVec (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : Q2 → ℂ) :
    coeffMat ((A ⊗ₖ B) *ᵥ v) = A * coeffMat v * Bᵀ := by
  ext a b
  simp only [coeffMat, of_apply, mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply,
    transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem colOf_mul (L M : Matrix Q2 Q2 ℂ) (j : Q2) : colOf (L * M) j = L *ᵥ colOf M j := by
  ext p; simp [colOf, Matrix.mul_apply, mulVec, dotProduct]

theorem coeffMat_swap_mulVec (v : Q2 → ℂ) :
    coeffMat (swapGate (Fin 2) *ᵥ v) = (coeffMat v)ᵀ := by
  ext a b
  simp only [coeffMat, of_apply, mulVec, dotProduct, swapGate, transpose_apply,
    Fintype.sum_prod_type, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

theorem trace_conj_unitary_two {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) : (U * X * Uᴴ * (U * Y * Uᴴ)).trace = (X * Y).trace := by
  have h : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp hU
  have : U * X * Uᴴ * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, h, Matrix.one_mul]
  rw [this, trace_mul_cycle, h, Matrix.one_mul]

theorem redA_kronecker {A B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B ∈ unitaryGroup (Fin 2) ℂ)
    (v : Q2 → ℂ) : redA ((A ⊗ₖ B) *ᵥ v) = A * redA v * Aᴴ := by
  have h : Bᵀ * (Bᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      ← star_eq_conjTranspose, (mem_unitaryGroup_iff').mp hB, transpose_one]
  simp only [redA, coeffMat_kronecker_mulVec, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Bᵀ, h, Matrix.one_mul]

theorem redB_kronecker {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (v : Q2 → ℂ) : redB ((A ⊗ₖ B) *ᵥ v) = B * redB v * Bᴴ := by
  have h : Aᵀ * (Aᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      ← star_eq_conjTranspose, (mem_unitaryGroup_iff').mp hA, transpose_one]
  simp only [redB, coeffMat_kronecker_mulVec, transpose_mul, transpose_transpose,
    conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᵀ, h, Matrix.one_mul]

theorem redA_swap (v : Q2 → ℂ) : redA (swapGate (Fin 2) *ᵥ v) = redB v := by
  simp [redA, redB, coeffMat_swap_mulVec]

theorem redB_swap (v : Q2 → ℂ) : redB (swapGate (Fin 2) *ᵥ v) = redA v := by
  simp [redA, redB, coeffMat_swap_mulVec]

theorem coeffMat_smul (c : ℂ) (v : Q2 → ℂ) : coeffMat (c • v) = c • coeffMat v := by
  ext; simp [coeffMat]

theorem conj_mul_self_of_norm {c : ℂ} (hc : ‖c‖ = 1) : (starRingEnd ℂ) c * c = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num

theorem redA_smul {c : ℂ} (hc : ‖c‖ = 1) (v : Q2 → ℂ) : redA (c • v) = redA v := by
  simp [redA, coeffMat_smul, conjTranspose_smul, smul_smul, conj_mul_self_of_norm hc]

theorem redB_smul {c : ℂ} (hc : ‖c‖ = 1) (v : Q2 → ℂ) : redB (c • v) = redB v := by
  simp [redB, coeffMat_smul, conjTranspose_smul, transpose_smul, smul_smul,
    conj_mul_self_of_norm hc]

theorem overlapA_kronecker {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) (M : Matrix Q2 Q2 ℂ) (j k : Q2) :
    overlapA ((A ⊗ₖ B) * M) j k = overlapA M j k := by
  simp only [overlapA, colOf_mul, redA_kronecker hB, trace_conj_unitary_two hA]

theorem overlapB_kronecker {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) (M : Matrix Q2 Q2 ℂ) (j k : Q2) :
    overlapB ((A ⊗ₖ B) * M) j k = overlapB M j k := by
  simp only [overlapB, colOf_mul, redB_kronecker hA, trace_conj_unitary_two hB]

theorem overlapA_swap (M : Matrix Q2 Q2 ℂ) (j k : Q2) :
    overlapA (swapGate (Fin 2) * M) j k = overlapB M j k := by
  simp only [overlapA, overlapB, colOf_mul, redA_swap]

theorem overlapB_swap (M : Matrix Q2 Q2 ℂ) (j k : Q2) :
    overlapB (swapGate (Fin 2) * M) j k = overlapA M j k := by
  simp only [overlapA, overlapB, colOf_mul, redB_swap]

theorem colOf_mul_monomial {Q : Matrix Q2 Q2 ℂ} {f : Equiv.Perm Q2}
    (hf : ∀ j, ‖Q (f j) j‖ = 1 ∧ ∀ m, m ≠ f j → Q m j = 0) (M : Matrix Q2 Q2 ℂ) (j : Q2) :
    colOf (M * Q) j = Q (f j) j • colOf M (f j) := by
  ext p
  simp only [colOf, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (f j)]
  · ring
  · intro m _ hm; rw [(hf j).2 m hm, mul_zero]
  · simp

theorem overlapA_monomial {Q : Matrix Q2 Q2 ℂ} {f : Equiv.Perm Q2}
    (hf : ∀ j, ‖Q (f j) j‖ = 1 ∧ ∀ m, m ≠ f j → Q m j = 0) (M : Matrix Q2 Q2 ℂ) (j k : Q2) :
    overlapA (M * Q) j k = overlapA M (f j) (f k) := by
  simp only [overlapA, colOf_mul_monomial hf, redA_smul (hf _).1]

theorem overlapB_monomial {Q : Matrix Q2 Q2 ℂ} {f : Equiv.Perm Q2}
    (hf : ∀ j, ‖Q (f j) j‖ = 1 ∧ ∀ m, m ≠ f j → Q m j = 0) (M : Matrix Q2 Q2 ℂ) (j k : Q2) :
    overlapB (M * Q) j k = overlapB M (f j) (f k) := by
  simp only [overlapB, colOf_mul_monomial hf, redB_smul (hf _).1]

/-- The power sums `∑_{j,k} (tr ρ_A(ψ_j) ρ_A(ψ_k))^n + ∑_{j,k} (tr ρ_B(ψ_j) ρ_B(ψ_k))^n`. -/
def blochPowerSum (M : Matrix Q2 Q2 ℂ) (n : ℕ) : ℂ :=
  ∑ j, ∑ k, overlapA M j k ^ n + ∑ j, ∑ k, overlapB M j k ^ n

theorem blochPowerSum_kronecker {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) (hB : B ∈ unitaryGroup (Fin 2) ℂ) (M : Matrix Q2 Q2 ℂ)
    (n : ℕ) : blochPowerSum ((A ⊗ₖ B) * M) n = blochPowerSum M n := by
  simp only [blochPowerSum, overlapA_kronecker hA hB, overlapB_kronecker hA hB]

theorem blochPowerSum_swapIf (s : Bool) (M : Matrix Q2 Q2 ℂ) (n : ℕ) :
    blochPowerSum (swapIf s * M) n = blochPowerSum M n := by
  cases s
  · simp [swapIf]
  · simp only [blochPowerSum, swapIf, ite_true, overlapA_swap, overlapB_swap]
    ring

theorem blochPowerSum_monomial {Q : Matrix Q2 Q2 ℂ} (hQ : IsMonomialUnitary Q)
    (M : Matrix Q2 Q2 ℂ) (n : ℕ) : blochPowerSum (M * Q) n = blochPowerSum M n := by
  obtain ⟨f, hf⟩ := hQ.exists_perm
  have key : ∀ g : Q2 → Q2 → ℂ, ∑ j, ∑ k, g (f j) (f k) = ∑ j, ∑ k, g j k := fun g => by
    rw [← Equiv.sum_comp f (fun j => ∑ k, g j k)]
    exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp f (g (f j))
  simp only [blochPowerSum, overlapA_monomial hf, overlapB_monomial hf]
  rw [key (fun j k => overlapA M j k ^ n), key (fun j k => overlapB M j k ^ n)]

/-- **The Bloch-overlap power sums are invariants** of `def:equivalence`. -/
theorem BasisEquiv.blochPowerSum_eq {M M' : Matrix Q2 Q2 ℂ} (h : BasisEquiv M M') (n : ℕ) :
    blochPowerSum M' n = blochPowerSum M n := by
  obtain ⟨UA, UB, s, Q, hA, hB, hQ, rfl⟩ := h
  rw [blochPowerSum_monomial hQ, Matrix.mul_assoc, blochPowerSum_kronecker hA hB,
    blochPowerSum_swapIf]

end NLQC.Core
