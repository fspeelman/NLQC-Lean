module

public import NLQC.Core.Protocols.DiagonalPhase
public import NLQC.Core.Protocols.LOSCC

@[expose] public section

/-!
# Hermitian involutions, involution rotations, and controlled gates

Shared algebraic primitives used across NLQC protocol constructions:
* `IsHermitianInvolution` and `cosSinRotation` / `involutionRotation` laws;
* sign transport `involutionRotation_mul_of_sign`;
* block-controlled unitaries `controlledGate P V = ∑ x, P_x ⊗ V_x`;
* resource-insertion Kraus slice identities (`kronecker_mul_insertResource`).
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.ClassicalCommunication
open scoped Kronecker

section Algebra

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A Hermitian involution. -/
structure IsHermitianInvolution (A : Matrix n n ℂ) : Prop where
  isHermitian : A.IsHermitian
  mul_self : A * A = 1

theorem IsHermitianInvolution.mem_unitaryGroup {A : Matrix n n ℂ}
    (hA : IsHermitianInvolution A) : A ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hA.isHermitian.eq, hA.mul_self]

theorem IsHermitianInvolution.kronecker {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : IsHermitianInvolution A) (hB : IsHermitianInvolution B) :
    IsHermitianInvolution (A ⊗ₖ B) where
  isHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hA.isHermitian.eq, hB.isHermitian.eq]
  mul_self := by rw [← mul_kronecker_mul, hA.mul_self, hB.mul_self, one_kronecker_one]

theorem IsHermitianInvolution.one : IsHermitianInvolution (1 : Matrix n n ℂ) where
  isHermitian := isHermitian_one
  mul_self := Matrix.one_mul 1

theorem IsHermitianInvolution.neg {A : Matrix n n ℂ} (hA : IsHermitianInvolution A) :
    IsHermitianInvolution (-A) where
  isHermitian := hA.isHermitian.neg
  mul_self := by rw [neg_mul_neg, hA.mul_self]

/-- `cos β • I + i sin β • T`, written with `c = cos β` and `s = sin β`. -/
noncomputable def cosSinRotation (T : Matrix n n ℂ) (c s : ℝ) : Matrix n n ℂ :=
  (c : ℂ) • 1 + (I * s) • T

theorem cosSinRotation_mem_unitaryGroup {T : Matrix n n ℂ} (hT : IsHermitianInvolution T)
    {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : cosSinRotation T c s ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, cosSinRotation]
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hT.isHermitian.eq,
    add_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hT.mul_self]
  have hc : star (c : ℂ) = c := Complex.conj_ofReal c
  have hs : star (I * (s : ℂ)) = -(I * s) := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hc, hs]
  have h' : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast h
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination (norm := module) h' • (1 : Matrix n n ℂ) -
    (((s : ℂ) ^ 2) • (hI • (1 : Matrix n n ℂ)))

omit [Fintype n] in
theorem involutionRotation_eq_cosSinRotation (T : Matrix n n ℂ) (β : ℝ) :
    involutionRotation T β = cosSinRotation T (Real.cos β) (Real.sin β) :=
  involutionRotation_eq_cos_sin T β

theorem involutionRotation_mul {T : Matrix n n ℂ} (hT : T * T = 1) (a b : ℝ) :
    involutionRotation T a * involutionRotation T b = involutionRotation T (a + b) := by
  simp only [involutionRotation_eq_cos_sin, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hT, smul_smul, Real.cos_add, Real.sin_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  split_ifs
  · ring_nf; simp only [I_sq]; ring
  · ring_nf

omit [Fintype n] in
theorem involutionRotation_zero (T : Matrix n n ℂ) : involutionRotation T 0 = 1 := by
  simp [involutionRotation_eq_cos_sin]

omit [Fintype n] in
theorem involutionRotation_add_int_mul_two_pi (T : Matrix n n ℂ) (x : ℝ) (q : ℤ) :
    involutionRotation T (x + q * (2 * Real.pi)) = involutionRotation T x := by
  rw [involutionRotation_eq_cos_sin, involutionRotation_eq_cos_sin, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

omit [Fintype n] in
theorem involutionRotation_add_int_mul_pi (T : Matrix n n ℂ) (x : ℝ) (k : ℤ) :
    involutionRotation T (x + k * Real.pi) = ((-1 : ℂ) ^ k) • involutionRotation T x := by
  simp only [involutionRotation_eq_cos_sin, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast
  ring

theorem cosSinRotation_mem_unitaryGroup_of {T : Matrix n n ℂ} (hT : IsHermitianInvolution T)
    (β : ℝ) : involutionRotation T β ∈ unitaryGroup n ℂ := by
  rw [involutionRotation_eq_cosSinRotation]
  exact cosSinRotation_mem_unitaryGroup hT (by rw [add_comm]; exact Real.sin_sq_add_cos_sq β)

theorem commute_involutionRotation_of_commute {X T : Matrix n n ℂ} (h : Commute X T) (β : ℝ) :
    Commute X (involutionRotation T β) := by
  rw [involutionRotation_eq_cosSinRotation, cosSinRotation]
  exact ((Commute.one_right X).smul_right _).add_right (h.smul_right _)

theorem commute_involutionRotation {T T' : Matrix n n ℂ} (h : Commute T T') (β β' : ℝ) :
    Commute (involutionRotation T β) (involutionRotation T' β') := by
  refine commute_involutionRotation_of_commute ?_ β'
  rw [involutionRotation_eq_cosSinRotation, cosSinRotation]
  exact ((Commute.one_left T').smul_left _).add_left (h.smul_left _)

/-- **Sign transport.** If `T B = σ B T` with `σ = ±1`, then
`exp(iσφ T) B = B exp(iφ T)`. -/
theorem involutionRotation_mul_of_sign {T B : Matrix n n ℂ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : T * B = (σ : ℂ) • (B * T)) (φ : ℝ) :
    involutionRotation T (σ * φ) * B = B * involutionRotation T φ := by
  rcases hσ with rfl | rfl
  · rw [Complex.ofReal_one, one_smul] at h
    rw [one_mul]
    exact (commute_involutionRotation_of_commute (Commute.symm h) φ).eq.symm
  · simp only [involutionRotation_eq_cos_sin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h, neg_one_mul, Real.cos_neg,
      Real.sin_neg, smul_smul]
    push_cast
    congr 1
    congr 1
    ring

theorem noncommProd_signed_mul {J : Type*} [DecidableEq J] (s : Finset J)
    (T : J → Matrix n n ℂ) (σ : J → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (φ : J → ℝ)
    (c₁ c₂) {B : Matrix n n ℂ} (h : ∀ j, T j * B = (σ j : ℂ) • (B * T j)) :
    s.noncommProd (fun j => involutionRotation (T j) (σ j * φ j)) c₁ * B =
      B * s.noncommProd (fun j => involutionRotation (T j) (φ j)) c₂ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Matrix.mul_assoc,
      ih (c₁.mono fun _ => Finset.mem_insert_of_mem) (c₂.mono fun _ => Finset.mem_insert_of_mem),
      ← Matrix.mul_assoc, involutionRotation_mul_of_sign (hσ a) (h a), Matrix.mul_assoc]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- Restricting a Kronecker product to fixed second indices. -/
theorem kronecker_submatrix_snd {n' m' : Type*} (X : Matrix n n' ℂ) (Y : Matrix m m' ℂ)
    (i : m) (r : m') :
    (X ⊗ₖ Y).submatrix (fun a => (a, i)) (fun a => (a, r)) = Y i r • X := by
  ext a b
  simp [mul_comm]

omit [Fintype n] [Fintype m] in
theorem one_submatrix_snd (i r : m) :
    (1 : Matrix (n × m) (n × m) ℂ).submatrix (fun a => (a, i)) (fun a => (a, r)) =
      (if i = r then (1 : ℂ) else 0) • 1 := by
  ext a b
  by_cases h : i = r <;> by_cases h' : a = b <;> simp [h, h']

omit [DecidableEq n] [DecidableEq m] in
/-- Summing the Kraus operators of row slices recovers `Wᴴ W`. -/
theorem sum_conjTranspose_rowSlice (W : Matrix (n × m) (n × m) ℂ) :
    ∑ i, (W.submatrix (fun a => (a, i)) id)ᴴ * W.submatrix (fun a => (a, i)) id = Wᴴ * W := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

end Algebra

section Kronecker

variable {l m n p : Type*}

theorem sub_kronecker' (A₁ A₂ : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

theorem kronecker_sub' (A : Matrix l m ℂ) (B₁ B₂ : Matrix n p ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

end Kronecker

section Resource

variable {ιA ιB ρA ρB : Type*} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

omit [DecidableEq ρA] [DecidableEq ρB] in
/-- Applying local Kraus operators to an inserted resource: the result is the
resource-weighted sum of the Kraus slices. -/
theorem kronecker_mul_insertResource (K : Matrix ιA (ιA × ρA) ℂ) (L : Matrix ιB (ιB × ρB) ℂ)
    (η : ρA × ρB → ℂ) :
    (K ⊗ₖ L) * insertResource ιA ιB η =
      ∑ r, ∑ s, η (r, s) •
        (K.submatrix id (fun a => (a, r)) ⊗ₖ L.submatrix id (fun b => (b, s))) := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, insertResource_apply,
    Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, id, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun s _ => by ring

end Resource

section Controlled

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]

/-- The controlled gate `C = ∑ x, P_x ⊗ V_x`. -/
def controlledGate (P : ProjectiveResolution ι α) (V : ι → Matrix β β ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  ∑ x, P.proj x ⊗ₖ V x

/-- A projective resolution of a nonzero space has a sector. -/
theorem ProjectiveResolution.nonempty_index [Nonempty α] (P : ProjectiveResolution ι α) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := P.sum_proj
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

end Controlled

end NLQC.Core
