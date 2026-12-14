module

public import NLQC.Math.Spectrum

@[expose] public section

/-!
# Gonzales–Chitambar, Section V.C: the Schmidt-weight bound
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix

/-- The phase of `U_c` on `|a b⟩`: `1` for `a = 0` and `z_b` for `a = 1`. -/
def branchPhase {s : ℕ} (z : Fin s → ℂ) (a : Fin 2) (b : Fin s) : ℂ :=
  if a = 0 then 1 else z b

@[simp] theorem branchPhase_zero {s : ℕ} (z : Fin s → ℂ) (b : Fin s) : branchPhase z 0 b = 1 := rfl

@[simp] theorem branchPhase_one {s : ℕ} (z : Fin s → ℂ) (b : Fin s) : branchPhase z 1 b = z b := rfl

section Helpers

variable {n : Type*} [Fintype n]

theorem dotProduct_star_eq_sum (w : n → ℂ) : w ⬝ᵥ star w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.mul_conj', Complex.ofReal_sum,
    Complex.ofReal_pow]

theorem star_dotProduct_eq_sum (w : n → ℂ) : star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, dotProduct_star_eq_sum]

/-- `(x A) · (B y) = x · (A B y)`. -/
theorem vecMul_dotProduct_mulVec {l m o : Type*} [Fintype l] [Fintype m] [Fintype o]
    (x : l → ℂ) (A : Matrix l m ℂ) (B : Matrix m o ℂ) (y : o → ℂ) :
    (x ᵥ* A) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ (A * B) *ᵥ y := by
  rw [dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul]

/-- `w · (p p†) w̄ = |w · p|²`. -/
theorem dotProduct_vecMulVec_mulVec (w p : n → ℂ) :
    w ⬝ᵥ vecMulVec p (star p) *ᵥ star w = ((‖w ⬝ᵥ p‖ ^ 2 : ℝ) : ℂ) := by
  have : w ⬝ᵥ vecMulVec p (star p) *ᵥ star w = (w ⬝ᵥ p) * star (w ⬝ᵥ p) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, star_sum,
      star_mul', Pi.star_apply]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
  rw [this, RCLike.star_def, Complex.mul_conj']
  push_cast
  rfl

/-- Rows of a matrix with orthonormal rows have unit norm. -/
theorem sum_norm_sq_row_eq_one [DecidableEq n] {V : Matrix n n ℂ} (hV : V * Vᴴ = 1) (b : n) :
    ∑ l, ‖V b l‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hV b) b
  rw [Matrix.mul_apply, one_apply_eq] at h
  simp only [conjTranspose_apply, RCLike.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

end Helpers

section Core

variable {X Y ρA ρB : Type*} [Fintype X] [Fintype Y] [Fintype ρA] [Fintype ρB]
  [DecidableEq ρA] [DecidableEq ρB] {s : ℕ}

/-- `∑ₓ (Aₓ P)ᴴ (Aₓ Q) = Pᴴ (∑ₓ Aₓᴴ Aₓ) Q`. -/
theorem sum_conjTranspose_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : X → Matrix n m ℂ) (P Q : Matrix m p ℂ) :
    ∑ x, (A x * P)ᴴ * (A x * Q) = Pᴴ * ((∑ x, (A x)ᴴ * A x) * Q) := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The data of an exact implementation of `U_c`, in matrix form. -/
structure BranchData (R : Matrix ρA ρB ℂ) (α : X → Fin 2 → Matrix (Fin 2) ρA ℂ)
    (β : Y → Fin s → Matrix (Fin s) ρB ℂ) (c : X → Y → ℂ)
    (W : X → Y → Matrix (Fin 2) (Fin 2) ℂ) (V : X → Y → Matrix (Fin s) (Fin s) ℂ)
    (z : Fin s → ℂ) : Prop where
  α_complete : ∀ a, ∑ x, (α x a)ᴴ * α x a = 1
  β_complete : ∀ b, ∑ y, (β y b)ᴴ * β y b = 1
  W_unitary : ∀ x y, W x y * (W x y)ᴴ = 1
  V_unitary : ∀ x y, V x y * (V x y)ᴴ = 1
  c_sum : ∑ x, ∑ y, ‖c x y‖ ^ 2 ≤ 1
  z_norm : ∀ b, ‖z b‖ = 1
  z_injective : Function.Injective z
  branch : ∀ x y a b k l, (α x a * R * (β y b)ᵀ) k l =
    c x y * branchPhase z a b * star (W x y a k) * star (V x y b l)

variable {R : Matrix ρA ρB ℂ} {α : X → Fin 2 → Matrix (Fin 2) ρA ℂ}
  {β : Y → Fin s → Matrix (Fin s) ρB ℂ} {c : X → Y → ℂ}
  {W : X → Y → Matrix (Fin 2) (Fin 2) ℂ} {V : X → Y → Matrix (Fin s) (Fin s) ℂ}
  {z : Fin s → ℂ}

namespace BranchData

variable (h : BranchData R α β c W V z)
include h

/-- Bob's Gram block, computed through Alice's input `a` [GC, Eq. (73)]. -/
theorem gram_apply (y : Y) (a : Fin 2) (b b' : Fin s) (l l' : Fin s) :
    ((R * (β y b)ᵀ)ᴴ * (R * (β y b')ᵀ)) l l' =
      star (branchPhase z a b) * branchPhase z a b' *
        ∑ x, ((‖c x y‖ ^ 2 : ℝ) : ℂ) * (V x y b l * star (V x y b' l')) := by
  have hsum := sum_conjTranspose_mul (fun x => α x a) (R * (β y b)ᵀ) (R * (β y b')ᵀ)
  rw [h.α_complete a, Matrix.one_mul] at hsum
  rw [← hsum, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hW : ∑ k, W x y a k * star (W x y a k) = 1 := by
    have := congrFun (congrFun (h.W_unitary x y) a) a
    rwa [Matrix.mul_apply, one_apply_eq] at this
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, ← Matrix.mul_assoc, h.branch]
  have hc : star (c x y) * c x y = ((‖c x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
  calc ∑ k, star (c x y * branchPhase z a b * star (W x y a k) * star (V x y b l)) *
        (c x y * branchPhase z a b' * star (W x y a k) * star (V x y b' l'))
      = (star (c x y) * c x y) * (star (branchPhase z a b) * branchPhase z a b') *
          (V x y b l * star (V x y b' l')) * ∑ k, W x y a k * star (W x y a k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [star_mul', star_star]
        ring
    _ = _ := by rw [hW, hc]; ring

/-- Off-diagonal Gram blocks vanish [GC, Eq. (75)]. -/
theorem gram_eq_zero (y : Y) {b b' : Fin s} (hbb : b ≠ b') :
    (R * (β y b)ᵀ)ᴴ * (R * (β y b')ᵀ) = 0 := by
  ext l l'
  set T := ∑ x, ((‖c x y‖ ^ 2 : ℝ) : ℂ) * (V x y b l * star (V x y b' l'))
  have h0 := h.gram_apply y 0 b b' l l'
  have h1 := h.gram_apply y 1 b b' l l'
  simp only [branchPhase_zero, branchPhase_one, star_one, one_mul] at h0 h1
  rw [h0] at h1
  have hz : star (z b) * z b' ≠ 1 := by
    intro hz1
    apply hbb
    apply h.z_injective
    have hzz : z b * star (z b) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', h.z_norm b]; norm_num
    calc z b = z b * (star (z b) * z b') := by rw [hz1, mul_one]
      _ = (z b * star (z b)) * z b' := by ring
      _ = z b' := by rw [hzz, one_mul]
  have hT : T = 0 := by
    have : (1 - star (z b) * z b') * T = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hz))
  rw [h0, Matrix.zero_apply]
  exact hT

/-- Diagonal Gram blocks [GC, Eq. (73) with `k = k'`]. -/
theorem gram_self (y : Y) (b : Fin s) :
    (R * (β y b)ᵀ)ᴴ * (R * (β y b)ᵀ) =
      ∑ x, ((‖c x y‖ ^ 2 : ℝ) : ℂ) • vecMulVec (V x y b) (star (V x y b)) := by
  ext l l'
  rw [h.gram_apply y 0 b b l l', Matrix.sum_apply]
  simp [branchPhase, vecMulVec_apply]

/-- For one Bob outcome `y` and a unit vector `u`, the weight that `u† R`
leaves on Bob's inputs is at most the outcome probability `∑ₓ |c_{xy}|²`. -/
theorem sum_norm_sq_le (y : Y) (u : ρA → ℂ) (hu : ∑ r, ‖u r‖ ^ 2 = 1) :
    ∑ b, ∑ l, ‖(star u ᵥ* (R * (β y b)ᵀ)) l‖ ^ 2 ≤ ∑ x, ‖c x y‖ ^ 2 := by
  set Yb := fun b => R * (β y b)ᵀ
  set w := fun b => star u ᵥ* Yb b
  set S := ∑ b, ∑ l, ‖w b l‖ ^ 2
  set p := ∑ x, ‖c x y‖ ^ 2
  set v : ρA → ℂ := ∑ b, Yb b *ᵥ star (w b)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `⟨u, v⟩ = S`
  have huv : star u ⬝ᵥ v = (S : ℂ) := by
    simp only [v, dotProduct_sum, dotProduct_mulVec]
    rw [show (S : ℂ) = ∑ b, ((∑ l, ‖w b l‖ ^ 2 : ℝ) : ℂ) by simp only [S, Complex.ofReal_sum]]
    exact Finset.sum_congr rfl fun b _ => dotProduct_star_eq_sum (w b)
  -- `‖v‖² ≤ p S`
  have hvv : star v ⬝ᵥ v = ∑ b, w b ⬝ᵥ ((Yb b)ᴴ * Yb b) *ᵥ star (w b) := by
    simp only [v, star_sum, sum_dotProduct, dotProduct_sum, star_mulVec, star_star,
      vecMul_dotProduct_mulVec]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · intro b' _ hb'
      rw [h.gram_eq_zero y hb', zero_mulVec, dotProduct_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hterm : ∀ b, w b ⬝ᵥ ((Yb b)ᴴ * Yb b) *ᵥ star (w b) =
      ((∑ x, ‖c x y‖ ^ 2 * ‖w b ⬝ᵥ V x y b‖ ^ 2 : ℝ) : ℂ) := by
    intro b
    simp only [Yb, h.gram_self y b, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
      dotProduct_vecMulVec_mulVec, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
  have hvle : ∑ r, ‖v r‖ ^ 2 ≤ p * S := by
    have hv : ((∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) =
        ((∑ b, ∑ x, ‖c x y‖ ^ 2 * ‖w b ⬝ᵥ V x y b‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_dotProduct_eq_sum, hvv, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ => hterm b
    rw [Complex.ofReal_injective hv]
    calc ∑ b, ∑ x, ‖c x y‖ ^ 2 * ‖w b ⬝ᵥ V x y b‖ ^ 2
        ≤ ∑ b, ∑ x, ‖c x y‖ ^ 2 * ∑ l, ‖w b l‖ ^ 2 := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hcs := NLQC.Math.norm_dotProduct_star_sq_le (w b) (star (V x y b))
          simp only [star_star, Pi.star_apply, norm_star,
            sum_norm_sq_row_eq_one (h.V_unitary x y) b, mul_one] at hcs
          exact hcs
      _ = p * S := by
          simp only [S, p, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  -- Cauchy–Schwarz: `S² ≤ ‖v‖² ‖u‖² ≤ p S`.
  have hcs := NLQC.Math.norm_dotProduct_star_sq_le v u
  rw [hu, mul_one, dotProduct_comm, huv, Complex.norm_real, Real.norm_of_nonneg hS0] at hcs
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Bob's completeness: `‖u† R‖² = ∑_y ‖u† R βᵀ_b‖²` for each input `b`. -/
theorem sum_norm_sq_eq (u : ρA → ℂ) (b : Fin s) :
    ∑ y, ∑ l, ‖(star u ᵥ* (R * (β y b)ᵀ)) l‖ ^ 2 = ∑ r, ‖(star u ᵥ* R) r‖ ^ 2 := by
  set zz := star u ᵥ* R
  have hw : ∀ y, star u ᵥ* (R * (β y b)ᵀ) = β y b *ᵥ zz := by
    intro y; rw [← vecMul_vecMul, vecMul_transpose]
  have key : ∀ y, ((∑ l, ‖(β y b *ᵥ zz) l‖ ^ 2 : ℝ) : ℂ) =
      star zz ⬝ᵥ ((β y b)ᴴ * β y b) *ᵥ zz := by
    intro y; rw [← star_dotProduct_eq_sum, star_mulVec, vecMul_dotProduct_mulVec]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [hw, key]
  rw [← dotProduct_sum, ← sum_mulVec, h.β_complete b, one_mulVec, star_dotProduct_eq_sum]

/-- **Every Schmidt weight is at most `1/s`.** For each unit vector `u`,
`re (u† R Rᴴ u) ≤ 1/s`. -/
theorem re_quadratic_le (hs : 0 < s) (u : ρA → ℂ) (hu : ∑ r, ‖u r‖ ^ 2 = 1) :
    RCLike.re (star u ⬝ᵥ (R * Rᴴ) *ᵥ u) ≤ 1 / s := by
  set zz := star u ᵥ* R
  have hq : star u ⬝ᵥ (R * Rᴴ) *ᵥ u = ((∑ r, ‖zz r‖ ^ 2 : ℝ) : ℂ) := by
    rw [← vecMul_dotProduct_mulVec, ← star_star u, ← star_vecMul, star_star,
      dotProduct_star_eq_sum]
  rw [hq, RCLike.re_to_complex, Complex.ofReal_re]
  have hsum : (s : ℝ) * ∑ r, ‖zz r‖ ^ 2 ≤ 1 := by
    calc (s : ℝ) * ∑ r, ‖zz r‖ ^ 2 = ∑ b : Fin s, ∑ r, ‖zz r‖ ^ 2 := by simp
      _ = ∑ y, ∑ b, ∑ l, ‖(star u ᵥ* (R * (β y b)ᵀ)) l‖ ^ 2 := by
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (h.sum_norm_sq_eq u b).symm
      _ ≤ ∑ y, ∑ x, ‖c x y‖ ^ 2 := Finset.sum_le_sum fun y _ => h.sum_norm_sq_le y u hu
      _ ≤ 1 := by rw [Finset.sum_comm]; exact h.c_sum
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ hs']
  linarith

end BranchData

end Core

end NLQC.Papers.GonzalesChitambar
