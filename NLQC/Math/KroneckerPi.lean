module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-!
# Kronecker products of dependent families and slot sums

For a finite index type `L` and matrices `M a : Matrix (m a) (n a) R`,
`kroneckerPi M` is the tensor product `⊗_a M a`, a matrix indexed by the
dependent function types `∀ a, m a` and `∀ a, n a`. The square,
non-dependent version is `NLQC.Math.piKron`.

* `kroneckerPi_mul`, `kroneckerPi_one`, `conjTranspose_kroneckerPi`,
  `kroneckerPi_mem_unitaryGroup`, `sum_kroneckerPi`: the mixed-product rule and
  its consequences.
* `sum_mul_mul_eq_zero_of_line`: a function whose weighted sums along every
  line in direction `a` vanish is orthogonal to `w (r a) C r` whenever `C` does
  not depend on the coordinate `a`.
* `sum_mul_prod_ite_add`: contraction of a centered function with a product of
  functionals `α_a δ_{x_a} + β_a w_a` only sees the point evaluation.
-/

namespace NLQC.Math

open Matrix

section KroneckerPi

variable {L : Type*} [Fintype L]
variable {m n p : L → Type*} {R : Type*}

/-- The tensor product `⊗_a M a` of a finite dependent family of matrices. -/
def kroneckerPi [CommMonoid R] (M : ∀ a, Matrix (m a) (n a) R) :
    Matrix (∀ a, m a) (∀ a, n a) R :=
  Matrix.of fun i j => ∏ a, M a (i a) (j a)

@[simp] theorem kroneckerPi_apply [CommMonoid R] (M : ∀ a, Matrix (m a) (n a) R)
    (i : ∀ a, m a) (j : ∀ a, n a) : kroneckerPi M i j = ∏ a, M a (i a) (j a) := rfl

/-- The mixed-product rule `(⊗ M_a)(⊗ N_a) = ⊗ (M_a N_a)`. -/
theorem kroneckerPi_mul [CommSemiring R] [DecidableEq L] [∀ a, Fintype (n a)]
    (M : ∀ a, Matrix (m a) (n a) R) (N : ∀ a, Matrix (n a) (p a) R) :
    kroneckerPi M * kroneckerPi N = kroneckerPi fun a => M a * N a := by
  ext i j
  simp only [Matrix.mul_apply, kroneckerPi_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun a k => M a (i a) k * N a k (j a))).symm

theorem kroneckerPi_one [CommSemiring R] [∀ a, DecidableEq (m a)] [DecidableEq (∀ a, m a)] :
    kroneckerPi (fun a => (1 : Matrix (m a) (m a) R)) = 1 := by
  ext i j
  simp only [kroneckerPi_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

theorem conjTranspose_kroneckerPi [CommSemiring R] [StarRing R]
    (M : ∀ a, Matrix (m a) (n a) R) :
    (kroneckerPi M)ᴴ = kroneckerPi fun a => (M a)ᴴ := by
  ext i j
  simp [kroneckerPi_apply, Matrix.conjTranspose_apply, star_prod]

theorem kroneckerPi_smul [CommSemiring R] (c : L → R) (M : ∀ a, Matrix (m a) (n a) R) :
    kroneckerPi (fun a => c a • M a) = (∏ a, c a) • kroneckerPi M := by
  ext i j
  simp [kroneckerPi_apply, Finset.prod_mul_distrib]

/-- Summing a tensor product over independent labels in every factor. -/
theorem sum_kroneckerPi [CommSemiring R] [DecidableEq L] {τ : L → Type*} [∀ a, Fintype (τ a)]
    (M : ∀ a, τ a → Matrix (m a) (n a) R) :
    ∑ y : (∀ a, τ a), kroneckerPi (fun a => M a (y a)) = kroneckerPi fun a => ∑ t, M a t := by
  ext i j
  simp only [Matrix.sum_apply, kroneckerPi_apply]
  exact (Fintype.prod_sum (fun a t => M a t (i a) (j a))).symm

/-- A tensor product of unitaries is unitary. -/
theorem kroneckerPi_mem_unitaryGroup [CommRing R] [StarRing R] [DecidableEq L]
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] {M : ∀ a, Matrix (m a) (m a) R}
    (hM : ∀ a, M a ∈ unitaryGroup (m a) R) : kroneckerPi M ∈ unitaryGroup (∀ a, m a) R := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kroneckerPi,
    kroneckerPi_mul]
  have h : ∀ a, (M a)ᴴ * M a = 1 := fun a => by
    have := mem_unitaryGroup_iff'.mp (hM a)
    rwa [star_eq_conjTranspose] at this
  simp only [h]
  exact kroneckerPi_one

end KroneckerPi

section Slots

variable {L : Type*} [Fintype L] [DecidableEq L] {ρ : L → Type*} [∀ a, Fintype (ρ a)]
variable {R : Type*} [CommSemiring R]

omit [Fintype L] [∀ a, Fintype (ρ a)] in
/-- Splitting off the coordinate `a`: `(y, rest) ↦ update r₀ a y` is the inverse of
`Equiv.piSplitAt`, for every `r₀` with the given remaining coordinates. -/
theorem piSplitAt_symm_eq_update (a : L) (y y₀ : ρ a) (f : ∀ j : {j // j ≠ a}, ρ j) :
    (Equiv.piSplitAt a ρ).symm (y, f) =
      Function.update ((Equiv.piSplitAt a ρ).symm (y₀, f)) a y := by
  funext j
  by_cases h : j = a
  · subst h
    simp
  · simp [Equiv.piSplitAt_symm_apply, h]

/-- **Line sums.** If every weighted line sum of `H` in direction `a` vanishes and
`C` does not depend on the coordinate `a`, then `∑ r, w (r a) C r H r = 0`. -/
theorem sum_mul_mul_eq_zero_of_line (a : L) (w : ρ a → R) (C H : (∀ b, ρ b) → R)
    (hC : ∀ r y, C (Function.update r a y) = C r)
    (hH : ∀ r, ∑ y, w y * H (Function.update r a y) = 0) :
    ∑ r, w (r a) * C r * H r = 0 := by
  rw [← (Equiv.piSplitAt a ρ).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  rcases isEmpty_or_nonempty (ρ a) with he | ⟨⟨y₀⟩⟩
  · simp
  set r₀ := (Equiv.piSplitAt a ρ).symm (y₀, f)
  have h : ∀ y, w ((Equiv.piSplitAt a ρ).symm (y, f) a) * C ((Equiv.piSplitAt a ρ).symm (y, f)) *
      H ((Equiv.piSplitAt a ρ).symm (y, f)) = C r₀ * (w y * H (Function.update r₀ a y)) := by
    intro y
    rw [piSplitAt_symm_eq_update a y y₀ f, hC, Function.update_self]
    ring
  simp only [h, ← Finset.mul_sum, hH, mul_zero]

omit [∀ a, Fintype (ρ a)] in
/-- A product over all coordinates evaluated at `update r a y` splits off the
factor at `a`. -/
theorem prod_update_eq_mul_prod_erase {M : Type*} [CommMonoid M] (f : ∀ a, ρ a → M)
    (r : ∀ b, ρ b) (a : L) (y : ρ a) :
    ∏ b, f b (Function.update r a y b) = f a y * ∏ b ∈ Finset.univ.erase a, f b (r b) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

omit [∀ a, Fintype (ρ a)] in
theorem prod_erase_update {M : Type*} [CommMonoid M] (f : ∀ a, ρ a → M)
    (r : ∀ b, ρ b) (a : L) (y : ρ a) :
    ∏ b ∈ Finset.univ.erase a, f b (Function.update r a y b) =
      ∏ b ∈ Finset.univ.erase a, f b (r b) :=
  Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

/-- **Contraction with a product of functionals.** Let every weighted line sum of
`H` vanish. Contracting `H` with `⊗_a (α_a δ_{x_a} + β_a w_a)` gives `H(x) ∏ α_a`. -/
theorem sum_mul_prod_ite_add (x : ∀ a, ρ a) (w : ∀ a, ρ a → R) (α β : L → R)
    (H : (∀ b, ρ b) → R) (hH : ∀ a r, ∑ y, w a y * H (Function.update r a y) = 0)
    [∀ a, DecidableEq (ρ a)] :
    ∑ r, H r * ∏ a, ((if r a = x a then α a else 0) + β a * w a (r a)) =
      H x * ∏ a, α a := by
  classical
  set F : (∀ b, ρ b) → ∀ a, Bool → R := fun r a b =>
    if b then β a * w a (r a) else (if r a = x a then α a else 0)
  have hexp : ∀ r, ∏ a, ((if r a = x a then α a else 0) + β a * w a (r a)) =
      ∑ s : L → Bool, ∏ a, F r a (s a) := by
    intro r
    rw [← Fintype.prod_sum (fun a b => F r a b)]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp [F, add_comm]
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single (fun _ => false)]
  · have hpt : ∀ r, ∏ a, F r a false = if r = x then ∏ a, α a else 0 := by
      intro r
      by_cases h : r = x
      · subst h
        simp [F]
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp h
        simp only [h, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [F, ha])
    simp only [hpt, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro s _ hs
    obtain ⟨a, ha⟩ : ∃ a, s a = true := by
      by_contra h
      push Not at h
      exact hs (funext fun a => by simpa using h a)
    have hsplit : ∀ r, H r * ∏ b, F r b (s b) =
        β a * (w a (r a) * (∏ b ∈ Finset.univ.erase a, F r b (s b)) * H r) := by
      intro r
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [F, ha, ↓reduceIte]
      ring
    simp only [hsplit, ← Finset.mul_sum]
    rw [sum_mul_mul_eq_zero_of_line a (w a) (fun r => ∏ b ∈ Finset.univ.erase a, F r b (s b)) H
      (fun r y => ?_) (hH a), mul_zero]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hb' : b ≠ a := Finset.ne_of_mem_erase hb
    simp only [F, Function.update_of_ne hb']
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- The weighted line sums of a product function factor. -/
theorem sum_prod_eq_prod_sum (f : ∀ a, ρ a → R) :
    ∑ r : ∀ a, ρ a, ∏ a, f a (r a) = ∏ a, ∑ y, f a y :=
  (Fintype.prod_sum f).symm

end Slots

end NLQC.Math
