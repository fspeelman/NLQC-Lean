module

public import NLQC.Math.DiagonalClifford

@[expose] public section

/-!
# Orbit bases of finite abelian unitary groups

For unitaries `U_g` indexed by `g` and a vector `ψ`, the **orbit matrix**
`M_ψ = Σ_g U_g |ψ⟩⟨g|` (`orbitMatrix`) has the orbit vectors `U_g ψ` as columns.

* **Representations** (`orbitMatrix_mem_unitaryGroup_iff_of_rep`): if `U_g† U_h = U_{h-g}` (a
  unitary representation of a finite additive group), the orbit is an orthonormal basis iff
  `⟨ψ, U_g ψ⟩ = [g = 0]` for all `g`.
* **Conjugation** (`mul_orbitMatrix`, `orbitMatrix_conj`): `C M_ψ` is the orbit matrix of the
  conjugated group `C U_g C†` and the vector `C ψ`.
* **The diagonal Weyl group** `Z^g = W(0, g)` on `ι → ℤ/N`
  (`orbitMatrix_piWeyl_zero_mem_unitaryGroup_iff`): the orbit of `v` is an orthonormal basis iff
  `|v_x|² = 1/|G|` for every `x`, that is, iff `v = D F e₀` for a diagonal unitary `D`
  (`exists_unimodular_of_orbitMatrix_mem_unitaryGroup`); then `M_v = D F`
  (`orbitMatrix_diagonal_fourier`), with `F` the Fourier matrix of `(ℤ/N)^ι`.
-/

namespace NLQC.Math

open Matrix Complex FourierMonomial

section Orbit

variable {n κ : Type*} [Fintype n] [DecidableEq n]

/-- The orbit matrix `M_ψ = Σ_g U_g |ψ⟩⟨g|`: column `g` is `U_g ψ`. -/
def orbitMatrix (U : κ → Matrix n n ℂ) (ψ : n → ℂ) : Matrix n κ ℂ :=
  of fun x g => (U g *ᵥ ψ) x

omit [DecidableEq n] in
theorem orbitMatrix_apply (U : κ → Matrix n n ℂ) (ψ : n → ℂ) (x : n) (g : κ) :
    orbitMatrix U ψ x g = (U g *ᵥ ψ) x := rfl

omit [DecidableEq n] in
/-- `C M_ψ` is the orbit matrix of `C U_g`. -/
theorem mul_orbitMatrix (C : Matrix n n ℂ) (U : κ → Matrix n n ℂ) (ψ : n → ℂ) :
    C * orbitMatrix U ψ = orbitMatrix (fun g => C * U g) ψ := by
  ext x g
  rw [orbitMatrix_apply, ← mulVec_mulVec]
  rfl

/-- The orbit of `U_g` and `ψ` equals the orbit of `C U_g C†` and `C ψ` after `C`. -/
theorem orbitMatrix_conj {C : Matrix n n ℂ} (hC : star C * C = 1) (U : κ → Matrix n n ℂ)
    (ψ : n → ℂ) :
    orbitMatrix (fun g => C * U g) ψ = orbitMatrix (fun g => C * U g * star C) (C *ᵥ ψ) := by
  ext x g
  rw [orbitMatrix_apply, orbitMatrix_apply, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    hC, Matrix.mul_one]

omit [DecidableEq n] in
theorem star_mulVec_dotProduct_mulVec (A B : Matrix n n ℂ) (v w : n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ w) = star v ⬝ᵥ ((star A * B) *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_eq_conjTranspose]

/-- **Orthonormal orbits of a representation**: if `U_g† U_h = U_{h - g}`, the orbit of `ψ` is
an orthonormal basis iff `⟨ψ, U_g ψ⟩ = [g = 0]`. -/
theorem orbitMatrix_mem_unitaryGroup_iff_of_rep {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (U : G → Matrix G G ℂ) (hU : ∀ g h, star (U g) * U h = U (h - g))
    (ψ : G → ℂ) :
    orbitMatrix U ψ ∈ unitaryGroup G ℂ ↔
      ∀ g, star ψ ⬝ᵥ (U g *ᵥ ψ) = if g = 0 then 1 else 0 := by
  have hentry : ∀ g h, (star (orbitMatrix U ψ) * orbitMatrix U ψ) g h =
      star ψ ⬝ᵥ (U (h - g) *ᵥ ψ) := by
    intro g h
    rw [← hU, ← star_mulVec_dotProduct_mulVec, Matrix.mul_apply]
    rfl
  rw [mem_unitaryGroup_iff']
  constructor
  · intro h g
    have := hentry 0 g
    rw [h, sub_zero, Matrix.one_apply] at this
    rw [← this]
    simp only [eq_comm]
  · intro h
    ext g g'
    rw [hentry, h, Matrix.one_apply]
    by_cases hg : g = g'
    · subst hg
      simp
    · have : g' - g ≠ 0 := fun e => hg (sub_eq_zero.mp e).symm
      simp [hg, this]

end Orbit

section DiagonalWeyl

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Z^g = W(0, g)` acts as `(Z^g v)_x = χ(g · x) v_x`. -/
theorem piWeyl_zero_mulVec (g : ι → ZMod N) (v : (ι → ZMod N) → ℂ) :
    piWeyl N ι 0 g *ᵥ v = fun x => ZMod.stdAddChar (g ⬝ᵥ x) * v x := by
  funext x
  rw [mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [piWeyl_apply, add_zero, ite_eq_left rfl]
  · intro y _ hy
    rw [piWeyl_apply, add_zero, ite_eq_right (Ne.symm hy), zero_mul]
  · simp

/-- `(F e₀)_x = 1/√|G|`. -/
theorem piFourier_apply_zero (x : ι → ZMod N) :
    piFourier N ι x 0 = ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ := by
  rw [piFourier_apply, dotProduct_zero, AddChar.map_zero_eq_one, mul_one]

/-- **The orbit of `D F e₀` is `D F`.** -/
theorem orbitMatrix_diagonal_fourier (d : (ι → ZMod N) → ℂ) :
    orbitMatrix (fun g => piWeyl N ι 0 g) (diagonal d *ᵥ fun x => piFourier N ι x 0) =
      diagonal d * piFourier N ι := by
  ext x g
  simp only [orbitMatrix_apply, piWeyl_zero_mulVec, mulVec_diagonal, diagonal_mul,
    piFourier_apply, dotProduct_comm x g, dotProduct_zero, AddChar.map_zero_eq_one]
  ring

theorem norm_eq_one_of_normSq_eq_one {z : ℂ} (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq] at h
  have h0 := norm_nonneg z
  nlinarith [sq_nonneg (‖z‖ - 1)]

theorem normSq_sqrt_card_mul (v : ℂ) :
    Complex.normSq (((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) * v) =
      (Fintype.card (ι → ZMod N) : ℝ) * Complex.normSq v := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- **Orthonormal diagonal-Weyl orbits**: the orbit `{Z^g v}` is an orthonormal basis iff
`|v_x|² = 1/|G|` for all `x`. -/
theorem orbitMatrix_piWeyl_zero_mem_unitaryGroup_iff (v : (ι → ZMod N) → ℂ) :
    orbitMatrix (fun g => piWeyl N ι 0 g) v ∈ unitaryGroup (ι → ZMod N) ℂ ↔
      ∀ x, Complex.normSq (v x) = (Fintype.card (ι → ZMod N) : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) < Fintype.card (ι → ZMod N) := Nat.cast_pos.mpr Fintype.card_pos
  set s : ℂ := ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := sqrt_card_ne_zero N
  constructor
  · intro hM y
    have hrep : ∀ c : ι → ZMod N,
        ∑ x, (Complex.normSq (v x) : ℂ) * ZMod.stdAddChar (c ⬝ᵥ x) = if c = 0 then 1 else 0 := by
      intro c
      have h := congrFun (congrFun ((mem_unitaryGroup_iff').mp hM) 0) c
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      have e : (if (0 : ι → ZMod N) = c then (1 : ℂ) else 0) = if c = 0 then 1 else 0 := by
        by_cases hc : c = 0 <;> simp [hc, eq_comm]
      rw [e] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [star_apply, orbitMatrix_apply, piWeyl_zero_mulVec, zero_dotProduct,
        AddChar.map_zero_eq_one, one_mul]
      rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, mul_comm]
    -- Fourier inversion.
    have hinv : ∑ c : ι → ZMod N, (∑ x, (Complex.normSq (v x) : ℂ) *
        ZMod.stdAddChar (c ⬝ᵥ x)) * ZMod.stdAddChar (-(c ⬝ᵥ y)) =
          (Fintype.card (ι → ZMod N) : ℂ) * Complex.normSq (v y) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ x, ∑ c : ι → ZMod N, (Complex.normSq (v x) : ℂ) * ZMod.stdAddChar (c ⬝ᵥ x) *
          ZMod.stdAddChar (-(c ⬝ᵥ y)) = (Complex.normSq (v x) : ℂ) *
            (if x - y = 0 then (Fintype.card (ι → ZMod N) : ℂ) else 0) := by
        intro x
        rw [← sum_stdAddChar_dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul, dotProduct_sub]
        ring_nf
      simp only [this, sub_eq_zero, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y), mul_comm]
    simp only [hrep, ite_mul, one_mul, zero_mul] at hinv
    rw [Finset.sum_ite_eq' Finset.univ 0, ite_eq_left (Finset.mem_univ 0), zero_dotProduct,
      neg_zero, AddChar.map_zero_eq_one] at hinv
    have h1 : ((Fintype.card (ι → ZMod N) : ℝ) * Complex.normSq (v y) : ℝ) = 1 := by
      exact_mod_cast hinv.symm
    field_simp
    linarith
  · intro hv
    set d : (ι → ZMod N) → ℂ := fun x => s * v x with hd
    have hdu : IsUnimodular d := by
      intro x
      have h1 : Complex.normSq (d x) = 1 := by
        rw [hd, normSq_sqrt_card_mul, hv x, mul_inv_cancel₀ hcard.ne']
      exact norm_eq_one_of_normSq_eq_one h1
    have hvd : v = diagonal d *ᵥ fun x => piFourier N ι x 0 := by
      funext x
      rw [mulVec_diagonal, piFourier_apply_zero, hd, ← hs]
      field_simp
    rw [hvd, orbitMatrix_diagonal_fourier]
    exact mul_mem (diagonal_mem_unitaryGroup hdu) (piFourier_mem_unitaryGroup N)

/-- **Normal form**: an orthonormal diagonal-Weyl orbit is the orbit of `D F e₀` for a
diagonal unitary `D`. -/
theorem exists_unimodular_of_orbitMatrix_mem_unitaryGroup {v : (ι → ZMod N) → ℂ}
    (hv : orbitMatrix (fun g => piWeyl N ι 0 g) v ∈ unitaryGroup (ι → ZMod N) ℂ) :
    ∃ d : (ι → ZMod N) → ℂ, IsUnimodular d ∧ v = diagonal d *ᵥ fun x => piFourier N ι x 0 := by
  have hn := (orbitMatrix_piWeyl_zero_mem_unitaryGroup_iff v).mp hv
  have hcard : (0 : ℝ) < Fintype.card (ι → ZMod N) := Nat.cast_pos.mpr Fintype.card_pos
  have hs0 := sqrt_card_ne_zero N (ι := ι)
  refine ⟨fun x => ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) * v x, fun x => ?_, ?_⟩
  · have h1 : Complex.normSq (((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) * v x) = 1 := by
      rw [normSq_sqrt_card_mul, hn x, mul_inv_cancel₀ hcard.ne']
    exact norm_eq_one_of_normSq_eq_one h1
  · funext x
    rw [mulVec_diagonal, piFourier_apply_zero, mul_comm _ (v x), mul_assoc, mul_inv_cancel₀ hs0,
      mul_one]

end DiagonalWeyl

end NLQC.Math
