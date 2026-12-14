module

public import NLQC.Math.FourierMonomial

@[expose] public section

/-!
# Fourier matrices of `(ℤ/N)^ι`, Walsh–Hadamard matrices and Weyl monomials
-/

namespace NLQC.Math

open Matrix Complex FourierMonomial

section PiFourier

variable (N : ℕ) [NeZero N] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Fourier matrix of `(ℤ/N)^ι`: `F_{xy} = χ(x · y)/√|G|`, `G = ι → ℤ/N`. For `N = 2` it is
the Walsh–Hadamard matrix `H^{⊗|ι|}`. -/
noncomputable def piFourier : Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  Matrix.of fun x y =>
    ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (x ⬝ᵥ y)

/-- The Weyl operators of `(ℤ/N)^ι`: `W(a, b)_{ij} = [i = j + a] χ(b · j)`, i.e. `X^a Z^b`. -/
noncomputable def piWeyl (a b : ι → ZMod N) : Matrix (ι → ZMod N) (ι → ZMod N) ℂ :=
  Matrix.of fun i j => if i = j + a then (ZMod.stdAddChar (b ⬝ᵥ j) : ℂ) else 0

variable {ι}

theorem piFourier_apply (x y : ι → ZMod N) :
    piFourier N ι x y =
      ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (x ⬝ᵥ y) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `χ(Σ_i f_i) = Π_i χ(f_i)`. -/
theorem stdAddChar_finsetSum {α : Type*} (s : Finset α) (f : α → ZMod N) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **The character sum of `(ℤ/N)^ι`**: `Σ_x χ(x · b) = |G| [b = 0]`. -/
theorem sum_stdAddChar_dotProduct (b : ι → ZMod N) :
    ∑ x : ι → ZMod N, (ZMod.stdAddChar (x ⬝ᵥ b) : ℂ) =
      if b = 0 then (Fintype.card (ι → ZMod N) : ℂ) else 0 := by
  have h1 : ∀ x : ι → ZMod N,
      (ZMod.stdAddChar (x ⬝ᵥ b) : ℂ) = ∏ i, (ZMod.stdAddChar (x i * b i) : ℂ) := fun x =>
    stdAddChar_finsetSum N _ _
  simp only [h1]
  rw [← Fintype.prod_sum (fun i t => (ZMod.stdAddChar (t * b i) : ℂ))]
  simp only [sum_stdAddChar_mul, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  have hb : (∀ i, b i = 0) ↔ b = 0 := ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  simp only [hb]

theorem card_ne_zero : (Fintype.card (ι → ZMod N) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem sqrt_card_ne_zero : ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Fintype.card (ι → ZMod N) := Nat.cast_pos.mpr Fintype.card_pos
  exact_mod_cast (Real.sqrt_pos.mpr this).ne'

/-- `F†_{ji} F_{ik} = χ(i · (k - j))/|G|`. -/
theorem conjTranspose_piFourier_mul_apply (i j k : ι → ZMod N) :
    (piFourier N ι)ᴴ j i * piFourier N ι i k =
      (Fintype.card (ι → ZMod N) : ℂ)⁻¹ * ZMod.stdAddChar (i ⬝ᵥ (k - j)) := by
  rw [conjTranspose_apply, piFourier_apply, piFourier_apply, star_mul', star_sqrt_inv,
    star_stdAddChar, dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
    ← sqrt_mul_sqrt (Fintype.card (ι → ZMod N)), mul_inv]
  ring

/-- The Fourier matrix of `(ℤ/N)^ι` is unitary. -/
theorem piFourier_mem_unitaryGroup : piFourier N ι ∈ unitaryGroup (ι → ZMod N) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext j k
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_piFourier_mul_apply]
  rw [← Finset.mul_sum, sum_stdAddChar_dotProduct]
  simp only [sub_eq_zero]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk, Ne.symm hjk]

omit [DecidableEq ι] in
/-- Weyl operators are monomial unitaries (`π j = j + a`, `c_j = χ(b · j)`). -/
theorem isMonomialUnitary_piWeyl (a b : ι → ZMod N) : IsMonomialUnitary (piWeyl N ι a b) :=
  ⟨Equiv.addRight a, fun j => ZMod.stdAddChar (b ⬝ᵥ j), fun _ => norm_stdAddChar N _,
    fun _ _ => rfl⟩

/-- **Fourier conjugation of the Weyl operators**: `F W(a, b) F† = χ(-a · b) W(-b, a)`. -/
theorem piFourier_mul_piWeyl_mul_conjTranspose (a b : ι → ZMod N) :
    piFourier N ι * piWeyl N ι a b * (piFourier N ι)ᴴ =
      (ZMod.stdAddChar (-(a ⬝ᵥ b)) : ℂ) • piWeyl N ι (-b) a := by
  set s : ℂ := ((Real.sqrt (Fintype.card (ι → ZMod N)) : ℝ) : ℂ) with hs
  have hFW : ∀ i l, (piFourier N ι * piWeyl N ι a b) i l =
      s⁻¹ * ZMod.stdAddChar (i ⬝ᵥ (l + a)) * ZMod.stdAddChar (b ⬝ᵥ l) := by
    intro i l
    rw [Matrix.mul_apply, Finset.sum_eq_single (l + a)]
    · simp [piWeyl, piFourier_apply, hs, mul_assoc]
    · intro k _ hk
      simp [piWeyl, hk]
    · simp
  have hterm : ∀ i j l, (piFourier N ι * piWeyl N ι a b) i l * (piFourier N ι)ᴴ l j =
      ((Fintype.card (ι → ZMod N) : ℂ)⁻¹ * ZMod.stdAddChar (i ⬝ᵥ a)) *
        ZMod.stdAddChar (l ⬝ᵥ (i + b - j)) := by
    intro i j l
    rw [hFW, conjTranspose_apply, piFourier_apply, star_mul', star_sqrt_inv, star_stdAddChar,
      ← sqrt_mul_sqrt (Fintype.card (ι → ZMod N)), mul_inv, ← hs]
    have e : (ZMod.stdAddChar (i ⬝ᵥ (l + a)) : ℂ) * ZMod.stdAddChar (b ⬝ᵥ l) *
        ZMod.stdAddChar (-(j ⬝ᵥ l)) =
          ZMod.stdAddChar (i ⬝ᵥ a) * ZMod.stdAddChar (l ⬝ᵥ (i + b - j)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      rw [dotProduct_add, dotProduct_sub, dotProduct_add, dotProduct_comm l i,
        dotProduct_comm l b, dotProduct_comm l j]
      ring
    linear_combination (s⁻¹ * s⁻¹) * e
  ext i j
  rw [Matrix.mul_apply]
  simp only [hterm]
  rw [← Finset.mul_sum, sum_stdAddChar_dotProduct, Matrix.smul_apply, smul_eq_mul]
  simp only [piWeyl, of_apply]
  have hN := card_ne_zero N (ι := ι)
  split_ifs with h1 h2 h2
  · have hp : (ZMod.stdAddChar (i ⬝ᵥ a) : ℂ) =
        ZMod.stdAddChar (-(a ⬝ᵥ b)) * ZMod.stdAddChar (a ⬝ᵥ j) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      have hj : j = i + b := by linear_combination -1 * h1
      rw [hj, dotProduct_add, dotProduct_comm i a]
      ring
    rw [hp]
    field_simp
  · exact absurd (by linear_combination h1) h2
  · exact absurd (by rw [h2]; ring) h1
  · simp

/-- `F W(a, b) F†` is a monomial unitary. -/
theorem isMonomialUnitary_piFourier_conj_piWeyl (a b : ι → ZMod N) :
    IsMonomialUnitary (piFourier N ι * piWeyl N ι a b * (piFourier N ι)ᴴ) := by
  rw [piFourier_mul_piWeyl_mul_conjTranspose]
  exact (isMonomialUnitary_piWeyl N (-b) a).smul (norm_stdAddChar N _)

/-- `(W(a, b) Y)_{il} = χ(b · (i - a)) Y_{i - a, l}`. -/
theorem piWeyl_mul_apply (a b : ι → ZMod N) (Y : Matrix (ι → ZMod N) (ι → ZMod N) ℂ)
    (i l : ι → ZMod N) :
    (piWeyl N ι a b * Y) i l = ZMod.stdAddChar (b ⬝ᵥ (i - a)) * Y (i - a) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i - a)]
  · simp [piWeyl]
  · intro k _ hk
    have : ¬ i = k + a := fun h => hk (by rw [h]; abel)
    simp [piWeyl, this]
  · simp

/-- `(Y W(a, b)†)_{ik} = Y_{i, k - a} χ̄(b · (k - a))`. -/
theorem mul_conjTranspose_piWeyl_apply (a b : ι → ZMod N)
    (Y : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) (i k : ι → ZMod N) :
    (Y * (piWeyl N ι a b)ᴴ) i k = Y i (k - a) * star (ZMod.stdAddChar (b ⬝ᵥ (k - a)) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (k - a)]
  · simp [piWeyl, conjTranspose_apply]
  · intro l _ hl
    have : ¬ k = l + a := fun h => hl (by rw [h]; abel)
    simp [piWeyl, conjTranspose_apply, this]
  · simp

/-- **The Weyl twirl is depolarizing**: `Σ_{a, b} W(a, b) Y W(a, b)† = |G| Tr(Y) I`. -/
theorem sum_piWeyl_mul_mul_conjTranspose (Y : Matrix (ι → ZMod N) (ι → ZMod N) ℂ) :
    ∑ s : (ι → ZMod N) × (ι → ZMod N), piWeyl N ι s.1 s.2 * Y * (piWeyl N ι s.1 s.2)ᴴ =
      ((Fintype.card (ι → ZMod N) : ℂ) * Y.trace) • 1 := by
  ext i k
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  have hentry : ∀ a b, (piWeyl N ι a b * Y * (piWeyl N ι a b)ᴴ) i k =
      Y (i - a) (k - a) * ZMod.stdAddChar (b ⬝ᵥ (i - k)) := by
    intro a b
    rw [Matrix.mul_assoc, piWeyl_mul_apply, mul_conjTranspose_piWeyl_apply, star_stdAddChar]
    have e : (ZMod.stdAddChar (b ⬝ᵥ (i - a)) : ℂ) * ZMod.stdAddChar (-(b ⬝ᵥ (k - a))) =
        ZMod.stdAddChar (b ⬝ᵥ (i - k)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [dotProduct_sub, dotProduct_sub, dotProduct_sub]
      ring
    rw [← e]
    ring
  simp only [hentry, ← Finset.mul_sum, sum_stdAddChar_dotProduct, sub_eq_zero,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    simp only [ite_true, mul_one]
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Fintype.sum_equiv (Equiv.subLeft i) _ _ fun a => rfl
  · simp [hik]

/-- `(F† diag(d) F)_{ab} = |G|⁻¹ Σ_c d_c χ(c · (b - a))`. -/
theorem conjTranspose_piFourier_mul_diagonal_mul_apply (d : (ι → ZMod N) → ℂ)
    (a b : ι → ZMod N) :
    ((piFourier N ι)ᴴ * diagonal d * piFourier N ι) a b =
      (Fintype.card (ι → ZMod N) : ℂ)⁻¹ * ∑ c, d c * ZMod.stdAddChar (c ⬝ᵥ (b - a)) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_diagonal, mul_right_comm, conjTranspose_piFourier_mul_apply]
  ring

end PiFourier

/-! ### Walsh–Hadamard matrices (`N = 2`) -/

section Walsh

/-- On `ℤ/2`, `χ(t) = (-1)^t`. -/
theorem stdAddChar_zmod_two (t : ZMod 2) :
    (ZMod.stdAddChar t : ℂ) = if t = 0 then 1 else -1 := by
  have h1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) * ZMod.stdAddChar (1 : ZMod 2) = 1 := by
    rw [← AddChar.map_add_eq_mul]
    have : (1 : ZMod 2) + 1 = 0 := rfl
    rw [this, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) ≠ 1 := by
    intro h
    have h0 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = ZMod.stdAddChar (0 : ZMod 2) := by
      rw [h, AddChar.map_zero_eq_one]
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply] at h0
    have := ZMod.injective_toCircle (Circle.coe_inj.mp h0)
    exact absurd this (by decide)
  have hm1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    have h2 : ((ZMod.stdAddChar (1 : ZMod 2) : ℂ) - 1) *
        ((ZMod.stdAddChar (1 : ZMod 2) : ℂ) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  by_cases ht : t = 0
  · rw [ht]
    simp
  · have ht1 : t = 1 := by
      revert ht
      revert t
      decide
    rw [ht1]
    simpa using hm1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_zmod_two_fun : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]

/-- **The Walsh–Hadamard matrix** `H^{⊗|ι|}`: `H_{xy} = (-1)^{x · y}/√(2^{|ι|})`. -/
theorem piFourier_two_apply (x y : ι → ZMod 2) :
    piFourier 2 ι x y =
      ((Real.sqrt (2 ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * (if x ⬝ᵥ y = 0 then 1 else -1) := by
  rw [piFourier_apply, stdAddChar_zmod_two, card_zmod_two_fun]
  push_cast
  rfl

end Walsh

end NLQC.Math
