module

public import NLQC.Papers.YuGriffithsCohen.FastTheorems
public import NLQC.Core.Unitaries.TwoQubitCore
public import NLQC.Core.Unitaries.MagicBasis

@[expose] public section

/-!
# Yu–Griffiths–Cohen, Example 4: a CNOT-equivalent unitary through `eqn14`
-/

namespace NLQC.Papers.YuGriffithsCohen

open Matrix Complex NLQC NLQC.Core NLQC.Math
open scoped Kronecker

namespace ExampleFour

/-- The group `C₂`, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The generator `r` of `C₂`. -/
def gen : C2 := Multiplicative.ofAdd 1

theorem gen_ne_one : gen ≠ 1 := by decide

theorem gen_mul_gen : gen * gen = 1 := by decide

theorem gen_inv : gen⁻¹ = gen := by decide

theorem cases (g : C2) : g = 1 ∨ g = gen := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases a
  · left; rfl
  · right; rfl

theorem card_c2 : Fintype.card C2 = 2 := rfl

theorem sum_c2 {β : Type*} [AddCommMonoid β] (F : C2 → β) : ∑ g, F g = F 1 + F gen := by
  refine Fintype.sum_eq_add 1 gen (Ne.symm gen_ne_one) fun g hg => ?_
  rcases cases g with h | h
  · exact absurd h hg.1
  · exact absurd h hg.2

/-- `Γ(e) = I`, `Γ(r) = Z` on each qubit. -/
noncomputable def gam (g : C2) : Matrix (Fin 2) (Fin 2) ℂ := if g = 1 then 1 else pauliZ

theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem gam_mem (g : C2) : gam g ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  rcases cases g with rfl | rfl
  · simp [gam]
  · have hZ : pauliZᴴ = pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
    simp only [gam, gen_ne_one, ↓reduceIte, hZ, pauliZ_mul_pauliZ]

theorem gam_mul (g f : C2) : gam g * gam f = gam (g * f) := by
  rcases cases g with rfl | rfl <;> rcases cases f with rfl | rfl
  · simp [gam]
  · simp [gam]
  · simp [gam]
  · simp only [gam, gen_ne_one, ↓reduceIte, gen_mul_gen, pauliZ_mul_pauliZ]

/-- The trivial factor system. -/
def lam : C2 → C2 → ℂ := fun _ _ => 1

theorem hmul (g f : C2) :
    (gam g ⊗ₖ gam g) * (gam f ⊗ₖ gam f) = lam g f • (gam (g * f) ⊗ₖ gam (g * f)) := by
  rw [← mul_kronecker_mul, gam_mul, lam, one_smul]

/-- `c(e) = 1/√2`, `c(r) = i/√2`. -/
noncomputable def coeff (g : C2) : ℂ := invSqrtTwo * (if g = 1 then 1 else I)

/-- **[YGC, `eqn18`]** `∑_f c(f) Γ(f) = (I ⊗ I + i Z ⊗ Z)/√2`. -/
theorem target_eq :
    ∑ f, coeff f • (gam f ⊗ₖ gam f) = invSqrtTwo • ((1 : Matrix (Fin 2 × Fin 2)
      (Fin 2 × Fin 2) ℂ) + (I : ℂ) • (pauliZ ⊗ₖ pauliZ)) := by
  rw [sum_c2]
  simp only [coeff, gam, gen_ne_one, ↓reduceIte, mul_one, one_kronecker_one, smul_add,
    smul_smul]

/-- Alice's character table `T̂ = [[1, 1], [1, -1]]`. -/
def tHat : Matrix (Fin 2) C2 ℂ := of fun l f => if l = 0 then 1 else (if f = 1 then 1 else -1)

theorem tHat_norm (l : Fin 2) (f : C2) : ‖tHat l f‖ = 1 := by
  fin_cases l <;> rcases cases f with rfl | rfl <;> simp [tHat, gen_ne_one]

theorem tHat_orth : tHatᴴ * tHat = (Fintype.card C2 : ℂ) • (1 : Matrix C2 C2 ℂ) := by
  ext f f'
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, card_c2]
  rcases cases f with rfl | rfl <;> rcases cases f' with rfl | rfl <;>
    simp [tHat, gen_ne_one, Ne.symm gen_ne_one] <;> norm_num

theorem star_I' : star I = -I := by rw [Complex.star_def, Complex.conj_I]

theorem bob_apply (g f : C2) : bobGate lam coeff g f = coeff (g⁻¹ * f) := by
  simp [bobGate, lam]

theorem bob_unitary : (bobGate lam coeff)ᴴ * bobGate lam coeff = 1 := by
  ext f f'
  simp only [Matrix.mul_apply, conjTranspose_apply, sum_c2, bob_apply, Matrix.one_apply]
  have hs := invSqrtTwo_sq
  rcases cases f with rfl | rfl <;> rcases cases f' with rfl | rfl <;>
    simp only [inv_one, one_mul, gen_inv, gen_mul_gen, coeff, gen_ne_one, Ne.symm gen_ne_one,
      ↓reduceIte, mul_one, star_mul', star_invSqrtTwo, star_I'] <;>
    first | ring1 | linear_combination (2 : ℂ) * hs - invSqrtTwo * invSqrtTwo * I_sq

/-- `P̃_0 = 1`, `P̃_1 = [[0, -i], [i, 0]]`. -/
noncomputable def pTilde (l : Fin 2) : Matrix C2 C2 ℂ :=
  if l = 0 then 1 else complexPermMatrix (Equiv.swap 1 gen) fun g => if g = 1 then -I else I

theorem pTilde_isComplexPerm (l : Fin 2) : IsComplexPerm (pTilde l) := by
  fin_cases l
  · simpa [pTilde] using isComplexPerm_diagonal (m := C2) (d := fun _ => (1 : ℂ)) fun _ => by simp
  · refine isComplexPerm_complexPermMatrix _ fun g => ?_
    rcases cases g with rfl | rfl <;> simp [gen_ne_one]

/-- **[YGC, `eqn14`] for Example 4**: `C Z_l = P̃_l C`. -/
theorem eqn14_exampleFour (l : Fin 2) :
    bobGate lam coeff * diagonal (fun f => star (tHat l f)) = pTilde l * bobGate lam coeff := by
  fin_cases l
  · have h : (fun f => star (tHat 0 f)) = fun _ => (1 : ℂ) := by funext f; simp [tHat]
    simp only [Fin.zero_eta, Fin.isValue, h, diagonal_one, Matrix.mul_one, pTilde, ↓reduceIte,
      Matrix.one_mul]
  · ext g f
    simp only [Fin.mk_one, Fin.isValue, pTilde, one_ne_zero, ↓reduceIte, mul_diagonal,
      complexPermMatrix_mul_apply, bob_apply]
    rcases cases g with rfl | rfl <;> rcases cases f with rfl | rfl <;>
      simp only [tHat, of_apply, one_ne_zero, ↓reduceIte, gen_ne_one, Equiv.swap_apply_left,
        Equiv.swap_apply_right, inv_one, one_mul, gen_inv, gen_mul_gen, mul_one, coeff,
        star_one, star_neg, Fin.isValue] <;>
      first | ring1 | linear_combination (-invSqrtTwo) * I_sq | linear_combination invSqrtTwo * I_sq

theorem card_fin_two_eq : Fintype.card (Fin 2) = Fintype.card C2 := by
  rw [card_c2, Fintype.card_fin]

/-- **[YGC, Example 4] via Theorem 2's protocol**: `(I ⊗ I + i Z ⊗ Z)/√2` is unitary and has an
exact LOSCC protocol with a maximally entangled resource of Schmidt rank `2` (one Bell pair). -/
theorem hasExactLOSCC_exampleFour :
    ∑ f, coeff f • (gam f ⊗ₖ gam f) ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      HasExactLOSCC (∑ f, coeff f • (gam f ⊗ₖ gam f)) 2 := by
  have h := theorem_two_protocol gam gam gam_mem gam_mem lam coeff hmul card_fin_two_eq
    tHat_norm tHat_orth bob_unitary pTilde_isComplexPerm eqn14_exampleFour
  rwa [card_c2] at h

/-- **[YGC, Example 4] satisfies Theorem 2**, so `T̂` and Bob's gate have the form `eqn15`. -/
theorem exampleFour_eqn15 :
    ∃ K : Matrix (Fin 2) C2 ℂ, IsCharTable K ∧ ∃ Lm : Matrix (Fin 2) (Fin 2) ℂ,
      IsComplexPerm Lm ∧ tHat = Lm * K ∧ ∃ Mm : Matrix C2 (Fin 2) ℂ, IsComplexPerm Mm ∧
        ∃ D : C2 → ℂ, (∀ f, ‖D f‖ = 1) ∧
          ((√(Fintype.card C2 : ℝ) : ℝ) : ℂ) • bobGate lam coeff = Mm * K * diagonal D := by
  refine (theorem_two card_fin_two_eq tHat_norm tHat_orth bob_unitary (m₀ := 1) (fun f => ?_)
    pTilde_isComplexPerm eqn14_exampleFour).2.1
  rw [bob_apply, inv_one, one_mul]
  have h2 : invSqrtTwo ≠ 0 := by
    intro h; have := invSqrtTwo_sq; rw [h, mul_zero] at this; norm_num at this
  rcases cases f with rfl | rfl <;> simp [coeff, gen_ne_one, h2, I_ne_zero]

end ExampleFour

end NLQC.Papers.YuGriffithsCohen
