module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# A sum-of-squares bound for guessing anticommuting reflections

Let `s_x` (`x ∈ X`, `m = |X|`) be pairwise anticommuting Hermitian reflections
(`s_x² = 1`, `s_x s_y + s_y s_x = 0` for `x ≠ y`) and let `a_x`, `b_x` be Hermitian contractions
(`a_x² ≤ 1`, `b_x² ≤ 1`) such that every `a_x` commutes with every `b_y`, and both commute with
every `s_y` (two attackers' observables and a referee's observables on a common tensor product).
Then, whenever `r = √m` satisfies `m ≤ 2r + 2` (i.e. `m ≤ 7`),

`Σ_x (1 + a_x b_x + (a_x + b_x) s_x) ≤ (2m + 2√m) · 1`

(`posSemidef_anticommuting_guess`). The certificate is an explicit sum of squares: with
`u_x = (a_x + b_x)/2`, `d_x = (a_x - b_x)/2`, `T = Σ_x u_x s_x`, `D = Σ_x d_x s_x`,

`√m · (2m + 2√m - Σ_x (…)) = (√m - T)² + ((√m + 1)/2) Σ_x ((1 - a_x²) + (1 - b_x²))
  + (2√m + 2 - m) Σ_x d_x² + ½ Σ_{x,y} (d_x s_x - d_y s_y)²`,

whose key step is the identity `T² - D² = Σ_x a_x b_x` (`mul_self_sub_mul_self_eq`), valid by
anticommutation alone. For the qubit Pauli bases (`m = 2, 3`) this is the monogamy bound
`(1 + 1/√m)/2` of the `m`-basis guessing game.
-/

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- `Σ_{x,y} (Y_x - Y_y)² = 2m Σ_x Y_x² - 2 (Σ_x Y_x)²`. -/
theorem sum_sum_sub_mul_self_sub (Y : X → Matrix n n ℂ) :
    ∑ x, ∑ y, (Y x - Y y) * (Y x - Y y) =
      (2 * Fintype.card X : ℂ) • ∑ x, Y x * Y x - (2 : ℂ) • ((∑ x, Y x) * ∑ y, Y y) := by
  have h : ∀ x y, (Y x - Y y) * (Y x - Y y) = Y x * Y x + Y y * Y y - (Y x * Y y + Y y * Y x) :=
    fun x y => by noncomm_ring
  have h1 : ∑ x : X, ∑ _y : X, Y x * Y x = (Fintype.card X : ℂ) • ∑ x, Y x * Y x := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum]
  have h2 : ∑ _x : X, ∑ y : X, Y y * Y y = (Fintype.card X : ℂ) • ∑ x, Y x * Y x := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have h3 : ∑ x, ∑ y, Y x * Y y = (∑ x, Y x) * ∑ y, Y y := (Finset.sum_mul_sum _ _ _ _).symm
  have h4 : ∑ x, ∑ y, Y y * Y x = (∑ x, Y x) * ∑ y, Y y := by
    rw [Finset.sum_comm]
    exact h3
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4]
  module

/-- The anticommuting-sum identity behind the certificate: for `u_x = (a_x + b_x)/2`,
`d_x = (a_x - b_x)/2`, `(Σ_x u_x s_x)² - (Σ_x d_x s_x)² = Σ_x a_x b_x`. -/
theorem mul_self_sub_mul_self_eq (a b s : X → Matrix n n ℂ)
    (hab : ∀ x y, a x * b y = b y * a x) (has : ∀ x y, s x * a y = a y * s x)
    (hbs : ∀ x y, s x * b y = b y * s x) (hss : ∀ x, s x * s x = 1)
    (hanti : ∀ x y, x ≠ y → s x * s y + s y * s x = 0) :
    (∑ x, ((1 / 2 : ℂ) • (a x + b x)) * s x) * (∑ y, ((1 / 2 : ℂ) • (a y + b y)) * s y) -
      (∑ x, ((1 / 2 : ℂ) • (a x - b x)) * s x) * (∑ y, ((1 / 2 : ℂ) • (a y - b y)) * s y) =
      ∑ x, a x * b x := by
  set f : X → X → Matrix n n ℂ := fun x y =>
    (1 / 2 : ℂ) • ((a x * b y + a y * b x) * (s x * s y)) with hf
  have hterm : ∀ x y, ((1 / 2 : ℂ) • (a x + b x)) * s x * (((1 / 2 : ℂ) • (a y + b y)) * s y) -
      ((1 / 2 : ℂ) • (a x - b x)) * s x * (((1 / 2 : ℂ) • (a y - b y)) * s y) = f x y := by
    intro x y
    have h1 : s x * (a y + b y) = (a y + b y) * s x := by
      rw [Matrix.mul_add, Matrix.add_mul, has, hbs]
    have h2 : s x * (a y - b y) = (a y - b y) * s x := by
      rw [Matrix.mul_sub, Matrix.sub_mul, has, hbs]
    have e1 : (a x + b x) * s x * ((a y + b y) * s y) = (a x + b x) * (a y + b y) * (s x * s y) :=
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s x), h1]; simp only [Matrix.mul_assoc]
    have e2 : (a x - b x) * s x * ((a y - b y) * s y) = (a x - b x) * (a y - b y) * (s x * s y) :=
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s x), h2]; simp only [Matrix.mul_assoc]
    have e3 : (a x + b x) * (a y + b y) - (a x - b x) * (a y - b y) =
        (2 : ℂ) • (a x * b y + a y * b x) := by
      have := hab y x
      rw [two_smul]
      noncomm_ring
      rw [this]
      abel
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hf]
    rw [e1, e2, ← smul_sub, ← Matrix.sub_mul, e3, smul_mul_assoc, smul_smul]
    norm_num
  have hsym : ∀ x y, f x y + f y x = if x = y then (2 : ℂ) • (a x * b x) else 0 := by
    intro x y
    have hc : f x y + f y x =
        (1 / 2 : ℂ) • ((a x * b y + a y * b x) * (s x * s y + s y * s x)) := by
      simp only [hf, add_comm (a y * b x) (a x * b y), Matrix.mul_add, smul_add]
    rw [hc]
    by_cases h : x = y
    · subst h
      simp only [↓reduceIte]
      rw [hss, ← two_smul ℂ (1 : Matrix n n ℂ), Matrix.mul_smul, Matrix.mul_one,
        ← two_smul ℂ (a x * b x), smul_smul, smul_smul]
      norm_num
    · simp only [h, ↓reduceIte]
      rw [hanti x y h, Matrix.mul_zero, smul_zero]
  have hsum : ∑ x, ∑ y, f x y = ∑ x, a x * b x := by
    have h2 : (2 : ℂ) • ∑ x, ∑ y, f x y = (2 : ℂ) • ∑ x, a x * b x := by
      rw [two_smul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      simp only [← Finset.sum_add_distrib, hsym, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.smul_sum]
    have h2' := congrArg (fun M => (1 / 2 : ℂ) • M) h2
    simp only [smul_smul] at h2'
    norm_num at h2'
    exact h2'
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, hterm]
  exact hsum

/-- **The anticommuting guessing bound with its contraction slack.** For pairwise anticommuting
Hermitian reflections `s_x` and Hermitian `a_x`, `b_x` (`a_x` commuting with every `b_y`, both
commuting with every `s_y`), and `r > 0` with `r² = m = |X|` and `m ≤ 2r + 2`:
`Σ_x (1 + a_x b_x + (a_x + b_x) s_x) + ((r + 1)/(2r)) Σ_x ((1 - a_x²) + (1 - b_x²))
  ≤ (2m + 2r) · 1`. -/
theorem posSemidef_anticommuting_guess_slack (a b s : X → Matrix n n ℂ)
    (ha : ∀ x, (a x).IsHermitian) (hb : ∀ x, (b x).IsHermitian) (hs : ∀ x, (s x).IsHermitian)
    (hab : ∀ x y, a x * b y = b y * a x) (has : ∀ x y, s x * a y = a y * s x)
    (hbs : ∀ x y, s x * b y = b y * s x) (hss : ∀ x, s x * s x = 1)
    (hanti : ∀ x y, x ≠ y → s x * s y + s y * s x = 0) {r : ℝ} (hr : 0 < r)
    (hrm : r ^ 2 = Fintype.card X) (hm : (Fintype.card X : ℝ) ≤ 2 * r + 2) :
    (((2 * Fintype.card X + 2 * r : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      ∑ x, (1 + a x * b x + (a x + b x) * s x) -
      (((r + 1) / (2 * r) : ℝ) : ℂ) • ∑ x, ((1 - a x * a x) + (1 - b x * b x))).PosSemidef := by
  set m : ℝ := (Fintype.card X : ℝ) with hmdef
  set u : X → Matrix n n ℂ := fun x => (1 / 2 : ℂ) • (a x + b x) with hu
  set d : X → Matrix n n ℂ := fun x => (1 / 2 : ℂ) • (a x - b x) with hd
  set T : Matrix n n ℂ := ∑ x, u x * s x with hT
  set D : Matrix n n ℂ := ∑ x, d x * s x with hD
  set S : Matrix n n ℂ := ∑ x, a x * b x with hS
  -- the squares
  have hdH : ∀ x, (d x).IsHermitian := fun x => by
    simp only [hd, IsHermitian, conjTranspose_smul, conjTranspose_sub, (ha x).eq, (hb x).eq]
    norm_num
  have hds : ∀ x y, s x * d y = d y * s x := fun x y => by
    simp only [hd, mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul, has, hbs]
  have hus : ∀ x y, s x * u y = u y * s x := fun x y => by
    simp only [hu, mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul, has, hbs]
  have huH : ∀ x, (u x).IsHermitian := fun x => by
    simp only [hu, IsHermitian, conjTranspose_smul, conjTranspose_add, (ha x).eq, (hb x).eq]
    norm_num
  have hTH : T.IsHermitian := by
    simp only [hT, IsHermitian, conjTranspose_sum, conjTranspose_mul, (hs _).eq, (huH _).eq,
      hus]
  have hXH : ∀ x, (d x * s x).IsHermitian := fun x => by
    simp only [IsHermitian, conjTranspose_mul, (hs x).eq, (hdH x).eq, hds]
  -- the identities
  have hsum1 : ∑ x, (1 + a x * b x + (a x + b x) * s x) =
      (m : ℂ) • (1 : Matrix n n ℂ) + S + (2 : ℂ) • T := by
    have : ∀ x, (a x + b x) * s x = (2 : ℂ) • (u x * s x) := fun x => by
      simp only [hu, smul_mul_assoc, smul_smul]
      norm_num
    simp only [this, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, hmdef, hS, hT, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_cast
  have hTD : T * T = S + D * D := by
    have := mul_self_sub_mul_self_eq a b s hab has hbs hss hanti
    change T * T - D * D = S at this
    rw [← this]
    abel
  have hsq : ∑ x, ∑ y, (d x * s x - d y * s y) * (d x * s x - d y * s y) =
      (2 * m : ℂ) • ∑ x, d x * d x - (2 : ℂ) • (D * D) := by
    rw [sum_sum_sub_mul_self_sub]
    have : ∀ x, d x * s x * (d x * s x) = d x * d x := fun x => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (s x), hds, Matrix.mul_assoc, hss, Matrix.mul_one]
    simp only [this, hmdef, hD]
    norm_cast
  have hcontr : ∑ x, ((1 - a x * a x) + (1 - b x * b x)) =
      (2 * m : ℂ) • (1 : Matrix n n ℂ) - (2 : ℂ) • S - (4 : ℂ) • ∑ x, d x * d x := by
    have : ∀ x, (1 - a x * a x) + (1 - b x * b x) =
        (2 : ℂ) • (1 : Matrix n n ℂ) - (2 : ℂ) • (a x * b x) - (4 : ℂ) • (d x * d x) := by
      intro x
      have hba := hab x x
      simp only [hd, smul_mul_assoc, mul_smul_comm, smul_smul]
      have e : (a x - b x) * (a x - b x) = a x * a x + b x * b x - (2 : ℂ) • (a x * b x) := by
        rw [two_smul]
        noncomm_ring
        rw [hba]
        abel
      rw [e]
      norm_num
      module
    simp only [this, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hS, hmdef, smul_smul]
    norm_cast
  -- the sum of squares
  set SOS : Matrix n n ℂ := ((r : ℂ) • (1 : Matrix n n ℂ) - T) * ((r : ℂ) • 1 - T) +
      ((2 * r + 2 - m : ℝ) : ℂ) • ∑ x, d x * d x +
      (1 / 2 : ℂ) • ∑ x, ∑ y, (d x * s x - d y * s y) * (d x * s x - d y * s y) with hSOS
  have hSOSpsd : SOS.PosSemidef := by
    have hrT : ((r : ℂ) • (1 : Matrix n n ℂ) - T).IsHermitian := by
      simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, hTH.eq]
    have h1 : (((r : ℂ) • (1 : Matrix n n ℂ) - T) * ((r : ℂ) • 1 - T)).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self ((r : ℂ) • (1 : Matrix n n ℂ) - T)
      rwa [hrT.eq] at this
    have h3 : (∑ x, d x * d x).PosSemidef := posSemidef_sum _ fun x _ => by
      have := posSemidef_conjTranspose_mul_self (d x)
      rwa [(hdH x).eq] at this
    have h4 : (∑ x, ∑ y, (d x * s x - d y * s y) * (d x * s x - d y * s y)).PosSemidef :=
      posSemidef_sum _ fun x _ => posSemidef_sum _ fun y _ => by
        have hH : (d x * s x - d y * s y).IsHermitian := (hXH x).sub (hXH y)
        have := posSemidef_conjTranspose_mul_self (d x * s x - d y * s y)
        rwa [hH.eq] at this
    have hc2 : (0 : ℂ) ≤ ((2 * r + 2 - m : ℝ) : ℂ) := Complex.zero_le_real.mpr (by linarith)
    have hc3 : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.zero_le_real.mpr (by norm_num)
    exact (h1.add (h3.smul hc2)).add (h4.smul hc3)
  -- `r · target = SOS`
  have hkey : (r : ℂ) • (((2 * m + 2 * r : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      ∑ x, (1 + a x * b x + (a x + b x) * s x) -
      (((r + 1) / (2 * r) : ℝ) : ℂ) • ∑ x, ((1 - a x * a x) + (1 - b x * b x))) = SOS := by
    have hm2 : (m : ℂ) = (r : ℂ) ^ 2 := by rw [← hrm]; push_cast; ring
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hrc : (r : ℂ) * (((r + 1) / (2 * r) : ℝ) : ℂ) = ((r : ℂ) + 1) / 2 := by
      push_cast
      field_simp
    rw [hsum1, hSOS, hcontr, hsq]
    have hexp : ((r : ℂ) • (1 : Matrix n n ℂ) - T) * ((r : ℂ) • 1 - T) =
        ((r : ℂ) ^ 2) • (1 : Matrix n n ℂ) - (2 * (r : ℂ)) • T + T * T := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
        Matrix.mul_one]
      module
    rw [hexp, hTD, smul_sub, smul_smul, hrc]
    push_cast
    rw [hm2]
    module
  have hrinv : (0 : ℂ) ≤ ((r⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)
  have := hSOSpsd.smul hrinv
  rw [← hkey, smul_smul] at this
  have hr1 : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast hr.ne')
  rwa [hr1, one_smul] at this

/-- **The anticommuting guessing bound.** For pairwise anticommuting Hermitian reflections `s_x`
and Hermitian contractions `a_x`, `b_x` (`a_x` commuting with every `b_y`, both commuting with
every `s_y`), and `r > 0` with `r² = m = |X|` and `m ≤ 2r + 2`:
`Σ_x (1 + a_x b_x + (a_x + b_x) s_x) ≤ (2m + 2r) · 1`. -/
theorem posSemidef_anticommuting_guess (a b s : X → Matrix n n ℂ)
    (ha : ∀ x, (a x).IsHermitian) (hb : ∀ x, (b x).IsHermitian) (hs : ∀ x, (s x).IsHermitian)
    (ha1 : ∀ x, (1 - a x * a x).PosSemidef) (hb1 : ∀ x, (1 - b x * b x).PosSemidef)
    (hab : ∀ x y, a x * b y = b y * a x) (has : ∀ x y, s x * a y = a y * s x)
    (hbs : ∀ x y, s x * b y = b y * s x) (hss : ∀ x, s x * s x = 1)
    (hanti : ∀ x y, x ≠ y → s x * s y + s y * s x = 0) {r : ℝ} (hr : 0 < r)
    (hrm : r ^ 2 = Fintype.card X) (hm : (Fintype.card X : ℝ) ≤ 2 * r + 2) :
    (((2 * Fintype.card X + 2 * r : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      ∑ x, (1 + a x * b x + (a x + b x) * s x)).PosSemidef := by
  have h := posSemidef_anticommuting_guess_slack a b s ha hb hs hab has hbs hss hanti hr hrm hm
  have h2 : (∑ x, ((1 - a x * a x) + (1 - b x * b x))).PosSemidef :=
    posSemidef_sum _ fun x _ => (ha1 x).add (hb1 x)
  have hc : (0 : ℂ) ≤ (((r + 1) / (2 * r) : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  have := h.add (h2.smul hc)
  rwa [sub_add_cancel] at this

end NLQC.Math
