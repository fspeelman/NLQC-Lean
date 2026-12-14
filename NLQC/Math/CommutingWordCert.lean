module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import NLQC.Math.OperatorGram

@[expose] public section

/-!
# Sum-of-squares certificates for two commuting families of effects
-/

namespace NLQC.Math.CommutingWordCert

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Type*}

/-! ### Letters, words and normal forms -/

/-- The letter `a_s`, with `a_none = 1`. -/
def letter (a : X → Matrix n n ℂ) : Option X → Matrix n n ℂ
  | none => 1
  | some x => a x

/-- The word `a_s a_{s'} b_t b_{t'}`. -/
def word (a b : X → Matrix n n ℂ) (s s' t t' : Option X) : Matrix n n ℂ :=
  letter a s * letter a s' * (letter b t * letter b t')

/-- Merging the coefficients of `a_x · 1` and `1 · a_x` into the second one. -/
def pairSum {R : Type*} [AddCommMonoid R] (f : Option X → Option X → R) :
    Option X → Option X → R
  | none, none => f none none
  | none, some x => f none (some x) + f (some x) none
  | some _, none => 0
  | some x, some x' => f (some x) (some x')

/-- **The normal form** of a coefficient function on words (both parties merged). -/
def nf {R : Type*} [AddCommMonoid R] (c : Option X → Option X → Option X → Option X → R)
    (s s' t t' : Option X) : R :=
  pairSum (fun s s' => pairSum (fun t t' => c s s' t t') t t') s s'

theorem map_pairSum {R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S)
    (f : Option X → Option X → R) (s s' : Option X) :
    φ (pairSum f s s') = pairSum (fun s s' => φ (f s s')) s s' := by
  cases s <;> cases s' <;> simp [pairSum]

theorem map_nf {R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S)
    (c : Option X → Option X → Option X → Option X → R) (s s' t t' : Option X) :
    φ (nf c s s' t t') = nf (fun s s' t t' => φ (c s s' t t')) s s' t t' := by
  simp only [nf, map_pairSum]

/-- Merging coefficients does not change a sum over symmetric terms. -/
theorem sum_smul_pairSum [Fintype X] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Option X → Option X → ℂ) (g : Option X → Option X → M)
    (hg : ∀ x, g (some x) none = g none (some x)) :
    ∑ s, ∑ s', f s s' • g s s' = ∑ s, ∑ s', pairSum f s s' • g s s' := by
  simp only [Fintype.sum_option, pairSum, hg, add_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_const_zero]
  abel

theorem word_some_none_left (a b : X → Matrix n n ℂ) (x : X) (t t' : Option X) :
    word a b (some x) none t t' = word a b none (some x) t t' := by
  simp [word, letter]

theorem word_some_none_right (a b : X → Matrix n n ℂ) (s s' : Option X) (y : X) :
    word a b s s' (some y) none = word a b s s' none (some y) := by
  simp [word, letter]

/-- Merging the first party's coefficients in a four-index sum. -/
theorem sum_smul_pairSum_outer [Fintype X] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : Option X → Option X → Option X → Option X → ℂ)
    (w : Option X → Option X → Option X → Option X → M)
    (hw : ∀ x t t', w (some x) none t t' = w none (some x) t t') :
    ∑ s, ∑ s', ∑ t, ∑ t', d s s' t t' • w s s' t t' =
      ∑ s, ∑ s', ∑ t, ∑ t', pairSum (fun s s' => d s s' t t') s s' • w s s' t t' := by
  simp only [Fintype.sum_option, pairSum, hw, add_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero]
  abel

/-- **Normal forms do not change the operator.** -/
theorem sum_smul_word_nf [Fintype X] (a b : X → Matrix n n ℂ)
    (c : Option X → Option X → Option X → Option X → ℂ) :
    ∑ s, ∑ s', ∑ t, ∑ t', c s s' t t' • word a b s s' t t' =
      ∑ s, ∑ s', ∑ t, ∑ t', nf c s s' t t' • word a b s s' t t' := by
  have h1 : ∀ s s', ∑ t, ∑ t', c s s' t t' • word a b s s' t t' =
      ∑ t, ∑ t', pairSum (fun t t' => c s s' t t') t t' • word a b s s' t t' := fun s s' =>
    sum_smul_pairSum _ _ fun y => word_some_none_right a b s s' y
  simp only [h1]
  exact sum_smul_pairSum_outer _ _ fun x t t' => word_some_none_left a b x t t'

/-! ### Positivity of the three kinds of terms -/

omit [DecidableEq n] in
/-- **Scalar Gram matrices**: for `G ≥ 0` and any matrices `S_i`, `Σ_{i,j} G_ij S_i† S_j ≥ 0`. -/
theorem posSemidef_sum_smul_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.PosSemidef) (S : ι → Matrix n n ℂ) :
    (∑ i, ∑ j, G i j • ((S i)ᴴ * S j)).PosSemidef := by
  obtain ⟨C, rfl⟩ := exists_eq_conjTranspose_mul_self hG
  have e : ∀ k, (∑ i, C k i • S i)ᴴ * (∑ j, C k j • S j) =
      ∑ i, ∑ j, (star (C k i) * C k j) • ((S i)ᴴ * S j) := fun k => by
    rw [conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : ∑ i, ∑ j, (Cᴴ * C) i j • ((S i)ᴴ * S j) =
      ∑ k, (∑ i, C k i • S i)ᴴ * (∑ j, C k j • S j) :=
    calc ∑ i, ∑ j, (Cᴴ * C) i j • ((S i)ᴴ * S j) =
          ∑ i, ∑ j, ∑ k, (star (C k i) * C k j) • ((S i)ᴴ * S j) := by
          simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul]
      _ = ∑ i, ∑ k, ∑ j, (star (C k i) * C k j) • ((S i)ᴴ * S j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (star (C k i) * C k j) • ((S i)ᴴ * S j) := Finset.sum_comm
      _ = _ := by simp only [e]
  rw [h]
  exact posSemidef_sum _ fun k _ => posSemidef_conjTranspose_mul_self _

variable [Fintype X] {a b : X → Matrix n n ℂ}

omit [Fintype n] [Fintype X] in
theorem isHermitian_letter (ha : ∀ x, (a x).IsHermitian) (s : Option X) :
    (letter a s).IsHermitian := by
  cases s
  · exact isHermitian_one
  · exact ha _

omit [Fintype X] in
theorem letter_mul_letter_comm (hab : ∀ x y, a x * b y = b y * a x) (s t : Option X) :
    letter a s * letter b t = letter b t * letter a s := by
  cases s <;> cases t <;> simp [letter, hab]

omit [Fintype X] in
/-- `(a_s b_t)† (a_{s'} b_{t'}) = a_s a_{s'} b_t b_{t'}`. -/
theorem conjTranspose_mul_eq_word (ha : ∀ x, (a x).IsHermitian) (hb : ∀ y, (b y).IsHermitian)
    (hab : ∀ x y, a x * b y = b y * a x) (s t s' t' : Option X) :
    (letter a s * letter b t)ᴴ * (letter a s' * letter b t') = word a b s s' t t' := by
  rw [conjTranspose_mul, (isHermitian_letter ha s).eq, (isHermitian_letter hb t).eq, word]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (letter b t) (letter a s), ← letter_mul_letter_comm hab s t,
    Matrix.mul_assoc, ← Matrix.mul_assoc (letter b t) (letter a s'),
    ← letter_mul_letter_comm hab s' t, Matrix.mul_assoc]

omit [Fintype X] in
/-- The first party's localizing term `b_t (a x - (a x)²) b_{t'}`. -/
theorem letter_mul_locA (hb : ∀ y, (b y).IsHermitian) (hab : ∀ x y, a x * b y = b y * a x)
    (x : X) (t t' : Option X) :
    (letter b t)ᴴ * (a x - a x * a x) * letter b t' =
      word a b none (some x) t t' - word a b (some x) (some x) t t' := by
  have h1 : letter b t * a x = a x * letter b t :=
    (letter_mul_letter_comm (a := a) hab (some x) t).symm
  have hc : letter b t * (a x - a x * a x) = (a x - a x * a x) * letter b t :=
    calc letter b t * (a x - a x * a x) = letter b t * a x - letter b t * a x * a x := by
          rw [Matrix.mul_sub, Matrix.mul_assoc]
      _ = a x * letter b t - a x * (a x * letter b t) := by rw [h1, Matrix.mul_assoc, h1]
      _ = (a x - a x * a x) * letter b t := by rw [Matrix.sub_mul, Matrix.mul_assoc]
  rw [(isHermitian_letter hb t).eq, hc, word, word]
  simp only [letter, Matrix.one_mul, Matrix.mul_assoc, Matrix.sub_mul]

omit [Fintype X] in
/-- The second party's localizing term `a_s (b y - (b y)²) a_{s'}`. -/
theorem letter_mul_locB (ha : ∀ x, (a x).IsHermitian) (hab : ∀ x y, a x * b y = b y * a x)
    (y : X) (s s' : Option X) :
    (letter a s)ᴴ * (b y - b y * b y) * letter a s' =
      word a b s s' none (some y) - word a b s s' (some y) (some y) := by
  have h1 : b y * letter a s' = letter a s' * b y :=
    (letter_mul_letter_comm (b := b) hab s' (some y)).symm
  have hc : (b y - b y * b y) * letter a s' = letter a s' * (b y - b y * b y) :=
    calc (b y - b y * b y) * letter a s' = b y * letter a s' - b y * (b y * letter a s') := by
          rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = letter a s' * b y - letter a s' * b y * b y := by
          rw [h1, ← Matrix.mul_assoc, h1]
      _ = letter a s' * (b y - b y * b y) := by rw [Matrix.mul_sub, Matrix.mul_assoc]
  rw [(isHermitian_letter ha s).eq, Matrix.mul_assoc, hc, word, word]
  simp only [letter, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_sub]

omit [Fintype X] [DecidableEq n] in
/-- Localizing sums are positive: `Σ_{t,t'} L_{tt'} c_t† Z c_{t'} ≥ 0` for `L ≥ 0`, `Z ≥ 0`. -/
theorem posSemidef_sum_loc [DecidableEq n] {L : Matrix (Option X) (Option X) ℂ}
    [Fintype X] [DecidableEq X] (hL : L.PosSemidef)
    {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) (c : Option X → Matrix n n ℂ) :
    (∑ t, ∑ t', L t t' • ((c t)ᴴ * Z * c t')).PosSemidef := by
  obtain ⟨R, rfl⟩ := exists_eq_conjTranspose_mul_self hZ
  have h : ∀ t t', (c t)ᴴ * (Rᴴ * R) * c t' = (R * c t)ᴴ * (R * c t') := fun t t' => by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h]
  exact posSemidef_sum_smul_conjTranspose_mul hL _

/-! ### The certificate -/

/-- The first party's localizing coefficients: `+LA x t t'` on `a_x b_t b_{t'}` and
`-LA x t t'` on `a_x a_x b_t b_{t'}`. -/
def locA [DecidableEq X] (LA : X → Option X → Option X → ℤ) :
    Option X → Option X → Option X → Option X → ℤ
  | none, some x, t, t' => LA x t t'
  | some x, some x', t, t' => if x = x' then -LA x t t' else 0
  | _, _, _, _ => 0

/-- The second party's localizing coefficients. -/
def locB [DecidableEq X] (LB : X → Option X → Option X → ℤ) :
    Option X → Option X → Option X → Option X → ℤ
  | s, s', none, some y => LB y s s'
  | s, s', some y, some y' => if y = y' then -LB y s s' else 0
  | _, _, _, _ => 0

/-- **The certificate coefficients**: Gram part plus both localizing parts. -/
def certCoef [DecidableEq X] (G : Option X × Option X → Option X × Option X → ℤ)
    (LA LB : X → Option X → Option X → ℤ) (s s' t t' : Option X) : ℤ :=
  G (s, t) (s', t') + locA LA s s' t t' + locB LB s s' t t'

omit [Fintype n] [DecidableEq n] in
theorem sum_comm_four {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → α → M) :
    ∑ s, ∑ s', ∑ t, ∑ t', f s s' t t' = ∑ t, ∑ t', ∑ s, ∑ s', f s s' t t' :=
  calc ∑ s, ∑ s', ∑ t, ∑ t', f s s' t t' = ∑ s, ∑ t, ∑ s', ∑ t', f s s' t t' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t, ∑ s, ∑ s', ∑ t', f s s' t t' := Finset.sum_comm
    _ = ∑ t, ∑ s, ∑ t', ∑ s', f s s' t t' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ t, ∑ t', ∑ s, ∑ s', f s s' t t' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype n] [DecidableEq n] in
theorem sum_comm_three {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : β → α → α → M) : ∑ x, ∑ t, ∑ t', f x t t' = ∑ t, ∑ t', ∑ x, f x t t' :=
  calc ∑ x, ∑ t, ∑ t', f x t t' = ∑ t, ∑ x, ∑ t', f x t t' := Finset.sum_comm
    _ = ∑ t, ∑ t', ∑ x, f x t t' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_locA_smul_word [DecidableEq X] (LA : X → Option X → Option X → ℤ) :
    ∑ s, ∑ s', ∑ t, ∑ t', ((locA LA s s' t t' : ℤ) : ℂ) • word a b s s' t t' =
      ∑ x, ∑ t, ∑ t', ((LA x t t' : ℤ) : ℂ) •
        (word a b none (some x) t t' - word a b (some x) (some x) t t') := by
  rw [sum_comm_four, sum_comm_three (α := Option X) (β := X) (M := Matrix n n ℂ)]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  simp only [Fintype.sum_option, locA, Int.cast_zero, zero_smul, zero_add, Int.cast_ite,
    Int.cast_neg, ite_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_smul,
    Finset.sum_neg_distrib, smul_sub, Finset.sum_sub_distrib]
  abel

theorem sum_locB_smul_word [DecidableEq X] (LB : X → Option X → Option X → ℤ) :
    ∑ s, ∑ s', ∑ t, ∑ t', ((locB LB s s' t t' : ℤ) : ℂ) • word a b s s' t t' =
      ∑ y, ∑ s, ∑ s', ((LB y s s' : ℤ) : ℂ) •
        (word a b s s' none (some y) - word a b s s' (some y) (some y)) := by
  have h : ∀ s s', ∑ t, ∑ t', ((locB LB s s' t t' : ℤ) : ℂ) • word a b s s' t t' =
      ∑ y, ((LB y s s' : ℤ) : ℂ) •
        (word a b s s' none (some y) - word a b s s' (some y) (some y)) := fun s s' => by
    simp only [Fintype.sum_option, locB, Int.cast_zero, zero_smul, zero_add, smul_sub,
      Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, Int.cast_neg, neg_smul]
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  simp only [h]
  conv_rhs => rw [sum_comm_three]

/-- **Soundness of the certificate.** If the normal forms of the certificate coefficients and of
the target `c` agree, the Gram matrix `G` and the localizing matrices `LA x`, `LB y` are positive
semidefinite, and the families are commuting effects, then `Σ c · word ≥ 0`. -/
theorem posSemidef_sum_word_of_cert [DecidableEq X] (ha : ∀ x, (a x).IsHermitian)
    (hb : ∀ y, (b y).IsHermitian) (hab : ∀ x y, a x * b y = b y * a x)
    (ha2 : ∀ x, (a x - a x * a x).PosSemidef) (hb2 : ∀ y, (b y - b y * b y).PosSemidef)
    (G : Option X × Option X → Option X × Option X → ℤ)
    (hG : (Matrix.of fun i j => (G i j : ℂ)).PosSemidef)
    (LA LB : X → Option X → Option X → ℤ)
    (hLA : ∀ x, (Matrix.of fun t t' => (LA x t t' : ℂ)).PosSemidef)
    (hLB : ∀ y, (Matrix.of fun s s' => (LB y s s' : ℂ)).PosSemidef)
    (c : Option X → Option X → Option X → Option X → ℤ)
    (hc : ∀ s s' t t', nf (certCoef G LA LB) s s' t t' = nf c s s' t t') :
    (∑ s, ∑ s', ∑ t, ∑ t', ((c s s' t t' : ℤ) : ℂ) • word a b s s' t t').PosSemidef := by
  have e1 := sum_smul_word_nf a b fun s s' t t' => ((c s s' t t' : ℤ) : ℂ)
  have e2 := sum_smul_word_nf a b fun s s' t t' => ((certCoef G LA LB s s' t t' : ℤ) : ℂ)
  have hnf : ∀ s s' t t', nf (fun s s' t t' => ((c s s' t t' : ℤ) : ℂ)) s s' t t' =
      nf (fun s s' t t' => ((certCoef G LA LB s s' t t' : ℤ) : ℂ)) s s' t t' :=
    fun s s' t t' => by
      have hm : ∀ (d : Option X → Option X → Option X → Option X → ℤ),
          ((nf d s s' t t' : ℤ) : ℂ) = nf (fun s s' t t' => ((d s s' t t' : ℤ) : ℂ)) s s' t t' :=
        fun d => by simpa using map_nf (Int.castAddHom ℂ) d s s' t t'
      rw [← hm, ← hm, hc]
  simp only [hnf] at e1
  rw [e1, ← e2]
  simp only [certCoef, Int.cast_add, add_smul, Finset.sum_add_distrib]
  rw [sum_locA_smul_word, sum_locB_smul_word]
  refine (PosSemidef.add ?_ ?_).add ?_
  · -- the Gram part
    have h := posSemidef_sum_smul_conjTranspose_mul hG fun i => letter a i.1 * letter b i.2
    simp only [of_apply, conjTranspose_mul_eq_word ha hb hab, Fintype.sum_prod_type] at h
    convert h using 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
  · refine posSemidef_sum _ fun x _ => ?_
    have h := posSemidef_sum_loc (hLA x) (ha2 x) (letter b)
    simp only [of_apply, letter_mul_locA hb hab] at h
    exact h
  · refine posSemidef_sum _ fun y _ => ?_
    have h := posSemidef_sum_loc (hLB y) (hb2 y) (letter a)
    simp only [of_apply, letter_mul_locB ha hab] at h
    exact h

end NLQC.Math.CommutingWordCert
