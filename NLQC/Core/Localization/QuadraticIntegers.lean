module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact arithmetic in ℤ[√d, i]
-/

namespace NLQC.Core

open Complex

/-! ### The ring `ℤ[√d, i]` -/

/-- `ℤ[√d, i]`: the element `re + reS √d + (im + imS √d) i`. -/
@[ext]
structure ZsqrtI (d : ℕ) where
  re : ℤ
  reS : ℤ
  im : ℤ
  imS : ℤ
  deriving DecidableEq

namespace ZsqrtI

variable {d : ℕ}

instance : Zero (ZsqrtI d) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (ZsqrtI d) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (ZsqrtI d) := ⟨fun x y => ⟨x.re + y.re, x.reS + y.reS, x.im + y.im, x.imS + y.imS⟩⟩
instance : Neg (ZsqrtI d) := ⟨fun x => ⟨-x.re, -x.reS, -x.im, -x.imS⟩⟩
instance : Mul (ZsqrtI d) :=
  ⟨fun x y => ⟨x.re * y.re + d * x.reS * y.reS - x.im * y.im - d * x.imS * y.imS,
    x.re * y.reS + x.reS * y.re - x.im * y.imS - x.imS * y.im,
    x.re * y.im + d * x.reS * y.imS + x.im * y.re + d * x.imS * y.reS,
    x.re * y.imS + x.reS * y.im + x.im * y.reS + x.imS * y.re⟩⟩

@[simp] theorem zero_re : (0 : ZsqrtI d).re = 0 := rfl
@[simp] theorem zero_reS : (0 : ZsqrtI d).reS = 0 := rfl
@[simp] theorem zero_im : (0 : ZsqrtI d).im = 0 := rfl
@[simp] theorem zero_imS : (0 : ZsqrtI d).imS = 0 := rfl
@[simp] theorem one_re : (1 : ZsqrtI d).re = 1 := rfl
@[simp] theorem one_reS : (1 : ZsqrtI d).reS = 0 := rfl
@[simp] theorem one_im : (1 : ZsqrtI d).im = 0 := rfl
@[simp] theorem one_imS : (1 : ZsqrtI d).imS = 0 := rfl

section
variable (x y : ZsqrtI d)
@[simp] theorem add_re : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_reS : (x + y).reS = x.reS + y.reS := rfl
@[simp] theorem add_im : (x + y).im = x.im + y.im := rfl
@[simp] theorem add_imS : (x + y).imS = x.imS + y.imS := rfl
@[simp] theorem neg_re : (-x).re = -x.re := rfl
@[simp] theorem neg_reS : (-x).reS = -x.reS := rfl
@[simp] theorem neg_im : (-x).im = -x.im := rfl
@[simp] theorem neg_imS : (-x).imS = -x.imS := rfl
@[simp] theorem mul_re :
    (x * y).re = x.re * y.re + d * x.reS * y.reS - x.im * y.im - d * x.imS * y.imS := rfl
@[simp] theorem mul_reS : (x * y).reS = x.re * y.reS + x.reS * y.re - x.im * y.imS - x.imS * y.im :=
  rfl
@[simp] theorem mul_im :
    (x * y).im = x.re * y.im + d * x.reS * y.imS + x.im * y.re + d * x.imS * y.reS := rfl
@[simp] theorem mul_imS : (x * y).imS = x.re * y.imS + x.reS * y.im + x.im * y.reS + x.imS * y.re :=
  rfl
end

instance addCommGroup : AddCommGroup (ZsqrtI d) := by
  refine
  { zero := (0 : ZsqrtI d)
    add := (· + ·)
    neg := Neg.neg
    nsmul := @nsmulRec (ZsqrtI d) ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec (ZsqrtI d) ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec (ZsqrtI d) ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

instance : NatCast (ZsqrtI d) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (ZsqrtI d) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

@[simp] theorem intCast_re (n : ℤ) : (n : ZsqrtI d).re = n := rfl
@[simp] theorem intCast_reS (n : ℤ) : (n : ZsqrtI d).reS = 0 := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : ZsqrtI d).im = 0 := rfl
@[simp] theorem intCast_imS (n : ℤ) : (n : ZsqrtI d).imS = 0 := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : ZsqrtI d).re = n := rfl
@[simp] theorem natCast_reS (n : ℕ) : (n : ZsqrtI d).reS = 0 := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : ZsqrtI d).im = 0 := rfl
@[simp] theorem natCast_imS (n : ℕ) : (n : ZsqrtI d).imS = 0 := rfl

instance addGroupWithOne : AddGroupWithOne (ZsqrtI d) :=
  { ZsqrtI.addCommGroup with
    natCast_zero := by ext <;> simp
    natCast_succ := fun n => by ext <;> simp
    intCast_negSucc := fun n => by ext <;> simp [Int.negSucc_eq]
    intCast_ofNat := fun _ => by ext <;> simp }

instance commRing : CommRing (ZsqrtI d) := by
  refine
  { ZsqrtI.addGroupWithOne with
    npow := @npowRec (ZsqrtI d) ⟨1⟩ ⟨(· * ·)⟩
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

@[simp] theorem sub_re (x y : ZsqrtI d) : (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg, add_re, neg_re, ← sub_eq_add_neg]
@[simp] theorem sub_reS (x y : ZsqrtI d) : (x - y).reS = x.reS - y.reS := by
  rw [sub_eq_add_neg, add_reS, neg_reS, ← sub_eq_add_neg]
@[simp] theorem sub_im (x y : ZsqrtI d) : (x - y).im = x.im - y.im := by
  rw [sub_eq_add_neg, add_im, neg_im, ← sub_eq_add_neg]
@[simp] theorem sub_imS (x y : ZsqrtI d) : (x - y).imS = x.imS - y.imS := by
  rw [sub_eq_add_neg, add_imS, neg_imS, ← sub_eq_add_neg]

/-- The conjugation `i ↦ -i` (fixing `√d`). -/
def conj (x : ZsqrtI d) : ZsqrtI d := ⟨x.re, x.reS, -x.im, -x.imS⟩

/-- `√d` as a complex number. -/
noncomputable def sqrtC (d : ℕ) : ℂ := ((√(d : ℝ) : ℝ) : ℂ)

theorem sqrtC_sq : sqrtC d ^ 2 = d := by
  rw [sqrtC, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem star_sqrtC : star (sqrtC d) = sqrtC d := Complex.conj_ofReal _

/-- The embedding `ℤ[√d, i] → ℂ`, `√d ↦ √d`, `i ↦ i`. -/
noncomputable def toComplex : ZsqrtI d →+* ℂ where
  toFun x := x.re + x.reS * sqrtC d + (x.im + x.imS * sqrtC d) * I
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_reS, mul_im, mul_imS]
    push_cast
    linear_combination (-((x.im + x.imS * sqrtC d) * (y.im + y.imS * sqrtC d))) * I_sq +
      (-(x.reS * y.reS - x.imS * y.imS + (x.reS * y.imS + x.imS * y.reS) * I)) * sqrtC_sq
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_reS, add_im, add_imS]
    push_cast
    ring

theorem toComplex_apply (x : ZsqrtI d) :
    toComplex x = x.re + x.reS * sqrtC d + (x.im + x.imS * sqrtC d) * I := rfl

theorem toComplex_conj (x : ZsqrtI d) : toComplex (conj x) = star (toComplex x) := by
  have hs := star_sqrtC (d := d)
  simp only [toComplex_apply, conj, star_add, star_mul', star_intCast, hs, Complex.star_def,
    Complex.conj_I]
  push_cast
  ring

end ZsqrtI

/-- A commutative ring with a conjugation and an embedding into `ℂ` that carries the
conjugation to complex conjugation. -/
structure ConjEmbedding (R : Type) [CommRing R] where
  conj : R → R
  toComplex : R →+* ℂ
  toComplex_conj : ∀ x, toComplex (conj x) = star (toComplex x)

/-- The embedding `ℤ[√d, i] → ℂ` with the conjugation `i ↦ -i`. -/
noncomputable def ZsqrtI.embedding (d : ℕ) : ConjEmbedding (ZsqrtI d) :=
  ⟨ZsqrtI.conj, ZsqrtI.toComplex, ZsqrtI.toComplex_conj⟩

end NLQC.Core
