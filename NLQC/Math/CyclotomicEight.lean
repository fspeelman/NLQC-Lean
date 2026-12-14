module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The cyclotomic integers `ℤ[ζ₈]` with computable arithmetic

`ZOmega` is `ℤ[ω]` with `ω⁴ = -1`: the element `a + b ω + c ω² + d ω³`. Its arithmetic
(`add`, `mul`, `conj` with `ω ↦ ω⁻¹ = -ω³`) is computable, so identities can be decided by
evaluation. The embedding `toC` sends `ω` to `e^{iπ/4} = (1 + i)/√2` (`omegaC`); it is additive
and multiplicative (`toC_add`, `toC_mul`), carries `conj` to complex conjugation
(`toC_conj`), and is injective (`toC_eq_zero`, by the irrationality of `√2`).

The ring contains `i = ω²`, `√2 = ω - ω³` and all eighth roots of unity `±ωᵏ`.
-/

namespace NLQC.Math

/-- `a + b ω + c ω² + d ω³ ∈ ℤ[ζ₈]` (`ω⁴ = -1`). -/
@[ext]
structure ZOmega where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace ZOmega

instance : Zero ZOmega := ⟨⟨0, 0, 0, 0⟩⟩
instance : One ZOmega := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add ZOmega := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg ZOmega := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub ZOmega := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul ZOmega :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
    x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
    x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
    x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩⟩

/-- Complex conjugation `ω ↦ ω⁻¹ = -ω³`. -/
def conj (x : ZOmega) : ZOmega := ⟨x.a, -x.d, -x.c, -x.b⟩

/-- Natural powers. -/
def npow (x : ZOmega) : ℕ → ZOmega
  | 0 => 1
  | n + 1 => x * npow x n

/-- `ω`. -/
def omega : ZOmega := ⟨0, 1, 0, 0⟩

/-- `ωᵏ`, computed as `ω^(k mod 8)`. -/
def omegaPow (k : ℕ) : ZOmega := npow omega (k % 8)

theorem zero_def : (0 : ZOmega) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : ZOmega) = ⟨1, 0, 0, 0⟩ := rfl
theorem add_def (x y : ZOmega) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
theorem neg_def (x : ZOmega) : -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := rfl
theorem sub_def (x y : ZOmega) : x - y = ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩ := rfl
theorem mul_def (x y : ZOmega) : x * y =
    ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
      x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
      x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
      x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩ := rfl

section Ring

variable (x y : ZOmega)

@[simp] theorem zero_a : (0 : ZOmega).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZOmega).b = 0 := rfl
@[simp] theorem zero_c : (0 : ZOmega).c = 0 := rfl
@[simp] theorem zero_d' : (0 : ZOmega).d = 0 := rfl
@[simp] theorem one_a : (1 : ZOmega).a = 1 := rfl
@[simp] theorem one_b : (1 : ZOmega).b = 0 := rfl
@[simp] theorem one_c : (1 : ZOmega).c = 0 := rfl
@[simp] theorem one_d' : (1 : ZOmega).d = 0 := rfl
@[simp] theorem add_a : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d' : (x + y).d = x.d + y.d := rfl
@[simp] theorem neg_a : (-x).a = -x.a := rfl
@[simp] theorem neg_b : (-x).b = -x.b := rfl
@[simp] theorem neg_c : (-x).c = -x.c := rfl
@[simp] theorem neg_d' : (-x).d = -x.d := rfl
@[simp] theorem sub_a : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_d' : (x - y).d = x.d - y.d := rfl
@[simp] theorem mul_a : (x * y).a = x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b := rfl
@[simp] theorem mul_b : (x * y).b = x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c := rfl
@[simp] theorem mul_c : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d := rfl
@[simp] theorem mul_d' : (x * y).d = x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a := rfl

end Ring

instance addCommGroup : AddCommGroup ZOmega := by
  refine
  { zero := (0 : ZOmega)
    add := (· + ·)
    neg := Neg.neg
    sub := (· - ·)
    nsmul := @nsmulRec ZOmega ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec ZOmega ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec ZOmega ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    sub_eq_add_neg := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

instance : NatCast ZOmega := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast ZOmega := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

@[simp] theorem intCast_a (n : ℤ) : (n : ZOmega).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : ZOmega).b = 0 := rfl
@[simp] theorem intCast_c (n : ℤ) : (n : ZOmega).c = 0 := rfl
@[simp] theorem intCast_d (n : ℤ) : (n : ZOmega).d = 0 := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : ZOmega).a = n := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : ZOmega).b = 0 := rfl
@[simp] theorem natCast_c (n : ℕ) : (n : ZOmega).c = 0 := rfl
@[simp] theorem natCast_d (n : ℕ) : (n : ZOmega).d = 0 := rfl

instance addGroupWithOne : AddGroupWithOne ZOmega :=
  { ZOmega.addCommGroup with
    natCast_zero := by ext <;> simp
    natCast_succ := fun n => by ext <;> simp
    intCast_negSucc := fun n => by ext <;> simp [Int.negSucc_eq]
    intCast_ofNat := fun _ => by ext <;> simp }

instance commRing : CommRing ZOmega := by
  refine
  { ZOmega.addGroupWithOne with
    npow := @npowRec ZOmega ⟨1⟩ ⟨(· * ·)⟩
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

/-! ### The embedding into `ℂ` -/

/-- `ω = e^{iπ/4} = (√2/2)(1 + i)`. -/
noncomputable def omegaC : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)

theorem omegaC_sq : omegaC ^ 2 = Complex.I := by
  have h : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [omegaC, mul_pow, h]
  ring_nf
  rw [Complex.I_sq]; ring

theorem omegaC_four : omegaC ^ 4 = -1 := by
  rw [show omegaC ^ 4 = (omegaC ^ 2) ^ 2 by ring, omegaC_sq, Complex.I_sq]

theorem star_omegaC : star omegaC = -omegaC ^ 3 := by
  have hs : star ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have h : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [omegaC, star_mul', hs, star_add, star_one, Complex.star_def, Complex.conj_I]
  have : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)) ^ 3 =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 * (1 + Complex.I) ^ 3 := by
    ring
  rw [this, h]
  ring_nf
  rw [Complex.I_sq, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  ring

/-- The embedding `ℤ[ζ₈] → ℂ`. -/
noncomputable def toC (x : ZOmega) : ℂ :=
  x.a + x.b * omegaC + x.c * omegaC ^ 2 + x.d * omegaC ^ 3

@[simp] theorem toC_zero : toC 0 = 0 := by simp [toC, zero_def]
@[simp] theorem toC_one : toC 1 = 1 := by simp [toC, one_def]

theorem toC_add (x y : ZOmega) : toC (x + y) = toC x + toC y := by
  simp only [toC, add_def]; push_cast; ring

@[simp] theorem toC_natCast (n : ℕ) : toC (n : ZOmega) = n := by simp [toC]

@[simp] theorem toC_intCast (n : ℤ) : toC (n : ZOmega) = n := by simp [toC]

theorem toC_neg (x : ZOmega) : toC (-x) = -toC x := by
  simp only [toC, neg_def]; push_cast; ring

theorem toC_sub (x y : ZOmega) : toC (x - y) = toC x - toC y := by
  simp only [toC, sub_def]; push_cast; ring

theorem toC_mul (x y : ZOmega) : toC (x * y) = toC x * toC y := by
  simp only [toC, mul_def]
  push_cast
  linear_combination (-((x.b : ℂ) * y.d + x.c * y.c + x.d * y.b +
    ((x.c : ℂ) * y.d + x.d * y.c) * omegaC + (x.d : ℂ) * y.d * omegaC ^ 2)) * omegaC_four

/-- The embedding as a ring homomorphism. -/
noncomputable def toCHom : ZOmega →+* ℂ where
  toFun := toC
  map_one' := toC_one
  map_mul' := toC_mul
  map_zero' := toC_zero
  map_add' := toC_add

@[simp] theorem toCHom_apply (x : ZOmega) : toCHom x = toC x := rfl

theorem toC_conj (x : ZOmega) : toC (conj x) = star (toC x) := by
  have h3 : star (omegaC ^ 3) = -omegaC := by
    rw [star_pow, star_omegaC]
    linear_combination (-omegaC * (omegaC ^ 4 - 1)) * omegaC_four
  have h2 : star (omegaC ^ 2) = -omegaC ^ 2 := by
    rw [omegaC_sq, Complex.star_def, Complex.conj_I]
  simp only [toC, conj, star_add, star_mul', h3, h2, star_omegaC, Complex.star_def,
    map_intCast]
  push_cast; ring

theorem toC_npow (x : ZOmega) (n : ℕ) : toC (npow x n) = toC x ^ n := by
  induction n with
  | zero => simp [npow]
  | succ n ih => rw [npow, toC_mul, ih, pow_succ, mul_comm]

theorem toC_omega : toC omega = omegaC := by simp [toC, omega]

theorem toC_omegaPow (k : ℕ) : toC (omegaPow k) = omegaC ^ k := by
  have h8 : omegaC ^ 8 = 1 := by
    rw [show omegaC ^ 8 = (omegaC ^ 4) ^ 2 by ring, omegaC_four]; norm_num
  rw [omegaPow, toC_npow, toC_omega]
  conv_rhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, h8, one_pow, one_mul]

theorem omegaC_eq : omegaC = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    Complex.I := by
  rw [omegaC]; ring

theorem omegaC_cube : omegaC ^ 3 = -((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    Complex.I := by
  rw [show omegaC ^ 3 = omegaC ^ 2 * omegaC by ring, omegaC_sq, omegaC_eq]
  linear_combination ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I_sq

/-- Real and imaginary parts of the embedding. -/
theorem toC_eq_re_im (x : ZOmega) : toC x =
    ((x.a + Real.sqrt 2 / 2 * (x.b - x.d) : ℝ) : ℂ) +
      ((x.c + Real.sqrt 2 / 2 * (x.b + x.d) : ℝ) : ℂ) * Complex.I := by
  rw [toC, omegaC_sq, omegaC_cube, omegaC_eq]
  push_cast; ring

/-- **Injectivity**: only `0` embeds to `0` (`√2` is irrational). -/
theorem toC_eq_zero {x : ZOmega} (h : toC x = 0) : x = 0 := by
  rw [toC_eq_re_im] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  have hs := irrational_sqrt_two
  have hbd : x.b = x.d := by
    by_contra hne
    have hne' : ((x.b : ℝ) - x.d) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    apply hs.ne_rational (-2 * x.a) (x.b - x.d)
    push_cast
    field_simp
    linarith
  have hbd' : x.b + x.d = 0 := by
    by_contra hne
    have hne' : ((x.b : ℝ) + x.d) ≠ 0 := by exact_mod_cast hne
    apply hs.ne_rational (-2 * x.c) (x.b + x.d)
    push_cast
    field_simp
    linarith
  have hb : x.b = 0 := by omega
  have hd : x.d = 0 := by omega
  rw [hb, hd] at hre him
  simp only [Int.cast_zero, sub_self, mul_zero, add_zero, mul_one] at hre him
  ext
  · show x.a = 0; exact_mod_cast hre
  · exact hb
  · show x.c = 0
    have : (x.c : ℝ) = 0 := by linarith
    exact_mod_cast this
  · exact hd

theorem toC_ne_zero {x : ZOmega} (h : x ≠ 0) : toC x ≠ 0 := fun h' => h (toC_eq_zero h')

theorem toC_injective : Function.Injective toC := fun x y h => by
  have : toC (x - y) = 0 := by rw [toC_sub, h, sub_self]
  have h0 := toC_eq_zero this
  ext
  · have := congrArg ZOmega.a h0; simp [sub_def, zero_def] at this; omega
  · have := congrArg ZOmega.b h0; simp [sub_def, zero_def] at this; omega
  · have := congrArg ZOmega.c h0; simp [sub_def, zero_def] at this; omega
  · have := congrArg ZOmega.d h0; simp [sub_def, zero_def] at this; omega

/-- `√2 = ω - ω³`. -/
def sqrtTwo : ZOmega := ⟨0, 1, 0, -1⟩

theorem toC_sqrtTwo : toC sqrtTwo = (Real.sqrt 2 : ℂ) := by
  rw [toC_eq_re_im]
  simp only [sqrtTwo]
  push_cast; ring

end ZOmega

end NLQC.Math
