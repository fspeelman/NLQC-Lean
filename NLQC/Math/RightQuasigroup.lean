module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# Right quasigroups

A right quasigroup `(Q, *)` is a set with a binary operation such that every equation
`y * a = b` has a unique solution `y`; equivalently, every right multiplication `y ↦ y * a`
is a bijection (`RightQuasigroup.bijective_mul_right`). Its multiplication table is a square
whose columns are permutations. The unique solution of `l * k = j` is the left division
`ldiv j k` (`mul_ldiv`, `ldiv_mul`, `ldiv_eq_iff`).

A quasigroup also has unique left solutions (`IsQuasigroup`; its table is a Latin square), and
a right loop has a two-sided identity (`IsIdentity`). Every group is a quasigroup with
identity `1` (`ofGroup`, `ofGroup_isQuasigroup`, `ofGroup_isIdentity_one`), with
`ldiv j k = j k⁻¹` (`ofGroup_ldiv`).
-/

namespace NLQC.Math

/-- A **right quasigroup** `(Q, *)`: for all `a, b` the equation `y * a = b` has a unique
solution `y`, i.e. every right multiplication is a bijection. -/
structure RightQuasigroup (Q : Type*) where
  /-- The binary operation `x * y`. -/
  mul : Q → Q → Q
  bijective_mul_right : ∀ a, Function.Bijective fun y => mul y a

namespace RightQuasigroup

variable {Q : Type*} (q : RightQuasigroup Q)

/-- The right multiplication `y ↦ y * a` as a permutation. -/
noncomputable def mulRight (a : Q) : Equiv.Perm Q :=
  Equiv.ofBijective _ (q.bijective_mul_right a)

theorem mulRight_apply (a y : Q) : q.mulRight a y = q.mul y a := rfl

/-- The left division `l(j, k)`: the unique `l` with `l * k = j`. -/
noncomputable def ldiv (j k : Q) : Q := (q.mulRight k).symm j

theorem ldiv_mul (j k : Q) : q.mul (q.ldiv j k) k = j :=
  (q.mulRight k).apply_symm_apply j

theorem mul_ldiv (l k : Q) : q.ldiv (q.mul l k) k = l :=
  (q.mulRight k).symm_apply_apply l

theorem ldiv_eq_iff {j k l : Q} : q.ldiv j k = l ↔ q.mul l k = j := by
  constructor
  · rintro rfl
    exact q.ldiv_mul j k
  · rintro rfl
    exact q.mul_ldiv l k

/-- A quasigroup: also every left multiplication is a bijection (its table is a Latin
square). -/
def IsQuasigroup : Prop := ∀ a, Function.Bijective fun x => q.mul a x

/-- `e` is a two-sided identity: `x * e = x = e * x`. -/
def IsIdentity (e : Q) : Prop := ∀ x, q.mul x e = x ∧ q.mul e x = x

/-- A group as a right quasigroup. -/
def ofGroup (G : Type*) [Group G] : RightQuasigroup G where
  mul x y := x * y
  bijective_mul_right a := (Equiv.mulRight a).bijective

theorem ofGroup_mul {G : Type*} [Group G] (x y : G) : (ofGroup G).mul x y = x * y := rfl

theorem ofGroup_ldiv {G : Type*} [Group G] (j k : G) : (ofGroup G).ldiv j k = j * k⁻¹ := by
  rw [ldiv_eq_iff, ofGroup_mul, inv_mul_cancel_right]

theorem ofGroup_isQuasigroup (G : Type*) [Group G] : (ofGroup G).IsQuasigroup :=
  fun a => (Equiv.mulLeft a).bijective

theorem ofGroup_isIdentity_one (G : Type*) [Group G] : (ofGroup G).IsIdentity 1 :=
  fun x => ⟨mul_one x, one_mul x⟩

end RightQuasigroup

end NLQC.Math
