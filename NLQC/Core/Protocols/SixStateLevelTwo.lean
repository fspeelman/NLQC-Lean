module

public import NLQC.Math.KeyedListSum
public import NLQC.Math.PsdCertRows
public import Mathlib.Data.Nat.Pairing

@[expose] public section

/-!
# The second-level relaxation of the lossy six-state game: kernel-evaluable certificates
-/

namespace NLQC.Core.SixStateLevelTwo

open NLQC.Math NLQC.Math.KeyedSum

/-! ### Words -/

/-- **The normal form of a word** for projective measurements (`none`: the zero operator). -/
def rdW : List ℕ → Option (List ℕ)
  | [] => some []
  | l :: w =>
    match rdW w with
    | none => none
    | some [] => some [l]
    | some (m :: u) =>
      if l = m then some (m :: u) else if l / 2 = m / 2 then none else some (l :: m :: u)

/-- Swap of the two outcomes of the `Y` basis (letters `2 ↔ 3`). -/
def piL (l : ℕ) : ℕ := if l = 2 then 3 else if l = 3 then 2 else l

/-- The code of a word (bijective base `7`, digits `l + 1`). -/
def encW : List ℕ → ℕ
  | [] => 0
  | l :: w => l + 1 + 7 * encW w

/-- Decoding of word codes, with fuel. -/
def decW : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else (n % 7 - 1) :: decW k (n / 7)

/-! ### Entries -/

/-- **An entry**: a word-pair code and a Gaussian-integer `2 × 2` block (real and imaginary
parts, row by row). -/
structure Ent where
  /-- `Nat.pair (encW α) (encW β)`. -/
  code : ℕ
  /-- Real part, entry `(0, 0)`. -/
  re00 : ℤ
  /-- Real part, entry `(0, 1)`. -/
  re01 : ℤ
  /-- Real part, entry `(1, 0)`. -/
  re10 : ℤ
  /-- Real part, entry `(1, 1)`. -/
  re11 : ℤ
  /-- Imaginary part, entry `(0, 0)`. -/
  im00 : ℤ
  /-- Imaginary part, entry `(0, 1)`. -/
  im01 : ℤ
  /-- Imaginary part, entry `(1, 0)`. -/
  im10 : ℤ
  /-- Imaginary part, entry `(1, 1)`. -/
  im11 : ℤ
  deriving DecidableEq

/-- The sum of two entries (code of the first). -/
def Ent.add (e f : Ent) : Ent :=
  ⟨e.code, e.re00 + f.re00, e.re01 + f.re01, e.re10 + f.re10, e.re11 + f.re11,
    e.im00 + f.im00, e.im01 + f.im01, e.im10 + f.im10, e.im11 + f.im11⟩

/-- A nonzero block. -/
def Ent.nz (e : Ent) : Bool :=
  e.re00 != 0 || e.re01 != 0 || e.re10 != 0 || e.re11 != 0 ||
    e.im00 != 0 || e.im01 != 0 || e.im10 != 0 || e.im11 != 0

/-- **The normal form** of a list of entries. -/
def nf (l : List Ent) : List Ent :=
  normal Ent.code (fun e f => e.code == f.code) Ent.add Ent.nz l

/-- The code of the word pair `(rev a ++ a', rev b ++ b')`, if it is not zero. -/
def keyOf (a a' b b' : List ℕ) : Option ℕ :=
  match rdW (a.reverse ++ a'), rdW (b.reverse ++ b') with
  | some α, some β => some (Nat.pair (encW α) (encW β))
  | _, _ => none

/-- An entry with real block `y` (phase `0`), `i y` (phase `1`) or `-i y` (phase `2`). -/
def mkEnt (k : Option ℕ) (ph : ℕ) (y00 y01 y10 y11 : ℤ) : List Ent :=
  match k with
  | none => []
  | some c =>
    match ph with
    | 0 => [⟨c, y00, y01, y10, y11, 0, 0, 0, 0⟩]
    | 1 => [⟨c, 0, 0, 0, 0, y00, y01, y10, y11⟩]
    | _ => [⟨c, 0, 0, 0, 0, -y00, -y01, -y10, -y11⟩]

/-- **The entries of `L_s† L_t ⊗ y`** for `s = (a, b)`, `t = (a', b')`. -/
def pairEnts (a b a' b' : List ℕ) (y00 y01 y10 y11 : ℤ) : List Ent :=
  mkEnt (keyOf a a' b b') 0 y00 y01 y10 y11 ++
    mkEnt (keyOf (a.map piL) (a'.map piL) (b.map piL) (b'.map piL)) 0 y00 y01 y10 y11 ++
    mkEnt (keyOf a (a'.map piL) b (b'.map piL)) 1 y00 y01 y10 y11 ++
    mkEnt (keyOf (a.map piL) a' (b.map piL) b') 2 y00 y01 y10 y11

/-- The entries of a row pair `s` (rows `2s`, `2s + 1` of `N`), along the column words. -/
def rowEnts (a b : List ℕ) : List (List ℕ) → List (List ℕ) → List ℤ → List ℤ → List Ent
  | a' :: as', b' :: bs', y00 :: y01 :: r0, y10 :: y11 :: r1 =>
    pairEnts a b a' b' y00 y01 y10 y11 ++ rowEnts a b as' bs' r0 r1
  | _, _, _, _ => []

/-- The entries of the row pairs `s ∈ [lo, hi)` (rows given from row pair `s₀` on). -/
def allEnts (lo hi : ℕ) (WA WB : List (List ℕ)) :
    ℕ → List (List ℕ) → List (List ℕ) → List (List ℤ) → List Ent
  | s, a :: as, b :: bs, r0 :: r1 :: rs =>
    (if lo ≤ s ∧ s < hi then rowEnts a b WA WB r0 r1 else []) ++
      allEnts lo hi WA WB (s + 1) as bs rs
  | _, _, _, _ => []

/-! ### The target -/

/-- Twice the real parts of the six-state effects `V^x_a` (Lean bases `X, Y, Z`). -/
def v2r : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, a, r, r' => if r = r' then 1 else (if a = 0 then 1 else -1)
  | 1, _, r, r' => if r = r' then 1 else 0
  | _, a, r, r' => if r = r' then (if r = 0 then (if a = 0 then 2 else 0)
      else (if a = 0 then 0 else 2)) else 0

/-- Twice the imaginary parts of the six-state effects. -/
def v2i : ℕ → ℕ → ℕ → ℕ → ℤ
  | 1, a, r, r' => if r = r' then 0 else
      (if r = 0 then (if a = 0 then -1 else 1) else (if a = 0 then 1 else -1))
  | _, _, _, _ => 0

/-- The entry `(P^x_a ⊗ Q^x_b) ⊗ (-lam · 1 - [a = b] half (v2r + i v2i))`. -/
def abEnt (lam half : ℤ) (x a b : ℕ) : Ent :=
  let h : ℤ := if a = b then half else 0
  ⟨Nat.pair (encW [2 * x + a]) (encW [2 * x + b]),
    -lam - h * v2r x a 0 0, -h * v2r x a 0 1, -h * v2r x a 1 0, -lam - h * v2r x a 1 1,
    -h * v2i x a 0 0, -h * v2i x a 0 1, -h * v2i x a 1 0, -h * v2i x a 1 1⟩

/-- The entries of basis `x`: `lam P^x_a ⊗ 1`, `lam 1 ⊗ Q^x_b` and `abEnt`. -/
def basisEnts (lam half : ℤ) (x : ℕ) : List Ent :=
  [⟨Nat.pair (encW [2 * x]) 0, lam, 0, 0, lam, 0, 0, 0, 0⟩,
    ⟨Nat.pair (encW [2 * x + 1]) 0, lam, 0, 0, lam, 0, 0, 0, 0⟩,
    ⟨Nat.pair 0 (encW [2 * x]), lam, 0, 0, lam, 0, 0, 0, 0⟩,
    ⟨Nat.pair 0 (encW [2 * x + 1]), lam, 0, 0, lam, 0, 0, 0, 0⟩,
    abEnt lam half x 0 0, abEnt lam half x 0 1, abEnt lam half x 1 0, abEnt lam half x 1 1]

/-- **The scaled target** `kap · 1 - 2 half Σ_x Correct_x - lam Σ_x ⊥⊥_x` as entries. -/
def tgtEnts (kap lam half : ℤ) : List Ent :=
  ⟨Nat.pair 0 0, kap - 3 * lam, 0, 0, kap - 3 * lam, 0, 0, 0, 0⟩ ::
    (basisEnts lam half 0 ++ basisEnts lam half 1 ++ basisEnts lam half 2)

/-! ### The words of the certificates -/

/-- Alice's parts of the `61` words of the level-two certificates (with `wordsB`): `ε`; `P^x_a`;
`Q^y_b`; `P^x_a Q^y_b` for all letters; `P^x_a P^y_b` with `x < y`. -/
def wordsA : List (List ℕ) := [
  [], [0], [1], [2], [3], [4], [5], [], [], [], [], [], [], [0], [0], [0], [0], [0], [0], [1],
  [1], [1], [1], [1], [1], [2], [2], [2], [2], [2], [2], [3], [3], [3], [3], [3], [3], [4], [4],
  [4], [4], [4], [4], [5], [5], [5], [5], [5], [5], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1,
  3], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5]]

/-- Bob's words of the level-two certificates. -/
def wordsB : List (List ℕ) := [
  [], [], [], [], [], [], [], [0], [1], [2], [3], [4], [5], [0], [1], [2], [3], [4], [5], [0],
  [1], [2], [3], [4], [5], [0], [1], [2], [3], [4], [5], [0], [1], [2], [3], [4], [5], [0], [1],
  [2], [3], [4], [5], [0], [1], [2], [3], [4], [5], [], [], [], [], [], [], [], [], [], [], [],
  []]

/-! ### Certificates -/

/-- **A level-two certificate**: words, the matrix rows (zigzag-encoded), multipliers
`κ = kap / (2 half)`, `λ = lam / (2 half)`, and an `LDLᵀ` certificate of the rows. -/
structure Cert where
  /-- Alice's words. -/
  wa : List (List ℕ)
  /-- Bob's words. -/
  wb : List (List ℕ)
  /-- The rows of `N` (zigzag-encoded). -/
  rows : List (List ℕ)
  /-- `2 half κ`. -/
  kap : ℤ
  /-- `2 half λ`. -/
  lam : ℤ
  /-- Half the scale. -/
  half : ℕ
  /-- The positive-semidefiniteness certificate of `N`. -/
  psd : PsdCert.Data

/-- The rows of `N`. -/
def Cert.rowsZ (C : Cert) : List (List ℤ) := C.rows.map (List.map PsdCert.zz)

/-- The number of words. -/
def Cert.m (C : Cert) : ℕ := C.wa.length

/-- The entries of the row pairs `[lo, hi)`. -/
def Cert.ents (C : Cert) (lo hi : ℕ) : List Ent := allEnts lo hi C.wa C.wb 0 C.wa C.wb C.rowsZ

/-- The words are made of letters `< 6`, have length at most `2`, and are `m` of each. -/
def Cert.WordsOk (C : Cert) : Prop :=
  C.wb.length = C.m ∧ (∀ w ∈ C.wa, w.length ≤ 2 ∧ ∀ l ∈ w, l < 6) ∧
    (∀ w ∈ C.wb, w.length ≤ 2 ∧ ∀ l ∈ w, l < 6)

instance (C : Cert) : Decidable C.WordsOk := by
  unfold Cert.WordsOk
  infer_instance

/-- **The positive-semidefiniteness check** of `N` (a kernel computation; split into row chunks
by `NLQC.Math.PsdCert.rowsOkR_append`). -/
def Cert.PsdOk (C : Cert) : Prop :=
  PsdCert.checkRows (2 * C.m) C.rowsZ C.psd.t (C.psd.d.map PsdCert.zz)
    (C.psd.w.map (List.map PsdCert.zz)) = true

/-- Decoding of a stored entry `[code, zz re00, …, zz im11]`. -/
def entOf : List ℕ → Ent
  | c :: a :: b :: d :: e :: f :: g :: h :: k :: _ =>
    ⟨c, PsdCert.zz a, PsdCert.zz b, PsdCert.zz d, PsdCert.zz e, PsdCert.zz f, PsdCert.zz g,
      PsdCert.zz h, PsdCert.zz k⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end NLQC.Core.SixStateLevelTwo
