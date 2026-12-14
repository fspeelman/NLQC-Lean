module

public import NLQC.Math.CommutingWordCert
public import NLQC.Math.CommutingEffectBessel
public import NLQC.Math.PsdCertificate

@[expose] public section

/-!
# The Bessel inequality for two commuting families of five effects
-/

namespace NLQC.Math.BesselFive

open Matrix NLQC.Math.CommutingWordCert
open scoped ComplexOrder

set_option maxRecDepth 100000

/-- Codes of letters: `none ↦ 0`, `some x ↦ x + 1`. -/
def enc : Option (Fin 5) → ℕ
  | none => 0
  | some x => x.val + 1

theorem enc_lt (s : Option (Fin 5)) : enc s < 6 := by
  cases s with
  | none => decide
  | some x => simp only [enc]; omega

/-- Codes of monomials `a_s b_t`: `6 enc s + enc t`. -/
def pairCode (i : Option (Fin 5) × Option (Fin 5)) : ℕ := 6 * enc i.1 + enc i.2

theorem pairCode_lt (i : Option (Fin 5) × Option (Fin 5)) : pairCode i < 36 := by
  have h1 := enc_lt i.1
  have h2 := enc_lt i.2
  simp only [pairCode]
  omega

/-- The Gram matrix (scaled by `12`, zigzag-encoded), rows indexed by the codes
`6 enc s + enc t`. -/
def gRows : List (List ℕ) := [
  [24, 7, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 7, 4, 7, 4, 4, 4, 7, 4, 4, 7, 4, 4, 7, 4, 4, 4,
    7, 4, 7, 4, 4, 4, 4, 7],
  [7, 16, 0, 0, 0, 0, 0, 7, 1, 1, 1, 1, 4, 0, 4, 1, 1, 1, 4, 0, 1, 4, 1, 1, 4, 0, 1, 1,
    4, 1, 4, 0, 1, 1, 1, 4],
  [7, 0, 16, 0, 0, 0, 4, 4, 0, 1, 1, 1, 0, 1, 7, 1, 1, 1, 4, 1, 0, 4, 1, 1, 4, 1, 0, 1,
    4, 1, 4, 1, 0, 1, 1, 4],
  [7, 0, 0, 16, 0, 0, 4, 4, 1, 0, 1, 1, 4, 1, 4, 0, 1, 1, 0, 1, 1, 7, 1, 1, 4, 1, 1, 0,
    4, 1, 4, 1, 1, 0, 1, 4],
  [7, 0, 0, 0, 16, 0, 4, 4, 1, 1, 0, 1, 4, 1, 4, 1, 0, 1, 4, 1, 1, 4, 0, 1, 0, 1, 1, 1,
    7, 1, 4, 1, 1, 1, 0, 4],
  [7, 0, 0, 0, 0, 16, 4, 4, 1, 1, 1, 0, 4, 1, 4, 1, 1, 0, 4, 1, 1, 4, 1, 0, 4, 1, 1, 1,
    4, 0, 0, 1, 1, 1, 1, 7],
  [7, 0, 4, 4, 4, 4, 16, 7, 0, 0, 0, 0, 0, 1, 4, 1, 1, 1, 0, 1, 1, 4, 1, 1, 0, 1, 1, 1,
    4, 1, 0, 1, 1, 1, 1, 4],
  [7, 7, 4, 4, 4, 4, 7, 24, 1, 1, 1, 1, 4, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0,
    0, 4, 1, 0, 0, 0, 0],
  [4, 1, 0, 1, 1, 1, 0, 1, 8, 4, 4, 4, 1, 0, 1, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 0, 4, 0, 0,
    0, 1, 0, 4, 0, 0, 0],
  [4, 1, 1, 0, 1, 1, 0, 1, 4, 8, 4, 4, 1, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0,
    0, 1, 0, 0, 4, 0, 0],
  [4, 1, 1, 1, 0, 1, 0, 1, 4, 4, 8, 4, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 1,
    0, 1, 0, 0, 0, 4, 0],
  [4, 1, 1, 1, 1, 0, 0, 1, 4, 4, 4, 8, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4,
    1, 0, 0, 0, 0, 1],
  [7, 4, 0, 4, 4, 4, 0, 4, 1, 1, 1, 1, 16, 0, 7, 0, 0, 0, 0, 1, 1, 4, 1, 1, 0, 1, 1, 1,
    4, 1, 0, 1, 1, 1, 1, 4],
  [4, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 8, 1, 4, 4, 4, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0,
    0, 1, 4, 0, 0, 0, 0],
  [7, 4, 7, 4, 4, 4, 4, 0, 1, 0, 0, 0, 7, 1, 24, 1, 1, 1, 4, 0, 1, 0, 0, 0, 4, 0, 1, 0, 0,
    0, 4, 0, 1, 0, 0, 0],
  [4, 1, 1, 0, 1, 1, 1, 0, 0, 4, 0, 0, 0, 4, 1, 8, 4, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0,
    0, 1, 0, 0, 4, 0, 0],
  [4, 1, 1, 1, 0, 1, 1, 0, 0, 0, 4, 0, 0, 4, 1, 4, 8, 4, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 1,
    0, 1, 0, 0, 0, 4, 0],
  [4, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 0, 4, 1, 4, 4, 8, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4,
    1, 0, 0, 0, 0, 1],
  [7, 4, 4, 0, 4, 4, 0, 4, 1, 1, 1, 1, 0, 1, 4, 1, 1, 1, 16, 0, 0, 7, 0, 0, 0, 1, 1, 1,
    4, 1, 0, 1, 1, 1, 1, 4],
  [4, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 8, 4, 1, 4, 4, 1, 4, 0, 0, 0,
    0, 1, 4, 0, 0, 0, 0],
  [4, 1, 0, 1, 1, 1, 1, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 8, 1, 4, 4, 1, 0, 4, 0, 0,
    0, 1, 0, 4, 0, 0, 0],
  [7, 4, 4, 7, 4, 4, 4, 0, 0, 1, 0, 0, 4, 0, 0, 1, 0, 0, 7, 1, 1, 24, 1, 1, 4, 0, 0, 1, 0,
    0, 4, 0, 0, 1, 0, 0],
  [4, 1, 1, 1, 0, 1, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 4, 0, 0, 4, 4, 1, 8, 4, 1, 0, 0, 0, 1,
    0, 1, 0, 0, 0, 4, 0],
  [4, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4, 0, 4, 4, 1, 4, 8, 1, 0, 0, 0, 0, 4,
    1, 0, 0, 0, 0, 1],
  [7, 4, 4, 4, 0, 4, 0, 4, 1, 1, 1, 1, 0, 1, 4, 1, 1, 1, 0, 1, 1, 4, 1, 1, 16, 0, 0, 0,
    7, 0, 0, 1, 1, 1, 1, 4],
  [4, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 8, 4, 4, 1,
    4, 1, 4, 0, 0, 0, 0],
  [4, 1, 0, 1, 1, 1, 1, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 4, 8, 4, 1,
    4, 1, 0, 4, 0, 0, 0],
  [4, 1, 1, 0, 1, 1, 1, 0, 0, 4, 0, 0, 1, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 0, 4, 4, 8, 1,
    4, 1, 0, 0, 4, 0, 0],
  [7, 4, 4, 4, 7, 4, 4, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 0, 7, 1, 1, 1, 24,
    1, 4, 0, 0, 0, 1, 0],
  [4, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 4, 0, 4, 4, 4, 1, 8,
    1, 0, 0, 0, 0, 1],
  [7, 4, 4, 4, 4, 0, 0, 4, 1, 1, 1, 1, 0, 1, 4, 1, 1, 1, 0, 1, 1, 4, 1, 1, 0, 1, 1,
    1, 4, 1, 16, 0, 0, 0, 0, 7],
  [4, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0,
    0, 0, 8, 4, 4, 4, 1],
  [4, 1, 0, 1, 1, 1, 1, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 0, 4, 0, 0,
    0, 0, 4, 8, 4, 4, 1],
  [4, 1, 1, 0, 1, 1, 1, 0, 0, 4, 0, 0, 1, 0, 0, 4, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 0,
    0, 0, 4, 4, 8, 4, 1],
  [4, 1, 1, 1, 0, 1, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 4, 0, 1, 0, 0, 0, 1,
    0, 0, 4, 4, 4, 8, 1],
  [7, 4, 4, 4, 4, 7, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 1,
    7, 1, 1, 1, 1, 24]
  ]

/-- The `LDLᵀ` certificate of `gRows`. -/
def gData : PsdCert.Data where
  t := 35742389654724480
  d := [
    23828259769816320, 1191412988490816, 446779870684056, 744633117806760, 1489266235613520,
    4467798706840560, 744633117806760, 0, 20494489480920, 34589855664, 18213981968, 179863071934,
    3545871989556, 9655160990670, 0, 1941274310976, 0, 0, 7091743979112, 2846078605656, 0, 0, 0, 0,
    21275231937336, 2768809503240, 0, 0, 0, 0, 0, 135206505662215680, 0, 0, 0, 0
    ]
  w := [
    [12], [3, 40], [3, 7, 64], [3, 7, 15, 48], [3, 7, 15, 15, 32], [3, 7, 15, 15, 15, 16],
    [3, 7, 4, 4, 4, 4, 48], [3, 31, 3, 3, 3, 3, 47, 2], [2, 1, 6, 1, 1, 1, 6, 0, 218],
    [2, 1, 3, 4, 1, 1, 6, 0, 98, 4740], [2, 1, 3, 3, 2, 1, 6, 0, 98, 1470, 6210],
    [2, 1, 3, 3, 3, 0, 6, 0, 98, 1470, 1470, 1920],
    [3, 4, 11, 4, 4, 4, 11, 0, 12, 255, 255, 63, 672],
    [2, 4, 1, 1, 1, 1, 0, 0, 23, 359, 359, 89, 90, 314],
    [3, 4, 51, 3, 3, 3, 12, 0, 11, 256, 256, 64, 671, 0, 2],
    [2, 1, 3, 4, 1, 1, 1, 0, 21, 2940, 1799, 449, 90, 146, 0, 430],
    [2, 1, 3, 3, 2, 1, 1, 0, 21, 329, 4410, 449, 90, 146, 0, 430, 2],
    [2, 1, 3, 3, 3, 0, 1, 0, 21, 329, 329, 1470, 90, 146, 0, 430, 0, 2],
    [3, 4, 8, 7, 4, 4, 11, 0, 3, 376, 255, 63, 223, 0, 0, 0, 0, 0, 448],
    [2, 4, 1, 1, 1, 1, 0, 0, 23, 359, 359, 89, 29, 138, 0, 341, 0, 0, 60, 436],
    [2, 1, 6, 1, 1, 1, 1, 0, 98, 1799, 1799, 449, 29, 29, 0, 88, 0, 0, 60, 436, 2],
    [3, 4, 8, 39, 3, 3, 12, 0, 4, 375, 256, 64, 224, 0, 0, 0, 0, 0, 447, 0, 0, 2],
    [2, 1, 3, 3, 2, 1, 1, 0, 21, 329, 4410, 449, 29, 29, 0, 88, 0, 0, 60, 436, 0, 0, 2],
    [2, 1, 3, 3, 3, 0, 1, 0, 21, 329, 329, 1470, 29, 29, 0, 88, 0, 0, 60, 436, 0, 0, 0, 2],
    [3, 4, 8, 8, 3, 4, 11, 0, 3, 59, 572, 63, 223, 0, 0, 0, 0, 0, 223, 0, 0, 0, 0, 0, 224],
    [2, 4, 1, 1, 1, 1, 0, 0, 23, 359, 359, 89, 29, 138, 0, 341, 0, 0, 29, 6, 0, 0, 0, 0, 30, 442],
    [2, 1, 6, 1, 1, 1, 1, 0, 98, 1799, 1799, 449, 29, 29, 0, 88, 0, 0, 29, 6, 0, 0, 0, 0, 30, 442,
      2],
    [2, 1, 3, 4, 1, 1, 1, 0, 21, 2940, 1799, 449, 29, 29, 0, 88, 0, 0, 29, 6, 0, 0, 0, 0, 30, 442,
      0, 2],
    [3, 4, 8, 8, 27, 3, 12, 0, 4, 60, 571, 64, 224, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0, 0, 223, 0, 0, 0,
      2],
    [2, 1, 3, 3, 3, 0, 1, 0, 21, 329, 329, 1470, 29, 29, 0, 88, 0, 0, 29, 6, 0, 0, 0, 0, 30, 442, 0,
      0, 0, 2],
    [3, 4, 8, 8, 8, 0, 11, 0, 3, 59, 59, 192, 223, 0, 0, 0, 0, 0, 223, 0, 0, 0, 0, 0, 223, 0, 0, 0,
      0, 0, 2],
    [2, 4, 1, 1, 1, 1, 0, 0, 23, 359, 359, 89, 29, 138, 0, 341, 0, 0, 29, 6, 0, 0, 0, 0, 29, 6, 0,
      0, 0, 0, 0, 2],
    [2, 1, 6, 1, 1, 1, 1, 0, 98, 1799, 1799, 449, 29, 29, 0, 88, 0, 0, 29, 6, 0, 0, 0, 0, 29, 6, 0,
      0, 0, 0, 0, 2, 2],
    [2, 1, 3, 4, 1, 1, 1, 0, 21, 2940, 1799, 449, 29, 29, 0, 88, 0, 0, 29, 6, 0, 0, 0, 0, 29, 6, 0,
      0, 0, 0, 0, 2, 0, 2],
    [2, 1, 3, 3, 2, 1, 1, 0, 21, 329, 4410, 449, 29, 29, 0, 88, 0, 0, 29, 6, 0, 0, 0, 0, 29, 6, 0,
      0, 0, 0, 0, 2, 0, 0, 2],
    [3, 4, 8, 8, 8, 15, 12, 0, 4, 60, 60, 191, 224, 0, 0, 0, 0, 0, 224, 0, 0, 0, 0, 0, 224, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 2]
    ]

/-- The localizing Gram matrices (scaled by `12`, zigzag-encoded), one per basis. -/
def lRows : Fin 5 → List (List ℕ) := ![
  [[16, 1, 2, 2, 2, 2], [1, 12, 1, 1, 1, 1], [2, 1, 4, 4, 4, 4], [2, 1, 4, 4, 4, 4], [2, 1,
    4, 4, 4, 4], [2, 1, 4, 4, 4, 4]],
  [[16, 2, 1, 2, 2, 2], [2, 4, 1, 4, 4, 4], [1, 1, 12, 1, 1, 1], [2, 4, 1, 4, 4, 4], [2, 4,
    1, 4, 4, 4], [2, 4, 1, 4, 4, 4]],
  [[16, 2, 2, 1, 2, 2], [2, 4, 4, 1, 4, 4], [2, 4, 4, 1, 4, 4], [1, 1, 1, 12, 1, 1], [2, 4, 4,
    1, 4, 4], [2, 4, 4, 1, 4, 4]],
  [[16, 2, 2, 2, 1, 2], [2, 4, 4, 4, 1, 4], [2, 4, 4, 4, 1, 4], [2, 4, 4, 4, 1, 4], [1, 1, 1,
    1, 12, 1], [2, 4, 4, 4, 1, 4]],
  [[16, 2, 2, 2, 2, 1], [2, 4, 4, 4, 4, 1], [2, 4, 4, 4, 4, 1], [2, 4, 4, 4, 4, 1], [2, 4, 4, 4,
    4, 1], [1, 1, 1, 1, 1, 12]]
  ]

/-- The `LDLᵀ` certificates of `lRows`. -/
def lData : Fin 5 → PsdCert.Data := ![
  ⟨376, [94, 2, 1312, 0, 0, 0], [[16], [1, 94], [2, 13, 2], [2, 13, 2, 2], [2, 13, 2, 0, 2], [2, 13,
    2, 0, 0, 2]]⟩,
  ⟨120, [30, 2, 1312, 0, 0, 0], [[16], [2, 30], [1, 13, 2], [2, 30, 0, 2], [2, 30, 0, 0, 2], [2, 30,
    0, 0, 0, 2]]⟩,
  ⟨120, [30, 2, 0, 1312, 0, 0], [[16], [2, 30], [2, 30, 2], [1, 13, 0, 2], [2, 30, 0, 0, 2], [2, 30,
    0, 0, 0, 2]]⟩,
  ⟨120, [30, 2, 0, 0, 1312, 0], [[16], [2, 30], [2, 30, 2], [2, 30, 0, 2], [1, 13, 0, 0, 2], [2, 30,
    0, 0, 0, 2]]⟩,
  ⟨120, [30, 2, 0, 0, 0, 1312], [[16], [2, 30], [2, 30, 2], [2, 30, 0, 2], [2, 30, 0, 0, 2], [1, 13,
    0, 0, 0, 2]]⟩
  ]

/-- The Gram table. -/
def gTab (i j : ℕ) : ℤ := PsdCert.zz ((gRows.getD i []).getD j 0)

/-- The Gram matrix on monomials. -/
def gramFive (i j : Option (Fin 5) × Option (Fin 5)) : ℤ := gTab (pairCode i) (pairCode j)

/-- The localizing tables. -/
def lTab (x : Fin 5) (i j : ℕ) : ℤ := PsdCert.zz (((lRows x).getD i []).getD j 0)

/-- The localizing matrices on letters. -/
def locFive (x : Fin 5) (t t' : Option (Fin 5)) : ℤ := lTab x (enc t) (enc t')

theorem gData_check : gData.check 36 gTab = true := by decide +kernel

theorem lData_check (x : Fin 5) : (lData x).check 6 (lTab x) = true := by
  fin_cases x <;> decide +kernel

theorem posSemidef_gramFive : (Matrix.of fun i j => (gramFive i j : ℂ)).PosSemidef :=
  (PsdCert.Data.posSemidef_of_check (𝕜 := ℂ) gData_check).submatrix
    fun i => (⟨pairCode i, pairCode_lt i⟩ : Fin 36)

theorem posSemidef_locFive (x : Fin 5) :
    (Matrix.of fun t t' => (locFive x t t' : ℂ)).PosSemidef :=
  (PsdCert.Data.posSemidef_of_check (𝕜 := ℂ) (lData_check x)).submatrix
    fun t => (⟨enc t, enc_lt t⟩ : Fin 6)

/-- The target `12 (1 + Σ_{x ≠ y} a_x b_y - Σ_x a_x b_x)` as coefficients of words. -/
def target : Option (Fin 5) → Option (Fin 5) → Option (Fin 5) → Option (Fin 5) → ℤ
  | none, none, none, none => 12
  | none, some x, none, some y => if x = y then -12 else 12
  | _, _, _, _ => 0

/-- **The coefficient identity**, checked on all words. -/
theorem nf_certCoef_eq (s s' t t' : Option (Fin 5)) :
    nf (certCoef gramFive locFive locFive) s s' t t' = nf target s s' t t' := by
  revert s s' t t'
  decide +kernel

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_target_smul_word (a b : Fin 5 → Matrix n n ℂ) :
    ∑ s, ∑ s', ∑ t, ∑ t', ((target s s' t t' : ℤ) : ℂ) • word a b s s' t t' =
      (12 : ℂ) • (1 + (∑ x, a x) * (∑ x, b x) - (2 : ℝ) • ∑ x, a x * b x) := by
  simp only [Fintype.sum_option, target, word, letter, Int.cast_zero, zero_smul,
    Finset.sum_const_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  have h : ∀ x y : Fin 5, ((if x = y then -12 else 12 : ℤ) : ℂ) • (a x * b y) =
      (12 : ℂ) • (a x * b y) - if x = y then (24 : ℂ) • (a x * b y) else 0 := by
    intro x y
    split_ifs
    · rw [← sub_smul]
      norm_num
    · simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum, Finset.sum_mul_sum]
  module

/-- **Bessel for five commuting effects** (indexed by `Fin 5`). -/
theorem posSemidef_fin_five (a b : Fin 5 → Matrix n n ℂ) (ha : ∀ x, (a x).IsHermitian)
    (hb : ∀ x, (b x).IsHermitian) (ha2 : ∀ x, (a x - a x * a x).PosSemidef)
    (hb2 : ∀ x, (b x - b x * b x).PosSemidef) (hab : ∀ x y, a x * b y = b y * a x) :
    ((1 : Matrix n n ℂ) + (∑ x, a x) * (∑ x, b x) - (2 : ℝ) • ∑ x, a x * b x).PosSemidef := by
  have h := posSemidef_sum_word_of_cert ha hb hab ha2 hb2 gramFive posSemidef_gramFive locFive
    locFive posSemidef_locFive posSemidef_locFive target nf_certCoef_eq
  rw [sum_target_smul_word] at h
  have h2 := h.smul (a := ((1 / 12 : ℝ) : ℂ)) (Complex.zero_le_real.mpr (by norm_num))
  rwa [smul_smul, show ((1 / 12 : ℝ) : ℂ) * 12 = 1 by push_cast; norm_num, one_smul] at h2

end NLQC.Math.BesselFive

namespace NLQC.Math

open Matrix
open scoped ComplexOrder

variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

/-- **Bessel for five commuting effects**: `2 Σ_x a x b x ≤ 1 + (Σ a)(Σ b)` when `|X| = 5`. -/
theorem posSemidef_one_add_mul_sub_two_sum_mul_of_card_eq_five (hX : Fintype.card X = 5)
    (a b : X → Matrix n n ℂ) (ha : ∀ x, (a x).IsHermitian) (hb : ∀ x, (b x).IsHermitian)
    (ha2 : ∀ x, (a x - a x * a x).PosSemidef) (hb2 : ∀ x, (b x - b x * b x).PosSemidef)
    (hab : ∀ x y, a x * b y = b y * a x) :
    ((1 : Matrix n n ℂ) + (∑ x, a x) * (∑ x, b x) - (2 : ℝ) • ∑ x, a x * b x).PosSemidef := by
  have e : X ≃ Fin 5 := Fintype.equivFinOfCardEq hX
  have h := BesselFive.posSemidef_fin_five (fun i => a (e.symm i)) (fun i => b (e.symm i))
    (fun i => ha _) (fun i => hb _) (fun i => ha2 _) (fun i => hb2 _) (fun i j => hab _ _)
  rwa [Equiv.sum_comp e.symm a, Equiv.sum_comp e.symm b,
    Equiv.sum_comp e.symm fun x => a x * b x] at h

/-- **Bessel for commuting effects, `m ≤ 5`**: `2 Σ_x a x b x ≤ 1 + (Σ a)(Σ b)`. -/
theorem posSemidef_one_add_mul_sub_two_sum_mul_of_card_le_five (hX : Fintype.card X ≤ 5)
    (a b : X → Matrix n n ℂ) (ha : ∀ x, (a x).IsHermitian) (hb : ∀ x, (b x).IsHermitian)
    (ha2 : ∀ x, (a x - a x * a x).PosSemidef) (hb2 : ∀ x, (b x - b x * b x).PosSemidef)
    (hab : ∀ x y, a x * b y = b y * a x) :
    ((1 : Matrix n n ℂ) + (∑ x, a x) * (∑ x, b x) - (2 : ℝ) • ∑ x, a x * b x).PosSemidef := by
  rcases Nat.lt_or_ge (Fintype.card X) 5 with h | h
  · exact posSemidef_one_add_mul_sub_two_sum_mul (by omega) a b ha hb ha2 hb2 hab
  · exact posSemidef_one_add_mul_sub_two_sum_mul_of_card_eq_five (by omega) a b ha hb ha2 hb2
      hab

end NLQC.Math
