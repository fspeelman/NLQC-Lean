module

public import NLQC.Math.Bernstein
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Uniform covers of sums of absolute linear forms (Maurey's empirical method)
-/

namespace NLQC.Math

open Finset Real

section Forms

variable {R : Type*} [Fintype R]

/-- The `ℓ₁` norm `‖u‖₁ = Σ_r |u_r|`. -/
def l1norm (u : R → ℝ) : ℝ := ∑ r, |u r|

/-- A function of the class `F_q`: `g(u) = ½ Σ_i |⟨u, z_i⟩|`. -/
noncomputable def absForm {I : Type*} [Fintype I] (z : I → R → ℝ) (u : R → ℝ) : ℝ :=
  (∑ i, |∑ r, u r * z i r|) / 2

/-- The column condition of `F_q`: `Σ_i |z_i(r)| ≤ 2` for every `r`. -/
def ColumnBound {I : Type*} [Fintype I] (z : I → R → ℝ) : Prop := ∀ r, ∑ i, |z i r| ≤ 2

/-- A cover function `h_w(u) = (c/M) Σ_j |⟨u, w_j⟩|`. -/
noncomputable def sampleForm (c : ℝ) {M : ℕ} (w : Fin M → R → ℝ) (u : R → ℝ) : ℝ :=
  c / M * ∑ j, |∑ r, u r * w j r|

theorem l1norm_nonneg (u : R → ℝ) : 0 ≤ l1norm u := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_dot_le (u v : R → ℝ) : |∑ r, u r * v r| ≤ ∑ r, |u r| * |v r| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _))

theorem abs_dot_le_l1norm {u v : R → ℝ} (hv : ∀ r, |v r| ≤ 1) :
    |∑ r, u r * v r| ≤ l1norm u :=
  (abs_dot_le u v).trans (Finset.sum_le_sum fun r _ =>
    mul_le_of_le_one_right (abs_nonneg _) (hv r))

theorem abs_abs_dot_sub_le (u v w : R → ℝ) :
    abs (|∑ r, u r * w r| - |∑ r, v r * w r|) ≤ ∑ r, |u r - v r| * |w r| := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
  rw [← sub_mul, abs_mul]

/-- **`F_q` is `1`-Lipschitz** for the `ℓ₁` norm (`eq:lipschitz`). -/
theorem absForm_sub_le {I : Type*} [Fintype I] {z : I → R → ℝ} (hz : ColumnBound z)
    (u v : R → ℝ) : |absForm z u - absForm z v| ≤ l1norm (u - v) := by
  unfold absForm
  rw [← sub_div, abs_div, abs_two, ← Finset.sum_sub_distrib, div_le_iff₀ two_pos]
  calc |∑ i, (|∑ r, u r * z i r| - |∑ r, v r * z i r|)|
      ≤ ∑ i, ∑ r, |u r - v r| * |z i r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => abs_abs_dot_sub_le u v (z i))
    _ = ∑ r, |u r - v r| * ∑ i, |z i r| := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ r, |u r - v r| * 2 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hz r) (abs_nonneg _)
    _ = l1norm (u - v) * 2 := by
        rw [l1norm, Finset.sum_mul]; rfl

/-- **The cover functions are `c`-Lipschitz** when the vectors lie in `[-1, 1]^R`. -/
theorem sampleForm_sub_le {c : ℝ} (hc : 0 ≤ c) {M : ℕ} {w : Fin M → R → ℝ}
    (hw : ∀ j r, |w j r| ≤ 1) (u v : R → ℝ) :
    |sampleForm c w u - sampleForm c w v| ≤ c * l1norm (u - v) := by
  unfold sampleForm
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp only [Nat.cast_zero, div_zero, zero_mul]
    exact mul_nonneg hc (l1norm_nonneg _)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc c / M * |∑ j, (|∑ r, u r * w j r| - |∑ r, v r * w j r|)|
      ≤ c / M * ∑ _j : Fin M, l1norm (u - v) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (abs_abs_dot_sub_le u v (w j)).trans (Finset.sum_le_sum fun r _ => ?_)
        exact mul_le_of_le_one_right (abs_nonneg _) (hw j r)
    _ = c * l1norm (u - v) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Forms

/-! ### Grids -/

section Grid

/-- The grid point `(m - L)/L ∈ [-1, 1]` of `m : Fin (2L + 1)`. -/
noncomputable def gridVal (L : ℕ) (m : Fin (2 * L + 1)) : ℝ := ((m : ℝ) - L) / L

/-- Truncation of `L v` toward zero. -/
noncomputable def truncInt (L : ℕ) (v : ℝ) : ℤ := if 0 ≤ v then ⌊(L : ℝ) * v⌋ else -⌊-((L : ℝ) * v)⌋

/-- The grid index of `v`: `truncInt L v + L`, clamped to `[0, 2L]`. -/
noncomputable def truncIdx (L : ℕ) (v : ℝ) : Fin (2 * L + 1) :=
  ⟨min (truncInt L v + L).toNat (2 * L), by omega⟩

theorem truncInt_bounds {L : ℕ} (hL : 0 < L) (v : ℝ) :
    |(truncInt L v : ℝ)| ≤ L * |v| ∧ |v - truncInt L v / L| ≤ 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have key : ∀ t : ℝ, |(L : ℝ) * v - t| ≤ 1 → |v - t / L| ≤ 1 / L := by
    intro t ht
    have e : v - t / L = ((L : ℝ) * v - t) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL']
    exact div_le_div_of_nonneg_right ht hL'.le
  unfold truncInt
  split_ifs with h
  · have h1 := Int.floor_le ((L : ℝ) * v)
    have h2 := Int.lt_floor_add_one ((L : ℝ) * v)
    have h0 : (0 : ℝ) ≤ ⌊(L : ℝ) * v⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    rw [abs_of_nonneg h, abs_of_nonneg h0]
    refine ⟨h1, key _ ?_⟩
    rw [abs_le]; constructor <;> linarith
  · push Not at h
    have h1 := Int.floor_le (-((L : ℝ) * v))
    have h2 := Int.lt_floor_add_one (-((L : ℝ) * v))
    have h0 : (0 : ℝ) ≤ ⌊-((L : ℝ) * v)⌋ := by
      exact_mod_cast Int.floor_nonneg.mpr (by nlinarith)
    rw [abs_of_neg h]
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
    refine ⟨by linarith, key _ ?_⟩
    rw [abs_le]; constructor <;> linarith

theorem gridVal_truncIdx {L : ℕ} (hL : 0 < L) {v : ℝ} (hv : |v| ≤ 1) :
    gridVal L (truncIdx L v) = truncInt L v / L := by
  have hb := (truncInt_bounds hL v).1
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hb' : |(truncInt L v : ℝ)| ≤ L := hb.trans (mul_le_of_le_one_right hL'.le hv)
  have hi : |truncInt L v| ≤ (L : ℤ) := by exact_mod_cast hb'
  rw [abs_le] at hi
  have e : ((min (truncInt L v + L).toNat (2 * L) : ℕ) : ℤ) = truncInt L v + L := by
    rw [Nat.cast_min, Int.toNat_of_nonneg (by omega)]
    push_cast
    omega
  unfold gridVal truncIdx
  congr 1
  have e' : ((min (truncInt L v + L).toNat (2 * L) : ℕ) : ℝ) = (truncInt L v : ℝ) + L := by
    exact_mod_cast e
  rw [e']
  ring

/-- **Rounding to the grid**: for `|v| ≤ 1` the grid point of `v` has `|·| ≤ |v|` and is
within `1/L` of `v`. -/
theorem gridVal_truncIdx_bounds {L : ℕ} (hL : 0 < L) {v : ℝ} (hv : |v| ≤ 1) :
    |gridVal L (truncIdx L v)| ≤ |v| ∧ |v - gridVal L (truncIdx L v)| ≤ 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨h1, h2⟩ := truncInt_bounds hL v
  rw [gridVal_truncIdx hL hv]
  refine ⟨?_, h2⟩
  rw [abs_div, abs_of_pos hL', div_le_iff₀ hL']
  linarith

theorem abs_gridVal_le_one {L : ℕ} (m : Fin (2 * L + 1)) : |gridVal L m| ≤ 1 := by
  unfold gridVal
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hm : (m : ℝ) ≤ 2 * L := by
    have := m.isLt
    have : (m : ℕ) ≤ 2 * L := by omega
    exact_mod_cast this
  rw [abs_div, abs_of_pos hL', div_le_one hL', abs_le]
  constructor <;> nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg _]

end Grid

/-! ### The sampling law -/

section Sampling

variable {R : Type*} [Fintype R] {I : Type*} [Fintype I]

/-- The sampling law on `Option I`: weight `‖z_i‖₁/(2q)` on `some i`, the rest on `none`. -/
noncomputable def sampleLaw (z : I → R → ℝ) : Option I → ℝ
  | none => 1 - ∑ i, l1norm (z i) / (2 * Fintype.card R)
  | some i => l1norm (z i) / (2 * Fintype.card R)

/-- The sampled direction `z_i/‖z_i‖₁` (`0` on `none`). -/
noncomputable def sampleVec (z : I → R → ℝ) : Option I → R → ℝ
  | none => fun _ => 0
  | some i => fun r => z i r / l1norm (z i)

/-- The sampled direction rounded to the grid of step `1/L`. -/
noncomputable def roundVec (L : ℕ) (z : I → R → ℝ) (k : Option I) (r : R) : ℝ :=
  gridVal L (truncIdx L (sampleVec z k r))

/-- The mean `𝔼 q |⟨u, W⟩|` of the rounded sample. -/
noncomputable def sampleMean (L : ℕ) (z : I → R → ℝ) (u : R → ℝ) : ℝ :=
  ∑ k, sampleLaw z k * ((Fintype.card R : ℝ) * |∑ r, u r * roundVec L z k r|)

theorem sum_l1norm_le {z : I → R → ℝ} (hz : ColumnBound z) :
    ∑ i, l1norm (z i) ≤ 2 * Fintype.card R := by
  unfold l1norm
  rw [Finset.sum_comm]
  calc ∑ r, ∑ i, |z i r| ≤ ∑ _r : R, (2 : ℝ) := Finset.sum_le_sum fun r _ => hz r
    _ = 2 * Fintype.card R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem sampleLaw_nonneg [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z) (k : Option I) :
    0 ≤ sampleLaw z k := by
  have hq : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  cases k with
  | none =>
    simp only [sampleLaw]
    rw [← Finset.sum_div, sub_nonneg, div_le_one (by positivity)]
    exact sum_l1norm_le hz
  | some i => exact div_nonneg (l1norm_nonneg _) (by positivity)

theorem sum_sampleLaw (z : I → R → ℝ) : ∑ k, sampleLaw z k = 1 := by
  rw [Fintype.sum_option]
  simp only [sampleLaw]
  ring

theorem abs_le_l1norm (u : R → ℝ) (r : R) : |u r| ≤ l1norm u :=
  Finset.single_le_sum (f := fun r => |u r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)

omit [Fintype I] in
theorem abs_sampleVec_le (z : I → R → ℝ) (k : Option I) (r : R) : |sampleVec z k r| ≤ 1 := by
  cases k with
  | none => simp [sampleVec]
  | some i =>
    simp only [sampleVec, abs_div, abs_of_nonneg (l1norm_nonneg (z i))]
    rcases (l1norm_nonneg (z i)).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · exact div_le_one_of_le₀ (abs_le_l1norm _ r) hpos.le

omit [Fintype I] in
theorem abs_roundVec_le {L : ℕ} (hL : 0 < L) (z : I → R → ℝ) (k : Option I) (r : R) :
    |roundVec L z k r| ≤ 1 :=
  (gridVal_truncIdx_bounds hL (abs_sampleVec_le z k r)).1.trans (abs_sampleVec_le z k r)

omit [Fintype I] in
theorem abs_sampleVec_sub_roundVec_le {L : ℕ} (hL : 0 < L) (z : I → R → ℝ) (k : Option I)
    (r : R) : |sampleVec z k r - roundVec L z k r| ≤ 1 / L :=
  (gridVal_truncIdx_bounds hL (abs_sampleVec_le z k r)).2

/-- **Unbiased sampling**: `q 𝔼 |⟨u, V⟩| = g(u)`. -/
theorem sum_sampleLaw_mul [Nonempty R] (z : I → R → ℝ) (u : R → ℝ) :
    (Fintype.card R : ℝ) * ∑ k, sampleLaw z k * |∑ r, u r * sampleVec z k r| = absForm z u := by
  have hq : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_option]
  simp only [sampleVec, mul_zero, Finset.sum_const_zero, abs_zero, zero_add, absForm,
    Finset.mul_sum]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sampleLaw]
  rcases (l1norm_nonneg (z i)).eq_or_lt with h0 | hpos
  · have hz0 : ∀ r, z i r = 0 := fun r => by
      have := abs_le_l1norm (z i) r
      rw [← h0] at this
      exact abs_nonpos_iff.mp this
    simp [hz0]
  · have e : ∑ r, u r * (z i r / l1norm (z i)) = (∑ r, u r * z i r) / l1norm (z i) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [e, abs_div, abs_of_pos hpos]
    field_simp

theorem sampleMean_nonneg [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z) (L : ℕ)
    (u : R → ℝ) : 0 ≤ sampleMean L z u :=
  Finset.sum_nonneg fun k _ => mul_nonneg (sampleLaw_nonneg hz k) (by positivity)

theorem sampleMean_le [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z) {L : ℕ} (hL : 0 < L)
    {u : R → ℝ} (hu : l1norm u ≤ 1) : sampleMean L z u ≤ Fintype.card R := by
  unfold sampleMean
  calc ∑ k, sampleLaw z k * ((Fintype.card R : ℝ) * |∑ r, u r * roundVec L z k r|)
      ≤ ∑ k, sampleLaw z k * (Fintype.card R : ℝ) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (sampleLaw_nonneg hz k)
        refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
        exact (abs_dot_le_l1norm (abs_roundVec_le hL z k)).trans hu
    _ = Fintype.card R := by rw [← Finset.sum_mul, sum_sampleLaw, one_mul]

/-- **Rounding costs `q ‖u‖₁ / L`**: `|𝔼 q |⟨u, W⟩| - g(u)| ≤ q ‖u‖₁ / L`. -/
theorem abs_sampleMean_sub_absForm_le [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z)
    {L : ℕ} (hL : 0 < L) (u : R → ℝ) :
    |sampleMean L z u - absForm z u| ≤ Fintype.card R * l1norm u / L := by
  have hq : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← sum_sampleLaw_mul z u, sampleMean, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k, (sampleLaw z k * ((Fintype.card R : ℝ) * |∑ r, u r * roundVec L z k r|) -
          (Fintype.card R : ℝ) * (sampleLaw z k * |∑ r, u r * sampleVec z k r|))|
      ≤ ∑ k, sampleLaw z k * ((Fintype.card R : ℝ) * (l1norm u / L)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have e : sampleLaw z k * ((Fintype.card R : ℝ) * |∑ r, u r * roundVec L z k r|) -
            (Fintype.card R : ℝ) * (sampleLaw z k * |∑ r, u r * sampleVec z k r|) =
              sampleLaw z k * ((Fintype.card R : ℝ) *
                (|∑ r, u r * roundVec L z k r| - |∑ r, u r * sampleVec z k r|)) := by ring
        rw [e, abs_mul, abs_of_nonneg (sampleLaw_nonneg hz k), abs_mul, abs_of_nonneg hq]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hq)
          (sampleLaw_nonneg hz k)
        refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
        rw [← Finset.sum_sub_distrib]
        have e2 : ∀ r, u r * roundVec L z k r - u r * sampleVec z k r =
            u r * (roundVec L z k r - sampleVec z k r) := fun r => by ring
        simp only [e2]
        refine (abs_dot_le _ _).trans ?_
        rw [l1norm, Finset.sum_div]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_sub_comm]
        exact abs_sampleVec_sub_roundVec_le hL z k r
    _ = Fintype.card R * l1norm u / L := by
        rw [← Finset.sum_mul, sum_sampleLaw, one_mul]; ring

end Sampling

/-! ### Concentration on a net and the cover -/

section Cover

variable {R : Type*} [Fintype R] {I : Type*} [Fintype I]

/-- The deviation of the empirical average from the mean as a sum of `M` independent terms. -/
theorem sampleForm_sub_sampleMean {M : ℕ} (hM : 0 < M) (L : ℕ) (z : I → R → ℝ) (u : R → ℝ)
    (ω : Fin M → Option I) :
    sampleForm (Fintype.card R : ℝ) (fun j => roundVec L z (ω j)) u - sampleMean L z u =
      ∑ j, ((Fintype.card R : ℝ) * |∑ r, u r * roundVec L z (ω j) r| - sampleMean L z u) / M := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold sampleForm
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- **Two-sided Bernstein bound** for the empirical average at a point `u ∈ B₁`. -/
theorem tail_sampleForm_le [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z) {L : ℕ}
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) {u : R → ℝ} (hu : l1norm u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → Option I => t ≤
        |sampleForm (Fintype.card R : ℝ) (fun j => roundVec L z (ω j)) u - sampleMean L z u|),
      ∏ j, sampleLaw z (ω j) ≤
      2 * exp (-(t ^ 2 / (2 * ((Fintype.card R : ℝ) ^ 2 / M +
        (Fintype.card R : ℝ) / M * t / 3)))) := by
  set q : ℝ := (Fintype.card R : ℝ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set m := sampleMean L z u with hmdef
  have hm0 : 0 ≤ m := sampleMean_nonneg hz L u
  have hm1 : m ≤ q := sampleMean_le hz hL hu
  set X : Option I → ℝ := fun k => (q * |∑ r, u r * roundVec L z k r| - m) / M with hXdef
  have hY : ∀ k, 0 ≤ q * |∑ r, u r * roundVec L z k r| ∧ q * |∑ r, u r * roundVec L z k r| ≤ q :=
    fun k => ⟨by positivity, mul_le_of_le_one_right hq.le
      ((abs_dot_le_l1norm (abs_roundVec_le hL z k)).trans hu)⟩
  have hXle : ∀ k, X k ≤ q / M := fun k => by
    simp only [hXdef]; gcongr; linarith [(hY k).2]
  have hXge : ∀ k, -X k ≤ q / M := fun k => by
    simp only [hXdef, ← neg_div]; gcongr; linarith [(hY k).1]
  have hXsq : ∀ k, X k ^ 2 ≤ (q / M) ^ 2 := fun k =>
    sq_le_sq' (by linarith [hXge k]) (hXle k)
  have hmean : ∑ k, sampleLaw z k * X k = 0 := by
    calc ∑ k, sampleLaw z k * X k =
          (∑ k, sampleLaw z k * (q * |∑ r, u r * roundVec L z k r|) - m * ∑ k, sampleLaw z k)
            / M := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ => by simp only [hXdef]; ring
      _ = 0 := by rw [sum_sampleLaw, mul_one, hmdef, sampleMean, hqdef, sub_self, zero_div]
  have hmean' : ∑ k, sampleLaw z k * -X k = 0 := by
    simp only [mul_neg, Finset.sum_neg_distrib, hmean, neg_zero]
  have hvar : ∀ Y : Option I → ℝ, (∀ k, Y k ^ 2 ≤ (q / M) ^ 2) →
      ∑ _j : Fin M, ∑ k, sampleLaw z k * Y k ^ 2 ≤ q ^ 2 / M := by
    intro Y hYk
    calc ∑ _j : Fin M, ∑ k, sampleLaw z k * Y k ^ 2
        ≤ ∑ _j : Fin M, ∑ k, sampleLaw z k * (q / M) ^ 2 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hYk k) (sampleLaw_nonneg hz k)
      _ = q ^ 2 / M := by
          rw [← Finset.sum_mul, sum_sampleLaw, one_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hp := fun (_ : Fin M) k => sampleLaw_nonneg hz k
  have hs := fun (_ : Fin M) => sum_sampleLaw z
  have hT : 0 ≤ q / M := by positivity
  have hv0 : 0 < q ^ 2 / M := by positivity
  have h1 := bernstein_tail (ι := fun _ : Fin M => Option I) (p := fun _ k => sampleLaw z k)
    hp hs (X := fun _ k => X k) (fun _ => hmean) hT (fun _ k => hXle k)
    (hvar X hXsq) hv0 ht
  have h2 := bernstein_tail (ι := fun _ : Fin M => Option I) (p := fun _ k => sampleLaw z k)
    hp hs (X := fun _ k => -X k) (fun _ => hmean') hT (fun _ k => hXge k)
    (hvar (fun k => -X k) (fun k => by rw [neg_sq]; exact hXsq k)) hv0 ht
  have hdev : ∀ ω : Fin M → Option I,
      sampleForm q (fun j => roundVec L z (ω j)) u - m = ∑ j, X (ω j) := fun ω =>
    sampleForm_sub_sampleMean hM L z u ω
  have hpt : ∀ ω : Fin M → Option I, (if t ≤ |sampleForm q (fun j => roundVec L z (ω j)) u - m|
      then ∏ j, sampleLaw z (ω j) else 0) ≤
        (if t ≤ ∑ j, X (ω j) then ∏ j, sampleLaw z (ω j) else 0) +
        (if t ≤ ∑ j, -X (ω j) then ∏ j, sampleLaw z (ω j) else 0) := by
    intro ω
    have hP : 0 ≤ ∏ j, sampleLaw z (ω j) := Finset.prod_nonneg fun j _ => sampleLaw_nonneg hz _
    rw [hdev ω, Finset.sum_neg_distrib]
    by_cases h : t ≤ |∑ j, X (ω j)|
    · rcases le_abs'.mp h with h' | h'
      · have h'' : t ≤ -∑ j, X (ω j) := by linarith
        simp only [h, h'', ↓reduceIte]
        split_ifs <;> linarith
      · simp only [h, h', ↓reduceIte]
        split_ifs <;> linarith
    · simp only [h, ↓reduceIte]
      split_ifs <;> linarith
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum fun ω _ => hpt ω).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, two_mul]
  exact add_le_add h1 h2

/-- The net point `(gridVal K (m r))_r`. -/
noncomputable def netPoint (K : ℕ) (m : R → Fin (2 * K + 1)) : R → ℝ := fun r => gridVal K (m r)

/-- **A good sample exists**: if `2 (2K + 1)^q β < 1` for the Bernstein bound `β` at
deviation `t`, some sample has deviation `< t` at every net point of `B₁`. -/
theorem exists_good_sample [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z) {L : ℕ}
    (hL : 0 < L) {M : ℕ} (hM : 0 < M) (K : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hbig : (2 * K + 1 : ℝ) ^ Fintype.card R * (2 * exp (-(t ^ 2 / (2 * ((Fintype.card R : ℝ) ^ 2
      / M + (Fintype.card R : ℝ) / M * t / 3))))) < 1) :
    ∃ ω : Fin M → Option I, ∀ m : R → Fin (2 * K + 1), l1norm (netPoint K m) ≤ 1 →
      |sampleForm (Fintype.card R : ℝ) (fun j => roundVec L z (ω j)) (netPoint K m) -
        sampleMean L z (netPoint K m)| < t := by
  classical
  set β := 2 * exp (-(t ^ 2 / (2 * ((Fintype.card R : ℝ) ^ 2 / M +
    (Fintype.card R : ℝ) / M * t / 3))))
  by_contra hcon
  push Not at hcon
  set Pω : (Fin M → Option I) → ℝ := fun ω => ∏ j, sampleLaw z (ω j)
  have hP0 : ∀ ω, 0 ≤ Pω ω := fun ω => Finset.prod_nonneg fun j _ => sampleLaw_nonneg hz _
  have hP1 : ∑ ω, Pω ω = 1 := by
    simp only [Pω]
    rw [← Fintype.prod_sum (fun (_ : Fin M) k => sampleLaw z k)]
    simp only [sum_sampleLaw, Finset.prod_const_one]
  set bad : (R → Fin (2 * K + 1)) → (Fin M → Option I) → Prop := fun m ω =>
    l1norm (netPoint K m) ≤ 1 ∧ t ≤ |sampleForm (Fintype.card R : ℝ)
      (fun j => roundVec L z (ω j)) (netPoint K m) - sampleMean L z (netPoint K m)|
  have hbadm : ∀ m, ∑ ω, (if bad m ω then Pω ω else 0) ≤ β := by
    intro m
    by_cases hm : l1norm (netPoint K m) ≤ 1
    · rw [← Finset.sum_filter]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hP0 ω)
        (tail_sampleForm_le hz hL hM hm ht)
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at hω ⊢
      exact hω.2
    · have : ∀ ω, ¬ bad m ω := fun ω h => hm h.1
      simp only [this, ↓reduceIte, Finset.sum_const_zero]
      positivity
  have hcover : ∀ ω, Pω ω ≤ ∑ m, (if bad m ω then Pω ω else 0) := by
    intro ω
    obtain ⟨m, hm1, hm2⟩ := hcon ω
    have hb : bad m ω := ⟨hm1, hm2⟩
    calc Pω ω = if bad m ω then Pω ω else 0 := by simp only [hb, ↓reduceIte]
      _ ≤ ∑ m, (if bad m ω then Pω ω else 0) :=
          Finset.single_le_sum (f := fun m => if bad m ω then Pω ω else 0)
            (fun m _ => by split_ifs <;> simp [hP0 ω]) (Finset.mem_univ m)
  have hcard : (Fintype.card (R → Fin (2 * K + 1)) : ℝ) = (2 * K + 1 : ℝ) ^ Fintype.card R := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have : (1 : ℝ) ≤ (2 * K + 1 : ℝ) ^ Fintype.card R * β := by
    calc (1 : ℝ) = ∑ ω, Pω ω := hP1.symm
      _ ≤ ∑ ω, ∑ m, (if bad m ω then Pω ω else 0) := Finset.sum_le_sum fun ω _ => hcover ω
      _ = ∑ m, ∑ ω, (if bad m ω then Pω ω else 0) := Finset.sum_comm
      _ ≤ ∑ _m : R → Fin (2 * K + 1), β := Finset.sum_le_sum fun m _ => hbadm m
      _ = (2 * K + 1 : ℝ) ^ Fintype.card R * β := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  linarith

/-- The Bernstein exponent at `t = η/4` dominates `M η² / (64 q²)` (for `η ≤ 1 ≤ q`). -/
theorem bernstein_exponent_ge {q M η : ℝ} (hq : 1 ≤ q) (hM : 0 < M) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    M * η ^ 2 / (64 * q ^ 2) ≤ (η / 4) ^ 2 / (2 * (q ^ 2 / M + q / M * (η / 4) / 3)) := by
  have hq0 : 0 < q := by linarith
  have e : (η / 4) ^ 2 / (2 * (q ^ 2 / M + q / M * (η / 4) / 3)) =
      M * η ^ 2 / (32 * (q ^ 2 + q * η / 12)) := by
    field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- **`lem:normal-form-cover`, with explicit parameters**: if `8q²/η ≤ K`, `4q/η ≤ L`, `M ≥ 1`
and `2 (2K+1)^q exp(-M η²/(64 q²)) < 1`, then every `g ∈ F_q` is uniformly `η`-close on `B₁`
to a cover function `h_w(u) = (q/M) Σ_j |⟨u, w_j⟩|` with grid vectors
`w : Fin M → R → Fin (2L + 1)` (the family depends only on `q, K, L, M`). -/
theorem exists_sampleForm_approx [Nonempty R] {z : I → R → ℝ} (hz : ColumnBound z) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) {K L M : ℕ}
    (hK : 8 * (Fintype.card R : ℝ) ^ 2 / η ≤ K) (hL : 4 * (Fintype.card R : ℝ) / η ≤ L)
    (hM : 0 < M)
    (hbig : 2 * (2 * K + 1 : ℝ) ^ Fintype.card R *
      exp (-(M * η ^ 2 / (64 * (Fintype.card R : ℝ) ^ 2))) < 1) :
    ∃ w : Fin M → R → Fin (2 * L + 1), ∀ u : R → ℝ, l1norm u ≤ 1 →
      |absForm z u - sampleForm (Fintype.card R : ℝ) (fun j r => gridVal L (w j r)) u| ≤ η := by
  set q : ℝ := (Fintype.card R : ℝ) with hqdef
  have hq1 : 1 ≤ q := by rw [hqdef]; exact_mod_cast Fintype.card_pos
  have hq0 : 0 < q := by linarith
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hK0 : 0 < K := by exact_mod_cast hKpos
  have hL0 : 0 < L := by exact_mod_cast hLpos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- the Bernstein bound at `t = η/4`
  have hexp := bernstein_exponent_ge hq1 hM' hη hη1
  have hβ : (2 * K + 1 : ℝ) ^ Fintype.card R * (2 * exp (-((η / 4) ^ 2 /
      (2 * (q ^ 2 / M + q / M * (η / 4) / 3))))) < 1 := by
    calc (2 * K + 1 : ℝ) ^ Fintype.card R * (2 * exp (-((η / 4) ^ 2 /
          (2 * (q ^ 2 / M + q / M * (η / 4) / 3)))))
        = 2 * (2 * K + 1 : ℝ) ^ Fintype.card R * exp (-((η / 4) ^ 2 /
          (2 * (q ^ 2 / M + q / M * (η / 4) / 3)))) := by ring
      _ ≤ 2 * (2 * K + 1 : ℝ) ^ Fintype.card R * exp (-(M * η ^ 2 / (64 * q ^ 2))) := by
          gcongr
      _ < 1 := hbig
  obtain ⟨ω, hω⟩ := exists_good_sample hz hL0 hM K (by positivity) hβ
  refine ⟨fun j r => truncIdx L (sampleVec z (ω j) r), fun u hu => ?_⟩
  change |absForm z u - sampleForm q (fun j => roundVec L z (ω j)) u| ≤ η
  -- the net point of `u`
  set m : R → Fin (2 * K + 1) := fun r => truncIdx K (u r)
  set u0 := netPoint K m
  have hur : ∀ r, |u r| ≤ 1 := fun r => (abs_le_l1norm u r).trans hu
  have hb : ∀ r, |u0 r| ≤ |u r| ∧ |u r - u0 r| ≤ 1 / K := fun r =>
    gridVal_truncIdx_bounds hK0 (hur r)
  have hu0 : l1norm u0 ≤ 1 := le_trans (Finset.sum_le_sum fun r _ => (hb r).1) hu
  have hdist : l1norm (u - u0) ≤ q / K := by
    calc l1norm (u - u0) = ∑ r, |u r - u0 r| := rfl
      _ ≤ ∑ _r : R, 1 / (K : ℝ) := Finset.sum_le_sum fun r _ => (hb r).2
      _ = q / K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hqdef]; ring
  have h1 := absForm_sub_le hz u u0
  have h2 : |sampleMean L z u0 - absForm z u0| ≤ q * l1norm u0 / L :=
    abs_sampleMean_sub_absForm_le hz hL0 u0
  have h3 : |sampleForm q (fun j => roundVec L z (ω j)) u0 - sampleMean L z u0| < η / 4 :=
    hω m hu0
  have h4 := sampleForm_sub_le hq0.le (fun j r => abs_roundVec_le hL0 z (ω j) r) u0 u
  rw [show u0 - u = -(u - u0) from by ring] at h4
  have hneg : l1norm (-(u - u0)) = l1norm (u - u0) := by
    simp only [l1norm, Pi.neg_apply, abs_neg]
  rw [hneg] at h4
  -- the four error terms
  have e2 : q * l1norm u0 / L ≤ η / 4 := by
    rw [div_le_iff₀ hLpos]
    have := (div_le_iff₀ hη).mp hL
    nlinarith [l1norm_nonneg u0]
  have e14 : l1norm (u - u0) + q * l1norm (u - u0) ≤ η / 4 := by
    have hqK : q / K + q * (q / K) ≤ η / 4 := by
      rw [show q / K + q * (q / K) = (q + q ^ 2) / K by ring, div_le_iff₀ hKpos]
      have := (div_le_iff₀ hη).mp hK
      have hqq : q ≤ q ^ 2 := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_left hdist hq0.le
    linarith
  calc |absForm z u - sampleForm q (fun j => roundVec L z (ω j)) u|
      ≤ |absForm z u - absForm z u0| + |absForm z u0 - sampleMean L z u0| +
          |sampleMean L z u0 - sampleForm q (fun j => roundVec L z (ω j)) u0| +
          |sampleForm q (fun j => roundVec L z (ω j)) u0 -
            sampleForm q (fun j => roundVec L z (ω j)) u| := by
        have := abs_sub_le (absForm z u) (absForm z u0)
          (sampleForm q (fun j => roundVec L z (ω j)) u)
        have := abs_sub_le (absForm z u0) (sampleMean L z u0)
          (sampleForm q (fun j => roundVec L z (ω j)) u)
        have := abs_sub_le (sampleMean L z u0) (sampleForm q (fun j => roundVec L z (ω j)) u0)
          (sampleForm q (fun j => roundVec L z (ω j)) u)
        linarith
    _ ≤ l1norm (u - u0) + η / 4 + η / 4 + q * l1norm (u - u0) := by
        have := abs_sub_comm (absForm z u0) (sampleMean L z u0)
        have := abs_sub_comm (sampleMean L z u0) (sampleForm q (fun j => roundVec L z (ω j)) u0)
        have := h3.le
        linarith
    _ ≤ η := by linarith

end Cover

/-! ### Explicit parameters and the size of the cover -/

section Size

variable {R : Type*} [Fintype R]

/-- The net parameter `K = ⌈8q²/η⌉`. -/
noncomputable def coverK (q : ℕ) (η : ℝ) : ℕ := ⌈8 * (q : ℝ) ^ 2 / η⌉₊

/-- The grid parameter `L = ⌈4q/η⌉`. -/
noncomputable def coverL (q : ℕ) (η : ℝ) : ℕ := ⌈4 * (q : ℝ) / η⌉₊

/-- The sample size `M = ⌈64 (q/η)² log(2 (2K+1)^q)⌉ + 1`. -/
noncomputable def coverM (q : ℕ) (η : ℝ) : ℕ :=
  ⌈64 * (q : ℝ) ^ 2 / η ^ 2 * Real.log (2 * (2 * coverK q η + 1 : ℝ) ^ q)⌉₊ + 1

theorem one_le_twoK (q : ℕ) (η : ℝ) : (1 : ℝ) ≤ 2 * coverK q η + 1 := by
  have := Nat.cast_nonneg (α := ℝ) (coverK q η); linarith

theorem coverM_hbig {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 < η) :
    2 * (2 * coverK q η + 1 : ℝ) ^ q *
      exp (-(coverM q η * η ^ 2 / (64 * (q : ℝ) ^ 2))) < 1 := by
  set A : ℝ := 2 * (2 * coverK q η + 1 : ℝ) ^ q with hA
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ (2 * coverK q η + 1 : ℝ) ^ q := one_le_pow₀ (one_le_twoK q η)
    rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by
    have : (1 : ℝ) ≤ (2 * coverK q η + 1 : ℝ) ^ q := one_le_pow₀ (one_le_twoK q η)
    rw [hA]; linarith)
  have hM : 64 * (q : ℝ) ^ 2 / η ^ 2 * Real.log A < coverM q η := by
    unfold coverM
    push_cast
    have := Nat.le_ceil (64 * (q : ℝ) ^ 2 / η ^ 2 * Real.log A)
    rw [← hA]
    linarith
  have hexp : Real.log A < coverM q η * η ^ 2 / (64 * (q : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have h := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < η ^ 2 / (64 * q ^ 2))).mpr hM
    have e : 64 * (q : ℝ) ^ 2 / η ^ 2 * Real.log A * (η ^ 2 / (64 * q ^ 2)) = Real.log A := by
      field_simp
    rw [e] at h
    calc Real.log A * (64 * q ^ 2) = Real.log A * (64 * q ^ 2) := rfl
      _ < coverM q η * (η ^ 2 / (64 * q ^ 2)) * (64 * q ^ 2) := by gcongr
      _ = coverM q η * η ^ 2 := by field_simp
  calc A * exp (-(coverM q η * η ^ 2 / (64 * (q : ℝ) ^ 2)))
      < A * exp (-(Real.log A)) := by gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hA0, mul_inv_cancel₀ hA0.ne']

/-- **The size of the cover**: `log₂ ((2L+1)^{qM}) ≤ 130 q⁴/η² log₂²(11 q/η)` for
`1 ≤ q` and `0 < η ≤ 1`. -/
theorem logb_cover_card_le {q : ℕ} (hq : 1 ≤ q) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Real.logb 2 (((2 * coverL q η + 1) ^ (q * coverM q η) : ℕ) : ℝ) ≤
      130 * (q : ℝ) ^ 4 / η ^ 2 * Real.logb 2 (11 * q / η) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set t : ℝ := q / η with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hη]; linarith
  have ht0 : 0 < t := by linarith
  have hqt : (q : ℝ) ^ 2 / η ≤ t ^ 2 := by
    rw [ht, div_pow, div_le_div_iff₀ hη (by positivity)]
    have : η ^ 2 ≤ η := by nlinarith
    nlinarith [sq_nonneg (q : ℝ)]
  -- the net parameter
  have hK : (2 * coverK q η + 1 : ℝ) ≤ 19 * t ^ 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8 * (q : ℝ) ^ 2 / η)
    unfold coverK
    have e : 8 * (q : ℝ) ^ 2 / η = 8 * ((q : ℝ) ^ 2 / η) := by ring
    rw [e] at this ⊢
    nlinarith
  have hlogA : Real.log (2 * (2 * coverK q η + 1 : ℝ) ^ q) ≤ q * (2 * Real.log (7 * t)) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log (2 * coverK q η + 1 : ℝ) ≤ Real.log (19 * t ^ 2) :=
      Real.log_le_log (by positivity) hK
    have h2 : Real.log 2 ≤ q * Real.log 2 := le_mul_of_one_le_left (by positivity) hq1
    have h3 : Real.log 2 + Real.log (19 * t ^ 2) ≤ 2 * Real.log (7 * t) := by
      have e7 : Real.log ((7 * t) ^ 2) = 2 * Real.log (7 * t) := by
        rw [Real.log_pow]; norm_num
      rw [← Real.log_mul (by norm_num) (by positivity), ← e7]
      exact Real.log_le_log (by positivity) (by nlinarith)
    nlinarith
  have hlog7 : 0 ≤ Real.log (7 * t) := Real.log_nonneg (by linarith)
  -- the sample size
  have hM : (coverM q η : ℝ) ≤ 128 * q * t ^ 2 * Real.log (7 * t) + 2 := by
    unfold coverM
    push_cast
    have hnn : (0 : ℝ) ≤ 64 * (q : ℝ) ^ 2 / η ^ 2 *
        Real.log (2 * (2 * coverK q η + 1 : ℝ) ^ q) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ (2 * coverK q η + 1 : ℝ) ^ q := one_le_pow₀ (one_le_twoK q η)
        linarith))
    have := Nat.ceil_lt_add_one hnn
    have e : 64 * (q : ℝ) ^ 2 / η ^ 2 = 64 * t ^ 2 := by rw [ht, div_pow]; ring
    rw [e] at this ⊢
    have := mul_le_mul_of_nonneg_left hlogA (by positivity : (0 : ℝ) ≤ 64 * t ^ 2)
    nlinarith
  -- the grid parameter
  have hL : (2 * coverL q η + 1 : ℝ) ≤ 11 * t := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ) / η)
    unfold coverL
    have e : 4 * (q : ℝ) / η = 4 * t := by rw [ht]; ring
    rw [e] at this ⊢
    linarith
  set ℓ := Real.logb 2 (11 * t) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; linarith
  have hlog7ℓ : Real.log (7 * t) ≤ ℓ := by
    rw [hℓ, Real.logb]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
    have h11 : Real.log (7 * t) ≤ Real.log (11 * t) := Real.log_le_log (by positivity) (by linarith)
    rw [le_div_iff₀ hl2]
    have : 0 ≤ Real.log (11 * t) := Real.log_nonneg (by linarith)
    nlinarith
  have hcard : Real.logb 2 (((2 * coverL q η + 1) ^ (q * coverM q η) : ℕ) : ℝ) =
      q * coverM q η * Real.logb 2 (2 * coverL q η + 1 : ℝ) := by
    push_cast
    rw [Real.logb_pow]
    push_cast; ring
  rw [hcard]
  have hLℓ : Real.logb 2 (2 * coverL q η + 1 : ℝ) ≤ ℓ :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hL
  have hLℓ0 : 0 ≤ Real.logb 2 (2 * coverL q η + 1 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (coverL q η); linarith)
  have hqt1 : 1 ≤ (q : ℝ) * t ^ 2 * ℓ := by
    have : 1 ≤ t ^ 2 := one_le_pow₀ ht1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (q : ℝ) * t ^ 2 * ℓ := by gcongr
  have hM' : (coverM q η : ℝ) ≤ 130 * q * t ^ 2 * ℓ := by
    have := mul_le_mul_of_nonneg_left hlog7ℓ (by positivity : (0 : ℝ) ≤ 128 * q * t ^ 2)
    nlinarith
  have e : 130 * (q : ℝ) ^ 4 / η ^ 2 = 130 * q ^ 2 * t ^ 2 := by rw [ht, div_pow]; ring
  have e2 : (11 : ℝ) * q / η = 11 * t := by rw [ht]; ring
  rw [e, e2, ← hℓ]
  calc (q : ℝ) * coverM q η * Real.logb 2 (2 * coverL q η + 1 : ℝ)
      ≤ q * (130 * q * t ^ 2 * ℓ) * ℓ := by gcongr
    _ = 130 * q ^ 2 * t ^ 2 * ℓ ^ 2 := by ring

/-- **`lem:normal-form-cover`** (Hasegawa–Mataraarachchi): for `|R| = q ≥ 1` and `0 < η ≤ 1`
there is a finite family `(h_k)_{k < n}` of functions with
`log₂ n ≤ 130 q⁴/η² log₂²(11 q/η)` such that every `g ∈ F_q` (any finite index set) is within
`η` of some `h_k` uniformly on the `ℓ₁` ball. -/
theorem exists_absForm_cover [Nonempty R] {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (n : ℕ) (h : Fin n → (R → ℝ) → ℝ),
      Real.logb 2 n ≤ 130 * (Fintype.card R : ℝ) ^ 4 / η ^ 2 *
        Real.logb 2 (11 * Fintype.card R / η) ^ 2 ∧
      ∀ (I : Type) [Fintype I] (z : I → R → ℝ), ColumnBound z →
        ∃ k, ∀ u : R → ℝ, l1norm u ≤ 1 → |absForm z u - h k u| ≤ η := by
  classical
  set q := Fintype.card R with hqdef
  have hq : 1 ≤ q := Fintype.card_pos
  set K := coverK q η
  set L := coverL q η
  set M := coverM q η
  set e := (Fintype.equivFin (Fin M → R → Fin (2 * L + 1)))
  have hcardH : Fintype.card (Fin M → R → Fin (2 * L + 1)) = (2 * L + 1) ^ (q * M) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  refine ⟨Fintype.card (Fin M → R → Fin (2 * L + 1)),
    fun k u => sampleForm (q : ℝ) (fun j r => gridVal L (e.symm k j r)) u, ?_, ?_⟩
  · rw [hcardH]
    exact logb_cover_card_le hq hη hη1
  · intro I _ z hz
    have hK : 8 * (q : ℝ) ^ 2 / η ≤ K := Nat.le_ceil _
    have hL : 4 * (q : ℝ) / η ≤ L := Nat.le_ceil _
    have hM : 0 < M := Nat.succ_pos _
    obtain ⟨w, hw⟩ := exists_sampleForm_approx hz hη hη1 hK hL hM (coverM_hbig hq hη)
    refine ⟨e w, fun u hu => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hw u hu

end Size

end NLQC.Math
