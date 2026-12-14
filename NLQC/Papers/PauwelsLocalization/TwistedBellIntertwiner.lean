module

public import NLQC.Papers.PauwelsLocalization.TwistedBellQudit
public import NLQC.Math.MonomialMatrix
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# The twisted Bell measurement in dimension `d`: the intertwiners and the measurement
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix Complex NLQC.Math NLQC.Core
open scoped Kronecker
open Fin.CommRing

variable {N : ℕ} [NeZero N]

/-! ### Scalars -/

/-- A unimodular complex number (`z̄ z = 1`). -/
def IsUnitPhase (z : ℂ) : Prop := star z * z = 1

theorem IsUnitPhase.mul {z w : ℂ} (hz : IsUnitPhase z) (hw : IsUnitPhase w) :
    IsUnitPhase (z * w) := by
  unfold IsUnitPhase at *
  rw [star_mul', show star z * star w * (z * w) = (star z * z) * (star w * w) by ring, hz, hw,
    one_mul]

theorem IsUnitPhase.pow {z : ℂ} (hz : IsUnitPhase z) (n : ℕ) : IsUnitPhase (z ^ n) := by
  induction n with
  | zero => simp [IsUnitPhase]
  | succ n ih => rw [pow_succ]; exact ih.mul hz

theorem IsUnitPhase.star_eq {z w : ℂ} (hz : IsUnitPhase z) (h : z * w = 1) : star z = w := by
  calc star z = star z * (z * w) := by rw [h, mul_one]
    _ = w := by rw [← mul_assoc, hz, one_mul]

theorem isUnitPhase_exp_mul_I (x : ℝ) : IsUnitPhase (exp (x * I)) := by
  unfold IsUnitPhase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

omit [NeZero N] in
theorem isUnitPhase_quditOmega : IsUnitPhase (quditOmega N) := by
  have : quditOmega N = exp ((2 * Real.pi / N : ℝ) * I) := by
    rw [quditOmega]; congr 1; push_cast; ring
  rw [this]; exact isUnitPhase_exp_mul_I _

variable (N) in
/-- `τ = e^{iπ/N}`. -/
noncomputable def quditTau : ℂ := exp (Real.pi * I / N)

omit [NeZero N] in
theorem isUnitPhase_quditTau : IsUnitPhase (quditTau N) := by
  have : quditTau N = exp ((Real.pi / N : ℝ) * I) := by
    rw [quditTau]; congr 1; push_cast; ring
  rw [this]; exact isUnitPhase_exp_mul_I _

omit [NeZero N] in
theorem quditTau_sq : quditTau N ^ 2 = quditOmega N := by
  rw [quditTau, quditOmega, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem quditTau_pow_N : quditTau N ^ N = -1 := by
  rw [quditTau, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [show (N : ℂ) * (Real.pi * I / N) = Real.pi * I by field_simp, Complex.exp_pi_mul_I]

omit [NeZero N] in
theorem tbsmPhase_eq : tbsmPhase N = -(quditOmega N * quditTau N) := by
  rw [tbsmPhase, quditTau, show (Real.pi : ℂ) * I * (1 / N + 1) = Real.pi * I / N + Real.pi * I by
    ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

variable (N) in
/-- The additive character `e(x) = ω^x` of `ℤ/N`. -/
noncomputable def quditChar (x : Fin N) : ℂ := quditOmega N ^ (x : ℕ)

theorem quditChar_add (x y : Fin N) : quditChar N (x + y) = quditChar N x * quditChar N y := by
  rw [quditChar, Fin.val_add, quditOmega_pow_mod, pow_add]; rfl

theorem quditChar_zero : quditChar N 0 = 1 := by simp [quditChar]

theorem quditChar_one : quditChar N 1 = quditOmega N := by
  rw [quditChar, Fin.val_one', quditOmega_pow_mod, pow_one]

theorem quditChar_mul (x y : Fin N) : quditChar N (x * y) = quditOmega N ^ ((x : ℕ) * y) := by
  rw [quditChar, Fin.val_mul, quditOmega_pow_mod]

omit [NeZero N] in
theorem isUnitPhase_quditChar (x : Fin N) : IsUnitPhase (quditChar N x) :=
  isUnitPhase_quditOmega.pow _

theorem quditChar_neg_mul (x : Fin N) : quditChar N x * quditChar N (-x) = 1 := by
  rw [← quditChar_add, add_neg_cancel, quditChar_zero]

theorem star_quditChar (x : Fin N) : star (quditChar N x) = quditChar N (-x) :=
  (isUnitPhase_quditChar x).star_eq (quditChar_neg_mul x)

/-- The character sum `∑_i e(i u) = N [u = 0]`. -/
theorem sum_quditChar_mul (u : Fin N) :
    ∑ i : Fin N, quditChar N (i * u) = if u = 0 then (N : ℂ) else 0 := by
  have h : ∀ i : Fin N, quditChar N (i * u) = (quditOmega N ^ (u : ℕ)) ^ (i : ℕ) := by
    intro i; rw [quditChar_mul, ← pow_mul, mul_comm]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => (quditOmega N ^ (u : ℕ)) ^ i) N]
  split_ifs with hu
  · subst hu; simp
  · have hprim : IsPrimitiveRoot (quditOmega N) N := by
      rw [quditOmega]; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
    have hne : quditOmega N ^ (u : ℕ) ≠ 1 := by
      rw [Ne, hprim.pow_eq_one_iff_dvd]
      intro hd
      exact hu (Fin.ext (Nat.eq_zero_of_dvd_of_lt hd u.isLt))
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, quditOmega_pow_N, one_pow, sub_self,
      zero_div]

/-! ### The Gauss phase -/

variable (N) in
/-- The Gauss phase `γ(s) = τ^{s(s + N)}`. -/
noncomputable def tbsmGauss (s : Fin N) : ℂ := quditTau N ^ ((s : ℕ) * (s + N))

omit [NeZero N] in
theorem isUnitPhase_tbsmGauss (s : Fin N) : IsUnitPhase (tbsmGauss N s) :=
  isUnitPhase_quditTau.pow _

theorem fin_val_add_one (s : Fin N) :
    ((s + 1 : Fin N) : ℕ) = if (s : ℕ) + 1 < N then (s : ℕ) + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : (s : ℕ) + 1 = N := by have := s.isLt; omega
    rw [this, Nat.mod_self]

/-- **The Gauss step**: `γ(s + 1) = γ(s) (-τ) e(s)`, also across `s = N - 1`. -/
theorem tbsmGauss_add_one (s : Fin N) :
    tbsmGauss N (s + 1) = tbsmGauss N s * (-quditTau N) * quditChar N s := by
  have hω : quditChar N s = quditTau N ^ (2 * (s : ℕ)) := by
    rw [quditChar, pow_mul, quditTau_sq]
  rw [tbsmGauss, tbsmGauss, fin_val_add_one, hω]
  split_ifs with h
  · rw [show ((s : ℕ) + 1) * ((s : ℕ) + 1 + N) = (s : ℕ) * (s + N) + 2 * s + 1 + N by ring,
      pow_add, pow_add, pow_add, quditTau_pow_N]
    ring
  · have hs : (s : ℕ) + 1 = N := by have := s.isLt; omega
    have hnat : ∀ n m : ℕ, n + 1 = m → n * (n + m) + 1 + 2 * n = m * (2 * n + 1) := by
      intro n m h; subst h; ring
    have key : quditTau N ^ ((s : ℕ) * (s + N)) * quditTau N * quditTau N ^ (2 * (s : ℕ)) =
        -1 := by
      rw [← pow_succ, ← pow_add, hnat _ _ hs, pow_mul, quditTau_pow_N]
      exact Odd.neg_one_pow ⟨s, by ring⟩
    simp only [zero_mul, pow_zero]
    rw [← neg_neg (1 : ℂ), ← key]
    ring

/-! ### The Fourier matrix -/

variable (N) in
/-- The Fourier matrix `F_{im} = ω^{im}/√N`. -/
noncomputable def quditFourier : Matrix (Fin N) (Fin N) ℂ :=
  of fun i m => quditChar N (i * m) / (Real.sqrt N : ℂ)

omit [NeZero N] in
theorem sqrt_cast_mul_self : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp

theorem sqrt_cast_ne_zero : (Real.sqrt N : ℂ) ≠ 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN
  exact_mod_cast this.ne'

theorem quditFourier_star_mul_self : star (quditFourier N) * quditFourier N = 1 := by
  ext m m'
  simp only [Matrix.mul_apply, star_apply, quditFourier, of_apply, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  have h : ∀ i : Fin N, (starRingEnd ℂ) (quditChar N (i * m)) / (Real.sqrt N : ℂ) *
      (quditChar N (i * m') / (Real.sqrt N : ℂ)) = quditChar N (i * (m' - m)) / N := by
    intro i
    rw [← Complex.star_def, star_quditChar, div_mul_div_comm, ← quditChar_add,
      sqrt_cast_mul_self, neg_add_eq_sub, mul_sub]
  simp_rw [h]
  rw [← Finset.sum_div, sum_quditChar_mul, Matrix.one_apply]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases hmm : m = m'
  · subst hmm; simp [hN]
  · have : m' - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmm)
    simp [this, hmm]

theorem quditFourier_mem_unitaryGroup : quditFourier N ∈ unitaryGroup (Fin N) ℂ :=
  (mem_unitaryGroup_iff').mpr quditFourier_star_mul_self

theorem quditFourier_mul_star_self : quditFourier N * star (quditFourier N) = 1 :=
  (mem_unitaryGroup_iff).mp quditFourier_mem_unitaryGroup

theorem quditX_eq_monoMat : quditX N = monoMat (· + 1) (fun _ => 1) := rfl

omit [NeZero N] in
theorem quditZ_eq_monoMat : quditZ N = monoMat id (quditChar N) := by
  rw [monoMat_id]; rfl

theorem star_quditX_eq_monoMat : star (quditX N) = monoMat (· - 1) (fun _ => 1) := by
  rw [quditX_eq_monoMat, star_monoMat' (τ := (· - 1)) (fun x => by simp) (fun x => by simp)]
  simp

theorem star_quditZ_eq_monoMat :
    star (quditZ N) = monoMat id (fun j => quditChar N (-j)) := by
  rw [quditZ_eq_monoMat, star_monoMat' (σ := id) (τ := id) (fun x => rfl) (fun x => rfl)]
  simp [star_quditChar]

omit [NeZero N] in
theorem one_eq_monoMat : (1 : Matrix (Fin N) (Fin N) ℂ) = monoMat id (fun _ => 1) :=
  monoMat_id_one.symm

/-! ### Fourier conjugation -/

theorem quditX_mul_quditFourier :
    quditX N * quditFourier N = quditFourier N * star (quditZ N) := by
  ext i m
  rw [quditX_eq_monoMat, monoMat_mul_apply (τ := (· - 1)) (fun x => by simp) (fun x => by simp),
    star_quditZ_eq_monoMat, mul_monoMat_apply]
  simp only [quditFourier, of_apply, id_eq, one_mul, div_mul_eq_mul_div, ← quditChar_add]
  congr 2
  ring

theorem quditZ_mul_quditFourier : quditZ N * quditFourier N = quditFourier N * quditX N := by
  ext i m
  rw [quditZ_eq_monoMat, monoMat_mul_apply (σ := id) (τ := id) (fun x => rfl) (fun x => rfl),
    quditX_eq_monoMat, mul_monoMat_apply]
  simp only [quditFourier, of_apply, id_eq, mul_one, mul_div_assoc', ← quditChar_add]
  congr 2
  ring

theorem quditFourier_conj_star_quditZ :
    quditFourier N * star (quditZ N) * star (quditFourier N) = quditX N := by
  rw [← quditX_mul_quditFourier, Matrix.mul_assoc, quditFourier_mul_star_self, Matrix.mul_one]

theorem quditFourier_conj_quditX :
    quditFourier N * quditX N * star (quditFourier N) = quditZ N := by
  rw [← quditZ_mul_quditFourier, Matrix.mul_assoc, quditFourier_mul_star_self, Matrix.mul_one]

theorem star_quditFourier_conj_quditX :
    star (quditFourier N) * quditX N * quditFourier N = star (quditZ N) := by
  rw [Matrix.mul_assoc, quditX_mul_quditFourier, ← Matrix.mul_assoc, quditFourier_star_mul_self,
    Matrix.one_mul]

theorem star_quditFourier_conj_quditZ :
    star (quditFourier N) * quditZ N * quditFourier N = quditX N := by
  rw [Matrix.mul_assoc, quditZ_mul_quditFourier, ← Matrix.mul_assoc, quditFourier_star_mul_self,
    Matrix.one_mul]

theorem quditFourier_conj_one :
    quditFourier N * 1 * star (quditFourier N) = 1 := by
  rw [Matrix.mul_one, quditFourier_mul_star_self]

theorem star_quditFourier_conj_one :
    star (quditFourier N) * 1 * quditFourier N = 1 := by
  rw [Matrix.mul_one, quditFourier_star_mul_self]

omit [NeZero N] in
theorem quditFourier_conj_smul (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    quditFourier N * (c • A) * star (quditFourier N) =
      c • (quditFourier N * A * star (quditFourier N)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem quditFourier_conj_mul (A B : Matrix (Fin N) (Fin N) ℂ) :
    quditFourier N * (A * B) * star (quditFourier N) =
      (quditFourier N * A * star (quditFourier N)) *
        (quditFourier N * B * star (quditFourier N)) := by
  have h := quditFourier_star_mul_self (N := N)
  calc quditFourier N * (A * B) * star (quditFourier N)
      = quditFourier N * A * (star (quditFourier N) * quditFourier N) * B *
          star (quditFourier N) := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

variable (N) in
/-- `F ⊗ F`. -/
noncomputable def quditFourier2 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  quditFourier N ⊗ₖ quditFourier N

theorem quditFourier2_mem : quditFourier2 N ∈ unitaryGroup (Fin N × Fin N) ℂ :=
  kronecker_mem_unitaryGroup quditFourier_mem_unitaryGroup quditFourier_mem_unitaryGroup

omit [NeZero N] in
theorem star_quditFourier2 :
    star (quditFourier2 N) = star (quditFourier N) ⊗ₖ star (quditFourier N) := by
  rw [quditFourier2, star_eq_conjTranspose, conjTranspose_kronecker]; rfl

omit [NeZero N] in
theorem quditFourier2_conj (A B : Matrix (Fin N) (Fin N) ℂ) :
    quditFourier2 N * (A ⊗ₖ B) * star (quditFourier2 N) =
      (quditFourier N * A * star (quditFourier N)) ⊗ₖ
        (quditFourier N * B * star (quditFourier N)) := by
  rw [star_quditFourier2, quditFourier2, ← mul_kronecker_mul, ← mul_kronecker_mul]

omit [NeZero N] in
theorem star_quditFourier2_conj (A B : Matrix (Fin N) (Fin N) ℂ) :
    star (quditFourier2 N) * (A ⊗ₖ B) * quditFourier2 N =
      (star (quditFourier N) * A * quditFourier N) ⊗ₖ
        (star (quditFourier N) * B * quditFourier N) := by
  rw [star_quditFourier2, quditFourier2, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-! ### The Fourier-frame intertwiner `Ĉ` and the matrix `V̌` -/

variable (N) in
/-- `r(a, t) = γ(1 - t) e(-(1 - t) a)`. -/
noncomputable def tbsmHatPhase (y : Fin N × Fin N) : ℂ :=
  tbsmGauss N (1 - y.2) * quditChar N (-((1 - y.2) * y.1))

variable (N) in
/-- **The intertwiner in the Fourier frame**: `Ĉ|a, t⟩ = r(a, t)|a - 1, t⟩`. -/
noncomputable def tbsmHatC : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  monoMat (fun y => (y.1 - 1, y.2)) (tbsmHatPhase N)

variable (N) in
/-- `g(j, k) = γ(1 - j)^k ω^{(1 - j) k(k - 1)/2}` (`k` read in `{0, …, N - 1}`). -/
noncomputable def tbsmHatG (y : Fin N × Fin N) : ℂ :=
  tbsmGauss N (1 - y.1) ^ (y.2 : ℕ) *
    quditOmega N ^ (((1 - y.1 : Fin N) : ℕ) * ((y.2 : ℕ) * ((y.2 : ℕ) - 1) / 2))

variable (N) in
/-- `V̌|j, k⟩ = g(j, k)|-k, j⟩`: the measurement in the Fourier frame (its adjoint). -/
noncomputable def tbsmHatV : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  monoMat (fun y => (-y.2, y.1)) (tbsmHatG N)

theorem isUnitPhase_tbsmHatPhase (y : Fin N × Fin N) : IsUnitPhase (tbsmHatPhase N y) :=
  (isUnitPhase_tbsmGauss _).mul (isUnitPhase_quditChar _)

theorem isUnitPhase_tbsmHatG (y : Fin N × Fin N) : IsUnitPhase (tbsmHatG N y) :=
  ((isUnitPhase_tbsmGauss _).pow _).mul (isUnitPhase_quditOmega.pow _)

theorem two_mul_triangle (k : ℕ) : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
  Nat.two_mul_div_two_of_even (by rw [mul_comm]; exact Nat.even_mul_succ_self k)

theorem triangle_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | k
  · simp
  · rw [show k + 1 + 1 = k + 2 by ring, Nat.add_sub_cancel,
      show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring, Nat.add_mul_div_left _ _ two_pos]

theorem tbsm_wrap_exp (s k N : ℕ) (h : k + 1 = N) :
    s * (s + N) * (k + 1) + 2 * (s * ((k + 1) * k / 2)) =
      N * (2 * (s * (s + 1) / 2 + s * k)) := by
  subst h
  have hB : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self s)
  rw [show 2 * (s * ((k + 1) * k / 2)) = s * (2 * ((k + 1) * k / 2)) by ring, two_mul_triangle,
    mul_add 2, hB]
  ring

/-- **The step of `g`**: `g(j, k + 1) = r(-k, j) g(j, k)`, also across `k = N - 1`. -/
theorem tbsmHatG_add_one (j k : Fin N) :
    tbsmHatG N (j, k + 1) = tbsmHatPhase N (-k, j) * tbsmHatG N (j, k) := by
  have hr : tbsmHatPhase N (-k, j) =
      tbsmGauss N (1 - j) * quditOmega N ^ (((1 - j : Fin N) : ℕ) * k) := by
    rw [tbsmHatPhase, show -((1 - (-k, j).2) * (-k, j).1) = (1 - j) * k by simp,
      quditChar_mul]
  rw [hr, tbsmHatG, tbsmHatG, fin_val_add_one]
  simp only
  split_ifs with h
  · rw [Nat.add_sub_cancel, triangle_succ, pow_succ, mul_add, pow_add]
    ring
  · have hk : (k : ℕ) + 1 = N := by have := k.isLt; omega
    simp only [pow_zero, zero_mul, Nat.zero_div, mul_zero, mul_one]
    set s := ((1 - j : Fin N) : ℕ)
    have e1 : tbsmGauss N (1 - j) ^ ((k : ℕ) + 1) * quditOmega N ^ (s * ((k + 1) * k / 2)) =
        1 := by
      rw [tbsmGauss, ← pow_mul, ← quditTau_sq, ← pow_mul, ← pow_add,
        show s * (s + N) * ((k : ℕ) + 1) + 2 * (s * (((k : ℕ) + 1) * k / 2)) =
          N * (2 * (s * (s + 1) / 2 + s * k)) from tbsm_wrap_exp s k N hk, pow_mul,
        quditTau_pow_N, pow_mul]
      norm_num
    rw [triangle_succ] at e1
    rw [← e1, pow_succ, mul_add, pow_add]
    ring

/-- **`V̌` intertwines Bob's shift with `Ĉ`**: `V̌ (1 ⊗ X) = Ĉ V̌`. -/
theorem tbsmHatV_mul_shift :
    tbsmHatV N * (1 ⊗ₖ quditX N) = tbsmHatC N * tbsmHatV N := by
  rw [one_eq_monoMat, quditX_eq_monoMat, monoMat_kronecker, tbsmHatV, tbsmHatC, monoMat_mul,
    monoMat_mul]
  refine monoMat_congr (fun ⟨a, b⟩ => ?_) fun ⟨a, b⟩ => ?_
  · ext
    · simp; ring_nf
    · simp
  · simp only [Prod.map, id_eq, mul_one]
    exact tbsmHatG_add_one a b

/-- `V̌ (1 ⊗ Z) = (Z† ⊗ 1) V̌`. -/
theorem tbsmHatV_mul_clock :
    tbsmHatV N * (1 ⊗ₖ quditZ N) = (star (quditZ N) ⊗ₖ 1) * tbsmHatV N := by
  rw [star_quditZ_eq_monoMat, one_eq_monoMat, quditZ_eq_monoMat, monoMat_kronecker,
    monoMat_kronecker, tbsmHatV, monoMat_mul, monoMat_mul]
  refine monoMat_congr (fun ⟨a, b⟩ => rfl) fun ⟨a, b⟩ => ?_
  simp only [Prod.map, id_eq, one_mul, mul_one, neg_neg]
  ring

theorem tbsmHatV_mem : tbsmHatV N ∈ unitaryGroup (Fin N × Fin N) ℂ := by
  let e : (Fin N × Fin N) ≃ (Fin N × Fin N) :=
    ⟨fun y => (-y.2, y.1), fun y => (y.2, -y.1), fun y => by simp, fun y => by simp⟩
  exact monoMat_mem_unitaryGroup e (fun y => isUnitPhase_tbsmHatG y)

theorem star_tbsmHatC : star (tbsmHatC N) =
    monoMat (fun y => (y.1 + 1, y.2)) (fun y => star (tbsmHatPhase N (y.1 + 1, y.2))) := by
  rw [tbsmHatC, star_monoMat' (τ := fun y => (y.1 + 1, y.2)) (fun x => by simp)
    (fun x => by simp)]

theorem tbsmHatC_mem : tbsmHatC N ∈ unitaryGroup (Fin N × Fin N) ℂ := by
  let e : (Fin N × Fin N) ≃ (Fin N × Fin N) :=
    ⟨fun y => (y.1 - 1, y.2), fun y => (y.1 + 1, y.2), fun y => by simp, fun y => by simp⟩
  exact monoMat_mem_unitaryGroup e (fun y => isUnitPhase_tbsmHatPhase y)

/-! ### The Fourier-frame relations of `Ĉ` -/

theorem tbsmHatPhase_shift_fst (a t : Fin N) :
    star (tbsmHatPhase N (a + 1, t)) * tbsmHatPhase N (a, t) =
      quditOmega N * quditChar N (-t) := by
  have hγ := isUnitPhase_tbsmGauss (N := N) (1 - t)
  simp only [tbsmHatPhase, star_mul', star_quditChar, neg_neg]
  calc _ = (star (tbsmGauss N (1 - t)) * tbsmGauss N (1 - t)) *
        (quditChar N ((1 - t) * (a + 1)) * quditChar N (-((1 - t) * a))) := by ring
    _ = quditChar N (1 + -t) := by
        rw [hγ, one_mul, ← quditChar_add]; congr 1; ring
    _ = _ := by rw [quditChar_add, quditChar_one]

theorem tbsmHatPhase_shift_snd (a t : Fin N) :
    star (tbsmHatPhase N (a, t + 1)) * tbsmHatPhase N (a, t) =
      quditChar N (-a) * (tbsmPhase N * quditChar N (-(t + 1))) := by
  have hγ := isUnitPhase_tbsmGauss (N := N) (-t)
  have hstep := tbsmGauss_add_one (N := N) (-t)
  rw [show -t + 1 = 1 - t by ring] at hstep
  simp only [tbsmHatPhase, star_mul', star_quditChar, neg_neg]
  rw [show (1 : Fin N) - (t + 1) = -t by ring, hstep, tbsmPhase_eq]
  calc _ = (star (tbsmGauss N (-t)) * tbsmGauss N (-t)) * (-quditTau N) * quditChar N (-t) *
        (quditChar N (-t * a) * quditChar N (-((1 - t) * a))) := by ring
    _ = (-quditTau N) * quditChar N (-t) * quditChar N (-a) := by
        rw [hγ, one_mul, ← quditChar_add]; congr 2; ring
    _ = _ := by
        have h1 : quditOmega N * quditChar N (-(t + 1)) = quditChar N (-t) := by
          rw [← quditChar_one, ← quditChar_add]; congr 1; ring
        linear_combination (quditTau N * quditChar N (-a)) * h1

theorem tbsmHatC_rel_X0 :
    star (tbsmHatC N) * (star (quditZ N) ⊗ₖ 1) * tbsmHatC N =
      star (quditZ N) ⊗ₖ (quditOmega N • 1) := by
  rw [star_tbsmHatC, star_quditZ_eq_monoMat, one_eq_monoMat, monoMat_kronecker, smul_monoMat,
    monoMat_kronecker, tbsmHatC, monoMat_mul, monoMat_mul]
  refine monoMat_congr (fun ⟨a, b⟩ => by simp) fun ⟨a, b⟩ => ?_
  have h := isUnitPhase_tbsmHatPhase (N := N) (a, b)
  simp only [Prod.map, id_eq, mul_one, sub_add_cancel]
  calc _ = (star (tbsmHatPhase N (a, b)) * tbsmHatPhase N (a, b)) * quditChar N (-(a - 1)) := by
        ring
    _ = _ := by
        rw [h, one_mul, ← quditChar_one, ← quditChar_add]; congr 1; ring

theorem tbsmHatC_rel_Z0 :
    star (tbsmHatC N) * (quditX N ⊗ₖ 1) * tbsmHatC N =
      quditOmega N • (quditX N ⊗ₖ star (quditZ N)) := by
  rw [star_tbsmHatC, star_quditZ_eq_monoMat, quditX_eq_monoMat, one_eq_monoMat,
    monoMat_kronecker, monoMat_kronecker, smul_monoMat, tbsmHatC, monoMat_mul, monoMat_mul]
  refine monoMat_congr (fun ⟨a, b⟩ => by simp) fun ⟨a, b⟩ => ?_
  simp only [Prod.map, id_eq, mul_one, one_mul, sub_add_cancel]
  exact tbsmHatPhase_shift_fst a b

theorem tbsmHatC_rel_0X :
    star (tbsmHatC N) * (1 ⊗ₖ star (quditZ N)) * tbsmHatC N = 1 ⊗ₖ star (quditZ N) := by
  rw [star_tbsmHatC, star_quditZ_eq_monoMat, one_eq_monoMat, monoMat_kronecker, tbsmHatC,
    monoMat_mul, monoMat_mul]
  refine monoMat_congr (fun ⟨a, b⟩ => by simp) fun ⟨a, b⟩ => ?_
  have h := isUnitPhase_tbsmHatPhase (N := N) (a, b)
  simp only [Prod.map, id_eq, one_mul, sub_add_cancel]
  calc _ = (star (tbsmHatPhase N (a, b)) * tbsmHatPhase N (a, b)) * quditChar N (-b) := by ring
    _ = _ := by rw [h, one_mul]

theorem tbsmHatC_rel_0Z :
    star (tbsmHatC N) * (1 ⊗ₖ quditX N) * tbsmHatC N =
      star (quditZ N) ⊗ₖ (tbsmPhase N • (star (quditZ N) * quditX N)) := by
  rw [star_quditZ_eq_monoMat, quditX_eq_monoMat, monoMat_mul, smul_monoMat, one_eq_monoMat,
    monoMat_kronecker, monoMat_kronecker, star_tbsmHatC, tbsmHatC, monoMat_mul, monoMat_mul]
  refine monoMat_congr (fun ⟨a, b⟩ => by simp) fun ⟨a, b⟩ => ?_
  simp only [Prod.map, id_eq, mul_one, sub_add_cancel]
  exact tbsmHatPhase_shift_snd a b

/-! ### The measurement and its intertwiners -/

variable (N) in
/-- **The dimension-`N` twisted Bell measurement** (columns are the basis vectors):
`M = ((F ⊗ F) V̌)†`. -/
noncomputable def tbsmQuditMeas : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  star (quditFourier2 N * tbsmHatV N)

theorem tbsmQuditMeas_mem_unitaryGroup :
    tbsmQuditMeas N ∈ unitaryGroup (Fin N × Fin N) ℂ :=
  Unitary.star_mem (Submonoid.mul_mem _ quditFourier2_mem tbsmHatV_mem)

variable (N) in
/-- `𝓜_X = M† (1 ⊗ X) M`. -/
noncomputable def tbsmQuditMX : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  star (tbsmQuditMeas N) * (1 ⊗ₖ quditX N) * tbsmQuditMeas N

variable (N) in
/-- `𝓜_Z = M† (1 ⊗ Z) M`. -/
noncomputable def tbsmQuditMZ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  star (tbsmQuditMeas N) * (1 ⊗ₖ quditZ N) * tbsmQuditMeas N

omit [NeZero N] in
theorem conj_of_intertwine {W V A C : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hV : V ∈ unitaryGroup (Fin N × Fin N) ℂ) (h : V * A = C * V) :
    W * V * A * star (W * V) = W * C * star W := by
  have hV' : V * star V = 1 := (mem_unitaryGroup_iff).mp hV
  rw [star_mul]
  calc W * V * A * (star V * star W) = W * (V * A) * star V * star W := by
        simp only [Matrix.mul_assoc]
    _ = W * C * (V * star V) * star W := by rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV', Matrix.mul_one]

/-- **The explicit intertwiner** `𝓜_X = (F ⊗ F) Ĉ (F ⊗ F)†`. -/
theorem tbsmQuditMX_eq :
    tbsmQuditMX N = quditFourier2 N * tbsmHatC N * star (quditFourier2 N) := by
  rw [tbsmQuditMX, tbsmQuditMeas, star_star]
  exact conj_of_intertwine tbsmHatV_mem tbsmHatV_mul_shift

/-- **`𝓜_Z = X ⊗ 1`.** -/
theorem tbsmQuditMZ_eq : tbsmQuditMZ N = quditX N ⊗ₖ 1 := by
  rw [tbsmQuditMZ, tbsmQuditMeas, star_star,
    conj_of_intertwine tbsmHatV_mem tbsmHatV_mul_clock, quditFourier2_conj,
    quditFourier_conj_star_quditZ, Matrix.mul_one, quditFourier_mul_star_self]

omit [NeZero N] in
theorem conj_conj_eq (W C G : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    star (W * C * star W) * G * (W * C * star W) =
      W * (star C * (star W * G * W) * C) * star W := by
  simp only [star_mul, star_star, Matrix.mul_assoc]

/-- **[PPDG, `app:twistedbell`, `eq:imp1`, `eq:imp2`] for `b = X`**: `𝓜_X` intertwines the
generators with the printed `P_{a₁,a₂,X}`. -/
theorem tbsmQuditMX_intertwines :
    star (tbsmQuditMX N) * (quditX N ⊗ₖ 1) * tbsmQuditMX N = tbsmPX0X N ∧
    star (tbsmQuditMX N) * (quditZ N ⊗ₖ 1) * tbsmQuditMX N = tbsmPZ0X N ∧
    star (tbsmQuditMX N) * (1 ⊗ₖ quditX N) * tbsmQuditMX N = tbsmP0XX N ∧
    star (tbsmQuditMX N) * (1 ⊗ₖ quditZ N) * tbsmQuditMX N = tbsmP0ZX N := by
  simp only [tbsmQuditMX_eq, conj_conj_eq, star_quditFourier2_conj,
    star_quditFourier_conj_quditX, star_quditFourier_conj_quditZ, star_quditFourier_conj_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tbsmHatC_rel_X0, quditFourier2_conj, quditFourier_conj_star_quditZ,
      quditFourier_conj_smul, quditFourier_conj_one, tbsmPX0X]
  · rw [tbsmHatC_rel_Z0, Matrix.mul_smul, Matrix.smul_mul, quditFourier2_conj,
      quditFourier_conj_quditX, quditFourier_conj_star_quditZ, tbsmPZ0X]
  · rw [tbsmHatC_rel_0X, quditFourier2_conj, quditFourier_conj_one,
      quditFourier_conj_star_quditZ, tbsmP0XX]
  · rw [tbsmHatC_rel_0Z, quditFourier2_conj, quditFourier_conj_star_quditZ,
      quditFourier_conj_smul, quditFourier_conj_mul, quditFourier_conj_star_quditZ,
      quditFourier_conj_quditX, tbsmP0ZX]

theorem quditX_mem_unitaryGroup : quditX N ∈ unitaryGroup (Fin N) ℂ := by
  rw [quditX_eq_monoMat]
  exact monoMat_mem_unitaryGroup (Equiv.addRight 1) (fun _ => by simp)

theorem star_quditX_mul_quditX : star (quditX N) * quditX N = 1 :=
  (mem_unitaryGroup_iff').mp quditX_mem_unitaryGroup

/-- **[PPDG, `app:twistedbell`, `eq:imp1`, `eq:imp2`] for `b = Z`**: `𝓜_Z = X ⊗ 1` intertwines
the generators with the printed `P_{a₁,a₂,Z}`. -/
theorem tbsmQuditMZ_intertwines :
    star (tbsmQuditMZ N) * (quditX N ⊗ₖ 1) * tbsmQuditMZ N = tbsmPX0Z N ∧
    star (tbsmQuditMZ N) * (quditZ N ⊗ₖ 1) * tbsmQuditMZ N = tbsmPZ0Z N ∧
    star (tbsmQuditMZ N) * (1 ⊗ₖ quditX N) * tbsmQuditMZ N = tbsmP0XZ N ∧
    star (tbsmQuditMZ N) * (1 ⊗ₖ quditZ N) * tbsmQuditMZ N = tbsmP0ZZ N := by
  have hs : star (quditX N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) = star (quditX N) ⊗ₖ 1 := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]; rfl
  have hZX : star (quditX N) * quditZ N * quditX N = quditOmega N • quditZ N := by
    rw [Matrix.mul_assoc, quditZ_mul_quditX, Matrix.mul_smul, ← Matrix.mul_assoc,
      star_quditX_mul_quditX, Matrix.one_mul]
  simp only [tbsmQuditMZ_eq, hs, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    star_quditX_mul_quditX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tbsmPX0Z]
  · rw [hZX, tbsmPZ0Z, smul_kronecker]
  · rw [tbsmP0XZ]
  · rw [tbsmP0ZZ]

/-- **The Weyl–Heisenberg relations hold without further normalization**: `𝓜_X^N = 𝓜_Z^N = 1`
and `𝓜_Z 𝓜_X = ω 𝓜_X 𝓜_Z`. -/
theorem tbsmQuditM_weylHeisenberg :
    tbsmQuditMX N ^ N = 1 ∧ tbsmQuditMZ N ^ N = 1 ∧
      tbsmQuditMZ N * tbsmQuditMX N = quditOmega N • (tbsmQuditMX N * tbsmQuditMZ N) := by
  have hM := tbsmQuditMeas_mem_unitaryGroup (N := N)
  have h1 : tbsmQuditMeas N * star (tbsmQuditMeas N) = 1 := (mem_unitaryGroup_iff).mp hM
  have h2 : star (tbsmQuditMeas N) * tbsmQuditMeas N = 1 := (mem_unitaryGroup_iff').mp hM
  have hpow : ∀ (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (n : ℕ),
      (star (tbsmQuditMeas N) * A * tbsmQuditMeas N) ^ n =
        star (tbsmQuditMeas N) * A ^ n * tbsmQuditMeas N := by
    intro A n
    induction n with
    | zero => simp [h2]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (tbsmQuditMeas N) (star (tbsmQuditMeas N)), h1, Matrix.one_mul]
  have hmul : ∀ (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      (star (tbsmQuditMeas N) * A * tbsmQuditMeas N) *
        (star (tbsmQuditMeas N) * B * tbsmQuditMeas N) =
        star (tbsmQuditMeas N) * (A * B) * tbsmQuditMeas N := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (tbsmQuditMeas N) (star (tbsmQuditMeas N)), h1, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [tbsmQuditMX, hpow, kronecker_pow', one_pow, quditX_pow_N, one_kronecker_one,
      Matrix.mul_one, h2]
  · rw [tbsmQuditMZ, hpow, kronecker_pow', one_pow, quditZ_pow_N, one_kronecker_one,
      Matrix.mul_one, h2]
  · rw [tbsmQuditMX, tbsmQuditMZ, hmul, hmul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      quditZ_mul_quditX, Matrix.one_mul, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The qudit hierarchy conditions -/

variable (N) in
/-- The Weyl operator `X^p Z^q`. -/
noncomputable def quditWeyl (p q : ℕ) : Matrix (Fin N) (Fin N) ℂ := quditX N ^ p * quditZ N ^ q

variable (N) in
/-- `𝓜_b = M† (1 ⊗ X^{b₁} Z^{b₂}) M`. -/
noncomputable def quditCalM (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (b : Fin N × Fin N) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  star M * (1 ⊗ₖ quditWeyl N b.1 b.2) * M

variable (N) in
/-- **The qudit one-ebit condition** ([PPDG], section "Higher dimensions"):
`M† (1 ⊗ X^{b₁} Z^{b₂}) M` is a permutation matrix with phases for every `b`. -/
def QuditOneEbitLevel (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  M ∈ unitaryGroup (Fin N × Fin N) ℂ ∧ ∀ b, IsRowMonomial (quditCalM N M b)

variable (N) in
/-- **The qudit three-ebit condition** (the dimension-`d` form of `eq:3ebit`,
`eq:app:3ebit-2`): `𝓜_b† (X^{a₁} Z^{a₂} ⊗ X^{a₃} Z^{a₄}) 𝓜_b` is monomial for all `b, a`. -/
def QuditThreeEbitLevel (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  M ∈ unitaryGroup (Fin N × Fin N) ℂ ∧ ∀ b a₁ a₂ : Fin N × Fin N,
    IsRowMonomial (star (quditCalM N M b) *
      (quditWeyl N a₁.1 a₁.2 ⊗ₖ quditWeyl N a₂.1 a₂.2) * quditCalM N M b)

theorem quditZ_pow_mul_quditX_pow (q p : ℕ) :
    quditZ N ^ q * quditX N ^ p = quditOmega N ^ (q * p) • (quditX N ^ p * quditZ N ^ q) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc,
      quditZ_pow_mul_quditX, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ,
      ← pow_add, mul_add, mul_one]

theorem quditWeyl_mul (p q p' q' : ℕ) :
    quditWeyl N p q * quditWeyl N p' q' =
      quditOmega N ^ (q * p') • quditWeyl N (p + p') (q + q') := by
  rw [quditWeyl, quditWeyl, quditWeyl, Matrix.mul_assoc, ← Matrix.mul_assoc (quditZ N ^ q),
    quditZ_pow_mul_quditX_pow, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← pow_add, Matrix.mul_assoc, ← pow_add]

theorem isRowMonomial_quditWeyl (p q : ℕ) : IsRowMonomial (quditWeyl N p q) := by
  have hp : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, IsRowMonomial A → ∀ n, IsRowMonomial (A ^ n) := by
    intro A hA n
    induction n with
    | zero => rw [pow_zero]; exact isRowMonomial_one
    | succ n ih => rw [pow_succ]; exact ih.mul hA
  exact (hp isRowMonomial_quditX p).mul (hp isRowMonomial_quditZ q)

/-- A phase times a two-qudit Weyl operator. -/
def IsPhaseWeyl2 (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  ∃ (c : ℂ) (p q r t : ℕ), A = c • (quditWeyl N p q ⊗ₖ quditWeyl N r t)

theorem IsPhaseWeyl2.mul {A B : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hA : IsPhaseWeyl2 A) (hB : IsPhaseWeyl2 B) : IsPhaseWeyl2 (A * B) := by
  obtain ⟨c, p, q, r, t, rfl⟩ := hA
  obtain ⟨c', p', q', r', t', rfl⟩ := hB
  refine ⟨c * c' * (quditOmega N ^ (q * p') * quditOmega N ^ (t * r')), p + p', q + q', r + r',
    t + t', ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, quditWeyl_mul, quditWeyl_mul,
    smul_kronecker, kronecker_smul]
  simp only [smul_smul]
  congr 1
  ring

theorem IsPhaseWeyl2.smul {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ} (hA : IsPhaseWeyl2 A)
    (c : ℂ) : IsPhaseWeyl2 (c • A) := by
  obtain ⟨d, p, q, r, t, rfl⟩ := hA
  exact ⟨c * d, p, q, r, t, by rw [smul_smul]⟩

theorem IsPhaseWeyl2.isRowMonomial {A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hA : IsPhaseWeyl2 A) : IsRowMonomial A := by
  obtain ⟨c, p, q, r, t, rfl⟩ := hA
  exact ((isRowMonomial_quditWeyl p q).kronecker (isRowMonomial_quditWeyl r t)).smul c

theorem isPhaseWeyl2_kronecker (p q r t : ℕ) :
    IsPhaseWeyl2 (quditWeyl N p q ⊗ₖ quditWeyl N r t) := ⟨1, p, q, r, t, by rw [one_smul]⟩

theorem quditWeyl_one_zero : quditWeyl N 1 0 = quditX N := by simp [quditWeyl]
theorem quditWeyl_zero_one : quditWeyl N 0 1 = quditZ N := by simp [quditWeyl]
theorem quditWeyl_zero_zero : quditWeyl N 0 0 = 1 := by simp [quditWeyl]
theorem quditWeyl_one_one : quditWeyl N 1 1 = quditX N * quditZ N := by simp [quditWeyl]

/-- `U` normalizes the phase Weyl operators by `W ↦ U† W U`. -/
def NormalizesWeyl2 (U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  ∀ p q r t, IsPhaseWeyl2 (star U * (quditWeyl N p q ⊗ₖ quditWeyl N r t) * U)

/-- **Normalizers from the four generators.** -/
theorem normalizesWeyl2_of_gen {U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N × Fin N) ℂ)
    (h1 : IsPhaseWeyl2 (star U * (quditX N ⊗ₖ 1) * U))
    (h2 : IsPhaseWeyl2 (star U * (quditZ N ⊗ₖ 1) * U))
    (h3 : IsPhaseWeyl2 (star U * (1 ⊗ₖ quditX N) * U))
    (h4 : IsPhaseWeyl2 (star U * (1 ⊗ₖ quditZ N) * U)) : NormalizesWeyl2 U := by
  have hU1 : U * star U = 1 := (mem_unitaryGroup_iff).mp hU
  have hU2 : star U * U = 1 := (mem_unitaryGroup_iff').mp hU
  have hmul : ∀ A B : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
      star U * (A * B) * U = (star U * A * U) * (star U * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), hU1, Matrix.one_mul]
  have hpow : ∀ (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      IsPhaseWeyl2 (star U * A * U) → ∀ n, IsPhaseWeyl2 (star U * A ^ n * U) := by
    intro A hA n
    induction n with
    | zero =>
      rw [pow_zero, Matrix.mul_one, hU2]
      exact ⟨1, 0, 0, 0, 0, by simp [quditWeyl]⟩
    | succ n ih => rw [pow_succ, hmul]; exact ih.mul hA
  intro p q r t
  have e : quditWeyl N p q ⊗ₖ quditWeyl N r t =
      (quditX N ⊗ₖ 1) ^ p * (quditZ N ⊗ₖ 1) ^ q * (1 ⊗ₖ quditX N) ^ r * (1 ⊗ₖ quditZ N) ^ t := by
    simp only [kronecker_pow', one_pow, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      quditWeyl]
  rw [e, hmul, hmul, hmul]
  exact (((hpow _ h1 p).mul (hpow _ h2 q)).mul (hpow _ h3 r)).mul (hpow _ h4 t)

theorem NormalizesWeyl2.mul {U V : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hU : NormalizesWeyl2 U) (hV : NormalizesWeyl2 V) : NormalizesWeyl2 (U * V) := by
  intro p q r t
  obtain ⟨c, p', q', r', t', hc⟩ := hU p q r t
  have e : star (U * V) * (quditWeyl N p q ⊗ₖ quditWeyl N r t) * (U * V) =
      c • (star V * (quditWeyl N p' q' ⊗ₖ quditWeyl N r' t') * V) := by
    calc _ = star V * (star U * (quditWeyl N p q ⊗ₖ quditWeyl N r t) * U) * V := by
          rw [star_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact (hV p' q' r' t').smul c

theorem NormalizesWeyl2.pow {U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hU : NormalizesWeyl2 U) : ∀ n, NormalizesWeyl2 (U ^ n)
  | 0 => fun p q r t => by rw [pow_zero, star_one, Matrix.one_mul, Matrix.mul_one]; exact
      isPhaseWeyl2_kronecker p q r t
  | n + 1 => by rw [pow_succ]; exact (hU.pow n).mul hU

theorem normalizesWeyl2_tbsmQuditMX : NormalizesWeyl2 (tbsmQuditMX N) := by
  have hM := tbsmQuditMeas_mem_unitaryGroup (N := N)
  have hmem : tbsmQuditMX N ∈ unitaryGroup (Fin N × Fin N) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM)
      (kronecker_mem_unitaryGroup (one_mem _) quditX_mem_unitaryGroup)) hM
  obtain ⟨h1, h2, h3, h4⟩ := tbsmQuditMX_intertwines (N := N)
  refine normalizesWeyl2_of_gen hmem ?_ ?_ ?_ ?_
  · rw [h1, tbsmPX0X, ← quditWeyl_one_zero, kronecker_smul, ← quditWeyl_zero_zero]
    exact (isPhaseWeyl2_kronecker _ _ _ _).smul _
  · rw [h2, tbsmPZ0X, ← quditWeyl_zero_one, ← quditWeyl_one_zero]
    exact (isPhaseWeyl2_kronecker _ _ _ _).smul _
  · rw [h3, tbsmP0XX, ← quditWeyl_zero_zero, ← quditWeyl_one_zero]
    exact isPhaseWeyl2_kronecker _ _ _ _
  · rw [h4, tbsmP0ZX, kronecker_smul, ← quditWeyl_one_one, ← quditWeyl_one_zero]
    exact (isPhaseWeyl2_kronecker _ _ _ _).smul _

theorem normalizesWeyl2_tbsmQuditMZ : NormalizesWeyl2 (tbsmQuditMZ N) := by
  have hmem : tbsmQuditMZ N ∈ unitaryGroup (Fin N × Fin N) ℂ := by
    rw [tbsmQuditMZ_eq]; exact kronecker_mem_unitaryGroup quditX_mem_unitaryGroup (one_mem _)
  obtain ⟨h1, h2, h3, h4⟩ := tbsmQuditMZ_intertwines (N := N)
  refine normalizesWeyl2_of_gen hmem ?_ ?_ ?_ ?_
  · rw [h1, tbsmPX0Z, ← quditWeyl_one_zero, ← quditWeyl_zero_zero]
    exact isPhaseWeyl2_kronecker _ _ _ _
  · rw [h2, tbsmPZ0Z, ← quditWeyl_zero_one, ← quditWeyl_zero_zero]
    exact (isPhaseWeyl2_kronecker _ _ _ _).smul _
  · rw [h3, tbsmP0XZ, ← quditWeyl_zero_zero, ← quditWeyl_one_zero]
    exact isPhaseWeyl2_kronecker _ _ _ _
  · rw [h4, tbsmP0ZZ, ← quditWeyl_zero_zero, ← quditWeyl_zero_one]
    exact isPhaseWeyl2_kronecker _ _ _ _

theorem quditCalM_tbsmQuditMeas (b : Fin N × Fin N) :
    quditCalM N (tbsmQuditMeas N) b = tbsmQuditMX N ^ (b.1 : ℕ) * tbsmQuditMZ N ^ (b.2 : ℕ) := by
  have hM := tbsmQuditMeas_mem_unitaryGroup (N := N)
  have h1 : tbsmQuditMeas N * star (tbsmQuditMeas N) = 1 := (mem_unitaryGroup_iff).mp hM
  have h2 : star (tbsmQuditMeas N) * tbsmQuditMeas N = 1 := (mem_unitaryGroup_iff').mp hM
  have hmul : ∀ (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      star (tbsmQuditMeas N) * (A * B) * tbsmQuditMeas N =
        (star (tbsmQuditMeas N) * A * tbsmQuditMeas N) *
          (star (tbsmQuditMeas N) * B * tbsmQuditMeas N) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (tbsmQuditMeas N) (star (tbsmQuditMeas N)), h1, Matrix.one_mul]
  have hpow : ∀ (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (n : ℕ),
      star (tbsmQuditMeas N) * A ^ n * tbsmQuditMeas N =
        (star (tbsmQuditMeas N) * A * tbsmQuditMeas N) ^ n := by
    intro A n
    induction n with
    | zero => simp [h2]
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  have e : (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ quditWeyl N b.1 b.2 =
      (1 ⊗ₖ quditX N) ^ (b.1 : ℕ) * (1 ⊗ₖ quditZ N) ^ (b.2 : ℕ) := by
    simp only [kronecker_pow', one_pow, ← mul_kronecker_mul, Matrix.one_mul, quditWeyl]
  rw [quditCalM, e, hmul, hpow, hpow]
  rfl

/-- **[PPDG, `app:twistedbell`]: the dimension-`N` twisted Bell measurement is at the
three-ebit level** of the qudit Vaidman scheme, for every `N ≥ 1`. -/
theorem tbsmQuditMeas_threeEbit : QuditThreeEbitLevel N (tbsmQuditMeas N) := by
  refine ⟨tbsmQuditMeas_mem_unitaryGroup, fun b a₁ a₂ => ?_⟩
  rw [quditCalM_tbsmQuditMeas]
  exact ((normalizesWeyl2_tbsmQuditMX.pow _).mul (normalizesWeyl2_tbsmQuditMZ.pow _) _ _ _
    _).isRowMonomial

/-- `P† D P` is diagonal for a row-monomial `P` and a diagonal `D`. -/
theorem isRowMonomial_conj_diagonal_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsRowMonomial P) (d : ι → ℂ) {x y : ι} (hxy : x ≠ y) :
    (star P * diagonal d * P) x y = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [diagonal_mul, star_apply]
  obtain ⟨z, hz⟩ := hP k
  by_cases hx : x = z
  · subst hx
    rw [hz y (Ne.symm hxy)]; simp
  · rw [hz x hx]; simp

/-- **Not at the one-ebit level** (`N ≥ 2`): `𝓜_X` is not monomial, since
`𝓜_X† (Z ⊗ 1) 𝓜_X = ω (Z ⊗ X)` is not diagonal. -/
theorem tbsmQuditMeas_not_oneEbit (hN : 2 ≤ N) : ¬ QuditOneEbitLevel N (tbsmQuditMeas N) := by
  intro h
  have hX := h.2 (1, 0)
  have e : quditCalM N (tbsmQuditMeas N) (1, 0) = tbsmQuditMX N := by
    rw [quditCalM, tbsmQuditMX]
    congr 2
    have : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [this, quditWeyl]; simp
  rw [e] at hX
  have hdiag : quditZ N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) =
      diagonal (fun y : Fin N × Fin N => quditOmega N ^ (y.1 : ℕ) * 1) := by
    rw [quditZ, ← diagonal_one, diagonal_kronecker_diagonal]
  have h0 := isRowMonomial_conj_diagonal_apply hX (fun y : Fin N × Fin N =>
    quditOmega N ^ (y.1 : ℕ) * 1) (x := (0, 1)) (y := (0, 0)) (by
      intro h'
      have := congrArg (fun p => (p.2 : ℕ)) h'
      simp only [Fin.val_zero] at this
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
      exact one_ne_zero this)
  rw [← hdiag, (tbsmQuditMX_intertwines (N := N)).2.1, tbsmPZ0X] at h0
  have hω : quditOmega N ≠ 0 := by
    intro h0'; have := isUnitPhase_quditOmega (N := N); rw [IsUnitPhase, h0'] at this; simp at this
  simp [quditZ, quditX, hω] at h0

/-! ### Uniqueness of the intertwiners -/

theorem quditOmega_pow_val_inj {a b : Fin N}
    (h : quditOmega N ^ (a : ℕ) = quditOmega N ^ (b : ℕ)) : a = b := by
  have hprim : IsPrimitiveRoot (quditOmega N) N := by
    rw [quditOmega]; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  exact Fin.ext (hprim.pow_inj a.isLt b.isLt h)

theorem eq_zero_of_diagonal_commute {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    {S : Matrix ι ι ℂ} (h : diagonal d * S = S * diagonal d) {i j : ι} (hij : d i ≠ d j) :
    S i j = 0 := by
  have := congrFun (congrFun h i) j
  rw [diagonal_mul, mul_diagonal] at this
  have : (d i - d j) * S i j = 0 := by linear_combination this
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hij)

/-- **Schur's lemma for the two-qudit Weyl group**: a matrix commuting with `X ⊗ 1`, `Z ⊗ 1`,
`1 ⊗ X`, `1 ⊗ Z` is a scalar. -/
theorem eq_smul_one_of_commute_weyl {S : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (h1 : (quditX N ⊗ₖ 1) * S = S * (quditX N ⊗ₖ 1))
    (h2 : (quditZ N ⊗ₖ 1) * S = S * (quditZ N ⊗ₖ 1))
    (h3 : (1 ⊗ₖ quditX N) * S = S * (1 ⊗ₖ quditX N))
    (h4 : (1 ⊗ₖ quditZ N) * S = S * (1 ⊗ₖ quditZ N)) : ∃ c : ℂ, S = c • 1 := by
  rw [quditZ, ← diagonal_one, diagonal_kronecker_diagonal] at h2
  rw [quditZ, ← diagonal_one, diagonal_kronecker_diagonal] at h4
  have hoff : ∀ i j, i ≠ j → S i j = 0 := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hij
    by_cases hx : x = x'
    · subst hx
      have hy : y ≠ y' := fun hy => hij (by rw [hy])
      refine eq_zero_of_diagonal_commute h4 ?_
      simp only [one_mul]
      exact fun h => hy (quditOmega_pow_val_inj h)
    · refine eq_zero_of_diagonal_commute h2 ?_
      simp only [mul_one]
      exact fun h => hx (quditOmega_pow_val_inj h)
  have hshift : ∀ (σ τ : Fin N × Fin N → Fin N × Fin N), (∀ x, σ (τ x) = x) →
      (∀ x, τ (σ x) = x) → monoMat σ (fun _ => 1) * S = S * monoMat σ (fun _ => 1) →
      ∀ k, S k k = S (σ k) (σ k) := by
    intro σ τ hστ hτσ h k
    have := congrFun (congrFun h (σ k)) k
    rw [monoMat_mul_apply hστ hτσ, mul_monoMat_apply, hτσ] at this
    simpa using this
  rw [quditX_eq_monoMat, one_eq_monoMat, monoMat_kronecker] at h1 h3
  have hs1 := hshift (Prod.map (fun x => x + 1) id) (fun y => (y.1 - 1, y.2))
    (fun y => by simp [Prod.map]) (fun y => by simp [Prod.map]) (by simpa using h1)
  have hs3 := hshift (Prod.map id (fun x => x + 1)) (fun y => (y.1, y.2 - 1))
    (fun y => by simp [Prod.map]) (fun y => by simp [Prod.map]) (by simpa using h3)
  have hconst : ∀ (n m : ℕ), S ((n : Fin N), (m : Fin N)) ((n : Fin N), (m : Fin N)) =
      S (0, 0) (0, 0) := by
    intro n m
    induction n with
    | zero =>
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← ih, Nat.cast_succ]
        have := hs3 ((0 : ℕ), (m : Fin N))
        simpa using this.symm
    | succ n ih =>
      rw [← ih, Nat.cast_succ]
      have := hs1 ((n : Fin N), (m : Fin N))
      simpa using this.symm
  refine ⟨S (0, 0) (0, 0), ?_⟩
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · rw [← hij, ← hconst x y]
    simp
  · rw [hoff _ _ hij, mul_zero]

/-- **Intertwiners of the two-qudit Weyl generators are unique up to a phase**: if a unitary
`U` satisfies `U† G U = P_G` for the four generators `G`, every solution `T` of the Sylvester
system `G T = T P_G` is a multiple of `U`. -/
theorem intertwiner_unique {U T P₁ P₂ P₃ P₄ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N × Fin N) ℂ)
    (e1 : star U * (quditX N ⊗ₖ 1) * U = P₁) (e2 : star U * (quditZ N ⊗ₖ 1) * U = P₂)
    (e3 : star U * (1 ⊗ₖ quditX N) * U = P₃) (e4 : star U * (1 ⊗ₖ quditZ N) * U = P₄)
    (h1 : (quditX N ⊗ₖ 1) * T = T * P₁) (h2 : (quditZ N ⊗ₖ 1) * T = T * P₂)
    (h3 : (1 ⊗ₖ quditX N) * T = T * P₃) (h4 : (1 ⊗ₖ quditZ N) * T = T * P₄) :
    ∃ c : ℂ, T = c • U := by
  have hu1 : U * star U = 1 := (mem_unitaryGroup_iff).mp hU
  have hu2 : star U * U = 1 := (mem_unitaryGroup_iff').mp hU
  have key : ∀ G P : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
      star U * G * U = P → G * T = T * P → G * (T * star U) = T * star U * G := by
    intro G P hP hT
    have e : P * star U = star U * G := by
      rw [← hP, Matrix.mul_assoc, hu1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hT, Matrix.mul_assoc, e, ← Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_weyl (key _ _ e1 h1) (key _ _ e2 h2)
    (key _ _ e3 h3) (key _ _ e4 h4)
  refine ⟨c, ?_⟩
  calc T = T * star U * U := by rw [Matrix.mul_assoc, hu2, Matrix.mul_one]
    _ = _ := by rw [hc, Matrix.smul_mul, Matrix.one_mul]

/-- **The intertwiner `M_X` of `eq:3ebitnullspace` is unique up to a phase**: every solution `T`
of `G T = T P_{G,X}` for the four generators (the printed `P_{a₁,a₂,X}`) is a multiple of
`𝓜_X`. -/
theorem tbsmQuditMX_unique {T : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (h1 : (quditX N ⊗ₖ 1) * T = T * tbsmPX0X N) (h2 : (quditZ N ⊗ₖ 1) * T = T * tbsmPZ0X N)
    (h3 : (1 ⊗ₖ quditX N) * T = T * tbsmP0XX N) (h4 : (1 ⊗ₖ quditZ N) * T = T * tbsmP0ZX N) :
    ∃ c : ℂ, T = c • tbsmQuditMX N := by
  have hM := tbsmQuditMeas_mem_unitaryGroup (N := N)
  have hmem : tbsmQuditMX N ∈ unitaryGroup (Fin N × Fin N) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM)
      (kronecker_mem_unitaryGroup (one_mem _) quditX_mem_unitaryGroup)) hM
  obtain ⟨e1, e2, e3, e4⟩ := tbsmQuditMX_intertwines (N := N)
  exact intertwiner_unique hmem e1 e2 e3 e4 h1 h2 h3 h4

/-- **The intertwiner `M_Z` is unique up to a phase** (printed `P_{a₁,a₂,Z}`): every solution is
a multiple of `𝓜_Z = X ⊗ 1`. -/
theorem tbsmQuditMZ_unique {T : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (h1 : (quditX N ⊗ₖ 1) * T = T * tbsmPX0Z N) (h2 : (quditZ N ⊗ₖ 1) * T = T * tbsmPZ0Z N)
    (h3 : (1 ⊗ₖ quditX N) * T = T * tbsmP0XZ N) (h4 : (1 ⊗ₖ quditZ N) * T = T * tbsmP0ZZ N) :
    ∃ c : ℂ, T = c • tbsmQuditMZ N := by
  have hmem : tbsmQuditMZ N ∈ unitaryGroup (Fin N × Fin N) ℂ := by
    rw [tbsmQuditMZ_eq]; exact kronecker_mem_unitaryGroup quditX_mem_unitaryGroup (one_mem _)
  obtain ⟨e1, e2, e3, e4⟩ := tbsmQuditMZ_intertwines (N := N)
  exact intertwiner_unique hmem e1 e2 e3 e4 h1 h2 h3 h4

end NLQC.Papers.PauwelsLocalization
