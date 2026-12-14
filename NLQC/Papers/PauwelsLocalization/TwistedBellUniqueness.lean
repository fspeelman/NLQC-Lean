module

public import NLQC.Papers.PauwelsLocalization.TwistedBellIntertwiner
public import NLQC.Papers.PauwelsLocalization.Properties

@[expose] public section

/-!
# The dimension-`d` twisted Bell measurement: uniqueness and the case `d = 2`
-/

namespace NLQC.Papers.PauwelsLocalization

open Matrix Complex NLQC.Math NLQC.Core
open scoped Kronecker
open Fin.CommRing

variable {N : ℕ} [NeZero N]

/-! ### The commutant of `{1 ⊗ X, 1 ⊗ Z}` -/

/-- **The commutant of Bob's Weyl operators**: a matrix commuting with `1 ⊗ X` and `1 ⊗ Z` is
`A ⊗ 1`. -/
theorem eq_kronecker_one_of_commute_bobWeyl {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Matrix (ι × Fin N) (ι × Fin N) ℂ}
    (hX : ((1 : Matrix ι ι ℂ) ⊗ₖ quditX N) * S = S * ((1 : Matrix ι ι ℂ) ⊗ₖ quditX N))
    (hZ : ((1 : Matrix ι ι ℂ) ⊗ₖ quditZ N) * S = S * ((1 : Matrix ι ι ℂ) ⊗ₖ quditZ N)) :
    ∃ A : Matrix ι ι ℂ, S = A ⊗ₖ 1 := by
  rw [quditZ, ← diagonal_one, diagonal_kronecker_diagonal] at hZ
  have hoff : ∀ (a a' : ι) (y y' : Fin N), y ≠ y' → S (a, y) (a', y') = 0 := by
    intro a a' y y' hy
    refine eq_zero_of_diagonal_commute hZ ?_
    simp only [one_mul]
    exact fun h => hy (quditOmega_pow_val_inj h)
  rw [quditX_eq_monoMat, ← monoMat_id_one, monoMat_kronecker] at hX
  have hshift : ∀ (a a' : ι) (y y' : Fin N), S (a, y) (a', y') = S (a, y + 1) (a', y' + 1) := by
    intro a a' y y'
    have := congrFun (congrFun hX (a, y + 1)) (a', y')
    rw [monoMat_mul_apply (τ := fun p => (p.1, p.2 - 1)) (fun p => by simp [Prod.map])
      (fun p => by simp [Prod.map]), mul_monoMat_apply] at this
    simpa [Prod.map] using this
  have hconst : ∀ (a a' : ι) (n : ℕ), S (a, (n : Fin N)) (a', (n : Fin N)) = S (a, 0) (a', 0) := by
    intro a a' n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hshift, ih]
  refine ⟨of fun a a' => S (a, 0) (a', 0), ?_⟩
  ext ⟨a, y⟩ ⟨a', y'⟩
  rw [kroneckerMap_apply, of_apply, Matrix.one_apply]
  split_ifs with hy
  · subst hy
    rw [mul_one, ← hconst a a' y]
    simp
  · rw [mul_zero, hoff a a' y y' hy]

/-- **Uniqueness of the intertwiner up to Alice's unitaries** (the qudit form of the source's
uniqueness lemma in `app:vaidman`): two unitaries `M`, `M'` with the same `M† (1 ⊗ X) M` and
`M† (1 ⊗ Z) M` satisfy `M' = (V ⊗ 1) M` for a unitary `V`. -/
theorem eq_kronecker_one_mul_of_bobWeyl_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {M M' : Matrix (ι × Fin N) (ι × Fin N) ℂ} (hM : M ∈ unitaryGroup (ι × Fin N) ℂ)
    (hM' : M' ∈ unitaryGroup (ι × Fin N) ℂ)
    (hX : star M' * ((1 : Matrix ι ι ℂ) ⊗ₖ quditX N) * M' =
      star M * ((1 : Matrix ι ι ℂ) ⊗ₖ quditX N) * M)
    (hZ : star M' * ((1 : Matrix ι ι ℂ) ⊗ₖ quditZ N) * M' =
      star M * ((1 : Matrix ι ι ℂ) ⊗ₖ quditZ N) * M) :
    ∃ V ∈ unitaryGroup ι ℂ, M' = (V ⊗ₖ 1) * M := by
  set T := M' * star M with hT
  have hMM : M * star M = 1 := (mem_unitaryGroup_iff).mp hM
  have hMM' : M' * star M' = 1 := (mem_unitaryGroup_iff).mp hM'
  have hcomm : ∀ G : Matrix (ι × Fin N) (ι × Fin N) ℂ,
      star M' * G * M' = star M * G * M → G * T = T * G := by
    intro G h
    have h2 : M' * (star M' * G * M') * star M = M' * (star M * G * M) * star M := by rw [h]
    simp only [Matrix.mul_assoc] at h2
    rw [hMM, Matrix.mul_one, ← Matrix.mul_assoc M' (star M'), hMM', Matrix.one_mul] at h2
    rw [hT]
    simpa only [Matrix.mul_assoc] using h2
  obtain ⟨A, hA⟩ := eq_kronecker_one_of_commute_bobWeyl (hcomm _ hX) (hcomm _ hZ)
  have hTu : T ∈ unitaryGroup (ι × Fin N) ℂ := Submonoid.mul_mem _ hM' (Unitary.star_mem hM)
  refine ⟨A, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    have h := (mem_unitaryGroup_iff').mp hTu
    rw [hA, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul] at h
    ext a a'
    have := congrFun (congrFun h (a, 0)) (a', 0)
    simpa [kroneckerMap_apply, Matrix.one_apply, star_eq_conjTranspose] using this
  · rw [← hA, hT, Matrix.mul_assoc, (mem_unitaryGroup_iff').mp hM, Matrix.mul_one]

omit [NeZero N] in
/-- `(V ⊗ W)† (1 ⊗ G) (V ⊗ W) = 1 ⊗ W† G W` for a unitary `V`. -/
theorem star_kronecker_conj_one_kronecker {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℂ} (hV : V ∈ unitaryGroup ι ℂ) (W G : Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (ι × Fin N) (ι × Fin N) ℂ) :
    star ((V ⊗ₖ W) * M) * ((1 : Matrix ι ι ℂ) ⊗ₖ G) * ((V ⊗ₖ W) * M) =
      star M * ((1 : Matrix ι ι ℂ) ⊗ₖ (star W * G * W)) * M := by
  have hVV : star V * V = 1 := (mem_unitaryGroup_iff').mp hV
  have key : star (V ⊗ₖ W) * ((1 : Matrix ι ι ℂ) ⊗ₖ G) * (V ⊗ₖ W) =
      (1 : Matrix ι ι ℂ) ⊗ₖ (star W * G * W) := by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, ← star_eq_conjTranspose, hVV, ← star_eq_conjTranspose]
  rw [star_mul, ← key]
  simp only [Matrix.mul_assoc]

/-! ### Uniqueness of the dimension-`N` twisted Bell measurement -/

variable (N) in
/-- Bob's intertwiner `𝓜'_X = M'† (1 ⊗ X) M'` of a candidate measurement. -/
noncomputable def tbsmBobX (M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  star M' * (1 ⊗ₖ quditX N) * M'

variable (N) in
/-- Bob's intertwiner `𝓜'_Z = M'† (1 ⊗ Z) M'` of a candidate measurement. -/
noncomputable def tbsmBobZ (M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  star M' * (1 ⊗ₖ quditZ N) * M'

theorem tbsmBobX_tbsmQuditMeas : tbsmBobX N (tbsmQuditMeas N) = tbsmQuditMX N := rfl

theorem tbsmBobZ_tbsmQuditMeas : tbsmBobZ N (tbsmQuditMeas N) = tbsmQuditMZ N := rfl

/-- **`M` is unique up to Alice's unitaries**: every unitary `M'` with the intertwiners of
`tbsmQuditMeas N` is `(V ⊗ 1) M` with `V` unitary. -/
theorem tbsmQuditMeas_unique {M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hM' : M' ∈ unitaryGroup (Fin N × Fin N) ℂ) (hX : tbsmBobX N M' = tbsmQuditMX N)
    (hZ : tbsmBobZ N M' = tbsmQuditMZ N) :
    ∃ V ∈ unitaryGroup (Fin N) ℂ, M' = (V ⊗ₖ 1) * tbsmQuditMeas N :=
  eq_kronecker_one_mul_of_bobWeyl_eq tbsmQuditMeas_mem_unitaryGroup hM' hX hZ

/-- The converse: `(V ⊗ 1) M` has the intertwiners of `M`. -/
theorem tbsmBobX_kronecker_one_mul {V : Matrix (Fin N) (Fin N) ℂ}
    (hV : V ∈ unitaryGroup (Fin N) ℂ) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    tbsmBobX N ((V ⊗ₖ 1) * M) = tbsmBobX N M ∧ tbsmBobZ N ((V ⊗ₖ 1) * M) = tbsmBobZ N M := by
  simp only [tbsmBobX, tbsmBobZ]
  constructor <;>
  · rw [star_kronecker_conj_one_kronecker hV, star_one, Matrix.one_mul, Matrix.mul_one]

/-! ### All solutions of the printed equations -/

omit [NeZero N] in
theorem quditZ_mem_unitaryGroup : quditZ N ∈ unitaryGroup (Fin N) ℂ := by
  rw [quditZ_eq_monoMat]
  exact monoMat_mem_unitaryGroup (Equiv.refl _) (fun y => isUnitPhase_quditChar y)

theorem quditWeyl_mem_unitaryGroup (p q : ℕ) : quditWeyl N p q ∈ unitaryGroup (Fin N) ℂ :=
  Submonoid.mul_mem _ (Submonoid.pow_mem _ quditX_mem_unitaryGroup p)
    (Submonoid.pow_mem _ quditZ_mem_unitaryGroup q)

/-- The commutation phases of a Weyl operator: `(X^a Z^b) X = ω^b X (X^a Z^b)` and
`Z (X^a Z^b) = ω^a (X^a Z^b) Z`. -/
theorem quditWeyl_comm (a b : ℕ) :
    quditWeyl N a b * quditX N = quditOmega N ^ b • (quditX N * quditWeyl N a b) ∧
      quditZ N * quditWeyl N a b = quditOmega N ^ a • (quditWeyl N a b * quditZ N) := by
  constructor
  · have h := quditZ_pow_mul_quditX_pow (N := N) b 1
    simp only [pow_one, mul_one] at h
    rw [quditWeyl, Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_succ,
      ← Matrix.mul_assoc (quditX N), ← pow_succ']
  · have h := quditZ_pow_mul_quditX_pow (N := N) 1 a
    simp only [pow_one, one_mul] at h
    rw [quditWeyl, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ',
      Matrix.mul_assoc, ← pow_succ]

omit [NeZero N] in
/-- For a unitary `W` with `W G = c G W`, `W† G W = c⁻¹ G` in the form `c • (W† G W) = G`. -/
theorem smul_star_conj_of_comm {W G : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitaryGroup (Fin N) ℂ) {c : ℂ} (h : W * G = c • (G * W)) :
    c • (star W * G * W) = G := by
  have hWW : star W * W = 1 := (mem_unitaryGroup_iff').mp hW
  calc c • (star W * G * W) = star W * (c • (G * W)) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = G := by rw [← h, ← Matrix.mul_assoc, hWW, Matrix.one_mul]

variable (N) in
/-- **The printed equations `eq:imp1`, `eq:imp2` for `b = X, Z`** ([PPDG, `app:twistedbell`],
`eq:app:3ebit-2`): `M'` is unitary and its intertwiners `𝓜'_b = M'† (1 ⊗ b) M'` satisfy
`𝓜'_b† G 𝓜'_b = P_{G,b}` for the four generators `G` and the printed `P`. -/
def TbsmQuditEquations (M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) : Prop :=
  M' ∈ unitaryGroup (Fin N × Fin N) ℂ ∧
    (star (tbsmBobX N M') * (quditX N ⊗ₖ 1) * tbsmBobX N M' = tbsmPX0X N ∧
      star (tbsmBobX N M') * (quditZ N ⊗ₖ 1) * tbsmBobX N M' = tbsmPZ0X N ∧
      star (tbsmBobX N M') * (1 ⊗ₖ quditX N) * tbsmBobX N M' = tbsmP0XX N ∧
      star (tbsmBobX N M') * (1 ⊗ₖ quditZ N) * tbsmBobX N M' = tbsmP0ZX N) ∧
    (star (tbsmBobZ N M') * (quditX N ⊗ₖ 1) * tbsmBobZ N M' = tbsmPX0Z N ∧
      star (tbsmBobZ N M') * (quditZ N ⊗ₖ 1) * tbsmBobZ N M' = tbsmPZ0Z N ∧
      star (tbsmBobZ N M') * (1 ⊗ₖ quditX N) * tbsmBobZ N M' = tbsmP0XZ N ∧
      star (tbsmBobZ N M') * (1 ⊗ₖ quditZ N) * tbsmBobZ N M' = tbsmP0ZZ N)

omit [NeZero N] in
/-- `star A * G * A = P` with `A` unitary gives the Sylvester form `G * A = A * P`. -/
theorem mul_eq_of_star_conj_eq {A G P : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hA : A ∈ unitaryGroup (Fin N × Fin N) ℂ) (h : star A * G * A = P) : G * A = A * P := by
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (mem_unitaryGroup_iff).mp hA, Matrix.one_mul]

omit [NeZero N] in
theorem star_conj_smul_of_unitPhase {c : ℂ} (hc : IsUnitPhase c)
    (A G : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    star (c • A) * G * (c • A) = star A * G * A := by
  have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
  simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul]

omit [NeZero N] in
/-- The `N`-th power of `M'† (1 ⊗ W) M'` for a unitary `M'`. -/
theorem star_conj_pow {M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hM' : M' ∈ unitaryGroup (Fin N × Fin N) ℂ) (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) : (star M' * A * M') ^ n = star M' * A ^ n * M' := by
  have h1 : M' * star M' = 1 := (mem_unitaryGroup_iff).mp hM'
  have h2 : star M' * M' = 1 := (mem_unitaryGroup_iff').mp hM'
  induction n with
  | zero => simp [h2]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M' (star M'), h1, Matrix.one_mul]

/-- A multiple `c • U` of a matrix with `U^N = 1` satisfies `(c • U)^N = 1` only for `c^N = 1`;
then `c = ω^k`. -/
theorem exists_quditOmega_pow_eq {c : ℂ} {U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}
    (hU : U ^ N = 1) (h : (c • U) ^ N = 1) : ∃ k : ℕ, c = quditOmega N ^ k := by
  rw [smul_pow, hU] at h
  have hc : c ^ N = 1 := by
    have := congrFun (congrFun h (0, 0)) (0, 0)
    simpa using this
  have hprim : IsPrimitiveRoot (quditOmega N) N := by
    rw [quditOmega]; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one hc
  exact ⟨k, hk.symm⟩

/-- **[PPDG, `app:twistedbell`], all solutions**: a matrix satisfies the printed equations
`eq:imp1`, `eq:imp2` (for `b = X, Z`) iff it is `(V ⊗ X^a Z^b) M` with `V` unitary, `M` the
dimension-`N` twisted Bell measurement. -/
theorem tbsmQuditEquations_iff (M' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) :
    TbsmQuditEquations N M' ↔ ∃ V ∈ unitaryGroup (Fin N) ℂ, ∃ a b : ℕ,
      M' = (V ⊗ₖ quditWeyl N a b) * tbsmQuditMeas N := by
  have hMX := tbsmQuditMX_intertwines (N := N)
  have hMZ := tbsmQuditMZ_intertwines (N := N)
  constructor
  · rintro ⟨hM', ⟨x1, x2, x3, x4⟩, ⟨z1, z2, z3, z4⟩⟩
    have hAX : tbsmBobX N M' ∈ unitaryGroup (Fin N × Fin N) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM')
        (kronecker_mem_unitaryGroup (one_mem _) quditX_mem_unitaryGroup)) hM'
    have hAZ : tbsmBobZ N M' ∈ unitaryGroup (Fin N × Fin N) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hM')
        (kronecker_mem_unitaryGroup (one_mem _) quditZ_mem_unitaryGroup)) hM'
    obtain ⟨c, hc⟩ := tbsmQuditMX_unique (mul_eq_of_star_conj_eq hAX x1)
      (mul_eq_of_star_conj_eq hAX x2) (mul_eq_of_star_conj_eq hAX x3)
      (mul_eq_of_star_conj_eq hAX x4)
    obtain ⟨c', hc'⟩ := tbsmQuditMZ_unique (mul_eq_of_star_conj_eq hAZ z1)
      (mul_eq_of_star_conj_eq hAZ z2) (mul_eq_of_star_conj_eq hAZ z3)
      (mul_eq_of_star_conj_eq hAZ z4)
    obtain ⟨hXN, hZN, -⟩ := tbsmQuditM_weylHeisenberg (N := N)
    have hpX : (tbsmBobX N M') ^ N = 1 := by
      rw [tbsmBobX, star_conj_pow hM', kronecker_pow', one_pow, quditX_pow_N, one_kronecker_one,
        Matrix.mul_one, (mem_unitaryGroup_iff').mp hM']
    have hpZ : (tbsmBobZ N M') ^ N = 1 := by
      rw [tbsmBobZ, star_conj_pow hM', kronecker_pow', one_pow, quditZ_pow_N, one_kronecker_one,
        Matrix.mul_one, (mem_unitaryGroup_iff').mp hM']
    obtain ⟨k, rfl⟩ := exists_quditOmega_pow_eq hXN (hc ▸ hpX)
    obtain ⟨l, rfl⟩ := exists_quditOmega_pow_eq hZN (hc' ▸ hpZ)
    -- the Bob correction `W = X^l Z^{N k - k}`
    set W := quditWeyl N l (N * k - k) with hWdef
    have hW := quditWeyl_mem_unitaryGroup (N := N) l (N * k - k)
    obtain ⟨cX, cZ⟩ := quditWeyl_comm (N := N) l (N * k - k)
    have hωk : quditOmega N ^ (N * k - k) * quditOmega N ^ k = 1 := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp
      · rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero
          (NeZero.ne N))), pow_mul, quditOmega_pow_N, one_pow]
    -- `W† X W = ω^k X` and `W† Z W = ω^l Z`
    have eX : star W * quditX N * W = quditOmega N ^ k • quditX N := by
      have := smul_star_conj_of_comm hW cX
      calc star W * quditX N * W
          = (quditOmega N ^ k * quditOmega N ^ (N * k - k)) • (star W * quditX N * W) := by
            rw [mul_comm, hωk, one_smul]
        _ = _ := by rw [← smul_smul, this]
    have eZ : star W * quditZ N * W = quditOmega N ^ l • quditZ N := by
      have h' : W * quditZ N = (quditOmega N ^ l)⁻¹ • (quditZ N * W) := by
        have hne : quditOmega N ^ l ≠ 0 := by
          intro h0
          have := (isUnitPhase_quditOmega (N := N)).pow l
          rw [IsUnitPhase, h0] at this; simp at this
        rw [cZ, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have := smul_star_conj_of_comm hW h'
      have hne : quditOmega N ^ l ≠ 0 := by
        intro h0
        have := (isUnitPhase_quditOmega (N := N)).pow l
        rw [IsUnitPhase, h0] at this; simp at this
      calc star W * quditZ N * W
          = (quditOmega N ^ l * (quditOmega N ^ l)⁻¹) • (star W * quditZ N * W) := by
            rw [mul_inv_cancel₀ hne, one_smul]
        _ = _ := by rw [← smul_smul, this]
    set M'' := ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ W) * tbsmQuditMeas N with hM''
    have hM''u : M'' ∈ unitaryGroup (Fin N × Fin N) ℂ :=
      Submonoid.mul_mem _ (kronecker_mem_unitaryGroup (one_mem _) hW)
        tbsmQuditMeas_mem_unitaryGroup
    have hX'' : star M' * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ quditX N) * M' =
        star M'' * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ quditX N) * M'' := by
      rw [hM'', star_kronecker_conj_one_kronecker (one_mem _), eX, kronecker_smul,
        Matrix.mul_smul, Matrix.smul_mul]
      exact hc
    have hZ'' : star M' * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ quditZ N) * M' =
        star M'' * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ quditZ N) * M'' := by
      rw [hM'', star_kronecker_conj_one_kronecker (one_mem _), eZ, kronecker_smul,
        Matrix.mul_smul, Matrix.smul_mul]
      exact hc'
    obtain ⟨V, hV, hVe⟩ := eq_kronecker_one_mul_of_bobWeyl_eq hM''u hM' hX'' hZ''
    refine ⟨V, hV, l, N * k - k, ?_⟩
    rw [hVe, hM'', ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · rintro ⟨V, hV, a, b, rfl⟩
    have hW := quditWeyl_mem_unitaryGroup (N := N) a b
    have hM' : (V ⊗ₖ quditWeyl N a b) * tbsmQuditMeas N ∈ unitaryGroup (Fin N × Fin N) ℂ :=
      Submonoid.mul_mem _ (kronecker_mem_unitaryGroup hV hW) tbsmQuditMeas_mem_unitaryGroup
    obtain ⟨cX, cZ⟩ := quditWeyl_comm (N := N) a b
    have uX := (isUnitPhase_quditOmega (N := N)).pow b
    have uZ := (isUnitPhase_quditOmega (N := N)).pow a
    -- `W† X W = star(ω^b) X` and `W† Z W = ω^a Z`
    have eX : star (quditWeyl N a b) * quditX N * quditWeyl N a b =
        star (quditOmega N ^ b) • quditX N := by
      have := smul_star_conj_of_comm hW cX
      calc star (quditWeyl N a b) * quditX N * quditWeyl N a b
          = (star (quditOmega N ^ b) * quditOmega N ^ b) •
              (star (quditWeyl N a b) * quditX N * quditWeyl N a b) := by rw [uX, one_smul]
        _ = _ := by rw [← smul_smul, this]
    have eZ : star (quditWeyl N a b) * quditZ N * quditWeyl N a b =
        quditOmega N ^ a • quditZ N := by
      have hWW : star (quditWeyl N a b) * quditWeyl N a b = 1 := (mem_unitaryGroup_iff').mp hW
      rw [Matrix.mul_assoc, cZ, Matrix.mul_smul, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
    have hbX : tbsmBobX N ((V ⊗ₖ quditWeyl N a b) * tbsmQuditMeas N) =
        star (quditOmega N ^ b) • tbsmQuditMX N := by
      rw [tbsmBobX, star_kronecker_conj_one_kronecker hV, eX, kronecker_smul, Matrix.mul_smul,
        Matrix.smul_mul]
      rfl
    have hbZ : tbsmBobZ N ((V ⊗ₖ quditWeyl N a b) * tbsmQuditMeas N) =
        quditOmega N ^ a • tbsmQuditMZ N := by
      rw [tbsmBobZ, star_kronecker_conj_one_kronecker hV, eZ, kronecker_smul, Matrix.mul_smul,
        Matrix.smul_mul]
      rfl
    have uX' : IsUnitPhase (star (quditOmega N ^ b)) := by
      unfold IsUnitPhase at uX ⊢; rw [star_star, mul_comm]; exact uX
    refine ⟨hM', ?_, ?_⟩
    · simp only [hbX, star_conj_smul_of_unitPhase uX']
      exact hMX
    · simp only [hbZ, star_conj_smul_of_unitPhase uZ]
      exact hMZ

/-! ### The case `d = 2` -/

/-- **The entries of the measurement**: `M_{x,y} = conj(g(x) F_{y₁,-x₂} F_{y₂,x₁})`. -/
theorem tbsmQuditMeas_apply (x y : Fin N × Fin N) :
    tbsmQuditMeas N x y =
      star (tbsmHatG N x) * star (quditFourier N y.1 (-x.2) * quditFourier N y.2 x.1) := by
  have hstar : star (tbsmHatV N) = monoMat (fun p : Fin N × Fin N => (p.2, -p.1))
      (fun p => star (tbsmHatG N (p.2, -p.1))) := by
    rw [tbsmHatV, star_monoMat' (τ := fun p : Fin N × Fin N => (p.2, -p.1)) (fun p => by simp)
      (fun p => by simp)]
  rw [tbsmQuditMeas, star_mul, hstar, monoMat_mul_apply (τ := fun p => (-p.2, p.1))
    (fun p => by simp) (fun p => by simp)]
  simp [quditFourier2, kroneckerMap_apply, star_apply]

theorem quditOmega_two : quditOmega 2 = -1 := by
  rw [quditOmega, show (2 * Real.pi * I / (2 : ℕ) : ℂ) = Real.pi * I by push_cast; ring,
    Complex.exp_pi_mul_I]

theorem quditTau_two : quditTau 2 = I := by
  rw [quditTau, show (Real.pi * I / (2 : ℕ) : ℂ) = Real.pi / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- `S† = diag(1, -i)`. -/
noncomputable def phaseSAdj : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -I]

theorem phaseSAdj_mem_unitaryGroup : phaseSAdj ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', phaseSAdj, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i; fin_cases i <;> simp

/-- **[PPDG, `app:twistedbell`], `d = 2`**: the dimension-`2` twisted Bell measurement is
`(S† ⊗ 1)` times the displayed form `appC 4` of tBSM. -/
theorem tbsmQuditMeas_two_eq : tbsmQuditMeas 2 = (phaseSAdj ⊗ₖ 1) * appC 4 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hsq]
  have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; push_cast; rfl
  have hω := quditOmega_two
  have hτ := quditTau_two
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [tbsmQuditMeas_apply]
  have hn : repNorm (appRep 4) = 4 := rfl
  simp only [appC, hn, appHat, tbsmTwistHat,
    phaseSAdj, Matrix.mul_apply, kroneckerMap_apply, diagonal_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, tbsmHatG, tbsmGauss, quditFourier, quditChar, of_apply,
    hω, hτ]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fintype.sum_prod_type, matOfList, q2idx, ZOmega.toC, ZOmega.omegaC_sq,
      Complex.conj_ofReal, div_eq_mul_inv] <;> rw [h4] <;> ring_nf <;>
    simp only [hsq2, Complex.I_sq] <;> ring_nf

/-- **[PPDG, `app:twistedbell`], `d = 2`**: the dimension-`2` measurement is equivalent to the
`app:twistedbell` display of tBSM (by `S† ⊗ 1` alone). -/
theorem tbsmQuditMeas_two_basisEquiv_appC_four : BasisEquiv (appC 4) (tbsmQuditMeas 2) :=
  ⟨phaseSAdj, 1, false, 1, phaseSAdj_mem_unitaryGroup, one_mem _, isMonomialUnitary_one, by
    rw [tbsmQuditMeas_two_eq]; simp [swapIf]⟩

/-- **The `d = 2` measurement is in the class of tBSM** (`rep 5`, Theorem 2). -/
theorem tbsmQuditMeas_two_basisEquiv_rep : BasisEquiv (rep 5) (tbsmQuditMeas 2) :=
  (app_equiv (k := 4) (by norm_num)).trans tbsmQuditMeas_two_basisEquiv_appC_four

/-- **The `d = 2` measurement is equivalent to the printed tBSM matrix of `app:properties`**
(`appC 2`, the basis of `eq:tbsm`). -/
theorem tbsmQuditMeas_two_basisEquiv_appC : BasisEquiv (appC 2) (tbsmQuditMeas 2) :=
  (app_equiv (k := 2) (by norm_num)).symm.trans tbsmQuditMeas_two_basisEquiv_rep

/-- Among the eight classes of Theorem 2, the `d = 2` measurement lies exactly in tBSM's. -/
theorem tbsmQuditMeas_two_basisEquiv_rep_iff {i : ℕ} (hi : i < 8) :
    BasisEquiv (rep i) (tbsmQuditMeas 2) ↔ i = 5 := by
  constructor
  · intro h
    exact theorem_two.2 i hi 5 (by norm_num) (h.trans tbsmQuditMeas_two_basisEquiv_rep.symm)
  · rintro rfl
    exact tbsmQuditMeas_two_basisEquiv_rep

/-- **The Bloch invariants of the `d = 2` measurement** are those of tBSM: `10, 7, 41/8`. -/
theorem tbsmQuditMeas_two_blochPowerSum :
    blochPowerSum (tbsmQuditMeas 2) 2 = 10 ∧ blochPowerSum (tbsmQuditMeas 2) 3 = 7 ∧
      blochPowerSum (tbsmQuditMeas 2) 4 = 41 / 8 := by
  obtain ⟨h2, h3, h4⟩ := blochPowerSum_rep (i := 5) (by norm_num)
  have e := tbsmQuditMeas_two_basisEquiv_rep.blochPowerSum_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [e, h2]; norm_num [blochValues]
  · rw [e, h3]; norm_num [blochValues]
  · rw [e, h4]; norm_num [blochValues]

end NLQC.Papers.PauwelsLocalization
