module

public import NLQC.Core.Games.QuantumCloningGame
public import NLQC.Core.Channels.PiChannels

@[expose] public section

/-!
# The `k`-party quantum cloning game

Escolà-Farràs–Colisson Palais–Speelman, arXiv:2410.22157v1, `def:kpartyQCG`,
`thm:w_k_parties_EPR` and `eq:optimal_strategy`, for `k` parties holding laboratories of a common
finite dimension and a referee of dimension `d`. On the public target `x` the party `x` must
share `Φ⁺` with the referee.

* `multiProj x = Φ⁺_{P_x R} ⊗ 1` on `(Fin k → Q) × Q` (`multiProj_apply`), defined through the
  split `splitAt x` of party `x`; for `x ≠ y` the pair split `pairSplit` turns
  `Π_x Π_y` into `Π_A Π_B ⊗ 1`, so `‖Π_x Π_y‖ ≤ 1/d` (`opNorm_multiProj_mul_le`).
* `opNorm_sum_multiProj_le`: `‖Σ_x Π_x‖ ≤ 1 + (k - 1)/d` (Tomamichel's lemma with the cyclic
  shifts of `Fin k`).
* `multiSuccess_congr`: target `x`'s success only depends on party `x`'s channel;
  `MultiStrategy.value_le`: every strategy wins with probability at most `(1 + (k - 1)/d)/k`.
* `multiOptStrategy_value`: the state `∝ Σ_x |Φ⁺⟩_{RP_x} |0…0⟩` of `eq:optimal_strategy`
  attains it, so `isGreatest_multiValue`: `ω*(QCG_k) = (1 + (k - 1)/d)/k`, which is
  `1/2 + 1/(2k)` for a qubit.
-/

namespace NLQC.Core.CloningGame

open Matrix NLQC NLQC.Math NLQC.Core.DecoderScore
open scoped ComplexOrder MatrixOrder Kronecker

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-! ### `Φ⁺` on one party and the referee -/

section Phi

variable (Q) in
/-- `Φ⁺` on `P × R`. -/
noncomputable def phiProj : Matrix (Q × Q) (Q × Q) ℂ :=
  of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (Fintype.card Q : ℂ)⁻¹ else 0

theorem phiProj_isHermitian : (phiProj Q).IsHermitian := by
  ext ⟨a, r⟩ ⟨a', r'⟩
  simp only [phiProj, conjTranspose_apply, of_apply]
  split_ifs <;> simp_all

theorem phiProj_mul_self [Nonempty Q] : phiProj Q * phiProj Q = phiProj Q := by
  ext ⟨a, r⟩ ⟨a', r'⟩
  simp only [phiProj, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, ite_and, ite_mul,
    mul_ite, zero_mul, mul_zero]
  simp [Finset.sum_ite_eq]
  split_ifs <;> simp_all

end Phi

/-! ### Splitting off one party -/

section Split

variable {J : Type} [Fintype J] [DecidableEq J]

variable (Q) in
/-- Split party `x` off: `(v, r) ↦ ((v x, r), v|_{≠ x})`. -/
def splitAt (x : J) : (J → Q) × Q ≃ (Q × Q) × ({z // z ≠ x} → Q) :=
  ((Equiv.funSplitAt x Q).prodCongr (Equiv.refl Q)).trans
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype Q] [DecidableEq Q] [Fintype J] in
@[simp] theorem splitAt_apply (x : J) (v : J → Q) (r : Q) :
    splitAt Q x (v, r) = ((v x, r), fun z : {z // z ≠ x} => v z.1) := rfl

variable (Q) in
/-- **The target projector of party `x`**: `Φ⁺_{P_x R} ⊗ 1_{others}`. -/
noncomputable def multiProj (x : J) : Matrix ((J → Q) × Q) ((J → Q) × Q) ℂ :=
  (phiProj Q ⊗ₖ (1 : Matrix ({z // z ≠ x} → Q) ({z // z ≠ x} → Q) ℂ)).submatrix
    (splitAt Q x) (splitAt Q x)

omit [Fintype Q] [DecidableEq Q] [Fintype J] [DecidableEq J] in
theorem restrict_eq_iff {x : J} (v w : J → Q) :
    ((fun z : {z // z ≠ x} => v z.1) = fun z : {z // z ≠ x} => w z.1) ↔
      ∀ z, z ≠ x → v z = w z := by
  constructor
  · intro h z hz
    exact congrFun h ⟨z, hz⟩
  · intro h
    funext z
    exact h z z.2

/-- The entries of `Π_x`: `d⁻¹` when the parties other than `x` agree and party `x` agrees
with the referee on both sides. -/
theorem multiProj_apply (x : J) (v w : J → Q) (r r' : Q) :
    multiProj Q x (v, r) (w, r') =
      if (∀ z, z ≠ x → v z = w z) ∧ v x = r ∧ w x = r' then (Fintype.card Q : ℂ)⁻¹ else 0 := by
  simp only [multiProj, submatrix_apply, splitAt_apply, kroneckerMap_apply, phiProj, of_apply,
    Matrix.one_apply, restrict_eq_iff]
  split_ifs <;> simp_all

theorem multiProj_isHermitian (x : J) : (multiProj Q x).IsHermitian := by
  rw [multiProj, IsHermitian, conjTranspose_submatrix, conjTranspose_kronecker,
    phiProj_isHermitian.eq, conjTranspose_one]

theorem multiProj_mul_self [Nonempty Q] (x : J) :
    multiProj Q x * multiProj Q x = multiProj Q x := by
  rw [multiProj, submatrix_mul_equiv, ← mul_kronecker_mul, phiProj_mul_self, Matrix.one_mul]

theorem isEffect_multiProj [Nonempty Q] (x : J) : IsEffect (multiProj Q x) :=
  isEffect_of_projection (multiProj_isHermitian x) (multiProj_mul_self x)

/-! ### Two parties at once -/

/-- Split two different parties `x ≠ y` off: `(v, r) ↦ (((v x, v y), r), v|_{≠ x, y})`. -/
def pairSplit {x y : J} (hxy : x ≠ y) :
    (J → Q) × Q ≃ ((Q × Q) × Q) × ({z // z ≠ x ∧ z ≠ y} → Q) where
  toFun p := (((p.1 x, p.1 y), p.2), fun z => p.1 z.1)
  invFun q := (fun z => if hx : z = x then q.1.1.1 else if hy : z = y then q.1.1.2 else
    q.2 ⟨z, hx, hy⟩, q.1.2)
  left_inv := by
    rintro ⟨v, r⟩
    ext z
    · by_cases hx : z = x
      · subst hx
        simp
      · by_cases hy : z = y
        · subst hy
          simp [hx]
        · simp [hx, hy]
    · rfl
  right_inv := by
    rintro ⟨⟨⟨a, b⟩, r⟩, u⟩
    simp only [↓reduceDIte, Ne.symm hxy, Prod.mk.injEq, true_and]
    funext z
    simp [z.2.1, z.2.2]

omit [Fintype Q] [DecidableEq Q] [Fintype J] in
theorem pairSplit_symm_apply_fst {x y : J} (hxy : x ≠ y) (a b r : Q)
    (u : {z // z ≠ x ∧ z ≠ y} → Q) (z : J) :
    ((pairSplit hxy).symm (((a, b), r), u)).1 z =
      if hx : z = x then a else if hy : z = y then b else u ⟨z, hx, hy⟩ := rfl

omit [Fintype Q] [DecidableEq Q] [Fintype J] in
theorem pairSplit_agree_x_iff {x y : J} (hxy : x ≠ y) (a b r a' b' r' : Q)
    (u u' : {z // z ≠ x ∧ z ≠ y} → Q) :
    (∀ z, z ≠ x → ((pairSplit hxy).symm (((a, b), r), u)).1 z =
      ((pairSplit hxy).symm (((a', b'), r'), u')).1 z) ↔ b = b' ∧ u = u' := by
  simp only [pairSplit_symm_apply_fst]
  constructor
  · intro h
    refine ⟨by simpa [Ne.symm hxy] using h y (Ne.symm hxy), funext fun z => ?_⟩
    simpa [z.2.1, z.2.2] using h z z.2.1
  · rintro ⟨rfl, rfl⟩ z hz
    simp [hz]

omit [Fintype Q] [DecidableEq Q] [Fintype J] in
theorem pairSplit_agree_y_iff {x y : J} (hxy : x ≠ y) (a b r a' b' r' : Q)
    (u u' : {z // z ≠ x ∧ z ≠ y} → Q) :
    (∀ z, z ≠ y → ((pairSplit hxy).symm (((a, b), r), u)).1 z =
      ((pairSplit hxy).symm (((a', b'), r'), u')).1 z) ↔ a = a' ∧ u = u' := by
  simp only [pairSplit_symm_apply_fst]
  constructor
  · intro h
    refine ⟨by simpa using h x hxy, funext fun z => ?_⟩
    simpa [z.2.1, z.2.2] using h z z.2.2
  · rintro ⟨rfl, rfl⟩ z hz
    simp [hz]

theorem multiProj_submatrix_pairSplit_x {x y : J} (hxy : x ≠ y) :
    (multiProj Q x).submatrix (pairSplit hxy).symm (pairSplit hxy).symm =
      projA Q ⊗ₖ (1 : Matrix ({z // z ≠ x ∧ z ≠ y} → Q) ({z // z ≠ x ∧ z ≠ y} → Q) ℂ) := by
  ext ⟨⟨⟨a, b⟩, r⟩, u⟩ ⟨⟨⟨a', b'⟩, r'⟩, u'⟩
  rw [submatrix_apply, show (pairSplit hxy).symm (((a, b), r), u) =
    (((pairSplit hxy).symm (((a, b), r), u)).1, r) from rfl,
    show (pairSplit hxy).symm (((a', b'), r'), u') =
    (((pairSplit hxy).symm (((a', b'), r'), u')).1, r') from rfl, multiProj_apply]
  simp only [pairSplit_agree_x_iff]
  simp only [pairSplit_symm_apply_fst, ↓reduceDIte, kroneckerMap_apply, projA, of_apply,
    Matrix.one_apply]
  split_ifs <;> simp_all

theorem multiProj_submatrix_pairSplit_y {x y : J} (hxy : x ≠ y) :
    (multiProj Q y).submatrix (pairSplit hxy).symm (pairSplit hxy).symm =
      projB Q ⊗ₖ (1 : Matrix ({z // z ≠ x ∧ z ≠ y} → Q) ({z // z ≠ x ∧ z ≠ y} → Q) ℂ) := by
  ext ⟨⟨⟨a, b⟩, r⟩, u⟩ ⟨⟨⟨a', b'⟩, r'⟩, u'⟩
  rw [submatrix_apply, show (pairSplit hxy).symm (((a, b), r), u) =
    (((pairSplit hxy).symm (((a, b), r), u)).1, r) from rfl,
    show (pairSplit hxy).symm (((a', b'), r'), u') =
    (((pairSplit hxy).symm (((a', b'), r'), u')).1, r') from rfl, multiProj_apply]
  simp only [pairSplit_agree_y_iff]
  simp only [pairSplit_symm_apply_fst, ↓reduceDIte, Ne.symm hxy, kroneckerMap_apply, projB,
    of_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Relabelling both indices does not change the operator norm. -/
theorem opNorm_submatrix_equiv {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix n n ℂ) (e : m ≃ n) : opNorm (M.submatrix e e) = opNorm M := by
  have hP : IsIsometry ((1 : Matrix n n ℂ).submatrix e id) :=
    isIsometry_one.submatrix_equiv e (Equiv.refl n)
  have h : M.submatrix e e =
      (1 : Matrix n n ℂ).submatrix e id * M * ((1 : Matrix n n ℂ).submatrix e id)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h, MoE.opNorm_isometry_conj hP hP]

/-- **`‖Π_x Π_y‖ ≤ 1/d` for different parties.** -/
theorem opNorm_multiProj_mul_le [Nonempty Q] {x y : J} (hxy : x ≠ y) :
    opNorm (multiProj Q x * multiProj Q y) ≤ (Fintype.card Q : ℝ)⁻¹ := by
  have h : multiProj Q x * multiProj Q y =
      ((projA Q * projB Q) ⊗ₖ
        (1 : Matrix ({z // z ≠ x ∧ z ≠ y} → Q) ({z // z ≠ x ∧ z ≠ y} → Q) ℂ)).submatrix
          (pairSplit hxy) (pairSplit hxy) := by
    rw [← Matrix.mul_one (1 : Matrix ({z // z ≠ x ∧ z ≠ y} → Q) _ ℂ), mul_kronecker_mul,
      ← multiProj_submatrix_pairSplit_x hxy, ← multiProj_submatrix_pairSplit_y hxy,
      submatrix_mul_equiv, submatrix_submatrix]
    simp
  rw [h, opNorm_submatrix_equiv]
  exact (opNorm_kronecker_one_le _).trans opNorm_projA_mul_projB_le

end Split

/-! ### The operator norm for `k` parties -/

section Latin

variable {k : ℕ} [NeZero k]

/-- **`‖Σ_x Φ⁺_{P_x R} ⊗ 1‖ ≤ 1 + (k - 1)/d`**, by Tomamichel's lemma with the cyclic shifts
`x ↦ x + j` of `Fin k`. -/
theorem opNorm_sum_multiProj_le [Nonempty Q] :
    opNorm (∑ x : Fin k, multiProj Q x) ≤ 1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹ := by
  have hsq : ∀ x : Fin k, msqrt (multiProj Q x) = multiProj Q x := fun x =>
    msqrt_eq_self_of_idempotent (isEffect_multiProj x).1 (multiProj_mul_self x)
  let π : Fin k → Equiv.Perm (Fin k) := fun j => Equiv.addRight j
  have hπ : ∀ i, Function.Injective fun j => π j i := fun i j j' h =>
    add_left_cancel (show i + j = i + j' from h)
  let c : Fin k → ℝ := fun j =>
    (Fintype.card Q : ℝ)⁻¹ + if j = 0 then 1 - (Fintype.card Q : ℝ)⁻¹ else 0
  have hc : ∀ j i, opNorm (msqrt (multiProj Q i) * msqrt (multiProj Q (π j i))) ≤ c j := by
    intro j i
    rw [hsq, hsq]
    by_cases hj : j = 0
    · subst hj
      simpa [π, c, multiProj_mul_self] using (isEffect_multiProj i).opNorm_le_one
    · have hne : i ≠ i + j := fun h => hj (by simpa using (add_eq_left.mp h.symm))
      simpa [π, c, hj] using opNorm_multiProj_mul_le hne
  refine (MoE.opNorm_sum_le_of_latin (fun x : Fin k => multiProj Q x)
    (fun x => (isEffect_multiProj x).1) π hπ c hc).trans (le_of_eq ?_)
  simp only [c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end Latin

/-! ### The `k`-party game -/

section Game

variable {k : ℕ} {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq Q] in
theorem prod_eq_mul_prod_ne {J : Type} [Fintype J] [DecidableEq J] (f : J → ℂ) (x : J) :
    ∏ j, f j = f x * ∏ j : {j // j ≠ x}, f j := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x)]
  congr 1
  exact Finset.prod_subtype _ (fun j => by simp) f

omit [Fintype Q] [DecidableEq Q] in
theorem trace_submatrix_equiv' {m n : Type} [Fintype m] [Fintype n] (M : Matrix n n ℂ)
    (e : m ≃ n) : trace (M.submatrix e e) = trace M :=
  Fintype.sum_equiv e _ _ fun _ => rfl

omit [Fintype Q] [DecidableEq Q] in
theorem trace_piKronMat {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι]
    (Y : J → Matrix ι ι ℂ) : trace (piKronMat Y) = ∏ j, trace (Y j) := by
  simp only [trace, diag, piKronMat_apply]
  exact (Fintype.prod_sum fun j a => Y j a a).symm

/-- **Trace formula**: `Tr[Π_x (⊗_j Y_j ⊗ Z)] = (∏_{j ≠ x} Tr Y_j) Tr[Φ⁺ (Y_x ⊗ Z)]`. -/
theorem trace_multiProj_mul_kronecker {J : Type} [Fintype J] [DecidableEq J] (x : J)
    (Y : J → Matrix Q Q ℂ) (Z : Matrix Q Q ℂ) :
    trace (multiProj Q x * (piKronMat Y ⊗ₖ Z)) =
      (∏ j : {j // j ≠ x}, trace (Y j)) * trace (phiProj Q * (Y x ⊗ₖ Z)) := by
  have hM : (piKronMat Y ⊗ₖ Z).submatrix (splitAt Q x).symm (splitAt Q x).symm =
      (Y x ⊗ₖ Z) ⊗ₖ piKronMat (fun j : {j // j ≠ x} => Y j) := by
    ext ⟨⟨s, r⟩, u⟩ ⟨⟨t, r'⟩, u'⟩
    simp only [submatrix_apply, kroneckerMap_apply, piKronMat_apply]
    rw [prod_eq_mul_prod_ne _ x]
    simp [splitAt, Equiv.funSplitAt_symm_apply, fun j : {j // j ≠ x} => j.2]
    ring
  rw [← trace_submatrix_equiv' _ (splitAt Q x).symm, ← submatrix_mul_equiv _ _ _ (splitAt Q x).symm,
    multiProj, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, hM,
    ← mul_kronecker_mul, Matrix.one_mul, trace_kronecker, trace_piKronMat, mul_comm]

/-- Success on target `x` when party `i` applies `𝓔 i : A → R`, to a state on
`(Fin k → A) × R`. -/
noncomputable def multiSuccess (ρ : Matrix ((Fin k → A) × Q) ((Fin k → A) × Q) ℂ)
    (𝓔 : Fin k → Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ) (x : Fin k) : ℝ :=
  effectScore (multiProj Q x) (kronMap (piKron 𝓔) LinearMap.id ρ)

/-- **Target `x`'s success depends only on party `x`'s channel** (all channels trace
preserving). -/
theorem multiSuccess_congr (ρ : Matrix ((Fin k → A) × Q) ((Fin k → A) × Q) ℂ)
    {𝓔 𝓕 : Fin k → Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ} (x : Fin k)
    (h𝓔 : ∀ i X, trace (𝓔 i X) = trace X) (h𝓕 : ∀ i X, trace (𝓕 i X) = trace X)
    (hx : 𝓔 x = 𝓕 x) : multiSuccess ρ 𝓔 x = multiSuccess ρ 𝓕 x := by
  let L : (Fin k → Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ) →
      Matrix ((Fin k → A) × Q) ((Fin k → A) × Q) ℂ →ₗ[ℂ] ℂ := fun 𝓖 =>
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (multiProj Q x)) ∘ₗ
      kronMap (piKron 𝓖) LinearMap.id
  have key : ∀ (Z : Matrix Q Q ℂ) (Xs : Fin k → Matrix A A ℂ),
      L 𝓔 (piKronMat Xs ⊗ₖ Z) = L 𝓕 (piKronMat Xs ⊗ₖ Z) := fun Z Xs => by
    simp only [L, LinearMap.comp_apply, kronMap_kronecker, piKron_piKronMat, LinearMap.id_apply,
      LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, trace_multiProj_mul_kronecker, h𝓔,
      h𝓕, hx]
  have hL : L 𝓔 = L 𝓕 := linearMap_ext_kronecker fun X Z => by
    have h := linearMap_ext_piKronMat (L₁ := L 𝓔 ∘ₗ appendMap Z) (L₂ := L 𝓕 ∘ₗ appendMap Z)
      fun Xs => key Z Xs
    exact LinearMap.congr_fun h X
  simp only [multiSuccess, effectScore]
  exact congrArg Complex.re (LinearMap.congr_fun hL ρ)

/-- **The `k`-party cloning bound for every state and all recovery channels**: with party
`i` applying `𝓔 x i` on target `x`, `Σ_x success_x ≤ 1 + (k - 1)/d`. -/
theorem sum_multiSuccess_le [Nonempty Q] [NeZero k]
    {ρ : Matrix ((Fin k → A) × Q) ((Fin k → A) × Q) ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1)
    {𝓔 : Fin k → Fin k → Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ} (h𝓔 : ∀ x i, IsChannel (𝓔 x i)) :
    ∑ x, multiSuccess ρ (𝓔 x) x ≤ 1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹ := by
  have hdiag : ∀ x, multiSuccess ρ (𝓔 x) x = multiSuccess ρ (fun i => 𝓔 i i) x := fun x =>
    multiSuccess_congr ρ x (fun i => (h𝓔 x i).trace_eq) (fun i => (h𝓔 i i).trace_eq) rfl
  have hΦ : IsChannel (kronMap (piKron fun i => 𝓔 i i)
      (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ)) :=
    (IsChannel.piKron fun i => h𝓔 i i).kronMap isChannel_id
  set ω := kronMap (piKron fun i => 𝓔 i i) (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ) ρ
  have hω : ω.PosSemidef := hΦ.posSemidef hρ
  have hω1 : trace ω = 1 := by rw [hΦ.trace_eq, hρ1]
  have h := MoE.re_trace_mul_le_opNorm (∑ x : Fin k, multiProj Q x) hω hω1
  rw [Finset.sum_mul, trace_sum, Complex.re_sum] at h
  simp only [hdiag]
  exact h.trans opNorm_sum_multiProj_le

end Game

/-! ### The optimal state of `eq:optimal_strategy` -/

section Optimal

variable {k : ℕ}

omit [Fintype Q] [DecidableEq Q] in
theorem splitAt_symm_apply {J : Type} [DecidableEq J] (x : J) (s r : Q)
    (u : {z // z ≠ x} → Q) :
    (splitAt Q x).symm ((s, r), u) = ((Equiv.funSplitAt x Q).symm (s, u), r) := rfl

theorem phiProj_kron_one_mulVec {U : Type} [Fintype U] [DecidableEq U]
    (f : (Q × Q) × U → ℂ) (s r : Q) (u : U) :
    ((phiProj Q ⊗ₖ (1 : Matrix U U ℂ)) *ᵥ f) ((s, r), u) =
      if s = r then (Fintype.card Q : ℂ)⁻¹ * ∑ t, f ((t, t), u) else 0 := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, phiProj, of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_and, ite_mul, mul_ite, zero_mul, mul_zero, mul_one]
  simp [Finset.sum_ite_eq, Finset.mul_sum]

/-- `|Φ⁺⟩_{R P_x} ⊗ |q₀ … q₀⟩_{others}`, unnormalized (`√d` times). -/
def multiVec (q₀ : Q) (x : Fin k) : (Fin k → Q) × Q → ℂ := fun p =>
  if p.1 x = p.2 ∧ ∀ z, z ≠ x → p.1 z = q₀ then 1 else 0

/-- **`Π_y |u_x⟩ = |u_y⟩` for `x = y` and `d⁻¹ |u_y⟩` otherwise.** -/
theorem multiProj_mulVec_multiVec [Nonempty Q] (q₀ : Q) (x y : Fin k) :
    multiProj Q y *ᵥ multiVec q₀ x =
      (if x = y then 1 else (Fintype.card Q : ℂ)⁻¹) • multiVec q₀ y := by
  have hd : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext ⟨v, r⟩
  rw [multiProj, submatrix_mulVec_equiv, Function.comp_apply, splitAt_apply,
    phiProj_kron_one_mulVec]
  simp only [Function.comp_apply, splitAt_symm_apply, multiVec, Equiv.funSplitAt_symm_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    have hA : ∀ t : Q, ((∀ z, z ≠ x → (if h : z = x then t else v z) = q₀) ↔
        ∀ z, z ≠ x → v z = q₀) := fun t => by
      constructor
      · intro h z hz
        simpa [hz] using h z hz
      · intro h z hz
        simpa [hz] using h z hz
    simp only [↓reduceDIte, true_and, hA, ↓reduceIte, one_mul]
    by_cases hr : v x = r
    · by_cases hq : ∀ z, z ≠ x → v z = q₀
      · simp [hr, hd]
      · simp [hr, hq]
    · simp [hr]
  · have hB : ∀ t : Q, (((if h : x = y then t else v x) = t ∧
        ∀ z, z ≠ x → (if h : z = y then t else v z) = q₀) ↔
          (t = v x ∧ ∀ z, z ≠ y → v z = q₀)) := fun t => by
      simp only [hxy, ↓reduceDIte]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1.symm, fun z hz => ?_⟩
        by_cases hzx : z = x
        · subst hzx
          have := h2 y (Ne.symm hxy)
          simp only [↓reduceDIte] at this
          rw [h1, this]
        · simpa [hz] using h2 z hzx
      · rintro ⟨h1, h2⟩
        refine ⟨h1.symm, fun z hz => ?_⟩
        by_cases hzy : z = y
        · subst hzy
          simp only [↓reduceDIte]
          rw [h1]
          exact h2 x hxy
        · simpa [hzy] using h2 z hzy
    rw [Finset.sum_congr rfl fun t _ => if_congr (hB t) rfl rfl]
    simp only [hxy, ↓reduceIte, ite_and, Finset.sum_ite_eq', Finset.mem_univ]
    by_cases hr : v y = r
    · by_cases hq : ∀ z, z ≠ y → v z = q₀
      · simp [hr]
      · simp [hr, hq]
    · simp [hr]

theorem dotProduct_multiVec_self (q₀ : Q) (y : Fin k) :
    star (multiVec q₀ y) ⬝ᵥ multiVec q₀ y = Fintype.card Q := by
  have h : ∀ p, star (multiVec q₀ y p) * multiVec q₀ y p = multiVec q₀ y p := fun p => by
    simp only [multiVec]
    split_ifs <;> simp
  simp only [dotProduct, Pi.star_apply, h]
  rw [← Fintype.sum_equiv (splitAt Q y).symm _ _ fun _ => rfl]
  simp only [splitAt_symm_apply, multiVec, Equiv.funSplitAt_symm_apply, ↓reduceDIte,
    Fintype.sum_prod_type]
  have hq : ∀ (s : Q) (u : {z // z ≠ y} → Q),
      (∀ z, z ≠ y → (if h : z = y then s else u ⟨z, h⟩) = q₀) ↔ u = fun _ => q₀ := by
    intro s u
    constructor
    · intro h
      funext z
      simpa [z.2] using h z z.2
    · rintro rfl z hz
      simp [hz]
  simp only [hq, ite_and]
  simp [Finset.sum_ite_eq]

omit [DecidableEq Q] in
theorem sum_ite_eq_one_inv [NeZero k] (y : Fin k) :
    ∑ x : Fin k, (if x = y then (1 : ℂ) else (Fintype.card Q : ℂ)⁻¹) =
      1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹ := by
  have h : ∀ x : Fin k, (if x = y then (1 : ℂ) else (Fintype.card Q : ℂ)⁻¹) =
      (Fintype.card Q : ℂ)⁻¹ + if x = y then 1 - (Fintype.card Q : ℂ)⁻¹ else 0 := fun x => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The unnormalized optimal vector `Σ_x |Φ⁺⟩_{R P_x} |q₀ … q₀⟩`. -/
def multiSumVec (q₀ : Q) : (Fin k → Q) × Q → ℂ :=
  ∑ x, multiVec q₀ x

theorem multiProj_mulVec_multiSumVec [Nonempty Q] [NeZero k] (q₀ : Q) (y : Fin k) :
    multiProj Q y *ᵥ multiSumVec q₀ =
      (1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹) • multiVec q₀ y := by
  rw [multiSumVec, Matrix.mulVec_sum]
  simp only [multiProj_mulVec_multiVec, ← Finset.sum_smul, sum_ite_eq_one_inv]

theorem dotProduct_multiVec [Nonempty Q] (q₀ : Q) (x y : Fin k) :
    star (multiVec q₀ x) ⬝ᵥ multiVec q₀ y =
      (if x = y then 1 else (Fintype.card Q : ℂ)⁻¹) * Fintype.card Q := by
  have h1 : multiVec q₀ y = multiProj Q y *ᵥ multiVec q₀ y := by
    rw [multiProj_mulVec_multiVec]
    simp
  have h2 : star (multiVec q₀ x) ᵥ* multiProj Q y = star (multiProj Q y *ᵥ multiVec q₀ x) := by
    rw [Matrix.star_mulVec, (multiProj_isHermitian y).eq]
  rw [h1, Matrix.dotProduct_mulVec, h2, multiProj_mulVec_multiVec, star_smul,
    smul_dotProduct, dotProduct_multiVec_self, smul_eq_mul]
  congr 1
  split_ifs <;> simp

theorem dotProduct_multiSumVec_multiVec [Nonempty Q] [NeZero k] (q₀ : Q) (y : Fin k) :
    star (multiSumVec q₀) ⬝ᵥ multiVec q₀ y =
      (1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹) * Fintype.card Q := by
  rw [multiSumVec, star_sum, sum_dotProduct]
  simp only [dotProduct_multiVec, ← Finset.sum_mul, sum_ite_eq_one_inv]

end Optimal

/-! ### The `k`-party game value -/

section Value

/-- **A strategy for the `k`-party cloning game** (`def:kpartyQCG`): a state on
`(Fin k → A) × R` (all laboratories of the same finite dimension) and, for each target `x`, a
recovery channel `A → R` for every party. -/
structure MultiStrategy (k : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] where
  /-- The laboratory of each party. -/
  A : Type
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  /-- The state shared with the referee. -/
  state : Matrix ((Fin k → A) × Q) ((Fin k → A) × Q) ℂ
  posSemidef : state.PosSemidef
  trace_eq : trace state = 1
  /-- `recovery x i`: the recovery channel of party `i` on target `x`. -/
  recovery : Fin k → Fin k → Matrix A A ℂ →ₗ[ℂ] Matrix Q Q ℂ
  isChannel_recovery : ∀ x i, IsChannel (recovery x i)

attribute [instance] MultiStrategy.fintypeA MultiStrategy.decEqA

variable {k : ℕ}

/-- The winning probability `ω(QCG_k, S)` with a uniform target. -/
noncomputable def MultiStrategy.value (S : MultiStrategy k Q) : ℝ :=
  (∑ x, multiSuccess S.state (S.recovery x) x) / k

/-- **Upper bound** (`thm:w_k_parties_EPR`): `ω(QCG_k, S) ≤ (1 + (k - 1)/d)/k`. -/
theorem MultiStrategy.value_le [Nonempty Q] [NeZero k] (S : MultiStrategy k Q) :
    S.value ≤ (1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹) / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  exact div_le_div_of_nonneg_right
    (sum_multiSuccess_le S.posSemidef S.trace_eq S.isChannel_recovery) hk.le

omit [Fintype Q] [DecidableEq Q] in
theorem piKron_id {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι] :
    piKron (fun _ : J => (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) = LinearMap.id :=
  linearMap_ext_piKronMat fun X => by simp [piKron_piKronMat]

/-- The normalization `⟨S|S⟩ = k (1 + (k - 1)/d) d` of `multiSumVec`. -/
noncomputable def multiNorm (k : ℕ) (Q : Type) [Fintype Q] : ℝ :=
  k * (1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹) * Fintype.card Q

omit [DecidableEq Q] in
theorem multiNorm_pos [Nonempty Q] [NeZero k] : 0 < multiNorm k Q := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hd : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  unfold multiNorm
  have : 0 ≤ ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹ :=
    mul_nonneg (by linarith) (inv_nonneg.mpr hd.le)
  positivity

/-- **The optimal state of `eq:optimal_strategy`**:
`|Σ_x Φ⁺_{R P_x} ⊗ |q₀ … q₀⟩⟩⟨…| / k(1 + (k - 1)/d)d`. -/
noncomputable def multiOptState (q₀ : Q) : Matrix ((Fin k → Q) × Q) ((Fin k → Q) × Q) ℂ :=
  (((multiNorm k Q)⁻¹ : ℝ) : ℂ) • pureState (multiSumVec q₀)

theorem trace_mul_multiOptState [Nonempty Q] [NeZero k] (q₀ : Q) (y : Fin k) :
    trace (multiProj Q y * multiOptState q₀) =
      (((multiNorm k Q)⁻¹ : ℝ) : ℂ) * ((1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹) *
        ((1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹) * Fintype.card Q)) := by
  rw [multiOptState, Matrix.mul_smul, trace_smul, trace_mul_pureState',
    multiProj_mulVec_multiSumVec, dotProduct_smul, dotProduct_multiSumVec_multiVec, smul_eq_mul,
    smul_eq_mul]

theorem trace_multiOptState [Nonempty Q] [NeZero k] (q₀ : Q) :
    trace (multiOptState (k := k) q₀) = 1 := by
  have h : trace (pureState (multiSumVec (k := k) q₀)) = (multiNorm k Q : ℂ) := by
    rw [← Matrix.one_mul (pureState _), trace_mul_pureState', Matrix.one_mulVec]
    calc star (multiSumVec (k := k) q₀) ⬝ᵥ multiSumVec q₀ =
        star (multiSumVec (k := k) q₀) ⬝ᵥ ∑ y, multiVec q₀ y := rfl
      _ = _ := by
        rw [dotProduct_sum]
        simp only [dotProduct_multiSumVec_multiVec, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, multiNorm]
        push_cast
        ring
  rw [multiOptState, trace_smul, h, smul_eq_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ multiNorm_pos.ne', Complex.ofReal_one]

/-- The free-referee optimal `k`-party strategy (`eq:optimal_strategy`), with no recovery. -/
noncomputable def multiOptStrategy [Nonempty Q] [NeZero k] (q₀ : Q) : MultiStrategy k Q where
  A := Q
  state := multiOptState q₀
  posSemidef := (show (pureState (multiSumVec (k := k) q₀)).PosSemidef from
    posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr multiNorm_pos.le))
  trace_eq := trace_multiOptState q₀
  recovery _ _ := LinearMap.id
  isChannel_recovery _ _ := isChannel_id

theorem multiOptStrategy_value_eq [Nonempty Q] [NeZero k] (q₀ : Q) :
    (multiOptStrategy (k := k) q₀).value =
      (∑ x, multiSuccess (multiOptState (k := k) q₀) (fun _ => LinearMap.id) x) / k :=
  rfl

theorem multiOptStrategy_value [Nonempty Q] [NeZero k] (q₀ : Q) :
    (multiOptStrategy (k := k) q₀).value =
      (1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹) / k := by
  have hN := multiNorm_pos (k := k) (Q := Q)
  have hd : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : 0 < 1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹ := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
    have : 0 ≤ ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹ :=
      mul_nonneg (by linarith) (inv_nonneg.mpr hd.le)
    linarith
  rw [multiOptStrategy_value_eq]
  simp only [multiSuccess, effectScore, piKron_id, kronMap_id, LinearMap.id_apply,
    trace_mul_multiOptState]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : (((multiNorm k Q)⁻¹ : ℝ) : ℂ) * ((1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹) *
      ((1 + ((k : ℂ) - 1) * (Fintype.card Q : ℂ)⁻¹) * Fintype.card Q)) =
      (((multiNorm k Q)⁻¹ * ((1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹) *
        ((1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹) * Fintype.card Q)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_re, multiNorm]
  field_simp

/-- **`thm:w_k_parties_EPR`**: `ω*(QCG_k) = (1 + (k - 1)/d)/k`, attained by
`eq:optimal_strategy`; for a qubit referee this is `1/2 + 1/(2k)`. -/
theorem isGreatest_multiValue [Nonempty Q] [NeZero k] :
    IsGreatest (Set.range (MultiStrategy.value (k := k) (Q := Q)))
      ((1 + ((k : ℝ) - 1) * (Fintype.card Q : ℝ)⁻¹) / k) := by
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  exact ⟨⟨multiOptStrategy q₀, multiOptStrategy_value q₀⟩, by
    rintro _ ⟨S, rfl⟩
    exact S.value_le⟩

end Value

end NLQC.Core.CloningGame
