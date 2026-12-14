module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import NLQC.Core.Games.BroadcastUncertainty

@[expose] public section

/-!
# Separable outputs of broadcasting isometries
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Purifications of the same operator -/

section Purification

variable {P E K : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E] [Fintype K]

/-- **Two factorizations of one positive operator** `W W† = V V†` are related by an isometry
on the environment, after enlarging it: `G : E → K ⊕ E` with `W Gᵀ = [V | 0]`. -/
theorem exists_env_isometry {W : Matrix P E ℂ} {V : Matrix P K ℂ} (h : W * Wᴴ = V * Vᴴ) :
    ∃ G : Matrix (K ⊕ E) E ℂ, IsIsometry G ∧
      ∀ p f, ∑ e, G f e * W p e = Sum.elim (fun k => V p k) (fun _ => 0) f := by
  set σ := V * Vᴴ
  have hσ : σ.PosSemidef := posSemidef_self_mul_conjTranspose V
  have hSH : (pinv σ)ᴴ = pinv σ := (pinv_isHermitian (σ := σ)).eq
  set R := Vᴴ * pinv σ * W
  have hVR : V * R = W := by
    simp only [R, ← Matrix.mul_assoc]
    rw [mul_pinv hσ, supp_mul_eq_of_mul_conjTranspose h]
  set Q := Vᴴ * pinv σ * V
  have hRR : R * Rᴴ = Q := by
    simp only [R, Q, conjTranspose_mul, conjTranspose_conjTranspose, hSH, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W, h, ← Matrix.mul_assoc (pinv σ), ← Matrix.mul_assoc (pinv σ * σ),
      pinv_mul_mul_pinv hσ]
  have hQR : Q * R = R := by
    calc Q * R = Vᴴ * (pinv σ * σ * pinv σ) * W := by simp only [Q, R, σ, Matrix.mul_assoc]
      _ = R := by rw [pinv_mul_mul_pinv hσ]
  have hVQ : V * Q = V := by
    simp only [Q, ← Matrix.mul_assoc]
    rw [mul_pinv hσ, supp_mul_eq_of_mul_conjTranspose rfl]
  have hWRh : W * Rᴴ = V := by rw [← hVR, Matrix.mul_assoc, hRR, hVQ]
  have hidem : Rᴴ * R * (Rᴴ * R) = Rᴴ * R := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR, hQR]
  set T : Matrix E (K ⊕ E) ℂ :=
    of fun e f => Sum.elim (fun k => (Rᴴ) e k) (fun e' => ((1 : Matrix E E ℂ) - Rᴴ * R) e e') f
  have hTT : T * Tᴴ = 1 := by
    have hsplit : T * Tᴴ = Rᴴ * (Rᴴ)ᴴ + (1 - Rᴴ * R) * (1 - Rᴴ * R)ᴴ := by
      ext e e'
      simp only [T, Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply, of_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.add_apply]
    have hH : (1 - Rᴴ * R)ᴴ = 1 - Rᴴ * R := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hsplit, conjTranspose_conjTranspose, hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hidem]
    abel
  refine ⟨Tᵀ, ?_, ?_⟩
  · unfold IsIsometry
    have : (Tᵀ)ᴴ * Tᵀ = (T * Tᴴ).map star := by
      ext e e'
      simp [Matrix.mul_apply, conjTranspose_apply]
    rw [this, hTT]
    ext e e'
    simp [Matrix.one_apply]
  · intro p f
    have hWT : ∀ f, ∑ e, Tᵀ f e * W p e = (W * T) p f := fun f => by
      simp [Matrix.mul_apply, mul_comm]
    rw [hWT]
    rcases f with k | e'
    · have : W * T = of fun p f => Sum.elim (fun k => (W * Rᴴ) p k)
          (fun e' => (W * ((1 : Matrix E E ℂ) - Rᴴ * R)) p e') f := by
        ext q g; rcases g with k | e'' <;> simp [T, Matrix.mul_apply]
      rw [this, hWRh]; rfl
    · have h0 : W * (1 - Rᴴ * R) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hWRh, hVR, sub_self]
      have : (W * T) p (Sum.inr e') = (W * ((1 : Matrix E E ℂ) - Rᴴ * R)) p e' := by
        simp [T, Matrix.mul_apply]
      rw [this, h0]; rfl

end Purification

/-! ### Changing the environment of a dilation -/

section Environment

variable {ι P E E' : Type} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [Fintype E]
  [DecidableEq E] [Fintype E'] [DecidableEq E']

/-- Partial traces over the environment are unchanged by an isometry on it. -/
theorem ptraceB_conj_isometry (Y : Matrix (P × E) (P × E) ℂ) {G : Matrix E' E ℂ}
    (hG : IsIsometry G) :
    ptraceB P E' (((1 : Matrix P P ℂ) ⊗ₖ G) * Y * ((1 : Matrix P P ℂ) ⊗ₖ G)ᴴ) =
      ptraceB P E Y := by
  have key : ∀ X : Matrix P P ℂ, trace (X * ptraceB P E' (((1 : Matrix P P ℂ) ⊗ₖ G) * Y *
      ((1 : Matrix P P ℂ) ⊗ₖ G)ᴴ)) = trace (X * ptraceB P E Y) := by
    intro X
    rw [trace_mul_ptraceB, trace_mul_ptraceB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul, Matrix.mul_one,
      show Gᴴ * G = 1 from hG, Matrix.one_mul]
  ext i j
  have := key (single j i 1)
  rwa [trace_single_mul, trace_single_mul, one_smul, one_smul] at this

omit [DecidableEq ι] in
theorem channelOf_envIso (F : Matrix (P × E) ι ℂ) {G : Matrix E' E ℂ} (hG : IsIsometry G)
    (ρ : Matrix ι ι ℂ) :
    channelOf (((1 : Matrix P P ℂ) ⊗ₖ G) * F) ρ = channelOf F ρ := by
  rw [channelOf_apply, channelOf_apply, conjTranspose_mul, ← ptraceB_conj_isometry _ hG]
  simp only [Matrix.mul_assoc]

end Environment

/-! ### Branches of an output vector -/

section Kernel

variable {n E I : Type} [Fintype n] [DecidableEq n] [Fintype E] [Fintype I]

/-- The environment branch `e` of an output vector. -/
def br (u : n × E → ℂ) (e : E) : n → ℂ := fun p => u (p, e)

omit [Fintype n] [DecidableEq n] [Fintype E] in
@[simp] theorem br_add (u v : n × E → ℂ) (e : E) : br (u + v) e = br u e + br v e := rfl

omit [Fintype n] [DecidableEq n] [Fintype E] in
@[simp] theorem br_sub (u v : n × E → ℂ) (e : E) : br (u - v) e = br u e - br v e := rfl

omit [Fintype n] [DecidableEq n] [Fintype E] in
@[simp] theorem br_smul (c : ℂ) (u : n × E → ℂ) (e : E) : br (c • u) e = c • br u e := rfl

omit [DecidableEq n] [Fintype I] in
theorem sum_br_dot (u : n × E → ℂ) : ∑ e, star (br u e) ⬝ᵥ br u e = star u ⬝ᵥ u := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [DecidableEq n] [Fintype I] in
/-- A vanishing sum of positive quadratic forms kills every branch. -/
theorem branches_kernel {M : Matrix n n ℂ} (hM : M.PosSemidef) {b : E → n → ℂ}
    (h : ∑ e, star (b e) ⬝ᵥ (M *ᵥ b e) = 0) : ∀ e, M *ᵥ b e = 0 := by
  intro e
  have hnn : ∀ e ∈ Finset.univ, 0 ≤ star (b e) ⬝ᵥ (M *ᵥ b e) :=
    fun e _ => hM.dotProduct_mulVec_nonneg (b e)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h e (Finset.mem_univ e)
  exact hM.dotProduct_mulVec_zero_iff.mp this

/-- **A certain outcome kills the other effects on every branch.** If the effects `N_j` sum
to the identity, the branches `b_e` have total norm one, and outcome `i` has probability one,
then every other effect annihilates every branch. -/
theorem kernel_of_re_eq_one [DecidableEq I] {N : I → Matrix n n ℂ} (hN : ∀ j, (N j).PosSemidef)
    (hsum : ∑ j, N j = 1) {b : E → n → ℂ} (hb : ∑ e, star (b e) ⬝ᵥ b e = 1) {i : I}
    (h : (∑ e, star (b e) ⬝ᵥ (N i *ᵥ b e)).re = 1) : ∀ j, j ≠ i → ∀ e, N j *ᵥ b e = 0 := by
  intro j hj
  set S : I → ℂ := fun j => ∑ e, star (b e) ⬝ᵥ (N j *ᵥ b e) with hSdef
  have hS0 : ∀ j, 0 ≤ S j := fun j =>
    Finset.sum_nonneg fun e _ => (hN j).dotProduct_mulVec_nonneg (b e)
  have htot : ∑ j, S j = 1 := by
    rw [hSdef, Finset.sum_comm, ← hb]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← dotProduct_sum, ← sum_mulVec, hsum, one_mulVec]
  have hre : ∑ j, (S j).re = 1 := by rw [← Complex.re_sum, htot, Complex.one_re]
  have hrest : ∑ j ∈ Finset.univ.erase i, (S j).re = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun j => (S j).re) (Finset.mem_univ i)
    have hi : (S i).re = 1 := h
    linarith
  have hnn : ∀ j ∈ Finset.univ.erase i, 0 ≤ (S j).re :=
    fun j _ => (Complex.nonneg_iff.mp (hS0 j)).1
  have hj0 : (S j).re = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrest j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hSj : S j = 0 := Complex.ext hj0 (Complex.nonneg_iff.mp (hS0 j)).2.symm
  exact branches_kernel (hN j) hSj

end Kernel

section Branches

variable {ι A B E E' Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] [Fintype I]

/-- The same broadcasting channel with the environment mapped by an isometry. -/
def QStrategy.withEnv (S : QStrategy ι A B E Θ I) {G : Matrix E' E ℂ} (hG : IsIsometry G) :
    QStrategy ι A B E' Θ I where
  iso := ((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ G) * S.iso
  isometry := (isIsometry_one.kronecker hG).mul S.isometry
  alice := S.alice
  bob := S.bob

theorem QStrategy.withEnv_isPerfect (S : QStrategy ι A B E Θ I) {G : Matrix E' E ℂ}
    (hG : IsIsometry G) {ρ : Θ → I → Matrix ι ι ℂ} (h : S.IsPerfect ρ) :
    (S.withEnv hG).IsPerfect ρ := by
  intro θ i
  simp only [QStrategy.probA, QStrategy.probB, QStrategy.withEnv, channelOf_envIso _ hG]
  exact h θ i

omit [DecidableEq A] [DecidableEq B] in
theorem dot_kron_one_branches (M : Matrix (A × B) (A × B) ℂ) (v : (A × B) × E → ℂ) :
    star v ⬝ᵥ ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) = ∑ e, star (br v e) ⬝ᵥ (M *ᵥ br v e) := by
  have inner : ∀ ab e, ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) (ab, e) = (M *ᵥ br v e) ab := by
    intro ab e
    rw [mulVec, mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ab' _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply, br, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dotProduct]
  exact Finset.sum_congr rfl fun ab _ => by rw [inner]; rfl

omit [DecidableEq ι] [DecidableEq A] in
theorem trace_alice_branches (F : Matrix ((A × B) × E) ι ℂ) (P : Matrix A A ℂ) (ψ : ι → ℂ) :
    trace (P * ptraceB A B (channelOf F (pureState ψ))) =
      ∑ e, star (br (F *ᵥ ψ) e) ⬝ᵥ ((P ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ br (F *ᵥ ψ) e) := by
  rw [trace_mul_ptraceB_channelOf, trace_mul_pureState_eq, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, dot_kron_one_branches]

omit [DecidableEq ι] [DecidableEq B] in
theorem trace_bob_branches (F : Matrix ((A × B) × E) ι ℂ) (Q : Matrix B B ℂ) (ψ : ι → ℂ) :
    trace (Q * ptraceA A B (channelOf F (pureState ψ))) =
      ∑ e, star (br (F *ᵥ ψ) e) ⬝ᵥ (((1 : Matrix A A ℂ) ⊗ₖ Q) *ᵥ br (F *ᵥ ψ) e) := by
  rw [trace_mul_ptraceA_channelOf, trace_mul_pureState_eq, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, dot_kron_one_branches]

/-- Alice's certain outcome `i` on a pure input: her other effects kill every branch. -/
theorem alice_kernel {F : Matrix ((A × B) × E) ι ℂ} (hF : IsIsometry F) (M : FinitePOVM A I)
    [DecidableEq I] {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {i : I}
    (h : (trace (M.effect i * ptraceB A B (channelOf F (pureState ψ)))).re = 1) :
    ∀ j, j ≠ i → ∀ e, (M.effect j ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ br (F *ᵥ ψ) e = 0 := by
  refine kernel_of_re_eq_one (N := fun j => M.effect j ⊗ₖ (1 : Matrix B B ℂ))
    (fun j => (M.positive j).kronecker PosSemidef.one) ?_ ?_ ?_
  · rw [← sum_kron, M.normalized, one_kronecker_one]
  · rw [sum_br_dot, star_mulVec_dot_of_isometry hF, hψ]
  · rwa [← trace_alice_branches]

/-- Bob's certain outcome `i` on a pure input: his other effects kill every branch. -/
theorem bob_kernel {F : Matrix ((A × B) × E) ι ℂ} (hF : IsIsometry F) (M : FinitePOVM B I)
    [DecidableEq I] {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {i : I}
    (h : (trace (M.effect i * ptraceA A B (channelOf F (pureState ψ)))).re = 1) :
    ∀ j, j ≠ i → ∀ e, ((1 : Matrix A A ℂ) ⊗ₖ M.effect j) *ᵥ br (F *ᵥ ψ) e = 0 := by
  refine kernel_of_re_eq_one (N := fun j => (1 : Matrix A A ℂ) ⊗ₖ M.effect j)
    (fun j => PosSemidef.one.kronecker (M.positive j)) ?_ ?_ ?_
  · rw [← kron_sum, M.normalized, one_kronecker_one]
  · rw [sum_br_dot, star_mulVec_dot_of_isometry hF, hψ]
  · rwa [← trace_bob_branches]

omit [DecidableEq ι] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- The branches after an isometry `G` on the environment. -/
theorem br_envIso (F : Matrix ((A × B) × E) ι ℂ) (G : Matrix E' E ℂ) (ψ : ι → ℂ) (f : E') :
    br ((((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ G) * F) *ᵥ ψ) f =
      fun p => ∑ e, G f e * (F *ᵥ ψ) (p, e) := by
  classical
  funext p
  rw [br, ← mulVec_mulVec, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p (fun q _ hq => Finset.sum_eq_zero fun e _ => by simp [Ne.symm hq])
    (by simp)]
  simp

end Branches

/-! ### One branch -/

section Sign

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **One branch.** If the product vector `z = x ⊗ y` and a vector `w` satisfy the four
perfect-readout conditions of a pair `(z ± w)/√2` (Alice's effects `P`, `1 - P` and Bob's
effects `Q`, `1 - Q`, each killing the other state), then `w = ±z`. -/
theorem branch_sign {P : Matrix A A ℂ} {Q : Matrix B B ℂ} {x : A → ℂ} {y : B → ℂ}
    {w : A × B → ℂ}
    (ha : ((1 - P) ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ (prod2 x y + w) = 0)
    (hb : (P ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ (prod2 x y - w) = 0)
    (hc : ((1 : Matrix A A ℂ) ⊗ₖ (1 - Q)) *ᵥ (prod2 x y + w) = 0)
    (hd : ((1 : Matrix A A ℂ) ⊗ₖ Q) *ᵥ (prod2 x y - w) = 0) :
    w = prod2 x y ∨ w = -prod2 x y := by
  set z : A × B → ℂ := prod2 x y with hz
  set K := P ⊗ₖ (1 : Matrix B B ℂ)
  set L := (1 : Matrix A A ℂ) ⊗ₖ Q
  have hK1 : (1 - P) ⊗ₖ (1 : Matrix B B ℂ) = 1 - K := by
    rw [eq_sub_iff_add_eq, ← add_kronecker, sub_add_cancel, one_kronecker_one]
  have hL1 : (1 : Matrix A A ℂ) ⊗ₖ (1 - Q) = 1 - L := by
    rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel, one_kronecker_one]
  rw [hK1, sub_mulVec, one_mulVec, mulVec_add] at ha
  rw [mulVec_sub] at hb
  rw [hL1, sub_mulVec, one_mulVec, mulVec_add] at hc
  rw [mulVec_sub] at hd
  have hKz : K *ᵥ z = fun p => (P *ᵥ x) p.1 * y p.2 := by rw [kron_mulVec_prod2, one_mulVec]; rfl
  have hLz : L *ᵥ z = fun p => x p.1 * (Q *ᵥ y) p.2 := by rw [kron_mulVec_prod2, one_mulVec]; rfl
  -- `w = 2 K z - z = 2 L z - z` and `K w = K z`
  have hKw : K *ᵥ w = K *ᵥ z := (sub_eq_zero.mp hb).symm
  have hw1 : ∀ p, w p = 2 * ((P *ᵥ x) p.1 * y p.2) - z p := by
    intro p
    have h1 := congrFun ha p
    have h2 := congrFun hb p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2
    rw [← congrFun hKz p]
    linear_combination h1 - h2
  have hw2 : ∀ p, w p = 2 * (x p.1 * (Q *ᵥ y) p.2) - z p := by
    intro p
    have h1 := congrFun hc p
    have h2 := congrFun hd p
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h1 h2
    rw [← congrFun hLz p]
    linear_combination h1 - h2
  by_cases hy : y = 0
  · left
    funext p
    rw [hw1 p]
    simp [z, prod2, hy]
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hy
  set c := (Q *ᵥ y) b₀ / y b₀
  have hPx : P *ᵥ x = c • x := by
    funext a
    have h := (hw1 (a, b₀)).symm.trans (hw2 (a, b₀))
    have hb₀' : y b₀ ≠ 0 := hb₀
    simp only [Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_eq_mul_div, eq_div_iff hb₀']
    simp only at h
    linear_combination h / 2
  have hw : w = (2 * c - 1) • z := by
    funext p
    rw [hw1 p, hPx]
    simp only [Pi.smul_apply, smul_eq_mul, z, prod2]
    ring
  have hKz' : K *ᵥ z = c • z := by
    rw [hKz, hPx]
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, z, prod2]
    ring
  rw [hw, mulVec_smul, hKz', smul_smul] at hKw
  have hcz : ∀ p, c * (c - 1) * z p = 0 := by
    intro p
    have := congrFun hKw p
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linear_combination this / 2
  by_cases hc0 : c = 0
  · right
    rw [hw, hc0]
    funext p
    simp
  by_cases hc1 : c = 1
  · left
    rw [hw, hc1]
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · left
    have hz0 : ∀ p, z p = 0 := fun p =>
      (mul_eq_zero.mp (hcz p)).resolve_left (mul_ne_zero hc0 (sub_ne_zero.mpr hc1))
    rw [hw]
    funext p
    simp [hz0 p]

end Sign

/-! ### Separable outputs -/

section Separable

variable {ι A B E Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype I]

/-- A **separable** operator on `A ⊗ B`, in the form used by the paper (proof of
`Thm:no-sep-comm`): `Σ_k |x_k⟩⟨x_k| ⊗ |y_k⟩⟨y_k|` for finitely many, not necessarily
normalized, vectors. -/
def IsSeparable (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → A → ℂ) (y : Fin n → B → ℂ),
    ρ = ∑ k, pureState (prod2 (x k) (y k))

/-- Separability in the usual form `Σ_i P_i ⊗ Q_i` with positive semidefinite `P_i`, `Q_i`. -/
def IsSeparableOp (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Matrix A A ℂ) (Q : Fin m → Matrix B B ℂ),
    (∀ i, (P i).PosSemidef) ∧ (∀ i, (Q i).PosSemidef) ∧ ρ = ∑ i, P i ⊗ₖ Q i

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem pureState_prod (x : A → ℂ) (y : B → ℂ) :
    pureState (prod2 x y) = pureState x ⊗ₖ pureState y := by
  ext p q
  simp only [pureState_apply, kroneckerMap_apply, prod2, star_mul']
  ring

omit [DecidableEq A] [DecidableEq B] in
/-- **The two forms of separability agree** (the paper's reduction by the spectral theorem). -/
theorem isSeparable_iff_isSeparableOp (ρ : Matrix (A × B) (A × B) ℂ) :
    IsSeparable ρ ↔ IsSeparableOp ρ := by
  constructor
  · rintro ⟨n, x, y, rfl⟩
    refine ⟨n, fun k => pureState (x k), fun k => pureState (y k),
      fun _ => posSemidef_vecMulVec_self_star _, fun _ => posSemidef_vecMulVec_self_star _, ?_⟩
    simp only [pureState_prod]
  · rintro ⟨m, P, Q, hP, hQ, rfl⟩
    choose a u hu using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hP i)
    choose b w hw using fun i => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hQ i)
    let T := Σ i : Fin m, Fin (a i) × Fin (b i)
    let e := Fintype.equivFin T
    refine ⟨Fintype.card T, fun k => u (e.symm k).1 (e.symm k).2.1,
      fun k => w (e.symm k).1 (e.symm k).2.2, ?_⟩
    rw [Equiv.sum_comp e.symm (fun t : T =>
      pureState (prod2 (u t.1 t.2.1) (w t.1 t.2.2))), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i, hw i, sum_kron, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [kron_sum]
    exact Finset.sum_congr rfl fun l _ => (pureState_prod _ _).symm

omit [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq E] in
theorem channelOf_pureState_eq_mul (F : Matrix ((A × B) × E) ι ℂ) (ψ : ι → ℂ) :
    channelOf F (pureState ψ) =
      (of fun p e => (F *ᵥ ψ) (p, e)) * (of fun p e => (F *ᵥ ψ) (p, e))ᴴ := by
  rw [channelOf_pureState]
  ext p q
  simp [Matrix.mul_apply, pureState_apply]

/-- **Product branches.** If a broadcasting isometry sends `ψ` to a separable state, then after
an isometry on (an enlarged) environment, every environment branch of the output of `ψ` is a
product vector `x_f ⊗ y_f` (the purification `Σ_k |x_k⟩|y_k⟩|k⟩` of the proof). -/
theorem exists_product_branches (S : QStrategy ι A B E Θ I) {ψ : ι → ℂ}
    (h : IsSeparable (channelOf S.iso (pureState ψ))) :
    ∃ (n : ℕ) (G : Matrix (Fin n ⊕ E) E ℂ) (hG : IsIsometry G) (x : Fin n ⊕ E → A → ℂ)
      (y : Fin n ⊕ E → B → ℂ),
        ∀ f, br ((S.withEnv hG).iso *ᵥ ψ) f = prod2 (x f) (y f) := by
  obtain ⟨n, x, y, hsep⟩ := h
  set W : Matrix (A × B) E ℂ := of fun p e => (S.iso *ᵥ ψ) (p, e)
  set V : Matrix (A × B) (Fin n) ℂ := of fun p k => x k p.1 * y k p.2
  have hWV : W * Wᴴ = V * Vᴴ := by
    rw [← channelOf_pureState_eq_mul, hsep]
    ext p q
    simp [V, prod2, Matrix.mul_apply, Matrix.sum_apply, pureState_apply]
  obtain ⟨G, hG, hGW⟩ := exists_env_isometry hWV
  refine ⟨n, G, hG, Sum.elim x fun _ _ => 0, Sum.elim y fun _ _ => 0, fun f => ?_⟩
  show br ((((1 : Matrix (A × B) (A × B) ℂ) ⊗ₖ G) * S.iso) *ᵥ ψ) f = _
  rw [br_envIso]
  funext p
  have := hGW p f
  simp only [W, of_apply] at this
  rw [this]
  rcases f with k | e <;> simp [V, prod2]

end Separable

/-! ### Pairs `(a ± b)/√2` -/

section Pairs

variable {ι A B E Θ : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype E] [DecidableEq E]

/-- **Branchwise signs from one perfectly broadcast pair.** If a perfect strategy sends `a` to
product branches `x_e ⊗ y_e` and the pair `θ` is `c(a ± b)` (`c ≠ 0`), then every branch of the
output of `b` is `±` the corresponding branch of `a`. -/
theorem branch_sign_of_perfect (S : QStrategy ι A B E Θ (Fin 2))
    {ρ : Θ → Fin 2 → Matrix ι ι ℂ} (hS : S.IsPerfect ρ) {θ : Θ} {a b : ι → ℂ} {c : ℂ}
    (hc : c ≠ 0) (h0 : ρ θ 0 = pureState (c • (a + b))) (h1 : ρ θ 1 = pureState (c • (a - b)))
    (hu0 : star (c • (a + b)) ⬝ᵥ (c • (a + b)) = 1)
    (hu1 : star (c • (a - b)) ⬝ᵥ (c • (a - b)) = 1) {x : E → A → ℂ} {y : E → B → ℂ}
    (ha : ∀ e, br (S.iso *ᵥ a) e = prod2 (x e) (y e)) (e : E) :
    br (S.iso *ᵥ b) e = br (S.iso *ᵥ a) e ∨ br (S.iso *ᵥ b) e = -br (S.iso *ᵥ a) e := by
  have hP : (S.alice θ).effect 1 = 1 - (S.alice θ).effect 0 := by
    have := (S.alice θ).normalized
    rw [Fin.sum_univ_two] at this
    rw [← this]
    abel
  have hQ : (S.bob θ).effect 1 = 1 - (S.bob θ).effect 0 := by
    have := (S.bob θ).normalized
    rw [Fin.sum_univ_two] at this
    rw [← this]
    abel
  have key : ∀ {M : Matrix (A × B) (A × B) ℂ} {v : ι → ℂ},
      M *ᵥ br (S.iso *ᵥ (c • v)) e = 0 → M *ᵥ br (S.iso *ᵥ v) e = 0 := by
    intro M v h
    rw [mulVec_smul, br_smul, mulVec_smul, smul_eq_zero] at h
    exact h.resolve_left hc
  have pA : ∀ i, (trace ((S.alice θ).effect i *
      ptraceB A B (channelOf S.iso (ρ θ i)))).re = 1 := fun i => (hS θ i).1
  have pB : ∀ i, (trace ((S.bob θ).effect i *
      ptraceA A B (channelOf S.iso (ρ θ i)))).re = 1 := fun i => (hS θ i).2
  have hA0 := key (alice_kernel S.isometry (S.alice θ) hu0 (by rw [← h0]; exact pA 0) 1
    (by decide) e)
  have hA1 := key (alice_kernel S.isometry (S.alice θ) hu1 (by rw [← h1]; exact pA 1) 0
    (by decide) e)
  have hB0 := key (bob_kernel S.isometry (S.bob θ) hu0 (by rw [← h0]; exact pB 0) 1
    (by decide) e)
  have hB1 := key (bob_kernel S.isometry (S.bob θ) hu1 (by rw [← h1]; exact pB 1) 0
    (by decide) e)
  rw [mulVec_add, br_add, ha e, hP] at hA0
  rw [mulVec_sub, br_sub, ha e] at hA1
  rw [mulVec_add, br_add, ha e, hQ] at hB0
  rw [mulVec_sub, br_sub, ha e] at hB1
  rw [ha e]
  exact branch_sign hA0 hA1 hB0 hB1

end Pairs

end NLQC.Core.Broadcast
