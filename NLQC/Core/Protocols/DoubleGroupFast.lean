module

public import NLQC.Core.Protocols.DoubleGroupProtocol
public import NLQC.Math.ComplexPermutation

@[expose] public section

/-!
# The double-group fast protocol for an arbitrary finite group

Source: Yu–Griffiths–Cohen, arXiv:1109.5013v2, Sec. III (`eqn9`–`eqn14`, Fig. 4).

`NLQC.Core.DoubleGroupProtocol` treats an Abelian `G`. Here `G` is any finite group, as in the
paper: `W_f = U_f ⊗ V_f` with `W_g W_f = λ(g, f) W_{gf}` and `𝒰 = ∑_f c(f) W_f`.

* `branch_doubleMeasurement_eq_mul`, `hasExactLOSCC_doubleGroup_mul`: the fast condition
  `T_{lh} C_{mh} = κ(l, m) λ(g, g⁻¹h) c(g⁻¹h)` (`g = g(l, m)`) gives the branch
  `|G|^{-1/2} κ W_g 𝒰` and an exact LOSCC protocol of Schmidt rank `|G|`.
* `mem_unitaryGroup_of_fast`: with `|κ| = |G|^{-1/2}` and `|L| = |M| = |G|`, the branches are a
  complete Kraus family, so `𝒰` is automatically unitary.
* `fast_of_eqn14`: Bob's matrix `C_{gf} = λ(g, g⁻¹f) c(g⁻¹f)` (`eqn13`) with
  `C Z_l = P̃_l C` (`eqn14`) for complex permutations `P̃_l`, `Z_l = diag(T̄_{l·})`, satisfies the
  fast condition for Alice's readout `T = T̂/√N` (`|T̂_{lf}| = 1`): `P̃_l⁻¹` reinterprets
  Bob's outcome as the byproduct label.
* `hasExactLOSCC_of_eqn14`: hence an exact LOSCC protocol (no separate unitarity hypothesis).
-/

namespace NLQC.Core

open Matrix Complex NLQC NLQC.Math
open scoped Kronecker

variable {G ιA ιB L M : Type} [Group G] [Fintype G] [DecidableEq G]
variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype L] [Fintype M]
variable (ΓA : G → Matrix ιA ιA ℂ) (ΓB : G → Matrix ιB ιB ℂ)
variable (hΓA : ∀ f, ΓA f ∈ unitaryGroup ιA ℂ) (hΓB : ∀ f, ΓB f ∈ unitaryGroup ιB ℂ)
variable (T : Matrix L G ℂ) (C : Matrix M G ℂ) (hT : Tᴴ * T = 1) (hC : Cᴴ * C = 1)

/-- **Branch identity under the fast condition, arbitrary group.** If
`T_{lh} C_{mh} = κ λ(g, g⁻¹h) c(g⁻¹h)` for all `h`, the branch `(l, m)` is
`|G|^{-1/2} κ W_g 𝒰`. -/
theorem branch_doubleMeasurement_eq_mul (lam : G → G → ℂ) (c : G → ℂ)
    (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g * f) ⊗ₖ ΓB (g * f)))
    (l : L) (m : M) (g : G) (κ : ℂ)
    (hfast : ∀ h, T l h * C m h = κ * (lam g (g⁻¹ * h) * c (g⁻¹ * h))) :
    (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC).branch l m =
      ((invSqrtCard G : ℂ) * κ) • ((ΓA g ⊗ₖ ΓB g) * ∑ f, c f • (ΓA f ⊗ₖ ΓB f)) := by
  rw [branch_doubleMeasurement, Matrix.mul_sum, Finset.smul_sum]
  simp only [Matrix.mul_smul, hmul, smul_smul]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.coe_mulLeft, hfast, inv_mul_cancel_left]
  congr 1
  ring

variable (lam : G → G → ℂ) (c : G → ℂ)
variable (hmul : ∀ g f, (ΓA g ⊗ₖ ΓB g) * (ΓA f ⊗ₖ ΓB f) = lam g f • (ΓA (g * f) ⊗ₖ ΓB (g * f)))
variable (g : L → M → G) (κ : L → M → ℂ)
variable (hfast : ∀ l m h,
  T l h * C m h = κ l m * (lam (g l m) ((g l m)⁻¹ * h) * c ((g l m)⁻¹ * h)))

include hmul hfast in
/-- The byproduct form of the double-group protocol for an arbitrary group. -/
noncomputable def doubleByproductFormMul :
    ByproductForm (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC) (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) where
  coeff l m := (invSqrtCard G : ℂ) * κ l m
  byproductA l m := ΓA (g l m)
  byproductB l m := ΓB (g l m)
  byproductA_mem _ _ := hΓA _
  byproductB_mem _ _ := hΓB _
  branch_eq l m := branch_doubleMeasurement_eq_mul ΓA ΓB hΓA hΓB T C hT hC lam c hmul l m _ _
    (hfast l m)

include hΓA hΓB hT hC hmul hfast in
/-- **Double-group fast protocol, arbitrary group** [YGC, Sec. III, Fig. 4]: under the fast
condition, `𝒰 = ∑_f c(f) U_f ⊗ V_f` has an exact LOSCC protocol with a maximally entangled
resource of Schmidt rank `|G|`. -/
theorem hasExactLOSCC_doubleGroup_mul
    (hU : ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ) :
    HasExactLOSCC (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) (Fintype.card G) := by
  set F := doubleByproductFormMul ΓA ΓB hΓA hΓB T C hT hC lam c hmul g κ hfast
  exact ⟨G, G, L, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, F.protocol, F.operationalChannel_protocol hU,
    (F.hasQuantumFootprint_protocol _).mpr (schmidtRank_le_card_left _)⟩

include hΓA hΓB hT hC hmul hfast in
/-- **The target is unitary.** If `|κ(l, m)| = |G|^{-1/2}` and `|L| = |M| = |G|`, the branches
`|G|^{-1/2} κ W_g 𝒰` form a complete Kraus family, so `𝒰ᴴ 𝒰 = 1`. -/
theorem mem_unitaryGroup_of_fast (hκ : ∀ l m, ‖κ l m‖ = invSqrtCard G)
    (hL : Fintype.card L = Fintype.card G) (hM : Fintype.card M = Fintype.card G) :
    ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ := by
  set U := ∑ f, c f • (ΓA f ⊗ₖ ΓB f)
  set s : ℝ := invSqrtCard G
  have hW : ∀ h, (ΓA h ⊗ₖ ΓB h)ᴴ * (ΓA h ⊗ₖ ΓB h) = 1 := fun h => by
    have hA := hΓA h
    have hB := hΓB h
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hA hB
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]
  have hb : ∀ l m, ((doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC).branch l m)ᴴ *
      (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC).branch l m = ((s ^ 4 : ℝ) : ℂ) • (Uᴴ * U) :=
    fun l m => by
      rw [branch_doubleMeasurement_eq_mul ΓA ΓB hΓA hΓB T C hT hC lam c hmul l m _ _
        (hfast l m), conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (ΓA (g l m) ⊗ₖ ΓB (g l m)),
        hW, Matrix.one_mul]
      congr 1
      have hkk : κ l m * (starRingEnd ℂ) (κ l m) = ((s ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hκ]
      rw [Complex.star_def, map_mul, Complex.conj_ofReal]
      show (s : ℂ) * (starRingEnd ℂ) (κ l m) * ((s : ℂ) * κ l m) = ((s ^ 4 : ℝ) : ℂ)
      push_cast at hkk ⊢
      linear_combination (s : ℂ) ^ 2 * hkk
  have hsum := (doubleMeasurement ΓA ΓB hΓA hΓB T C hT hC).sum_conjTranspose_branch_mul_branch
  have hconst : ∑ _l : L, ∑ _m : M, (((s ^ 4 : ℝ) : ℂ) • (Uᴴ * U)) =
      ((Fintype.card L : ℂ) * ((Fintype.card M : ℂ) * ((s ^ 4 : ℝ) : ℂ))) • (Uᴴ * U) := by
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp only [hb] at hsum
  rw [hconst] at hsum
  have hs : (Fintype.card L : ℂ) * ((Fintype.card M : ℂ) * ((s ^ 4 : ℝ) : ℂ)) = 1 := by
    rw [hL, hM]
    have := invSqrtCard_sq (G := G)
    have h2 : ((s ^ 2 * Fintype.card G : ℝ) : ℂ) = 1 := by rw [this]; simp
    push_cast at h2 ⊢
    linear_combination (s ^ 2 * (Fintype.card G : ℂ) + 1) * h2
  rw [hs, one_smul] at hsum
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact hsum

omit [Fintype L] in
/-- **`eqn14` gives the fast condition.** Let `|T̂_{lf}| = 1`, let Bob's matrix be
`C_{gf} = λ(g, g⁻¹f) c(g⁻¹f)` (`eqn13`), and let `C Z_l = P̃_l C` with complex permutations
`P̃_l` and `Z_l = diag(T̄_{l·})` (`eqn14`). Then Alice's readout `T = T̂/√N` and Bob's `C`
satisfy the fast condition with `|κ(l, m)| = N^{-1/2}`. -/
theorem fast_of_eqn14 {That : Matrix L G ℂ} (hnorm : ∀ l f, ‖That l f‖ = 1)
    {C : Matrix G G ℂ} (hCdef : ∀ g f, C g f = lam g (g⁻¹ * f) * c (g⁻¹ * f))
    {P : L → Matrix G G ℂ} (hP : ∀ l, IsComplexPerm (P l))
    (h14 : ∀ l, C * diagonal (fun f => star (That l f)) = P l * C) :
    ∃ (g : L → G → G) (κ : L → G → ℂ), (∀ l m, ‖κ l m‖ = invSqrtCard G) ∧
      ∀ l m h, ((invSqrtCard G : ℂ) • That) l h * C m h =
        κ l m * (lam (g l m) ((g l m)⁻¹ * h) * c ((g l m)⁻¹ * h)) := by
  choose π φ hφ hPeq using hP
  refine ⟨fun l m => (π l).symm m, fun l m => (invSqrtCard G : ℂ) * star (φ l ((π l).symm m)),
    fun l m => ?_, fun l m h => ?_⟩
  · rw [norm_mul, norm_star, hφ, mul_one, Complex.norm_real]
    exact Real.norm_of_nonneg (by unfold invSqrtCard; positivity)
  · set k := (π l).symm m
    have hk : π l k = m := (π l).apply_symm_apply m
    have h14e := congrFun (congrFun (h14 l) k) h
    rw [mul_diagonal, hPeq, complexPermMatrix_mul_apply, hk] at h14e
    have h1 := mul_star_self_of_norm_eq_one (hφ l k)
    have h2 := star_mul_self_of_norm_eq_one (hnorm l h)
    rw [Matrix.smul_apply, smul_eq_mul, ← hCdef]
    linear_combination (-((invSqrtCard G : ℂ) * star (φ l k) * That l h)) * h14e +
      (-((invSqrtCard G : ℂ) * That l h * C m h)) * h1 +
      ((invSqrtCard G : ℂ) * star (φ l k) * C k h) * h2

include hΓA hΓB hmul in
/-- **Exact LOSCC protocol from `eqn14`** [YGC, Sec. III]: if `T̂` is a complex Hadamard matrix
(`|T̂_{lf}| = 1`, `T̂ᴴ T̂ = N 1`, `|L| = N = |G|`), Bob's `C` of `eqn13` is unitary and
`C Z_l = P̃_l C` for complex permutations `P̃_l`, then `𝒰 = ∑_f c(f) U_f ⊗ V_f` is unitary and
has an exact LOSCC protocol of Schmidt rank `N`. -/
theorem hasExactLOSCC_of_eqn14 {That : Matrix L G ℂ} (hnorm : ∀ l f, ‖That l f‖ = 1)
    (horth : Thatᴴ * That = (Fintype.card G : ℂ) • 1)
    (hcard : Fintype.card L = Fintype.card G)
    {C : Matrix G G ℂ} (hCu : Cᴴ * C = 1)
    (hCdef : ∀ g f, C g f = lam g (g⁻¹ * f) * c (g⁻¹ * f))
    {P : L → Matrix G G ℂ} (hP : ∀ l, IsComplexPerm (P l))
    (h14 : ∀ l, C * diagonal (fun f => star (That l f)) = P l * C) :
    ∑ f, c f • (ΓA f ⊗ₖ ΓB f) ∈ unitaryGroup (ιA × ιB) ℂ ∧
      HasExactLOSCC (∑ f, c f • (ΓA f ⊗ₖ ΓB f)) (Fintype.card G) := by
  obtain ⟨g, κ, hκ, hfast⟩ := fast_of_eqn14 lam c hnorm hCdef hP h14
  have hT : ((invSqrtCard G : ℂ) • That)ᴴ * ((invSqrtCard G : ℂ) • That) = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, horth, smul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    have := invSqrtCard_sq (G := G)
    have h2 : ((invSqrtCard G ^ 2 * Fintype.card G : ℝ) : ℂ) = 1 := by rw [this]; simp
    push_cast at h2
    rw [← sq, h2, one_smul]
  have hU := mem_unitaryGroup_of_fast ΓA ΓB hΓA hΓB _ C hT hCu lam c hmul g κ hfast hκ hcard rfl
  exact ⟨hU, hasExactLOSCC_doubleGroup_mul ΓA ΓB hΓA hΓB _ C hT hCu lam c hmul g κ hfast hU⟩

end NLQC.Core
