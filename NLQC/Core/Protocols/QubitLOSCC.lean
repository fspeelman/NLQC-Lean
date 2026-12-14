module

public import NLQC.Core.Games.QPVPrograms
public import NLQC.Core.Protocols.GeneralizedUncertainty
public import NLQC.Core.Protocols.LOSCCSimulation

@[expose] public section

/-!
# Perfect LOSQC versus LOSCC discrimination with a qubit
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### Zero fidelity -/

section Fidelity

variable {X : Type} [Fintype X] [DecidableEq X]

theorem pinv_mul_self {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) : pinv ρ * ρ = supp ρ := by
  calc pinv ρ * ρ = pinv ρ * cfc (fun x : ℝ => x) ρ := by rw [cfc_id_eq hρ]
    _ = cfc (fun x : ℝ => x) ρ * pinv ρ := by
      rw [pinv, cfc_mul_cfc, cfc_mul_cfc]
      congr 1
      funext x
      ring
    _ = ρ * pinv ρ := by rw [cfc_id_eq hρ]
    _ = supp ρ := mul_pinv hρ

/-- **Zero root fidelity means perfectly distinguishable**: `F(ρ, σ) = 0 → D(ρ, σ) = 1`. -/
theorem traceDist_eq_one_of_rootFidelity_eq_zero {ρ σ : Matrix X X ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : trace ρ = 1) (hσ1 : trace σ = 1) (h : rootFidelity ρ σ = 0) :
    traceDist ρ σ = 1 := by
  have h0 : msqrt ρ * msqrt σ = 0 := (traceNorm_eq_zero_iff _).mp h
  have hρσ : ρ * σ = 0 := by
    rw [← msqrt_mul_self hρ, ← msqrt_mul_self hσ,
      show msqrt ρ * msqrt ρ * (msqrt σ * msqrt σ) = msqrt ρ * (msqrt ρ * msqrt σ) * msqrt σ by
        simp only [Matrix.mul_assoc], h0, Matrix.mul_zero, Matrix.zero_mul]
  have hs : supp ρ * σ = 0 := by
    rw [← pinv_mul_self hρ, Matrix.mul_assoc, hρσ, Matrix.mul_zero]
  have hM := re_trace_mul_sub_le supp_psd (one_sub_supp_psd hρ) hρ1 hσ1
  rw [Matrix.mul_sub, supp_mul_self hρ, hs, sub_zero, hρ1, Complex.one_re] at hM
  exact le_antisymm (traceDist_le_one hρ hσ hρ1 hσ1) hM

end Fidelity

/-! ### Perfect identification of overlapping pairs -/

section Perfect

variable {ιA ιB A₀ B₁ B₀ A₁ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁] [Fintype B₀]
  [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K]

/-- If `F(ρ ⊗ σ, ρ' ⊗ σ') = 0` and `F(σ, σ') > 0`, then `F(ρ, ρ') = 0`. -/
theorem rootFidelity_eq_zero_of_kronecker {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {ρ ρ' : Matrix m m ℂ} {σ σ' : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hρ' : ρ'.PosSemidef) (hσ : σ.PosSemidef) (hσ' : σ'.PosSemidef)
    (h : rootFidelity (ρ ⊗ₖ σ) (ρ' ⊗ₖ σ') = 0) (hpos : 0 < rootFidelity σ σ') :
    rootFidelity ρ ρ' = 0 := by
  have := mul_rootFidelity_le_kronecker hρ hρ' hσ hσ'
  rw [h] at this
  have h0 := rootFidelity_nonneg ρ ρ'
  by_contra hne
  have : 0 < rootFidelity ρ ρ' * rootFidelity σ σ' := mul_pos (lt_of_le_of_ne h0 (Ne.symm hne)) hpos
  linarith

/-- For densities, `D(ρ, σ) = 1` forces `F(ρ, σ) = 0` (Fuchs–van de Graaf). -/
theorem rootFidelity_eq_zero_of_traceDist {X : Type} [Fintype X] [DecidableEq X]
    {ρ σ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : trace ρ = 1)
    (hσ1 : trace σ = 1) (h : 1 ≤ traceDist ρ σ) : rootFidelity ρ σ = 0 := by
  have hF := rootFidelity_le_sqrt hρ hσ hρ1 hσ1
  have hD := traceDist_le_one hρ hσ hρ1 hσ1
  have : traceDist ρ σ = 1 := le_antisymm hD h
  rw [this, one_pow, sub_self, Real.sqrt_zero] at hF
  exact le_antisymm hF (rootFidelity_nonneg _ _)

/-- **Perfectly identified overlapping pairs force broadcasting**: if `S` identifies `|a⟩|b⟩`
(outcome `k`) and `|a'⟩|b'⟩` (outcome `l ≠ k`) with certainty and `⟨b|b'⟩ ≠ 0`, then
`F(x^{A₀}, x'^{A₀}) = 0` and `F(x^{B₁}, x'^{B₁}) = 0` for `x = U|a⟩`, `x' = U|a'⟩`. -/
theorem LOSQCStrategy.rootFidelity_eq_zero_of_perfect (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    [DecidableEq K] {k l : K} (hkl : k ≠ l) {a a' : ιA → ℂ} {b b' : ιB → ℂ}
    (ha : star a ⬝ᵥ a = 1) (ha' : star a' ⬝ᵥ a' = 1) (hb : star b ⬝ᵥ b = 1)
    (hb' : star b' ⬝ᵥ b' = 1) (hk : S.prob a b k = 1) (hl : S.prob a' b' l = 1)
    (hbb : star b ⬝ᵥ b' ≠ 0) :
    rootFidelity (margX (S.U *ᵥ a) (S.U *ᵥ a)) (margX (S.U *ᵥ a') (S.U *ᵥ a')) = 0 ∧
      rootFidelity (margY (S.U *ᵥ a) (S.U *ᵥ a)) (margY (S.U *ᵥ a') (S.U *ᵥ a')) = 0 := by
  have hU : ∀ v : ιA → ℂ, star v ⬝ᵥ v = 1 → star (S.U *ᵥ v) ⬝ᵥ (S.U *ᵥ v) = 1 :=
    fun v hv => by rw [star_mulVec_dot_isometry S.U_isometry, hv]
  have hV : ∀ v : ιB → ℂ, star v ⬝ᵥ v = 1 → star (S.V *ᵥ v) ⬝ᵥ (S.V *ᵥ v) = 1 :=
    fun v hv => by rw [star_mulVec_dot_isometry S.V_isometry, hv]
  have hpos : 0 < ‖star b ⬝ᵥ b'‖ := norm_pos_iff.mpr hbb
  have hov : star (S.V *ᵥ b) ⬝ᵥ (S.V *ᵥ b') = star b ⬝ᵥ b' :=
    star_mulVec_dot_mulVec_isometry S.V_isometry b b'
  obtain ⟨hx1, hx2⟩ := isDensity_margX (hU a ha)
  obtain ⟨hx1', hx2'⟩ := isDensity_margX (hU a' ha')
  obtain ⟨hy1, hy2⟩ := isDensity_margY (hU a ha)
  obtain ⟨hy1', hy2'⟩ := isDensity_margY (hU a' ha')
  obtain ⟨hv1, hv2⟩ := isDensity_margY (hV b hb)
  obtain ⟨hv1', hv2'⟩ := isDensity_margY (hV b' hb')
  obtain ⟨hw1, hw2⟩ := isDensity_margX (hV b hb)
  obtain ⟨hw1', hw2'⟩ := isDensity_margX (hV b' hb')
  constructor
  · -- Alice's side
    have hA := re_trace_pair_le S.alice hkl (by rw [trace_kronecker, hx2, hv2, one_mul])
      (hx1'.kronecker hv1') (by rw [trace_kronecker, hx2', hv2', one_mul])
    rw [← S.margA_eq, ← S.margA_eq] at hA
    have e1 := (hk.symm.le.trans (S.prob_le_margA a b k))
    have e2 := (hl.symm.le.trans (S.prob_le_margA a' b' l))
    have hF := rootFidelity_eq_zero_of_traceDist (hx1.kronecker hv1) (hx1'.kronecker hv1')
      (by rw [trace_kronecker, hx2, hv2, one_mul]) (by rw [trace_kronecker, hx2', hv2', one_mul])
      (by linarith)
    refine rootFidelity_eq_zero_of_kronecker hx1 hx1' hv1 hv1' hF ?_
    exact lt_of_lt_of_le (hov ▸ hpos) (norm_dot_le_rootFidelity_margY _ _)
  · -- Bob's side
    have hB := re_trace_pair_le S.bob hkl (by rw [trace_kronecker, hw2, hy2, one_mul])
      (hw1'.kronecker hy1') (by rw [trace_kronecker, hw2', hy2', one_mul])
    rw [← S.margB_eq, ← S.margB_eq] at hB
    have e1 := (hk.symm.le.trans (S.prob_le_margB a b k))
    have e2 := (hl.symm.le.trans (S.prob_le_margB a' b' l))
    have hF := rootFidelity_eq_zero_of_traceDist (hw1.kronecker hy1) (hw1'.kronecker hy1')
      (by rw [trace_kronecker, hw2, hy2, one_mul]) (by rw [trace_kronecker, hw2', hy2', one_mul])
      (by linarith)
    have hc : rootFidelity (margY (S.U *ᵥ a) (S.U *ᵥ a)) (margY (S.U *ᵥ a') (S.U *ᵥ a')) *
        rootFidelity (margX (S.V *ᵥ b) (S.V *ᵥ b)) (margX (S.V *ᵥ b') (S.V *ᵥ b')) = 0 := by
      have := mul_rootFidelity_le_kronecker hw1 hw1' hy1 hy1'
      rw [hF] at this
      rw [mul_comm]
      exact le_antisymm this (mul_nonneg (rootFidelity_nonneg _ _) (rootFidelity_nonneg _ _))
    have hpos' : 0 < rootFidelity (margX (S.V *ᵥ b) (S.V *ᵥ b)) (margX (S.V *ᵥ b') (S.V *ᵥ b')) :=
      lt_of_lt_of_le (hov ▸ hpos) (norm_dot_le_rootFidelity_margX _ _)
    rcases mul_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h hpos'.ne'

end Perfect

/-! ### Two bases of a qubit cannot both be broadcast -/

section NoGo

/-- An orthonormal basis `r₀, r₁` of `ℂ²` expands every vector: `v = Σ_x ⟨r_x|v⟩ r_x`. -/
theorem eq_sum_of_orthonormal_two {r : Fin 2 → Fin 2 → ℂ}
    (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0) (v : Fin 2 → ℂ) :
    v = ∑ x, (star (r x) ⬝ᵥ v) • r x := by
  set R : Matrix (Fin 2) (Fin 2) ℂ := of fun i x => r x i
  have h1 : Rᴴ * R = 1 := by
    ext x y
    have := hr x y
    simp only [dotProduct, Pi.star_apply] at this
    simp only [R, Matrix.mul_apply, conjTranspose_apply, of_apply, this, Matrix.one_apply]
  have h2 : R * Rᴴ = 1 := mul_eq_one_comm.mp h1
  funext i
  have := congrFun (congrArg (· *ᵥ v) h2) i
  simp only [one_mulVec] at this
  rw [← this, ← mulVec_mulVec]
  simp only [R, mulVec, dotProduct, conjTranspose_apply, of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Inner products in an orthonormal basis of `ℂ²`: `⟨v|w⟩ = Σ_x conj⟨r_x|v⟩ ⟨r_x|w⟩`. -/
theorem dot_eq_sum_of_orthonormal_two {r : Fin 2 → Fin 2 → ℂ}
    (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0) (v w : Fin 2 → ℂ) :
    star v ⬝ᵥ w = ∑ x, star (star (r x) ⬝ᵥ v) * (star (r x) ⬝ᵥ w) := by
  conv_lhs => rw [eq_sum_of_orthonormal_two hr v, eq_sum_of_orthonormal_two hr w]
  simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, hr, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

theorem norm_sq_eq_sub_of_orthonormal_two {c d : Fin 2 → ℂ}
    (hc : ∑ x, star (c x) * c x = 1) (hd : ∑ x, star (d x) * d x = 1)
    (hcd : ∑ x, star (c x) * d x = 0) : ‖d 0‖ ^ 2 = ‖c 1‖ ^ 2 ∧ ‖d 1‖ ^ 2 = ‖c 0‖ ^ 2 := by
  have hn : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Fin.sum_univ_two, hn] at hc hd
  have hc' : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 = 1 := by exact_mod_cast hc
  have hd' : ‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 = 1 := by exact_mod_cast hd
  rw [Fin.sum_univ_two] at hcd
  have h1 : star (c 0) * d 0 = -(star (c 1) * d 1) := by linear_combination hcd
  have h2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h1
  simp only [norm_mul, norm_star, norm_neg, mul_pow] at h2
  constructor <;> nlinarith [sq_nonneg ‖c 0‖, sq_nonneg ‖d 0‖]

/-- **Two bases of a qubit cannot both be broadcast** (the step of `lem:dim-reduc-part-1`
that uses `lem:main-text-UR`): for an isometry `U` on `ℂ²` and orthonormal bases `r`, `q` with
`⟨r₀|q₀⟩ ≠ 0 ≠ ⟨r₁|q₀⟩`, it is impossible that `F(U r₀^X, U r₁^X) = 0` and
`F(U q₀^Y, U q₁^Y) = 0`. -/
theorem qubit_two_bases_no_go {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {U : Matrix (X × Y) (Fin 2) ℂ} (hU : IsIsometry U)
    {r q : Fin 2 → Fin 2 → ℂ} (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0)
    (hq : ∀ x y, star (q x) ⬝ᵥ q y = if x = y then 1 else 0)
    (h₀ : star (r 0) ⬝ᵥ q 0 ≠ 0) (h₁ : star (r 1) ⬝ᵥ q 0 ≠ 0)
    (hX : rootFidelity (margX (U *ᵥ r 0) (U *ᵥ r 0)) (margX (U *ᵥ r 1) (U *ᵥ r 1)) = 0)
    (hY : rootFidelity (margY (U *ᵥ q 0) (U *ᵥ q 0)) (margY (U *ᵥ q 1) (U *ᵥ q 1)) = 0) :
    False := by
  set c : Fin 2 → ℂ := fun x => star (r x) ⬝ᵥ q 0
  set d : Fin 2 → ℂ := fun x => star (r x) ⬝ᵥ q 1
  set γ : Fin 2 → X × Y → ℂ := fun x => U *ᵥ r x
  have hγ : ∀ x, star (γ x) ⬝ᵥ γ x = 1 := fun x => by
    simp only [γ]; rw [star_mulVec_dot_isometry hU, hr]; simp
  have hq0 : U *ᵥ q 0 = ∑ x, c x • γ x := by
    conv_lhs => rw [eq_sum_of_orthonormal_two hr (q 0)]
    simp only [mulVec_sum, mulVec_smul, c, γ]
  have hq1 : U *ᵥ q 1 = ∑ x, d x • γ x := by
    conv_lhs => rw [eq_sum_of_orthonormal_two hr (q 1)]
    simp only [mulVec_sum, mulVec_smul, d, γ]
  have hUR := generalized_uncertainty_relation_normalized γ hγ c d
  rw [← hq0, ← hq1] at hUR
  -- the cross terms vanish
  have hF : ∀ i j : Fin 2, i ≠ j →
      rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hX
    · rw [rootFidelity_comm]; exact hX
    · exact absurd rfl hij
  have hcross : ∑ i, ∑ j ∈ Finset.univ.erase i,
      ‖c i * star (c j) - d i * star (d j)‖ *
        rootFidelity (margX (γ i) (γ i)) (margX (γ j) (γ j)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
      rw [hF i j (Finset.ne_of_mem_erase hj).symm, mul_zero]
  rw [hcross, mul_zero, add_zero] at hUR
  -- the left side is `1`
  have hu0 : star (U *ᵥ q 0) ⬝ᵥ (U *ᵥ q 0) = 1 := by
    rw [star_mulVec_dot_isometry hU, hq]; simp
  have hu1 : star (U *ᵥ q 1) ⬝ᵥ (U *ᵥ q 1) = 1 := by
    rw [star_mulVec_dot_isometry hU, hq]; simp
  rw [traceDist_eq_one_of_rootFidelity_eq_zero (isDensity_margY hu0).1
    (isDensity_margY hu1).1 (isDensity_margY hu0).2 (isDensity_margY hu1).2 hY] at hUR
  -- the right side is `| |c₀|² - |c₁|² | < 1`
  have hcc : ∑ x, star (c x) * c x = 1 := by
    rw [← dot_eq_sum_of_orthonormal_two hr, hq]; simp
  have hdd : ∑ x, star (d x) * d x = 1 := by
    rw [← dot_eq_sum_of_orthonormal_two hr, hq]; simp
  have hcd : ∑ x, star (c x) * d x = 0 := by
    rw [← dot_eq_sum_of_orthonormal_two hr, hq]; simp
  obtain ⟨e0, e1⟩ := norm_sq_eq_sub_of_orthonormal_two hcc hdd hcd
  have hn : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc' : ‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, hn] at hcc; exact_mod_cast hcc
  have hp0 : 0 < ‖c 0‖ := norm_pos_iff.mpr h₀
  have hp1 : 0 < ‖c 1‖ := norm_pos_iff.mpr h₁
  rw [Fin.sum_univ_two, e0, e1] at hUR
  have habs : |‖c 0‖ ^ 2 - ‖c 1‖ ^ 2| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [mul_pos hp0 hp0, mul_pos hp1 hp1]
  have : |‖c 1‖ ^ 2 - ‖c 0‖ ^ 2| = |‖c 0‖ ^ 2 - ‖c 1‖ ^ 2| := abs_sub_comm _ _
  linarith

end NoGo

/-! ### Transforming strategies -/

section Transform

variable {ιA ιA' ιB A₀ B₁ B₀ A₁ K K' : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιA']
  [DecidableEq ιA'] [Fintype ιB] [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁]
  [DecidableEq B₁] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K]
  [Fintype K']

/-- Alice first applies the isometry `W`. -/
def LOSQCStrategy.precompA (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (W : Matrix ιA ιA' ℂ)
    (hW : IsIsometry W) : LOSQCStrategy ιA' ιB A₀ B₁ B₀ A₁ K where
  U := S.U * W
  U_isometry := by
    unfold IsIsometry
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.Uᴴ,
      show S.Uᴴ * S.U = 1 from S.U_isometry, Matrix.one_mul]
    exact hW
  V := S.V
  V_isometry := S.V_isometry
  alice := S.alice
  bob := S.bob

theorem LOSQCStrategy.prob_precompA (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    (W : Matrix ιA ιA' ℂ) (hW : IsIsometry W) (a : ιA' → ℂ) (b : ιB → ℂ) (k : K) :
    (S.precompA W hW).prob a b k = S.prob (W *ᵥ a) b k := by
  have hout : (S.precompA W hW).out a b = S.out (W *ᵥ a) b := by
    funext p
    simp only [LOSQCStrategy.out, LOSQCStrategy.precompA, ← mulVec_mulVec]
  unfold LOSQCStrategy.prob
  rw [hout]
  rfl

omit [Fintype ιA'] [DecidableEq ιA'] in
theorem LOSQCStrategy.prob_smul (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (c : ℂ)
    (a : ιA → ℂ) (b : ιB → ℂ) (k : K) : S.prob (c • a) b k = ‖c‖ ^ 2 * S.prob a b k := by
  have hout : S.out (c • a) b = c • S.out a b := by
    funext p
    simp only [LOSQCStrategy.out, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [LOSQCStrategy.prob, hout, mulVec_smul, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul]

/-- The pushforward of a POVM along `f`: `E'_j = Σ_{f k = j} E_k`. -/
def _root_.NLQC.ClassicalCommunication.FinitePOVM.map {Z : Type} [Fintype Z] [DecidableEq Z]
    [DecidableEq K'] (P : FinitePOVM Z K) (f : K → K') : FinitePOVM Z K' where
  effect j := ∑ k ∈ Finset.univ.filter (fun k => f k = j), P.effect k
  positive j := posSemidef_sum _ fun k _ => P.positive k
  normalized := by
    rw [Finset.sum_fiberwise]
    exact P.normalized

omit [Fintype ιA'] [DecidableEq ιA'] [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] in
theorem FinitePOVM.map_sub_psd {Z : Type} [Fintype Z] [DecidableEq Z] [DecidableEq K]
    [DecidableEq K']
    (P : FinitePOVM Z K) (f : K → K') (k : K) :
    ((P.map f).effect (f k) - P.effect k).PosSemidef := by
  have : (P.map f).effect (f k) - P.effect k =
      ∑ l ∈ (Finset.univ.filter (fun l => f l = f k)).erase k, P.effect l := by
    show (∑ l ∈ Finset.univ.filter (fun l => f l = f k), P.effect l) - P.effect k = _
    rw [← Finset.add_sum_erase _ _ (show k ∈ Finset.univ.filter (fun l => f l = f k) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩), add_sub_cancel_left]
  rw [this]
  exact posSemidef_sum _ fun l _ => P.positive l

/-- The same strategy with outcomes relabelled by `f`. -/
def LOSQCStrategy.map [DecidableEq K'] (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (f : K → K') :
    LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K' where
  U := S.U
  U_isometry := S.U_isometry
  V := S.V
  V_isometry := S.V_isometry
  alice := S.alice.map f
  bob := S.bob.map f

omit [Fintype ιA'] [DecidableEq ιA'] in
theorem LOSQCStrategy.prob_le_map [DecidableEq K] [DecidableEq K']
    (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K)
    (f : K → K') (a : ιA → ℂ) (b : ιB → ℂ) (k : K) :
    S.prob a b k ≤ (S.map f).prob a b (f k) := by
  refine re_dot_le_of_psd ?_ _
  set E := S.alice.effect k
  set F := S.bob.effect k
  set E' := (S.alice.map f).effect (f k)
  set F' := (S.bob.map f).effect (f k)
  have hE := FinitePOVM.map_sub_psd S.alice f k
  have hF := FinitePOVM.map_sub_psd S.bob f k
  have : E' ⊗ₖ F' - E ⊗ₖ F = (E' - E) ⊗ₖ F' + E ⊗ₖ (F' - F) := by
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]; ring
  show (E' ⊗ₖ F' - E ⊗ₖ F).PosSemidef
  rw [this]
  exact (hE.kronecker ((S.bob.map f).positive _)).add ((S.alice.positive k).kronecker hF)

end Transform

/-! ### LOSCC strategies -/

section LOSCC

variable {ιA ιA' ιB A' B' X Y Ea Eb K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιA']
  [DecidableEq ιA'] [Fintype ιB] [DecidableEq ιB] [Fintype A'] [DecidableEq A'] [Fintype B']
  [DecidableEq B'] [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb] [Fintype K]

/-- Alice first applies the isometry `W`. -/
def LOSCCStrategy.precompA (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) (W : Matrix ιA ιA' ℂ)
    (hW : IsIsometry W) : LOSCCStrategy ιA' ιB A' B' X Y Ea Eb K where
  instA :=
    { operator := fun x e => S.instA.operator x e * W
      normalized := by
        have h : ∀ x e, (S.instA.operator x e * W)ᴴ * (S.instA.operator x e * W) =
            Wᴴ * ((S.instA.operator x e)ᴴ * S.instA.operator x e) * W := fun x e => by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        have h2 : ∑ x, ∑ e, Wᴴ * ((S.instA.operator x e)ᴴ * S.instA.operator x e) * W =
            Wᴴ * (∑ x, ∑ e, (S.instA.operator x e)ᴴ * S.instA.operator x e) * W := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => h x e, h2,
          S.instA.normalized, Matrix.mul_one]
        exact hW }
  instB := S.instB
  alice := S.alice
  bob := S.bob

theorem LOSCCStrategy.prob_precompA (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K)
    (W : Matrix ιA ιA' ℂ) (hW : IsIsometry W) (a : ιA' → ℂ) (b : ιB → ℂ) (k : K) :
    (S.precompA W hW).prob a b k = S.prob (W *ᵥ a) b k := by
  have hbr : ∀ x, (S.precompA W hW).instA.branch x (pureState a) =
      S.instA.branch x (pureState (W *ᵥ a)) := fun x => by
    simp only [FiniteKrausInstrument.branch, krausMap_apply, LOSCCStrategy.precompA]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_pureState_mul_conjTranspose, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [LOSCCStrategy.prob, hbr]
  rfl

end LOSCC

/-! ### A perfect LOSCC strategy from the structure -/

section Construction

variable {K ιB : Type} [Fintype K] [DecidableEq K] [Fintype ιB] [DecidableEq ιB]

/-- The rows `⟨r_x|`: the change of basis to an orthonormal basis `r` of `ℂ²`. -/
def basisRows (r : Fin 2 → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := of fun x i => star (r x i)

theorem basisRows_mulVec (r : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → ℂ) (x : Fin 2) :
    (basisRows r *ᵥ v) x = star (r x) ⬝ᵥ v := rfl

theorem basisRows_isometry {r : Fin 2 → Fin 2 → ℂ}
    (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0) : IsIsometry (basisRows r) := by
  have h : basisRows r * (basisRows r)ᴴ = 1 := by
    ext x y
    have := hr x y
    simp only [dotProduct, Pi.star_apply] at this
    simp only [basisRows, Matrix.mul_apply, conjTranspose_apply, of_apply, star_star, this,
      Matrix.one_apply]
  exact mul_eq_one_comm.mp h

theorem sum_norm_sq_of_orthonormal_two {r : Fin 2 → Fin 2 → ℂ}
    (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0) {v : Fin 2 → ℂ}
    (hv : star v ⬝ᵥ v = 1) : ∑ x, ‖star (r x) ⬝ᵥ v‖ ^ 2 = 1 := by
  have h := dot_eq_sum_of_orthonormal_two hr v v
  rw [hv] at h
  have hn : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hn] at h
  exact_mod_cast h.symm

/-- The projector onto the complement of `{|b_t⟩ : t ∈ T}`. -/
noncomputable def compProj (b : K → ιB → ℂ) (T : Finset K) : Matrix ιB ιB ℂ :=
  1 - ∑ t ∈ T, pureState (b t)

section CompProj

variable {b : K → ιB → ℂ} (hb : ∀ k, star (b k) ⬝ᵥ b k = 1) {T : Finset K}
  (hT : ∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0)
include hb hT

omit [Fintype K] [DecidableEq ιB] in
theorem dot_of_mem (t : K) (ht : t ∈ T) (l : K) :
    star (b t) ⬝ᵥ b l = if t = l then 1 else 0 := by
  split_ifs with h
  · subst h; exact hb t
  · exact hT t ht l (Ne.symm h)

omit [Fintype K] [DecidableEq ιB] in
theorem sum_pureState_mulVec (k : K) :
    (∑ t ∈ T, pureState (b t)) *ᵥ b k = if k ∈ T then b k else 0 := by
  simp only [sum_mulVec, pureState_mulVec]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · rw [hb k, one_smul]
    · intro t ht htk; rw [hT t ht k (Ne.symm htk), zero_smul]
    · intro h; exact absurd hk h
  · refine Finset.sum_eq_zero fun t ht => ?_
    have htk : k ≠ t := by rintro rfl; exact hk ht
    rw [hT t ht k htk, zero_smul]

omit [Fintype K] in
theorem compProj_mulVec (k : K) : compProj b T *ᵥ b k = if k ∈ T then 0 else b k := by
  rw [compProj, sub_mulVec, one_mulVec, sum_pureState_mulVec hb hT]
  split_ifs <;> simp

omit hb hT in
omit [Fintype K] [DecidableEq K] [Fintype ιB] in
theorem compProj_conjTranspose : (compProj b T)ᴴ = compProj b T := by
  simp only [compProj, conjTranspose_sub, conjTranspose_one, conjTranspose_sum, pureState,
    conjTranspose_vecMulVec, star_star]

omit [Fintype K] [DecidableEq K] in
theorem compProj_mul_self : compProj b T * compProj b T = compProj b T := by
  have hPP : (∑ t ∈ T, pureState (b t)) * (∑ t ∈ T, pureState (b t)) =
      ∑ t ∈ T, pureState (b t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single t]
    · rw [pureState, vecMulVec_mul_vecMulVec, hb t, one_smul]
    · intro t' _ htt'
      rw [pureState, pureState, vecMulVec_mul_vecMulVec, hT t ht t' htt', zero_smul]
      ext i j; simp [vecMulVec_apply]
    · intro h; exact absurd ht h
  simp only [compProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
  abel

end CompProj

/-- Bob's measurement: `|b_t⟩⟨b_t|` for `t ∈ T`, and `Π M_y Π` on the complement. -/
noncomputable def bobPOVM {b : K → ιB → ℂ} (hb : ∀ k, star (b k) ⬝ᵥ b k = 1) {T : Finset K}
    (hT : ∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0) {Y : Type} [Fintype Y]
    (M : FinitePOVM ιB Y) : FinitePOVM ιB ({t // t ∈ T} ⊕ Y) where
  effect := Sum.elim (fun t => pureState (b t)) (fun y => compProj b T * M.effect y * compProj b T)
  positive := by
    rintro (t | y)
    · exact posSemidef_vecMulVec_self_star _
    · have := (M.positive y).conjTranspose_mul_mul_same (compProj b T)
      rwa [compProj_conjTranspose] at this
  normalized := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul, ← Finset.mul_sum, M.normalized,
      Matrix.mul_one, compProj_mul_self hb hT]
    rw [Finset.sum_coe_sort T (fun t => pureState (b t)), compProj]
    abel

omit [Fintype K] in
theorem re_trace_bobPOVM {b : K → ιB → ℂ} (hb : ∀ k, star (b k) ⬝ᵥ b k = 1) {T : Finset K}
    (hT : ∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0) {Y : Type} [Fintype Y]
    (M : FinitePOVM ιB Y) (k : K) (y' : {t // t ∈ T} ⊕ Y) :
    (trace ((bobPOVM hb hT M).effect y' * pureState (b k))).re =
      Sum.elim (fun t : {t // t ∈ T} => if (t : K) = k then 1 else 0)
        (fun y => if k ∈ T then 0 else (trace (M.effect y * pureState (b k))).re) y' := by
  rcases y' with t | y
  · show (trace (pureState (b t) * pureState (b k))).re = _
    rw [trace_mul_pureState_eq, pureState_mulVec, dotProduct_smul, smul_eq_mul,
      dot_of_mem hb hT t t.2 k]
    by_cases h : (t : K) = k
    · subst h; simp [hb]
    · simp [h]
  · show (trace (compProj b T * M.effect y * compProj b T * pureState (b k))).re = _
    have h := star_mulVec_dot_mulVec (compProj b T) (M.effect y) (b k)
    rw [compProj_conjTranspose] at h
    rw [trace_mul_pureState_eq, ← h, compProj_mulVec hb hT]
    split_ifs with hk
    · simp
    · simp [trace_mul_pureState_eq]

/-- **The LOSCC strategy of `thm:C2-Cd-LOSCC`**: Alice measures an orthonormal basis `r` of
`ℂ²`; Bob measures `|b_t⟩⟨b_t|` for the labels `t ∈ T` (whose states are orthogonal to all
others) and `Π M_y Π` on the rest; each outputs `t`, or `g x y`. It succeeds perfectly if every
`|a_s⟩` with `s ∉ T` lies along `r_{θ s}` and `(M, g)` identifies `|b_s⟩` given `θ s`. -/
theorem losccDistinguishable_of_structure {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    {r : Fin 2 → Fin 2 → ℂ} (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0)
    (T : Finset K) (hT : ∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0) (θ : K → Fin 2)
    (hθ : ∀ s ∉ T, ‖star (r (θ s)) ⬝ᵥ a s‖ = 1) {Y : Type} [Fintype Y] (M : FinitePOVM ιB Y)
    (g : Fin 2 → Y → K)
    (hg : ∀ s ∉ T, ∑ y, (if g (θ s) y = s then 1 else 0) *
      (trace (M.effect y * pureState (b s))).re = 1) :
    LOSCCDistinguishable a b := by
  let g' : Fin 2 → {t // t ∈ T} ⊕ Y → K := fun x => Sum.elim (fun t => (t : K)) (g x)
  have hW := basisRows_isometry hr
  refine ⟨Unit, ιB, Fin 2, {t // t ∈ T} ⊕ Y, Unit, Unit, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (classicalLOSCC (bobPOVM hb hT M) g').precompA (basisRows r) hW, fun k => ?_⟩
  rw [LOSCCStrategy.prob_precompA, classicalLOSCC_prob_general]
  simp only [basisRows_mulVec]
  have hc := sum_norm_sq_of_orthonormal_two hr (ha k)
  have hinner : ∀ x, ∑ y', (if g' x y' = k then (1 : ℝ) else 0) *
      (trace ((bobPOVM hb hT M).effect y' * pureState (b k))).re =
      if k ∈ T then 1 else ∑ y, (if g x y = k then 1 else 0) *
        (trace (M.effect y * pureState (b k))).re := by
    intro x
    simp only [re_trace_bobPOVM hb hT M k, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      g']
    split_ifs with hk
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : {t // t ∈ T})]
      · simp
      · intro t _ htk
        have : (t : K) ≠ k := fun h => htk (Subtype.ext h)
        simp [this]
      · simp
    · have h0 : ∀ t : {t // t ∈ T}, (t : K) ≠ k := fun t h => hk (h ▸ t.2)
      simp only [h0, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr rfl fun y _ => by by_cases h : g x y = k <;> simp [h]
  simp only [hinner]
  split_ifs with hk
  · simpa using hc
  · have hpair : ∀ x y : Fin 2, x ≠ y → ∀ f : Fin 2 → ℝ, ∑ z, f z = f x + f y := by
      intro x y hxy f
      rw [Fin.sum_univ_two]
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · rfl
      · exact add_comm _ _
      · exact absurd rfl hxy
    rw [Finset.sum_eq_single (θ k)]
    · rw [hθ k hk, one_pow, one_mul, hg k hk]
    · intro x _ hx
      have h2 := hpair x (θ k) hx (fun z => ‖star (r z) ⬝ᵥ a k‖ ^ 2)
      rw [hc, hθ k hk] at h2
      have : ‖star (r x) ⬝ᵥ a k‖ ^ 2 = 0 := by linarith
      rw [this, zero_mul]
    · simp

end Construction

/-! ### The main reduction -/

section Main

variable {K ιB : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype ιB] [DecidableEq ιB]

theorem orthonormal_pair {u v : Fin 2 → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = 0) :
    ∀ x y, star (![u, v] x) ⬝ᵥ ![u, v] y = if x = y then 1 else 0 := by
  have hvu : star v ⬝ᵥ u = 0 := by rw [star_dotProduct, huv, star_zero]
  intro x y
  fin_cases x <;> fin_cases y <;> simp [hu, hv, huv, hvu]

/-- **The structure forced by perfect LOSQC discrimination when Alice holds a qubit**
(`lem:dim-reduc-part-1` with `lem:C2-Cd-LOSQC-to-LOSCC-reduction`): for a globally orthogonal
product set `{|a_k⟩|b_k⟩} ⊂ ℂ² ⊗ ℂ^d` perfectly distinguishable by LOSQC there are an orthonormal
basis `r` of `ℂ²`, a set `T` of labels whose Bob states are orthogonal to all others, labels
`θ s ∈ {0, 1}` with `|a_s⟩ ∥ r_{θ s}` for `s ∉ T`, and a measurement `M` with a decoder `g`
identifying `|b_s⟩` from `θ s` (the classical broadcasting of the orthogonality of
`{|b_s⟩ : θ s = θ}`). -/
theorem qubit_structure_of_losqc {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (hGOP : ∀ k l, k ≠ l → (star (a k) ⬝ᵥ a l) * (star (b k) ⬝ᵥ b l) = 0)
    (h : LOSQCDistinguishable a b) :
    ∃ (r : Fin 2 → Fin 2 → ℂ) (T : Finset K) (θ : K → Fin 2) (Y : Type) (_ : Fintype Y)
      (M : FinitePOVM ιB Y) (g : Fin 2 → Y → K),
      (∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0) ∧
      (∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0) ∧
      (∀ s ∉ T, ‖star (r (θ s)) ⬝ᵥ a s‖ = 1) ∧
      (∀ s ∉ T, ∑ y, (if g (θ s) y = s then 1 else 0) *
        (trace (M.effect y * pureState (b s))).re = 1) := by
  obtain ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, hS⟩ := h
  -- `T`: labels whose Bob state is orthogonal to all others
  set T : Finset K := Finset.univ.filter (fun t => ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0)
  have hT : ∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0 :=
    fun t ht => (Finset.mem_filter.mp ht).2
  have hnT : ∀ s ∉ T, ∃ l, l ≠ s ∧ star (b s) ⬝ᵥ b l ≠ 0 := by
    intro s hs
    by_contra hc
    push Not at hc
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have horth : ∀ s l, l ≠ s → star (b s) ⬝ᵥ b l ≠ 0 → star (a s) ⬝ᵥ a l = 0 :=
    fun s l hls hbl => (mul_eq_zero.mp (hGOP s l (Ne.symm hls))).resolve_right hbl
  by_cases hS0 : ∃ s, s ∉ T
  · obtain ⟨s₀, hs₀⟩ := hS0
    obtain ⟨l₀, hl₀, hbl₀⟩ := hnT s₀ hs₀
    set r : Fin 2 → Fin 2 → ℂ := ![a s₀, a l₀]
    have hr := orthonormal_pair (ha s₀) (ha l₀) (horth s₀ l₀ hl₀ hbl₀)
    -- Alice broadcasts the basis `r`
    have hX := (S.rootFidelity_eq_zero_of_perfect (Ne.symm hl₀) (ha s₀) (ha l₀) (hb s₀)
      (hb l₀) (hS s₀) (hS l₀) hbl₀).1
    -- so every Alice state outside `T` lies along `r₀` or `r₁`
    have hdir : ∀ s ∉ T, star (r 0) ⬝ᵥ a s = 0 ∨ star (r 1) ⬝ᵥ a s = 0 := by
      intro s hs
      obtain ⟨l, hl, hbl⟩ := hnT s hs
      by_contra hcon
      push Not at hcon
      have hq := orthonormal_pair (ha s) (ha l) (horth s l hl hbl)
      have hY := (S.rootFidelity_eq_zero_of_perfect (Ne.symm hl) (ha s) (ha l) (hb s) (hb l)
        (hS s) (hS l) hbl).2
      exact qubit_two_bases_no_go S.U_isometry hr hq hcon.1 hcon.2 hX hY
    set θ : K → Fin 2 := fun s => if star (r 1) ⬝ᵥ a s = 0 then 0 else 1
    have hθ0 : ∀ s, star (r 1) ⬝ᵥ a s = 0 → θ s = 0 := fun s h =>
      ite_eq_left_iff.mpr fun h' => absurd h h'
    have hθ1 : ∀ s, star (r 1) ⬝ᵥ a s ≠ 0 → θ s = 1 := fun s h =>
      ite_eq_right_iff.mpr fun h' => absurd h' h
    have hθ : ∀ s ∉ T, ‖star (r (θ s)) ⬝ᵥ a s‖ = 1 := by
      intro s hs
      have hc := sum_norm_sq_of_orthonormal_two hr (ha s)
      rw [Fin.sum_univ_two] at hc
      have hn := norm_nonneg (star (r (θ s)) ⬝ᵥ a s)
      by_cases h1 : star (r 1) ⬝ᵥ a s = 0
      · rw [h1, norm_zero] at hc
        rw [hθ0 s h1] at hn ⊢
        nlinarith
      · rw [(hdir s hs).resolve_right h1, norm_zero] at hc
        rw [hθ1 s h1] at hn ⊢
        nlinarith
    have hal : ∀ s ∉ T, a s = (star (r (θ s)) ⬝ᵥ a s) • r (θ s) := by
      intro s hs
      conv_lhs => rw [eq_sum_of_orthonormal_two hr (a s)]
      rw [Fin.sum_univ_two]
      by_cases h1 : star (r 1) ⬝ᵥ a s = 0
      · rw [h1, zero_smul, add_zero, hθ0 s h1]
      · rw [(hdir s hs).resolve_right h1, zero_smul, zero_add, hθ1 s h1]
    -- the LOSQC strategy for the sub-ensemble `{|θ s⟩|b_s⟩}`
    let f : K → {k // k ∉ T} := fun k => if h : k ∉ T then ⟨k, h⟩ else ⟨s₀, hs₀⟩
    have hWiso : IsIsometry (basisRows r)ᴴ := by
      unfold IsIsometry
      rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp (basisRows_isometry hr)
    have hWe : ∀ x, (basisRows r)ᴴ *ᵥ Pi.single x 1 = r x := by
      intro x
      funext i
      simp [basisRows, mulVec, dotProduct, conjTranspose_apply, Pi.single_apply]
    let S' := (S.precompA (basisRows r)ᴴ hWiso).map f
    have hS' : ∀ s : {k // k ∉ T}, S'.prob (Pi.single (θ s) 1) (b s) s = 1 := by
      intro s
      have h1 : S.prob (a s) (b s) s = 1 := hS s
      rw [hal s s.2, LOSQCStrategy.prob_smul, hθ s s.2, one_pow, one_mul] at h1
      have h2 := (S.precompA (basisRows r)ᴴ hWiso).prob_le_map f (Pi.single (θ s) 1) (b s) s
      rw [LOSQCStrategy.prob_precompA, hWe, h1] at h2
      have hfs : f s = s := by simp [f, s.2]
      rw [hfs] at h2
      exact le_antisymm (S'.prob_le_one (star_single_dot _) (hb s) s) h2
    obtain ⟨Y, _, M, g, hg⟩ := exists_det_of_losqc (by simp) (fun s : {k // k ∉ T} => θ s)
      (fun s => hb s) ⟨A₀, B₁, B₀, A₁, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S', hS'⟩
    refine ⟨r, T, θ, Y, inferInstance, M, fun x y => (g x y : K), hr, hT, hθ, fun s hs => ?_⟩
    have := hg ⟨s, hs⟩
    simpa [Subtype.ext_iff] using this
  · push Not at hS0
    exact ⟨![Pi.single 0 1, Pi.single 1 1], T, fun _ => 0, Unit, inferInstance,
      trivialPOVM (ι := ιB), fun _ _ => Classical.arbitrary K,
      orthonormal_pair (star_single_dot 0) (star_single_dot 1)
        (by simp [dotProduct, Pi.single_apply]),
      hT, fun s hs => absurd (hS0 s) hs, fun s hs => absurd (hS0 s) hs⟩

/-- **Perfect LOSQC implies perfect LOSCC when Alice holds a qubit**. -/
theorem qubit_losccDistinguishable_of_losqc {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (hGOP : ∀ k l, k ≠ l → (star (a k) ⬝ᵥ a l) * (star (b k) ⬝ᵥ b l) = 0)
    (h : LOSQCDistinguishable a b) : LOSCCDistinguishable a b := by
  obtain ⟨r, T, θ, Y, _, M, g, hr, hT, hθ, hg⟩ := qubit_structure_of_losqc ha hb hGOP h
  exact losccDistinguishable_of_structure ha hb hr T hT θ hθ M g hg

/-- **`thm:C2-Cd-LOSCC`**: a globally orthogonal product set in `ℂ² ⊗ ℂ^d` is perfectly
distinguishable by LOSCC iff it is perfectly distinguishable by LOSQC. -/
theorem qubit_loscc_iff_losqc {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (hGOP : ∀ k l, k ≠ l → (star (a k) ⬝ᵥ a l) * (star (b k) ⬝ᵥ b l) = 0) :
    LOSCCDistinguishable a b ↔ LOSQCDistinguishable a b :=
  ⟨losqcDistinguishable_of_loscc, qubit_losccDistinguishable_of_losqc ha hb hGOP⟩

end Main

end NLQC.Core.Broadcast
