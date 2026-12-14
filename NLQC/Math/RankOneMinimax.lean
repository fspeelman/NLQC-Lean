module

public import NLQC.Math.CosineSine
public import NLQC.Math.FiniteMinimax
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Minimax for a rank-one form minus a positive combination
-/

namespace NLQC.Math

open Matrix

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `tr(ρ a aᵀ) = aᵀ ρ a`. -/
theorem trace_mul_vecMulVec_self (ρ : Matrix n n ℝ) (a : n → ℝ) :
    trace (ρ * vecMulVec a a) = a ⬝ᵥ ρ *ᵥ a := by
  simp only [trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- If `A O = O diag(μ)` with `Oᵀ O = 1`, then `tr(ρ A) = ∑ₖ μₖ oₖᵀ ρ oₖ` (`oₖ` the columns). -/
theorem trace_mul_eq_sum_eigen {A O ρ : Matrix n n ℝ} {μ : n → ℝ} (hO : Oᵀ * O = 1)
    (hA : A * O = O * diagonal μ) :
    trace (ρ * A) = ∑ k, μ k * ((fun i => O i k) ⬝ᵥ ρ *ᵥ fun i => O i k) := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have h1 : trace (ρ * A) = trace (Oᵀ * ρ * O * diagonal μ) := by
    calc trace (ρ * A) = trace (ρ * A * (O * Oᵀ)) := by rw [hO', Matrix.mul_one]
      _ = trace (ρ * A * O * Oᵀ) := by rw [Matrix.mul_assoc (ρ * A)]
      _ = trace (Oᵀ * (ρ * A * O)) := trace_mul_comm _ _
      _ = trace (Oᵀ * ρ * O * diagonal μ) := by
          rw [Matrix.mul_assoc ρ A O, hA]; simp only [Matrix.mul_assoc]
  rw [h1, trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, mul_diagonal, mul_comm]
  congr 1
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq n] in
theorem dotProduct_mulVec_vecMulVec (a w : n → ℝ) :
    w ⬝ᵥ vecMulVec a a *ᵥ w = (a ⬝ᵥ w) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem col_dotProduct_col_self {O : Matrix n n ℝ} (hO : Oᵀ * O = 1) (i : n) :
    (fun k => O k i) ⬝ᵥ (fun k => O k i) = 1 := by
  have := congrFun (congrFun hO i) i
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using this

theorem col_dotProduct_col_ne {O : Matrix n n ℝ} (hO : Oᵀ * O = 1) {i j : n} (hij : i ≠ j) :
    (fun k => O k i) ⬝ᵥ (fun k => O k j) = 0 := by
  have := congrFun (congrFun hO i) j
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, hij] using this

theorem mulVec_col_of_mul_eq {A O : Matrix n n ℝ} {μ : n → ℝ} (hA : A * O = O * diagonal μ)
    (k : n) : A *ᵥ (fun i => O i k) = μ k • fun i => O i k := by
  funext l
  have := congrFun (congrFun hA l) k
  rw [mul_diagonal, Matrix.mul_apply] at this
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this, mul_comm]

theorem sum_col_dotProduct_sq {O : Matrix n n ℝ} (hO : Oᵀ * O = 1) (w : n → ℝ) :
    ∑ k, ((fun i => O i k) ⬝ᵥ w) ^ 2 = w ⬝ᵥ w := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have h : ∀ i j, ∑ k, O i k * O j k = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hO' i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ k, ((fun i => O i k) ⬝ᵥ w) ^ 2 =
      ∑ k, ∑ i, ∑ j, O i k * O j k * (w i * w j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, (∑ k, O i k * O j k) * (w i * w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = w ⬝ᵥ w := by simp [h, dotProduct]

end Spectral

section RankOne

variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

/-- The symmetric matrix `u uᵀ - ∑ₓ pₓ vₓ vₓᵀ`. -/
def rankOneSub (u : n → ℝ) (v : X → n → ℝ) (p : X → ℝ) : Matrix n n ℝ :=
  vecMulVec u u - ∑ x, p x • vecMulVec (v x) (v x)

omit [Fintype n] [DecidableEq n] in
theorem rankOneSub_transpose (u : n → ℝ) (v : X → n → ℝ) (p : X → ℝ) :
    (rankOneSub u v p)ᵀ = rankOneSub u v p := by
  simp only [rankOneSub, transpose_sub, transpose_sum, transpose_smul, transpose_vecMulVec]

omit [DecidableEq n] in
theorem trace_mul_rankOneSub (ρ : Matrix n n ℝ) (u : n → ℝ) (v : X → n → ℝ) (p : X → ℝ) :
    trace (ρ * rankOneSub u v p) =
      u ⬝ᵥ ρ *ᵥ u - ∑ x, p x * (v x ⬝ᵥ ρ *ᵥ v x) := by
  simp only [rankOneSub, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_smul, trace_sub, trace_sum,
    trace_smul, trace_mul_vecMulVec_self, smul_eq_mul]

omit [DecidableEq n] in
theorem quad_rankOneSub (u : n → ℝ) (v : X → n → ℝ) (p : X → ℝ) (w : n → ℝ) :
    w ⬝ᵥ rankOneSub u v p *ᵥ w = (u ⬝ᵥ w) ^ 2 - ∑ x, p x * (v x ⬝ᵥ w) ^ 2 := by
  simp only [rankOneSub, sub_mulVec, Matrix.sum_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_vecMulVec]

/-- **At most one positive eigenvalue**: if `A_p O = O diag(μ)` with `Oᵀ O = 1` and `p ≥ 0`,
two distinct indices cannot both have `μ > 0`. -/
theorem rankOneSub_pos_unique {u : n → ℝ} {v : X → n → ℝ} {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {O : Matrix n n ℝ} {μ : n → ℝ} (hO : Oᵀ * O = 1)
    (hA : rankOneSub u v p * O = O * diagonal μ) {i j : n} (hi : 0 < μ i) (hj : 0 < μ j) :
    i = j := by
  by_contra hij
  set o : n → n → ℝ := fun k l => O l k
  have hoo : ∀ k, o k ⬝ᵥ o k = 1 := col_dotProduct_col_self hO
  have hoo' : ∀ {k l}, k ≠ l → o k ⬝ᵥ o l = 0 := fun h => col_dotProduct_col_ne hO h
  have hAo : ∀ k, rankOneSub u v p *ᵥ o k = μ k • o k := mulVec_col_of_mul_eq hA
  have hneg : ∀ w, u ⬝ᵥ w = 0 → w ⬝ᵥ rankOneSub u v p *ᵥ w ≤ 0 := by
    intro w hw
    rw [quad_rankOneSub, hw]
    have : 0 ≤ ∑ x, p x * (v x ⬝ᵥ w) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
    nlinarith
  set a := u ⬝ᵥ o i
  set b := u ⬝ᵥ o j
  set w : n → ℝ := b • o i - a • o j
  have huw : u ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, b]; ring
  have hquad : w ⬝ᵥ rankOneSub u v p *ᵥ w = b ^ 2 * μ i + a ^ 2 * μ j := by
    simp only [w, mulVec_sub, mulVec_smul, hAo, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hoo, hoo' hij, hoo' (Ne.symm hij)]
    ring
  have h1 := hneg w huw
  rw [hquad] at h1
  have h3 : a ^ 2 * μ j ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg b) hi.le]
  have h4 : a ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc hj]
  have ha : a = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg a))
  have hdiag : o i ⬝ᵥ rankOneSub u v p *ᵥ o i = μ i := by
    rw [hAo, dotProduct_smul, hoo, smul_eq_mul, mul_one]
  have h2 := hneg (o i) ha
  linarith

/-- With at most one positive eigenvalue, the positive part is at most any common upper bound
`m ≥ 0` of the eigenvalues. -/
theorem sum_max_eigen_le {u : n → ℝ} {v : X → n → ℝ} {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {O : Matrix n n ℝ} {μ : n → ℝ} (hO : Oᵀ * O = 1)
    (hA : rankOneSub u v p * O = O * diagonal μ) {m : ℝ} (hm : 0 ≤ m) (hμ : ∀ k, μ k ≤ m) :
    ∑ k, max (μ k) 0 ≤ m := by
  by_cases hpos : ∃ k, 0 < μ k
  · obtain ⟨k, hk⟩ := hpos
    rw [Finset.sum_eq_single k]
    · exact max_le (hμ k) hm
    · intro l _ hl
      refine max_eq_right ?_
      by_contra h
      exact hl (rankOneSub_pos_unique hp hO hA (lt_of_not_ge h) hk)
    · simp
  · push Not at hpos
    rw [Finset.sum_eq_zero fun k _ => max_eq_right (hpos k)]
    exact hm

end RankOne

section States

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real density matrices: symmetric, positive semidefinite, trace one. -/
def realStates (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  {ρ | ρᵀ = ρ ∧ (∀ w, 0 ≤ w ⬝ᵥ ρ *ᵥ w) ∧ trace ρ = 1}

omit [DecidableEq n] in
theorem convex_realStates : Convex ℝ (realStates n) := by
  rintro ρ ⟨hs, hp, ht⟩ σ ⟨hs', hp', ht'⟩ a b ha hb hab
  refine ⟨?_, fun w => ?_, ?_⟩
  · rw [transpose_add, transpose_smul, transpose_smul, hs, hs']
  · simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp w)) (mul_nonneg hb (hp' w))
  · rw [trace_add, trace_smul, trace_smul, ht, ht', smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      hab]

omit [DecidableEq n] in
theorem continuous_quad (a : n → ℝ) : Continuous fun ρ : Matrix n n ℝ => a ⬝ᵥ ρ *ᵥ a := by
  simp only [dotProduct, mulVec]
  fun_prop

omit [DecidableEq n] in
theorem isCompact_realStates : IsCompact (realStates n) := by
  classical
  have hsub : realStates n ⊆
      (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 :
        Set (n → n → ℝ)) := by
    rintro ρ ⟨hs, hp, ht⟩ i _ j _
    have hsym : ρ j i = ρ i j := by
      have := congrFun (congrFun hs i) j
      simpa using this
    have hdiag : ∀ k, 0 ≤ ρ k k := fun k => by
      have := hp (Pi.single k 1)
      simpa [dotProduct, mulVec, Pi.single_apply] using this
    have hle : ∀ k, ρ k k ≤ 1 := fun k => by
      rw [← ht, trace]
      exact Finset.single_le_sum (f := fun l => ρ l l) (fun l _ => hdiag l) (Finset.mem_univ k)
    by_cases hij : i = j
    · subst hij
      exact ⟨by linarith [hdiag i], hle i⟩
    have hq : ∀ s : ℝ, (Pi.single i 1 + s • Pi.single j 1 : n → ℝ) ⬝ᵥ
        ρ *ᵥ (Pi.single i 1 + s • Pi.single j 1) = ρ i i + 2 * s * ρ i j + s ^ 2 * ρ j j := by
      intro s
      simp only [mulVec_add, mulVec_smul, mulVec_single_one, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, single_one_dotProduct, smul_eq_mul, col_apply, hsym]
      ring
    have h1 := hp (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
    have h2 := hp (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
    rw [hq] at h1 h2
    have := hle i
    have := hle j
    constructor <;> nlinarith
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    ?_ hsub
  have h1 : IsClosed {ρ : Matrix n n ℝ | ρᵀ = ρ} :=
    isClosed_eq (Continuous.matrix_transpose continuous_id) continuous_id
  have h2 : IsClosed {ρ : Matrix n n ℝ | ∀ w, 0 ≤ w ⬝ᵥ ρ *ᵥ w} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_quad w)
  have h3 : IsClosed {ρ : Matrix n n ℝ | trace ρ = 1} :=
    isClosed_eq (Continuous.matrix_trace continuous_id) continuous_const
  have : realStates n = {ρ : Matrix n n ℝ | ρᵀ = ρ} ∩ {ρ | ∀ w, 0 ≤ w ⬝ᵥ ρ *ᵥ w} ∩
      {ρ | trace ρ = 1} := by
    ext ρ; simp [realStates, and_assoc]
  rw [this]
  exact (h1.inter h2).inter h3

omit [DecidableEq n] in
theorem vecMulVec_mem_realStates {w : n → ℝ} (hw : w ⬝ᵥ w = 1) :
    vecMulVec w w ∈ realStates n := by
  refine ⟨transpose_vecMulVec w w, fun y => ?_, ?_⟩
  · rw [dotProduct_mulVec_vecMulVec]; exact sq_nonneg _
  · rw [trace_vecMulVec, hw]

omit [DecidableEq n] in
theorem quad_vecMulVec (w a : n → ℝ) : a ⬝ᵥ vecMulVec w w *ᵥ a = (w ⬝ᵥ a) ^ 2 :=
  dotProduct_mulVec_vecMulVec w a

/-- The spectral form of a real state. -/
theorem exists_spectral_realState {ρ : Matrix n n ℝ} (hρ : ρ ∈ realStates n) :
    ∃ (F : Matrix n n ℝ) (lam : n → ℝ), Fᵀ * F = 1 ∧ ρ * F = F * diagonal lam ∧
      (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧
      ∀ a, a ⬝ᵥ ρ *ᵥ a = ∑ k, lam k * ((fun i => F i k) ⬝ᵥ a) ^ 2 := by
  obtain ⟨hs, hp, ht⟩ := hρ
  obtain ⟨F, lam, hF, hρF⟩ := exists_orthogonal_mul_eq_mul_diagonal hs
  have hcol : ∀ k, ρ *ᵥ (fun i => F i k) = lam k • fun i => F i k := mulVec_col_of_mul_eq hρF
  have hFF := col_dotProduct_col_self hF
  have hquad : ∀ a, a ⬝ᵥ ρ *ᵥ a = ∑ k, lam k * ((fun i => F i k) ⬝ᵥ a) ^ 2 := by
    intro a
    have h := trace_mul_eq_sum_eigen (ρ := vecMulVec a a) hF hρF
    rw [← trace_mul_comm, trace_mul_vecMulVec_self] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [quad_vecMulVec, dotProduct_comm]
  refine ⟨F, lam, hF, hρF, fun k => ?_, ?_, hquad⟩
  · have h := hp (fun i => F i k)
    rw [hcol, dotProduct_smul, hFF, smul_eq_mul, mul_one] at h
    exact h
  · have h := trace_mul_eq_sum_eigen (ρ := 1) hF hρF
    rw [Matrix.one_mul, ht] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_mulVec, hFF, mul_one]

end States

section Duality

variable {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]

/-- **Strong duality with pure tests** for `u uᵀ - ∑ₓ pₓ vₓ vₓᵀ`: if every unit vector `w`
has some `x` with `(u·w)² - (vₓ·w)² ≤ c` (`c ≥ 0`), then one probability vector `p` gives
`(u·w)² - ∑ₓ pₓ (vₓ·w)² ≤ c` for all unit `w`. -/
theorem exists_simplex_sq_sub_le [Nonempty X] (u : n → ℝ) (v : X → n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ w : n → ℝ, w ⬝ᵥ w = 1 → ∃ x, (u ⬝ᵥ w) ^ 2 - (v x ⬝ᵥ w) ^ 2 ≤ c) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ w : n → ℝ, w ⬝ᵥ w = 1 → (u ⬝ᵥ w) ^ 2 - ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤ c := by
  classical
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨fun _ => (Fintype.card X : ℝ)⁻¹, fun _ => by positivity, ?_, fun w hw => ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
    · simp [dotProduct] at hw
  -- the payoff of a mixed test and its minimum over `x`
  set pay : Matrix n n ℝ → X → ℝ := fun ρ x => u ⬝ᵥ ρ *ᵥ u - v x ⬝ᵥ ρ *ᵥ v x
  set g : Matrix n n ℝ → ℝ := fun ρ => Finset.univ.inf' Finset.univ_nonempty (pay ρ)
  have hg : Continuous g := by
    refine Continuous.finset_inf'_apply Finset.univ_nonempty fun x _ => ?_
    exact (continuous_quad u).sub (continuous_quad (v x))
  obtain ⟨w₀⟩ : Nonempty (n → ℝ) := inferInstance
  have hne : (realStates n).Nonempty := by
    obtain ⟨k⟩ := hn
    exact ⟨_, vecMulVec_mem_realStates (w := Pi.single k 1) (by simp)⟩
  obtain ⟨ρs, hρs, hmax⟩ := isCompact_realStates.exists_isMaxOn hne hg.continuousOn
  set m := g ρs
  -- the finite minimax step over mixed tests
  set L : Matrix n n ℝ →ₗ[ℝ] (X → ℝ) :=
    { toFun := pay
      map_add' := fun ρ σ => by
        funext x; simp only [pay, add_mulVec, dotProduct_add, Pi.add_apply]; ring
      map_smul' := fun t ρ => by
        funext x
        simp only [pay, smul_mulVec, dotProduct_smul, smul_eq_mul, Pi.smul_apply,
          RingHom.id_apply]
        ring }
  have hconv : Convex ℝ (L '' realStates n) := convex_realStates.linear_image L
  obtain ⟨p, hp0, hp1, hpS⟩ := exists_simplex_le_of_convex (L '' realStates n) hconv m
    (by
      rintro _ ⟨ρ, hρ, rfl⟩
      obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (pay ρ)
      exact ⟨x, by show pay ρ x ≤ m; rw [← hx]; exact hmax hρ⟩)
  have hpρ : ∀ ρ ∈ realStates n, trace (ρ * rankOneSub u v p) ≤ m := by
    intro ρ hρ
    have := hpS _ ⟨ρ, hρ, rfl⟩
    rw [trace_mul_rankOneSub]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, pay, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp1, one_mul] at this
    exact this
  have hpw : ∀ w : n → ℝ, w ⬝ᵥ w = 1 → (u ⬝ᵥ w) ^ 2 - ∑ x, p x * (v x ⬝ᵥ w) ^ 2 ≤ m := by
    intro w hw
    have := hpρ _ (vecMulVec_mem_realStates hw)
    rw [trace_mul_rankOneSub, quad_vecMulVec, show (∑ x, p x * (v x ⬝ᵥ vecMulVec w w *ᵥ v x)) =
      ∑ x, p x * (v x ⬝ᵥ w) ^ 2 from Finset.sum_congr rfl fun x _ => by
        rw [quad_vecMulVec, dotProduct_comm]] at this
    rwa [dotProduct_comm w u] at this
  refine ⟨p, hp0, hp1, fun w hw => (hpw w hw).trans ?_⟩
  -- it remains to show `m ≤ c`; the maximizing state is pure
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans hc
  obtain ⟨O, μ, hO, hA⟩ := exists_orthogonal_mul_eq_mul_diagonal (rankOneSub_transpose u v p)
  have hOO := col_dotProduct_col_self hO
  have hμm : ∀ k, μ k ≤ m := by
    intro k
    have h1 := hpρ _ (vecMulVec_mem_realStates (w := fun i => O i k) (hOO k))
    rw [trace_mul_eq_sum_eigen hO hA, Finset.sum_eq_single k] at h1
    · rwa [quad_vecMulVec, hOO, one_pow, mul_one] at h1
    · intro l _ hl
      rw [quad_vecMulVec, col_dotProduct_col_ne hO (Ne.symm hl)]; ring
    · simp
  have hpos := sum_max_eigen_le hp0 hO hA hm.le hμm
  obtain ⟨F, lam, hF, -, hlam0, hlam1, hquad⟩ := exists_spectral_realState hρs
  -- `s` = top eigenvalue of the maximizer
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ lam Finset.univ_nonempty
  set s := lam k₀
  have hFsum := sum_col_dotProduct_sq hF
  have hρle : ∀ a, a ⬝ᵥ ρs *ᵥ a ≤ s * (a ⬝ᵥ a) := by
    intro a
    rw [hquad, ← hFsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hk₀ k (Finset.mem_univ k)) (sq_nonneg _)
  have hms : m ≤ s * m := by
    have h1 : m ≤ trace (ρs * rankOneSub u v p) := by
      rw [trace_mul_rankOneSub]
      have hle : ∀ x, m ≤ pay ρs x := fun x => Finset.inf'_le _ (Finset.mem_univ x)
      calc m = ∑ x, p x * m := by rw [← Finset.sum_mul, hp1, one_mul]
        _ ≤ ∑ x, p x * pay ρs x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hp0 x)
        _ = _ := by
            simp only [pay, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    rw [trace_mul_eq_sum_eigen hO hA] at h1
    have hs0 : 0 ≤ s := hlam0 k₀
    calc m ≤ ∑ k, μ k * ((fun i => O i k) ⬝ᵥ ρs *ᵥ fun i => O i k) := h1
      _ ≤ ∑ k, max (μ k) 0 * s := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hq0 : 0 ≤ (fun i => O i k) ⬝ᵥ ρs *ᵥ fun i => O i k := hρs.2.1 _
          have hq1 : (fun i => O i k) ⬝ᵥ ρs *ᵥ (fun i => O i k) ≤ s := by
            have := hρle (fun i => O i k)
            rwa [hOO, mul_one] at this
          rcases le_or_gt (μ k) 0 with hμ | hμ
          · rw [max_eq_right hμ, zero_mul]
            exact mul_nonpos_of_nonpos_of_nonneg hμ hq0
          · rw [max_eq_left hμ.le]
            exact mul_le_mul_of_nonneg_left hq1 hμ.le
      _ = s * ∑ k, max (μ k) 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ s * m := mul_le_mul_of_nonneg_left hpos hs0
  have hs1 : 1 ≤ s := by
    by_contra hlt
    push Not at hlt
    nlinarith
  -- `s = 1` forces `ρs = f fᵀ`
  have hother : ∀ k, k ≠ k₀ → lam k = 0 := by
    intro k hk
    have hsum : ∑ k, lam k = lam k₀ + ∑ l ∈ Finset.univ.erase k₀, lam l :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
    have hrest : ∑ l ∈ Finset.univ.erase k₀, lam l = 0 := by
      have hle : s ≤ 1 := by
        rw [← hlam1]
        exact Finset.single_le_sum (f := lam) (fun l _ => hlam0 l) (Finset.mem_univ k₀)
      have h0 : 0 ≤ ∑ l ∈ Finset.univ.erase k₀, lam l := Finset.sum_nonneg fun l _ => hlam0 l
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hlam0 l).mp hrest k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hlamk : lam k₀ = 1 := by
    have hsum : ∑ k, lam k = lam k₀ := by
      rw [Finset.sum_eq_single k₀ (fun k _ hk => hother k hk) (by simp)]
    linarith
  set f : n → ℝ := fun i => F i k₀
  have hpure : ∀ a, a ⬝ᵥ ρs *ᵥ a = (f ⬝ᵥ a) ^ 2 := by
    intro a
    rw [hquad, Finset.sum_eq_single k₀ (fun k _ hk => by rw [hother k hk, zero_mul]) (by simp),
      hlamk, one_mul]
  have hf : f ⬝ᵥ f = 1 := col_dotProduct_col_self hF k₀
  obtain ⟨x, hx⟩ := h f hf
  calc m ≤ pay ρs x := Finset.inf'_le _ (Finset.mem_univ x)
    _ = (u ⬝ᵥ f) ^ 2 - (v x ⬝ᵥ f) ^ 2 := by
        simp only [pay, hpure, dotProduct_comm f]
    _ ≤ c := hx

end Duality

section TwoVectors

variable {n : Type*} [Fintype n]

/-- Bessel's inequality for an orthogonal pair, without normalization:
`P Q (P Q - Q A² - P B²) ≥ 0` with `P = a·a`, `Q = b·b`, `A = a·w`, `B = b·w`, `w·w = 1`. -/
theorem bessel_two {a b w : n → ℝ} (hab : a ⬝ᵥ b = 0) (hw : w ⬝ᵥ w = 1) :
    0 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) *
      ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (b ⬝ᵥ b) * (a ⬝ᵥ w) ^ 2 - (a ⬝ᵥ a) * (b ⬝ᵥ w) ^ 2) := by
  set z := ((a ⬝ᵥ a) * (b ⬝ᵥ b)) • w - ((b ⬝ᵥ b) * (a ⬝ᵥ w)) • a - ((a ⬝ᵥ a) * (b ⬝ᵥ w)) • b
  have hz0 : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have hz : z ⬝ᵥ z = (a ⬝ᵥ a) * (b ⬝ᵥ b) *
      ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (b ⬝ᵥ b) * (a ⬝ᵥ w) ^ 2 - (a ⬝ᵥ a) * (b ⬝ᵥ w) ^ 2) := by
    simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hw, hab, hba, dotProduct_comm w a, dotProduct_comm w b]
    ring
  rw [← hz]; exact hz0

/-- For unit vectors `u`, `v` and a unit `w`, `(u·w)² - (v·w)² ≤ √(1 - (u·v)²)`. -/
theorem sq_dot_sub_sq_dot_le {u v w : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) : (u ⬝ᵥ w) ^ 2 - (v ⬝ᵥ w) ^ 2 ≤ √(1 - (u ⬝ᵥ v) ^ 2) := by
  set γ := u ⬝ᵥ v
  set A := (u - v) ⬝ᵥ w
  set B := (u + v) ⬝ᵥ w
  set P := (u - v) ⬝ᵥ (u - v)
  set Q := (u + v) ⬝ᵥ (u + v)
  have hvu : v ⬝ᵥ u = γ := dotProduct_comm v u
  have hP : P = 2 - 2 * γ := by
    simp only [P, sub_dotProduct, dotProduct_sub, hu, hv, hvu]; ring
  have hQ : Q = 2 + 2 * γ := by
    simp only [Q, add_dotProduct, dotProduct_add, hu, hv, hvu]; ring
  have hab : (u - v) ⬝ᵥ (u + v) = 0 := by
    simp only [sub_dotProduct, dotProduct_add, hu, hv, hvu]; ring
  have hba : (u + v) ⬝ᵥ (u - v) = 0 := by rw [dotProduct_comm]; exact hab
  have hAB : (u ⬝ᵥ w) ^ 2 - (v ⬝ᵥ w) ^ 2 = A * B := by
    simp only [A, B, sub_dotProduct, add_dotProduct]; ring
  -- Bessel for the orthogonal pair `u - v`, `u + v`
  have hz0 : 0 ≤ P * Q * (P * Q - Q * A ^ 2 - P * B ^ 2) := bessel_two hab hw
  have hP0 : 0 ≤ P := by
    simp only [P, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hQ0 : 0 ≤ Q := by
    simp only [Q, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsq : √(1 - γ ^ 2) = √(P * Q) / 2 := by
    rw [hP, hQ, show (2 - 2 * γ) * (2 + 2 * γ) = 2 ^ 2 * (1 - γ ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  rw [hAB, hsq]
  rcases (mul_nonneg hP0 hQ0).eq_or_lt with hPQ | hPQ
  · -- degenerate: `u = ±v`
    rw [← hPQ, Real.sqrt_zero, zero_div]
    rcases mul_eq_zero.mp hPQ.symm with h0 | h0
    · have : u - v = 0 := dotProduct_self_eq_zero.mp h0
      have hA : A = 0 := by simp only [A, this, zero_dotProduct]
      rw [hA, zero_mul]
    · have : u + v = 0 := dotProduct_self_eq_zero.mp h0
      have hB : B = 0 := by simp only [B, this, zero_dotProduct]
      rw [hB, mul_zero]
  · have hbes : Q * A ^ 2 + P * B ^ 2 ≤ P * Q := by
      by_contra hc
      push Not at hc
      nlinarith
    have hs := Real.sq_sqrt (mul_nonneg hP0 hQ0)
    have hs0 := Real.sqrt_nonneg (P * Q)
    -- `2 |A B| √(PQ) ≤ Q A² + P B² ≤ P Q`
    have hamgm : 2 * (A * B) * √(P * Q) ≤ Q * A ^ 2 + P * B ^ 2 := by
      have hpq : √(P * Q) = √P * √Q := Real.sqrt_mul hP0 Q
      have h1 := Real.sq_sqrt hP0
      have h2 := Real.sq_sqrt hQ0
      rw [hpq]
      nlinarith [sq_nonneg (√Q * A - √P * B), Real.sqrt_nonneg P, Real.sqrt_nonneg Q]
    have hspos : 0 < √(P * Q) := Real.sqrt_pos.mpr hPQ
    have : 2 * (A * B) * √(P * Q) ≤ √(P * Q) * √(P * Q) := by
      rw [← sq, hs]; linarith
    have := le_of_mul_le_mul_right (by linarith : 2 * (A * B) * √(P * Q) ≤ √(P * Q) * √(P * Q))
      hspos
    linarith

/-- For an orthogonal pair `a`, `b` with `a·a = P > 0` and `b·b = Q > 0`, the unit vector
`w = a/√(2P) + b/√(2Q)` has `(a·w)(b·w) = √(PQ)/2`. -/
theorem exists_unit_mul_dot_eq {a b : n → ℝ} (hab : a ⬝ᵥ b = 0) (hP : 0 < a ⬝ᵥ a)
    (hQ : 0 < b ⬝ᵥ b) :
    ∃ w : n → ℝ, w ⬝ᵥ w = 1 ∧
      (a ⬝ᵥ w) * (b ⬝ᵥ w) = √(2 * (a ⬝ᵥ a)) * √(2 * (b ⬝ᵥ b)) / 4 := by
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  obtain ⟨x, hxd⟩ : ∃ x, x = √(2 * (a ⬝ᵥ a)) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = √(2 * (b ⬝ᵥ b)) := ⟨_, rfl⟩
  rw [← hxd, ← hyd]
  have hx : 0 < x := hxd ▸ Real.sqrt_pos.mpr (by linarith)
  have hy : 0 < y := hyd ▸ Real.sqrt_pos.mpr (by linarith)
  have hx2 : x ^ 2 = 2 * (a ⬝ᵥ a) := hxd ▸ Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 = 2 * (b ⬝ᵥ b) := hyd ▸ Real.sq_sqrt (by linarith)
  refine ⟨x⁻¹ • a + y⁻¹ • b, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hab, hba]
    field_simp
    nlinarith
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hab, hba]
    field_simp
    rw [show x ^ 3 * y ^ 3 = x * y * (x ^ 2 * y ^ 2) by ring, hx2, hy2]
    ring

/-- The bound `sq_dot_sub_sq_dot_le` is attained. -/
theorem exists_sq_dot_sub_sq_dot_eq {u v : n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∃ w : n → ℝ, w ⬝ᵥ w = 1 ∧ (u ⬝ᵥ w) ^ 2 - (v ⬝ᵥ w) ^ 2 = √(1 - (u ⬝ᵥ v) ^ 2) := by
  set γ := u ⬝ᵥ v
  have hvu : v ⬝ᵥ u = γ := dotProduct_comm v u
  have hP : (u - v) ⬝ᵥ (u - v) = 2 - 2 * γ := by
    simp only [sub_dotProduct, dotProduct_sub, hu, hv, hvu]; ring
  have hQ : (u + v) ⬝ᵥ (u + v) = 2 + 2 * γ := by
    simp only [add_dotProduct, dotProduct_add, hu, hv, hvu]; ring
  have hab : (u - v) ⬝ᵥ (u + v) = 0 := by
    simp only [sub_dotProduct, dotProduct_add, hu, hv, hvu]; ring
  have hP0 : 0 ≤ (u - v) ⬝ᵥ (u - v) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hQ0 : 0 ≤ (u + v) ⬝ᵥ (u + v) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases hP0.eq_or_lt with hP' | hP'
  · refine ⟨u, hu, ?_⟩
    have hγ : γ = 1 := by linarith
    rw [hu, hvu, hγ]; norm_num
  rcases hQ0.eq_or_lt with hQ' | hQ'
  · refine ⟨u, hu, ?_⟩
    have hγ : γ = -1 := by linarith
    rw [hu, hvu, hγ]; norm_num
  obtain ⟨w, hw, hwab⟩ := exists_unit_mul_dot_eq hab hP' hQ'
  refine ⟨w, hw, ?_⟩
  have hAB : (u ⬝ᵥ w) ^ 2 - (v ⬝ᵥ w) ^ 2 = ((u - v) ⬝ᵥ w) * ((u + v) ⬝ᵥ w) := by
    simp only [sub_dotProduct, add_dotProduct]; ring
  rw [hAB, hwab, hP, hQ, ← Real.sqrt_mul (by linarith),
    show 2 * (2 - 2 * γ) * (2 * (2 + 2 * γ)) = 4 ^ 2 * (1 - γ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  ring

end TwoVectors

section Cap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open InnerProductGeometry Real

/-- **The cap lemma.** For unit `u`, `u'` with `0 ≤ ⟪u, u'⟫ < C ≤ 1` there is a unit `v` with
`⟪u, v⟫ = C` such that every unit `y` with `⟪v, y⟫ ≥ C` satisfies `⟪u', y⟫ ≥ ⟪u, u'⟫`. -/
theorem inner_le_inner_of_cap {u u' : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) {C : ℝ}
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (ha0 : 0 ≤ inner ℝ u u') (haC : inner ℝ u u' < C) :
    ∃ v : E, ‖v‖ = 1 ∧ inner ℝ u v = C ∧
      ∀ y : E, ‖y‖ = 1 → C ≤ inner ℝ v y → inner ℝ u u' ≤ inner ℝ u' y := by
  set a := inner ℝ u u'
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hu'u' : inner ℝ u' u' = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu', one_pow]
  have ha1 : a < 1 := haC.trans_le hC1
  set r := u' - a • u
  have hr2 : ‖r‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, huu,
      hu'u', real_inner_comm u u', RCLike.conj_to_real]
    simp only [a]; ring
  have hr0 : 0 < ‖r‖ := by
    have : 0 < ‖r‖ ^ 2 := by rw [hr2]; nlinarith
    rcases (norm_nonneg r).eq_or_lt with h | h
    · rw [← h] at this; norm_num at this
    · exact h
  set b := ‖r‖
  set m := b⁻¹ • r
  have hum : inner ℝ u m = (0 : ℝ) := by
    simp only [m, r, inner_smul_right, inner_sub_right, inner_smul_right, huu]
    simp only [a]; ring
  have hmm : inner ℝ m m = (1 : ℝ) := by
    simp only [m, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      RCLike.conj_to_real]
    field_simp
    rfl
  have hu'eq : u' = a • u + b • m := by
    simp only [m, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, r]; abel
  set S := √(1 - C ^ 2)
  have hS2 : S ^ 2 = 1 - C ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb : b = √(1 - a ^ 2) := by
    rw [← hr2, Real.sqrt_sq (norm_nonneg r)]
  set v := C • u + S • m
  have hvv : inner ℝ v v = (1 : ℝ) := by
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huu, hmm,
      hum, real_inner_comm u m, RCLike.conj_to_real]
    nlinarith
  have hv : ‖v‖ = 1 := by
    have := real_inner_self_eq_norm_sq v
    rw [hvv] at this
    nlinarith [norm_nonneg v]
  have huv : inner ℝ u v = C := by
    simp only [v, inner_add_right, inner_smul_right, huu, hum]; ring
  have hu'v : inner ℝ u' v = a * C + b * S := by
    rw [hu'eq]
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huu, hmm,
      hum, real_inner_comm u m, RCLike.conj_to_real]
    ring
  refine ⟨v, hv, huv, fun y hy hvy => ?_⟩
  -- angles: `∠(u', v) = arccos a - arccos C` and `∠(v, y) ≤ arccos C`
  have ha' : -1 ≤ a := by linarith
  have hθ : arccos C ≤ arccos a := arccos_le_arccos haC.le
  have hcos : cos (arccos a - arccos C) = a * C + b * S := by
    rw [cos_sub, cos_arccos ha' ha1.le, cos_arccos (by linarith) hC1, sin_arccos, sin_arccos, hb]
  have h1 : angle u' v = arccos a - arccos C := by
    rw [angle, hu', hv, one_mul, div_one, hu'v, ← hcos,
      arccos_cos (by linarith) (by linarith [arccos_le_pi a, arccos_nonneg C])]
  have h2 : angle v y ≤ arccos C := by
    rw [angle, hv, hy, one_mul, div_one]
    exact arccos_le_arccos hvy
  have htri := angle_le_angle_add_angle u' v y
  have h3 : angle u' y ≤ arccos a := by linarith
  have h4 := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg u' y) (arccos_le_pi a) h3
  rw [cos_angle, hu', hy, one_mul, div_one, cos_arccos ha' ha1.le] at h4
  exact h4

end Cap

end NLQC.Math
