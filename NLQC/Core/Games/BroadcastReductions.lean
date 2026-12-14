module

public import NLQC.Core.Protocols.FidelityBounds
public import NLQC.Core.Protocols.LocalDiscrimination
public import NLQC.Core.Games.SeparableBroadcast

@[expose] public section

/-!
# Broadcasting values and LOSQC/LOSCC reductions
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder Kronecker

/-! ### Probabilities and values are at most one -/

section Values

variable {ι A B E Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype Θ] [Fintype I]

/-- `Re Tr(F† K F ρ) ≤ 1` for an isometry `F`, `K ≤ 1` and a density matrix `ρ`. -/
theorem re_trace_isometry_le_one {R : Type} [Fintype R] [DecidableEq R] {F : Matrix R ι ℂ}
    (hF : IsIsometry F) {K : Matrix R R ℂ} (hK : (1 - K).PosSemidef) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) : (trace (Fᴴ * K * F * ρ)).re ≤ 1 := by
  refine re_trace_mul_le_one hρ.1 hρ.2 ?_
  have : 1 - Fᴴ * K * F = Fᴴ * (1 - K) * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, show Fᴴ * F = 1 from hF]
  rw [this]
  exact hK.conjTranspose_mul_mul_same F

theorem one_sub_kron_one_psd {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {P : Matrix X X ℂ} (hP : (1 - P).PosSemidef) :
    (1 - P ⊗ₖ (1 : Matrix Y Y ℂ)).PosSemidef := by
  have : (1 - P) ⊗ₖ (1 : Matrix Y Y ℂ) = 1 - P ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [eq_sub_iff_add_eq, ← add_kronecker, sub_add_cancel, one_kronecker_one]
  rw [← this]
  exact hP.kronecker PosSemidef.one

theorem one_sub_one_kron_psd {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {Q : Matrix Y Y ℂ} (hQ : (1 - Q).PosSemidef) :
    (1 - (1 : Matrix X X ℂ) ⊗ₖ Q).PosSemidef := by
  have : (1 : Matrix X X ℂ) ⊗ₖ (1 - Q) = 1 - (1 : Matrix X X ℂ) ⊗ₖ Q := by
    rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel, one_kronecker_one]
  rw [← this]
  exact PosSemidef.one.kronecker hQ

omit [Fintype Θ] in
theorem QStrategy.probA_le_one (S : QStrategy ι A B E Θ I) {ρ : Θ → I → Matrix ι ι ℂ}
    {θ : Θ} {i : I} (hρ : IsDensity (ρ θ i)) : S.probA ρ θ i ≤ 1 := by
  classical
  unfold QStrategy.probA
  rw [trace_mul_ptraceB_channelOf]
  exact re_trace_isometry_le_one S.isometry
    (one_sub_kron_one_psd (one_sub_kron_one_psd (one_sub_effect_psd _ i))) hρ

omit [Fintype Θ] in
theorem QStrategy.probB_le_one (S : QStrategy ι A B E Θ I) {ρ : Θ → I → Matrix ι ι ℂ}
    {θ : Θ} {i : I} (hρ : IsDensity (ρ θ i)) : S.probB ρ θ i ≤ 1 := by
  classical
  unfold QStrategy.probB
  rw [trace_mul_ptraceA_channelOf]
  exact re_trace_isometry_le_one S.isometry
    (one_sub_kron_one_psd (one_sub_one_kron_psd (one_sub_effect_psd _ i))) hρ

omit [Fintype Θ] [Fintype I] in
theorem score_le_of_le_one [Fintype Θ] [Fintype I] {p P : Θ → I → ℝ} (hp : ∀ θ i, 0 ≤ p θ i)
    (hP : ∀ θ i, P θ i ≤ 1) : score p P ≤ ∑ θ, ∑ i, p θ i :=
  Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (hp θ i) (hP θ i)

omit [Fintype Θ] [Fintype I] in
theorem score_of_eq_one [Fintype Θ] [Fintype I] {p P : Θ → I → ℝ} (hP : ∀ θ i, P θ i = 1) :
    score p P = ∑ θ, ∑ i, p θ i := by
  simp [score, hP]

/-- Every quantum broadcasting min-score is at most the total prior weight. -/
theorem le_of_mem_bcSet {p : Θ → I → ℝ} (hp : ∀ θ i, 0 ≤ p θ i) {ρ : Θ → I → Matrix ι ι ℂ}
    (hρ : ∀ θ i, IsDensity (ρ θ i)) {s : ℝ} (hs : s ∈ bcSet p ρ) : s ≤ ∑ θ, ∑ i, p θ i := by
  obtain ⟨A, B, E, _, _, _, _, _, _, S, rfl⟩ := hs
  exact (min_le_left _ _).trans (score_le_of_le_one hp fun θ i => S.probA_le_one (hρ θ i))

/-- Every classical broadcasting min-score is a quantum one (`QCStrategy.toQ`). -/
theorem mem_bcSet_of_mem_cbcSet {p : Θ → I → ℝ} {ρ : Θ → I → Matrix ι ι ℂ} {s : ℝ}
    (hs : s ∈ cbcSet p ρ) : s ∈ bcSet p ρ := by
  classical
  obtain ⟨A, X, E, _, _, _, _, _, S, rfl⟩ := hs
  exact ⟨A, X, X × E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S.toQ, by rw [S.probA_toQ, S.probB_toQ]⟩

/-- **`P_bc = 1`**: for a normalized prior and density inputs, perfect orthogonality
broadcasting gives broadcasting value one. -/
theorem bcValue_eq_one {p : Θ → I → ℝ} (hp0 : ∀ θ i, 0 ≤ p θ i)
    (hp1 : ∑ θ, ∑ i, p θ i = 1) {ρ : Θ → I → Matrix ι ι ℂ} (hρ : ∀ θ i, IsDensity (ρ θ i))
    (h : Broadcastable ρ) : bcValue p ρ = 1 := by
  obtain ⟨A, B, E, _, _, _, _, _, _, S, hS⟩ := h
  have hmem : (1 : ℝ) ∈ bcSet p ρ := ⟨A, B, E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, S, by
      rw [score_of_eq_one fun θ i => (hS θ i).1, score_of_eq_one fun θ i => (hS θ i).2, hp1,
        min_self]⟩
  have hub : ∀ s ∈ bcSet p ρ, s ≤ 1 := fun s hs => hp1 ▸ le_of_mem_bcSet hp0 hρ hs
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem)

/-- **`P_c-bc = 1`** for perfect classical broadcasting. -/
theorem cbcValue_eq_one {p : Θ → I → ℝ} (hp0 : ∀ θ i, 0 ≤ p θ i)
    (hp1 : ∑ θ, ∑ i, p θ i = 1) {ρ : Θ → I → Matrix ι ι ℂ} (hρ : ∀ θ i, IsDensity (ρ θ i))
    (h : ClassicallyBroadcastable ρ) : cbcValue p ρ = 1 := by
  obtain ⟨A, X, E, _, _, _, _, S, hS⟩ := h
  classical
  have hmem : (1 : ℝ) ∈ cbcSet p ρ := ⟨A, X, E, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S, by
      rw [score_of_eq_one fun θ i => (hS θ i).1, score_of_eq_one fun θ i => (hS θ i).2, hp1,
        min_self]⟩
  have hub : ∀ s ∈ cbcSet p ρ, s ≤ 1 := fun s hs =>
    hp1 ▸ le_of_mem_bcSet hp0 hρ (mem_bcSet_of_mem_cbcSet hs)
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem)

end Values

/-! ### Branch sums -/

section BranchSums

variable {n m E : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype E]
  [DecidableEq E]

omit [DecidableEq n] in
/-- `⟨w, (M ⊗ 1) w⟩` is the sum of `⟨w_e, M w_e⟩` over the environment branches `w_e`. -/
theorem dot_kron_one_br (M : Matrix n n ℂ) (w : n × E → ℂ) :
    star w ⬝ᵥ ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) = ∑ e, star (br w e) ⬝ᵥ (M *ᵥ br w e) := by
  have inner : ∀ p e, ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) (p, e) = (M *ᵥ br w e) p := by
    intro p e
    rw [mulVec, mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [kroneckerMap_apply, Matrix.one_apply, br, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dotProduct]
  exact Finset.sum_congr rfl fun p _ => by rw [inner]; rfl

omit [DecidableEq m] in
/-- `⟨w, (1 ⊗ M) w⟩` is the sum of `⟨w_e, M w_e⟩` over the first-factor branches. -/
theorem dot_one_kron_br (M : Matrix m m ℂ) (w : E × m → ℂ) :
    star w ⬝ᵥ (((1 : Matrix E E ℂ) ⊗ₖ M) *ᵥ w) =
      ∑ e, star (fun j => w (e, j)) ⬝ᵥ (M *ᵥ fun j => w (e, j)) := by
  have inner : ∀ e p, (((1 : Matrix E E ℂ) ⊗ₖ M) *ᵥ w) (e, p) = (M *ᵥ fun j => w (e, j)) p := by
    intro e p
    rw [mulVec, mulVec, dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single e (fun q _ hq => Finset.sum_eq_zero fun j _ => by
      simp [Ne.symm hq]) (by simp)]
    simp
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dotProduct]
  exact Finset.sum_congr rfl fun p _ => by rw [inner]; rfl

omit [DecidableEq n] [DecidableEq m] in
theorem star_mulVec_dot_mulVec (W : Matrix n m ℂ) (M : Matrix n n ℂ) (u : m → ℂ) :
    star (W *ᵥ u) ⬝ᵥ (M *ᵥ (W *ᵥ u)) = star u ⬝ᵥ ((Wᴴ * M * W) *ᵥ u) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star u), star_mulVec]

omit [DecidableEq n] in
/-- An isometry preserves the norm. -/
theorem star_mulVec_dot_isometry {F : Matrix n m ℂ} (hF : IsIsometry F) (ψ : m → ℂ) :
    star (F *ᵥ ψ) ⬝ᵥ (F *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, show Fᴴ * F = 1 from hF, vecMul_one]

end BranchSums

/-! ### Contracting Alice's fixed input -/

section Contraction

variable {A₀ A₁ B₀ B₁ K : Type} [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁]
  [Fintype B₀] [DecidableEq B₀] [Fintype B₁] [DecidableEq B₁] [Fintype K]

/-- The LOSQC output `(U ⊗ V)|a⟩|b⟩` for `x = U|a⟩` on `A₀ ⊗ B₁` and `v = V|b⟩` on `B₀ ⊗ A₁`,
with Alice's systems `A₀A₁` first. -/
def outVec (x : A₀ × B₁ → ℂ) (v : B₀ × A₁ → ℂ) : (A₀ × A₁) × (B₀ × B₁) → ℂ :=
  fun p => x (p.1.1, p.2.2) * v (p.2.1, p.1.2)

/-- `v` with its factors swapped: Alice's share `A₁` first. -/
def swapV (v : B₀ × A₁ → ℂ) : A₁ × B₀ → ℂ := fun p => v (p.2, p.1)

/-- Inserting the branch `b₁` of `x`: `u ↦ x(·, b₁) ⊗ u`. -/
def insA (x : A₀ × B₁ → ℂ) (b₁ : B₁) : Matrix (A₀ × A₁) A₁ ℂ :=
  of fun p a => if p.2 = a then x (p.1, b₁) else 0

/-- Inserting the branch `a₀` of `x`: `u ↦ u ⊗ x(a₀, ·)`. -/
def insB (x : A₀ × B₁ → ℂ) (a₀ : A₀) : Matrix (B₀ × B₁) B₀ ℂ :=
  of fun q b => if q.1 = b then x (a₀, q.2) else 0

/-- Alice's effective effect on `A₁` once `x` is fixed: `Σ_{b₁} W_{b₁}† P W_{b₁}`. -/
noncomputable def effA (P : Matrix (A₀ × A₁) (A₀ × A₁) ℂ) (x : A₀ × B₁ → ℂ) :
    Matrix A₁ A₁ ℂ :=
  ∑ b₁, (insA x b₁)ᴴ * P * insA x b₁

/-- Bob's effective effect on `B₀` once `x` is fixed. -/
noncomputable def effB (τ : Matrix (B₀ × B₁) (B₀ × B₁) ℂ) (x : A₀ × B₁ → ℂ) :
    Matrix B₀ B₀ ℂ :=
  ∑ a₀, (insB (B₀ := B₀) x a₀)ᴴ * τ * insB x a₀

omit [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀] [Fintype B₁] [DecidableEq B₁] in
theorem insA_mulVec (x : A₀ × B₁ → ℂ) (b₁ : B₁) (u : A₁ → ℂ) :
    insA x b₁ *ᵥ u = fun p => x (p.1, b₁) * u p.2 := by
  funext p
  simp [insA, mulVec, dotProduct, ite_mul]

omit [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
  in
theorem insB_mulVec (x : A₀ × B₁ → ℂ) (a₀ : A₀) (u : B₀ → ℂ) :
    insB x a₀ *ᵥ u = fun q => x (a₀, q.2) * u q.1 := by
  funext q
  simp [insB, mulVec, dotProduct, ite_mul]

omit [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀] [DecidableEq B₁] in
theorem sum_insA (x : A₀ × B₁ → ℂ) :
    ∑ b₁, (insA (A₁ := A₁) x b₁)ᴴ * insA x b₁ = (star x ⬝ᵥ x) • (1 : Matrix A₁ A₁ ℂ) := by
  ext a a'
  by_cases h : a = a'
  · subst h
    simp [Matrix.sum_apply, Matrix.mul_apply, insA, Fintype.sum_prod_type, dotProduct,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite]
    rw [Finset.sum_comm]
  · simp [Matrix.sum_apply, Matrix.mul_apply, insA, Fintype.sum_prod_type, h, Ne.symm h,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite]

omit [Fintype A₀] [DecidableEq A₀] [Fintype A₁] [DecidableEq A₁] [DecidableEq B₁] in
theorem sum_insB (x : A₀ × B₁ → ℂ) [Fintype A₀] :
    ∑ a₀, (insB (B₀ := B₀) x a₀)ᴴ * insB x a₀ = (star x ⬝ᵥ x) • (1 : Matrix B₀ B₀ ℂ) := by
  ext b b'
  by_cases h : b = b'
  · subst h
    simp [Matrix.sum_apply, Matrix.mul_apply, insB, Fintype.sum_prod_type, dotProduct,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite]
  · simp [Matrix.sum_apply, Matrix.mul_apply, insB, Fintype.sum_prod_type, h, Ne.symm h,
      apply_ite (starRingEnd ℂ), ite_mul, mul_ite]

omit [DecidableEq A₀] in
/-- **Alice's marginal through the contraction**:
`⟨out, (P ⊗ 1) out⟩ = ⟨v', (effA P x ⊗ 1) v'⟩` with `v' = swapV v` on `A₁ ⊗ B₀`. -/
theorem dot_alice_outVec (P : Matrix (A₀ × A₁) (A₀ × A₁) ℂ) (x : A₀ × B₁ → ℂ)
    (v : B₀ × A₁ → ℂ) :
    star (outVec x v) ⬝ᵥ ((P ⊗ₖ (1 : Matrix (B₀ × B₁) (B₀ × B₁) ℂ)) *ᵥ outVec x v) =
      star (swapV v) ⬝ᵥ ((effA P x ⊗ₖ (1 : Matrix B₀ B₀ ℂ)) *ᵥ swapV v) := by
  have hbr : ∀ b₀ b₁, br (outVec x v) (b₀, b₁) = insA x b₁ *ᵥ br (swapV v) b₀ := by
    intro b₀ b₁
    rw [insA_mulVec]
    rfl
  rw [dot_kron_one_br, dot_kron_one_br, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  simp only [hbr, star_mulVec_dot_mulVec, effA, sum_mulVec, dotProduct_sum]

omit [DecidableEq B₁] in
/-- **Bob's marginal through the contraction**:
`⟨out, (1 ⊗ Q) out⟩ = ⟨v', (1 ⊗ effB Q x) v'⟩`. -/
theorem dot_bob_outVec (Q : Matrix (B₀ × B₁) (B₀ × B₁) ℂ) (x : A₀ × B₁ → ℂ)
    (v : B₀ × A₁ → ℂ) :
    star (outVec x v) ⬝ᵥ (((1 : Matrix (A₀ × A₁) (A₀ × A₁) ℂ) ⊗ₖ Q) *ᵥ outVec x v) =
      star (swapV v) ⬝ᵥ (((1 : Matrix A₁ A₁ ℂ) ⊗ₖ effB Q x) *ᵥ swapV v) := by
  have hbr : ∀ a₀ a₁, (fun j => outVec x v ((a₀, a₁), j)) =
      insB x a₀ *ᵥ fun b => swapV v (a₁, b) := by
    intro a₀ a₁
    rw [insB_mulVec]
    funext q
    simp only [outVec, swapV]
  rw [dot_one_kron_br, dot_one_kron_br, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  simp only [hbr, star_mulVec_dot_mulVec, effB, sum_mulVec, dotProduct_sum]

/-- Alice's effective POVM on `A₁` for a fixed unit vector `x = U|a⟩`. -/
noncomputable def contractA (P : FinitePOVM (A₀ × A₁) K) (x : A₀ × B₁ → ℂ)
    (hx : star x ⬝ᵥ x = 1) : FinitePOVM A₁ K where
  effect k := effA (P.effect k) x
  positive k := posSemidef_sum _ fun b₁ _ => (P.positive k).conjTranspose_mul_mul_same _
  normalized := by
    simp only [effA]
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, P.normalized, Matrix.mul_one]
    rw [sum_insA, hx, one_smul]

/-- Bob's effective POVM on `B₀` for a fixed unit vector `x = U|a⟩`. -/
noncomputable def contractB (Q : FinitePOVM (B₀ × B₁) K) (x : A₀ × B₁ → ℂ)
    (hx : star x ⬝ᵥ x = 1) : FinitePOVM B₀ K where
  effect k := effB (Q.effect k) x
  positive k := posSemidef_sum _ fun a₀ _ => (Q.positive k).conjTranspose_mul_mul_same _
  normalized := by
    simp only [effB]
    rw [Finset.sum_comm]
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, Q.normalized, Matrix.mul_one]
    rw [sum_insB, hx, one_smul]

end Contraction

/-! ### From an LOSQC strategy to a broadcasting strategy -/

section LOSQCToQ

variable {ιA ιB A₀ B₁ B₀ A₁ Θ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁] [Fintype B₀]
  [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁] [Fintype K]

/-- Alice's marginal probability of outcome `k` on `|a⟩|b⟩`. -/
noncomputable def LOSQCStrategy.margA (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : ℝ :=
  (star (S.out a b) ⬝ᵥ ((S.alice.effect k ⊗ₖ (1 : Matrix (B₀ × B₁) (B₀ × B₁) ℂ)) *ᵥ
    S.out a b)).re

/-- Bob's marginal probability of outcome `k` on `|a⟩|b⟩`. -/
noncomputable def LOSQCStrategy.margB (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : ℝ :=
  (star (S.out a b) ⬝ᵥ (((1 : Matrix (A₀ × A₁) (A₀ × A₁) ℂ) ⊗ₖ S.bob.effect k) *ᵥ
    S.out a b)).re

theorem re_dot_le_of_psd {n : Type} [Fintype n] {M N : Matrix n n ℂ} (h : (N - M).PosSemidef)
    (w : n → ℂ) : (star w ⬝ᵥ (M *ᵥ w)).re ≤ (star w ⬝ᵥ (N *ᵥ w)).re := by
  have := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg w)).1
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at this
  linarith

theorem LOSQCStrategy.prob_le_margA (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : S.prob a b k ≤ S.margA a b k := by
  classical
  refine re_dot_le_of_psd ?_ _
  have : S.alice.effect k ⊗ₖ (1 - S.bob.effect k) =
      S.alice.effect k ⊗ₖ (1 : Matrix (B₀ × B₁) (B₀ × B₁) ℂ) -
        S.alice.effect k ⊗ₖ S.bob.effect k := by
    rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel]
  rw [← this]
  exact (S.alice.positive k).kronecker (one_sub_effect_psd _ k)

theorem LOSQCStrategy.prob_le_margB (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ)
    (b : ιB → ℂ) (k : K) : S.prob a b k ≤ S.margB a b k := by
  classical
  refine re_dot_le_of_psd ?_ _
  have : (1 - S.alice.effect k) ⊗ₖ S.bob.effect k =
      (1 : Matrix (A₀ × A₁) (A₀ × A₁) ℂ) ⊗ₖ S.bob.effect k -
        S.alice.effect k ⊗ₖ S.bob.effect k := by
    rw [eq_sub_iff_add_eq, ← add_kronecker, sub_add_cancel]
  rw [← this]
  exact (one_sub_effect_psd _ k).kronecker (S.bob.positive k)

/-- Bob's isometry as a broadcasting isometry `ιB → (A₁ × B₀) × Unit` (`A₁` to Alice). -/
def LOSQCStrategy.bobIso (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) :
    Matrix ((A₁ × B₀) × Unit) ιB ℂ :=
  of fun p j => S.V (p.1.2, p.1.1) j

theorem LOSQCStrategy.bobIso_isometry (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) :
    IsIsometry S.bobIso := by
  have h := S.V_isometry
  unfold IsIsometry at h ⊢
  ext j j'
  have := congrFun (congrFun h j) j'
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, ← this]
  simp [bobIso, conjTranspose_apply]

theorem LOSQCStrategy.bobIso_mulVec (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (b : ιB → ℂ) :
    br (S.bobIso *ᵥ b) () = swapV (S.V *ᵥ b) := by
  funext p
  simp [br, bobIso, swapV, mulVec, dotProduct]

/-- **An LOSQC strategy with Alice's input fixed per `θ` is a broadcasting strategy for Bob's
states**: Bob's isometry broadcasts, and each recipient measures the effective POVM obtained by
contracting Alice's output `U|α_θ⟩` (`contractA`, `contractB`). -/
noncomputable def LOSQCStrategy.toQ (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (α : Θ → ιA → ℂ)
    (hα : ∀ θ, star (α θ) ⬝ᵥ α θ = 1) : QStrategy ιB A₁ B₀ Unit Θ K where
  iso := S.bobIso
  isometry := S.bobIso_isometry
  alice θ := contractA S.alice (S.U *ᵥ α θ) (by rw [star_mulVec_dot_isometry S.U_isometry, hα])
  bob θ := contractB S.bob (S.U *ᵥ α θ) (by rw [star_mulVec_dot_isometry S.U_isometry, hα])

theorem LOSQCStrategy.probA_toQ (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (α : Θ → ιA → ℂ)
    (hα : ∀ θ, star (α θ) ⬝ᵥ α θ = 1) (β : Θ → K → ιB → ℂ) (θ : Θ) (k : K) :
    (S.toQ α hα).probA (fun θ k => pureState (β θ k)) θ k = S.margA (α θ) (β θ k) k := by
  unfold QStrategy.probA LOSQCStrategy.margA
  rw [trace_alice_branches, Fintype.sum_unique]
  show (star (br (S.bobIso *ᵥ β θ k) default) ⬝ᵥ
    ((effA (S.alice.effect k) (S.U *ᵥ α θ) ⊗ₖ (1 : Matrix B₀ B₀ ℂ)) *ᵥ
      br (S.bobIso *ᵥ β θ k) default)).re = _
  rw [show (default : Unit) = () from rfl, S.bobIso_mulVec, ← dot_alice_outVec]
  rfl

theorem LOSQCStrategy.probB_toQ (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (α : Θ → ιA → ℂ)
    (hα : ∀ θ, star (α θ) ⬝ᵥ α θ = 1) (β : Θ → K → ιB → ℂ) (θ : Θ) (k : K) :
    (S.toQ α hα).probB (fun θ k => pureState (β θ k)) θ k = S.margB (α θ) (β θ k) k := by
  unfold QStrategy.probB LOSQCStrategy.margB
  rw [trace_bob_branches, Fintype.sum_unique]
  show (star (br (S.bobIso *ᵥ β θ k) default) ⬝ᵥ
    (((1 : Matrix A₁ A₁ ℂ) ⊗ₖ effB (S.bob.effect k) (S.U *ᵥ α θ)) *ᵥ
      br (S.bobIso *ᵥ β θ k) default)).re = _
  rw [show (default : Unit) = () from rfl, S.bobIso_mulVec, ← dot_bob_outVec]
  rfl

end LOSQCToQ

/-! ### A classical LOSCC strategy from a measurement and a deterministic decoder -/

section Classical

variable {Θ ιB Y K : Type} [Fintype Θ] [DecidableEq Θ] [Fintype ιB] [DecidableEq ιB]
  [Fintype Y] [Fintype K] [DecidableEq K]

/-- The deterministic POVM that always outputs `k₀`. -/
def indicatorPOVM {X : Type} [Fintype X] [DecidableEq X] (k₀ : K) : FinitePOVM X K where
  effect k := if k = k₀ then 1 else 0
  positive k := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  normalized := by simp

/-- Measuring `Θ` in its standard basis, keeping nothing. -/
def basisInstrument : FiniteKrausInstrument Θ Unit Θ Unit where
  operator x _ := of fun _ j => if j = x then 1 else 0
  normalized := by
    ext j j'
    simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      apply_ite (starRingEnd ℂ)]

/-- Measuring a POVM `M` with the Kraus operators `√M_y`. -/
noncomputable def sqrtInstrument (M : FinitePOVM ιB Y) : FiniteKrausInstrument ιB ιB Y Unit where
  operator y _ := msqrt (M.effect y)
  normalized := by
    simp only [Fintype.sum_unique, (msqrt_isHermitian _).eq, msqrt_mul_self (M.positive _)]
    exact M.normalized

/-- **The classical LOSCC strategy of a deterministic post-information decoder**: Alice
measures her classical input `θ`, Bob measures `M`, they exchange outcomes, and both output
`g θ y`. -/
noncomputable def classicalLOSCC (M : FinitePOVM ιB Y) (g : Θ → Y → K) :
    LOSCCStrategy Θ ιB Unit ιB Θ Y Unit Unit K where
  instA := basisInstrument
  instB := sqrtInstrument M
  alice x y := indicatorPOVM (g x y)
  bob y x := indicatorPOVM (g x y)

omit [Fintype K] in
theorem trace_ite_mul {X : Type} [Fintype X] [DecidableEq X] (k k₀ : K) (Z : Matrix X X ℂ) :
    trace ((if k = k₀ then (1 : Matrix X X ℂ) else 0) * Z) =
      if k = k₀ then trace Z else 0 := by
  split_ifs <;> simp

omit [Fintype ιB] [DecidableEq ιB] [Fintype Y] [Fintype K] [DecidableEq K] in
theorem re_trace_basis_branch (x θ : Θ) :
    (trace ((basisInstrument (Θ := Θ)).branch x (pureState (Pi.single θ 1)))).re =
      if x = θ then 1 else 0 := by
  rw [trace_branch]
  by_cases h : x = θ
  · subst h
    simp [instPOVM, basisInstrument, Matrix.trace, Matrix.mul_apply, pureState_apply,
      conjTranspose_apply, Pi.single_apply, apply_ite (starRingEnd ℂ)]
  · simp [instPOVM, basisInstrument, Matrix.trace, Matrix.mul_apply, pureState_apply,
      conjTranspose_apply, Pi.single_apply, apply_ite (starRingEnd ℂ), h, Ne.symm h]

omit [Fintype K] [DecidableEq K] in
theorem trace_sqrt_branch (M : FinitePOVM ιB Y) (y : Y) (ρ : Matrix ιB ιB ℂ) :
    trace ((sqrtInstrument M).branch y ρ) = trace (M.effect y * ρ) := by
  rw [trace_branch]
  simp only [instPOVM, sqrtInstrument, Fintype.sum_unique, (msqrt_isHermitian _).eq,
    msqrt_mul_self (M.positive _)]

theorem classicalLOSCC_prob (M : FinitePOVM ιB Y) (g : Θ → Y → K) (θ : Θ) (b : ιB → ℂ)
    (k : K) : (classicalLOSCC M g).prob (Pi.single θ 1) b k =
      ∑ y, (if g θ y = k then 1 else 0) * (trace (M.effect y * pureState b)).re := by
  simp only [LOSCCStrategy.prob, classicalLOSCC, indicatorPOVM, trace_ite_mul,
    trace_sqrt_branch]
  rw [Finset.sum_eq_single θ]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [apply_ite Complex.re, re_trace_basis_branch]
    by_cases h : g θ y = k
    · simp [h]
    · simp [h, Ne.symm h]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [apply_ite Complex.re, re_trace_basis_branch]
    simp [hx]
  · simp

omit [DecidableEq ιB] [Fintype K] [DecidableEq K] in
theorem re_trace_basis_branch_general (x : Θ) (a : Θ → ℂ) :
    (trace ((basisInstrument (Θ := Θ)).branch x (pureState a))).re = ‖a x‖ ^ 2 := by
  rw [trace_branch]
  simp [instPOVM, basisInstrument, Matrix.trace, Matrix.mul_apply, pureState_apply,
    conjTranspose_apply, apply_ite (starRingEnd ℂ)]
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- `classicalLOSCC` on an arbitrary input `|a⟩` of Alice's:
`Σ_x |a_x|² Σ_y [g x y = k] ⟨b|M_y|b⟩`. -/
theorem classicalLOSCC_prob_general (M : FinitePOVM ιB Y) (g : Θ → Y → K) (a : Θ → ℂ)
    (b : ιB → ℂ) (k : K) : (classicalLOSCC M g).prob a b k =
      ∑ x, ‖a x‖ ^ 2 *
        ∑ y, (if g x y = k then 1 else 0) * (trace (M.effect y * pureState b)).re := by
  simp only [LOSCCStrategy.prob, classicalLOSCC, indicatorPOVM, trace_ite_mul,
    trace_sqrt_branch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [apply_ite Complex.re, apply_ite Complex.re, re_trace_basis_branch_general]
  rcases eq_or_ne (g x y) k with h | h
  · subst h; simp
  · simp [h, Ne.symm h]

end Classical

/-! ### From LOSCC to post-information discrimination, and deterministic decoders -/

section PostInfo

variable {ιA ιB A' B' X Y Ea Eb Θ K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
  [DecidableEq ιB] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype X]
  [Fintype Y] [Fintype Ea] [Fintype Eb] [Fintype K]

/-- **An LOSCC strategy with Alice's input fixed per `θ` gives post-information discrimination
of Bob's states**: Bob's instrument is the measurement, and Alice's guess distribution given
Bob's outcome `y` is the decoder. -/
noncomputable def LOSCCStrategy.toPostInfo (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K)
    (α : Θ → ιA → ℂ) (hα : ∀ θ, star (α θ) ⬝ᵥ α θ = 1) : PostInfo ιB Y Θ K where
  povm := instPOVM S.instB
  dec θ y k := ∑ x, (trace ((S.alice x y).effect k * S.instA.branch x (pureState (α θ)))).re
  dec_stoch θ := ⟨fun y k => Finset.sum_nonneg fun x _ =>
      trace_mul_re_nonneg ((S.alice x y).positive k)
        (branch_psd _ x (posSemidef_vecMulVec_self_star _)),
    fun y => by
      rw [Finset.sum_comm]
      simp only [sum_re_trace_effect]
      exact sum_re_trace_branch S.instA _ (hα θ)⟩

/-- The joint LOSCC success probability is at most Alice's post-information probability. -/
theorem LOSCCStrategy.prob_le_toPostInfo (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K)
    (α : Θ → ιA → ℂ) (hα : ∀ θ, star (α θ) ⬝ᵥ α θ = 1) {ρ : Θ → K → Matrix ιB ιB ℂ}
    {θ : Θ} {k : K} {b : ιB → ℂ} (hρ : ρ θ k = pureState b) :
    S.prob (α θ) b k ≤ (S.toPostInfo α hα).prob ρ θ k := by
  classical
  have hpsdα : (pureState (α θ)).PosSemidef := posSemidef_vecMulVec_self_star _
  have hpsdβ : (pureState b).PosSemidef := posSemidef_vecMulVec_self_star _
  simp only [PostInfo.prob, LOSCCStrategy.toPostInfo, LOSCCStrategy.prob, hρ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
  refine mul_le_mul_of_nonneg_left ?_
    (trace_mul_re_nonneg ((S.alice x y).positive _) (branch_psd _ x hpsdα))
  have h1 := trace_mul_re_nonneg (one_sub_effect_psd (S.bob y x) k)
    (branch_psd S.instB y hpsdβ)
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, sub_nonneg] at h1
  rwa [← trace_branch]

end PostInfo

section Deterministic

variable {ι X Θ I : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Θ] [Fintype I]
  [DecidableEq I]

/-- The success probabilities of the deterministic decoder `g` with POVM `M`. -/
noncomputable def detProb (M : FinitePOVM ι X) (g : Θ → X → I) (ρ : Θ → I → Matrix ι ι ℂ)
    (θ : Θ) (i : I) : ℝ :=
  ∑ x, (if g θ x = i then 1 else 0) * (trace (M.effect x * ρ θ i)).re

/-- **Deterministic decoders suffice** (`P_p-i` is attained by deterministic decoders, as noted
below the proof of `Prop:classical-broadcasting-equal-2`): for every prior, a post-information
strategy is matched by the same POVM with a deterministic decoder. -/
theorem PostInfo.exists_det_ge [Nonempty I] (T : PostInfo ι X Θ I) (p : Θ → I → ℝ)
    (ρ : Θ → I → Matrix ι ι ℂ) :
    ∃ g : Θ → X → I, score p (T.prob ρ) ≤ score p (detProb T.povm g ρ) := by
  set c : Θ → X → I → ℝ := fun θ x i => p θ i * (trace (T.povm.effect x * ρ θ i)).re
  have hmax : ∀ θ x, ∃ i₀, ∀ i, c θ x i ≤ c θ x i₀ := fun θ x => by
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (c θ x) Finset.univ_nonempty
    exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  choose g hg using hmax
  refine ⟨g, ?_⟩
  have e1 : score p (T.prob ρ) = ∑ θ, ∑ x, ∑ i, T.dec θ x i * c θ x i := by
    simp only [score, PostInfo.prob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  have e2 : score p (detProb T.povm g ρ) = ∑ θ, ∑ x, c θ x (g θ x) := by
    simp only [score, detProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [c, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [e1, e2]
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun x _ => ?_
  calc ∑ i, T.dec θ x i * c θ x i ≤ ∑ i, T.dec θ x i * c θ x (g θ x) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg θ x i) ((T.dec_stoch θ).1 x i)
    _ = c θ x (g θ x) := by rw [← Finset.sum_mul, (T.dec_stoch θ).2 x, one_mul]

end Deterministic

/-! ### A quantum LOSQC strategy from a measurement and a deterministic decoder -/

section QuantumOfClassical

variable {Θ ιB Y K : Type} [Fintype Θ] [DecidableEq Θ] [Fintype ιB] [DecidableEq ιB]
  [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- Alice copies her classical input: `|θ⟩ ↦ |θ⟩_{A₀}|θ⟩_{B₁}`. -/
def copyU : Matrix (Θ × Θ) Θ ℂ := of fun p θ => if p.1 = θ ∧ p.2 = θ then 1 else 0

omit [Fintype ιB] [DecidableEq ιB] [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] in
theorem copyU_isometry : IsIsometry (copyU (Θ := Θ)) := by
  unfold IsIsometry
  ext θ θ'
  by_cases h : θ = θ'
  · subst h
    simp [copyU, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, ite_and]
  · simp [copyU, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, ite_and, h,
      Ne.symm h]

/-- Bob's Stinespring dilation of the measurement `M`: `|b⟩ ↦ Σ_y (|y⟩ ⊗ √M_y|b⟩)_{B₀} |y⟩_{A₁}`. -/
noncomputable def measV (M : FinitePOVM ιB Y) : Matrix ((Y × ιB) × Y) ιB ℂ :=
  of fun p j => if p.1.1 = p.2 then msqrt (M.effect p.1.1) p.1.2 j else 0

omit [Fintype Θ] [DecidableEq Θ] [Fintype K] [DecidableEq K] in
theorem measV_isometry (M : FinitePOVM ιB Y) : IsIsometry (measV M) := by
  have hsum : ∑ y, (msqrt (M.effect y))ᴴ * msqrt (M.effect y) = 1 := by
    simp only [(msqrt_isHermitian _).eq, msqrt_mul_self (M.positive _)]
    exact M.normalized
  unfold IsIsometry
  ext j j'
  rw [← hsum]
  simp [measV, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Fintype.sum_prod_type,
    apply_ite (starRingEnd ℂ), ite_mul, mul_ite]

/-- The POVM reporting `f` of a classical label. -/
noncomputable def fnPOVM {Z : Type} [Fintype Z] [DecidableEq Z] (f : Z → K) : FinitePOVM Z K :=
  diagPOVM (fun z k => if f z = k then 1 else 0)
    ⟨fun z k => by dsimp only; split_ifs <;> norm_num, fun z => by simp⟩

/-- **The LOSQC strategy of a deterministic post-information decoder**: Alice copies `θ` and
sends one copy; Bob measures `M` coherently and sends a copy of the outcome `y`; both output
`g θ y`. -/
noncomputable def quantumLOSQC (M : FinitePOVM ιB Y) (g : Θ → Y → K) :
    LOSQCStrategy Θ ιB Θ Θ (Y × ιB) Y K where
  U := copyU
  U_isometry := copyU_isometry
  V := measV M
  V_isometry := measV_isometry M
  alice := fnPOVM fun p => g p.1 p.2
  bob := fnPOVM fun q => g q.2 q.1.1

theorem quantumLOSQC_prob (M : FinitePOVM ιB Y) (g : Θ → Y → K) (θ : Θ) (b : ιB → ℂ)
    (k : K) : (quantumLOSQC M g).prob (Pi.single θ 1) b k =
      ∑ y, (if g θ y = k then 1 else 0) * (trace (M.effect y * pureState b)).re := by
  have hy : ∀ y, (trace (M.effect y * pureState b)).re =
      ∑ j, ‖(msqrt (M.effect y) *ᵥ b) j‖ ^ 2 := by
    intro y
    set R := msqrt (M.effect y)
    have hM : M.effect y = Rᴴ * 1 * R := by
      rw [Matrix.mul_one, (msqrt_isHermitian _).eq, msqrt_mul_self (M.positive y)]
    rw [trace_mul_pureState_eq, hM, ← star_mulVec_dot_mulVec, one_mulVec, dotProduct,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hout : (quantumLOSQC M g).out (Pi.single θ 1) b = fun p =>
      if p.1.1 = θ then if p.2.2 = θ then if p.2.1.1 = p.1.2 then
        (msqrt (M.effect p.2.1.1) *ᵥ b) p.2.1.2 else 0 else 0 else 0 := by
    funext p
    have hc : (copyU *ᵥ (Pi.single θ 1 : Θ → ℂ)) (p.1.1, p.2.2) =
        if p.1.1 = θ then if p.2.2 = θ then 1 else 0 else 0 := by
      simp [copyU, mulVec, dotProduct, Pi.single_apply, ite_and]
    have hv : (measV M *ᵥ b) (p.2.1, p.1.2) =
        if p.2.1.1 = p.1.2 then (msqrt (M.effect p.2.1.1) *ᵥ b) p.2.1.2 else 0 := by
      simp only [measV, mulVec, dotProduct, of_apply]
      split_ifs <;> simp
    show (copyU *ᵥ (Pi.single θ 1 : Θ → ℂ)) (p.1.1, p.2.2) * (measV M *ᵥ b) (p.2.1, p.1.2) = _
    rw [hc, hv]
    split_ifs <;> simp
  unfold LOSQCStrategy.prob
  rw [hout]
  simp only [quantumLOSQC, fnPOVM, diagPOVM,
    diagonal_kronecker_diagonal, mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, hy, Finset.mul_sum]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, apply_ite star]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  · simp

/-- `quantumLOSQC` on an arbitrary input `|a⟩` of the first party: the first party in effect
measures `a` in the standard basis. -/
theorem quantumLOSQC_prob_general (M : FinitePOVM ιB Y) (g : Θ → Y → K) (a : Θ → ℂ)
    (b : ιB → ℂ) (k : K) : (quantumLOSQC M g).prob a b k =
      ∑ x, ‖a x‖ ^ 2 *
        ∑ y, (if g x y = k then 1 else 0) * (trace (M.effect y * pureState b)).re := by
  have hy : ∀ y, (trace (M.effect y * pureState b)).re =
      ∑ j, ‖(msqrt (M.effect y) *ᵥ b) j‖ ^ 2 := by
    intro y
    set R := msqrt (M.effect y)
    have hM : M.effect y = Rᴴ * 1 * R := by
      rw [Matrix.mul_one, (msqrt_isHermitian _).eq, msqrt_mul_self (M.positive y)]
    rw [trace_mul_pureState_eq, hM, ← star_mulVec_dot_mulVec, one_mulVec, dotProduct,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hout : (quantumLOSQC M g).out a b = fun p =>
      if p.1.1 = p.2.2 then if p.2.1.1 = p.1.2 then
        a p.1.1 * (msqrt (M.effect p.2.1.1) *ᵥ b) p.2.1.2 else 0 else 0 := by
    funext p
    have hc : (copyU *ᵥ a) (p.1.1, p.2.2) = if p.1.1 = p.2.2 then a p.1.1 else 0 := by
      simp only [copyU, mulVec, dotProduct, of_apply, ite_and, ite_mul, one_mul, zero_mul]
      split_ifs with h
      · rw [h]; simp
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [ite_eq_right_iff]
        exact fun h' => absurd h'.symm h
    have hv : (measV M *ᵥ b) (p.2.1, p.1.2) =
        if p.2.1.1 = p.1.2 then (msqrt (M.effect p.2.1.1) *ᵥ b) p.2.1.2 else 0 := by
      simp only [measV, mulVec, dotProduct, of_apply]
      split_ifs <;> simp
    show (copyU *ᵥ a) (p.1.1, p.2.2) * (measV M *ᵥ b) (p.2.1, p.1.2) = _
    rw [hc, hv]
    split_ifs <;> simp
  unfold LOSQCStrategy.prob
  rw [hout]
  simp only [quantumLOSQC, fnPOVM, diagPOVM,
    diagonal_kronecker_diagonal, mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, hy, Finset.mul_sum]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, apply_ite star]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    ring
  · simp

end QuantumOfClassical

/-! ### Explicit strategies give lower bounds on the values -/

section LowerBounds

variable {ιA ιB K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype K]

omit [Fintype ιA] [DecidableEq ιA] in
theorem star_swapV_dot {A₁ B₀ : Type} [Fintype A₁] [Fintype B₀] (v : B₀ × A₁ → ℂ) :
    star (swapV v) ⬝ᵥ swapV v = star v ⬝ᵥ v := by
  simp only [swapV, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact Finset.sum_comm

theorem LOSQCStrategy.prob_le_one {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]
    (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) {a : ιA → ℂ} {b : ιB → ℂ}
    (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (k : K) : S.prob a b k ≤ 1 := by
  classical
  refine (S.prob_le_margA a b k).trans ?_
  have h1 := re_dot_le_of_psd (one_sub_kron_one_psd (Y := B₀ × B₁)
    (one_sub_effect_psd S.alice k)) (S.out a b)
  refine h1.trans (le_of_eq ?_)
  rw [one_mulVec]
  have := dot_alice_outVec (B₀ := B₀) (B₁ := B₁) (1 : Matrix (A₀ × A₁) (A₀ × A₁) ℂ)
    (S.U *ᵥ a) (S.V *ᵥ b)
  rw [one_kronecker_one, one_mulVec] at this
  show (star (outVec (S.U *ᵥ a) (S.V *ᵥ b)) ⬝ᵥ outVec (S.U *ᵥ a) (S.V *ᵥ b)).re = 1
  rw [this, effA, Finset.sum_congr rfl fun b₁ _ => by rw [Matrix.mul_one], sum_insA,
    star_mulVec_dot_isometry S.U_isometry, ha, one_smul, one_kronecker_one, one_mulVec,
    star_swapV_dot, star_mulVec_dot_isometry S.V_isometry, hb, Complex.one_re]

/-- An explicit LOSQC strategy bounds `Pr_LOSQC` from below. -/
theorem le_losqcValue {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) {a : K → ιA → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₁] [DecidableEq B₁]
    [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]
    (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) :
    ∑ k, p k * S.prob (a k) (b k) k ≤ losqcValue p a b := by
  refine le_csSup ⟨∑ k, p k, ?_⟩ ⟨A₀, B₁, B₀, A₁, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S, rfl⟩
  rintro s ⟨A₀', B₁', B₀', A₁', _, _, _, _, _, _, _, _, T, rfl⟩
  exact Finset.sum_le_sum fun k _ =>
    mul_le_of_le_one_right (hp k) (T.prob_le_one (ha k) (hb k) k)

theorem LOSCCStrategy.prob_le_one {A' B' X Y Ea Eb : Type} [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb]
    (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) {a : ιA → ℂ} {b : ιB → ℂ}
    (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (k : K) : S.prob a b k ≤ 1 := by
  classical
  set T := S.toPostInfo (Θ := Unit) (fun _ => a) fun _ => ha
  refine (S.prob_le_toPostInfo (fun _ : Unit => a) (fun _ => ha)
    (ρ := fun _ _ => pureState b) (θ := ()) (k := k) rfl).trans ?_
  show ∑ y, T.dec () y k * (trace (T.povm.effect y * pureState b)).re ≤ 1
  have hsum := sum_re_trace_effect T.povm (pureState b)
  rw [pureState, trace_vecMulVec, dotProduct_comm, hb, Complex.one_re] at hsum
  rw [← hsum]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_left
    (trace_mul_re_nonneg (T.povm.positive y) (posSemidef_vecMulVec_self_star _))
    (le_one_of_stochastic (T.dec_stoch ()) y k)

/-- An explicit LOSCC strategy bounds `Pr_LOSCC` from below. -/
theorem le_losccValue {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) {a : K → ιA → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    {A' B' X Y Ea Eb : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb]
    (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) :
    ∑ k, p k * S.prob (a k) (b k) k ≤ losccValue p a b := by
  refine le_csSup ⟨∑ k, p k, ?_⟩ ⟨A', B', X, Y, Ea, Eb, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S,
    rfl⟩
  rintro s ⟨A'', B'', X', Y', Ea', Eb', _, _, _, _, _, _, _, _, T, rfl⟩
  exact Finset.sum_le_sum fun k _ =>
    mul_le_of_le_one_right (hp k) (T.prob_le_one (ha k) (hb k) k)

end LowerBounds

/-! ### `lem:C2-Cd-LOSQC-to-LOSCC-reduction` -/

section Reduction

variable {Θ K ιB : Type} [Fintype Θ] [DecidableEq Θ] [Fintype K] [DecidableEq K] [Fintype ιB]
  [DecidableEq ιB]

omit [Fintype K] [DecidableEq K] [Fintype ιB] [DecidableEq ιB] in
theorem star_single_dot (θ : Θ) : star (Pi.single θ 1 : Θ → ℂ) ⬝ᵥ Pi.single θ 1 = 1 := by
  simp [dotProduct, Pi.single_apply]

omit [Fintype Θ] [DecidableEq Θ] [Fintype K] [DecidableEq K] [DecidableEq ιB] in
theorem isDensity_pureState {v : ιB → ℂ} (hv : star v ⬝ᵥ v = 1) :
    IsDensity (pureState v) :=
  ⟨posSemidef_vecMulVec_self_star _, by rw [pureState, trace_vecMulVec, dotProduct_comm, hv]⟩

/-- **Perfect LOSQC discrimination with classical `θ` (at most two values) gives a perfect
post-information measurement**: a POVM `M` on Bob's input and a deterministic decoder `g` with
`Σ_y [g (cls k) y = k] ⟨b_k|M_y|b_k⟩ = 1` for every `k`.

Proof: contracting Alice's output turns the LOSQC strategy into a broadcasting strategy for
Bob's states whose recipients are each at least as successful as the joint guess
(`LOSQCStrategy.toQ`); the cross measurement of `Prop:classical-broadcasting-equal-2`
(`QStrategy.cross`) is then a measurement on Bob's input with a deterministic decoder. -/
theorem exists_det_of_losqc (hΘ : Fintype.card Θ ≤ 2) (cls : K → Θ)
    {b : K → ιB → ℂ} (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (h : LOSQCDistinguishable (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b) :
    ∃ (Y : Type) (_ : Fintype Y) (M : FinitePOVM ιB Y) (g : Θ → Y → K),
      ∀ k, ∑ y, (if g (cls k) y = k then 1 else 0) *
        (trace (M.effect y * pureState (b k))).re = 1 := by
  obtain ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, hS⟩ := h
  set Q := S.toQ (fun θ : Θ => (Pi.single θ 1 : Θ → ℂ)) star_single_dot
  set ρ : Θ → K → Matrix ιB ιB ℂ := fun _ k => pureState (b k)
  have hA : ∀ k, Q.probA ρ (cls k) k = 1 := fun k =>
    le_antisymm (Q.probA_le_one (isDensity_pureState (hb k))) (by
      rw [S.probA_toQ _ _ (fun _ k => b k)]
      exact (hS k).symm.le.trans (S.prob_le_margA _ _ k))
  have hB : ∀ k, Q.probB ρ (cls k) k = 1 := fun k =>
    le_antisymm (Q.probB_le_one (isDensity_pureState (hb k))) (by
      rw [S.probB_toQ _ _ (fun _ k => b k)]
      exact (hS k).symm.le.trans (S.prob_le_margB _ _ k))
  rcases isEmpty_or_cover_of_card_le_two hΘ with hE | ⟨θ₀, θ₁, hcov⟩
  · exact ⟨Unit, inferInstance, trivialPOVM, fun θ => isEmptyElim θ,
      fun k => isEmptyElim (cls k)⟩
  · set T := Q.cross θ₀ θ₁ (· = θ₀)
    refine ⟨K × K, inferInstance, T.povm, fun θ jk => if θ = θ₀ then jk.1 else jk.2,
      fun k => ?_⟩
    have hT : T.prob ρ (cls k) k = 1 := by
      rw [(Q.prob_cross_cover hcov ρ (cls k) k).1]
      split_ifs
      · exact hA k
      · exact hB k
    exact hT

/-- **`lem:C2-Cd-LOSQC-to-LOSCC-reduction`**: if Alice's states are classical labels `|θ⟩`
with at most two values of `θ` and Bob's are arbitrary unit vectors `|b_k⟩` (labels `k` with
classical part `cls k`, so the label sets of the two values of `θ` may have different sizes),
perfect LOSQC discrimination implies perfect LOSCC discrimination: `classicalLOSCC` implements
the measurement of `exists_det_of_losqc` with classical communication. -/
theorem losccDistinguishable_of_losqc (hΘ : Fintype.card Θ ≤ 2) (cls : K → Θ)
    {b : K → ιB → ℂ} (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (h : LOSQCDistinguishable (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b) :
    LOSCCDistinguishable (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b := by
  obtain ⟨Y, _, M, g, hg⟩ := exists_det_of_losqc hΘ cls hb h
  exact ⟨Unit, ιB, Θ, Y, Unit, Unit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    classicalLOSCC M g, fun k => by rw [classicalLOSCC_prob]; exact hg k⟩

end Reduction

/-! ### Exchanging the two parties -/

section Swap

variable {ιA ιB K : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype K]

theorem dot_kron_swap {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X X ℂ)
    (N : Matrix Y Y ℂ) (w : X × Y → ℂ) :
    star (fun p : Y × X => w (p.2, p.1)) ⬝ᵥ ((N ⊗ₖ M) *ᵥ fun p : Y × X => w (p.2, p.1)) =
      star w ⬝ᵥ ((M ⊗ₖ N) *ᵥ w) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => by ring

/-- The same LOSQC strategy with the parties' names exchanged. -/
def LOSQCStrategy.swap {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₁]
    [DecidableEq B₁] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]
    (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) : LOSQCStrategy ιB ιA B₀ A₁ A₀ B₁ K where
  U := S.V
  U_isometry := S.V_isometry
  V := S.U
  V_isometry := S.U_isometry
  alice := S.bob
  bob := S.alice

theorem LOSQCStrategy.prob_swap {A₀ B₁ B₀ A₁ : Type} [Fintype A₀] [DecidableEq A₀]
    [Fintype B₁] [DecidableEq B₁] [Fintype B₀] [DecidableEq B₀] [Fintype A₁] [DecidableEq A₁]
    (S : LOSQCStrategy ιA ιB A₀ B₁ B₀ A₁ K) (a : ιA → ℂ) (b : ιB → ℂ) (k : K) :
    S.swap.prob b a k = S.prob a b k := by
  have hout : S.swap.out b a = fun p => S.out a b (p.2, p.1) := by
    funext p
    simp only [LOSQCStrategy.out, LOSQCStrategy.swap]
    ring
  unfold LOSQCStrategy.prob
  rw [hout]
  exact congrArg Complex.re (dot_kron_swap _ _ _)

/-- The same LOSCC strategy with the parties' names exchanged. -/
def LOSCCStrategy.swap {A' B' X Y Ea Eb : Type} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb]
    (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) : LOSCCStrategy ιB ιA B' A' Y X Eb Ea K where
  instA := S.instB
  instB := S.instA
  alice := S.bob
  bob := S.alice

theorem LOSCCStrategy.prob_swap {A' B' X Y Ea Eb : Type} [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] [Fintype X] [Fintype Y] [Fintype Ea] [Fintype Eb]
    (S : LOSCCStrategy ιA ιB A' B' X Y Ea Eb K) (a : ιA → ℂ) (b : ιB → ℂ) (k : K) :
    S.swap.prob b a k = S.prob a b k := by
  simp only [LOSCCStrategy.prob, LOSCCStrategy.swap]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- `Pr_LOSQC` does not depend on which party is called Alice. -/
theorem losqcValue_swap (p : K → ℝ) (a : K → ιA → ℂ) (b : K → ιB → ℂ) :
    losqcValue p b a = losqcValue p a b := by
  refine sSup_eq_of_dominate ?_ ?_
  · rintro s ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩
    exact ⟨_, ⟨B₀, A₁, A₀, B₁, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, S.swap, rfl⟩,
      le_of_eq (Finset.sum_congr rfl fun k _ => by rw [S.prob_swap])⟩
  · rintro s ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩
    exact ⟨_, ⟨B₀, A₁, A₀, B₁, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, S.swap, rfl⟩,
      le_of_eq (Finset.sum_congr rfl fun k _ => by rw [S.prob_swap])⟩

/-- `Pr_LOSCC` does not depend on which party is called Alice. -/
theorem losccValue_swap (p : K → ℝ) (a : K → ιA → ℂ) (b : K → ιB → ℂ) :
    losccValue p b a = losccValue p a b := by
  refine sSup_eq_of_dominate ?_ ?_
  · rintro s ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, rfl⟩
    exact ⟨_, ⟨B', A', Y, X, Eb, Ea, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, S.swap, rfl⟩,
      le_of_eq (Finset.sum_congr rfl fun k _ => by rw [S.prob_swap])⟩
  · rintro s ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, rfl⟩
    exact ⟨_, ⟨B', A', Y, X, Eb, Ea, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, S.swap, rfl⟩,
      le_of_eq (Finset.sum_congr rfl fun k _ => by rw [S.prob_swap])⟩

end Swap

/-! ### `cor:LOSQC-claims-from-ortho-broadcast` -/

section Claims

variable {Θ K ιB : Type} [Fintype Θ] [DecidableEq Θ] [Fintype K] [DecidableEq K] [Fintype ιB]
  [DecidableEq ιB]

/-- The prior of the induced broadcasting ensemble: `p(θ, k) = p(k)` when `k` has classical
part `θ`, and `0` otherwise (the label set of `θ` is `{k : cls k = θ}`). -/
def classPrior (cls : K → Θ) (p : K → ℝ) (θ : Θ) (k : K) : ℝ := if cls k = θ then p k else 0

omit [Fintype ιB] [DecidableEq ιB] [DecidableEq K] in
theorem score_classPrior (cls : K → Θ) (p : K → ℝ) (P : Θ → K → ℝ) :
    score (classPrior cls p) P = ∑ k, p k * P (cls k) k := by
  simp only [score, classPrior]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

/-- **`Pr_LOSCC = P_p-i`** for product ensembles whose first party's states are classical
labels `|cls k⟩`: perfect or not, LOSCC discrimination of `{|cls k⟩|b_k⟩}` with prior `p` has the
post-information value of Bob's induced ensemble. -/
theorem losccValue_eq_piValue [Nonempty K] (cls : K → Θ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (b : K → ιB → ℂ) :
    losccValue p (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b =
      piValue (classPrior cls p) fun _ k => pureState (b k) := by
  refine sSup_eq_of_dominate ?_ ?_
  · rintro s ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, rfl⟩
    classical
    refine ⟨_, ⟨Y, inferInstance, inferInstance,
      S.toPostInfo (fun θ : Θ => (Pi.single θ 1 : Θ → ℂ)) star_single_dot, rfl⟩, ?_⟩
    rw [score_classPrior]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (S.prob_le_toPostInfo (fun θ : Θ => (Pi.single θ 1 : Θ → ℂ))
        star_single_dot (ρ := fun _ k => pureState (b k)) (θ := cls k) (k := k) (b := b k) rfl)
        (hp k)
  · rintro t ⟨X, _, _, T, rfl⟩
    obtain ⟨g, hg⟩ := T.exists_det_ge (classPrior cls p) fun _ k => pureState (b k)
    refine ⟨_, ⟨Unit, ιB, Θ, X, Unit, Unit, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      classicalLOSCC T.povm g, rfl⟩, hg.trans (le_of_eq ?_)⟩
    rw [score_classPrior]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [classicalLOSCC_prob]
    rfl

/-- **`Pr_LOSCC = P_c-bc = P_p-i`** (`cor:LOSQC-claims-from-ortho-broadcast`, first point, with
the classical party named Alice). -/
theorem losccValue_eq_cbcValue [Nonempty K] (cls : K → Θ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (b : K → ιB → ℂ) :
    losccValue p (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b =
      cbcValue (classPrior cls p) fun _ k => pureState (b k) := by
  rw [losccValue_eq_piValue cls hp, cbcValue_eq_piValue]

/-- **`Pr_LOSQC = Pr_LOSCC` with two classical values** (`cor:LOSQC-claims-from-ortho-broadcast`,
second point, with the classical party named Alice): every LOSQC strategy is matched by an LOSCC
strategy (through `LOSQCStrategy.toQ`, the cross measurement and a deterministic decoder), and
every LOSCC strategy by an LOSQC one (`quantumLOSQC`). -/
theorem losqcValue_eq_losccValue [Nonempty K] (hΘ : Fintype.card Θ ≤ 2) (cls : K → Θ)
    {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (b : K → ιB → ℂ) :
    losqcValue p (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b =
      losccValue p (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b := by
  set ρ : Θ → K → Matrix ιB ιB ℂ := fun _ k => pureState (b k)
  refine sSup_eq_of_dominate ?_ ?_
  · rintro s ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, rfl⟩
    set Q := S.toQ (fun θ : Θ => (Pi.single θ 1 : Θ → ℂ)) star_single_dot
    have hmin : ∑ k, p k * S.prob (Pi.single (cls k) 1) (b k) k ≤
        min (score (classPrior cls p) (Q.probA ρ)) (score (classPrior cls p) (Q.probB ρ)) := by
      refine le_min ?_ ?_
      · rw [score_classPrior]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
        rw [S.probA_toQ _ _ (fun _ k => b k)]
        exact S.prob_le_margA _ _ k
      · rw [score_classPrior]
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
        rw [S.probB_toQ _ _ (fun _ k => b k)]
        exact S.prob_le_margB _ _ k
    rcases isEmpty_or_cover_of_card_le_two hΘ with hE | ⟨θ₀, θ₁, hcov⟩
    · obtain ⟨k⟩ := ‹Nonempty K›
      exact (hE.false (cls k)).elim
    obtain ⟨T, hT⟩ := Q.exists_postInfo_ge hcov (classPrior cls p) ρ
    obtain ⟨g, hg⟩ := T.exists_det_ge (classPrior cls p) ρ
    refine ⟨_, ⟨Unit, ιB, Θ, K × K, Unit, Unit, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      classicalLOSCC T.povm g, rfl⟩, (hmin.trans hT).trans (hg.trans (le_of_eq ?_))⟩
    rw [score_classPrior]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [classicalLOSCC_prob]
    rfl
  · rintro t ⟨A', B', X, Y, Ea, Eb, _, _, _, _, _, _, _, _, S, rfl⟩
    classical
    set T := S.toPostInfo (fun θ : Θ => (Pi.single θ 1 : Θ → ℂ)) star_single_dot
    obtain ⟨g, hg⟩ := T.exists_det_ge (classPrior cls p) ρ
    have hle : ∑ k, p k * S.prob (Pi.single (cls k) 1) (b k) k ≤
        score (classPrior cls p) (T.prob ρ) := by
      rw [score_classPrior]
      exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (S.prob_le_toPostInfo (fun θ : Θ => (Pi.single θ 1 : Θ → ℂ))
        star_single_dot (ρ := fun _ k => pureState (b k)) (θ := cls k) (k := k) (b := b k) rfl)
        (hp k)
    refine ⟨_, ⟨Θ, Θ, Y × ιB, Y, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, quantumLOSQC T.povm g, rfl⟩,
      hle.trans (hg.trans (le_of_eq ?_))⟩
    rw [score_classPrior]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [quantumLOSQC_prob]
    rfl

end Claims

end NLQC.Core.Broadcast
