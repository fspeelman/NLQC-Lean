module

public import NLQC.Core.CDQS.RouteStructure

@[expose] public section

/-!
# Rank lower bounds for one-sided-perfect `f`-routing

Asadi–Culf–May (arXiv:2402.18647v4, Section 3) and Hasegawa–Mataraarachchi
(arXiv:2609.24291v1, `prop:acm`, `thm:main`), for `ControlledNLQC` protocols with Alice's
quantum input `Q`, no quantum input for Bob (`Unit`), and outputs in `Q` for both parties.

* `firstRound`, `aliceMid`, `bobMid`: the state after the communication round, as an isometry
  `Q → M ⊗ M'` (`M = K_A × M_B` Alice's systems, `M' = K_B × M_A` Bob's), and its two
  orderings. `routeOutput_false`, `routeOutput_true`: Alice's (Bob's) output is her (his)
  decoder applied to `M` (`M'`).
* `routeStructure P x y`: the structure function `g(x, y)` of `def:structurefunction`,
  computed from the reference/Bob state `ρ_{Q̄M'}` of `bobMid`.
* `routeStructure_eq_zero_of_perfect` (`lemma:f=0tensorproduct`, first half): perfect recovery
  by Alice forces `g = 0`.
* `scoreU_routeOutput_true_of_routeStructure_eq_zero` (second half): if `g = 0`, Bob recovers
  with entanglement fidelity exactly `1/d²`.
* `rank_routeStructureMatrix_le`: the matrix `g` has real rank at most `SR(η)⁴`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Maps

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq ι]
  [DecidableEq α]

omit [Fintype κ] in
/-- Tracing out the second laboratory after `Φ ⊗ Ψ`, for trace-preserving `Ψ`. -/
theorem ptraceB_comp_kronMap_of_trace {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΨ : ∀ X, (Ψ X).trace = X.trace) :
    (ptraceB κ β).comp (kronMap Φ Ψ) = Φ.comp (ptraceB ι α) := by
  apply linearMap_ext_kronecker
  intro A B
  have h1 : ∀ (C : Matrix κ κ ℂ) (D : Matrix β β ℂ), ptraceB κ β (C ⊗ₖ D) = D.trace • C := by
    intro C D
    ext i j
    simp [Matrix.trace, Finset.mul_sum, mul_comm]
  have h2 : ptraceB ι α (A ⊗ₖ B) = B.trace • A := by
    ext i j
    simp [Matrix.trace, Finset.mul_sum, mul_comm]
  rw [LinearMap.comp_apply, kronMap_kronecker, h1, hΨ, LinearMap.comp_apply, h2, map_smul]

omit [Fintype β] in
/-- Tracing out the first laboratory after `Φ ⊗ Ψ`, for trace-preserving `Φ`. -/
theorem ptraceA_comp_kronMap_of_trace {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    {Ψ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ} (hΦ : ∀ X, (Φ X).trace = X.trace) :
    (ptraceA κ β).comp (kronMap Φ Ψ) = Ψ.comp (ptraceA ι α) := by
  apply linearMap_ext_kronecker
  intro A B
  have h1 : ∀ (C : Matrix κ κ ℂ) (D : Matrix β β ℂ), ptraceA κ β (C ⊗ₖ D) = C.trace • D := by
    intro C D
    ext i j
    simp [Matrix.trace, Finset.sum_mul]
  have h2 : ptraceA ι α (A ⊗ₖ B) = A.trace • B := by
    ext i j
    simp [Matrix.trace, Finset.sum_mul]
  rw [LinearMap.comp_apply, kronMap_kronecker, h1, hΦ, LinearMap.comp_apply, h2, map_smul]

omit [Fintype κ] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] in
theorem ptraceB_comp_reindexMap_prodComm :
    (ptraceB κ ι).comp (reindexMap (Equiv.prodComm ι κ)) = ptraceA ι κ := by
  ext X a b
  simp

end Maps

theorem trace_channelOf_isometry {ι κ ε : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype ε] {F : Matrix (κ × ε) ι ℂ} (hF : IsIsometry F) (X : Matrix ι ι ℂ) :
    (channelOf F X).trace = X.trace := by
  rw [channelOf_apply, trace_ptraceB, trace_mul_cycle, hF.conjTranspose_mul_self, Matrix.one_mul]

namespace ControlledNLQC

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The state after the communication round**: the isometry `Q → (K_A × M_A) × (K_B × M_B)`
of the first-round isometries applied to the input and the resource. -/
noncomputable def firstRound (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    Matrix ((P.KA × P.MA) × (P.KB × P.MB)) Q ℂ :=
  ((P.encA x ⊗ₖ P.encB y) * insertResource Q Unit P.resource).submatrix id
    (Equiv.prodUnique Q Unit).symm

/-- The first-round state grouped by the holder after the exchange: Alice's
`M = K_A × M_B` first, Bob's `M' = K_B × M_A` second. -/
noncomputable def aliceMid (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    Matrix ((P.KA × P.MB) × (P.KB × P.MA)) Q ℂ :=
  (P.firstRound x y).submatrix (exchangeEquiv P.KA P.MA P.KB P.MB) id

/-- The first-round state with Bob's `M'` first: `channelOf (bobMid P x y)` is the map
`Q → M'` producing the reference/Bob state `ρ_{Q̄M'}`. -/
noncomputable def bobMid (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    Matrix ((P.KB × P.MA) × (P.KA × P.MB)) Q ℂ :=
  (P.aliceMid x y).submatrix (Equiv.prodComm _ _) id

theorem isIsometry_firstRound (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    IsIsometry (P.firstRound x y) :=
  (((P.encA_isometry x).kronecker (P.encB_isometry y)).mul
    (isIsometry_insertResource _ P.resource_unit)).submatrix_equiv (Equiv.refl _) _

theorem isIsometry_aliceMid (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    IsIsometry (P.aliceMid x y) :=
  (P.isIsometry_firstRound x y).submatrix_equiv _ (Equiv.refl _)

theorem isIsometry_bobMid (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    IsIsometry (P.bobMid x y) :=
  (P.isIsometry_aliceMid x y).submatrix_equiv _ (Equiv.refl _)

/-- **The routed output**: Alice's output (`b = false`) or Bob's (`b = true`) as a map on `Q`. -/
noncomputable def routeOutput (P : ControlledNLQC X Y Q Unit Q Q) (b : Bool) (x : X) (y : Y) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ :=
  ((if b then ptraceA Q Q else ptraceB Q Q).comp (P.channel x y)).comp
    (reindexMap (Equiv.prodUnique Q Unit).symm)

theorem channelOf_aliceMid (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    (ptraceB (P.KA × P.MB) (P.KB × P.MA)).comp
      (((reindexMap (exchangeEquiv P.KA P.MA P.KB P.MB).symm).comp
        ((adConj (P.encA x ⊗ₖ P.encB y)).comp (adConj (insertResource Q Unit P.resource)))).comp
          (reindexMap (Equiv.prodUnique Q Unit).symm)) = channelOf (P.aliceMid x y) := by
  rw [channelOf_eq_comp, aliceMid, adConj_submatrix_left, firstRound,
    show ((P.encA x ⊗ₖ P.encB y) * insertResource Q Unit P.resource).submatrix id
      (Equiv.prodUnique Q Unit).symm = ((P.encA x ⊗ₖ P.encB y) *
        insertResource Q Unit P.resource).submatrix (Equiv.refl _) (Equiv.prodUnique Q Unit).symm
      from rfl, adConj_submatrix, ← adConj_comp_adConj]
  ext ρ i j
  simp

/-- **Alice's output** is her decoder applied to her mid-protocol systems `M`. -/
theorem routeOutput_false (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    P.routeOutput false x y = (channelOf (P.decA x y)).comp (channelOf (P.aliceMid x y)) := by
  have key := ptraceB_comp_kronMap_of_trace (Φ := channelOf (P.decA x y)) (Ψ := channelOf (P.decB x y))
    (trace_channelOf_isometry (P.decB_isometry x y))
  rw [← channelOf_aliceMid, routeOutput, channel_eq_comp]
  simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (kronMap _ _) (ptraceB Q Q), key]
  simp only [LinearMap.comp_assoc]

/-- **Bob's output** is his decoder applied to his mid-protocol systems `M'`. -/
theorem routeOutput_true (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    P.routeOutput true x y = (channelOf (P.decB x y)).comp (channelOf (P.bobMid x y)) := by
  have hB : channelOf (P.bobMid x y) =
      (ptraceA (P.KA × P.MB) (P.KB × P.MA)).comp (adConj (P.aliceMid x y)) := by
    rw [channelOf_eq_comp, bobMid, adConj_submatrix_left, ← LinearMap.comp_assoc,
      Equiv.prodComm_symm (P.KB × P.MA) (P.KA × P.MB), ptraceB_comp_reindexMap_prodComm]
  have key := ptraceA_comp_kronMap_of_trace (Φ := channelOf (P.decA x y)) (Ψ := channelOf (P.decB x y))
    (trace_channelOf_isometry (P.decA_isometry x y))
  rw [hB, routeOutput, channel_eq_comp]
  simp only [↓reduceIte, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (kronMap _ _) (ptraceA Q Q), key]
  simp only [LinearMap.comp_assoc]
  congr 2
  rw [aliceMid, adConj_submatrix_left, firstRound,
    show ((P.encA x ⊗ₖ P.encB y) * insertResource Q Unit P.resource).submatrix id
      (Equiv.prodUnique Q Unit).symm = ((P.encA x ⊗ₖ P.encB y) *
        insertResource Q Unit P.resource).submatrix (Equiv.refl _) (Equiv.prodUnique Q Unit).symm
      from rfl, adConj_submatrix, ← adConj_comp_adConj]
  ext ρ i j
  simp

/-! ### The structure function and its support -/

/-- **The structure function** `g(x, y) = ‖ρ_{Q̄M'} - I/d ⊗ ρ_{M'}‖₂²` of Asadi–Culf–May
(`def:structurefunction`), for the reference/Bob state after the communication round. -/
noncomputable def routeStructure (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) : ℝ :=
  structureFunction (channelOf (P.bobMid x y))

/-- The structure function as a real `X × Y` matrix. -/
noncomputable def routeStructureMatrix (P : ControlledNLQC X Y Q Unit Q Q) : Matrix X Y ℝ :=
  Matrix.of fun x y => P.routeStructure x y

theorem routeStructure_nonneg (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    0 ≤ P.routeStructure x y :=
  structureFunction_nonneg _

theorem scoreU_routeOutput_le_one [Nonempty Q] (P : ControlledNLQC X Y Q Unit Q Q) (b : Bool)
    (x : X) (y : Y) : scoreU 1 (P.routeOutput b x y) ≤ 1 := by
  cases b
  · rw [routeOutput_false, channelOf_comp_channelOf]
    exact scoreU_le_one isIsometry_one
      (isIsometry_stineComp (P.decA_isometry x y) (P.isIsometry_aliceMid x y))
  · rw [routeOutput_true, channelOf_comp_channelOf]
    exact scoreU_le_one isIsometry_one
      (isIsometry_stineComp (P.decB_isometry x y) (P.isIsometry_bobMid x y))

theorem scoreU_routeOutput_nonneg (P : ControlledNLQC X Y Q Unit Q Q) (b : Bool) (x : X)
    (y : Y) : 0 ≤ scoreU 1 (P.routeOutput b x y) := by
  cases b
  · rw [routeOutput_false, channelOf_comp_channelOf]
    exact scoreU_channelOf_nonneg _ _
  · rw [routeOutput_true, channelOf_comp_channelOf]
    exact scoreU_channelOf_nonneg _ _

/-- **Perfect recovery by Alice decouples the reference from Bob** (`lemma:f=0tensorproduct`,
first half): if Alice's output recovers `Q` with entanglement fidelity one, then
`ρ_{Q̄M'} = I/d ⊗ ρ_{M'}` and `g(x, y) = 0`. -/
theorem routeStructure_eq_zero_of_perfect [Nonempty Q] (P : ControlledNLQC X Y Q Unit Q Q)
    {x : X} {y : Y} (h : scoreU 1 (P.routeOutput false x y) = 1) : P.routeStructure x y = 0 := by
  rw [routeOutput_false] at h
  obtain ⟨τ, hτ⟩ := exists_replacement_of_scoreU_eq_one (P.isIsometry_aliceMid x y)
    (P.decA_isometry x y) h
  exact (structureFunction_eq_zero_iff _).mpr ⟨τ, hτ⟩

/-- **A decoupled reference cannot be recovered by Bob** (`lemma:f=0tensorproduct`, second
half): if `g(x, y) = 0` then Bob's output has entanglement fidelity exactly `1/d²`. -/
theorem scoreU_routeOutput_true_of_routeStructure_eq_zero [Nonempty Q]
    (P : ControlledNLQC X Y Q Unit Q Q) {x : X} {y : Y} (h : P.routeStructure x y = 0) :
    scoreU 1 (P.routeOutput true x y) = 1 / (Fintype.card Q : ℝ) ^ 2 := by
  obtain ⟨τ, hτ⟩ := (structureFunction_eq_zero_iff _).mp h
  rw [routeOutput_true,
    scoreU_comp_of_replacement (trace_channelOf_isometry (P.decB_isometry x y)) hτ]
  obtain ⟨q⟩ := ‹Nonempty Q›
  have htr := trace_channelOf_isometry (P.isIsometry_bobMid x y) (single q q 1)
  rw [hτ, Matrix.trace_smul, Matrix.trace_single_eq_same, one_smul] at htr
  rw [htr, Complex.one_re]

/-! ### One-sided routing correctness -/

/-- **`(ε₀, ε₁)`-correct `f`-routing in the fidelity convention** of Asadi–Culf–May
(`def:qubitfrouting`) and Hasegawa–Mataraarachchi (`def:f-routing`): on every input the party
selected by `f x y` (Alice for `false`, Bob for `true`) outputs a state whose root fidelity
`F(σ, Ψ⁺) = √⟨Ψ⁺|σ|Ψ⁺⟩` with the maximally entangled state is at least `1 - ε`.
(`NLQC.Core.rootFidelity_choiMatrix_maximallyEntangledInput` identifies `√(scoreU 1 Φ)` with the Uhlmann root
fidelity.) -/
def IsRouteFidelity (P : ControlledNLQC X Y Q Unit Q Q) (f : X → Y → Bool) (ε₀ ε₁ : ℝ) :
    Prop :=
  ∀ x y, 1 - (if f x y then ε₁ else ε₀) ≤ √(scoreU 1 (P.routeOutput (f x y) x y))

/-- **Zero support**: a protocol perfect on the `false` inputs has `g = 0` there. -/
theorem IsRouteFidelity.routeStructure_eq_zero [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsRouteFidelity P f 0 ε₁) {x : X} {y : Y}
    (hf : f x y = false) : P.routeStructure x y = 0 := by
  have h := hP x y
  rw [hf] at h
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Real.one_le_sqrt] at h
  exact P.routeStructure_eq_zero_of_perfect
    (le_antisymm (P.scoreU_routeOutput_le_one false x y) h)

/-- **Positive support**: on the `true` inputs, recovery with root fidelity above `1/d`
(error `ε₁ < 1 - 1/d`) forces `g > 0`. For a qubit the threshold is `ε₁ < 1/2`. -/
theorem IsRouteFidelity.routeStructure_pos [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {ε₀ ε₁ : ℝ} (hP : IsRouteFidelity P f ε₀ ε₁)
    (hε : ε₁ < 1 - 1 / Fintype.card Q) {x : X} {y : Y} (hf : f x y = true) :
    0 < P.routeStructure x y := by
  refine lt_of_le_of_ne (P.routeStructure_nonneg x y) fun h0 => ?_
  have h := hP x y
  rw [hf] at h
  simp only [↓reduceIte] at h
  rw [P.scoreU_routeOutput_true_of_routeStructure_eq_zero h0.symm] at h
  have hd : (0 : ℝ) ≤ 1 / Fintype.card Q := by positivity
  rw [show 1 / (Fintype.card Q : ℝ) ^ 2 = (1 / Fintype.card Q) ^ 2 by ring,
    Real.sqrt_sq hd] at h
  linarith

/-! ### The rank bound -/

section Rank

variable (P : ControlledNLQC X Y Q Unit Q Q) {r : ℕ} (U : Matrix P.RA (Fin r) ℂ)
  (V : Matrix (Fin r) P.RB ℂ)

/-- Alice's factor `a_i^x(k_A, m_A, q) = Σ_ρ ⟨k_A m_A| E_A^x |q ρ⟩ u_i(ρ)` of the first-round
state, for a resource `η = Σ_i u_i ⊗ v_i`. -/
def routeFactorA (i : Fin r) (x : X) (kA : P.KA) (mA : P.MA) (q : Q) : ℂ :=
  ∑ ρ, P.encA x (kA, mA) (q, ρ) * U ρ i

/-- Bob's factor `b_i^y(k_B, m_B) = Σ_σ ⟨k_B m_B| E_B^y |σ⟩ v_i(σ)`. -/
def routeFactorB (i : Fin r) (y : Y) (kB : P.KB) (mB : P.MB) : ℂ :=
  ∑ σ, P.encB y (kB, mB) ((), σ) * V i σ

theorem firstRound_apply_eq_sum (hUV : resourceMatrix P.resource = U * V) (x : X) (y : Y)
    (kA : P.KA) (mA : P.MA) (kB : P.KB) (mB : P.MB) (q : Q) :
    P.firstRound x y ((kA, mA), (kB, mB)) q =
      ∑ i, routeFactorA P U i x kA mA q * routeFactorB P V i y kB mB := by
  classical
  have hη : ∀ ρ σ, P.resource (ρ, σ) = ∑ i, U ρ i * V i σ := fun ρ σ => by
    rw [← resourceMatrix_apply P.resource ρ σ, hUV, Matrix.mul_apply]
  simp only [firstRound, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, kroneckerMap_apply,
    insertResource_apply, Fintype.sum_prod_type, Equiv.prodUnique_symm_apply, routeFactorA,
    routeFactorB, hη]
  rw [Fintype.sum_eq_single q fun a ha => by simp [ha]]
  simp only [↓reduceIte, one_mul, Fintype.sum_unique, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun ρ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  ring

/-- Alice's Gram factor
`α_{ij}^x((m_A, q), (m_A', q')) = d⁻¹ Σ_{k_A} a_i^x(k_A, m_A, q) conj(a_j^x(k_A, m_A', q'))`. -/
noncomputable def routeGramA (s : Fin r × Fin r) (x : X) (u : (P.MA × Q) × (P.MA × Q)) : ℂ :=
  (Fintype.card Q : ℂ)⁻¹ * ∑ kA, routeFactorA P U s.1 x kA u.1.1 u.1.2 *
    star (routeFactorA P U s.2 x kA u.2.1 u.2.2)

/-- Bob's Gram factor `β_{ij}^y(k_B, k_B') = Σ_{m_B} b_i^y(k_B, m_B) conj(b_j^y(k_B', m_B))`. -/
def routeGramB (s : Fin r × Fin r) (y : Y) (v : P.KB × P.KB) : ℂ :=
  ∑ mB, routeFactorB P V s.1 y v.1 mB * star (routeFactorB P V s.2 y v.2 mB)

theorem bobMid_apply (x : X) (y : Y) (kB : P.KB) (mA : P.MA) (kA : P.KA) (mB : P.MB) (q : Q) :
    P.bobMid x y ((kB, mA), (kA, mB)) q = P.firstRound x y ((kA, mA), (kB, mB)) q := rfl

/-- **The reference/Bob state is a sum of `d_E²` product terms**:
`ρ_{Q̄M'} = Σ_{i,j} α_{ij}^x ⊗ β_{ij}^y`. -/
theorem choiMatrix_bobMid_apply (hUV : resourceMatrix P.resource = U * V) (x : X) (y : Y)
    (kB kB' : P.KB) (mA mA' : P.MA) (q q' : Q) :
    choiMatrix (channelOf (P.bobMid x y)) ((kB, mA), q) ((kB', mA'), q') =
      ∑ s, routeGramA P U s x ((mA, q), (mA', q')) * routeGramB P V s y (kB, kB') := by
  let F : P.KA → P.MB → Fin r → Fin r → ℂ := fun kA mB i j =>
    (routeFactorA P U i x kA mA q * star (routeFactorA P U j x kA mA' q')) *
      (routeFactorB P V i y kB mB * star (routeFactorB P V j y kB' mB))
  have h1 : ∀ kA mB, P.bobMid x y ((kB, mA), (kA, mB)) q *
      star (P.bobMid x y ((kB', mA'), (kA, mB)) q') = ∑ i, ∑ j, F kA mB i j := by
    intro kA mB
    rw [bobMid_apply, bobMid_apply, firstRound_apply_eq_sum P U V hUV,
      firstRound_apply_eq_sum P U V hUV, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [F, star_mul']
    ring
  calc _ = (Fintype.card Q : ℂ)⁻¹ * ∑ kA, ∑ mB, ∑ i, ∑ j, F kA mB i j := by
        rw [choiMatrix_channelOf, Fintype.sum_prod_type]
        simp only [h1]
    _ = (Fintype.card Q : ℂ)⁻¹ * ∑ i, ∑ j, ∑ kA, ∑ mB, F kA mB i j := by
        rw [NLQC.Math.sum_comm_pairs]
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [routeGramA, routeGramB]
        rw [mul_assoc, Finset.sum_mul_sum]

/-- The `x`-factor of the defect `ρ_{Q̄M'} - I/d ⊗ ρ_{M'}`. -/
noncomputable def routeDefectA (s : Fin r × Fin r) (x : X) (u : (P.MA × Q) × (P.MA × Q)) : ℂ :=
  routeGramA P U s x u - (∑ p, routeGramA P U s x ((u.1.1, p), (u.2.1, p))) *
    (if u.1.2 = u.2.2 then (Fintype.card Q : ℂ)⁻¹ else 0)

theorem choiDefect_bobMid_apply (hUV : resourceMatrix P.resource = U * V) (x : X) (y : Y)
    (kB kB' : P.KB) (mA mA' : P.MA) (q q' : Q) :
    choiDefect (channelOf (P.bobMid x y)) ((kB, mA), q) ((kB', mA'), q') =
      ∑ s, routeDefectA P U s x ((mA, q), (mA', q')) * routeGramB P V s y (kB, kB') := by
  have hc : ∀ a b, (Fintype.card Q : ℂ)⁻¹ *
      channelOf (P.bobMid x y) (single a b 1) (kB, mA) (kB', mA') =
      choiMatrix (channelOf (P.bobMid x y)) ((kB, mA), a) ((kB', mA'), b) := fun _ _ => rfl
  rw [choiDefect_apply]
  simp only [hc, choiMatrix_bobMid_apply P U V hUV, routeDefectA, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The regrouping `(((k_B, m_A), q), ((k_B', m_A'), q')) ↦ (((m_A, q), (m_A', q')), (k_B, k_B'))`
of the entries of an operator on `(K × M) × Q`. -/
def defectIndexEquiv (K M Q : Type) :
    ((K × M) × Q) × ((K × M) × Q) ≃ ((M × Q) × (M × Q)) × (K × K) where
  toFun p := (((p.1.1.2, p.1.2), (p.2.1.2, p.2.2)), (p.1.1.1, p.2.1.1))
  invFun w := (((w.2.1, w.1.1.1), w.1.1.2), ((w.2.2, w.1.2.1), w.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The structure function separates** (Asadi–Culf–May, Lemma 3.5): with `η = Σ_i u_i ⊗ v_i`,
`g(x, y) = Σ_{u, v} |Σ_{i,j} A_{ij}^x(u) β_{ij}^y(v)|²`. -/
theorem routeStructure_eq_sum (hUV : resourceMatrix P.resource = U * V) (x : X) (y : Y) :
    P.routeStructure x y = ∑ u, ∑ v,
      Complex.normSq (∑ s, routeDefectA P U s x u * routeGramB P V s y v) := by
  rw [routeStructure, structureFunction]
  refine (Fintype.sum_prod_type' _).symm.trans ?_
  refine (Fintype.sum_equiv (defectIndexEquiv P.KB P.MA Q) _
    (fun w => Complex.normSq (∑ s, routeDefectA P U s x w.1 * routeGramB P V s y w.2))
    fun p => ?_).trans (Fintype.sum_prod_type' fun u v =>
      Complex.normSq (∑ s, routeDefectA P U s x u * routeGramB P V s y v))
  obtain ⟨⟨⟨kB, mA⟩, q⟩, ⟨⟨kB', mA'⟩, q'⟩⟩ := p
  rw [choiDefect_bobMid_apply P U V hUV]
  rfl

end Rank

/-- **The rank bound** (Asadi–Culf–May, Lemma 3.5 and `eq:rankbound`): the structure matrix
`g` of an `f`-routing protocol whose resource has Schmidt rank `d_E` has real rank at most
`d_E⁴`. No correctness assumption is needed. -/
theorem rank_routeStructureMatrix_le [Fintype Y] (P : ControlledNLQC X Y Q Unit Q Q) :
    P.routeStructureMatrix.rank ≤ schmidtRank P.resource ^ 4 := by
  obtain ⟨U, V, hUV⟩ := NLQC.Math.exists_eq_mul_rank (resourceMatrix P.resource)
  have h : P.routeStructureMatrix = Matrix.of fun x y => ∑ u, ∑ v,
      Complex.normSq (∑ s, routeDefectA P U s x u * routeGramB P V s y v) := by
    ext x y
    exact routeStructure_eq_sum P U V hUV x y
  rw [h]
  refine (NLQC.Math.rank_normSq_sum_le _ _).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, schmidtRank]
  ring


/-! ### The diamond-error convention -/

/-- **`f`-routing with one error per input class**, in our convention: the receiving party's
output (Alice's for `false`, Bob's for `true`) is within diamond error `δ₀` (resp. `δ₁`, half
the diamond norm) of the identity. `IsRoute P f δ` is the case `δ₀ = δ₁ = δ`. -/
def IsRouteErr (P : ControlledNLQC X Y Q Unit Q Q) (f : X → Y → Bool) (δ₀ δ₁ : ℝ) : Prop :=
  ∀ x y, diamondError ((if f x y then ptraceA Q Q else ptraceB Q Q).comp (P.channel x y))
    (ptraceB Q Unit) ≤ if f x y then δ₁ else δ₀

theorem isRouteErr_self_iff {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {δ : ℝ} :
    IsRouteErr P f δ δ ↔ IsRoute P f δ := by
  simp only [IsRouteErr, ite_self, IsRoute]

theorem diamondError_routeOutput_le (P : ControlledNLQC X Y Q Unit Q Q) (b : Bool) (x : X)
    (y : Y) : diamondError (P.routeOutput b x y) LinearMap.id ≤
      diamondError ((if b then ptraceA Q Q else ptraceB Q Q).comp (P.channel x y))
        (ptraceB Q Unit) := by
  have hid : (ptraceB Q Unit).comp (reindexMap (Equiv.prodUnique Q Unit).symm) =
      LinearMap.id := by
    ext X i j
    simp
  rw [routeOutput, ← hid]
  exact diamondError_comp_channel_le (isChannel_reindexMap _) _ _

theorem one_sub_diamondError_le_scoreU [Nonempty Q] (P : ControlledNLQC X Y Q Unit Q Q)
    (b : Bool) (x : X) (y : Y) :
    1 - diamondError (P.routeOutput b x y) LinearMap.id ≤ scoreU 1 (P.routeOutput b x y) := by
  have hc : (choiMatrix (P.routeOutput b x y)).trace = 1 := by
    cases b
    · rw [routeOutput_false, channelOf_comp_channelOf]
      exact trace_choiMatrix_channelOf_eq_one
        (isIsometry_stineComp (P.decA_isometry x y) (P.isIsometry_aliceMid x y))
    · rw [routeOutput_true, channelOf_comp_channelOf]
      exact trace_choiMatrix_channelOf_eq_one
        (isIsometry_stineComp (P.decB_isometry x y) (P.isIsometry_bobMid x y))
  have h := one_sub_scoreU_le_diamondError isIsometry_one _ hc
  have hid : adConj (1 : Matrix Q Q ℂ) = LinearMap.id := by
    ext X i j
    simp
  rw [hid] at h
  linarith

/-- **Bridge to the fidelity convention**: diamond error `δ` (half norm) implies entanglement
fidelity `≥ 1 - δ`, hence root fidelity `≥ 1 - δ`. -/
theorem IsRouteErr.isRouteFidelity [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {δ₀ δ₁ : ℝ} (h : IsRouteErr P f δ₀ δ₁) : IsRouteFidelity P f δ₀ δ₁ := by
  intro x y
  have h1 := (P.diamondError_routeOutput_le (f x y) x y).trans (h x y)
  have h2 := P.one_sub_diamondError_le_scoreU (f x y) x y
  have hs0 := P.scoreU_routeOutput_nonneg (f x y) x y
  have hs1 := P.scoreU_routeOutput_le_one (f x y) x y
  set s := scoreU 1 (P.routeOutput (f x y) x y)
  have hsq : s ≤ √s := by
    calc s = √(s ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √s := Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-! ### Role swap, sign rank and cost -/

theorem routeOutput_swapRoles (P : ControlledNLQC X Y Q Unit Q Q) (b : Bool) (x : X) (y : Y) :
    P.swapRoles.routeOutput b x y = P.routeOutput (!b) x y := by
  rw [routeOutput, routeOutput, channel_swapRoles, ← LinearMap.comp_assoc
    (P.channel x y) (reindexMap (Equiv.prodComm Q Q))]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, ptraceB_comp_reindex_swap]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, ptraceA_comp_reindex_swap]

/-- **Negating the function**: the role swap of an `(ε₀, ε₁)`-correct protocol for `f` is an
`(ε₁, ε₀)`-correct protocol for `¬f`, with the same resource. -/
theorem IsRouteFidelity.swapRoles {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool}
    {ε₀ ε₁ : ℝ} (hP : IsRouteFidelity P f ε₀ ε₁) :
    IsRouteFidelity P.swapRoles (fun x y => !f x y) ε₁ ε₀ := by
  intro x y
  have h := hP x y
  rw [routeOutput_swapRoles, Bool.not_not]
  cases hf : f x y <;> simpa [hf] using h

theorem one_le_schmidtRank_resource (P : ControlledNLQC X Y Q Unit Q Q) :
    1 ≤ schmidtRank P.resource := by
  by_contra h
  have h0 : resourceMatrix P.resource = 0 :=
    NLQC.Math.eq_zero_of_rank_eq_zero (by rw [← schmidtRank]; omega)
  have hu := P.resource_unit
  have : ∀ p, P.resource p = 0 := fun p => by
    simpa using congrFun (congrFun h0 p.1) p.2
  simp [IsUnitVector, this] at hu

/-- **Hasegawa–Mataraarachchi, `thm:main`** (perfect on the `false` inputs): a protocol that is
perfect when `f = 0` and recovers with root fidelity `> 1/d` when `f = 1` has
`signrank(S_f) ≤ d_E⁴ + 1`, `d_E` the Schmidt rank of its resource. -/
theorem signRank_le_of_isRouteFidelity [Fintype X] [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteFidelity P f 0 ε)
    (hε : ε < 1 - 1 / Fintype.card Q) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  (NLQC.Math.signRank_le_rank_add_one f P.routeStructureMatrix
    (fun _ _ hf => hP.routeStructure_eq_zero hf) (fun _ _ hf => hP.routeStructure_pos hε hf)).trans
    (Nat.add_le_add_right P.rank_routeStructureMatrix_le 1)

/-- **`thm:main`, the symmetric statement** (perfect on the `true` inputs), by negating `f`. -/
theorem signRank_le_of_isRouteFidelity' [Fintype X] [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteFidelity P f ε 0)
    (hε : ε < 1 - 1 / Fintype.card Q) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 := by
  rw [← NLQC.Math.signRank_not]
  exact signRank_le_of_isRouteFidelity (P := P.swapRoles) hP.swapRoles hε

/-- The logarithmic form: `signrank ≤ d⁴ + 1` gives `¼ log₂ max(1, signrank - 1) ≤ log₂ d`. -/
theorem logb_max_signRank_le [Fintype Y] {f : X → Y → Bool} {d : ℕ} (hd : 1 ≤ d)
    (h : NLQC.Math.signRank f ≤ d ^ 4 + 1) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 4 ≤ Real.logb 2 d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h' : (NLQC.Math.signRank f : ℝ) ≤ (d : ℝ) ^ 4 + 1 := by exact_mod_cast h
  have hmax : max 1 ((NLQC.Math.signRank f : ℝ) - 1) ≤ (d : ℝ) ^ 4 :=
    max_le (one_le_pow₀ hd') (by linarith)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- **`thm:main`, cost form**: `¼ log₂ max(1, signrank(S_f) - 1) ≤ log₂ d_E` for protocols
perfect on the `false` inputs. -/
theorem logb_signRank_le_of_isRouteFidelity [Fintype X] [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteFidelity P f 0 ε)
    (hε : ε < 1 - 1 / Fintype.card Q) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le P.one_le_schmidtRank_resource (signRank_le_of_isRouteFidelity hP hε)

/-- **`thm:main`, cost form, perfect on the `true` inputs.** -/
theorem logb_signRank_le_of_isRouteFidelity' [Fintype X] [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteFidelity P f ε 0)
    (hε : ε < 1 - 1 / Fintype.card Q) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le P.one_le_schmidtRank_resource (signRank_le_of_isRouteFidelity' hP hε)

/-- **`thm:main` in the diamond-error convention**: exact on the `false` inputs, diamond error
`δ < 1 - 1/d` on the `true` inputs. -/
theorem signRank_le_of_isRouteErr [Fintype X] [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {δ : ℝ} (hP : IsRouteErr P f 0 δ)
    (hδ : δ < 1 - 1 / Fintype.card Q) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  signRank_le_of_isRouteFidelity hP.isRouteFidelity hδ

/-- **`thm:main` in the diamond-error convention**, exact on the `true` inputs. -/
theorem signRank_le_of_isRouteErr' [Fintype X] [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {δ : ℝ} (hP : IsRouteErr P f δ 0)
    (hδ : δ < 1 - 1 / Fintype.card Q) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  signRank_le_of_isRouteFidelity' hP.isRouteFidelity hδ

/-- **Exact routing** is a special case of both one-sided settings. -/
theorem signRank_le_of_isRoute_zero [Fintype X] [Fintype Y] [Nonempty Q] [Nontrivial Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} (hP : IsRoute P f 0) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 := by
  refine signRank_le_of_isRouteErr (isRouteErr_self_iff.mpr hP) ?_
  have h2 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

/-- **The nondeterministic-rank bound** (Asadi–Culf–May, `eq:gfandnrank` with `eq:rankbound`):
`nrank(f) ≤ rank g ≤ d_E⁴` for protocols perfect on the `false` inputs. -/
theorem nondetRank_le_of_isRouteFidelity [Fintype Y] [Nonempty Q]
    {P : ControlledNLQC X Y Q Unit Q Q} {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteFidelity P f 0 ε)
    (hε : ε < 1 - 1 / Fintype.card Q) :
    NLQC.Math.nondetRank f ≤ schmidtRank P.resource ^ 4 := by
  refine (NLQC.Math.nondetRank_le (M := P.routeStructureMatrix.map ((↑) : ℝ → ℂ)) ?_).trans ?_
  · intro x y
    simp only [Matrix.map_apply, routeStructureMatrix, Matrix.of_apply, ne_eq,
      Complex.ofReal_eq_zero]
    cases hf : f x y
    · simp [hP.routeStructure_eq_zero hf]
    · simp [(hP.routeStructure_pos hε hf).ne']
  · rw [NLQC.Math.rank_map_ofReal]
    exact P.rank_routeStructureMatrix_le

end ControlledNLQC

end NLQC.Core
