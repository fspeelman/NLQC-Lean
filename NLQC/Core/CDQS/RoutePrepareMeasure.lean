module

public import NLQC.Core.Workspace.WorkspaceGameAttacks
public import NLQC.Core.Games.CloningPrepareMeasureValue
public import NLQC.Core.Workspace.WorkspaceRounding

@[expose] public section

/-!
# Prepare-and-measure routing for bounded-workspace strategies
-/

namespace NLQC.Core

open Matrix NLQC NLQC.ClassicalCommunication Real DecoderScore BB84Game
open scoped Kronecker ComplexOrder

namespace BoundedWorkspace

/-! ### The prepare-and-measure routing test -/

/-- **The prepare-and-measure routing test**: the referee measures `R` in a uniformly random
basis `θ` and accepts if the receiving output (`O_A` for `false`, `O_B` for `true`) gives the
same outcome in the same basis: `½ Σ_{θ,c} |θ_c⟩⟨θ_c|_{O_b} ⊗ |θ_c⟩⟨θ_c|_R`. -/
noncomputable def routePMTest : Bool → Matrix TestIndex TestIndex ℂ
  | false => (1 / 2 : ℂ) • ∑ θ : Bool, ∑ c : Fin 2,
      (bb84Effect θ c ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ bb84Effect θ c
  | true => (1 / 2 : ℂ) • ∑ θ : Bool, ∑ c : Fin 2,
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bb84Effect θ c) ⊗ₖ bb84Effect θ c

/-- The two-qubit kernel `Σ_{θ,c} ⟨a|θ_c⟩⟨θ_c|a'⟩ ⟨r|θ_c⟩⟨θ_c|r'⟩`: one from the
computational basis when all four indices agree, one half from the Hadamard basis when their
parity is even. -/
theorem sum_bb84Effect_mul_bb84Effect (a a' r r' : Fin 2) :
    ∑ θ : Bool, ∑ c : Fin 2, bb84Effect θ c a a' * bb84Effect θ c r r' =
      (if a = a' ∧ r = r' ∧ a = r then 1 else 0) + (if a + a' + r + r' = 0 then 1 / 2 else 0) := by
  have h := sqrt_two_inv_mul_self
  fin_cases a <;> fin_cases a' <;> fin_cases r <;> fin_cases r' <;>
    simp [bb84Effect, pureState, vecMulVec_apply, qubitBasis, compVec, hadVec, Fin.sum_univ_two] <;>
    linear_combination 2 * (((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) + 1 / 2) * h

theorem routePMTest_false_apply (a o r a' o' r' : Fin 2) :
    routePMTest false ((a, o), r) ((a', o'), r') =
      if o = o' then (1 / 2 : ℂ) * ((if a = a' ∧ r = r' ∧ a = r then 1 else 0) +
        (if a + a' + r + r' = 0 then 1 / 2 else 0)) else 0 := by
  rw [← sum_bb84Effect_mul_bb84Effect]
  by_cases ho : o = o' <;>
    simp [routePMTest, kroneckerMap_apply, ho]

theorem routePMTest_true_apply (a o r a' o' r' : Fin 2) :
    routePMTest true ((o, a), r) ((o', a'), r') =
      if o = o' then (1 / 2 : ℂ) * ((if a = a' ∧ r = r' ∧ a = r then 1 else 0) +
        (if a + a' + r + r' = 0 then 1 / 2 else 0)) else 0 := by
  rw [← sum_bb84Effect_mul_bb84Effect]
  by_cases ho : o = o' <;>
    simp [routePMTest, kroneckerMap_apply, ho]

/-- Two-qubit amplitudes `g(a, r)` on the receiving output and the reference, with the other
output fixed to `o`. -/
def routePMVec (b : Bool) (o : Fin 2) (g : Fin 2 → Fin 2 → ℂ) : TestIndex → ℂ :=
  fun p => if b then (if p.1.1 = o then g p.1.2 p.2 else 0) else (if p.1.2 = o then g p.1.1 p.2 else 0)

/-- `(|01⟩ - |10⟩)/2`, the singlet scaled by `1/√2`. -/
noncomputable def pmSingletAmp (a r : Fin 2) : ℂ :=
  if a = 0 ∧ r = 1 then 1 / 2 else if a = 1 ∧ r = 0 then -1 / 2 else 0

/-- `(|00⟩ - |11⟩)/2`. -/
noncomputable def pmPhiMinusAmp (a r : Fin 2) : ℂ :=
  if a = 0 ∧ r = 0 then 1 / 2 else if a = 1 ∧ r = 1 then -1 / 2 else 0

/-- `(|01⟩ + |10⟩)/2`. -/
noncomputable def pmPsiPlusAmp (a r : Fin 2) : ℂ := if a = r then 0 else 1 / 2

/-- The rank-one sum `Σ_o |g_o⟩⟨g_o|` of amplitudes `g` on the receiving output and `R`, tensored
with the identity on the other output. -/
noncomputable def routePMBlock (b : Bool) (g : Fin 2 → Fin 2 → ℂ) : Matrix TestIndex TestIndex ℂ :=
  ∑ o : Fin 2, vecMulVec (routePMVec b o g) (star (routePMVec b o g))

theorem posSemidef_routePMBlock (b : Bool) (g : Fin 2 → Fin 2 → ℂ) :
    (routePMBlock b g).PosSemidef :=
  posSemidef_sum _ fun _ _ => vecMulVec_star_self_posSemidef _

/-- **`M2 ≤ (1 + M1)/2`** (`prop:measurements-equivalent`, second part): the difference
`½(1 + Π_Ω) - M2` is half the singlet projector on the receiving output and `R`. -/
theorem half_one_add_routeTest_sub_routePMTest (b : Bool) :
    (1 / 2 : ℂ) • (1 + routeTest b) - routePMTest b = routePMBlock b pmSingletAmp := by
  ext ⟨⟨u, v⟩, r⟩ ⟨⟨u', v'⟩, r'⟩
  cases b
  · rw [Matrix.sub_apply, routePMTest_false_apply]
    fin_cases u <;> fin_cases v <;> fin_cases r <;> fin_cases u' <;> fin_cases v' <;>
      fin_cases r' <;>
      simp [routeTest, routePMBlock, routePMVec, pmSingletAmp, Matrix.sum_apply, vecMulVec_apply,
        map_ofNat] <;> norm_num
  · rw [Matrix.sub_apply, routePMTest_true_apply]
    fin_cases u <;> fin_cases v <;> fin_cases r <;> fin_cases u' <;> fin_cases v' <;>
      fin_cases r' <;>
      simp [routeTest, routePMBlock, routePMVec, pmSingletAmp, Matrix.sum_apply, vecMulVec_apply,
        map_ofNat] <;> norm_num

/-- **`M1 ≤ M2`** (`prop:measurements-equivalent`, first part): `M2 - Π_Ω` is half the sum of the
projectors onto `(|00⟩ - |11⟩)/√2` and `(|01⟩ + |10⟩)/√2`. -/
theorem routePMTest_sub_routeTest (b : Bool) :
    routePMTest b - routeTest b = routePMBlock b pmPhiMinusAmp + routePMBlock b pmPsiPlusAmp := by
  ext ⟨⟨u, v⟩, r⟩ ⟨⟨u', v'⟩, r'⟩
  cases b
  · rw [Matrix.sub_apply, routePMTest_false_apply]
    fin_cases u <;> fin_cases v <;> fin_cases r <;> fin_cases u' <;> fin_cases v' <;>
      fin_cases r' <;>
      simp [routeTest, routePMBlock, routePMVec, pmPhiMinusAmp, pmPsiPlusAmp, vecMulVec_apply,
        Fin.sum_univ_two] <;> norm_num
  · rw [Matrix.sub_apply, routePMTest_true_apply]
    fin_cases u <;> fin_cases v <;> fin_cases r <;> fin_cases u' <;> fin_cases v' <;>
      fin_cases r' <;>
      simp [routeTest, routePMBlock, routePMVec, pmPhiMinusAmp, pmPsiPlusAmp, vecMulVec_apply,
        Fin.sum_univ_two] <;> norm_num

theorem complex_half_nonneg : (0 : ℂ) ≤ 1 / 2 := by
  rw [Complex.le_def]
  norm_num

theorem posSemidef_routePMTest (b : Bool) : (routePMTest b).PosSemidef := by
  cases b
  · exact PosSemidef.smul (posSemidef_sum _ fun θ _ => posSemidef_sum _ fun c _ =>
      (((isEffect_bb84Effect θ c).1.kronecker (PosSemidef.one (n := Fin 2))).kronecker
        (isEffect_bb84Effect θ c).1)) complex_half_nonneg
  · exact PosSemidef.smul (posSemidef_sum _ fun θ _ => posSemidef_sum _ fun c _ =>
      (((PosSemidef.one (n := Fin 2)).kronecker (isEffect_bb84Effect θ c).1).kronecker
        (isEffect_bb84Effect θ c).1)) complex_half_nonneg

theorem isEffect_routeTest (b : Bool) : IsEffect (routeTest b) := by
  rw [routeTest_eq_targetProj]
  exact CloningGame.isEffect_targetProj b

/-- **The prepare-and-measure test is an effect.** -/
theorem isEffect_routePMTest (b : Bool) : IsEffect (routePMTest b) := by
  refine ⟨posSemidef_routePMTest b, ?_⟩
  have h : 1 - routePMTest b = routePMBlock b pmSingletAmp + (1 / 2 : ℂ) • (1 - routeTest b) := by
    rw [← half_one_add_routeTest_sub_routePMTest]
    module
  rw [h]
  exact (posSemidef_routePMBlock b _).add ((isEffect_routeTest b).2.smul complex_half_nonneg)

/-- A Loewner-larger test has a larger score on a positive semidefinite state. -/
theorem testScore_le_of_posSemidef_sub {ι : Type} [Fintype ι] [DecidableEq ι] {T₁ T₂ σ : Matrix ι ι ℂ}
    (h : (T₂ - T₁).PosSemidef) (hσ : σ.PosSemidef) : testScore T₁ σ ≤ testScore T₂ σ := by
  have := effectScore_nonneg h hσ
  rw [effectScore, Matrix.sub_mul, trace_sub, Complex.sub_re] at this
  unfold testScore
  linarith

/-- **`M1 ≤ M2`** on every positive semidefinite state. -/
theorem testScore_routeTest_le_routePMTest (b : Bool) {σ : Matrix TestIndex TestIndex ℂ}
    (hσ : σ.PosSemidef) : testScore (routeTest b) σ ≤ testScore (routePMTest b) σ :=
  testScore_le_of_posSemidef_sub (by
    rw [routePMTest_sub_routeTest]
    exact (posSemidef_routePMBlock b _).add (posSemidef_routePMBlock b _)) hσ

/-- **`M2 ≤ (1 + M1)/2`** on every density matrix. -/
theorem testScore_routePMTest_le (b : Bool) {σ : Matrix TestIndex TestIndex ℂ}
    (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) :
    testScore (routePMTest b) σ ≤ (1 + testScore (routeTest b) σ) / 2 := by
  have h := testScore_le_of_posSemidef_sub (T₁ := routePMTest b)
    (T₂ := (1 / 2 : ℂ) • (1 + routeTest b)) (by
      rw [half_one_add_routeTest_sub_routePMTest]
      exact posSemidef_routePMBlock b _) hσ
  have he : testScore ((1 / 2 : ℂ) • (1 + routeTest b)) σ = (1 + testScore (routeTest b) σ) / 2 := by
    rw [testScore, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul, trace_add, hσ1,
      smul_eq_mul, testScore]
    simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    norm_num
    ring
  linarith

end BoundedWorkspace

/-! ### Strategy scores -/

namespace BoundedWorkspaceStrategy

open BoundedWorkspace

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]

section Scores

variable [Fintype X] [Fintype Y]
variable (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)

/-- **Prepare-and-measure routing success** on inputs `(x, y)` from the initial density matrix
`ρ`: the receiving party's output, measured in the referee's basis, gives the referee's outcome. -/
noncomputable def routePMSuccessOf (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) : ℝ :=
  testScore (routePMTest (f x y)) (S.finalStateOf x y ρ)

/-- **Prepare-and-measure routing success** of the strategy on inputs `(x, y)`. -/
noncomputable def routePMSuccess (x : X) (y : Y) : ℝ := S.routePMSuccessOf f x y S.initialState

/-- **Average prepare-and-measure routing success** over uniform inputs. -/
noncomputable def avgRoutePMSuccess : ℝ := inputAverage (S.routePMSuccess f)

omit [Fintype X] [Fintype Y] in
theorem posSemidef_finalStateOf (x : X) (y : Y)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : (S.finalStateOf x y ρ).PosSemidef := by
  rw [finalStateOf, ← kronMap_id_right]
  exact ((S.isChannel_channel x y).kronMap isChannel_id).posSemidef hρ

omit [Fintype X] [Fintype Y] in
theorem trace_finalStateOf (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    trace (S.finalStateOf x y ρ) = trace ρ := by
  rw [finalStateOf, ← kronMap_id_right]
  exact ((S.isChannel_channel x y).kronMap isChannel_id).trace_eq ρ

omit [Fintype X] [Fintype Y] in
theorem posSemidef_initialState : S.initialState.PosSemidef :=
  vecMulVec_star_self_posSemidef _

omit [Fintype X] [Fintype Y] in
theorem trace_initialState : trace S.initialState = 1 :=
  trace_vecMulVec_star_self_of_isUnitVector S.state_unit

omit [Fintype X] [Fintype Y] in
/-- **Bell-test success is at most prepare-and-measure success** (`prop:protocols-equivalent`,
second part: caught with probability `≥ p` in the prepare-and-measure test implies caught with
probability `≥ p` in the Bell test). -/
theorem routeSuccessOf_le_routePMSuccessOf (x : X) (y : Y)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) : S.routeSuccessOf f x y ρ ≤ S.routePMSuccessOf f x y ρ :=
  testScore_routeTest_le_routePMTest _ (S.posSemidef_finalStateOf x y hρ)

omit [Fintype X] [Fintype Y] in
/-- **Prepare-and-measure success is at most `(1 + Bell-test success)/2`**
(`prop:protocols-equivalent`, first part: caught with probability `≥ p` in the Bell test implies
caught with probability `≥ p/2` in the prepare-and-measure test). -/
theorem routePMSuccessOf_le (x : X) (y : Y)
    {ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    S.routePMSuccessOf f x y ρ ≤ (1 + S.routeSuccessOf f x y ρ) / 2 :=
  testScore_routePMTest_le _ (S.posSemidef_finalStateOf x y hρ)
    (by rw [trace_finalStateOf, hρ1])

omit [Fintype X] [Fintype Y] in
theorem routeSuccess_le_routePMSuccess (x : X) (y : Y) :
    S.routeSuccess f x y ≤ S.routePMSuccess f x y :=
  S.routeSuccessOf_le_routePMSuccessOf f x y S.posSemidef_initialState

omit [Fintype X] [Fintype Y] in
theorem routePMSuccess_le (x : X) (y : Y) :
    S.routePMSuccess f x y ≤ (1 + S.routeSuccess f x y) / 2 :=
  S.routePMSuccessOf_le f x y S.posSemidef_initialState S.trace_initialState

theorem avgRouteSuccess_le_avgRoutePMSuccess : S.avgRouteSuccess f ≤ S.avgRoutePMSuccess f := by
  unfold avgRouteSuccess avgRoutePMSuccess inputAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    S.routeSuccess_le_routePMSuccess f x y) (by positivity)

/-- **Averaged conversion**: `avg PM success ≤ (1 + avg Bell-test success)/2`. -/
theorem avgRoutePMSuccess_le [Nonempty X] [Nonempty Y] :
    S.avgRoutePMSuccess f ≤ (1 + S.avgRouteSuccess f) / 2 := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ x, ∑ y, S.routePMSuccess f x y ≤
      ∑ x : X, ∑ y : Y, (1 + S.routeSuccess f x y) / 2 :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => S.routePMSuccess_le f x y
  have hrhs : ∑ x : X, ∑ y : Y, (1 + S.routeSuccess f x y) / 2 =
      ((Fintype.card X : ℝ) * Fintype.card Y + ∑ x, ∑ y, S.routeSuccess f x y) / 2 := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_div]
    ring
  unfold avgRoutePMSuccess avgRouteSuccess inputAverage
  rw [hrhs] at hsum
  have hN : (0 : ℝ) < Fintype.card X * Fintype.card Y := mul_pos hX hY
  rw [inv_mul_le_iff₀ hN]
  calc ∑ x, ∑ y, S.routePMSuccess f x y ≤ _ := hsum
    _ = _ := by field_simp

end Scores

end BoundedWorkspaceStrategy

/-! ### Budget events -/

namespace BoundedWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **Some budget-`q` strategy with partition `p` has average prepare-and-measure routing success
`> s`.** -/
def RoutePMBeatsAt (q : ℕ) (p : BoundedWorkspacePartition q) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p, s < S.avgRoutePMSuccess f

/-- **Some budget-`q` strategy (any partition) has average prepare-and-measure routing success
`> s`.** -/
def RoutePMBeats (q : ℕ) (f : X → Y → Bool) (s : ℝ) : Prop :=
  ∃ p : BoundedWorkspacePartition q, RoutePMBeatsAt q p f s

omit [DecidableEq X] [DecidableEq Y] in
theorem routePMBeatsAt_mono {q : ℕ} {p : BoundedWorkspacePartition q} {f : X → Y → Bool}
    {s s' : ℝ} (hs : s ≤ s') (h : RoutePMBeatsAt q p f s') : RoutePMBeatsAt q p f s := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, hs.trans_lt hS⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- **Prepare-and-measure attacks are Bell-test attacks with doubled slack**: beating `s` in the
prepare-and-measure test beats `2s - 1` in the Bell test. -/
theorem routeBeats_of_routePMBeats [Nonempty X] [Nonempty Y] {q : ℕ} {f : X → Y → Bool} {s : ℝ}
    (h : RoutePMBeats q f s) : RouteBeats q f (2 * s - 1) := by
  obtain ⟨p, S, hS⟩ := h
  refine ⟨p, S, ?_⟩
  have := S.avgRoutePMSuccess_le f
  linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- A Bell-test attack beating `s` beats `s` in the prepare-and-measure test. -/
theorem routePMBeats_of_routeBeats {q : ℕ} {f : X → Y → Bool} {s : ℝ} (h : RouteBeats q f s) :
    RoutePMBeats q f s := by
  obtain ⟨p, S, hS⟩ := h
  exact ⟨p, S, hS.trans_le (S.avgRouteSuccess_le_avgRoutePMSuccess f)⟩

/-- **The conversion bound for random functions**: `Pr_f[RoutePMBeats q f s] ≤
Pr_f[RouteBeats q f (2s - 1)]`. -/
theorem uniformFunctionProb_routePMBeats_le [Nonempty X] [Nonempty Y] (q : ℕ) (s : ℝ) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f s) ≤
      uniformFunctionProb (fun f : X → Y → Bool => RouteBeats q f (2 * s - 1)) :=
  uniformFunctionProb_mono fun _ => routeBeats_of_routePMBeats

/-! ### The prepare-and-measure routing game: value `β` -/

section Game

open CloningGame

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The prepare-and-measure routing test after channel decoders** `A → qubit`, `B → qubit`
(`CloningGame.Recovery`, arbitrary environments) on a pre-decoding state on `(A × B) × R`. -/
noncomputable def routePMChannelTest (z : Bool) (d : Recovery (Fin 2) A B)
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  effectScore (routePMTest z) (kronMap (kronMap d.1.1 d.2.1) LinearMap.id ρ)

theorem isDecoderTest_routePMChannelTest (z : Bool) :
    IsDecoderTest (routePMChannelTest (A := A) (B := B) z) :=
  isDecoderTest_channelScore (isEffect_routePMTest z) fun d => isChannel_recovery d.1.2 d.2.2

/-- Alice's acceptance operator in basis `θ`: `Σ_c (P_c ⊗ 1_B) ⊗ |θ_c⟩⟨θ_c|_R`. -/
noncomputable def pmMargA (θ : Bool) (P : FinitePOVM A (Fin 2)) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ∑ c, (P.effect c ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ bb84Effect θ c

/-- Bob's acceptance operator in basis `θ`: `Σ_c (1_A ⊗ Q_c) ⊗ |θ_c⟩⟨θ_c|_R`. -/
noncomputable def pmMargB (θ : Bool) (Q : FinitePOVM B (Fin 2)) :
    Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ :=
  ∑ c, ((1 : Matrix A A ℂ) ⊗ₖ Q.effect c) ⊗ₖ bb84Effect θ c

/-- **Target `false` in the Heisenberg picture**: with the dual POVMs `P^θ` of Alice's decoder
followed by the basis-`θ` readout, `s_0 = ½ Σ_θ Re Tr(Σ_c (P^θ_c ⊗ 1) ⊗ |θ_c⟩⟨θ_c| ρ)`; Bob's
decoder drops out (it is trace preserving). -/
theorem routePMChannelTest_false_eq (d : Recovery (Fin 2) A B) {P : Bool → FinitePOVM A (Fin 2)}
    (hP : ∀ θ c M, trace (bb84Effect θ c * d.1.1 M) = trace ((P θ).effect c * M))
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    routePMChannelTest false d ρ = (1 / 2) * ∑ θ, (trace (pmMargA θ (P θ) * ρ)).re := by
  let L₁ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (routePMTest false)) ∘ₗ
      kronMap (kronMap d.1.1 d.2.1) LinearMap.id
  let L₂ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (1 / 2 : ℂ) • ∑ θ, (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (pmMargA θ (P θ)))
  have h : L₁ = L₂ := linearMap_ext_kronecker₃ fun M N Z => by
    simp only [L₁, L₂, LinearMap.comp_apply, kronMap_kronecker, LinearMap.id_apply,
      LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, routePMTest, pmMargA, Matrix.smul_mul,
      Finset.sum_mul, trace_smul, trace_sum, ← mul_kronecker_mul, trace_kronecker,
      Matrix.one_mul, d.2.2.trace_eq, hP, smul_eq_mul]
  have h' := congrArg Complex.re (LinearMap.congr_fun h ρ)
  simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at h'
  rw [routePMChannelTest, effectScore, h']
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.re_sum]

/-- **Target `true` in the Heisenberg picture** (Bob's dual POVMs `Q^θ`). -/
theorem routePMChannelTest_true_eq (d : Recovery (Fin 2) A B) {Q : Bool → FinitePOVM B (Fin 2)}
    (hQ : ∀ θ c N, trace (bb84Effect θ c * d.2.1 N) = trace ((Q θ).effect c * N))
    (ρ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) :
    routePMChannelTest true d ρ = (1 / 2) * ∑ θ, (trace (pmMargB θ (Q θ) * ρ)).re := by
  let L₁ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (routePMTest true)) ∘ₗ
      kronMap (kronMap d.1.1 d.2.1) LinearMap.id
  let L₂ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (1 / 2 : ℂ) • ∑ θ, (Matrix.traceLinearMap _ ℂ ℂ) ∘ₗ (LinearMap.mulLeft ℂ (pmMargB θ (Q θ)))
  have h : L₁ = L₂ := linearMap_ext_kronecker₃ fun M N Z => by
    simp only [L₁, L₂, LinearMap.comp_apply, kronMap_kronecker, LinearMap.id_apply,
      LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, routePMTest, pmMargB, Matrix.smul_mul,
      Finset.sum_mul, trace_smul, trace_sum, ← mul_kronecker_mul, trace_kronecker,
      Matrix.one_mul, d.1.2.trace_eq, hQ, smul_eq_mul]
  have h' := congrArg Complex.re (LinearMap.congr_fun h ρ)
  simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at h'
  rw [routePMChannelTest, effectScore, h']
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.re_sum]

/-- **The sharp prepare-and-measure routing bound**: for every density matrix `ρ` on
`(A × B) × R` and channel decoders chosen separately for the two targets, the mean
prepare-and-measure acceptance is at most `β = (1 + 1/√2)/2`; the optimized scores satisfy the
same bound, lie in `[0, 1]` and are 1-Lipschitz in the trace distance. -/
theorem isTwoTargetGameBound_routePMChannelTest :
    IsTwoTargetGameBound (routePMChannelTest (A := A) (B := B)) beta := by
  refine IsTwoTargetGameBound.of_forall isDecoderTest_routePMChannelTest
    (half_lt_beta.le.trans' (by norm_num)) fun ρ hρ hρ1 d₀ d₁ => ?_
  choose P hP using fun θ => exists_dualPOVM (bb84POVM θ) d₀.1.2
  choose Q hQ using fun θ => exists_dualPOVM (bb84POVM θ) d₁.2.2
  rw [routePMChannelTest_false_eq d₀ (P := P) (fun θ c M => hP θ c M),
    routePMChannelTest_true_eq d₁ (Q := Q) (fun θ c N => hQ θ c N)]
  have key : ∀ θ : Bool, (trace (pmMargA θ (P θ) * ρ)).re +
      (trace (pmMargB (!θ) (Q (!θ)) * ρ)).re ≤ 1 + (Real.sqrt 2)⁻¹ := fun θ => by
    have hc : ∀ x y, ((((1 + (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (bb84Effect θ x + bb84Effect (!θ) y)).PosSemidef := fun x y => by
      cases θ
      · exact posSemidef_bb84Effect_add x y
      · have h := posSemidef_bb84Effect_add y x
        rwa [add_comm (bb84Effect false y)] at h
    have h := effectScore_nonneg (posSemidef_smul_one_sub_marginal_add hc (P θ) (Q (!θ))) hρ
    rw [effectScore, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, Matrix.smul_mul,
      Matrix.one_mul, trace_smul, hρ1, smul_eq_mul, mul_one, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re] at h
    simp only [pmMargA, pmMargB]
    linarith
  have k0 := key false
  have k1 := key true
  simp only [Bool.not_false, Bool.not_true] at k0 k1
  rw [Fintype.sum_bool, Fintype.sum_bool, beta]
  linarith

end Game

end BoundedWorkspace

/-! ### The adapter and random functions -/

namespace BoundedWorkspaceStrategy

open BoundedWorkspace BB84Game

variable {X Y KA MA KB MB : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB] [Fintype X] [Fintype Y]
  (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2)) (f : X → Y → Bool)

omit [Fintype X] [Fintype Y] in
/-- **Prepare-and-measure success is a channel-decoder test of the post-exchange state.** -/
theorem routePMSuccessOf_eq_channelTest (x : X) (y : Y)
    (ρ : Matrix (((KA × MA) × (KB × MB)) × Fin 2) (((KA × MA) × (KB × MB)) × Fin 2) ℂ) :
    S.routePMSuccessOf f x y ρ =
      routePMChannelTest (f x y) (finalDecoder S x y) (postExchangeState S x y ρ) := by
  rw [routePMSuccessOf, finalStateOf_eq_kronMap]
  rfl

omit [Fintype X] [Fintype Y] in
/-- **The decoders are optimized out (prepare-and-measure routing).** -/
theorem routePMSuccess_le_optScore_workspaceNetVec (x : X) (y : Y) :
    S.routePMSuccess f x y ≤ optScore (routePMChannelTest (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) := by
  have h : S.routePMSuccessOf f x y S.initialState ≤
      optScore (routePMChannelTest (f x y)) (postExchangeState S x y S.initialState) := by
    rw [routePMSuccessOf_eq_channelTest]
    exact (isDecoderTest_routePMChannelTest _).le_optScore _ _
  rwa [initialState, postExchangeState_vecMulVec] at h

end BoundedWorkspaceStrategy

namespace BoundedWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **The prepare-and-measure routing tail at a fixed partition** (value `β`). -/
theorem randomWorkspaceTail_routePMBeatsAt {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) (p : BoundedWorkspacePartition q) :
    RandomWorkspaceTail (fun s (f : X → Y → Bool) => RoutePMBeatsAt q p f s) n q beta :=
  randomWorkspaceTail_of_isTwoTargetGameBound hX hY q p isTwoTargetGameBound_routePMChannelTest
    (fun S f => S.routePMSuccess f)
    (fun S f x y => S.routePMSuccess_le_optScore_workspaceNetVec f x y)

/-- **Random-function prepare-and-measure routing, all partitions.**
`Pr_f[RoutePMBeats q f (β + 3δ + η)] ≤ min 1 (L(q) exp(A(n, q, δ) - 2 · 2^(2n) η²))`. -/
theorem uniformFunctionProb_randomRoutePMBeats_le {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f (beta + 3 * δ + η)) ≤
      min 1 (boundedWorkspacePartitionCount q *
        exp (randomRouteExponent n q δ - 2 * 2 ^ (2 * n) * η ^ 2)) :=
  RandomWorkspaceTail.exists_le (fun p => randomWorkspaceTail_routePMBeatsAt hX hY q p) hδ hη

/-- **All partitions, real budget condition**: for `n ≥ 1`, `0 < t ≤ 6` and
`q ≤ n/2 - (1/2) log₂(32 ln(1 + 12/t)/t²)`, `Pr_f[RoutePMBeats q f (β + t)] ≤
exp(-2^(2n) t²/4)`. -/
theorem uniformFunctionProb_randomRoutePMBeats_le_of_logb {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hn : 1 ≤ n) {q : ℕ} {t : ℝ}
    (ht : 0 < t) (ht6 : t ≤ 6)
    (hq : (q : ℝ) ≤ n / 2 - (1 / 2) * Real.logb 2 (32 * Real.log (1 + 12 / t) / t ^ 2)) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f (beta + t)) ≤
      exp (-((2 : ℝ) ^ (2 * n) * t ^ 2 / 4)) :=
  RandomWorkspaceTail.exists_le_of_logb (fun p => randomWorkspaceTail_routePMBeatsAt hX hY q p) hn
    ht ht6 hq

/-- **Success `0.98` through the game value `β`.** If `2q + 10 ≤ n`, then
`Pr_f[some q-qubit strategy has average prepare-and-measure routing success > 0.98] ≤
exp(-2^(2n)/1000)` (the split of the BB84 example: `δ = 1/200`, `η = 111/1000`). -/
theorem uniformFunctionProb_randomRoutePMBeats_example_n_div_two_sub_five {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f (98 / 100)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 1000)) := by
  have hlam : Real.log (1 + 2 / (1 / 200 : ℝ)) ≤ 6 := by
    norm_num
    exact log_four_hundred_one_le
  have hb := beta_le_853555
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_routePMBeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => routePMBeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 98 / 100) (η := 111 / 1000) (γ := 1 / 1000) (by linarith) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

/-- **Success `0.98` through the Bell-test conversion** (BCS `cor:M2-repetitions`, one round,
per function): if `2q + 9 ≤ n`, then `Pr_f[some q-qubit strategy has average
prepare-and-measure routing success > 0.98] ≤ exp(-2^(2n)/40)`, since such a strategy has
Bell-test success `> 0.96`. -/
theorem uniformFunctionProb_routePMBeats_example_two_mul_add_nine [Nonempty X] [Nonempty Y]
    {n q : ℕ} (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 9 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f (98 / 100)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / 40)) := by
  refine (uniformFunctionProb_routePMBeats_le q _).trans ?_
  have h := uniformFunctionProb_randomRouteBeats_example_two_mul_add_nine hX hY hq
  convert h using 4
  norm_num

/-- **Near the limiting value `β`.** If `2q + 28 ≤ n`, then `Pr_f[some q-qubit strategy has
average prepare-and-measure routing success > 0.85391] ≤ exp(-2^(2n)/(5 · 10⁷))`. -/
theorem uniformFunctionProb_randomRoutePMBeats_example_near_beta {n q : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (hq : 2 * q + 28 ≤ n) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f (85391 / 100000)) ≤
      exp (-((2 : ℝ) ^ (2 * n) / (5 * 10 ^ 7))) := by
  have hlam : Real.log (1 + 2 / (1 / 600000 : ℝ)) ≤ 14 := by
    norm_num
    exact log_one_million_two_hundred_thousand_one_le
  have hb := beta_le_853555
  have h := RandomWorkspaceTail.exists_le_of_split
    (fun p => randomWorkspaceTail_routePMBeatsAt (X := X) (Y := Y) hX hY q p)
    (fun _ _ _ _ hs h => routePMBeatsAt_mono hs h) hq (by norm_num) (by norm_num) hlam
    (s := 85391 / 100000) (η := 35 / 100000) (γ := 1 / (5 * 10 ^ 7)) (by linarith) (by norm_num)
  exact h.trans_eq (by congr 1; ring)

end BoundedWorkspace

/-! ### The matching attack: the phase-covariant cloner attains `β` -/

namespace BoundedWorkspace

/-- **The prepare-and-measure test of a dilated channel is the BB84 fidelity of its routed
channel**: for `(Φ ⊗ id_R)(|Ω⟩⟨Ω|)`, the test `routePMTest b` accepts with the probability
`¼ Σ_φ ⟨φ|Λ_b(|φ⟩⟨φ|)|φ⟩` that the routed channel `Λ_b` (receiving output `b`) returns a uniformly
random BB84 state measured in its basis (the entanglement-based form of `\widetilde{PV}_route`). -/
theorem testScore_routePMTest_channelTestState
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (b : Bool) :
    testScore (routePMTest b) (channelTestState Φ) =
      CloningGame.bb84Fidelity (((if b then ptraceA (Fin 2) (Fin 2) else ptraceB (Fin 2) (Fin 2)).comp
        Φ).comp (reindexMap (Equiv.prodUnique (Fin 2) Unit).symm)) := by
  set Φ' := Φ.comp (reindexMap (Equiv.prodUnique (Fin 2) Unit).symm)
  have hchoi : channelTestState Φ = choiMatrix Φ' := by
    ext p q
    simp only [channelTestState_apply, choiMatrix_apply, Φ', LinearMap.comp_apply,
      reindexMap_apply, Equiv.symm_symm, single_submatrix_prodUnique, Fintype.card_fin]
    norm_num
  rw [hchoi, CloningGame.bb84Fidelity_eq]
  cases b
  · simp only [testScore, routePMTest, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
      CloningGame.trace_kronecker_mul_choiMatrix, CloningGame.bb84Effect_transpose,
      ← Broadcast.trace_mul_ptraceB, Fintype.card_fin, Bool.false_eq_true, ↓reduceIte,
      LinearMap.comp_apply, Φ', smul_eq_mul]
    norm_num [Complex.mul_re, Finset.sum_div, Complex.re_sum]
    ring_nf
  · simp only [testScore, routePMTest, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
      CloningGame.trace_kronecker_mul_choiMatrix, CloningGame.bb84Effect_transpose,
      ← Broadcast.trace_mul_ptraceA, Fintype.card_fin, ↓reduceIte,
      LinearMap.comp_apply, Φ', smul_eq_mul]
    norm_num [Complex.mul_re, Finset.sum_div, Complex.re_sum]
    ring_nf

end BoundedWorkspace

namespace BoundedWorkspaceStrategy

open BoundedWorkspace

section Dilation

variable {X Y : Type} [Fintype X] [Fintype Y]
  (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))

omit [Fintype X] [Fintype Y] in
/-- **The prepare-and-measure success of a dilated LOSQC protocol** is the BB84 fidelity of its
routed channel on every input. -/
theorem routePMSuccess_ofControlledNLQC (jA : Fin 2 × P.RA ↪ P.KA × P.MA)
    (jB : Unit × P.RB ↪ P.KB × P.MB) (f : X → Y → Bool) (x : X) (y : Y) :
    (ofControlledNLQC P jA jB).routePMSuccess f x y =
      CloningGame.bb84Fidelity (P.routeOutput (f x y) x y) := by
  change testScore (routePMTest (f x y)) ((ofControlledNLQC P jA jB).finalState x y) = _
  rw [finalState_ofControlledNLQC, testScore_routePMTest_channelTestState]
  rfl

end Dilation

section Pad

variable {X Y KA MA KB MB KA' MA' KB' MB' : Type} [Fintype KA] [Fintype MA] [Fintype KB]
  [Fintype MB] [Fintype KA'] [Fintype MA'] [Fintype KB'] [Fintype MB']
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB] [DecidableEq KA']
  [DecidableEq MA'] [DecidableEq KB'] [DecidableEq MB'] [Fintype X] [Fintype Y]
  (S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2))
  (eKA : KA ↪ KA') (eMA : MA ↪ MA') (eKB : KB ↪ KB') (eMB : MB ↪ MB') (f : X → Y → Bool)

/-- **Padding preserves the prepare-and-measure routing success.** -/
theorem avgRoutePMSuccess_pad :
    (S.pad eKA eMA eKB eMB).avgRoutePMSuccess f = S.avgRoutePMSuccess f := by
  rw [avgRoutePMSuccess, avgRoutePMSuccess]
  congr 1
  funext x y
  simp only [routePMSuccess, routePMSuccessOf]
  rw [← finalState, ← finalState, finalState_pad]

end Pad

end BoundedWorkspaceStrategy

namespace CloningGame

open BoundedWorkspace

variable (X Y : Type) {q : ℕ} (hq : 2 ≤ q)

/-- The phase-covariant cloner attack for arbitrary inputs (`pcProtocol` ignores the inputs). -/
noncomputable def pcProtocolOn : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  pcProtocol.comap (fun _ => ()) (fun _ => false)

/-- The phase-covariant cloner attack as a bounded coherent-workspace strategy (charged dilation;
Alice's workspace is her input qubit and the clone she sends, Bob's is trivial). -/
noncomputable def pcWorkspaceStrategy :
    BoundedWorkspaceStrategy X Y (Fin 2) (Fin 2) Unit Unit (Fin 2) (Fin 2) :=
  BoundedWorkspaceStrategy.ofControlledNLQC (pcProtocolOn X Y) BB84Game.breidbartEmbA
    (Function.Embedding.refl _)

/-- **The phase-covariant attack passes the prepare-and-measure routing test with probability
`β` on every input, for every `f`.** -/
theorem routePMSuccess_pcWorkspaceStrategy [Fintype X] [Fintype Y] (f : X → Y → Bool) (x : X)
    (y : Y) : (pcWorkspaceStrategy X Y).routePMSuccess f x y = beta := by
  refine (BoundedWorkspaceStrategy.routePMSuccess_ofControlledNLQC (pcProtocolOn X Y)
    BB84Game.breidbartEmbA (Function.Embedding.refl _) f x y).trans ?_
  change bb84Fidelity (pcProtocol.routeOutput (f x y) () false) = beta
  cases f x y
  · rw [pcProtocol_routeOutput_false, bb84Fidelity_pcCloner, beta, pmCoeff]
  · rw [pcProtocol_routeOutput_true, bb84Fidelity_pcCloner, beta, pmCoeff]

/-- **The phase-covariant attack at budget `q ≥ 2`**, partition `(1, 0)`: `pcWorkspaceStrategy`
padded into Alice's `2^(q-1) × 2` and Bob's `2^q × 1` workspaces. -/
noncomputable def pcAtBudget :
    BoundedWorkspaceStrategy.AtBudget X Y q (oneZeroPartition q (by omega)) :=
  (pcWorkspaceStrategy X Y).pad
    (Fin.castLEEmb (show 2 ≤ 2 ^ (q - 1) from two_le_two_pow_sub_one hq))
    (Fin.castLEEmb (show 2 ≤ 2 ^ 1 by norm_num))
    (unitEmbFin (show 0 < 2 ^ (q - 0) by positivity))
    (unitEmbFin (show 0 < 2 ^ 0 by norm_num))

/-- **The phase-covariant attack at budget `q` attains `β` on average, for every `f`.** -/
theorem avgRoutePMSuccess_pcAtBudget [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) : (pcAtBudget X Y hq).avgRoutePMSuccess f = beta := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pcAtBudget, BoundedWorkspaceStrategy.avgRoutePMSuccess_pad,
    BoundedWorkspaceStrategy.avgRoutePMSuccess, inputAverage]
  simp only [routePMSuccess_pcWorkspaceStrategy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end CloningGame

namespace BoundedWorkspace

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X]
  [Nonempty Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- **`β` is sharp for prepare-and-measure routing**: for `q ≥ 2`, every `f` and every threshold
`s < β`, the padded phase-covariant attack (no pre-shared entanglement) beats `s`. -/
theorem routePMBeats_of_lt_beta {q : ℕ} (hq : 2 ≤ q) (f : X → Y → Bool) {s : ℝ}
    (hs : s < beta) : RoutePMBeats q f s :=
  ⟨oneZeroPartition q (by omega), CloningGame.pcAtBudget X Y hq, by
    rw [CloningGame.avgRoutePMSuccess_pcAtBudget]
    exact hs⟩

/-- **The prepare-and-measure routing threshold cannot be lowered below `β`**: for `q ≥ 2` and
`s < β`, `Pr_f[RoutePMBeats q f s] = 1`. In particular the Bell-test value `3/4` does not bound
the prepare-and-measure protocol. -/
theorem uniformFunctionProb_routePMBeats_of_lt_beta {q : ℕ} (hq : 2 ≤ q) {s : ℝ}
    (hs : s < beta) :
    uniformFunctionProb (fun f : X → Y → Bool => RoutePMBeats q f s) = 1 :=
  uniformFunctionProb_eq_one fun f => routePMBeats_of_lt_beta hq f hs

end BoundedWorkspace

end NLQC.Core
