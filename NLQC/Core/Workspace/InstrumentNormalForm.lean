module

public import NLQC.Core.Workspace.BoundedIOInstrumentStrategy
public import NLQC.Math.CaratheodoryWeights

@[expose] public section

/-!
# The instrument normal form: at most `d²` outcomes per local input
-/

namespace NLQC.Core

open Matrix NLQC BoundedWorkspace
open scoped Kronecker

namespace BoundedIOInstrumentStrategy

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {OA OB : Type}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)] [Fintype OA]
  [Fintype OB] [DecidableEq OA] [DecidableEq OB]

/-! ### Scaling Kraus operators -/

section Scaling

variable {ι κ : Type} [Fintype ι]

/-- `Ad_{rM} = r² Ad_M` for real `r`. -/
theorem adConj_real_smul (r : ℝ) (M : Matrix κ ι ℂ) :
    adConj ((r : ℂ) • M) = ((r ^ 2 : ℝ) : ℂ) • adConj M := by
  refine LinearMap.ext fun ρ => ?_
  simp only [adConj_apply, LinearMap.smul_apply, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  push_cast
  ring

omit [Fintype ι] in
/-- `(√w)² = w` as complex numbers, for `w ≥ 0`. -/
theorem ofReal_sqrt_mul_self {w : ℝ} (hw : 0 ≤ w) :
    ((√w : ℝ) : ℂ) * ((√w : ℝ) : ℂ) = (w : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw]

end Scaling

/-- The test score `Re Tr(T ρ_{jl})` of the branch `(j, l)` of `S` on inputs `(x, y)`. -/
noncomputable def branchScore
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) (y : Y)
    (T : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) (j : S.JA) (l : S.JB) : ℝ :=
  testScore T (amplify (S.branchChannel x y j l) (Fin 2) (vecMulVec S.state (star S.state)))

theorem amplify_finset_sum_instrument {ι κ γ α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (s : Finset γ) (Φ : γ → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (ρ : Matrix (ι × α) (ι × α) ℂ) :
    amplify (∑ i ∈ s, Φ i) α ρ = ∑ i ∈ s, amplify (Φ i) α ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, amplify_add, ih]

theorem testScore_finset_sum {ι γ : Type} [Fintype ι] (s : Finset γ) (T : Matrix ι ι ℂ)
    (ρ : γ → Matrix ι ι ℂ) : testScore T (∑ i ∈ s, ρ i) = ∑ i ∈ s, testScore T (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [testScore]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, testScore_add, ih]

/-- **Test scores are sums of branch scores.** -/
theorem testScore_finalState
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) (y : Y)
    (T : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) :
    testScore T (S.finalState x y) = ∑ j, ∑ l, S.branchScore x y T j l := by
  simp only [finalState, finalStateOf, channel, amplify_finset_sum_instrument,
    testScore_finset_sum, branchScore]

/-- A branch of a vanishing Kraus operator has score `0`. -/
theorem branchScore_of_krausA_eq_zero
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) {x : X} (y : Y)
    (T : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) {j : S.JA} (h : S.krausA x j = 0)
    (l : S.JB) : S.branchScore x y T j l = 0 := by
  have h0 : S.branchChannel x y j l = 0 := by
    simp only [branchChannel, exchangeRound, h, Matrix.zero_kronecker]
    have : adConj (0 : Matrix ((KA (S.splitA x j) × MA (S.splitA x j)) ×
        (KB (S.splitB y l) × MB (S.splitB y l))) (WA × WB) ℂ) = 0 :=
      LinearMap.ext fun ρ => by simp
    rw [this, LinearMap.comp_zero, LinearMap.comp_zero]
  simp [branchScore, h0, testScore]

/-- A branch of a vanishing Kraus operator of Bob has score `0`. -/
theorem branchScore_of_krausB_eq_zero
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) {y : Y}
    (T : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) (j : S.JA) {l : S.JB}
    (h : S.krausB y l = 0) : S.branchScore x y T j l = 0 := by
  have h0 : S.branchChannel x y j l = 0 := by
    simp only [branchChannel, exchangeRound, h, Matrix.kronecker_zero]
    have : adConj (0 : Matrix ((KA (S.splitA x j) × MA (S.splitA x j)) ×
        (KB (S.splitB y l) × MB (S.splitB y l))) (WA × WB) ℂ) = 0 :=
      LinearMap.ext fun ρ => by simp
    rw [this, LinearMap.comp_zero, LinearMap.comp_zero]
  simp [branchScore, h0, testScore]

/-! ### Reweighting outcomes -/

section Reweight

variable (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB)
  {JA' JB' : Type} [Fintype JA'] [Fintype JB'] [DecidableEq JA'] [DecidableEq JB']

/-- **Reweighted outcomes.** Alice's outcome `i` on input `x` is the outcome `g_A x i` of `S` with
Kraus operator `√(w_A x i) K^x_{g_A x i}`, its split and its decoders; likewise Bob. A valid
instrument strategy when `Σ_i w_A x i K†K = 1` and `Σ_l w_B y l L†L = 1`. -/
noncomputable def reweight (gA : X → JA' → S.JA) (gB : Y → JB' → S.JB) (wA : X → JA' → ℝ)
    (wB : Y → JB' → ℝ) (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
    (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
    (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1) :
    BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB where
  JA := JA'
  JB := JB'
  EA := S.EA
  EB := S.EB
  state := S.state
  state_unit := S.state_unit
  splitA x i := S.splitA x (gA x i)
  splitB y l := S.splitB y (gB y l)
  krausA x i := ((√(wA x i) : ℝ) : ℂ) • S.krausA x (gA x i)
  krausB y l := ((√(wB y l) : ℝ) : ℂ) • S.krausB y (gB y l)
  krausA_complete x := by
    rw [← hA x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ofReal_sqrt_mul_self (hwA x i)]
  krausB_complete y := by
    rw [← hB y]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ofReal_sqrt_mul_self (hwB y l)]
  decA x y i l := S.decA x y (gA x i) (gB y l)
  decB x y i l := S.decB x y (gA x i) (gB y l)
  decA_isometry x y i l := S.decA_isometry x y _ _
  decB_isometry x y i l := S.decB_isometry x y _ _

variable (gA : X → JA' → S.JA) (gB : Y → JB' → S.JB) (wA : X → JA' → ℝ) (wB : Y → JB' → ℝ)
  (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
  (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
  (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1)

/-- **Branches of the reweighted strategy** are the old branches scaled by `w_A x i w_B y l`. -/
theorem branchChannel_reweight (x : X) (y : Y) (i : JA') (l : JB') :
    (S.reweight gA gB wA wB hwA hwB hA hB).branchChannel x y i l =
      ((wA x i * wB y l : ℝ) : ℂ) • S.branchChannel x y (gA x i) (gB y l) := by
  change exchangeRound (((√(wA x i) : ℝ) : ℂ) • S.krausA x (gA x i))
    (((√(wB y l) : ℝ) : ℂ) • S.krausB y (gB y l)) (S.decA x y (gA x i) (gB y l))
    (S.decB x y (gA x i) (gB y l)) = _
  rw [branchChannel, exchangeRound, exchangeRound, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, ← Complex.ofReal_mul, adConj_real_smul, LinearMap.comp_smul, LinearMap.comp_smul]
  congr 2
  rw [mul_pow, Real.sq_sqrt (hwA x i), Real.sq_sqrt (hwB y l)]

/-- **Test scores of the reweighted strategy**: `Σ_{i,l} w_A x i w_B y l b(g_A x i, g_B y l)`. -/
theorem testScore_finalState_reweight (x : X) (y : Y)
    (T : Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) :
    testScore T ((S.reweight gA gB wA wB hwA hwB hA hB).finalState x y) =
      ∑ i, ∑ l, wA x i * wB y l * S.branchScore x y T (gA x i) (gB y l) := by
  rw [testScore_finalState]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  change testScore T (amplify ((S.reweight gA gB wA wB hwA hwB hA hB).branchChannel x y i l)
    (Fin 2) (vecMulVec S.state (star S.state))) = _
  erw [branchChannel_reweight]
  rw [amplify_smul, testScore_smul]
  rfl

end Reweight

/-! ### The normal form -/

/-- A unit initial state forces a nonempty input register. -/
theorem nonempty_WA (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) :
    Nonempty WA := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := S.state_unit
  simp [IsUnitVector] at this

/-- A unit initial state forces a nonempty input register (Bob). -/
theorem nonempty_WB (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) :
    Nonempty WB := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := S.state_unit
  simp [IsUnitVector] at this

/-- Every instrument has at least one outcome. -/
theorem nonempty_JA (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (x : X) :
    Nonempty S.JA := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨w⟩ := S.nonempty_WA
  have h1 := congrFun (congrFun (S.krausA_complete x) w) w
  simp at h1

/-- Every instrument of Bob has at least one outcome. -/
theorem nonempty_JB (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB) (y : Y) :
    Nonempty S.JB := by
  by_contra h
  rw [not_nonempty_iff] at h
  obtain ⟨w⟩ := S.nonempty_WB
  have h1 := congrFun (congrFun (S.krausB_complete y) w) w
  simp at h1

/-- **The instrument normal form** (`lem:strategy-form`, single shot). For every family of tests
`T x y` on the outputs and the reference, every strategy `S` is matched or outperformed in its
input-averaged test score by a reweighted strategy whose record types are `Fin (|W_A|²)` and
`Fin (|W_B|²)`: at most `d²` outcomes per local input. -/
theorem exists_reweight_normalForm [Fintype X] [Fintype Y]
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB OA OB)
    (T : X → Y → Matrix ((OA × OB) × Fin 2) ((OA × OB) × Fin 2) ℂ) :
    ∃ (gA : X → Fin (Fintype.card WA ^ 2) → S.JA) (gB : Y → Fin (Fintype.card WB ^ 2) → S.JB)
      (wA : X → Fin (Fintype.card WA ^ 2) → ℝ) (wB : Y → Fin (Fintype.card WB ^ 2) → ℝ)
      (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
      (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
      (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1),
      inputAverage (fun x y => testScore (T x y) (S.finalState x y)) ≤
        inputAverage (fun x y =>
          testScore (T x y) ((S.reweight gA gB wA wB hwA hwB hA hB).finalState x y)) := by
  classical
  set b : X → Y → S.JA → S.JB → ℝ := fun x y j l => S.branchScore x y (T x y) j l with hbdef
  -- Alice: reduce each input `x`
  have hAlice : ∀ x, ∃ (g : Fin (Fintype.card WA ^ 2) → S.JA)
      (w : Fin (Fintype.card WA ^ 2) → ℝ), (∀ i, 0 ≤ w i) ∧
      ∑ i, (w i : ℂ) • ((S.krausA x (g i))ᴴ * S.krausA x (g i)) = 1 ∧
      ∑ j, (∑ y, ∑ l, b x y j l) ≤ ∑ i, w i * (∑ y, ∑ l, b x y (g i) l) := fun x => by
    have := S.nonempty_JA x
    obtain ⟨g, w, hw, hsum, hobj⟩ := NLQC.Math.exists_fin_reweight_kraus (S.krausA x)
      (fun j => ∑ y, ∑ l, b x y j l) fun j hj => by
        simp [hbdef, S.branchScore_of_krausA_eq_zero _ _ hj]
    exact ⟨g, w, hw, by rw [hsum, S.krausA_complete x], hobj⟩
  choose gA wA hwA hA hobjA using hAlice
  -- Bob: reduce each input `y`, with Alice's reduced weights fixed
  have hBob : ∀ y, ∃ (g : Fin (Fintype.card WB ^ 2) → S.JB)
      (w : Fin (Fintype.card WB ^ 2) → ℝ), (∀ l, 0 ≤ w l) ∧
      ∑ l, (w l : ℂ) • ((S.krausB y (g l))ᴴ * S.krausB y (g l)) = 1 ∧
      ∑ l, (∑ x, ∑ i, wA x i * b x y (gA x i) l) ≤
        ∑ l', w l' * (∑ x, ∑ i, wA x i * b x y (gA x i) (g l')) := fun y => by
    have := S.nonempty_JB y
    obtain ⟨g, w, hw, hsum, hobj⟩ := NLQC.Math.exists_fin_reweight_kraus (S.krausB y)
      (fun l => ∑ x, ∑ i, wA x i * b x y (gA x i) l) fun l hl => by
        simp [hbdef, S.branchScore_of_krausB_eq_zero _ _ _ hl]
    exact ⟨g, w, hw, by rw [hsum, S.krausB_complete y], hobj⟩
  choose gB wB hwB hB hobjB using hBob
  refine ⟨gA, gB, wA, wB, hwA, hwB, hA, hB, ?_⟩
  simp only [inputAverage]
  simp only [testScore_finalState_reweight]
  simp only [testScore_finalState]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- `Σ_{x,y,j,l} b ≤ Σ_{x,y,i,l} w_A b(g_A ·) ≤ Σ_{x,y,i,l'} w_A w_B b(g_A ·, g_B ·)`
  have step1 : ∑ x, ∑ y, ∑ j, ∑ l, b x y j l ≤
      ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l := by
    calc ∑ x, ∑ y, ∑ j, ∑ l, b x y j l = ∑ x, ∑ j, ∑ y, ∑ l, b x y j l := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ ≤ ∑ x, ∑ i, wA x i * ∑ y, ∑ l, b x y (gA x i) l :=
          Finset.sum_le_sum fun x _ => hobjA x
      _ = ∑ x, ∑ i, ∑ y, ∑ l, wA x i * b x y (gA x i) l := by
          simp only [Finset.mul_sum]
      _ = ∑ x, ∑ y, ∑ i, ∑ l, wA x i * b x y (gA x i) l := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ i, ∑ l, wA x i * b x y (gA x i) l := Finset.sum_comm
      _ = ∑ y, ∑ x, ∑ l, ∑ i, wA x i * b x y (gA x i) l := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          exact Finset.sum_comm
      _ = ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact Finset.sum_comm
  have step2 : ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l ≤
      ∑ x, ∑ y, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) := by
    calc ∑ y, ∑ l, ∑ x, ∑ i, wA x i * b x y (gA x i) l ≤
        ∑ y, ∑ l', wB y l' * ∑ x, ∑ i, wA x i * b x y (gA x i) (gB y l') :=
          Finset.sum_le_sum fun y _ => hobjB y
      _ = ∑ y, ∑ l, ∑ x, ∑ i, wA x i * wB y l * b x y (gA x i) (gB y l) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ x, ∑ y, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) := by
          symm
          calc ∑ x, ∑ y, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) =
              ∑ y, ∑ x, ∑ i, ∑ l, wA x i * wB y l * b x y (gA x i) (gB y l) :=
                Finset.sum_comm
            _ = ∑ y, ∑ x, ∑ l, ∑ i, wA x i * wB y l * b x y (gA x i) (gB y l) := by
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
                exact Finset.sum_comm
            _ = ∑ y, ∑ l, ∑ x, ∑ i, wA x i * wB y l * b x y (gA x i) (gB y l) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                exact Finset.sum_comm
  exact step1.trans step2

/-- **Normal form, routing.** -/
theorem exists_normalForm_avgRouteSuccess [Fintype X] [Fintype Y]
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) :
    ∃ (gA : X → Fin (Fintype.card WA ^ 2) → S.JA) (gB : Y → Fin (Fintype.card WB ^ 2) → S.JB)
      (wA : X → Fin (Fintype.card WA ^ 2) → ℝ) (wB : Y → Fin (Fintype.card WB ^ 2) → ℝ)
      (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
      (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
      (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1),
      S.avgRouteSuccess f ≤ (S.reweight gA gB wA wB hwA hwB hA hB).avgRouteSuccess f :=
  S.exists_reweight_normalForm fun x y => routeTest (f x y)

/-- **Normal form, BB84.** -/
theorem exists_normalForm_avgBB84Success [Fintype X] [Fintype Y]
    (S : BoundedIOInstrumentStrategy X Y WA WB SA SB KA MA KB MB (Fin 2) (Fin 2))
    (f : X → Y → Bool) :
    ∃ (gA : X → Fin (Fintype.card WA ^ 2) → S.JA) (gB : Y → Fin (Fintype.card WB ^ 2) → S.JB)
      (wA : X → Fin (Fintype.card WA ^ 2) → ℝ) (wB : Y → Fin (Fintype.card WB ^ 2) → ℝ)
      (hwA : ∀ x i, 0 ≤ wA x i) (hwB : ∀ y l, 0 ≤ wB y l)
      (hA : ∀ x, ∑ i, (wA x i : ℂ) • ((S.krausA x (gA x i))ᴴ * S.krausA x (gA x i)) = 1)
      (hB : ∀ y, ∑ l, (wB y l : ℂ) • ((S.krausB y (gB y l))ᴴ * S.krausB y (gB y l)) = 1),
      S.avgBB84Success f ≤ (S.reweight gA gB wA wB hwA hwB hA hB).avgBB84Success f :=
  S.exists_reweight_normalForm fun x y => bb84Test (f x y)

end BoundedIOInstrumentStrategy

end NLQC.Core
