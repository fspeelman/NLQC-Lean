module

public import NLQC.Core.Workspace.RandomWorkspaceCounting
public import NLQC.Math.HammingBall

@[expose] public section

/-!
# Classical rounding of bounded-workspace strategies and Hamming-ball counting
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math Real DecoderScore
open scoped Kronecker ComplexOrder Finset

namespace BoundedWorkspace

/-! ### The argmax rounding of a pre-decoding state -/

section Round

variable {ι D : Type} [Fintype ι] [DecidableEq ι] {s : Bool → D → Matrix ι ι ℂ → ℝ} {b : ℝ}

variable (s) in
/-- **The rounding of a pre-decoding vector**: `true` iff the optimized score of target `true`
exceeds that of target `false`. -/
noncomputable def gameRound (φ : ι → ℂ) : Bool :=
  decide (optScore (s false) (vecMulVec φ (star φ)) < optScore (s true) (vecMulVec φ (star φ)))

/-- Close pure states have close optimized scores. -/
theorem abs_optScore_pure_sub_le (hs : IsTwoTargetGameBound s b) {φ φ' : ι → ℂ}
    (hφ : IsUnitVector φ) (hφ' : IsUnitVector φ') (z : Bool) :
    |optScore (s z) (vecMulVec φ (star φ)) - optScore (s z) (vecMulVec φ' (star φ'))| ≤
      vecNorm (φ - φ') := by
  have htr : trace (vecMulVec φ (star φ)) = trace (vecMulVec φ' (star φ')) := by
    rw [trace_vecMulVec_star_self_of_isUnitVector hφ,
      trace_vecMulVec_star_self_of_isUnitVector hφ']
  exact (hs.abs_optScore_sub_le_traceDist z htr).trans (traceDist_vecMulVec_le_vecNorm_sub hφ hφ')

/-- **A good state rounds to its target.** If `s_z(φ) ≥ 1 - e`, `‖φ - φ'‖ ≤ ε` and
`e + ε < 1 - b`, the rounding of `φ'` is `z`. -/
theorem gameRound_eq_of_le (hs : IsTwoTargetGameBound s b) {φ φ' : ι → ℂ}
    (hφ : IsUnitVector φ) (hφ' : IsUnitVector φ') {ε e : ℝ} (hd : vecNorm (φ - φ') ≤ ε)
    (he : e + ε < 1 - b) {z : Bool} (hz : 1 - e ≤ optScore (s z) (vecMulVec φ (star φ))) :
    gameRound s φ' = z := by
  have hz' := abs_optScore_pure_sub_le hs hφ hφ' z
  have hmean := hs.optScore_mean_le _ (vecMulVec_star_self_posSemidef φ')
    (trace_vecMulVec_star_self_of_isUnitVector hφ')
  have h1 := le_abs_self (optScore (s z) (vecMulVec φ (star φ)) -
    optScore (s z) (vecMulVec φ' (star φ')))
  cases z
  · simp only [gameRound, decide_eq_false_iff_not, not_lt]
    linarith
  · simp only [gameRound, decide_eq_true_eq]
    linarith

/-- **A wrongly rounded target has a bounded score.** If the rounding of `φ'` is not `z` and
`‖φ - φ'‖ ≤ ε`, then `s_z(φ) ≤ b + ε`. -/
theorem optScore_le_of_gameRound_ne (hs : IsTwoTargetGameBound s b) {φ φ' : ι → ℂ}
    (hφ : IsUnitVector φ) (hφ' : IsUnitVector φ') {ε : ℝ} (hd : vecNorm (φ - φ') ≤ ε)
    {z : Bool} (hz : gameRound s φ' ≠ z) : optScore (s z) (vecMulVec φ (star φ)) ≤ b + ε := by
  have hz' := abs_optScore_pure_sub_le hs hφ hφ' z
  have hmean := hs.optScore_mean_le _ (vecMulVec_star_self_posSemidef φ')
    (trace_vecMulVec_star_self_of_isUnitVector hφ')
  have h1 := le_abs_self (optScore (s z) (vecMulVec φ (star φ)) -
    optScore (s z) (vecMulVec φ' (star φ')))
  cases z
  · simp only [gameRound, ne_eq, decide_eq_false_iff_not, not_not] at hz
    linarith
  · simp only [gameRound, ne_eq, decide_eq_true_eq, not_lt] at hz
    linarith

end Round

/-! ### The rounding family of bounded-workspace strategies -/

section Family

variable {KA MA KB MB D : Type} [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  {s : Bool → D → Matrix (((KA × MB) × (KB × MA)) × Fin 2) (((KA × MB) × (KB × MA)) × Fin 2) ℂ →
    ℝ} {b : ℝ}

variable (s) in
/-- **The classical rounding function** `g(U, V, ψ)`: the rounding of the pre-decoding vector of
first-stage matrices `U`, `V` and initial state `ψ`. -/
noncomputable def workspaceRound (U : Matrix (KA × MA) (KA × MA) ℂ)
    (V : Matrix (KB × MB) (KB × MB) ℂ) (ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ) : Bool :=
  gameRound s (workspaceNetVec U V ψ)

/-- **Rounding near a strategy.** If a strategy's state and first-stage unitaries on `(x, y)` are
`δ`-close to unit/unitary centres `ψ`, `U`, `V`, then (i) every target `z` with optimized score
`≥ 1 - e`, `e + 3δ < 1 - b`, is the rounding `g(U, V, ψ)`, and (ii) every target other than the
rounding has optimized score `≤ b + 3δ`. -/
theorem workspaceRound_spec (hs : IsTwoTargetGameBound s b) {X Y OA OB : Type} [Fintype OA]
    [Fintype OB] [DecidableEq OA] [DecidableEq OB]
    (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) {ψ : ((KA × MA) × (KB × MB)) × Fin 2 → ℂ}
    {U : Matrix (KA × MA) (KA × MA) ℂ} {V : Matrix (KB × MB) (KB × MB) ℂ} (hψ : IsUnitVector ψ)
    (hU : IsIsometry U) (hV : IsIsometry V) {δ : ℝ} {x : X} {y : Y}
    (hψd : vecNorm (S.state - ψ) ≤ δ) (hUd : opNorm (S.encA x - U) ≤ δ)
    (hVd : opNorm (S.encB y - V) ≤ δ) (z : Bool) :
    (∀ e : ℝ, e + 3 * δ < 1 - b →
      1 - e ≤ optScore (s z) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) →
      workspaceRound s U V ψ = z) ∧
    (workspaceRound s U V ψ ≠ z →
      optScore (s z) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) ≤ b + 3 * δ) := by
  have hφ := isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y) S.state_unit
  have hφ' := isUnitVector_workspaceNetVec hU hV hψ
  have hd : vecNorm (workspaceNetVec (S.encA x) (S.encB y) S.state - workspaceNetVec U V ψ) ≤
      3 * δ :=
    (vecNorm_workspaceNetVec_sub_le (S.encA_unitary x) (S.encB_unitary y) hU hψ).trans
      (by linarith)
  exact ⟨fun e he h => gameRound_eq_of_le hs hφ hφ' hd he h,
    fun h => optScore_le_of_gameRound_ne hs hφ hφ' hd h⟩

variable [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]

/-- **The `(ε, q)`-classical rounding** (BCS `lem:classical_compression`, through a two-target game
bound). For `δ > 0` there are nets `F_S` of unit vectors and `F_A`, `F_B` of unitaries, of the
stated sizes and independent of the inputs, such that every strategy has `ψ ∈ F_S`,
`f_A : X → F_A`, `f_B : Y → F_B` for which, on every input pair and target `z`: a score
`≥ 1 - e` with `e + 3δ < 1 - b` forces `g(f_A x, f_B y, ψ) = z`, and `g(f_A x, f_B y, ψ) ≠ z` forces
a score `≤ b + 3δ`. -/
theorem exists_workspaceRounding (hs : IsTwoTargetGameBound s b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (FS : Finset (((KA × MA) × (KB × MB)) × Fin 2 → ℂ))
      (FA : Finset (Matrix (KA × MA) (KA × MA) ℂ)) (FB : Finset (Matrix (KB × MB) (KB × MB) ℂ)),
      (FS.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) ∧
      (FA.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2) ∧
      (FB.card : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2) ∧
      ∀ {X Y OA OB : Type} [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB]
        (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB),
        ∃ ψ ∈ FS, ∃ fA : X → Matrix (KA × MA) (KA × MA) ℂ, (∀ x, fA x ∈ FA) ∧
          ∃ fB : Y → Matrix (KB × MB) (KB × MB) ℂ, (∀ y, fB y ∈ FB) ∧ ∀ x y z,
            (∀ e : ℝ, e + 3 * δ < 1 - b →
              1 - e ≤ optScore (s z) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
                (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) →
              workspaceRound s (fA x) (fB y) ψ = z) ∧
            (workspaceRound s (fA x) (fB y) ψ ≠ z →
              optScore (s z) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
                (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) ≤ b + 3 * δ) := by
  classical
  obtain ⟨FS, hFS, hFScard, hFSnet⟩ :=
    exists_unitVector_net (((KA × MA) × (KB × MB)) × Fin 2) hδ
  obtain ⟨FA, hFA, hFAcard, hFAnet⟩ := exists_unitary_net (KA × MA) hδ
  obtain ⟨FB, hFB, hFBcard, hFBnet⟩ := exists_unitary_net (KB × MB) hδ
  refine ⟨FS, FA, FB, hFScard, hFAcard, hFBcard, fun {X Y OA OB} _ _ _ _ S => ?_⟩
  obtain ⟨ψ, hψ, hψd⟩ := hFSnet S.state S.state_unit
  choose gA hgA hgAd using fun x =>
    hFAnet (S.encA x) (workspaceNet_mem_unitaryGroup_of_isIsometry (S.encA_unitary x))
  choose gB hgB hgBd using fun y =>
    hFBnet (S.encB y) (workspaceNet_mem_unitaryGroup_of_isIsometry (S.encB_unitary y))
  exact ⟨ψ, hψ, gA, hgA, gB, hgB, fun x y z =>
    workspaceRound_spec hs S (hFS ψ hψ) (workspaceNet_isIsometry_of_mem (hFA _ (hgA x)))
      (workspaceNet_isIsometry_of_mem (hFB _ (hgB y))) hψd (hgAd x) (hgBd y) z⟩

end Family

/-! ### Counting with Hamming balls -/

section Counting

variable {X Y KA MA KB MB D : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype KA] [Fintype MA] [Fintype KB] [Fintype MB]
  [DecidableEq KA] [DecidableEq MA] [DecidableEq KB] [DecidableEq MB]
  [Nonempty KA] [Nonempty MA] [Nonempty KB] [Nonempty MB]
  {s : Bool → D → Matrix (((KA × MB) × (KB × MA)) × Fin 2) (((KA × MB) × (KB × MA)) × Fin 2) ℂ →
    ℝ} {b : ℝ}

/-- **The rounded tables.** There is a family `T : κ → (X × Y → Bool)` of at most
`M = |F_S| |F_A|^|X| |F_B|^|Y|` tables, chosen before `f`, such that every strategy and every `f`
have a table `T k` agreeing with `f` on every pair where the strategy's optimized score of
`f x y` is `≥ 1 - e` (`e + 3δ < 1 - b`), and with score `≤ b + 3δ` wherever `T k ≠ f`. -/
theorem exists_rounding_table (hs : IsTwoTargetGameBound s b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (T : κ → X × Y → Bool),
      (Fintype.card κ : ℝ) ≤ (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y ∧
      ∀ {OA OB : Type} [Fintype OA] [Fintype OB] [DecidableEq OA] [DecidableEq OB]
        (S : BoundedWorkspaceStrategy X Y KA MA KB MB OA OB) (f : X → Y → Bool), ∃ k, ∀ x y,
          (∀ e : ℝ, e + 3 * δ < 1 - b →
            1 - e ≤ optScore (s (f x y)) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
              (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) → T k (x, y) = f x y) ∧
          (T k (x, y) ≠ f x y →
            optScore (s (f x y)) (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
              (star (workspaceNetVec (S.encA x) (S.encB y) S.state))) ≤ b + 3 * δ) := by
  classical
  obtain ⟨FS, FA, FB, hS, hA, hB, hround⟩ := exists_workspaceRounding (KA := KA) (MA := MA)
    (KB := KB) (MB := MB) hs hδ
  refine ⟨FS × (X → FA) × (Y → FB), inferInstance,
    fun k i => workspaceRound s (k.2.1 i.1) (k.2.2 i.2) k.1, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    push_cast
    rw [← mul_assoc]
    gcongr
  · intro OA OB _ _ _ _ S f
    obtain ⟨ψ, hψ, fA, hfA, fB, hfB, h⟩ := hround S
    exact ⟨(⟨ψ, hψ⟩, fun x => ⟨fA x, hfA x⟩, fun y => ⟨fB y, hfB y⟩), fun x y =>
      ⟨fun e he hz => (h x y (f x y)).1 e he hz, fun hne => (h x y (f x y)).2 hne⟩⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- **Average success against a far function.** If the success `v` is at most `1` and at most
`b + 3δ` on the `m` pairs where the table differs from `f`, its average is
`≤ 1 - (m/N)(1 - b - 3δ)`. -/
theorem inputAverage_le_of_disagree {v : X → Y → ℝ} {T : X × Y → Bool} {f : X → Y → Bool}
    {c : ℝ} (hv1 : ∀ x y, v x y ≤ 1) (hvc : ∀ x y, T (x, y) ≠ f x y → v x y ≤ c) :
    inputAverage v ≤ 1 - (#{i : X × Y | T i ≠ f i.1 i.2} : ℝ) /
      (Fintype.card X * Fintype.card Y) * (1 - c) := by
  classical
  set B : Finset (X × Y) := {i : X × Y | T i ≠ f i.1 i.2}
  have hpt : ∀ i : X × Y, v i.1 i.2 ≤ 1 - (if i ∈ B then 1 - c else 0) := fun i => by
    by_cases hi : i ∈ B
    · have := hvc i.1 i.2 (by simpa [B] using hi)
      simp only [hi, ↓reduceIte]
      linarith
    · simp only [hi, ↓reduceIte, sub_zero]
      exact hv1 i.1 i.2
  have hsum : ∑ x, ∑ y, v x y ≤ (Fintype.card X * Fintype.card Y : ℝ) - B.card * (1 - c) := by
    rw [← Fintype.sum_prod_type' (fun x y => v x y)]
    calc ∑ i : X × Y, v i.1 i.2 ≤ ∑ i : X × Y, (1 - (if i ∈ B then 1 - c else 0)) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
  rcases (Fintype.card X * Fintype.card Y).eq_zero_or_pos with h0 | hpos
  · have h0' : (Fintype.card X : ℝ) * Fintype.card Y = 0 := by exact_mod_cast h0
    simp only [inputAverage, h0', _root_.inv_zero, zero_mul, div_zero, sub_zero]
    norm_num
  · have hN : (0 : ℝ) < Fintype.card X * Fintype.card Y := by exact_mod_cast hpos
    rw [inputAverage, inv_mul_le_iff₀ hN]
    rw [mul_sub, mul_one, ← mul_assoc, mul_div_cancel₀ _ hN.ne']
    linarith

omit [DecidableEq X] [DecidableEq Y] in
/-- More than `r` disagreements as a lower bound on the disagreement count. -/
theorem card_disagree_ge_of_lt_hammingDist {T : X × Y → Bool} {f : X → Y → Bool} {r : ℕ}
    (h : r < hammingDist (Function.uncurry f) T) :
    r + 1 ≤ #{i : X × Y | T i ≠ f i.1 i.2} := by
  classical
  have : hammingDist (Function.uncurry f) T = #{i : X × Y | T i ≠ f i.1 i.2} := by
    unfold hammingDist
    congr 1
    exact Finset.filter_congr fun i _ => ne_comm
  omega

/-- **Rounding count, average success.** For a two-target game bound `b`, `δ > 0` with
`3δ ≤ 1 - b`, and `r : ℕ`: the probability over `f` that some strategy (chosen after `f`) has
average success `> 1 - ((r + 1)/N)(1 - b - 3δ)`, `N = |X||Y|`, is at most `M V(N, r) / 2^N`,
`M` the rounding-family size. -/
theorem uniformFunctionProb_exists_avg_gt_le_of_rounding (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2) → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ : ℝ} (hδ : 0 < δ) (h3δ : 3 * δ ≤ 1 - b) (r : ℕ) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
          1 - ((r + 1 : ℝ) / (Fintype.card X * Fintype.card Y)) * (1 - b - 3 * δ) <
            inputAverage (v S f)) ≤
      (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y *
        hammingBallVolume (Fintype.card X * Fintype.card Y) r /
          2 ^ (Fintype.card X * Fintype.card Y) := by
  classical
  obtain ⟨κ, _, T, hcard, hT⟩ := exists_rounding_table (X := X) (Y := Y) (KA := KA) (MA := MA)
    (KB := KB) (MB := MB) hs hδ
  have hsub : ∀ f : X → Y → Bool, (∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
      1 - ((r + 1 : ℝ) / (Fintype.card X * Fintype.card Y)) * (1 - b - 3 * δ) <
        inputAverage (v S f)) → ∃ k, hammingDist (Function.uncurry f) (T k) ≤ r := by
    intro f ⟨S, hS⟩
    by_contra hfar
    simp only [not_exists, not_le] at hfar
    obtain ⟨k, hk⟩ := hT S f
    have hv1 : ∀ x y, v S f x y ≤ 1 := fun x y =>
      (hv S f x y).trans ((isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y)
        S.state_unit) |> fun h => (hs.optScore_mem_Icc (vecMulVec_star_self_posSemidef _)
          (trace_vecMulVec_star_self_of_isUnitVector h) _).2)
    have hle := inputAverage_le_of_disagree (c := b + 3 * δ) hv1
      (fun x y hne => (hv S f x y).trans ((hk x y).2 hne))
    have hm := card_disagree_ge_of_lt_hammingDist (hfar k)
    have hm' : ((r + 1 : ℕ) : ℝ) ≤ #{i : X × Y | T k i ≠ f i.1 i.2} := by exact_mod_cast hm
    push_cast at hm'
    have hN : (0 : ℝ) ≤ Fintype.card X * Fintype.card Y := by positivity
    have hmono : ((r + 1 : ℝ) / (Fintype.card X * Fintype.card Y)) * (1 - b - 3 * δ) ≤
        (#{i : X × Y | T k i ≠ f i.1 i.2} : ℝ) / (Fintype.card X * Fintype.card Y) *
          (1 - (b + 3 * δ)) := by
      rw [show 1 - (b + 3 * δ) = 1 - b - 3 * δ by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm' hN) (by linarith)
    linarith
  refine (uniformFunctionProb_le_of_uncurry
    (P := fun g => ∃ k, hammingDist g (T k) ≤ r) hsub).trans ?_
  have hc := card_filter_exists_hammingDist_le T r
  rw [Fintype.card_prod] at hc
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((Finset.univ.filter fun g : X × Y → Bool => ∃ k, hammingDist g (T k) ≤ r).card : ℝ)
      ≤ (Fintype.card κ * hammingBallVolume (Fintype.card X * Fintype.card Y) r : ℕ) := by
        exact_mod_cast hc
    _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- **Rounding count, `(ε, l)`-perfect strategies.** For `e + 3δ < 1 - b` and `r : ℕ`: the
probability over `f` that some strategy has at least `N - r` input pairs with optimized-score
success `≥ 1 - e` is at most `M V(N, r) / 2^N`. -/
theorem uniformFunctionProb_exists_card_good_ge_le_of_rounding (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2) → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ e : ℝ} (hδ : 0 < δ) (he : e + 3 * δ < 1 - b) (r : ℕ) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
          Fintype.card X * Fintype.card Y ≤ #{i : X × Y | 1 - e ≤ v S f i.1 i.2} + r) ≤
      (1 + 2 / δ) ^ (2 * Fintype.card (((KA × MA) × (KB × MB)) × Fin 2)) *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KA × MA) ^ 2)) ^ Fintype.card X *
        ((1 + 2 / δ) ^ (2 * Fintype.card (KB × MB) ^ 2)) ^ Fintype.card Y *
        hammingBallVolume (Fintype.card X * Fintype.card Y) r /
          2 ^ (Fintype.card X * Fintype.card Y) := by
  classical
  obtain ⟨κ, _, T, hcard, hT⟩ := exists_rounding_table (X := X) (Y := Y) (KA := KA) (MA := MA)
    (KB := KB) (MB := MB) hs hδ
  have hsub : ∀ f : X → Y → Bool, (∃ S : BoundedWorkspaceStrategy X Y KA MA KB MB (Fin 2) (Fin 2),
      Fintype.card X * Fintype.card Y ≤ #{i : X × Y | 1 - e ≤ v S f i.1 i.2} + r) →
      ∃ k, hammingDist (Function.uncurry f) (T k) ≤ r := by
    intro f ⟨S, hS⟩
    obtain ⟨k, hk⟩ := hT S f
    refine ⟨k, hammingDist_le_of_card_agree ?_⟩
    rw [Fintype.card_prod]
    refine hS.trans (Nat.add_le_add_right (Finset.card_le_card fun i hi => ?_) r)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ((hk i.1 i.2).1 e he ((hi.trans (hv S f i.1 i.2)))).symm
  refine (uniformFunctionProb_le_of_uncurry
    (P := fun g => ∃ k, hammingDist g (T k) ≤ r) hsub).trans ?_
  have hc := card_filter_exists_hammingDist_le T r
  rw [Fintype.card_prod] at hc
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((Finset.univ.filter fun g : X × Y → Bool => ∃ k, hammingDist g (T k) ≤ r).card : ℝ)
      ≤ (Fintype.card κ * hammingBallVolume (Fintype.card X * Fintype.card Y) r : ℕ) := by
        exact_mod_cast hc
    _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)

end Counting

/-! ### Budget `q` -/

section Budget

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- **The rounding count at budget `q`** (fixed partition `p`, `|X| = |Y| = 2^n`): the
probability that some budget-`q` strategy has average success
`> 1 - ((r + 1)/2^(2n))(1 - b - 3δ)` is at most `exp(A(n, q, δ)) V(2^(2n), r) / 2^(2^(2n))`. -/
theorem uniformFunctionProb_exists_avg_gt_le_of_rounding_atBudget {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ)
    (p : BoundedWorkspacePartition q) {D : Type}
    {s : Bool → D → Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2) ℂ → ℝ} {b : ℝ}
    (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy.AtBudget X Y q p → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ : ℝ} (hδ : 0 < δ) (h3δ : 3 * δ ≤ 1 - b) (r : ℕ) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p,
          1 - ((r + 1 : ℝ) / 2 ^ (2 * n)) * (1 - b - 3 * δ) < inputAverage (v S f)) ≤
      exp (randomRouteExponent n q δ) * hammingBallVolume (2 ^ (2 * n)) r /
        2 ^ (2 ^ (2 * n)) := by
  have h := uniformFunctionProb_exists_avg_gt_le_of_rounding (X := X) (Y := Y) hs v hv hδ h3δ r
  have hN : Fintype.card X * Fintype.card Y = 2 ^ (2 * n) := by rw [hX, hY, ← pow_add, two_mul]
  have hN' : (Fintype.card X : ℝ) * Fintype.card Y = 2 ^ (2 * n) := by exact_mod_cast hN
  have hM := randomWorkspaceNetCount_atBudget_eq_exp hX hY q p hδ 0
  simp only [zero_pow (two_ne_zero), mul_zero, neg_zero, exp_zero, mul_one, sub_zero] at hM
  rw [hN', hN, hM] at h
  convert h using 2

/-- **The rounding count at budget `q`, good pairs** (fixed partition): the probability that some
budget-`q` strategy has at least `2^(2n) - r` input pairs with success `≥ 1 - e`
(`e + 3δ < 1 - b`) is at most `exp(A(n, q, δ)) V(2^(2n), r) / 2^(2^(2n))`. -/
theorem uniformFunctionProb_exists_card_good_ge_le_of_rounding_atBudget {n : ℕ}
    (hX : Fintype.card X = 2 ^ n) (hY : Fintype.card Y = 2 ^ n) (q : ℕ)
    (p : BoundedWorkspacePartition q) {D : Type}
    {s : Bool → D → Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2) ℂ → ℝ} {b : ℝ}
    (hs : IsTwoTargetGameBound s b)
    (v : BoundedWorkspaceStrategy.AtBudget X Y q p → (X → Y → Bool) → X → Y → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ optScore (s (f x y))
      (vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ e : ℝ} (hδ : 0 < δ) (he : e + 3 * δ < 1 - b) (r : ℕ) :
    uniformFunctionProb (fun f : X → Y → Bool =>
        ∃ S : BoundedWorkspaceStrategy.AtBudget X Y q p,
          2 ^ (2 * n) ≤ #{i : X × Y | 1 - e ≤ v S f i.1 i.2} + r) ≤
      exp (randomRouteExponent n q δ) * hammingBallVolume (2 ^ (2 * n)) r /
        2 ^ (2 ^ (2 * n)) := by
  have h := uniformFunctionProb_exists_card_good_ge_le_of_rounding (X := X) (Y := Y) hs v hv hδ
    he r
  have hN : Fintype.card X * Fintype.card Y = 2 ^ (2 * n) := by rw [hX, hY, ← pow_add, two_mul]
  have hM := randomWorkspaceNetCount_atBudget_eq_exp hX hY q p hδ 0
  simp only [zero_pow (two_ne_zero), mul_zero, neg_zero, exp_zero, mul_one, sub_zero] at hM
  rw [hN, hM] at h
  exact h

end Budget

end BoundedWorkspace

end NLQC.Core
