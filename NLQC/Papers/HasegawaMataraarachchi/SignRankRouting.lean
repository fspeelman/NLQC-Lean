module

public import NLQC.Core.Protocols.PureFidelity
public import NLQC.Math.Forster
public import NLQC.Core.CDQS.BB84Rank

@[expose] public section

/-!
# Hasegawa–Mataraarachchi: sign-rank lower bounds for `f`-routing
-/

namespace NLQC.Papers.HasegawaMataraarachchi

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC

variable {X Y : Type}

theorem half_bound {ε : ℝ} (hε : ε < 1 / 2) : ε < 1 - 1 / Fintype.card (Fin 2) := by
  rw [Fintype.card_fin]
  norm_num
  linarith

/-- **`prop:acm`** (perfect on the `0`-inputs): a protocol perfect on the `0`-inputs with
recovery error `ε < 1/2` (in particular `0.05`) on the `1`-inputs has a real matrix `G`, zero
on the `0`-inputs, positive on the `1`-inputs, of rank at most `d_E⁴`. -/
theorem prop_acm [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteRootFidelity P f 0 ε) (hε : ε < 1 / 2) :
    ∃ G : Matrix X Y ℝ, (∀ x y, f x y = false → G x y = 0) ∧
      (∀ x y, f x y = true → 0 < G x y) ∧ G.rank ≤ schmidtRank P.resource ^ 4 := by
  rw [isRouteRootFidelity_iff] at hP
  exact ⟨P.routeStructureMatrix, fun _ _ hf => hP.routeStructure_eq_zero hf,
    fun _ _ hf => hP.routeStructure_pos (half_bound hε) hf, P.rank_routeStructureMatrix_le⟩

/-- **`prop:acm`, symmetric statement** (perfect on the `1`-inputs). -/
theorem prop_acm_symm [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (hP : IsRouteRootFidelity P f ε 0) (hε : ε < 1 / 2) :
    ∃ G : Matrix X Y ℝ, (∀ x y, f x y = true → G x y = 0) ∧
      (∀ x y, f x y = false → 0 < G x y) ∧ G.rank ≤ schmidtRank P.resource ^ 4 := by
  rw [isRouteRootFidelity_iff] at hP
  have hS := hP.swapRoles
  exact ⟨P.swapRoles.routeStructureMatrix,
    fun x y hf => hS.routeStructure_eq_zero (by simp [hf]),
    fun x y hf => hS.routeStructure_pos (half_bound hε) (by simp [hf]),
    P.swapRoles.rank_routeStructureMatrix_le⟩

variable [Fintype X] [Fintype Y]

/-- **`thm:main`** (perfect on the `0`-inputs): `d_E⁴ ≥ signrank(S_f) - 1`. -/
theorem thm_main_zero {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {ε : ℝ} (hP : IsRouteRootFidelity P f 0 ε) (hε : ε < 1 / 2) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  signRank_le_of_isRouteFidelity (isRouteRootFidelity_iff.mp hP) (half_bound hε)

/-- **`thm:main`** (perfect on the `1`-inputs), by negating `f`. -/
theorem thm_main_one {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {ε : ℝ} (hP : IsRouteRootFidelity P f ε 0) (hε : ε < 1 / 2) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  signRank_le_of_isRouteFidelity' (isRouteRootFidelity_iff.mp hP) (half_bound hε)

/-- **`thm:main`** for exact routing, a special case of both one-sided settings. -/
theorem thm_main_exact {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    (hP : IsRouteRootFidelity P f 0 0) : NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  thm_main_zero hP (by norm_num)

/-- **`thm:main`, cost form for `FR₀`**: every `(0, 0.05)`-correct protocol has
`log₂ d_E ≥ ¼ log₂ max(1, signrank(S_f) - 1)`. -/
theorem FRzero_ge {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le P.one_le_schmidtRank_resource (thm_main_zero hP (by norm_num))

/-- **`thm:main`, cost form for `FR₁`**: every `(0.05, 0)`-correct protocol. -/
theorem FRone_ge {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    (hP : IsRouteRootFidelity P f (1 / 20) 0) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le P.one_le_schmidtRank_resource (thm_main_one hP (by norm_num))

/-- **`thm:main`, cost form for `pFR`**: every exact `(0, 0)`-correct protocol. -/
theorem pFR_ge {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    (hP : IsRouteRootFidelity P f 0 0) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le P.one_le_schmidtRank_resource (thm_main_exact hP)

/-- **`thm:main` in our convention**: exact (diamond error `0`) on the `0`-inputs and diamond
error `δ < 1/2` (half the diamond norm) on the `1`-inputs; `δ = 0.05` is covered. -/
theorem thm_main_diamond {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : IsRouteErr P f 0 δ) (hδ : δ < 1 / 2) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  signRank_le_of_isRouteErr hP (half_bound hδ)

/-- **`thm:main` in our convention**, exact on the `1`-inputs. -/
theorem thm_main_diamond' {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : IsRouteErr P f δ 0) (hδ : δ < 1 / 2) :
    NLQC.Math.signRank f ≤ schmidtRank P.resource ^ 4 + 1 :=
  signRank_le_of_isRouteErr' hP (half_bound hδ)

/-! ### The inner-product function (`cor:upp-ip`) -/

/-- **`eq:forster-ip`**: `signrank(S_{IP_n}) ≥ 2^{n/2}` (Forster's theorem). -/
theorem forster_ip (n : ℕ) : √(2 ^ n : ℝ) ≤ NLQC.Math.signRank (NLQC.Math.innerProduct n) :=
  NLQC.Math.sqrt_two_pow_le_signRank_innerProduct n

/-- `log₂ max(1, signrank(S_{IP_n}) - 1) ≥ n/2 - 1`, for every `n`. -/
theorem logb_max_signRank_innerProduct_ge (n : ℕ) :
    (n : ℝ) / 2 - 1 ≤
      Real.logb 2 (max 1 ((NLQC.Math.signRank (NLQC.Math.innerProduct n) : ℝ) - 1)) := by
  set sr : ℝ := (NLQC.Math.signRank (NLQC.Math.innerProduct n) : ℝ)
  set s : ℝ := √(2 ^ n : ℝ)
  have hs : s ≤ sr := forster_ip n
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hmax : s / 2 ≤ max 1 (sr - 1) := by
    by_cases h2 : s ≤ 2
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hlogs : Real.logb 2 (s / 2) = (n : ℝ) / 2 - 1 := by
    have hsr : s = (2 : ℝ) ^ ((n : ℝ) / 2) := by
      simp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [Real.logb_div hs0.ne' (by norm_num), hsr, Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hmax
  rw [hlogs] at hmono
  exact hmono

/-- The arithmetic of `cor:upp-ip`: `signrank(S_{IP_n}) ≤ d⁴ + 1` forces
`log₂ d ≥ n/8 - 1/4`, for every `n` (the bound is negative for `n ≤ 1`). -/
theorem logb_ge_of_signRank_innerProduct_le (n : ℕ) {d : ℕ} (hd : 1 ≤ d)
    (h : NLQC.Math.signRank (NLQC.Math.innerProduct n) ≤ d ^ 4 + 1) :
    (n : ℝ) / 8 - 1 / 4 ≤ Real.logb 2 d := by
  have hlog := logb_max_signRank_le hd h
  have := logb_max_signRank_innerProduct_ge n
  linarith

variable {n : ℕ}

/-- **`cor:upp-ip`** for `FR₀`: every `(0, 0.05)`-correct protocol for `IP_n` has
`log₂ d_E ≥ n/8 - 1/4`. -/
theorem cor_upp_ip_FRzero
    {P : ControlledNLQC (Fin n → ZMod 2) (Fin n → ZMod 2) (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (NLQC.Math.innerProduct n) 0 (1 / 20)) :
    (n : ℝ) / 8 - 1 / 4 ≤ Real.logb 2 (schmidtRank P.resource) :=
  logb_ge_of_signRank_innerProduct_le n P.one_le_schmidtRank_resource
    (thm_main_zero hP (by norm_num))

/-- **`cor:upp-ip`** for `FR₁`. -/
theorem cor_upp_ip_FRone
    {P : ControlledNLQC (Fin n → ZMod 2) (Fin n → ZMod 2) (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (NLQC.Math.innerProduct n) (1 / 20) 0) :
    (n : ℝ) / 8 - 1 / 4 ≤ Real.logb 2 (schmidtRank P.resource) :=
  logb_ge_of_signRank_innerProduct_le n P.one_le_schmidtRank_resource
    (thm_main_one hP (by norm_num))

/-- **`cor:upp-ip`** for `pFR`. -/
theorem cor_upp_ip_pFR
    {P : ControlledNLQC (Fin n → ZMod 2) (Fin n → ZMod 2) (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (NLQC.Math.innerProduct n) 0 0) :
    (n : ℝ) / 8 - 1 / 4 ≤ Real.logb 2 (schmidtRank P.resource) :=
  logb_ge_of_signRank_innerProduct_le n P.one_le_schmidtRank_resource (thm_main_exact hP)

/-! ### Appendix B: sign rank through the nondeterministic rank -/

section NondetRank

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- **`lem:nrank-signrank`**: `signrank(S_f) ≤ nrank(f)² + 1`. -/
theorem lem_nrank_signrank (f : X → Y → Bool) :
    NLQC.Math.signRank f ≤ NLQC.Math.nondetRank f ^ 2 + 1 :=
  NLQC.Math.signRank_le_nondetRank_sq_add_one f

omit [Fintype X] in
theorem logb_div_eight_le {f : X → Y → Bool} {d : ℕ} (hd : 1 ≤ d)
    (h : NLQC.Math.signRank f ≤ d ^ 8 + 1) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 8 ≤ Real.logb 2 d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h' : (NLQC.Math.signRank f : ℝ) ≤ (d : ℝ) ^ 8 + 1 := by exact_mod_cast h
  have hmax : max 1 ((NLQC.Math.signRank f : ℝ) - 1) ≤ (d : ℝ) ^ 8 :=
    max_le (one_le_pow₀ hd') (by linarith)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- **`cor:routing-via-nrank`** for `FR₀`: `log₂ d_E ≥ ⅛ log₂ max(1, signrank(S_f) - 1)`, through
`nrank(f) ≤ d_E⁴` (Asadi–Culf–May) and `lem:nrank-signrank`; weaker than `thm:main`. -/
theorem cor_routing_via_nrank_FRzero {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 8 ≤
      Real.logb 2 (schmidtRank P.resource) := by
  have hn := nondetRank_le_of_isRouteFidelity (isRouteRootFidelity_iff.mp hP)
    (half_bound (by norm_num : (1 / 20 : ℝ) < 1 / 2))
  refine logb_div_eight_le P.one_le_schmidtRank_resource ((lem_nrank_signrank f).trans ?_)
  have := Nat.pow_le_pow_left hn 2
  rw [← pow_mul] at this
  exact Nat.add_le_add_right this 1

/-- **`cor:routing-via-nrank`** for `FR₁` (through `nrank(1 - f)`). -/
theorem cor_routing_via_nrank_FRone {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f (1 / 20) 0) :
    Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) / 8 ≤
      Real.logb 2 (schmidtRank P.resource) := by
  have hS := (isRouteRootFidelity_iff.mp hP).swapRoles
  have hn := nondetRank_le_of_isRouteFidelity (P := P.swapRoles) hS
    (half_bound (by norm_num : (1 / 20 : ℝ) < 1 / 2))
  rw [← NLQC.Math.signRank_not]
  refine logb_div_eight_le P.one_le_schmidtRank_resource ((lem_nrank_signrank _).trans ?_)
  have := Nat.pow_le_pow_left hn 2
  rw [← pow_mul] at this
  exact Nat.add_le_add_right this 1

/-- **`cor:routing-via-nrank`**, inner product: `FR₀(IP_n) ≥ n/16 - 1/8`. -/
theorem cor_routing_via_nrank_ip {n : ℕ}
    {P : ControlledNLQC (Fin n → ZMod 2) (Fin n → ZMod 2) (Fin 2) Unit (Fin 2) (Fin 2)}
    (hP : IsRouteRootFidelity P (NLQC.Math.innerProduct n) 0 (1 / 20)) :
    (n : ℝ) / 16 - 1 / 8 ≤ Real.logb 2 (schmidtRank P.resource) := by
  have h := cor_routing_via_nrank_FRzero hP
  have := logb_max_signRank_innerProduct_ge n
  linarith

end NondetRank

/-! ### `f`-BB84 (`cor:fbb84`) -/

section FBB84

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- **`cor:fbb84` for `FBB84₀`**: an `f`-BB84 protocol with success probability `1` on the
`0`-inputs and `≥ 1 - ε` (`ε < 1/2`) on the `1`-inputs has
`log₂ d_E ≥ ¼ (log₂ max(1, signrank(S_f) - 1) - 1)`. -/
theorem cor_fbb84_zero {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {ε : ℝ} (hP : IsBB84Correct P f 0 ε) (hε : ε < 1 / 2) :
    (Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) - 1) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le_two P.one_le_schmidtRank_resource (signRank_le_of_isBB84Correct hP hε)

/-- **`cor:fbb84` for `FBB84₁`** (perfect on the `1`-inputs). -/
theorem cor_fbb84_one {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    {ε : ℝ} (hP : IsBB84Correct P f ε 0) (hε : ε < 1 / 2) :
    (Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) - 1) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  logb_max_signRank_le_two P.one_le_schmidtRank_resource (signRank_le_of_isBB84Correct' hP hε)

/-- **`cor:fbb84` for `pFBB84`** (perfect on both classes). -/
theorem cor_fbb84_exact {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)} {f : X → Y → Bool}
    (hP : IsBB84Correct P f 0 0) :
    (Real.logb 2 (max 1 ((NLQC.Math.signRank f : ℝ) - 1)) - 1) / 4 ≤
      Real.logb 2 (schmidtRank P.resource) :=
  cor_fbb84_zero hP (by norm_num)

end FBB84

end NLQC.Papers.HasegawaMataraarachchi
