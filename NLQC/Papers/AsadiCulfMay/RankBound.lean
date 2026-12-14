module

public import NLQC.Core.Protocols.PureFidelity
public import NLQC.Core.CDQS.BB84Rank

@[expose] public section

/-!
# Asadi–Culf–May: rank lower bounds for one-sided-perfect `f`-routing
-/

namespace NLQC.Papers.AsadiCulfMay

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC
open scoped Kronecker ComplexOrder

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q]

/-- **`lemma:f=0tensorproduct`** (corrected threshold): a protocol perfect on the `0`-inputs and
`ε₁`-correct on the `1`-inputs, `ε₁ < 1 - 1/d_Q`, has a product reference/Bob state
`ρ_{Q̄M'} = ρ_{M'} ⊗ ρ_{Q̄}` exactly on the `0`-inputs. -/
theorem f_eq_zero_tensorProduct [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsRouteRootFidelity P f 0 ε₁)
    (hε : ε₁ < 1 - 1 / Fintype.card Q) (x : X) (y : Y) :
    choiMatrix (channelOf (P.bobMid x y)) =
        ptraceB _ Q (choiMatrix (channelOf (P.bobMid x y))) ⊗ₖ
          ptraceA _ Q (choiMatrix (channelOf (P.bobMid x y))) ↔ f x y = false := by
  rw [isRouteRootFidelity_iff] at hP
  rw [← structureFunction_eq_zero_iff_product (trace_channelOf_isometry (P.isIsometry_bobMid x y))]
  change P.routeStructure x y = 0 ↔ _
  constructor
  · intro h0
    cases hf : f x y
    · rfl
    · exact absurd h0 (hP.routeStructure_pos hε hf).ne'
  · exact hP.routeStructure_eq_zero

/-- **`def:structurefunction` in the paper's form**: `g(x, y) = Tr(ρ_{Q̄M'} - I/d ⊗ ρ_{M'})²`
(output-first ordering), and by `clm:trace-sq` this is `Tr ρ_{Q̄M'}² - Tr ρ_{M'}² / d`. -/
theorem structureFunction_eq_trace (P : ControlledNLQC X Y Q Unit Q Q) (x : X) (y : Y) :
    P.routeStructure x y =
      ((choiMatrix (channelOf (P.bobMid x y)) * choiMatrix (channelOf (P.bobMid x y))).trace -
        (Fintype.card Q : ℂ)⁻¹ *
          (ptraceB _ Q (choiMatrix (channelOf (P.bobMid x y))) *
            ptraceB _ Q (choiMatrix (channelOf (P.bobMid x y)))).trace).re := by
  rw [routeStructure, structureFunction_eq_re_trace
    (posSemidef_choiMatrix_channelOf _).isHermitian, choiDefect, trace_sq_sub_ptraceB_kronecker]

/-- **Lemma 3.4**: for a protocol perfect on the `0`-inputs and `ε₁`-correct on the `1`-inputs
(`ε₁ < 1 - 1/d_Q`), the structure function vanishes exactly on the `0`-inputs. -/
theorem structureFunction_eq_zero_iff [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsRouteRootFidelity P f 0 ε₁)
    (hε : ε₁ < 1 - 1 / Fintype.card Q) (x : X) (y : Y) :
    P.routeStructure x y = 0 ↔ f x y = false := by
  rw [isRouteRootFidelity_iff] at hP
  constructor
  · intro h0
    cases hf : f x y
    · rfl
    · exact absurd h0 (hP.routeStructure_pos hε hf).ne'
  · exact hP.routeStructure_eq_zero

/-- **Lemma 3.5**: with a resource of Schmidt rank `d_E`, the structure function is a sum of
`d_E⁴` separated real products `g(x, y) = Σ_I f_I(x) f'_I(y)`. -/
theorem structureFunction_eq_sum [Fintype Y] (P : ControlledNLQC X Y Q Unit Q Q) :
    ∃ (F : Fin (schmidtRank P.resource ^ 4) → X → ℝ)
      (F' : Fin (schmidtRank P.resource ^ 4) → Y → ℝ),
      ∀ x y, P.routeStructure x y = ∑ I, F I x * F' I y := by
  obtain ⟨U, V, hUV⟩ := NLQC.Math.exists_eq_mul_of_rank_le P.rank_routeStructureMatrix_le
  refine ⟨fun I x => U x I, fun I y => V I y, fun x y => ?_⟩
  have := congrFun (congrFun hUV x) y
  rw [Matrix.mul_apply] at this
  exact this

/-- **`eq:rankbound`**: for an `FR₀` protocol (perfect on the `0`-inputs, error `0.05` on the
`1`-inputs, qubit `Q`), the structure matrix `g|_f` vanishes exactly on the `0`-inputs and
`¼ log₂ rank g ≤ log₂ d_E`. -/
theorem rankBound [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    (∀ x y, P.routeStructure x y = 0 ↔ f x y = false) ∧
      Real.logb 2 P.routeStructureMatrix.rank / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  refine ⟨structureFunction_eq_zero_iff hP (by norm_num), ?_⟩
  rcases Nat.eq_zero_or_pos P.routeStructureMatrix.rank with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast P.one_le_schmidtRank_resource)
  have h := Real.logb_le_logb_of_le (b := 2) one_lt_two (by exact_mod_cast hpos)
    (show (P.routeStructureMatrix.rank : ℝ) ≤ (schmidtRank P.resource : ℝ) ^ 4 by
      exact_mod_cast P.rank_routeStructureMatrix_le)
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-- **`eq:rankboundnegation`**: for an `FR₁` protocol (error `0.05` on the `0`-inputs, perfect on
the `1`-inputs), the structure matrix with the roles of `M` and `M'` exchanged (that of the
role-swapped protocol) vanishes exactly on the `1`-inputs (`g|_{¬f}`) and
`¼ log₂ rank g|_{¬f} ≤ log₂ d_E`. -/
theorem rankBoundNegation [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f (1 / 20) 0) :
    (∀ x y, P.swapRoles.routeStructure x y = 0 ↔ f x y = true) ∧
      Real.logb 2 P.swapRoles.routeStructureMatrix.rank / 4 ≤
        Real.logb 2 (schmidtRank P.resource) := by
  have hS : IsRouteRootFidelity P.swapRoles (fun x y => !f x y) 0 (1 / 20) := by
    rw [isRouteRootFidelity_iff] at hP ⊢
    exact hP.swapRoles
  obtain ⟨h1, h2⟩ := rankBound hS
  exact ⟨fun x y => by simpa using h1 x y, h2⟩

/-- **`eq:gfandnrank`**: `nrank(f) ≤ rank g|_f` for a protocol perfect on the `0`-inputs. -/
theorem nondetRank_le_rank [Fintype Y] [Nonempty Q] {P : ControlledNLQC X Y Q Unit Q Q}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsRouteRootFidelity P f 0 ε₁)
    (hε : ε₁ < 1 - 1 / Fintype.card Q) :
    NLQC.Math.nondetRank f ≤ P.routeStructureMatrix.rank := by
  refine (NLQC.Math.nondetRank_le (M := P.routeStructureMatrix.map ((↑) : ℝ → ℂ)) ?_).trans
    (NLQC.Math.rank_map_ofReal _).le
  intro x y
  simp only [Matrix.map_apply, routeStructureMatrix, Matrix.of_apply, ne_eq,
    Complex.ofReal_eq_zero, structureFunction_eq_zero_iff hP hε, Bool.not_eq_false]

/-- **The nondeterministic-rank bound**: an `FR₀` protocol has `¼ log₂ nrank(f) ≤ log₂ d_E`
(Asadi–Culf–May, consequence of `eq:rankbound` and `eq:gfandnrank`; the paper's
`FR₀ ≥ (QNP^cc(f) - 1)/4` holds as `FR₀ ≥ (QNP^cc(f) - 2)/4`, `FRzero_ge_qnp_sub_two`). -/
theorem nondetRank_bound [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} (hP : IsRouteRootFidelity P f 0 (1 / 20)) :
    Real.logb 2 (NLQC.Math.nondetRank f) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  rcases Nat.eq_zero_or_pos (NLQC.Math.nondetRank f) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero, zero_div]
    exact Real.logb_nonneg one_lt_two (by exact_mod_cast P.one_le_schmidtRank_resource)
  have hle : NLQC.Math.nondetRank f ≤ schmidtRank P.resource ^ 4 :=
    (nondetRank_le_rank hP (by norm_num)).trans P.rank_routeStructureMatrix_le
  have h := Real.logb_le_logb_of_le (b := 2) one_lt_two (by exact_mod_cast hpos)
    (show (NLQC.Math.nondetRank f : ℝ) ≤ (schmidtRank P.resource : ℝ) ^ 4 by exact_mod_cast hle)
  rw [Real.logb_pow] at h
  push_cast at h
  linarith

/-! ### Section 3.2: `f`-BB84 -/

/-- **The `f`-BB84 support lemma** (corrected threshold `ε₁ < 1/2`): for a protocol perfect on
the `0`-inputs, the structure function vanishes exactly on the `0`-inputs. -/
theorem bb84_structure_eq_zero_iff {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsBB84Correct P f 0 ε₁) (hε : ε₁ < 1 / 2) (x : X) (y : Y) :
    P.bb84Structure x y = 0 ↔ f x y = false := by
  constructor
  · intro h0
    cases hf : f x y
    · rfl
    · exact absurd h0 (hP.bb84Structure_pos hε hf).ne'
  · exact hP.bb84Structure_eq_zero

/-- **The `f`-BB84 factorization lemma**: `g(x, y) = Σ_{I < 2 d_E⁴} f_I(x) f'_I(y)`. -/
theorem bb84_structure_eq_sum [Fintype Y] (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    ∃ (F : Fin (2 * schmidtRank P.resource ^ 4) → X → ℝ)
      (F' : Fin (2 * schmidtRank P.resource ^ 4) → Y → ℝ),
      ∀ x y, P.bb84Structure x y = ∑ I, F I x * F' I y := by
  obtain ⟨U, V, hUV⟩ := NLQC.Math.exists_eq_mul_of_rank_le P.rank_bb84StructureMatrix_le
  refine ⟨fun I x => U x I, fun I y => V I y, fun x y => ?_⟩
  have := congrFun (congrFun hUV x) y
  rw [Matrix.mul_apply] at this
  exact this

theorem logb_le_of_le_two_pow_four {n d : ℕ} (hd : 1 ≤ d) (h : n ≤ 2 * d ^ 4) :
    (Real.logb 2 n - 1) / 4 ≤ Real.logb 2 d := by
  have hd' : (0 : ℝ) ≤ Real.logb 2 d :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hd)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.logb_zero]
    linarith
  have hl := Real.logb_le_logb_of_le (b := 2) one_lt_two (by exact_mod_cast hpos)
    (show (n : ℝ) ≤ 2 * (d : ℝ) ^ 4 by exact_mod_cast h)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.logb_mul (by norm_num) (pow_ne_zero 4 hdpos.ne'),
    Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hl
  push_cast at hl
  linarith

/-- **`eq:fBB84bound`**: an `FBB84₀` protocol (perfect on the `0`-inputs, error `ε₁ < 1/2` on
the `1`-inputs) has `g|_f` with zeros exactly at the `0`-inputs and
`¼ (log₂ rank g - 1) ≤ log₂ d_E`. -/
theorem fBB84Bound [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsBB84Correct P f 0 ε₁) (hε : ε₁ < 1 / 2) :
    (∀ x y, P.bb84Structure x y = 0 ↔ f x y = false) ∧
      (Real.logb 2 P.bb84StructureMatrix.rank - 1) / 4 ≤ Real.logb 2 (schmidtRank P.resource) :=
  ⟨bb84_structure_eq_zero_iff hP hε, logb_le_of_le_two_pow_four P.one_le_schmidtRank_resource
    P.rank_bb84StructureMatrix_le⟩

/-- **`eq:fBB84bound` for the negation**: an `FBB84₁` protocol (perfect on the `1`-inputs) gives,
after a Hadamard on Alice's qubit, a structure matrix `g|_{¬f}` with zeros exactly at the
`1`-inputs and `¼ (log₂ rank g - 1) ≤ log₂ d_E`. -/
theorem fBB84BoundNegation [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₀ : ℝ} (hP : IsBB84Correct P f ε₀ 0) (hε : ε₀ < 1 / 2) :
    (∀ x y, P.hadamardPre.bb84Structure x y = 0 ↔ f x y = true) ∧
      (Real.logb 2 P.hadamardPre.bb84StructureMatrix.rank - 1) / 4 ≤
        Real.logb 2 (schmidtRank P.resource) := by
  obtain ⟨h1, h2⟩ := fBB84Bound hP.hadamardPre hε
  exact ⟨fun x y => by simpa using h1 x y, h2⟩

/-- **The nondeterministic-rank form for `f`-BB84**: `¼ (log₂ nrank(f) - 1) ≤ log₂ d_E` (the
paper's `FBB84₀ ≥ (QNP^cc(f) - 2)/4` holds as `(QNP^cc(f) - 3)/4`, `fBB84_ge_qnp_sub_three`). -/
theorem fBB84_nondetRank_bound [Fintype Y] {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε₁ : ℝ} (hP : IsBB84Correct P f 0 ε₁) (hε : ε₁ < 1 / 2) :
    (Real.logb 2 (NLQC.Math.nondetRank f) - 1) / 4 ≤ Real.logb 2 (schmidtRank P.resource) := by
  refine logb_le_of_le_two_pow_four P.one_le_schmidtRank_resource
    (((NLQC.Math.nondetRank_le (M := P.bb84StructureMatrix.map ((↑) : ℝ → ℂ)) ?_).trans
      (NLQC.Math.rank_map_ofReal _).le).trans P.rank_bb84StructureMatrix_le)
  intro x y
  simp only [Matrix.map_apply, bb84StructureMatrix, Matrix.of_apply, ne_eq,
    Complex.ofReal_eq_zero, bb84_structure_eq_zero_iff hP hε, Bool.not_eq_false]

end NLQC.Papers.AsadiCulfMay
