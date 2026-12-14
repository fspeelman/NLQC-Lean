module

public import NLQC.Core.PBT.PortBasedCovariance
public import NLQC.Core.Channels.ChannelAlgebra
public import NLQC.Core.Protocols.ParFamily
public import NLQC.Core.Protocols.Suffix
public import NLQC.Math.WalshMonomial

@[expose] public section

/-!
# Covariant channels: diamond error equals one minus entanglement fidelity
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Math
open scoped ComplexOrder

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The cyclic group `ZMod d` written as `Unit → ZMod d`, the index set of the Weyl operators. -/
abbrev WeylIdx (d : ℕ) := Unit → ZMod d

theorem card_weylIdx (d : ℕ) [NeZero d] : Fintype.card (WeylIdx d) = d := by
  simp [WeylIdx, ZMod.card]

/-- The Weyl operator `W(a, b)` transported to `α` along `e : α ≃ ZMod d`. -/
noncomputable def weylOn {d : ℕ} [NeZero d] (e : α ≃ WeylIdx d) (s : WeylIdx d × WeylIdx d) :
    Matrix α α ℂ :=
  (piWeyl d Unit s.1 s.2).submatrix e e

omit [Fintype α] in
theorem weylOn_zero {d : ℕ} [NeZero d] (e : α ≃ WeylIdx d) : weylOn e (0, 0) = 1 := by
  have h : piWeyl d Unit 0 0 = 1 := by
    ext i j
    simp [piWeyl, Matrix.one_apply]
  rw [weylOn, h, submatrix_one_equiv]

theorem weylOn_mem_unitaryGroup {d : ℕ} [NeZero d] (e : α ≃ WeylIdx d)
    (s : WeylIdx d × WeylIdx d) : weylOn e s ∈ unitaryGroup α ℂ := by
  have hW := (isMonomialUnitary_piWeyl d s.1 s.2).mem_unitaryGroup
  rw [mem_unitaryGroup_iff'] at hW ⊢
  rw [weylOn, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, hW, submatrix_one_equiv]

omit [DecidableEq α] in
theorem weylOn_conj {d : ℕ} [NeZero d] (e : α ≃ WeylIdx d) (s : WeylIdx d × WeylIdx d)
    (X : Matrix α α ℂ) :
    weylOn e s * X * (weylOn e s)ᴴ =
      (piWeyl d Unit s.1 s.2 * X.submatrix e.symm e.symm * (piWeyl d Unit s.1 s.2)ᴴ).submatrix
        e e := by
  have hX : X = (X.submatrix e.symm e.symm).submatrix e e := by
    simp [submatrix_submatrix]
  conv_lhs => rw [hX]
  rw [weylOn, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- **The transported Weyl twirl is depolarizing**: `Σ_s W_s X W_s† = d Tr(X) 𝟙`. -/
theorem sum_weylOn_mul_mul_conjTranspose {d : ℕ} [NeZero d] (e : α ≃ WeylIdx d)
    (X : Matrix α α ℂ) :
    ∑ s, weylOn e s * X * (weylOn e s)ᴴ = ((d : ℂ) * X.trace) • (1 : Matrix α α ℂ) := by
  simp only [weylOn_conj]
  have hsum : ∀ (A : WeylIdx d × WeylIdx d → Matrix (WeylIdx d) (WeylIdx d) ℂ),
      ∑ s, (A s).submatrix e e = (∑ s, A s).submatrix e e := by
    intro A; ext i j; simp [Matrix.sum_apply]
  have htr : (X.submatrix e.symm e.symm).trace = X.trace := by
    simp only [Matrix.trace, diag_apply, submatrix_apply]
    exact e.symm.sum_comp (fun a => X a a)
  rw [hsum, sum_piWeyl_mul_mul_conjTranspose, htr, card_weylIdx]
  ext i j
  simp [Matrix.one_apply]

/-- **Sharp diamond norm of `T - id`**: `‖T - id‖⋄ ≤ 2(1 - 1/d²)` for the completely
depolarizing channel `T(X) = Tr(X) 𝟙/d`. -/
theorem diamondNorm_depStine_sub_le_sharp [Nonempty α] :
    diamondNorm (channelOf (PortBased.depStine α) - adConj (1 : Matrix α α ℂ)) ≤
      2 * (1 - 1 / (Fintype.card α : ℝ) ^ 2) := by
  have hd0 : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have : NeZero (Fintype.card α) := ⟨hd0⟩
  let e : α ≃ WeylIdx (Fintype.card α) := Fintype.equivOfCardEq (by rw [card_weylIdx])
  have hdC : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hcard : Fintype.card (WeylIdx (Fintype.card α) × WeylIdx (Fintype.card α)) =
      Fintype.card α ^ 2 := by
    rw [Fintype.card_prod, card_weylIdx, sq]
  have key : ∀ X : Matrix α α ℂ, ∑ s, ((Fintype.card α : ℂ) ^ 2)⁻¹ •
      (weylOn e s * X * (weylOn e s)ᴴ - X) =
      ((Fintype.card α : ℂ)⁻¹ * X.trace) • (1 : Matrix α α ℂ) - X := by
    intro X
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, sum_weylOn_mul_mul_conjTranspose,
      Finset.sum_const, Finset.card_univ, hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_sub,
      smul_smul, smul_smul]
    push_cast
    rw [show ((Fintype.card α : ℂ) ^ 2)⁻¹ * ((Fintype.card α : ℂ) * X.trace) =
        (Fintype.card α : ℂ)⁻¹ * X.trace by field_simp,
      show ((Fintype.card α : ℂ) ^ 2)⁻¹ * (Fintype.card α : ℂ) ^ 2 = 1 by field_simp, one_smul]
  -- `T - id = Σ_s d⁻² (Ad_{W_s} - id)`
  have hdecomp : channelOf (PortBased.depStine α) - adConj (1 : Matrix α α ℂ) =
      ∑ s, ((Fintype.card α : ℂ) ^ 2)⁻¹ •
        (adConj (weylOn e s) - adConj (1 : Matrix α α ℂ)) := by
    ext1 X
    rw [LinearMap.sub_apply, PortBased.channelOf_depStine, adConj_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, adConj_apply, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one]
    rw [key]
  rw [hdecomp]
  refine (diamondNorm_sum_le _ _).trans ?_
  have hterm : ∀ s, diamondNorm (((Fintype.card α : ℂ) ^ 2)⁻¹ •
      (adConj (weylOn e s) - adConj (1 : Matrix α α ℂ))) ≤
      if s = (0, 0) then 0 else 2 / (Fintype.card α : ℝ) ^ 2 := by
    intro s
    rw [diamondNorm_smul]
    split_ifs with hs
    · subst hs
      rw [weylOn_zero, sub_self, diamondNorm_zero, mul_zero]
    · have h1 : diamondNorm (adConj (weylOn e s)) ≤ 1 :=
        diamondNorm_adConj_le_one (weylOn_mem_unitaryGroup e s).1
      have h2 : diamondNorm (adConj (1 : Matrix α α ℂ)) ≤ 1 :=
        diamondNorm_adConj_le_one (by simp [IsIsometry])
      have h3 : diamondNorm (adConj (weylOn e s) - adConj (1 : Matrix α α ℂ)) ≤ 2 := by
        rw [sub_eq_add_neg]
        refine (diamondNorm_add_le _ _).trans ?_
        rw [diamondNorm_neg]
        linarith
      have hn : ‖((Fintype.card α : ℂ) ^ 2)⁻¹‖ = 1 / (Fintype.card α : ℝ) ^ 2 := by
        rw [norm_inv, norm_pow, Complex.norm_natCast, one_div]
      rw [hn, div_eq_mul_one_div 2, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (Finset.sum_le_sum fun s _ => hterm s).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hdR : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast hd0
  have h1 : 1 ≤ Fintype.card α ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hd0)
  push_cast [h1]
  field_simp

/-- **Covariant channels are depolarizing**: `Φ = p·id + (1 - p)·Tr(·)𝟙/d` with real `p`, and
`F = p + (1 - p)/d²`. -/
theorem exists_depolarizing_of_covariant {ε : Type} [Fintype ε] [Nonempty α]
    (hd : 1 < Fintype.card α) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F)
    (hcov : IsUnitarilyCovariant (channelOf F)) :
    ∃ p : ℝ, (∀ X, channelOf F X =
        (p : ℂ) • X + (((1 - p) / Fintype.card α : ℝ) * trace X) • (1 : Matrix α α ℂ)) ∧
      scoreU (1 : Matrix α α ℂ) (channelOf F) = p + (1 - p) / (Fintype.card α : ℝ) ^ 2 := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hd
  obtain ⟨p, r, hpr⟩ := exists_eq_smul_add_trace_smul_one hcov hab
  have hdc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hTP : p + r * Fintype.card α = 1 := by
    have h := (isChannel_channelOf hF).trace_eq (single a a 1)
    rw [hpr, trace_add, trace_smul, trace_smul, trace_one, trace_single_eq_same, smul_eq_mul,
      smul_eq_mul] at h
    simpa [mul_comm] using h
  have hreal : (starRingEnd ℂ) p = p := by
    have hH := (posSemidef_choiMatrix_channelOf F).isHermitian
    have e := congrFun (congrFun hH (a, a)) (b, b)
    rw [conjTranspose_apply] at e
    change star (choiMatrix (channelOf F) (b, b) (a, a)) = choiMatrix (channelOf F) (a, a) (b, b)
      at e
    simp only [choiMatrix_apply, hpr, Matrix.add_apply, Matrix.smul_apply, single_apply,
      smul_eq_mul, trace_single_eq_of_ne a b (1 : ℂ) hab,
      trace_single_eq_of_ne b a (1 : ℂ) (Ne.symm hab), Matrix.one_apply, hab,
      Ne.symm hab, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, star_mul',
      Complex.star_def, map_inv₀, map_natCast] at e
    exact mul_left_cancel₀ (inv_ne_zero hdc) e
  set p' : ℝ := p.re
  have hp : p = (p' : ℂ) := Complex.ext rfl (by
    have := congrArg Complex.im hreal; simp at this; simp [p']; linarith)
  have hr : r = (((1 - p') / Fintype.card α : ℝ) : ℂ) := by
    push_cast
    rw [← hp, eq_div_iff hdc]
    linear_combination hTP
  refine ⟨p', fun X => by rw [hpr, hp, hr], ?_⟩
  rw [PortBased.scoreU_one_of_eq hpr, hp, hr,
    show ((Fintype.card α : ℂ)) = ((Fintype.card α : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
  have hd' : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Diamond error of a covariant channel** [YRC, Lemma `lemma-wc-equal-ent`, `≤`]:
`½‖Φ - id‖⋄ ≤ 1 - F` with `F = scoreU 𝟙 Φ` the entanglement fidelity, for `d ≥ 2`. -/
theorem diamondError_le_one_sub_scoreU_of_covariant {ε : Type} [Fintype ε] [Nonempty α]
    (hd : 1 < Fintype.card α) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F)
    (hcov : IsUnitarilyCovariant (channelOf F)) :
    diamondError (channelOf F) (adConj (1 : Matrix α α ℂ)) ≤
      1 - scoreU (1 : Matrix α α ℂ) (channelOf F) := by
  obtain ⟨p, hΦ, hsc⟩ := exists_depolarizing_of_covariant hd hF hcov
  set D : ℝ := (Fintype.card α : ℝ) ^ 2
  have hD : 1 < D := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    simp only [D]; nlinarith
  have hle1 : scoreU (1 : Matrix α α ℂ) (channelOf F) ≤ 1 :=
    scoreU_le_one (by simp [IsIsometry]) hF
  have hp1 : 0 ≤ 1 - p := by
    rw [hsc] at hle1
    have e : (1 - p) * (1 - 1 / D) = 1 - (p + (1 - p) / D) := by field_simp; ring
    have hpos : 0 < 1 - 1 / D := by rw [sub_pos, div_lt_one (by linarith)]; exact hD
    nlinarith
  have hdiff : channelOf F - adConj (1 : Matrix α α ℂ) =
      (((1 - p : ℝ)) : ℂ) • (channelOf (PortBased.depStine α) - adConj (1 : Matrix α α ℂ)) := by
    ext X : 1
    rw [LinearMap.sub_apply, hΦ, LinearMap.smul_apply, LinearMap.sub_apply,
      PortBased.channelOf_depStine, adConj_apply]
    simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  unfold diamondError
  rw [hdiff, diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp1, hsc]
  have := diamondNorm_depStine_sub_le_sharp (α := α)
  have e : 1 - (p + (1 - p) / D) = (1 - p) * (1 - 1 / D) := by field_simp; ring
  rw [e]
  nlinarith

/-- **Full diamond error of a covariant channel**: `‖Φ - id‖⋄ ≤ 2(1 - F)`. -/
theorem fullDiamondError_le_two_mul_of_covariant {ε : Type} [Fintype ε] [Nonempty α]
    (hd : 1 < Fintype.card α) {F : Matrix (α × ε) α ℂ} (hF : IsIsometry F)
    (hcov : IsUnitarilyCovariant (channelOf F)) :
    diamondNorm (channelOf F - adConj (1 : Matrix α α ℂ)) ≤
      2 * (1 - scoreU (1 : Matrix α α ℂ) (channelOf F)) := by
  have := diamondError_le_one_sub_scoreU_of_covariant hd hF hcov
  unfold diamondError at this
  linarith

/-- **Sharper linear bound for the pretty good measurement**: `½‖E - id‖⋄ ≤ 1 - F ≤
(d² - 1)/(N + d² - 1)` for `d ≥ 2`, improving the numerator `d²` of
`NLQC.Core.PortBased.diamondError_pgm_le_linear`. -/
theorem diamondError_pgm_le_linear_sharp [Nonempty α] {N : ℕ} (hd : 1 < Fintype.card α)
    (hN : 0 < N) :
    diamondError (PortBased.channel (PortBased.pgm (α := α) (N := N)))
        (adConj (1 : Matrix α α ℂ)) ≤
      ((Fintype.card α : ℝ) ^ 2 - 1) / (N + (Fintype.card α : ℝ) ^ 2 - 1) := by
  have : NeZero N := ⟨hN.ne'⟩
  have h := diamondError_le_one_sub_scoreU_of_covariant hd
    (PortBased.isIsometry_stine PortBased.posSemidef_pgm PortBased.sum_pgm)
    (PortBased.isUnitarilyCovariant_channel_pgm (α := α) (N := N))
  have hF := PortBased.scoreU_pgm_ge (α := α) hN
  have hD : (1 : ℝ) < (Fintype.card α : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
    nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) + (Fintype.card α : ℝ) ^ 2 - 1 := by linarith
  refine h.trans ?_
  have e : ((Fintype.card α : ℝ) ^ 2 - 1) / (N + (Fintype.card α : ℝ) ^ 2 - 1) =
      1 - (N : ℝ) / (N + (Fintype.card α : ℝ) ^ 2 - 1) := by
    field_simp; ring
  rw [e]
  exact sub_le_sub_left hF 1

end NLQC.Core
