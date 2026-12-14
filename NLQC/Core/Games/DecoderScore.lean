module

public import NLQC.Core.Games.MoEGames
public import NLQC.Core.Protocols.StateTests

@[expose] public section

/-!
# Decoder tests and optimized game scores

A shared interface for game values that are optimized over the final decoders (the cloning game
`NLQC.Core.CloningGame` and BB84 monogamy games). A *decoder test* assigns to a decoder `d` and a
pre-decoding state `ρ` the success probability `Re Tr(E_d ρ)` for an effect `0 ≤ E_d ≤ 1`.

* `IsEffect`, `effectScore E ρ = Re Tr(E ρ)`: `effectScore_nonneg`, `effectScore_le_one` for
  density matrices; `abs_effectScore_sub_le_traceDist`: a test changes by at most the trace
  distance `D(ρ, σ) = ‖ρ - σ‖₁ / 2`.
* `IsEffect.exists_channel_dual`: a test after a channel is again a test (Heisenberg picture).
* `IsDecoderTest s`: every decoder `d` is such a test; `channelScore` (decoding channels followed
  by a fixed effect) is one (`isDecoderTest_channelScore`).
* `optScore s ρ = sup_d s_d(ρ)`, over an arbitrary (possibly infinite) decoder type, without
  assuming attainment: `optScore_mem_Icc`, `abs_optScore_sub_le_traceDist` (1-Lipschitz in the
  trace distance) and `sum_optScore_le` (decoders for different targets are chosen
  independently, so a bound for every choice bounds the sum of the optimized scores).
-/

namespace NLQC.Core.DecoderScore

open Matrix NLQC NLQC.Math NLQC.Core.Broadcast
open scoped ComplexOrder MatrixOrder Kronecker

section Effects

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An effect `0 ≤ E ≤ 1`. -/
def IsEffect (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- The success probability `Re Tr(E ρ)` of the test `E` on `ρ`. -/
noncomputable def effectScore (E ρ : Matrix ι ι ℂ) : ℝ :=
  (trace (E * ρ)).re

theorem IsEffect.sub_mul_self {E : Matrix ι ι ℂ} (hE : IsEffect E) : (E - E * E).PosSemidef := by
  set S := msqrt E
  have hS : S * S = E := msqrt_mul_self hE.1
  have hSh : Sᴴ = S := (msqrt_isHermitian E).eq
  have h : E - E * E = Sᴴ * (1 - E) * S := by
    rw [hSh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS, ← hS]
    simp only [Matrix.mul_assoc]
  rw [h]
  exact hE.2.conjTranspose_mul_mul_same S

theorem IsEffect.opNorm_le_one {E : Matrix ι ι ℂ} (hE : IsEffect E) : opNorm E ≤ 1 := by
  refine NLQC.Core.opNorm_le_of_conjTranspose_mul_self_le E zero_le_one ?_
  have h : (1 : ℝ) ^ 2 • (1 : Matrix ι ι ℂ) - Eᴴ * E = (1 - E) + (E - E * E) := by
    rw [hE.1.isHermitian.eq, one_pow, one_smul]
    abel
  rw [h]
  exact hE.2.add hE.sub_mul_self

/-- The reflection `2E - 1` of an effect is a contraction. -/
theorem IsEffect.opNorm_two_mul_sub_one_le {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    opNorm ((2 : ℂ) • E - 1) ≤ 1 := by
  refine NLQC.Core.opNorm_le_of_conjTranspose_mul_self_le _ zero_le_one ?_
  have hEh : Eᴴ = E := hE.1.isHermitian.eq
  have h : (1 : ℝ) ^ 2 • (1 : Matrix ι ι ℂ) - ((2 : ℂ) • E - 1)ᴴ * ((2 : ℂ) • E - 1) =
      (4 : ℂ) • (E - E * E) := by
    rw [conjTranspose_sub, conjTranspose_smul, hEh, conjTranspose_one, one_pow, one_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, star_ofNat]
    module
  rw [h]
  exact hE.sub_mul_self.smul (by norm_num)

theorem abs_re_trace_mul_le (M ρ : Matrix ι ι ℂ) :
    |(trace (M * ρ)).re| ≤ opNorm M * traceNorm ρ := by
  have h := norm_frobInner_le_opNorm_mul_traceNorm ρ Mᴴ
  rw [frobInner_eq_trace, conjTranspose_conjTranspose, opNorm_conjTranspose] at h
  exact (Complex.abs_re_le_norm _).trans h

theorem effectScore_nonneg {E ρ : Matrix ι ι ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ effectScore E ρ := by
  set S := msqrt E
  have hS : S * S = E := msqrt_mul_self hE
  have hSh : Sᴴ = S := (msqrt_isHermitian E).eq
  have h : trace (E * ρ) = trace (Sᴴ * ρ * S) := by
    rw [hSh, ← hS, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hp := (hρ.conjTranspose_mul_mul_same S).trace_nonneg
  rw [effectScore, h]
  exact (Complex.nonneg_iff.mp hp).1

theorem effectScore_le_one {E ρ : Matrix ι ι ℂ} (hE : IsEffect E) (hρ : ρ.PosSemidef)
    (hρ1 : trace ρ = 1) : effectScore E ρ ≤ 1 := by
  have h := effectScore_nonneg hE.2 hρ
  rw [effectScore, Matrix.sub_mul, Matrix.one_mul, trace_sub, hρ1, Complex.sub_re,
    Complex.one_re] at h
  rw [effectScore]
  linarith

/-- **A test changes by at most the trace distance**: for an effect `E` and `Tr ρ = Tr σ`,
`|Re Tr(E ρ) - Re Tr(E σ)| ≤ D(ρ, σ) = ‖ρ - σ‖₁ / 2`. -/
theorem abs_effectScore_sub_le_traceDist {E ρ σ : Matrix ι ι ℂ} (hE : IsEffect E)
    (htr : trace ρ = trace σ) : |effectScore E ρ - effectScore E σ| ≤ traceDist ρ σ := by
  have h0 : trace (ρ - σ) = 0 := by rw [trace_sub, htr, sub_self]
  have ht : trace (((2 : ℂ) • E - 1) * (ρ - σ)) = 2 * (trace (E * ρ) - trace (E * σ)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, h0, sub_zero, Matrix.smul_mul, trace_smul,
      Matrix.mul_sub, trace_sub, smul_eq_mul]
  have he : effectScore E ρ - effectScore E σ =
      (trace (((2 : ℂ) • E - 1) * (ρ - σ))).re / 2 := by
    rw [ht, effectScore, effectScore]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have h1 := abs_re_trace_mul_le ((2 : ℂ) • E - 1) (ρ - σ)
  have h2 := hE.opNorm_two_mul_sub_one_le
  have h3 := traceNorm_nonneg (ρ - σ)
  have h4 : opNorm ((2 : ℂ) • E - 1) * traceNorm (ρ - σ) ≤ traceNorm (ρ - σ) := by nlinarith
  rw [he, abs_div, abs_two, traceDist]
  linarith

/-- An orthogonal projection is an effect. -/
theorem isEffect_of_projection {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    IsEffect P := by
  constructor
  · have h : P = Pᴴ * P := by rw [hP.eq, hPP]
    rw [h]
    exact posSemidef_conjTranspose_mul_self P
  · have h : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP, sub_self, sub_zero]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq κ] in
theorem trace_mul_ptraceB (E : Matrix κ κ ℂ) (Y : Matrix (κ × ι) (κ × ι) ℂ) :
    trace (E * ptraceB κ ι Y) = trace ((E ⊗ₖ (1 : Matrix ι ι ℂ)) * Y) := by
  classical
  simp only [trace, diag, Matrix.mul_apply, ptraceB_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- **Heisenberg picture**: a test `E` after a channel `Φ` is the test `Φ†(E)`, again an effect. -/
theorem IsEffect.exists_channel_dual {E : Matrix κ κ ℂ} (hE : IsEffect E)
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : IsChannel Φ) :
    ∃ E' : Matrix ι ι ℂ, IsEffect E' ∧ ∀ X, trace (E * Φ X) = trace (E' * X) := by
  obtain ⟨n, F, hF, rfl⟩ := hΦ
  refine ⟨Fᴴ * (E ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * F, ⟨?_, ?_⟩, fun X => ?_⟩
  · exact (hE.1.kronecker PosSemidef.one).conjTranspose_mul_mul_same F
  · have h : 1 - Fᴴ * (E ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * F =
        Fᴴ * ((1 - E) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * F := by
      have hk : (1 - E) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
          1 - E ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext ⟨a, i⟩ ⟨b, j⟩
        simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
        split_ifs <;> simp_all
      rw [hk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hF.conjTranspose_mul_self]
    rw [h]
    exact (hE.2.kronecker PosSemidef.one).conjTranspose_mul_mul_same F
  · rw [channelOf_apply, trace_mul_ptraceB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]

end Effects

section Tests

variable {ι κ D Z : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **A family of decoder tests**: decoder `d` succeeds on the pre-decoding state `ρ` with
probability `s d ρ = Re Tr(E_d ρ)` for an effect `E_d`. -/
def IsDecoderTest (s : D → Matrix ι ι ℂ → ℝ) : Prop :=
  ∀ d, ∃ E : Matrix ι ι ℂ, IsEffect E ∧ ∀ ρ, s d ρ = effectScore E ρ

/-- The success of the test `E` after the decoding channel `Φ`. -/
noncomputable def channelScore (E : Matrix κ κ ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (ρ : Matrix ι ι ℂ) : ℝ :=
  effectScore E (Φ ρ)

/-- Decoding channels followed by a fixed effect form a decoder test. -/
theorem isDecoderTest_channelScore {E : Matrix κ κ ℂ} (hE : IsEffect E)
    {Φ : D → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hΦ : ∀ d, IsChannel (Φ d)) :
    IsDecoderTest fun d => channelScore E (Φ d) := fun d => by
  obtain ⟨E', hE', h⟩ := hE.exists_channel_dual (hΦ d)
  exact ⟨E', hE', fun ρ => by simp only [channelScore, effectScore, h]⟩

/-- **The optimized score** `sup_d s_d(ρ)` over all decoders (`0` if there are none). -/
noncomputable def optScore (s : D → Matrix ι ι ℂ → ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  ⨆ d, s d ρ

theorem IsDecoderTest.le_traceNorm {s : D → Matrix ι ι ℂ → ℝ} (hs : IsDecoderTest s) (d : D)
    (ρ : Matrix ι ι ℂ) : s d ρ ≤ traceNorm ρ := by
  obtain ⟨E, hE, h⟩ := hs d
  rw [h, effectScore]
  have h1 := abs_re_trace_mul_le E ρ
  have h2 := hE.opNorm_le_one
  have h3 := traceNorm_nonneg ρ
  have : opNorm E * traceNorm ρ ≤ traceNorm ρ := by nlinarith
  exact (le_abs_self _).trans (h1.trans this)

theorem IsDecoderTest.bddAbove {s : D → Matrix ι ι ℂ → ℝ} (hs : IsDecoderTest s)
    (ρ : Matrix ι ι ℂ) : BddAbove (Set.range fun d => s d ρ) :=
  ⟨traceNorm ρ, by rintro _ ⟨d, rfl⟩; exact hs.le_traceNorm d ρ⟩

theorem IsDecoderTest.le_optScore {s : D → Matrix ι ι ℂ → ℝ} (hs : IsDecoderTest s) (d : D)
    (ρ : Matrix ι ι ℂ) : s d ρ ≤ optScore s ρ :=
  le_ciSup (hs.bddAbove ρ) d

omit [Fintype ι] [DecidableEq ι] in
theorem optScore_le {s : D → Matrix ι ι ℂ → ℝ} {ρ : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ d, s d ρ ≤ c) : optScore s ρ ≤ c :=
  Real.iSup_le h hc

theorem IsDecoderTest.optScore_mem_Icc {s : D → Matrix ι ι ℂ → ℝ} (hs : IsDecoderTest s)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    optScore s ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Real.iSup_nonneg fun d => ?_, optScore_le zero_le_one fun d => ?_⟩
  · obtain ⟨E, hE, h⟩ := hs d
    rw [h]
    exact effectScore_nonneg hE.1 hρ
  · obtain ⟨E, hE, h⟩ := hs d
    rw [h]
    exact effectScore_le_one hE hρ hρ1

/-- **Optimized scores are 1-Lipschitz in the trace distance**: for `Tr ρ = Tr σ`,
`|sup_d s_d(ρ) - sup_d s_d(σ)| ≤ D(ρ, σ)`. -/
theorem IsDecoderTest.abs_optScore_sub_le_traceDist {s : D → Matrix ι ι ℂ → ℝ}
    (hs : IsDecoderTest s) {ρ σ : Matrix ι ι ℂ} (htr : trace ρ = trace σ) :
    |optScore s ρ - optScore s σ| ≤ traceDist ρ σ := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp only [optScore, Real.iSup_of_isEmpty, sub_self, abs_zero]
    exact traceDist_nonneg ρ σ
  have key : ∀ {ρ σ : Matrix ι ι ℂ}, trace ρ = trace σ →
      optScore s ρ ≤ optScore s σ + traceDist ρ σ := fun {ρ σ} htr => by
    refine ciSup_le fun d => ?_
    obtain ⟨E, hE, h⟩ := hs d
    have h1 := abs_effectScore_sub_le_traceDist hE htr
    have h2 := hs.le_optScore d σ
    rw [h] at h2 ⊢
    linarith [le_abs_self (effectScore E ρ - effectScore E σ)]
  rw [abs_le]
  constructor
  · have := key htr.symm
    rw [traceDist_comm] at this
    linarith
  · linarith [key htr]

omit [Fintype ι] [DecidableEq ι] in
/-- **Independent decoders**: if for every choice `g z` of a decoder for each target `z` the
total success is at most `c ≥ 0`, then so is the sum of the optimized scores. -/
theorem sum_optScore_le [Fintype Z] {s : Z → D → Matrix ι ι ℂ → ℝ} {ρ : Matrix ι ι ℂ} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ g : Z → D, ∑ z, s z (g z) ρ ≤ c) : ∑ z, optScore (s z) ρ ≤ c := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp only [optScore, Real.iSup_of_isEmpty, Finset.sum_const_zero]
    exact hc
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact hc
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hN : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hδ : 0 < ε / Fintype.card Z := div_pos hε hN
  have hg : ∀ z, ∃ d, optScore (s z) ρ - ε / Fintype.card Z < s z d ρ := fun z =>
    exists_lt_of_lt_ciSup (sub_lt_self _ hδ)
  choose g hg using hg
  have hlt : ∑ z, (optScore (s z) ρ - ε / Fintype.card Z) < ∑ z, s z (g z) ρ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hg z
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hN.ne'] at hlt
  linarith [h g]

end Tests

end NLQC.Core.DecoderScore
