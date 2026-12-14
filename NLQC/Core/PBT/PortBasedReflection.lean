module

public import NLQC.Core.PBT.PortBasedGeneral
public import NLQC.Core.Channels.CovariantChannelDiamond
public import NLQC.Math.SupportReflection

@[expose] public section

/-!
# Port-based teleportation from a single reflection
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math ClassicalCommunication
open scoped Kronecker ComplexOrder MatrixOrder

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}

/-! ### General PBT depends only on the effects of Alice's instrument -/

section Effects

variable {κ ω : Type} [Fintype κ] [Fintype ω]

/-- The effects `Eᵢ = ∑ₖ Kᵢₖ† Kᵢₖ` of an instrument. -/
noncomputable def instrEffect (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) (i : Fin N) :
    Matrix (Alice α N) (Alice α N) ℂ :=
  ∑ k, (I.operator i k)ᴴ * I.operator i k

theorem posSemidef_instrEffect (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) (i : Fin N) :
    (instrEffect I i).PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

theorem sum_instrEffect (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) :
    ∑ i, instrEffect I i = 1 :=
  I.normalized

/-- One outcome and one choice of Bob's discarded ports, in coordinates. -/
theorem sum_genKraus_mul_mul_apply (ψ : (Fin N → α) × (Fin N → α) → ℂ)
    (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) (i : Fin N) (w : Rest α N i)
    (X : Matrix α α ℂ) (x x' : α) :
    ∑ k, ∑ o, (genKraus ψ I i w k o * X * (genKraus ψ I i w k o)ᴴ) x x' =
      ∑ c', ∑ a', ∑ c, ∑ a, X c c' * ψ (a, join i x w) * star (ψ (a', join i x' w)) *
        instrEffect I i (c', a') (c, a) := by
  simp only [instrEffect, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, genKraus, of_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun o _ => ?_
  ring

/-- **General port-based teleportation depends only on the effects** of Alice's instrument:
her output and Kraus label are discarded. -/
theorem genChannel_eq_of_effects (ψ : (Fin N → α) × (Fin N → α) → ℂ) {κ' ω' : Type}
    [Fintype κ'] [Fintype ω'] (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ)
    (I' : FiniteKrausInstrument (Alice α N) ω' (Fin N) κ')
    (h : ∀ i, instrEffect I i = instrEffect I' i) : genChannel ψ I = genChannel ψ I' := by
  ext X x x'
  rw [genChannel_eq_sum_genKraus, genChannel_eq_sum_genKraus]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [sum_genKraus_mul_mul_apply, sum_genKraus_mul_mul_apply, h i]

/-- **With the EPR resource, general PBT is the EPR POVM channel** of the instrument's
effects. -/
theorem genChannel_maxEntangled_eq_channel (I : FiniteKrausInstrument (Alice α N) ω (Fin N) κ) :
    genChannel (maxEntangled (Fin N → α)) I = channel (instrEffect I) := by
  rw [genChannel_eq_of_effects _ I
    (povmInstrument (instrEffect I) (posSemidef_instrEffect I) (sum_instrEffect I)),
    genChannel_maxEntangled_povmInstrument]
  intro i
  show instrEffect I i = ∑ _u : Unit, (msqrt (instrEffect I i))ᴴ * msqrt (instrEffect I i)
  rw [Fintype.sum_unique, (msqrt_psd (σ := instrEffect I i)).isHermitian.eq,
    msqrt_mul_self (posSemidef_instrEffect I i)]

end Effects

/-! ### The Bell frame and the two moments ([AN, Claim 2.1]) -/

/-- Flag labels: a port `i` and the contents `w` of Alice's other port halves. -/
abbrev PortFlag (α : Type) (N : ℕ) : Type := Σ i : Fin N, Rest α N i

/-- **The Bell frame**: column `(i, w)` is `|Φ⁺⟩_{AA'ᵢ} ⊗ |w⟩` (normalized). -/
noncomputable def bellFrame (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) :
    Matrix (Alice α N) (PortFlag α N) ℂ :=
  of fun p x => (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) * portVec x.1 x.2 p

/-- **The sum of the Bell projections** `S = ∑ᵢ |Φ⁺⟩⟨Φ⁺|_{AA'ᵢ}` ([AN, Section 2]). -/
noncomputable def bellSum (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) :
    Matrix (Alice α N) (Alice α N) ℂ :=
  ∑ i, portProj i

theorem bellFrame_mul_conjTranspose [Nonempty α] :
    bellFrame α N * (bellFrame α N)ᴴ = bellSum α N := by
  have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hc : (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) * star (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) =
      ((Fintype.card α : ℂ))⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hd.le]
    push_cast; rfl
  ext p q
  simp only [bellFrame, bellSum, portProj, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← hc]
  ring

theorem bellSum_isHermitian : (bellSum α N).IsHermitian := by
  unfold bellSum IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (portProj_isHermitian i).eq

theorem posSemidef_bellSum : (bellSum α N).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_portProj i

theorem portProj_eq_card_smul_signal [Nonempty α] (i : Fin N) :
    portProj (α := α) i = ((Fintype.card α : ℂ) ^ N / Fintype.card α) • signal i := by
  have hr := card_rest_eq (α := α) i
  have hr0 : (Fintype.card (Rest α N i) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [signal_eq_smul_portProj, smul_smul,
    show ((Fintype.card α : ℂ) ^ N / Fintype.card α) = (Fintype.card (Rest α N i) : ℂ) by
      rw [show (Fintype.card (Rest α N i) : ℂ) = ((Fintype.card (Rest α N i) : ℝ) : ℂ) by
        push_cast; rfl, hr]
      push_cast; rfl,
    mul_inv_cancel₀ hr0, one_smul]

theorem bellSum_eq_smul_sum_signal [Nonempty α] :
    bellSum α N =
      ((Fintype.card α : ℂ) ^ N / Fintype.card α) • ∑ i, signal (α := α) (N := N) i := by
  rw [bellSum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => portProj_eq_card_smul_signal i

/-- **First moment** ([AN, Claim 2.1]): `Tr S = N d^N/d`, i.e. `⟨Ψ|S|Ψ⟩ = N/d²` for the
maximally entangled input (`|A A'| = d^{N+1}`). -/
theorem re_trace_bellSum [Nonempty α] :
    (trace (bellSum α N)).re = N * ((Fintype.card α : ℝ) ^ N / Fintype.card α) := by
  rw [bellSum_eq_smul_sum_signal, trace_smul, trace_sum_signal, smul_eq_mul]
  have : ((Fintype.card α : ℂ) ^ N / Fintype.card α) * (N : ℂ) =
      (((N * ((Fintype.card α : ℝ) ^ N / Fintype.card α)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **Second moment** ([AN, Claim 2.1]): `Tr S² = N d^N/d + N(N-1) d^N/d³`, i.e.
`⟨Ψ|S²|Ψ⟩ = N/d² + N(N-1)/d⁴`. -/
theorem re_trace_bellSum_sq [Nonempty α] :
    (trace (bellSum α N * bellSum α N)).re =
      N * ((Fintype.card α : ℝ) ^ N / Fintype.card α) +
        N * (N - 1) * ((Fintype.card α : ℝ) ^ N / (Fintype.card α : ℝ) ^ 3) := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdN : (Fintype.card α : ℝ) ^ N ≠ 0 := pow_ne_zero _ hd
  set r : ℝ := (Fintype.card α : ℝ) ^ N / Fintype.card α
  have hr : ((Fintype.card α : ℂ) ^ N / Fintype.card α) = (r : ℂ) := by push_cast [r]; rfl
  rw [bellSum_eq_smul_sum_signal, hr, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_trace_sum_signal_sq]
  simp only [r]
  field_simp

omit [DecidableEq α] in
theorem card_alice :
    (Fintype.card (Alice α N) : ℝ) = Fintype.card α * (Fintype.card α : ℝ) ^ N := by
  simp [Alice, Fintype.card_prod]

/-- **Normalized second central moment** ([AN, Claim 2.1], maximally entangled input):
`‖(d²/N) S - 1‖₂² = d^{N+1} (d² - 1)/N`. -/
theorem re_trace_bellSum_variance [Nonempty α] (hN : 0 < N) :
    (trace (((((Fintype.card α : ℝ) ^ 2 / N : ℝ) : ℂ) • bellSum α N - 1)ᴴ *
        ((((Fintype.card α : ℝ) ^ 2 / N : ℝ) : ℂ) • bellSum α N - 1))).re =
      Fintype.card (Alice α N) * (((Fintype.card α : ℝ) ^ 2 - 1) / N) := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set c : ℝ := (Fintype.card α : ℝ) ^ 2 / N
  have hH : ((c : ℂ) • bellSum α N - 1)ᴴ = (c : ℂ) • bellSum α N - 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, bellSum_isHermitian.eq, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have e : ((c : ℂ) • bellSum α N - 1) * ((c : ℂ) • bellSum α N - 1) =
      ((c * c : ℝ) : ℂ) • (bellSum α N * bellSum α N) - ((2 * c : ℝ) : ℂ) • bellSum α N + 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    push_cast
    module
  rw [hH, e, trace_add, trace_sub, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    re_trace_bellSum, re_trace_bellSum_sq, Complex.natCast_re, card_alice]
  simp only [c]
  field_simp
  ring

/-! ### The reflection protocol ([AN, Section 2, Lemma 3]) -/

/-- The flag weight `μ = N/d²` ([AN, Claim 2.3, Lemma 3]). -/
noncomputable def reflectionWeight (α : Type) [Fintype α] (N : ℕ) : ℝ :=
  N / (Fintype.card α : ℝ) ^ 2

omit [DecidableEq α] in
theorem reflectionWeight_pos [Nonempty α] (hN : 0 < N) : 0 < reflectionWeight α N := by
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold reflectionWeight
  positivity

theorem portProj_mulVec_portVec [Nonempty α] (i : Fin N) (w : Rest α N i) :
    portProj i *ᵥ portVec i w = portVec i w := by
  rw [portProj, smul_mulVec, sum_mulVec]
  simp only [vecMulVec_mulVec, portVec_inner, op_smul_eq_smul]
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
  simp [smul_smul]

/-- `Π_{lab x} eₓ = eₓ` for the Bell frame: each column lies in its port projection. -/
theorem flaggedLabelDiag_mul_bellFrame_mul_portProj [Nonempty α] (i : Fin N) :
    flaggedLabelDiag (Sigma.fst : PortFlag α N → Fin N) i * (bellFrame α N)ᴴ * portProj i =
      flaggedLabelDiag Sigma.fst i * (bellFrame α N)ᴴ := by
  rw [flaggedLabelDiag, Matrix.mul_assoc]
  ext ⟨k, w⟩ q
  rw [diagonal_mul, diagonal_mul]
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, one_mul, Matrix.mul_apply, conjTranspose_apply, bellFrame, of_apply,
      star_mul']
    have h := congrFun (portProj_mulVec_portVec (α := α) k w) q
    rw [mulVec, dotProduct] at h
    have h2 : ∑ p, star (portVec k w p) * portProj k p q = star (portVec k w q) := by
      rw [← h, star_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [star_mul', ← conjTranspose_apply, (portProj_isHermitian k).eq, mul_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h2]
  · simp [hk]

theorem re_trace_bellFrame_mul_conjTranspose [Nonempty α] :
    (trace (bellFrame α N * (bellFrame α N)ᴴ)).re =
      reflectionWeight α N * Fintype.card (Alice α N) := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [bellFrame_mul_conjTranspose, re_trace_bellSum, card_alice, reflectionWeight]
  field_simp

/-- **The completed flagged instrument** ([AN, Figure 2, protocol `𝓣_f`]): Alice embeds her
input and port halves in the flagged space, applies the support reflection
`R_f = 2Π_{supp S_f} - 1` of `S_f = ∑ᵢ |β⟩⟨β|_{AA'ᵢ}` (`β = Φ⁺ ⊕ √μ f`, `μ = N/d²`), and reads
the flag; outcome `i` if port `i` is flagged, `0` if no flag is read. Her output (the flagged
space) is discarded. -/
noncomputable def reflectionInstrument (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) [NeZero N] :
    FiniteKrausInstrument (Alice α N) (Alice α N ⊕ PortFlag α N) (Fin N) Unit where
  operator i _ := flaggedReadout (Alice α N) Sigma.fst 0 i *
    flaggedIsometry (bellFrame α N) (reflectionWeight α N)
  normalized := by
    simp only [Fintype.sum_unique]
    exact sum_conjTranspose_flaggedReadout_mul _ _ _ _

/-- The POVM of the flagged-reflection measurement. -/
noncomputable def reflectionEffect (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) [NeZero N]
    (i : Fin N) : Matrix (Alice α N) (Alice α N) ℂ :=
  flaggedEffect (bellFrame α N) (reflectionWeight α N) Sigma.fst 0 i

/-- **The reflection PBT channel** `𝓣_f`: general PBT with the EPR resource `Φ⁺^{⊗N}` and the
completed flagged instrument. -/
noncomputable def reflectionChannel (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) [NeZero N] :
    Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ :=
  genChannel (maxEntangled (Fin N → α)) (reflectionInstrument α N)

variable [NeZero N]

theorem instrEffect_reflectionInstrument :
    instrEffect (reflectionInstrument α N) = reflectionEffect α N := by
  funext i
  simp only [instrEffect, reflectionInstrument, reflectionEffect, Fintype.sum_unique,
    flaggedEffect_eq_conjTranspose_mul_self]

theorem posSemidef_reflectionEffect (i : Fin N) : (reflectionEffect α N i).PosSemidef :=
  posSemidef_flaggedEffect _ _ _ _ i

theorem sum_reflectionEffect : ∑ i, reflectionEffect α N i = 1 :=
  sum_flaggedEffect _ _ _ _

theorem reflectionChannel_eq_channel : reflectionChannel α N = channel (reflectionEffect α N) := by
  rw [reflectionChannel, genChannel_maxEntangled_eq_channel, instrEffect_reflectionInstrument]

theorem isChannel_reflectionChannel [Nonempty α] : IsChannel (reflectionChannel α N) :=
  isChannel_genChannel (isUnitVector_maxEntangled (G := Fin N → α)) _

/-! ### Covariance -/

/-- `Ū^{⊗(N-1)}` on Alice's other port halves, block diagonal in the flag label. -/
noncomputable def flagConj (U : Matrix α α ℂ) : Matrix (PortFlag α N) (PortFlag α N) ℂ :=
  blockDiagonal' fun i => restPow (U.map star) i

omit [NeZero N] in
theorem flagConj_mem_unitaryGroup {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    flagConj (N := N) U ∈ unitaryGroup (PortFlag α N) ℂ := by
  have h : ∀ i : Fin N, (restPow (U.map star) i)ᴴ * restPow (U.map star) i = 1 := fun i => by
    have := mem_unitaryGroup_iff'.mp
      (kroneckerPi_mem_unitaryGroup fun (_ : {m // m ≠ i}) => map_star_mem_unitaryGroup hU)
    rwa [star_eq_conjTranspose] at this
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, flagConj, blockDiagonal'_conjTranspose,
    ← blockDiagonal'_mul]
  simp only [h]
  exact blockDiagonal'_one

omit [NeZero N] in
/-- `U ⊗ Ū^{⊗N}` moves the Bell frame by `Ū^{⊗(N-1)}` on the other ports. -/
theorem aliceConj_mul_bellFrame {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    aliceConj U * bellFrame α N = bellFrame α N * flagConj U := by
  ext p ⟨i, w⟩
  have hL : (aliceConj (N := N) U * bellFrame α N) p ⟨i, w⟩ =
      (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) * (aliceConj U *ᵥ portVec i w) p := by
    simp only [Matrix.mul_apply, bellFrame, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hL, aliceConj_mulVec_portVec hU, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun w' _ => by
      rw [flagConj, blockDiagonal'_apply_ne _ _ _ hk, mul_zero]) (by simp)]
  simp only [flagConj, blockDiagonal'_apply_eq, bellFrame, of_apply, portVec, join_eq_iff,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  by_cases h : p.2 i = p.1
  · rw [Finset.sum_eq_single (rest i p.2) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [h, restPow, rest]
  · simp [h]

omit [NeZero N] in
theorem commute_flagConj_flaggedLabelDiag (U : Matrix α α ℂ) (i : Fin N) :
    Commute (flagConj U) (flaggedLabelDiag (Sigma.fst : PortFlag α N → Fin N) i) := by
  unfold Commute SemiconjBy flaggedLabelDiag
  ext ⟨k, a⟩ ⟨k', b⟩
  rw [mul_diagonal, diagonal_mul]
  by_cases hk : k = k'
  · subst hk; ring
  · rw [flagConj, blockDiagonal'_apply_ne _ _ _ hk]; ring

/-- **The reflection POVM is covariant**: every effect commutes with `U ⊗ Ū^{⊗N}`. -/
theorem commute_aliceConj_reflectionEffect {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    (i : Fin N) : Commute (aliceConj U) (reflectionEffect α N i) :=
  commute_flaggedEffect _ _ _ _ (aliceConj_mem_unitaryGroup hU) (flagConj_mem_unitaryGroup hU)
    (aliceConj_mul_bellFrame hU) (commute_flagConj_flaggedLabelDiag U) i

/-- **The reflection PBT channel is unitarily covariant** ([AN, proof of Lemma 3]). -/
theorem isUnitarilyCovariant_reflectionChannel :
    IsUnitarilyCovariant (reflectionChannel α N) := by
  rw [reflectionChannel_eq_channel]
  exact fun U hU X => channel_covariant hU
    (fun i => (Commute.cfc_real (commute_aliceConj_reflectionEffect hU i).symm _).symm) X

/-! ### Fidelity and diamond error -/

/-- **Signal discrimination**: `∑ᵢ Re Tr(Eᵢ Πᵢ) ≥ d^{N+1}(1 - (d² - 1)/N)` for the port
projections `Πᵢ = |Φ⁺⟩⟨Φ⁺|_{AA'ᵢ}`. -/
theorem sum_re_trace_reflectionEffect_mul_portProj_ge [Nonempty α] (hN : 0 < N) :
    Fintype.card (Alice α N) * (1 - ((Fintype.card α : ℝ) ^ 2 - 1) / N) ≤
      ∑ i, (trace (reflectionEffect α N i * portProj i)).re := by
  have h := flagged_sum_re_trace_effect_ge (bellFrame α N) (reflectionWeight α N) Sigma.fst 0
    (reflectionWeight_pos hN) portProj portProj_isHermitian portProj_mul_self
    flaggedLabelDiag_mul_bellFrame_mul_portProj re_trace_bellFrame_mul_conjTranspose
  have hinv : (reflectionWeight α N)⁻¹ = (Fintype.card α : ℝ) ^ 2 / N := by
    rw [reflectionWeight, inv_div]
  rw [bellFrame_mul_conjTranspose, hinv, re_trace_bellSum_variance hN] at h
  unfold reflectionEffect
  linarith

omit [NeZero N] in
theorem signal_eq_smul_portProj' [Nonempty α] (i : Fin N) :
    signal (α := α) i = ((Fintype.card α : ℂ) / (Fintype.card α : ℂ) ^ N) • portProj i := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [portProj_eq_card_smul_signal, smul_smul]
  field_simp
  simp

/-- **[AN, proof of Lemma 3], entanglement fidelity**: `F ≥ 1 - (d² - 1)/N`. -/
theorem scoreU_reflectionChannel_ge [Nonempty α] (hN : 0 < N) :
    1 - ((Fintype.card α : ℝ) ^ 2 - 1) / N ≤ scoreU (1 : Matrix α α ℂ) (reflectionChannel α N) := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [reflectionChannel_eq_channel, scoreU_channel posSemidef_reflectionEffect]
  have hs : ∀ i, (trace (reflectionEffect α N i * signal i)).re =
      ((Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N) *
        (trace (reflectionEffect α N i * portProj i)).re := fun i => by
    rw [signal_eq_smul_portProj', Matrix.mul_smul, trace_smul, smul_eq_mul,
      show ((Fintype.card α : ℂ) / (Fintype.card α : ℂ) ^ N) =
        (((Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  simp only [hs, ← Finset.mul_sum]
  have h := sum_re_trace_reflectionEffect_mul_portProj_ge (α := α) hN
  rw [card_alice] at h
  have hc : 0 ≤ ((Fintype.card α : ℝ) ^ 2)⁻¹ * ((Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N) :=
    by positivity
  have key := mul_le_mul_of_nonneg_left h hc
  have e : ((Fintype.card α : ℝ) ^ 2)⁻¹ * ((Fintype.card α : ℝ) / (Fintype.card α : ℝ) ^ N) *
      ((Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ N *
        (1 - ((Fintype.card α : ℝ) ^ 2 - 1) / N)) = 1 - ((Fintype.card α : ℝ) ^ 2 - 1) / N := by
    field_simp
  rw [e] at key
  linarith

/-- **[AN, Lemma 3], normalized**: `½‖𝓣_f - id‖⋄ ≤ (d² - 1)/N` for every `N ≥ 1` and `d ≥ 2`,
on arbitrary finite references. -/
theorem diamondError_reflectionChannel_le [Nonempty α] (hd : 1 < Fintype.card α) (hN : 0 < N) :
    diamondError (reflectionChannel α N) (adConj (1 : Matrix α α ℂ)) ≤
      ((Fintype.card α : ℝ) ^ 2 - 1) / N := by
  have h := diamondError_le_one_sub_scoreU_of_covariant hd
    (isIsometry_stine posSemidef_reflectionEffect (sum_reflectionEffect (α := α) (N := N)))
    (by
      rw [← channel, ← reflectionChannel_eq_channel]
      exact isUnitarilyCovariant_reflectionChannel)
  rw [← channel, ← reflectionChannel_eq_channel] at h
  have := scoreU_reflectionChannel_ge (α := α) hN
  linarith

/-- **[AN, Lemma 3]**: `‖𝓣_f - id‖⋄ ≤ 2(d² - 1)/N`. -/
theorem diamondNorm_reflectionChannel_sub_le [Nonempty α] (hd : 1 < Fintype.card α)
    (hN : 0 < N) :
    diamondNorm (reflectionChannel α N - adConj (1 : Matrix α α ℂ)) ≤
      2 * ((Fintype.card α : ℝ) ^ 2 - 1) / N := by
  have h := diamondError_reflectionChannel_le hd hN
  unfold diamondError at h
  rw [mul_div_assoc]
  linarith

omit [DecidableEq α] [NeZero N] in
/-- **Comparison with the EPR EPR/PGM bound** (an inequality of the two upper bounds, not a
port-count claim): `(d² - 1)/(N + d² - 1) ≤ (d² - 1)/N`. -/
theorem pgm_bound_le_reflection_bound [Nonempty α] (hN : 0 < N) :
    ((Fintype.card α : ℝ) ^ 2 - 1) / (N + (Fintype.card α : ℝ) ^ 2 - 1) ≤
      ((Fintype.card α : ℝ) ^ 2 - 1) / N := by
  have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
    nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact div_le_div_of_nonneg_left (by linarith) hNr (by linarith)

/-- Both channels at once: the PGM channel's bound is at most the reflection channel's
proved bound `(d² - 1)/N`. -/
theorem diamondError_pgm_le_reflection_bound [Nonempty α] (hd : 1 < Fintype.card α)
    (hN : 0 < N) :
    diamondError (channel (pgm (α := α) (N := N))) (adConj (1 : Matrix α α ℂ)) ≤
        ((Fintype.card α : ℝ) ^ 2 - 1) / N ∧
      diamondError (reflectionChannel α N) (adConj (1 : Matrix α α ℂ)) ≤
        ((Fintype.card α : ℝ) ^ 2 - 1) / N :=
  ⟨(diamondError_pgm_le_linear_sharp hd hN).trans (pgm_bound_le_reflection_bound hN),
    diamondError_reflectionChannel_le hd hN⟩

/-! ### Arbitrary inputs ([AN, Claim 2.1] as printed) -/

section ArbitraryInput

omit [Fintype α] [NeZero N] in
theorem sum_kronecker_one {ι : Type} (s : Finset ι) (M : ι → Matrix α α ℂ) :
    (∑ t ∈ s, M t) ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ) =
      ∑ t ∈ s, M t ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ) := by
  ext p q
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [NeZero N] in
theorem aliceConj_mul_kronecker_one_mul {W : Matrix α α ℂ} (hW : W ∈ unitaryGroup α ℂ)
    (M : Matrix α α ℂ) :
    aliceConj (N := N) W * (M ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ)) * (aliceConj W)ᴴ =
      (W * M * Wᴴ) ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ) := by
  have hV := kroneckerPi_mem_unitaryGroup fun (_ : Fin N) => map_star_mem_unitaryGroup hW
  have hVV : kroneckerPi (fun (_ : Fin N) => W.map star) *
      (kroneckerPi fun (_ : Fin N) => W.map star)ᴴ = 1 := by
    have := mem_unitaryGroup_iff.mp hV; rwa [star_eq_conjTranspose] at this
  rw [aliceConj, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, hVV]

omit [NeZero N] in
/-- **Twirl**: if `X` commutes with every `U ⊗ Ū^{⊗N}`, then
`Tr(X (M ⊗ 𝟙)) = Tr M · Tr X / d` for every `M` on the input. -/
theorem trace_mul_kronecker_one_of_commute [Nonempty α] {X : Matrix (Alice α N) (Alice α N) ℂ}
    (hX : ∀ U ∈ unitaryGroup α ℂ, Commute (aliceConj U) X) (M : Matrix α α ℂ) :
    trace (X * (M ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ))) =
      trace M * trace X / Fintype.card α := by
  set d := Fintype.card α
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : α ≃ WeylIdx d := Fintype.equivOfCardEq (by rw [card_weylIdx])
  have hinv : ∀ s, trace (X * ((weylOn e s * M * (weylOn e s)ᴴ) ⊗ₖ
      (1 : Matrix (Fin N → α) (Fin N → α) ℂ))) =
      trace (X * (M ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ))) := by
    intro s
    have hW := weylOn_mem_unitaryGroup e s
    have hA := aliceConj_mem_unitaryGroup (N := N) hW
    have hAA : (aliceConj (N := N) (weylOn e s))ᴴ * aliceConj (weylOn e s) = 1 := by
      have := mem_unitaryGroup_iff'.mp hA; rwa [star_eq_conjTranspose] at this
    have hXA : (aliceConj (N := N) (weylOn e s))ᴴ * X * aliceConj (weylOn e s) = X := by
      rw [Matrix.mul_assoc, ← (hX _ hW).eq, ← Matrix.mul_assoc, hAA, Matrix.one_mul]
    rw [← aliceConj_mul_kronecker_one_mul hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hXA]
  have hsum : ∑ s : WeylIdx d × WeylIdx d, trace (X * ((weylOn e s * M * (weylOn e s)ᴴ) ⊗ₖ
      (1 : Matrix (Fin N → α) (Fin N → α) ℂ))) =
      (d : ℂ) * trace M * trace X := by
    rw [← trace_sum, ← Matrix.mul_sum, ← sum_kronecker_one, sum_weylOn_mul_mul_conjTranspose,
      smul_kronecker, one_kronecker_one, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  simp only [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_weylIdx,
    nsmul_eq_mul] at hsum
  push_cast at hsum
  have h0 : (d : ℂ) * ((d : ℂ) * trace (X * (M ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ))) -
      trace M * trace X) = 0 := by linear_combination hsum
  rw [eq_div_iff hd]
  linear_combination (mul_eq_zero.mp h0).resolve_left hd

omit [NeZero N] in
theorem commute_aliceConj_bellSum [Nonempty α] {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    Commute (aliceConj U) (bellSum α N) := by
  rw [bellSum_eq_smul_sum_signal]
  exact (Commute.sum_right _ _ _ fun i _ => commute_aliceConj_signal hU i).smul_right _

/-- **The input state** `Ψ = ψ_{CR} ⊗ Φ⁺^{⊗N}_{A'B'}` ([AN, Eq. (1)]), with the input `ψ` entangled
with an arbitrary reference `R = r`, written as the matrix from Alice's registers `C A'` to the
reference and Bob's port halves `R B'`. -/
noncomputable def inputPortState {r : Type} (ψ : Matrix α r ℂ) :
    Matrix (Alice α N) (r × (Fin N → α)) ℂ :=
  of fun p q => ψ p.1 q.1 *
    (if p.2 = q.2 then (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) else 0)

omit [NeZero N] in
theorem inputPortState_mul_conjTranspose [Nonempty α] {r : Type} [Fintype r]
    (ψ : Matrix α r ℂ) :
    inputPortState (N := N) ψ * (inputPortState ψ)ᴴ =
      (((Fintype.card α : ℂ) ^ N)⁻¹) • ((ψ * ψᴴ) ⊗ₖ (1 : Matrix (Fin N → α) (Fin N → α) ℂ)) := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ N := by
    have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  have hs : (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) *
      star (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ) = ((Fintype.card α : ℂ) ^ N)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le]
    push_cast; rfl
  ext p q
  simp only [inputPortState, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.smul_apply,
    kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  set c : ℂ := (((√((Fintype.card α : ℝ) ^ N))⁻¹ : ℝ) : ℂ)
  have hb : ∀ x, ∑ b : Fin N → α, ψ p.1 x * (if p.2 = b then c else 0) *
      star (ψ q.1 x * (if q.2 = b then c else 0)) =
      if p.2 = q.2 then ((Fintype.card α : ℂ) ^ N)⁻¹ * (ψ p.1 x * star (ψ q.1 x)) else 0 := by
    intro x
    rw [Finset.sum_eq_single p.2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    by_cases h : p.2 = q.2
    · simp only [h, ↓reduceIte, star_mul', ← hs]
      ring
    · simp [h, Ne.symm h]
  simp only [hb]
  by_cases h : p.2 = q.2
  · simp only [h, ↓reduceIte, mul_one, ← Finset.mul_sum]
  · simp [h]

omit [NeZero N] in
/-- `⟨Ψ|X|Ψ⟩ = Tr(ψψ†) Tr X / d^{N+1}` for every covariant `X`. -/
theorem trace_inputPortState_of_commute [Nonempty α] {r : Type} [Fintype r]
    (ψ : Matrix α r ℂ) {X : Matrix (Alice α N) (Alice α N) ℂ}
    (hX : ∀ U ∈ unitaryGroup α ℂ, Commute (aliceConj U) X) :
    trace ((inputPortState (N := N) ψ)ᴴ * X * inputPortState ψ) =
      trace (ψ * ψᴴ) * trace X / (Fintype.card α * (Fintype.card α : ℂ) ^ N) := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [trace_mul_comm, ← Matrix.mul_assoc, inputPortState_mul_conjTranspose, Matrix.smul_mul,
    trace_smul, trace_mul_comm, trace_mul_kronecker_one_of_commute hX, smul_eq_mul]
  field_simp

omit [NeZero N] in
/-- **[AN, Claim 2.1], first moment, for every input `ψ`** (with any reference):
`⟨Ψ|S|Ψ⟩ = N/d²`. -/
theorem trace_inputPortState_bellSum [Nonempty α] {r : Type} [Fintype r] (ψ : Matrix α r ℂ)
    (hψ : trace (ψ * ψᴴ) = 1) :
    (trace ((inputPortState (N := N) ψ)ᴴ * bellSum α N * inputPortState ψ)).re =
      N / (Fintype.card α : ℝ) ^ 2 := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [trace_inputPortState_of_commute ψ fun U hU => commute_aliceConj_bellSum hU, hψ, one_mul]
  have ht : trace (bellSum α N) = ((N * ((Fintype.card α : ℝ) ^ N / Fintype.card α) : ℝ) : ℂ) := by
    rw [bellSum_eq_smul_sum_signal, trace_smul, trace_sum_signal, smul_eq_mul]; push_cast; ring
  rw [ht, show (Fintype.card α * (Fintype.card α : ℂ) ^ N) =
    (((Fintype.card α * (Fintype.card α : ℝ) ^ N) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_div, Complex.ofReal_re]
  field_simp

omit [NeZero N] in
/-- **[AN, Claim 2.1], second moment, for every input `ψ`**:
`⟨Ψ|S²|Ψ⟩ = N/d² + N(N-1)/d⁴`. -/
theorem trace_inputPortState_bellSum_sq [Nonempty α] {r : Type} [Fintype r] (ψ : Matrix α r ℂ)
    (hψ : trace (ψ * ψᴴ) = 1) :
    (trace ((inputPortState (N := N) ψ)ᴴ * (bellSum α N * bellSum α N) *
        inputPortState ψ)).re =
      N / (Fintype.card α : ℝ) ^ 2 + N * (N - 1) / (Fintype.card α : ℝ) ^ 4 := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [trace_inputPortState_of_commute ψ fun U hU =>
    (commute_aliceConj_bellSum hU).mul_right (commute_aliceConj_bellSum hU), hψ, one_mul,
    show (Fintype.card α * (Fintype.card α : ℂ) ^ N) =
      (((Fintype.card α * (Fintype.card α : ℝ) ^ N) : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, re_trace_bellSum_sq]
  field_simp

omit [NeZero N] in
/-- **[AN, Claim 2.1], Eq. (`variance`), for every input `ψ`**:
`‖((d²/N) S - 1) Ψ‖² = (d² - 1)/N`. -/
theorem re_trace_inputPortState_variance [Nonempty α] (hN : 0 < N) {r : Type} [Fintype r]
    (ψ : Matrix α r ℂ) (hψ : trace (ψ * ψᴴ) = 1) :
    (trace ((((((Fintype.card α : ℝ) ^ 2 / N : ℝ) : ℂ) • bellSum α N - 1) *
        inputPortState (N := N) ψ)ᴴ *
        (((((Fintype.card α : ℝ) ^ 2 / N : ℝ) : ℂ) • bellSum α N - 1) *
        inputPortState ψ))).re =
      ((Fintype.card α : ℝ) ^ 2 - 1) / N := by
  have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set Y : Matrix (Alice α N) (Alice α N) ℂ :=
    (((((Fintype.card α : ℝ) ^ 2 / N : ℝ) : ℂ) • bellSum α N - 1))
  have hY : ∀ U ∈ unitaryGroup α ℂ, Commute (aliceConj U) (Yᴴ * Y) := fun U hU => by
    have h1 : Commute (aliceConj U) Y :=
      ((commute_aliceConj_bellSum hU).smul_right _).sub_right (Commute.one_right _)
    have h2 : Commute (aliceConj U) Yᴴ := by
      rw [show Yᴴ = Y by
        simp only [Y, conjTranspose_sub, conjTranspose_smul, bellSum_isHermitian.eq,
          conjTranspose_one, Complex.star_def, Complex.conj_ofReal]]
      exact h1
    exact h2.mul_right h1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ,
    ← Matrix.mul_assoc, trace_inputPortState_of_commute ψ hY, hψ, one_mul,
    show (Fintype.card α * (Fintype.card α : ℂ) ^ N) =
      (((Fintype.card α * (Fintype.card α : ℝ) ^ N) : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, re_trace_bellSum_variance hN, card_alice]
  field_simp

omit [NeZero N] in
/-- **[AN, Eq. (`ideal`)]**: `Ω = (d/√N) L Ψ` is a unit vector orthogonal to `Ψ`. Here
`Ω = K Ψ` with `K = flaggedTarget` and `Ψ` embedded by `J`. -/
theorem flaggedTarget_inputPortState [Nonempty α] (hN : 0 < N) {r : Type} [Fintype r]
    (ψ : Matrix α r ℂ) (hψ : trace (ψ * ψᴴ) = 1) :
    (trace ((flaggedTarget (bellFrame α N) (reflectionWeight α N) * inputPortState ψ)ᴴ *
        (flaggedTarget (bellFrame α N) (reflectionWeight α N) * inputPortState ψ))).re = 1 ∧
      (flaggedEmbed (Alice α N) (PortFlag α N) * inputPortState (N := N) ψ)ᴴ *
        (flaggedTarget (bellFrame α N) (reflectionWeight α N) * inputPortState (N := N) ψ) =
        (0 : Matrix (r × (Fin N → α)) (r × (Fin N → α)) ℂ) := by
  constructor
  · have hd : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (flaggedTarget _ _)ᴴ,
      conjTranspose_flaggedTarget_mul_self _ _ (reflectionWeight_pos hN),
      bellFrame_mul_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, ← Matrix.mul_assoc, trace_inputPortState_bellSum ψ hψ,
      reflectionWeight, inv_div]
    field_simp
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (flaggedEmbed _ _)ᴴ,
      conjTranspose_flaggedEmbed_mul_flaggedTarget, Matrix.zero_mul, Matrix.mul_zero]

omit [NeZero N] in
/-- **[AN, Eq. (`idealcoherent`)], for every input `ψ` and reference**:
`‖R_f Ψ - Ω‖² ≤ (d² - 1)/N`, with `R_f Ψ = (R_f J) Ψ` (`flaggedIsometry`) and `Ω = K Ψ`. -/
theorem re_trace_reflection_coherent_error_le [Nonempty α] (hN : 0 < N) {r : Type} [Fintype r]
    (ψ : Matrix α r ℂ) (hψ : trace (ψ * ψᴴ) = 1) :
    (trace (((flaggedIsometry (bellFrame α N) (reflectionWeight α N) -
        flaggedTarget (bellFrame α N) (reflectionWeight α N)) * inputPortState ψ)ᴴ *
        ((flaggedIsometry (bellFrame α N) (reflectionWeight α N) -
        flaggedTarget (bellFrame α N) (reflectionWeight α N)) * inputPortState ψ))).re ≤
      ((Fintype.card α : ℝ) ^ 2 - 1) / N := by
  have h := re_trace_flagged_error_le (bellFrame α N) (reflectionWeight α N)
    (reflectionWeight_pos hN) (inputPortState (N := N) ψ)
  have hinv : (reflectionWeight α N)⁻¹ = (Fintype.card α : ℝ) ^ 2 / N := by
    rw [reflectionWeight, inv_div]
  rw [bellFrame_mul_conjTranspose, hinv, re_trace_inputPortState_variance hN ψ hψ] at h
  exact h

end ArbitraryInput

/-! ### The reflection measurement in closed form, and the pretty good measurement -/

section ClosedForm

omit [NeZero N] in
/-- The columns labelled `i` of the Bell frame span `|Φ⁺⟩_{AA'ᵢ} ⊗ (A'∖A'ᵢ)`. -/
theorem bellFrame_mul_flaggedLabelDiag_mul_conjTranspose [Nonempty α] (i : Fin N) :
    bellFrame α N * flaggedLabelDiag (Sigma.fst : PortFlag α N → Fin N) i *
      (bellFrame α N)ᴴ = portProj i := by
  have hd : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hc : (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) * star (((√(Fintype.card α : ℝ))⁻¹ : ℝ) : ℂ) =
      ((Fintype.card α : ℂ))⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hd.le]
    push_cast; rfl
  ext p q
  rw [Matrix.mul_apply]
  simp only [flaggedLabelDiag, mul_diagonal, bellFrame, portProj, conjTranspose_apply,
    of_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    star_mul', Fintype.sum_sigma, Finset.mul_sum]
  rw [Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun w _ => by simp [hk])
    (by simp)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← hc]
  simp only [↓reduceIte, mul_one]
  ring

/-- **The reflection measurement is a regularized square-root measurement**: with
`μ = N/d²` and `S = ∑ᵢ |Φ⁺⟩⟨Φ⁺|_{AA'ᵢ}`,
`Eᵢ = 4μ (S + μ)⁻¹ Πᵢ (S + μ)⁻¹ + [i = 0] (2 (S + μ)⁻¹ S - 1)²`,
in contrast to the pretty good measurement `S^{-1/2} Πᵢ S^{-1/2}` (up to normalization). -/
theorem reflectionEffect_eq [Nonempty α] (hN : 0 < N) (i : Fin N) :
    reflectionEffect α N i =
      ((4 * reflectionWeight α N : ℝ) : ℂ) •
          ((bellSum α N + ((reflectionWeight α N : ℝ) : ℂ) • 1)⁻¹ * portProj i *
            (bellSum α N + ((reflectionWeight α N : ℝ) : ℂ) • 1)⁻¹) +
        if i = 0 then
          ((2 : ℂ) • ((bellSum α N + ((reflectionWeight α N : ℝ) : ℂ) • 1)⁻¹ * bellSum α N) - 1)ᴴ *
            ((2 : ℂ) • ((bellSum α N + ((reflectionWeight α N : ℝ) : ℂ) • 1)⁻¹ * bellSum α N) - 1)
        else 0 := by
  have hμ := reflectionWeight_pos (α := α) hN
  rw [reflectionEffect, flaggedEffect_eq _ _ _ _ hμ,
    mul_inv_conjTranspose_mul_add_smul _ _ hμ, inv_conjTranspose_mul_add_smul_mul _ _ hμ,
    bellFrame_mul_conjTranspose]
  congr 2
  · rw [← bellFrame_mul_flaggedLabelDiag_mul_conjTranspose i]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, bellFrame_mul_conjTranspose]

omit [NeZero N] in
/-- `S` is not `μ` times a projection for `d ≥ 2`: `S² ≠ μ S` (compare the two moments). -/
theorem bellSum_mul_self_ne [Nonempty α] (hd : 1 < Fintype.card α) (hN : 0 < N) :
    bellSum α N * bellSum α N ≠ ((reflectionWeight α N : ℝ) : ℂ) • bellSum α N := by
  intro h
  have h1 := congrArg (fun X => (trace X).re) h
  simp only [trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
  rw [re_trace_bellSum_sq, re_trace_bellSum, reflectionWeight] at h1
  have hd2 : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdN : (0 : ℝ) < (Fintype.card α : ℝ) ^ N := by positivity
  have hd0 : (Fintype.card α : ℝ) ≠ 0 := by positivity
  field_simp at h1
  have : (N : ℝ) * (Fintype.card α : ℝ) ^ N * ((Fintype.card α : ℝ) ^ 2 - 1) = 0 := by
    nlinarith [h1]
  have hpos : 0 < (N : ℝ) * (Fintype.card α : ℝ) ^ N * ((Fintype.card α : ℝ) ^ 2 - 1) := by
    have : (0 : ℝ) < (Fintype.card α : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  linarith

omit [NeZero N] in
/-- **The reflection measurement differs from the pretty good measurement** (`d ≥ 2`): the total
flag effect `∑ᵢ 4μ (S + μ)⁻¹ Πᵢ (S + μ)⁻¹ = 4μ S (S + μ)⁻²` of the reflection protocol is not the
total `∑ᵢ Y^{-1/2} ηᵢ Y^{-1/2} = Π_Y` of the pretty good measurement on the port signals. -/
theorem reflection_flagMass_ne_pgm [Nonempty α] (hd : 1 < Fintype.card α) (hN : 0 < N) :
    ∑ i, ((4 * reflectionWeight α N : ℝ) : ℂ) •
        ((bellSum α N + ((reflectionWeight α N : ℝ) : ℂ) • 1)⁻¹ * portProj i *
          (bellSum α N + ((reflectionWeight α N : ℝ) : ℂ) • 1)⁻¹) ≠
      ∑ i, pinvSqrt (∑ j, signal (α := α) (N := N) j) * signal i *
        pinvSqrt (∑ j, signal (α := α) (N := N) j) := by
  intro hEq
  set μ := reflectionWeight α N
  have hμ : 0 < μ := reflectionWeight_pos hN
  set S := bellSum α N
  set Y := ∑ j, signal (α := α) (N := N) j
  have hY : Y.PosSemidef := posSemidef_sum _ fun j _ => posSemidef_signal j
  have hR : ∑ i, pinvSqrt Y * signal i * pinvSqrt Y = supp Y := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, pinvSqrt_mul_mul_pinvSqrt hY]
  have hL : ∑ i, ((4 * μ : ℝ) : ℂ) • ((S + ((μ : ℝ) : ℂ) • 1)⁻¹ * portProj i *
      (S + ((μ : ℝ) : ℂ) • 1)⁻¹) =
      ((4 * μ : ℝ) : ℂ) • ((S + ((μ : ℝ) : ℂ) • 1)⁻¹ * S * (S + ((μ : ℝ) : ℂ) • 1)⁻¹) := by
    rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rfl
  rw [hL, hR] at hEq
  -- `S = r Y` with `r = d^N/d`
  have hr0 : ((Fintype.card α : ℂ) ^ N / Fintype.card α) ≠ 0 := by
    have : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact div_ne_zero (pow_ne_zero _ this) this
  have hSY : S = ((Fintype.card α : ℂ) ^ N / Fintype.card α) • Y := bellSum_eq_smul_sum_signal
  have hkey : ((4 * μ : ℝ) : ℂ) • ((S + ((μ : ℝ) : ℂ) • 1)⁻¹ * S * (S + ((μ : ℝ) : ℂ) • 1)⁻¹) *
      S = S := by
    rw [hEq, hSY, Matrix.mul_smul, supp_mul_self hY]
  have hu : IsUnit (S + ((μ : ℝ) : ℂ) • 1).det := by
    have h := posDef_conjTranspose_mul_add_smul (bellFrame α N)ᴴ μ hμ
    rw [conjTranspose_conjTranspose, bellFrame_mul_conjTranspose] at h
    exact (isUnit_iff_isUnit_det _).mp h.isUnit
  exact bellSum_mul_self_ne hd hN
    (mul_self_eq_smul_of_flagMass μ bellSum_isHermitian hu hkey)

end ClosedForm

end NLQC.Core.PortBased
