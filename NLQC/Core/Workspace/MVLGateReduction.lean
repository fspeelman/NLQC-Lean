module

public import NLQC.Core.Workspace.MVLGateTranscript
public import NLQC.Core.Workspace.MVLSMPProtocol
public import NLQC.Core.Games.LossBB84Game
public import NLQC.Core.Protocols.KroneckerSum

@[expose] public section

/-!
# From lossy `f`-BB84 gate strategies to entanglement-assisted SMP protocols
-/

namespace NLQC.Core.MVLGate

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core.DecoderScore
  NLQC.Core.BB84Game NLQC.Core.LossBB84
open scoped Kronecker ComplexOrder

variable {q : ℕ}

/-! ### The loss weight `s = sin²(π/8)` -/

/-- **The loss weight** `s = 1 - β = sin²(π/8)`; in `Z = E + 2sL` a joint loss costs `2s`. -/
noncomputable def lossWeight : ℝ := 1 - beta

theorem lossWeight_eq_sin_sq : lossWeight = Real.sin (Real.pi / 8) ^ 2 := by
  rw [lossWeight, beta_eq_cos_sq, Real.sin_sq]

theorem one_sub_two_mul_lossWeight : 1 - 2 * lossWeight = (Real.sqrt 2)⁻¹ := by
  have := two_mul_beta_sub_one
  rw [lossWeight]
  linarith

theorem lossWeight_pos : 0 < lossWeight := by
  have := beta_lt_one
  rw [lossWeight]
  linarith

theorem two_mul_lossWeight_le_one : 2 * lossWeight ≤ 1 := by
  have := one_sub_two_mul_lossWeight
  have : 0 < (Real.sqrt 2)⁻¹ := inv_sqrt_two_pos
  linarith

/-! ### Pure states and quadratic forms -/

section Quadratic

variable {ι : Type} [Fintype ι]

theorem effectScore_pureState (M : Matrix ι ι ℂ) (u : ι → ℂ) :
    effectScore M (pureState u) = (star u ⬝ᵥ (M *ᵥ u)).re := by
  rw [effectScore]
  congr 1
  simp only [pureState, trace, diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem effectScore_conjTranspose_mul_self_pureState {κ : Type} [Fintype κ]
    (A : Matrix κ ι ℂ) (u : ι → ℂ) :
    effectScore (Aᴴ * A) (pureState u) = (star (A *ᵥ u) ⬝ᵥ (A *ᵥ u)).re := by
  rw [effectScore_pureState, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

theorem star_dotProduct_self_eq (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem re_star_dotProduct_self_nonneg (v : ι → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]
  positivity

theorem eq_zero_of_re_star_dotProduct_self_eq_zero {v : ι → ℂ} (h : (star v ⬝ᵥ v).re = 0) :
    v = 0 := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re] at h
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i
    (Finset.mem_univ i)
  simpa using h'

theorem effectScore_smul_right (E ρ : Matrix ι ι ℂ) (c : ℝ) :
    effectScore E ((c : ℂ) • ρ) = c * effectScore E ρ := by
  simp [effectScore, Matrix.mul_smul, trace_smul]

theorem effectScore_zero_right (E : Matrix ι ι ℂ) : effectScore E 0 = 0 := by
  simp [effectScore]

end Quadratic

/-! ### Scores on one state -/

section Score

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **The score `Z = E + 2sL`** of decoders on a normalized state: `E = 1 - C - L` is the
probability of neither joint success nor joint loss (wrong answers and mismatches). -/
noncomputable def zVal (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  1 - lossCorrect θ P Q σ - lossBoth P Q σ + 2 * lossWeight * lossBoth P Q σ

/-- The decoder that always declares a loss. -/
noncomputable def abstainPOVM (A : Type) [Fintype A] [DecidableEq A] : FinitePOVM A Answer where
  effect o := if o = none then 1 else 0
  positive o := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  normalized := by
    rw [Fintype.sum_option]
    simp

instance : Nonempty (FinitePOVM A Answer) := ⟨abstainPOVM A⟩

variable {σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ}

theorem lossCorrect_abstainPOVM (θ : Bool) :
    lossCorrect θ (abstainPOVM A) (abstainPOVM B) σ = 0 := by
  simp [lossCorrect, correctOp, abstainPOVM, effectScore]

theorem lossBoth_abstainPOVM (hσ1 : trace σ = 1) :
    lossBoth (abstainPOVM A) (abstainPOVM B) σ = 1 := by
  simp [lossBoth, bothOp, abstainPOVM, effectScore, hσ1]

theorem zVal_nonneg (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) : 0 ≤ zVal θ P Q σ := by
  have h1 := lossCorrect_le_one_sub_both θ P Q hσ hσ1
  have h2 := lossBoth_nonneg P Q hσ
  have h3 := lossWeight_pos
  unfold zVal
  nlinarith

theorem zVal_abstainPOVM (θ : Bool) (hσ1 : trace σ = 1) :
    zVal θ (abstainPOVM A) (abstainPOVM B) σ = 2 * lossWeight := by
  rw [zVal, lossCorrect_abstainPOVM, lossBoth_abstainPOVM hσ1]
  ring

theorem zVal_eq (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer) :
    zVal θ P Q σ = 1 - lossCorrect θ P Q σ - (Real.sqrt 2)⁻¹ * lossBoth P Q σ := by
  rw [zVal, ← one_sub_two_mul_lossWeight]
  ring

/-- **The lossy MoE bound in `Z`-form**: `Z⁰ + Z¹ ≥ 2s` for every normalized state and all
decoders chosen separately in the two bases (Theorem 4 with `C = 1 - E - L`). -/
theorem two_mul_lossWeight_le_zVal_add (P₀ : FinitePOVM A Answer) (Q₀ : FinitePOVM B Answer)
    (P₁ : FinitePOVM A Answer) (Q₁ : FinitePOVM B Answer) (hσ : σ.PosSemidef)
    (hσ1 : trace σ = 1) : 2 * lossWeight ≤ zVal false P₀ Q₀ σ + zVal true P₁ Q₁ σ := by
  have h := lossScore_mean_le_beta P₀ Q₀ P₁ Q₁ hσ hσ1
  rw [lossScore, lossScore] at h
  rw [zVal_eq, zVal_eq, lossWeight]
  linarith

/-- **The optimized score** `Z_opt^θ(σ) = inf Z^θ` over all product decoders. -/
noncomputable def zOpt (θ : Bool) (σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  ⨅ PQ : FinitePOVM A Answer × FinitePOVM B Answer, zVal θ PQ.1 PQ.2 σ

theorem zOpt_le (θ : Bool) (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) : zOpt θ σ ≤ zVal θ P Q σ :=
  ciInf_le ⟨0, by
    rintro _ ⟨PQ, rfl⟩
    exact zVal_nonneg θ PQ.1 PQ.2 hσ hσ1⟩ (P, Q)

theorem zOpt_nonneg (θ : Bool) (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) : 0 ≤ zOpt θ σ :=
  le_ciInf fun PQ => zVal_nonneg θ PQ.1 PQ.2 hσ hσ1

theorem zOpt_le_two_mul_lossWeight (θ : Bool) (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) :
    zOpt θ σ ≤ 2 * lossWeight :=
  (zOpt_le θ _ _ hσ hσ1).trans_eq (zVal_abstainPOVM θ hσ1)

/-- **The MoE bound for the optimized scores**: `2s ≤ Z⁰_opt + Z¹_opt`. -/
theorem two_mul_lossWeight_le_zOpt_add (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) :
    2 * lossWeight ≤ zOpt false σ + zOpt true σ := by
  have h1 : ∀ PQ₀ : FinitePOVM A Answer × FinitePOVM B Answer,
      2 * lossWeight - zVal false PQ₀.1 PQ₀.2 σ ≤ zOpt true σ := fun PQ₀ =>
    le_ciInf fun PQ₁ => by
      have := two_mul_lossWeight_le_zVal_add PQ₀.1 PQ₀.2 PQ₁.1 PQ₁.2 hσ hσ1
      linarith
  have h2 : 2 * lossWeight - zOpt true σ ≤ zOpt false σ :=
    le_ciInf fun PQ₀ => by
      have := h1 PQ₀
      linarith
  linarith

/-- **The referee's bias**: output `1` with probability `1/2 + (Z⁰_opt - Z¹_opt)/(4s)`. -/
noncomputable def refereeBias (σ : Matrix ((A × B) × Fin 2) ((A × B) × Fin 2) ℂ) : ℝ :=
  1 / 2 + (zOpt false σ - zOpt true σ) / (4 * lossWeight)

theorem refereeBias_nonneg (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) : 0 ≤ refereeBias σ := by
  have h0 := zOpt_nonneg false hσ hσ1
  have h1 := zOpt_le_two_mul_lossWeight true hσ hσ1
  have hs := lossWeight_pos
  rw [refereeBias]
  have : -(1 / 2) ≤ (zOpt false σ - zOpt true σ) / (4 * lossWeight) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem refereeBias_le_one (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) : refereeBias σ ≤ 1 := by
  have h0 := zOpt_le_two_mul_lossWeight false hσ hσ1
  have h1 := zOpt_nonneg true hσ hσ1
  have hs := lossWeight_pos
  rw [refereeBias]
  have : (zOpt false σ - zOpt true σ) / (4 * lossWeight) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Basis `0`**: the referee outputs `1` with probability at most `Z⁰/(2s)` for any decoders. -/
theorem refereeBias_le_zVal_false (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) :
    refereeBias σ ≤ zVal false P Q σ / (2 * lossWeight) := by
  have hm := two_mul_lossWeight_le_zOpt_add hσ hσ1
  have hz := zOpt_le false P Q hσ hσ1
  have hs := lossWeight_pos
  have key : refereeBias σ = zOpt false σ / (2 * lossWeight) -
      (zOpt false σ + zOpt true σ - 2 * lossWeight) / (4 * lossWeight) := by
    rw [refereeBias]
    field_simp
    ring
  have h1 : 0 ≤ (zOpt false σ + zOpt true σ - 2 * lossWeight) / (4 * lossWeight) :=
    div_nonneg (by linarith) (by positivity)
  have h2 : zOpt false σ / (2 * lossWeight) ≤ zVal false P Q σ / (2 * lossWeight) :=
    div_le_div_of_nonneg_right hz (by positivity)
  linarith

/-- **Basis `1`**: the referee outputs `0` with probability at most `Z¹/(2s)` for any decoders. -/
theorem one_sub_refereeBias_le_zVal_true (P : FinitePOVM A Answer) (Q : FinitePOVM B Answer)
    (hσ : σ.PosSemidef) (hσ1 : trace σ = 1) :
    1 - refereeBias σ ≤ zVal true P Q σ / (2 * lossWeight) := by
  have hm := two_mul_lossWeight_le_zOpt_add hσ hσ1
  have hz := zOpt_le true P Q hσ hσ1
  have hs := lossWeight_pos
  have key : 1 - refereeBias σ = zOpt true σ / (2 * lossWeight) -
      (zOpt false σ + zOpt true σ - 2 * lossWeight) / (4 * lossWeight) := by
    rw [refereeBias]
    field_simp
    ring
  have h1 : 0 ≤ (zOpt false σ + zOpt true σ - 2 * lossWeight) / (4 * lossWeight) :=
    div_nonneg (by linarith) (by positivity)
  have h2 : zOpt true σ / (2 * lossWeight) ≤ zVal true P Q σ / (2 * lossWeight) :=
    div_le_div_of_nonneg_right hz (by positivity)
  linarith

end Score

/-! ### Message measurements -/

section Messages

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The message measurement** of a program: run it and output the encoded transcript,
`E_a = Σ_{t : enc t = a} K_t† K_t`. -/
noncomputable def msgPOVM (σ : Semantics q ι) (p : Program q) {N : ℕ}
    (enc : List (Step q) → Fin N) : FinitePOVM ι (Fin N) where
  effect a := ∑ t ∈ p.paths with enc t = a, (σ.kraus t)ᴴ * σ.kraus t
  positive a := posSemidef_sum _ fun t _ => posSemidef_conjTranspose_mul_self _
  normalized := by
    rw [Finset.sum_fiberwise]
    exact σ.sum_kraus_paths p

/-- A POVM on `ι` acting on `ι × κ` (the second factor untouched). -/
noncomputable def kronOnePOVM {O : Type} [Fintype O] (P : FinitePOVM ι O) (κ : Type) [Fintype κ]
    [DecidableEq κ] : FinitePOVM (ι × κ) O where
  effect o := P.effect o ⊗ₖ (1 : Matrix κ κ ℂ)
  positive o := (P.positive o).kronecker PosSemidef.one
  normalized := by
    rw [← NLQC.Core.sum_kronecker, P.normalized, one_kronecker_one]

end Messages

/-- **Summing over two fibrations**: transcripts grouped by their messages. -/
theorem sum_fiber_fiber {α β : Type} {N N' : ℕ} (s : Finset α) (s' : Finset β)
    (encA : α → Fin N) (encB : β → Fin N') (g : α → β → ℝ) :
    ∑ a, ∑ b, (∑ t ∈ s with encA t = a, ∑ t' ∈ s' with encB t' = b, g t t') =
      ∑ t ∈ s, ∑ t' ∈ s', g t t' := by
  rw [← Finset.sum_fiberwise s encA]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_fiberwise s' encB (g t)

/-- **Decoding inside the fibres**: a referee function of the decoded messages evaluates at the
transcripts themselves. -/
theorem sum_fiber_fiber_mul {α β : Type} {N N' : ℕ} (s : Finset α) (s' : Finset β)
    (encA : α → Fin N) (encB : β → Fin N') (decA : Fin N → α) (decB : Fin N' → β)
    (hA : ∀ t ∈ s, decA (encA t) = t) (hB : ∀ t ∈ s', decB (encB t) = t) (g h : α → β → ℝ) :
    ∑ a, ∑ b, (∑ t ∈ s with encA t = a, ∑ t' ∈ s' with encB t' = b, g t t') *
        h (decA a) (decB b) =
      ∑ t ∈ s, ∑ t' ∈ s', g t t' * h t t' := by
  rw [← sum_fiber_fiber s s' encA encB]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  rw [Finset.mem_filter] at ht ht'
  rw [← ht.2, ← ht'.2, hA t ht.1, hB t' ht'.1]

/-! ### Gate strategies for lossy `f`-BB84 -/

/-- **A lossy `f`-BB84 strategy with adaptive gate/measurement first rounds** (purified picture;
the initial state is supplied separately). -/
structure Strategy (X Y : Type) (q : ℕ) where
  /-- Alice's first-round register (input wire, her share of the resource, ancillas). -/
  RegA : Type
  [regAFintype : Fintype RegA]
  [regADecEq : DecidableEq RegA]
  /-- Bob's first-round register. -/
  RegB : Type
  [regBFintype : Fintype RegB]
  [regBDecEq : DecidableEq RegB]
  /-- Alice's system after the exchange (`M = M₀ M₁`). -/
  MemA : Type
  [memAFintype : Fintype MemA]
  [memADecEq : DecidableEq MemA]
  /-- Bob's system after the exchange (`M' = M₀' M₁'`). -/
  MemB : Type
  [memBFintype : Fintype MemB]
  [memBDecEq : DecidableEq MemB]
  /-- The interpretation of Alice's gates and measurements. -/
  semA : Semantics q RegA
  /-- The interpretation of Bob's gates and measurements. -/
  semB : Semantics q RegB
  /-- Alice's first-round program on input `x`. -/
  progA : X → Program q
  /-- Bob's first-round program on input `y`. -/
  progB : Y → Program q
  /-- The simultaneous exchange (a fixed isometry; it may depend on both transcripts). -/
  exchange : List (Step q) → List (Step q) → Matrix (MemA × MemB) (RegA × RegB) ℂ
  exchange_isometry : ∀ tA tB, (exchange tA tB)ᴴ * exchange tA tB = 1
  /-- Alice's second-round answer measurement. -/
  decA : X → Y → List (Step q) → List (Step q) → FinitePOVM MemA Answer
  /-- Bob's second-round answer measurement. -/
  decB : X → Y → List (Step q) → List (Step q) → FinitePOVM MemB Answer

namespace Strategy

attribute [instance] regAFintype regADecEq regBFintype regBDecEq memAFintype memADecEq
  memBFintype memBDecEq

variable {X Y : Type} (S : Strategy X Y q)

/-- The branch operator `W (K_{tA} ⊗ K_{tB})`: first round along the transcripts, then the
exchange. -/
def branchOp (tA tB : List (Step q)) : Matrix (S.MemA × S.MemB) (S.RegA × S.RegB) ℂ :=
  S.exchange tA tB * (S.semA.kraus tA ⊗ₖ S.semB.kraus tB)

/-- The (unnormalized) branch vector `(W (K_{tA} ⊗ K_{tB}) ⊗ 1) Ψ`. -/
def branchVec (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) :
    (S.MemA × S.MemB) × Fin 2 → ℂ :=
  (S.branchOp tA tB ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ Ψ

/-- The probability of the transcripts `(tA, tB)`. -/
noncomputable def branchWeight (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) :
    ℝ :=
  (star (S.branchVec Ψ tA tB) ⬝ᵥ S.branchVec Ψ tA tB).re

/-- **Correct**: both answer the referee's outcome in basis `θ` (unconditional probability). -/
noncomputable def correctProb (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (θ : Bool) (x : X) (y : Y) :
    ℝ :=
  ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
    lossCorrect θ (S.decA x y tA tB) (S.decB x y tA tB) (pureState (S.branchVec Ψ tA tB))

/-- **Loss**: both answer `⊥`. -/
noncomputable def bothProb (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (x : X) (y : Y) : ℝ :=
  ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
    lossBoth (S.decA x y tA tB) (S.decB x y tA tB) (pureState (S.branchVec Ψ tA tB))

/-- **The score `E + 2sL`** on inputs `(x, y)`, basis `f x y`, `E = 1 - C - L`. -/
noncomputable def zScore (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (f : X → Y → Bool) (x : X)
    (y : Y) : ℝ :=
  1 - S.correctProb Ψ (f x y) x y - S.bothProb Ψ x y + 2 * lossWeight * S.bothProb Ψ x y

/-- **The referee's output probability** given the transcripts: the bias computed from the
normalized branch state (`1/2` on a branch of probability zero). -/
noncomputable def refereeT (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) : ℝ :=
  if S.branchWeight Ψ tA tB = 0 then 1 / 2 else
    refereeBias (((S.branchWeight Ψ tA tB)⁻¹ : ℝ) • pureState (S.branchVec Ψ tA tB) :
      Matrix ((S.MemA × S.MemB) × Fin 2) ((S.MemA × S.MemB) × Fin 2) ℂ)

theorem branchWeight_nonneg (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) :
    0 ≤ S.branchWeight Ψ tA tB :=
  re_star_dotProduct_self_nonneg _

/-- The normalized branch state is a density matrix. -/
theorem normalized_branch (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q))
    (hw : S.branchWeight Ψ tA tB ≠ 0) :
    ((((S.branchWeight Ψ tA tB)⁻¹ : ℝ) : ℂ) • pureState (S.branchVec Ψ tA tB)).PosSemidef ∧
      trace ((((S.branchWeight Ψ tA tB)⁻¹ : ℝ) : ℂ) • pureState (S.branchVec Ψ tA tB)) = 1 ∧
      pureState (S.branchVec Ψ tA tB) = ((S.branchWeight Ψ tA tB : ℝ) : ℂ) •
        ((((S.branchWeight Ψ tA tB)⁻¹ : ℝ) : ℂ) • pureState (S.branchVec Ψ tA tB)) := by
  have hw0 := S.branchWeight_nonneg Ψ tA tB
  have htr : trace (pureState (S.branchVec Ψ tA tB)) = (S.branchWeight Ψ tA tB : ℂ) := by
    rw [pureState, trace_vecMulVec, dotProduct_comm, branchWeight, star_dotProduct_self_eq,
      Complex.ofReal_re]
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (by positivity)),
    ?_, ?_⟩
  · rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hw,
      Complex.ofReal_one]
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw, Complex.ofReal_one, one_smul]

theorem refereeT_nonneg (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) :
    0 ≤ S.refereeT Ψ tA tB := by
  unfold refereeT
  split_ifs with hw
  · norm_num
  · obtain ⟨h1, h2, -⟩ := S.normalized_branch Ψ tA tB hw
    exact refereeBias_nonneg h1 h2

theorem refereeT_le_one (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) :
    S.refereeT Ψ tA tB ≤ 1 := by
  unfold refereeT
  split_ifs with hw
  · norm_num
  · obtain ⟨h1, h2, -⟩ := S.normalized_branch Ψ tA tB hw
    exact refereeBias_le_one h1 h2

/-- The unnormalized score of one branch: `w - C_t - L_t + 2s L_t`. -/
noncomputable def branchZ (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (θ : Bool) (x : X) (y : Y)
    (tA tB : List (Step q)) : ℝ :=
  S.branchWeight Ψ tA tB -
    lossCorrect θ (S.decA x y tA tB) (S.decB x y tA tB) (pureState (S.branchVec Ψ tA tB)) -
    lossBoth (S.decA x y tA tB) (S.decB x y tA tB) (pureState (S.branchVec Ψ tA tB)) +
    2 * lossWeight *
      lossBoth (S.decA x y tA tB) (S.decB x y tA tB) (pureState (S.branchVec Ψ tA tB))

/-- **One branch, basis `0`**: `w · Pr[output 1] ≤ (w - C - L + 2sL)/(2s)`. -/
theorem branch_false_le (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (x : X) (y : Y)
    (tA tB : List (Step q)) :
    S.branchWeight Ψ tA tB * S.refereeT Ψ tA tB ≤
      S.branchZ Ψ false x y tA tB / (2 * lossWeight) := by
  by_cases hw : S.branchWeight Ψ tA tB = 0
  · have hv : S.branchVec Ψ tA tB = 0 := eq_zero_of_re_star_dotProduct_self_eq_zero hw
    simp [branchZ, hv, hw, pureState, lossCorrect, lossBoth, effectScore]
  · obtain ⟨h1, h2, h3⟩ := S.normalized_branch Ψ tA tB hw
    have hb := refereeBias_le_zVal_false (S.decA x y tA tB) (S.decB x y tA tB) h1 h2
    have hw0 := S.branchWeight_nonneg Ψ tA tB
    have hs := lossWeight_pos
    simp only [refereeT, hw, ↓reduceIte]
    have e : S.branchZ Ψ false x y tA tB = S.branchWeight Ψ tA tB *
        zVal false (S.decA x y tA tB) (S.decB x y tA tB)
          ((((S.branchWeight Ψ tA tB)⁻¹ : ℝ) : ℂ) • pureState (S.branchVec Ψ tA tB)) := by
      rw [branchZ, zVal]
      conv_lhs => rw [h3]
      simp only [lossCorrect, lossBoth, effectScore_smul_right]
      ring
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hw0

/-- **One branch, basis `1`**: `w · Pr[output 0] ≤ (w - C - L + 2sL)/(2s)`. -/
theorem branch_true_le (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (x : X) (y : Y)
    (tA tB : List (Step q)) :
    S.branchWeight Ψ tA tB * (1 - S.refereeT Ψ tA tB) ≤
      S.branchZ Ψ true x y tA tB / (2 * lossWeight) := by
  by_cases hw : S.branchWeight Ψ tA tB = 0
  · have hv : S.branchVec Ψ tA tB = 0 := eq_zero_of_re_star_dotProduct_self_eq_zero hw
    simp [branchZ, hv, hw, pureState, lossCorrect, lossBoth, effectScore]
  · obtain ⟨h1, h2, h3⟩ := S.normalized_branch Ψ tA tB hw
    have hb := one_sub_refereeBias_le_zVal_true (S.decA x y tA tB) (S.decB x y tA tB) h1 h2
    have hw0 := S.branchWeight_nonneg Ψ tA tB
    simp only [refereeT, hw, ↓reduceIte]
    have e : S.branchZ Ψ true x y tA tB = S.branchWeight Ψ tA tB *
        zVal true (S.decA x y tA tB) (S.decB x y tA tB)
          ((((S.branchWeight Ψ tA tB)⁻¹ : ℝ) : ℂ) • pureState (S.branchVec Ψ tA tB)) := by
      rw [branchZ, zVal]
      conv_lhs => rw [h3]
      simp only [lossCorrect, lossBoth, effectScore_smul_right]
      ring
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb hw0

/-! ### The SMP protocol -/

/-- The SMP shared state: `Ψ` with `Q̄` kept by Bob. -/
def smpState (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) : S.RegA × (S.RegB × Fin 2) → ℂ :=
  fun p => Ψ ((p.1, p.2.1), p.2.2)

theorem star_smpState_dotProduct (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) :
    star (S.smpState Ψ) ⬝ᵥ S.smpState Ψ = star Ψ ⬝ᵥ Ψ := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, smpState]

/-- **The SMP protocol of a strategy** (proof of Theorem 8): shared `Ψ`, transcripts as messages
(`encodeTranscript`), referee `refereeT` on the decoded transcripts. -/
noncomputable def toSMP (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (GA MA GB MB : ℕ) :
    MVLSMPProtocol X Y (transcriptBits q GA MA) (transcriptBits q GB MB) where
  Rand := Unit
  randDist _ := 1
  randDist_nonneg _ := zero_le_one
  sum_randDist := by simp
  RegA := S.RegA
  RegB := S.RegB × Fin 2
  state := S.smpState Ψ
  state_norm := by rw [star_smpState_dotProduct, hΨ]
  alice _ x := msgPOVM S.semA (S.progA x) (encodeTranscript q GA MA)
  bob _ y := kronOnePOVM (msgPOVM S.semB (S.progB y) (encodeTranscript q GB MB)) (Fin 2)
  referee _ a b := S.refereeT Ψ (decodeTranscript q GA MA a) (decodeTranscript q GB MB b)
  referee_nonneg _ _ _ := S.refereeT_nonneg Ψ _ _
  referee_le_one _ _ _ := S.refereeT_le_one Ψ _ _

/-- Reassociating `A ⊗ (B ⊗ 1)` on the SMP state. -/
theorem effectScore_kronecker_smpState (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ)
    (E : Matrix S.RegA S.RegA ℂ) (F : Matrix S.RegB S.RegB ℂ) :
    effectScore (E ⊗ₖ (F ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) (pureState (S.smpState Ψ)) =
      effectScore ((E ⊗ₖ F) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (pureState Ψ) := by
  rw [effectScore_pureState, effectScore_pureState]
  congr 1
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, smpState,
    kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ =>
      Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem conjTranspose_branchOp_mul_self (tA tB : List (Step q)) :
    (S.branchOp tA tB)ᴴ * S.branchOp tA tB =
      ((S.semA.kraus tA)ᴴ * S.semA.kraus tA) ⊗ₖ ((S.semB.kraus tB)ᴴ * S.semB.kraus tB) := by
  rw [branchOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S.exchange tA tB)ᴴ,
    S.exchange_isometry, Matrix.one_mul, conjTranspose_kronecker, mul_kronecker_mul]

theorem effectScore_branch (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (tA tB : List (Step q)) :
    effectScore ((((S.semA.kraus tA)ᴴ * S.semA.kraus tA) ⊗ₖ
        ((S.semB.kraus tB)ᴴ * S.semB.kraus tB)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (pureState Ψ) = S.branchWeight Ψ tA tB := by
  rw [← conjTranspose_branchOp_mul_self]
  have h : ((S.branchOp tA tB)ᴴ * S.branchOp tA tB) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (S.branchOp tA tB ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
        (S.branchOp tA tB ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [h, effectScore_conjTranspose_mul_self_pureState]
  rfl

/-- **The message distribution** is the distribution of the encoded transcripts. -/
theorem toSMP_msgProb (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (GA MA GB MB : ℕ) (x : X) (y : Y) (a : Fin (2 ^ transcriptBits q GA MA))
    (b : Fin (2 ^ transcriptBits q GB MB)) :
    (S.toSMP Ψ hΨ GA MA GB MB).msgProb () x y a b =
      ∑ tA ∈ (S.progA x).paths with encodeTranscript q GA MA tA = a,
        ∑ tB ∈ (S.progB y).paths with encodeTranscript q GB MB tB = b,
          S.branchWeight Ψ tA tB := by
  have h : (S.toSMP Ψ hΨ GA MA GB MB).msgProb () x y a b = effectScore
      ((msgPOVM S.semA (S.progA x) (encodeTranscript q GA MA)).effect a ⊗ₖ
        ((msgPOVM S.semB (S.progB y) (encodeTranscript q GB MB)).effect b ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ))) (pureState (S.smpState Ψ)) := rfl
  rw [h, effectScore_kronecker_smpState]
  simp only [msgPOVM]
  rw [NLQC.Core.sum_kronecker, NLQC.Core.sum_kronecker,
    effectScore_sum]
  refine Finset.sum_congr rfl fun tA _ => ?_
  rw [NLQC.Core.kronecker_sum, NLQC.Core.sum_kronecker, effectScore_sum]
  exact Finset.sum_congr rfl fun tB _ => S.effectScore_branch Ψ tA tB

/-- The transcript probabilities sum to one. -/
theorem sum_branchWeight (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    (x : X) (y : Y) :
    ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths, S.branchWeight Ψ tA tB = 1 := by
  have h := (S.toSMP Ψ hΨ 0 0 0 0).sum_msgProb () x y
  simp only [S.toSMP_msgProb Ψ hΨ 0 0 0 0] at h
  rwa [sum_fiber_fiber] at h

/-- **The acceptance probability** as an average of `refereeT` over the transcripts. -/
theorem toSMP_acceptProb (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    {GA MA GB MB : ℕ} (hA : ∀ x, (S.progA x).Bounded GA MA)
    (hB : ∀ y, (S.progB y).Bounded GB MB) (x : X) (y : Y) :
    (S.toSMP Ψ hΨ GA MA GB MB).acceptProb x y =
      ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
        S.branchWeight Ψ tA tB * S.refereeT Ψ tA tB := by
  change (∑ _r : Unit, (1 : ℝ) * ∑ a, ∑ b, (S.toSMP Ψ hΨ GA MA GB MB).msgProb () x y a b *
    S.refereeT Ψ (decodeTranscript q GA MA a) (decodeTranscript q GB MB b)) = _
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, S.toSMP_msgProb Ψ hΨ GA MA GB MB]
  exact sum_fiber_fiber_mul _ _ _ _ _ _
    (fun t ht => decode_encodeTranscript ((hA x).mem_boundedTranscripts ht))
    (fun t ht => decode_encodeTranscript ((hB y).mem_boundedTranscripts ht)) _ _

theorem sum_branchZ (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1) (θ : Bool)
    (x : X) (y : Y) :
    ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths, S.branchZ Ψ θ x y tA tB =
      1 - S.correctProb Ψ θ x y - S.bothProb Ψ x y + 2 * lossWeight * S.bothProb Ψ x y := by
  rw [← S.sum_branchWeight Ψ hΨ x y, correctProb, bothProb]
  simp only [branchZ, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Theorem 8, per input**: the error on `(x, y)` is at most `(E + 2sL)/(2s)`. -/
theorem toSMP_errorProb_le (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    {GA MA GB MB : ℕ} (hA : ∀ x, (S.progA x).Bounded GA MA)
    (hB : ∀ y, (S.progB y).Bounded GB MB) (f : X → Y → Bool) (x : X) (y : Y) :
    (S.toSMP Ψ hΨ GA MA GB MB).errorProb f x y ≤ S.zScore Ψ f x y / (2 * lossWeight) := by
  rw [MVLSMPProtocol.errorProb, S.toSMP_acceptProb Ψ hΨ hA hB, zScore,
    ← S.sum_branchZ Ψ hΨ, Finset.sum_div]
  cases hf : f x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_le_sum fun tA _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun tB _ => S.branch_false_le Ψ x y tA tB
  · simp only [↓reduceIte]
    rw [← S.sum_branchWeight Ψ hΨ x y, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun tA _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun tB _ => ?_
    have := S.branch_true_le Ψ x y tA tB
    rw [mul_sub, mul_one] at this
    exact this

end Strategy

/-- **The bit count** of the reduction: `(⌈log₂ q⌉ + 2)(2 C_G + C_M)` with `C_G = G_A + G_B`,
`C_M = M_A + M_B`. -/
theorem transcriptBits_add (q GA MA GB MB : ℕ) :
    transcriptBits q GA MA + transcriptBits q GB MB =
      (Nat.clog 2 q + 2) * (2 * (GA + GB) + (MA + MB)) := by
  rw [transcriptBits, transcriptBits]
  ring

/-- The uniform mean over the inputs. -/
noncomputable def uniformMean {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y → ℝ) : ℝ :=
  (∑ x, ∑ y, g x y) / (Fintype.card X * Fintype.card Y)

theorem uniformMean_le_uniformMean {X Y : Type} [Fintype X] [Fintype Y] {g h : X → Y → ℝ}
    (hgh : ∀ x y, g x y ≤ h x y) : uniformMean g ≤ uniformMean h :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hgh x y)
    (by positivity)

theorem uniformMean_div {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y → ℝ) (c : ℝ) :
    uniformMean (fun x y => g x y / c) = uniformMean g / c := by
  simp only [uniformMean, ← Finset.sum_div]
  ring

theorem uniformError_eq_uniformMean {X Y : Type} [Fintype X] [Fintype Y] {mA mB : ℕ}
    (P : MVLSMPProtocol X Y mA mB) (f : X → Y → Bool) :
    P.uniformError f = uniformMean (P.errorProb f) := rfl

/-- **Theorem 8** (May–Verduyn Lunel `thm:reduction`, non-strict). A lossy `f`-BB84 gate strategy
whose branches have at most `G_A, M_A` (Alice) and `G_B, M_B` (Bob) gates and measurements gives
an entanglement-assisted SMP protocol with `transcriptBits` messages whose error on every input
is at most `(E + 2sL)/(2s)` evaluated on that input. -/
theorem exists_mvlSMP_errorProb_le {X Y : Type} (S : Strategy X Y q)
    (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1) {GA MA GB MB : ℕ}
    (hA : ∀ x, (S.progA x).Bounded GA MA) (hB : ∀ y, (S.progB y).Bounded GB MB)
    (f : X → Y → Bool) :
    ∃ P : MVLSMPProtocol X Y (transcriptBits q GA MA) (transcriptBits q GB MB),
      ∀ x y, P.errorProb f x y ≤ S.zScore Ψ f x y / (2 * lossWeight) :=
  ⟨S.toSMP Ψ hΨ GA MA GB MB, S.toSMP_errorProb_le Ψ hΨ hA hB f⟩

/-- **Theorem 8 under the uniform input distribution**: uniform error at most
`mean(E + 2sL)/(2s)`. -/
theorem exists_hasMVLSMPProtocol_uniform {X Y : Type} [Fintype X] [Fintype Y]
    (S : Strategy X Y q) (Ψ : (S.RegA × S.RegB) × Fin 2 → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1)
    {GA MA GB MB : ℕ} (hA : ∀ x, (S.progA x).Bounded GA MA)
    (hB : ∀ y, (S.progB y).Bounded GB MB) (f : X → Y → Bool) :
    HasMVLSMPProtocol f (transcriptBits q GA MA) (transcriptBits q GB MB)
      (uniformMean (S.zScore Ψ f) / (2 * lossWeight)) := by
  obtain ⟨P, hP⟩ := exists_mvlSMP_errorProb_le S Ψ hΨ hA hB f
  refine ⟨P, ?_⟩
  rw [uniformError_eq_uniformMean, ← uniformMean_div]
  exact uniformMean_le_uniformMean hP

end NLQC.Core.MVLGate
