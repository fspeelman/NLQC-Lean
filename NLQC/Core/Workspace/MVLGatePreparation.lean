module

public import NLQC.Core.Workspace.MVLGateReduction

@[expose] public section

/-!
# Prepared inputs: the operational `f`-BB84 game and preparation stability
-/

namespace NLQC.Core.MVLGate

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core.DecoderScore
  NLQC.Core.BB84Game NLQC.Core.LossBB84 NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

variable {q : ℕ}

/-! ### Weighted outcome tests (the distinguishing game of Lemma 7) -/

section Weighted

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] in
/-- **A weighted readout of a POVM is an effect**: `0 ≤ Σ_k w_k E_k ≤ 1` for weights in
`[0, 1]`. -/
theorem isEffect_sum_smul {E : κ → Matrix ι ι ℂ} (hE : ∀ k, (E k).PosSemidef)
    (hsum : ∑ k, E k = 1) {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) :
    IsEffect (∑ k, (w k : ℂ) • E k) := by
  refine ⟨posSemidef_sum _ fun k _ => (hE k).smul (Complex.zero_le_real.mpr (hw0 k)), ?_⟩
  have h : 1 - ∑ k, (w k : ℂ) • E k = ∑ k, ((1 - w k : ℝ) : ℂ) • E k := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
      Finset.sum_sub_distrib, hsum]
  rw [h]
  exact posSemidef_sum _ fun k _ => (hE k).smul (Complex.zero_le_real.mpr (by linarith [hw1 k]))

/-- **Lemma 7, the distinguishing bound**: guessing "first state" with probability `w_k` on
outcome `k` changes by at most the trace distance, `|Σ_k w_k (p_k(ρ) - p_k(σ))| ≤ D(ρ, σ)`. -/
theorem abs_sum_mul_effectScore_sub_le_traceDist {E : κ → Matrix ι ι ℂ}
    (hE : ∀ k, (E k).PosSemidef) (hsum : ∑ k, E k = 1) {w : κ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1) {ρ σ : Matrix ι ι ℂ} (htr : trace ρ = trace σ) :
    |∑ k, w k * effectScore (E k) ρ - ∑ k, w k * effectScore (E k) σ| ≤ traceDist ρ σ := by
  have h := abs_effectScore_sub_le_traceDist (isEffect_sum_smul hE hsum hw0 hw1) htr
  simpa only [effectScore_sum, effectScore_smul] using h

end Weighted

/-! ### Preparations -/

section Prep

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The purified input** `(V ⊗ 1)|Φ⁺⟩`, `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`: amplitude `V r q̄ / √2`. -/
noncomputable def prepVec (V : Matrix R (Fin 2) ℂ) : R × Fin 2 → ℂ :=
  fun p => V p.1 p.2 * ((Real.sqrt 2)⁻¹ : ℝ)

omit [DecidableEq R] in
theorem star_prepVec_dotProduct {V : Matrix R (Fin 2) ℂ} (hV : Vᴴ * V = 1) :
    star (prepVec V) ⬝ᵥ prepVec V = 1 := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hd : ∀ q : Fin 2, ∑ r, star (V r q) * V r q = 1 := fun q => by
    have := congrFun (congrFun hV q) q
    simpa [Matrix.mul_apply, conjTranspose_apply] using this
  simp only [dotProduct, prepVec, Pi.star_apply, Fintype.sum_prod_type, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  have e : ∀ q : Fin 2, ∑ r, (starRingEnd ℂ) (V r q) * ((Real.sqrt 2)⁻¹ : ℝ) *
      (V r q * ((Real.sqrt 2)⁻¹ : ℝ)) = 1 / 2 := fun q => by
    have := hd q
    simp only [Complex.star_def] at this
    calc ∑ r, (starRingEnd ℂ) (V r q) * ((Real.sqrt 2)⁻¹ : ℝ) * (V r q * ((Real.sqrt 2)⁻¹ : ℝ))
        = (∑ r, (starRingEnd ℂ) (V r q) * V r q) *
            (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          push_cast
          ring
      _ = 1 / 2 := by rw [this, h2]; norm_num
  rw [Fin.sum_univ_two, e, e]
  norm_num

/-- **The standard preparation**: `Q` becomes the first wire of Alice's register `Fin 2 × A'`,
next to the shared resource `ψ` on `A' × B'`. -/
def standardPrep {A' B' : Type} (ψ : A' × B' → ℂ) : Matrix ((Fin 2 × A') × B') (Fin 2) ℂ :=
  fun r q₀ => if r.1.1 = q₀ then ψ (r.1.2, r.2) else 0

theorem standardPrep_isometry {A' B' : Type} [Fintype A'] [Fintype B'] {ψ : A' × B' → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) : (standardPrep ψ)ᴴ * standardPrep ψ = 1 := by
  ext q₀ q₁
  simp only [Matrix.mul_apply, conjTranspose_apply, standardPrep, Fintype.sum_prod_type, Matrix.one_apply]
  have hψ' : ∑ a, ∑ b, star (ψ (a, b)) * ψ (a, b) = 1 := by
    simpa [dotProduct, Fintype.sum_prod_type] using hψ
  fin_cases q₀ <;> fin_cases q₁ <;> simp <;> simpa [Complex.star_def] using hψ'

end Prep

/-! ### BB84 effects are real symmetric -/

theorem star_qubitBasis (θ : Bool) (z : Fin 2) : star (qubitBasis θ z) = qubitBasis θ z := by
  funext k
  have hs := star_sqrt_two_inv
  cases θ <;> fin_cases z <;> fin_cases k <;>
    simp [qubitBasis, compVec, hadVec, hs]

theorem transpose_bb84Effect (θ : Bool) (z : Fin 2) : (bb84Effect θ z)ᵀ = bb84Effect θ z := by
  rw [bb84Effect, pureState, transpose_vecMulVec, star_qubitBasis]

/-! ### The operational game -/

namespace Strategy

variable {X Y : Type} (S : Strategy X Y q)

/-- **The operational answer probability** for input state `ρ` on `Q`: transcripts `(tA, tB)`
leave `J V ρ V† J†` (`J = W (K_{tA} ⊗ K_{tB})`), then the answers are `(o, o')`. -/
noncomputable def opProb (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (x : X) (y : Y) (o o' : Answer)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
    effectScore ((S.decA x y tA tB).effect o ⊗ₖ (S.decB x y tA tB).effect o')
      ((S.branchOp tA tB * V) * ρ * (S.branchOp tA tB * V)ᴴ)

/-- The answer effect on `Q`: `Λ_{o o'} = Σ_t (J V)† (P_o ⊗ Q_{o'}) (J V)`. -/
noncomputable def opEffect (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (x : X) (y : Y)
    (o o' : Answer) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
    (S.branchOp tA tB * V)ᴴ * ((S.decA x y tA tB).effect o ⊗ₖ (S.decB x y tA tB).effect o') *
      (S.branchOp tA tB * V)

theorem opProb_eq (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (x : X) (y : Y) (o o' : Answer)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    S.opProb V x y o o' ρ = effectScore (S.opEffect V x y o o') ρ := by
  rw [opProb, opEffect, effectScore_sum]
  refine Finset.sum_congr rfl fun tA _ => ?_
  rw [effectScore_sum]
  refine Finset.sum_congr rfl fun tB _ => ?_
  simp only [effectScore]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem sum_conjTranspose_branchOp_mul_self (x : X) (y : Y) :
    ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
      (S.branchOp tA tB)ᴴ * S.branchOp tA tB = 1 := by
  simp only [conjTranspose_branchOp_mul_self, ← NLQC.Core.kronecker_sum,
    ← NLQC.Core.sum_kronecker, Semantics.sum_kraus_paths, one_kronecker_one]

theorem posSemidef_opEffect (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (x : X) (y : Y)
    (o o' : Answer) : (S.opEffect V x y o o').PosSemidef :=
  posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
    (((S.decA x y _ _).positive o).kronecker
      ((S.decB x y _ _).positive o')).conjTranspose_mul_mul_same _

theorem sum_conjTranspose_kron_mul_self {κ : Type} [Fintype κ] (A : Matrix (S.MemA × S.MemB) κ ℂ)
    (P : FinitePOVM S.MemA Answer) (Q : FinitePOVM S.MemB Answer) :
    ∑ o, ∑ o', Aᴴ * (P.effect o ⊗ₖ Q.effect o') * A = Aᴴ * A := by
  simp only [← Matrix.sum_mul, ← Matrix.mul_sum, ← NLQC.Core.kronecker_sum,
    ← NLQC.Core.sum_kronecker, P.normalized, Q.normalized, one_kronecker_one, Matrix.mul_one]

/-- **The answer effects form a POVM on `Q`** when `V` is an isometry. -/
theorem sum_opEffect {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (x : X)
    (y : Y) : ∑ o, ∑ o', S.opEffect V x y o o' = 1 := by
  set F : Answer → Answer → List (Step q) → List (Step q) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun o o' tA tB => (S.branchOp tA tB * V)ᴴ *
      ((S.decA x y tA tB).effect o ⊗ₖ (S.decB x y tA tB).effect o') * (S.branchOp tA tB * V)
  calc ∑ o, ∑ o', S.opEffect V x y o o' =
        ∑ o, ∑ o', ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths, F o o' tA tB := rfl
    _ = ∑ o, ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths, ∑ o', F o o' tA tB := by
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun tA _ => Finset.sum_comm
    _ = ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths, ∑ o, ∑ o', F o o' tA tB := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun tA _ => Finset.sum_comm
    _ = ∑ tA ∈ (S.progA x).paths, ∑ tB ∈ (S.progB y).paths,
          Vᴴ * ((S.branchOp tA tB)ᴴ * S.branchOp tA tB) * V := by
      refine Finset.sum_congr rfl fun tA _ => Finset.sum_congr rfl fun tB _ => ?_
      rw [S.sum_conjTranspose_kron_mul_self, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum, sum_conjTranspose_branchOp_mul_self,
        Matrix.mul_one, hV]

/-! ### Prepared inputs and Lemma 7 -/

/-- **Correct** on inputs `(x, y)` when the referee prepares `ρ^θ_z` (`θ = f x y`, `z` uniform). -/
noncomputable def prepCorrect (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ)
    (ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  (∑ z : Fin 2, S.opProb V x y (some z) (some z) (ρin (f x y) z)) / 2

/-- **Loss** (both answer `⊥`) on inputs `(x, y)` for the prepared states. -/
noncomputable def prepBoth (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ)
    (ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  (∑ z : Fin 2, S.opProb V x y none none (ρin (f x y) z)) / 2

/-- **The score `E + 2sL`** on inputs `(x, y)` for the prepared states, `E = 1 - C - L`. -/
noncomputable def prepZ (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ)
    (ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (f : X → Y → Bool) (x : X) (y : Y) : ℝ :=
  1 - S.prepCorrect V ρin f x y - S.prepBoth V ρin f x y +
    2 * lossWeight * S.prepBoth V ρin f x y

end Strategy

/-- **The guessing weights of Lemma 7**: guess "ideal" with probability `0` on a correct joint
answer `(z, z)`, `2s` on a joint loss `(⊥, ⊥)`, `1` otherwise (wrong answers, mismatches). -/
noncomputable def lemma7Weight (z : Fin 2) (k : Answer × Answer) : ℝ :=
  if k = (some z, some z) then 0 else if k = (none, none) then 2 * lossWeight else 1

theorem lemma7Weight_nonneg (z : Fin 2) (k : Answer × Answer) : 0 ≤ lemma7Weight z k := by
  have := lossWeight_pos
  unfold lemma7Weight
  split_ifs <;> linarith

theorem lemma7Weight_le_one (z : Fin 2) (k : Answer × Answer) : lemma7Weight z k ≤ 1 := by
  have := two_mul_lossWeight_le_one
  unfold lemma7Weight
  split_ifs <;> linarith

theorem lemma7Weight_eq (z : Fin 2) (k : Answer × Answer) :
    lemma7Weight z k = 1 - (if k = (some z, some z) then 1 else 0) -
      (1 - 2 * lossWeight) * (if k = (none, none) then 1 else 0) := by
  unfold lemma7Weight
  by_cases h1 : k = (some z, some z)
  · subst h1
    simp
  · by_cases h2 : k = (none, none)
    · subst h2
      simp
    · simp [h1, h2]

/-- **The weighted readout** `Σ_k w_k p_k = 1 - C_z - (1 - 2s) L` for a POVM and a trace-one
input. -/
theorem sum_lemma7Weight_mul {E : Answer × Answer → Matrix (Fin 2) (Fin 2) ℂ}
    (hsum : ∑ k, E k = 1) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : trace ρ = 1) (z : Fin 2) :
    ∑ k, lemma7Weight z k * effectScore (E k) ρ =
      1 - effectScore (E (some z, some z)) ρ -
        (1 - 2 * lossWeight) * effectScore (E (none, none)) ρ := by
  have h1 : ∑ k, effectScore (E k) ρ = 1 := by
    rw [← effectScore_sum, hsum, effectScore_one hρ1]
  simp only [lemma7Weight_eq, sub_mul, one_mul, Finset.sum_sub_distrib, h1, mul_assoc,
    ← Finset.mul_sum, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

namespace Strategy

variable {X Y : Type} (S : Strategy X Y q)

theorem sum_opEffect_prod {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (x : X)
    (y : Y) : ∑ k : Answer × Answer, S.opEffect V x y k.1 k.2 = 1 := by
  rw [Fintype.sum_prod_type]
  exact S.sum_opEffect hV x y

/-- `E + 2sL` of one intended answer `z` as the weighted readout of `opEffect`. -/
theorem one_sub_opProb_eq {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1) (x : X)
    (y : Y) {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : trace ρ = 1) (z : Fin 2) :
    1 - S.opProb V x y (some z) (some z) ρ - (1 - 2 * lossWeight) * S.opProb V x y none none ρ =
      ∑ k : Answer × Answer, lemma7Weight z k * effectScore (S.opEffect V x y k.1 k.2) ρ := by
  rw [sum_lemma7Weight_mul (E := fun k => S.opEffect V x y k.1 k.2) (S.sum_opEffect_prod hV x y)
    hρ1 z, S.opProb_eq, S.opProb_eq]

theorem prepZ_eq {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : ∀ θ z, trace (ρin θ z) = 1)
    (f : X → Y → Bool) (x : X) (y : Y) :
    S.prepZ V ρin f x y = (∑ z : Fin 2, ∑ k : Answer × Answer,
      lemma7Weight z k * effectScore (S.opEffect V x y k.1 k.2) (ρin (f x y) z)) / 2 := by
  simp only [← S.one_sub_opProb_eq hV x y (hρ1 _ _)]
  rw [prepZ, prepCorrect, prepBoth, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- **Lemma 7** (`lemma:imperfectpreparation`) on one input: for prepared states of trace one
within half-trace distance `ζ` of the BB84 states, `|(E_ζ + 2sL_ζ) - (E + 2sL)| ≤ ζ`. -/
theorem abs_prepZ_sub_le {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : ∀ θ z, trace (ρin θ z) = 1) {ζ : ℝ}
    (hζ : ∀ θ z, traceDist (ρin θ z) (bb84Effect θ z) ≤ ζ) (f : X → Y → Bool) (x : X) (y : Y) :
    |S.prepZ V ρin f x y - S.prepZ V bb84Effect f x y| ≤ ζ := by
  rw [S.prepZ_eq hV hρ1, S.prepZ_eq hV trace_bb84Effect, ← sub_div, ← Finset.sum_sub_distrib,
    abs_div, abs_two, div_le_iff₀ (by norm_num)]
  have hz : ∀ z : Fin 2, |∑ k : Answer × Answer,
      lemma7Weight z k * effectScore (S.opEffect V x y k.1 k.2) (ρin (f x y) z) -
      ∑ k : Answer × Answer,
        lemma7Weight z k * effectScore (S.opEffect V x y k.1 k.2) (bb84Effect (f x y) z)| ≤ ζ :=
    fun z => (abs_sum_mul_effectScore_sub_le_traceDist
      (E := fun k : Answer × Answer => S.opEffect V x y k.1 k.2)
      (fun k => S.posSemidef_opEffect V x y k.1 k.2) (S.sum_opEffect_prod hV x y)
      (lemma7Weight_nonneg z) (lemma7Weight_le_one z)
      (by rw [hρ1, trace_bb84Effect])).trans (hζ _ _)
  calc |∑ z : Fin 2, _| ≤ ∑ z : Fin 2, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : Fin 2, ζ := Finset.sum_le_sum fun z _ => hz z
    _ = ζ * 2 := by rw [Fin.sum_univ_two]; ring

end Strategy

/-! ### The purification of the ideal prepared game -/

section Purification

variable {M : Type} [Fintype M]

theorem effectScore_kronecker_pureState_mat (B : Matrix M (Fin 2) ℂ) (O : Matrix M M ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    effectScore (O ⊗ₖ F) (pureState (fun p : M × Fin 2 => B p.1 p.2)) =
      effectScore (Bᴴ * O * B) Fᵀ := by
  rw [effectScore_pureState, effectScore]
  congr 1
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Pi.star_apply, trace,
    diag, Matrix.mul_apply, conjTranspose_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **The transpose trick for `(B ⊗ 1)|Φ⁺⟩`**: `⟨(O ⊗ F)⟩ = Tr[B† O B Fᵀ]/2`. -/
theorem effectScore_kronecker_pureState_prep (B : Matrix M (Fin 2) ℂ) (O : Matrix M M ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) :
    effectScore (O ⊗ₖ F)
        (pureState (fun p : M × Fin 2 => B p.1 p.2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) =
      1 / 2 * effectScore (Bᴴ * O * B) Fᵀ := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, h2]
  have h : pureState (fun p : M × Fin 2 => B p.1 p.2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) • pureState (fun p : M × Fin 2 => B p.1 p.2) := by
    ext i j
    simp only [pureState, vecMulVec_apply, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul]
    rw [← hc]
    ring
  rw [h, effectScore_smul_right, effectScore_kronecker_pureState_mat]

end Purification

namespace Strategy

variable {X Y : Type} (S : Strategy X Y q)

theorem branchVec_prepVec (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (tA tB : List (Step q)) :
    S.branchVec (prepVec V) tA tB =
      fun p => (S.branchOp tA tB * V) p.1 p.2 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  funext p
  simp only [branchVec, prepVec, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Matrix.mul_apply, Finset.sum_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

theorem lossCorrect_prepVec (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (θ : Bool)
    (P : FinitePOVM S.MemA Answer) (Q : FinitePOVM S.MemB Answer) (tA tB : List (Step q)) :
    lossCorrect θ P Q (pureState (S.branchVec (prepVec V) tA tB)) =
      ∑ z : Fin 2, 1 / 2 * effectScore ((S.branchOp tA tB * V)ᴴ *
        (P.effect (some z) ⊗ₖ Q.effect (some z)) * (S.branchOp tA tB * V)) (bb84Effect θ z) := by
  rw [lossCorrect, correctOp, effectScore_sum, S.branchVec_prepVec]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [effectScore_kronecker_pureState_prep, transpose_bb84Effect]

theorem lossBoth_prepVec (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (θ : Bool)
    (P : FinitePOVM S.MemA Answer) (Q : FinitePOVM S.MemB Answer) (tA tB : List (Step q)) :
    lossBoth P Q (pureState (S.branchVec (prepVec V) tA tB)) =
      ∑ z : Fin 2, 1 / 2 * effectScore ((S.branchOp tA tB * V)ᴴ *
        (P.effect none ⊗ₖ Q.effect none) * (S.branchOp tA tB * V)) (bb84Effect θ z) := by
  rw [lossBoth, bothOp, S.branchVec_prepVec, effectScore_kronecker_pureState_prep, transpose_one,
    ← Finset.mul_sum]
  congr 1
  conv_lhs => rw [← pureState_qubitBasis_sum θ]
  simp only [effectScore, Matrix.mul_sum, trace_sum, Complex.re_sum, bb84Effect]

/-- **The ideal prepared game is the purified game** (Correct). -/
theorem correctProb_prepVec (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (θ : Bool) (x : X) (y : Y) :
    S.correctProb (prepVec V) θ x y =
      (∑ z : Fin 2, S.opProb V x y (some z) (some z) (bb84Effect θ z)) / 2 := by
  simp only [correctProb, S.lossCorrect_prepVec, S.opProb_eq, opEffect, effectScore_sum,
    Finset.sum_div]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tA _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun tB _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The ideal prepared game is the purified game** (loss). -/
theorem bothProb_prepVec (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (θ : Bool) (x : X) (y : Y) :
    S.bothProb (prepVec V) x y =
      (∑ z : Fin 2, S.opProb V x y none none (bb84Effect θ z)) / 2 := by
  simp only [bothProb, S.lossBoth_prepVec V θ, S.opProb_eq, opEffect, effectScore_sum,
    Finset.sum_div]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tA _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun tB _ => Finset.sum_congr rfl fun z _ => by ring

/-- **The ideal prepared score is the purified score** `zScore` on `prepVec V`. -/
theorem zScore_prepVec (V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ) (f : X → Y → Bool) (x : X)
    (y : Y) : S.zScore (prepVec V) f x y = S.prepZ V bb84Effect f x y := by
  rw [zScore, prepZ, prepCorrect, prepBoth, S.correctProb_prepVec, S.bothProb_prepVec V (f x y)]

end Strategy

/-- **Theorem 10** (`thm:reduction_imperfect`, non-strict, per input). Prepared states of trace
one within half-trace distance `ζ` of the BB84 states: the SMP protocol of the ideal game has
error at most `(E_ζ + 2sL_ζ + ζ)/(2s)` on every input, with the transcript budgets. -/
theorem exists_mvlSMP_errorProb_le_prep {X Y : Type} (S : Strategy X Y q)
    {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : ∀ θ z, trace (ρin θ z) = 1) {ζ : ℝ}
    (hζ : ∀ θ z, traceDist (ρin θ z) (bb84Effect θ z) ≤ ζ) {GA MA GB MB : ℕ}
    (hA : ∀ x, (S.progA x).Bounded GA MA) (hB : ∀ y, (S.progB y).Bounded GB MB)
    (f : X → Y → Bool) :
    ∃ P : MVLSMPProtocol X Y (transcriptBits q GA MA) (transcriptBits q GB MB),
      ∀ x y, P.errorProb f x y ≤ (S.prepZ V ρin f x y + ζ) / (2 * lossWeight) := by
  obtain ⟨P, hP⟩ := exists_mvlSMP_errorProb_le S (prepVec V) (star_prepVec_dotProduct hV) hA hB f
  refine ⟨P, fun x y => (hP x y).trans ?_⟩
  have hs := lossWeight_pos
  rw [S.zScore_prepVec]
  have h := S.abs_prepZ_sub_le hV hρ1 hζ f x y
  rw [abs_le] at h
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **Theorem 10 under the uniform input distribution**: uniform error at most
`(mean(E_ζ + 2sL_ζ) + ζ)/(2s)`. -/
theorem exists_hasMVLSMPProtocol_uniform_prep {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (S : Strategy X Y q)
    {V : Matrix (S.RegA × S.RegB) (Fin 2) ℂ} (hV : Vᴴ * V = 1)
    {ρin : Bool → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hρ1 : ∀ θ z, trace (ρin θ z) = 1) {ζ : ℝ}
    (hζ : ∀ θ z, traceDist (ρin θ z) (bb84Effect θ z) ≤ ζ) {GA MA GB MB : ℕ}
    (hA : ∀ x, (S.progA x).Bounded GA MA) (hB : ∀ y, (S.progB y).Bounded GB MB)
    (f : X → Y → Bool) :
    HasMVLSMPProtocol f (transcriptBits q GA MA) (transcriptBits q GB MB)
      ((uniformMean (S.prepZ V ρin f) + ζ) / (2 * lossWeight)) := by
  obtain ⟨P, hP⟩ := exists_mvlSMP_errorProb_le_prep S hV hρ1 hζ hA hB f
  refine ⟨P, ?_⟩
  rw [uniformError_eq_uniformMean]
  refine (uniformMean_le_uniformMean hP).trans_eq ?_
  rw [uniformMean_div]
  congr 1
  simp only [uniformMean, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  field_simp

end NLQC.Core.MVLGate
