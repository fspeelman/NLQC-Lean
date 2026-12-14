module

public import NLQC.Core.Protocols.DephasedMeasure
public import NLQC.Papers.BluhmComplexity.Equivalence

@[expose] public section

/-!
# `def:qubitfbb84`: the success-probability form of `f`-measure
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.Broadcast Filter Topology
open scoped Kronecker ComplexOrder

variable {X Y : Type}

/-! ### BB84 states -/

/-- The BB84 vector `H^q |b⟩` on Alice's input (Bob's quantum input is trivial). -/
noncomputable def bb84Vec (q : Bool) (b : Fin 2) : Fin 2 × Unit → ℂ := fun p => qubitBasis q b p.1

/-- The BB84 state `|φ_{q,b}⟩⟨φ_{q,b}|`. -/
noncomputable def bb84State (q : Bool) (b : Fin 2) : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ :=
  vecMulVec (bb84Vec q b) (star (bb84Vec q b))

theorem bb84Vec_complete (q : Bool) (p p' : Fin 2 × Unit) :
    ∑ b, bb84Vec q b p * star (bb84Vec q b p') = if p = p' then 1 else 0 := by
  have h := qubitBasis_complete q p.1 p'.1
  simp only [bb84Vec]
  rw [h]
  obtain ⟨a, u⟩ := p
  obtain ⟨a', u'⟩ := p'
  simp

theorem bb84Vec_orth (q : Bool) (a b : Fin 2) :
    ∑ p, star (bb84Vec q a p) * bb84Vec q b p = if a = b then 1 else 0 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  cases q <;> fin_cases a <;> fin_cases b <;>
    simp [bb84Vec, qubitBasis, compVec, hadVec, Fintype.sum_prod_type, Fin.sum_univ_two, hs] <;>
    linear_combination 2 * h

theorem measureIH_eq_measureMap (q : Bool) :
    measureIH Unit q = measureMap (bb84Vec q) (fun b => (b, b)) := by
  rw [measureIH, measureCopy_eq_measureMap, ptraceB_unit_eq_adConj, measureMap_comp_adConj]
  congr 1
  funext b
  rw [dropUnit_conjTranspose_mulVec]
  cases q <;> rfl

theorem measureIH_bb84State (q : Bool) (b : Fin 2) :
    measureIH Unit q (bb84State q b) = Matrix.single (b, b) (b, b) 1 := by
  ext o o'
  rw [measureIH_eq_measureMap, Matrix.single_apply]
  by_cases h : o = o'
  · subst h
    rw [bb84State, measureMap_vecMulVec_basis (bb84Vec_orth q)]
    simp only [true_and, and_self]
  · rw [measureMap_apply]
    simp only [h, ↓reduceIte]
    symm
    rw [ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact absurd rfl h

theorem trace_bb84State (q : Bool) (b : Fin 2) : trace (bb84State q b) = 1 := by
  have h := bb84Vec_orth q b b
  simp only [↓reduceIte] at h
  rw [← h]
  simp only [bb84State, trace, diag, vecMulVec_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

theorem traceNorm_bb84State (q : Bool) (b : Fin 2) : traceNorm (bb84State q b) = 1 := by
  have h := trace_bb84State q b
  rw [bb84State] at h ⊢
  rw [PosSemidef.traceNorm_eq_trace (posSemidef_vecMulVec_self_star _), h, Complex.one_re]

/-! ### The success-probability form -/

/-- **Success probability** (`def:qubitfbb84`): `½ Σ_b ⟨b b| Φ(|φ_{q,b}⟩⟨φ_{q,b}|) |b b⟩`, the
probability that both outputs equal the referee's outcome `b`. -/
noncomputable def measureSuccess
    (Φ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (q : Bool) : ℝ :=
  (1 / 2) * ∑ b : Fin 2, (Φ (bb84State q b) (b, b) (b, b)).re

/-- **`f`-measure in the success-probability form**: on every input, both parties output the
referee's outcome with probability `≥ 1 - ε`. -/
def SucceedsMeasure (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (f : X → Y → Bool)
    (ε : ℝ) : Prop :=
  ∀ x y, 1 - ε ≤ measureSuccess (P.channel x y) (f x y)

/-- **Diamond form ⇒ success form**: diamond error `δ` gives success probability `≥ 1 - δ`. -/
theorem succeedsMeasure_of_implements {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (h : ImplementsControlled P f (measureIH Unit) δ) :
    SucceedsMeasure P f δ := by
  intro x y
  have hb : ∀ b : Fin 2, 1 - δ ≤ (P.channel x y (bb84State (f x y) b) (b, b) (b, b)).re :=
    fun b => by
      have h1 := one_sub_re_le_traceDist_single
        (by rw [(P.isChannel_channel x y).trace_eq, trace_bb84State] :
          trace (P.channel x y (bb84State (f x y) b)) = 1) (b, b)
      rw [← measureIH_bb84State (f x y) b, traceDist_comm] at h1
      have h2 := traceDist_apply_le_diamondError (P.channel x y) (measureIH Unit (f x y))
        (traceNorm_bb84State (f x y) b)
      linarith [h x y]
  unfold measureSuccess
  rw [Fin.sum_univ_two]
  linarith [hb 0, hb 1]

/-! ### Success form ⇒ diamond form, after dephasing -/

/-- The Stinespring matrix of dephasing a qubit: copy the computational-basis value to the
environment. -/
def dephaseStine : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := measureMapStine compVec id

theorem isIsometry_dephaseStine : IsIsometry dephaseStine :=
  isIsometry_measureMapStine id compVec_complete

theorem dephase_apply (Z : Matrix (Fin 2) (Fin 2) ℂ) (o o' : Fin 2) :
    channelOf dephaseStine Z o o' = if o = o' then Z o o else 0 := by
  rw [dephaseStine, ← measureMap_eq_channelOf, measureMap_apply]
  by_cases h : o = o'
  · subst h
    simp only [↓reduceIte, id]
    rw [Finset.sum_eq_single o (fun l _ hl => by simp [hl]) (by simp)]
    simp only [↓reduceIte]
    fin_cases o <;> simp [qform, compVec, Matrix.mulVec, dotProduct]
  · simp only [h, ↓reduceIte]

theorem kronMap_dephase_apply (Z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (o o' : Fin 2 × Fin 2) :
    kronMap (channelOf dephaseStine) (channelOf dephaseStine) Z o o' =
      if o = o' then Z o o else 0 := by
  rw [dephaseStine, ← measureMap_eq_channelOf, kronMap_measureMap, measureMap_apply]
  by_cases h : o = o'
  · subst h
    simp only [↓reduceIte, id]
    rw [Finset.sum_eq_single o (fun l _ hl => by simp [hl]) (by simp)]
    simp only [↓reduceIte]
    obtain ⟨a, b⟩ := o
    fin_cases a <;> fin_cases b <;>
      simp [qform, compVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp only [h, ↓reduceIte]

/-- **Dephased outputs**: after `P`, Alice and Bob each measure their output qubit in the
computational basis (keeping the outcome). Same resource as `P`. -/
noncomputable def dephased (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  P.post (fun _ _ => dephaseStine) (fun _ _ => dephaseStine) (fun _ _ => isIsometry_dephaseStine)
    (fun _ _ => isIsometry_dephaseStine)

theorem dephased_resource (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    (dephased P).resource = P.resource := rfl

/-- **Success form ⇒ diamond form**: success probability `≥ 1 - ε` gives, after dephasing the
outputs, diamond error `≤ 2ε + 2√(2ε)` for `f`-measure`(I, H)`. -/
theorem implements_of_succeedsMeasure {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {ε : ℝ} (h : SucceedsMeasure P f ε) :
    ImplementsControlled (dephased P) f (measureIH Unit) (2 * ε + 2 * √(2 * ε)) := by
  intro x y
  rw [dephased, ControlledNLQC.channel_post, measureIH_eq_measureMap]
  have hd := diamondError_dephased_le (P.isChannel_channel x y)
    (Dph := kronMap (channelOf dephaseStine) (channelOf dephaseStine)) kronMap_dephase_apply
    (bb84Vec_complete (f x y)) (bb84Vec_orth (f x y)) (g := fun b : Fin 2 => (b, b))
    (fun a b hab => (Prod.ext_iff.mp hab).1)
  simp only [Fintype.card_fin] at hd
  have hF : ∑ a : Fin 2, (1 - (P.channel x y (vecMulVec (bb84Vec (f x y) a)
      (star (bb84Vec (f x y) a))) (a, a) (a, a)).re) ≤ 2 * ε := by
    have hs := h x y
    unfold measureSuccess bb84State at hs
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    linarith
  generalize (∑ a : Fin 2, (1 - (P.channel x y (vecMulVec (bb84Vec (f x y) a)
      (star (bb84Vec (f x y) a))) (a, a) (a, a)).re)) = F at hd hF
  refine hd.trans ?_
  have hs := Real.sqrt_le_sqrt hF
  calc F + ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * √F = F + 2 * √F := by push_cast; ring
    _ ≤ 2 * ε + 2 * √(2 * ε) := by linarith

/-! ### The two forms as resource reductions -/

/-- `f`-measure in the success-probability form with `n` copies of `η`. -/
def SuccessWith (f : X → Y → Bool) {RA RB : Type} (η : RA × RB → ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2),
    ResourceCopies P.resource η n ∧ SucceedsMeasure P f ε

/-- The success-probability form as a task predicate. -/
def successTask (f : X → Y → Bool) : (RA RB : Type) → (RA × RB → ℂ) → ℕ → ℝ → Prop :=
  fun _ _ η n ε => SuccessWith f η n ε

/-- **The diamond and success-probability forms of `f`-measure are equivalent** as resource
reductions with one copy: errors `ε ↦ ε` and `ε ↦ 2ε + 2√(2ε)`. -/
theorem measure_success_reductions (f : X → Y → Bool) :
    IsResourceReduction (measureTask f) (successTask f) 1 (fun ε => ε) ∧
    IsResourceReduction (successTask f) (measureTask f) 1 (fun ε => 2 * ε + 2 * √(2 * ε)) := by
  refine ⟨⟨fun RA RB η n ε _ h => ?_, fun ε hε => hε, tendsto_id⟩,
    ⟨fun RA RB η n ε _ h => ?_, fun ε hε => by positivity, ?_⟩⟩
  · obtain ⟨P, hP, hM⟩ := h
    rw [one_mul]
    exact ⟨P, hP, succeedsMeasure_of_implements hM⟩
  · obtain ⟨P, hP, hS⟩ := h
    rw [one_mul]
    exact ⟨dephased P, hP, implements_of_succeedsMeasure hS⟩
  · exact tendsto_zero_of_continuous ((continuous_const.mul continuous_id).add
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))
      (by simp)

end NLQC.Papers.BluhmComplexity
