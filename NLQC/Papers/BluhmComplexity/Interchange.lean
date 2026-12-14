module

public import NLQC.Papers.BluhmComplexity.Coherent
public import NLQC.Papers.BluhmComplexity.MeasureToCDQS
public import NLQC.Core.Protocols.DephasedMeasure

@[expose] public section

/-!
# Interchange implies Distinguish
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core NLQC.Core.ControlledNLQC
open scoped Kronecker

variable {QA QB : Type} [Fintype QA] [Fintype QB] [DecidableEq QA] [DecidableEq QB]

/-! ### Catalytic interchange -/

/-- The state after the exchange of a coherent protocol, `Ex (V_A ⊗ V_B) (· ⊗ η)`. -/
abbrev postEx (P : ControlledNLQC Unit Unit QA QB QA QB) :
    Matrix ((P.KA × P.MB) × (P.KB × P.MA)) (QA × QB) ℂ :=
  encodedState P.resource (P.encA ()) (P.encB ())

/-- The second round `D_A ⊗ D_B` of a coherent protocol. -/
abbrev decBoth (P : ControlledNLQC Unit Unit QA QB QA QB) :
    Matrix ((QA × P.EA) × (QB × P.EB)) ((P.KA × P.MB) × (P.KB × P.MA)) ℂ :=
  P.decA () () ⊗ₖ P.decB () ()

/-- **A catalytic interchange of `ψ₀, ψ₁`**: `(D_A ⊗ D_B) Ex (V_A ⊗ V_B) (ψ_b ⊗ η) =
ψ_{1-b} ⊗ η`, with the resource returned in the final environments along `e_A, e_B`. -/
def IsCatalyticInterchange (P : ControlledNLQC Unit Unit QA QB QA QB) (ψ : Fin 2 → QA × QB → ℂ)
    (eA : P.EA ≃ P.RA) (eB : P.EB ≃ P.RB) : Prop :=
  ∀ b, decBoth P *ᵥ (postEx P *ᵥ ψ b) =
    fun p => ψ (b + 1) (p.1.1, p.2.1) * P.resource (eA p.1.2, eB p.2.2)

/-! ### The Distinguish protocol -/

variable (P : ControlledNLQC Unit Unit QA QB QA QB)

/-- The junk projector `1 - D D†` of a second-round isometry. -/
abbrev junkProj {m n : Type} [Fintype n] [DecidableEq m] (D : Matrix m n ℂ) : Matrix m m ℂ :=
  1 - D * Dᴴ

/-- Alice's first round: `V_A` on `A₀ = 0`, `D_A†` (completed by the junk register) on `A₀ = 1`;
the message is `V_A`'s message, or the dummy `m_A⁰` on `A₀ = 1`. -/
def distEncA (eA : P.EA ≃ P.RA) (mA₀ : P.MA) (mB₀ : P.MB) :
    Matrix ((Fin 2 × ((P.KA × P.MB) ⊕ (QA × P.EA))) × P.MA) (QA × (P.RA × Fin 2)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.2.2 then
    (if q.2.2 = 0 then
      Sum.elim (fun km => if km.2 = mB₀ then P.encA () (km.1, p.2) (q.1, q.2.1) else 0)
        (fun _ => 0) p.1.2
    else if p.2 = mA₀ then
      Sum.elim (fun km => star (P.decA () () (q.1, eA.symm q.2.1) km))
        (fun j => junkProj (P.decA () ()) j (q.1, eA.symm q.2.1)) p.1.2
    else 0) else 0

/-- Bob's first round, as Alice's. -/
def distEncB (eB : P.EB ≃ P.RB) (mA₀ : P.MA) (mB₀ : P.MB) :
    Matrix ((Fin 2 × ((P.KB × P.MA) ⊕ (QB × P.EB))) × P.MB) (QB × (P.RB × Fin 2)) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.2.2 then
    (if q.2.2 = 0 then
      Sum.elim (fun km => if km.2 = mA₀ then P.encB () (km.1, p.2) (q.1, q.2.1) else 0)
        (fun _ => 0) p.1.2
    else if p.2 = mB₀ then
      Sum.elim (fun km => star (P.decB () () (q.1, eB.symm q.2.1) km))
        (fun j => junkProj (P.decB () ()) j (q.1, eB.symm q.2.1)) p.1.2
    else 0) else 0

/-- The alignment on `A₀ = 0`: exchange the message slot of `inl (k, m)` with the received
message. An involution. -/
def align0 {K M J : Type} : ((K × M) ⊕ J) × M → ((K × M) ⊕ J) × M
  | (Sum.inl (k, m), m') => (Sum.inl (k, m'), m)
  | (Sum.inr j, m') => (Sum.inr j, m')

theorem align0_align0 {K M J : Type} (p : ((K × M) ⊕ J) × M) : align0 (align0 p) = p := by
  obtain ⟨κ | j, m'⟩ := p
  · obtain ⟨k, m⟩ := κ; rfl
  · rfl

/-- The alignment controlled on the bit `t`. -/
def alignT {K M J : Type} (t : Fin 2) (p : ((K × M) ⊕ J) × M) : ((K × M) ⊕ J) × M :=
  if t = 0 then align0 p else p

theorem alignT_alignT {K M J : Type} (t : Fin 2) (p : ((K × M) ⊕ J) × M) :
    alignT t (alignT t p) = p := by
  unfold alignT; split_ifs
  · exact align0_align0 p
  · rfl

/-- The second round: align controlled on `A₀`, then measure `A₀` in the Hadamard basis (the
output bit); everything else is discarded. -/
noncomputable def distDec (K M J : Type) [DecidableEq K] [DecidableEq M] [DecidableEq J] :
    Matrix (Fin 2 × (((K × M) ⊕ J) × M)) ((Fin 2 × ((K × M) ⊕ J)) × M) ℂ :=
  Matrix.of fun p q => if p.2 = alignT q.1.1 (q.1.2, q.2) then hadVec q.1.1 p.1 else 0

theorem hadVec_orth (t t' : Fin 2) :
    ∑ a, star (hadVec t a) * hadVec t' a = if t = t' then 1 else 0 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  fin_cases t <;> fin_cases t' <;> simp [hadVec, Fin.sum_univ_two, hs] <;>
    linear_combination 2 * h

theorem alignT_injective {K M J : Type} (t : Fin 2) : Function.Injective (alignT (K := K) (M := M)
    (J := J) t) := fun p p' h => by
  rw [← alignT_alignT t p, h, alignT_alignT]

theorem isIsometry_distDec (K M J : Type) [Fintype K] [Fintype M] [Fintype J] [DecidableEq K]
    [DecidableEq M] [DecidableEq J] : IsIsometry (distDec K M J) := by
  ext q q'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [distDec, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero,
    ite_mul, zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have horth := hadVec_orth q.1.1 q'.1.1
  simp only [RCLike.star_def] at horth
  by_cases hc : alignT q'.1.1 (q'.1.2, q'.2) = alignT q.1.1 (q.1.2, q.2)
  · simp only [hc, ↓reduceIte, Matrix.one_apply]
    rw [Fin.sum_univ_two] at horth
    by_cases ht : q.1.1 = q'.1.1
    · have hq : q = q' := by
        rw [ht, (alignT_injective q'.1.1).eq_iff] at hc
        obtain ⟨⟨t, κ⟩, m⟩ := q
        obtain ⟨⟨t', κ'⟩, m'⟩ := q'
        simp only [Prod.mk.injEq] at hc ht ⊢
        exact ⟨⟨ht, hc.1.symm⟩, hc.2.symm⟩
      subst hq
      simpa using horth
    · have hq : q ≠ q' := fun h => ht (by rw [h])
      simpa [ht, hq] using horth
  · have hq : q ≠ q' := fun h => hc (by rw [h])
    simp [hc, hq]


theorem junkProj_add {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {D : Matrix m n ℂ} (hD : IsIsometry D) : D * Dᴴ + (junkProj D)ᴴ * junkProj D = 1 := by
  have hh : (junkProj D)ᴴ = junkProj D := by
    simp [junkProj, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hD' : Dᴴ * D = 1 := hD
  rw [hh]
  have e : junkProj D * junkProj D = 1 - D * Dᴴ := by
    simp only [junkProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [show D * Dᴴ * (D * Dᴴ) = D * (Dᴴ * D) * Dᴴ by simp only [Matrix.mul_assoc], hD',
      Matrix.mul_one]
    abel
  rw [e]
  abel

theorem isIsometry_distEncA (eA : P.EA ≃ P.RA) (mA₀ : P.MA) (mB₀ : P.MB) :
    IsIsometry (distEncA P eA mA₀ mB₀) := by
  ext ⟨q, r, t⟩ ⟨q', r', t'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [distEncA, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  fin_cases t <;> fin_cases t'
  · have key := congrFun (congrFun (P.encA_isometry ()) (q, r)) (q', r')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      RCLike.star_def] at key
    simp
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [key]
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · have key := congrFun (congrFun (junkProj_add (P.decA_isometry () ())) (q, eA.symm r))
      (q', eA.symm r')
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at key
    simp
    simp at key
    rw [key]
    simp [Matrix.one_apply, eA.symm.injective.eq_iff]

theorem isIsometry_distEncB (eB : P.EB ≃ P.RB) (mA₀ : P.MA) (mB₀ : P.MB) :
    IsIsometry (distEncB P eB mA₀ mB₀) := by
  ext ⟨q, r, t⟩ ⟨q', r', t'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [distEncB, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  fin_cases t <;> fin_cases t'
  · have key := congrFun (congrFun (P.encB_isometry ()) (q, r)) (q', r')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      RCLike.star_def] at key
    simp
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [key]
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · have key := congrFun (congrFun (junkProj_add (P.decB_isometry () ())) (q, eB.symm r))
      (q', eB.symm r')
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at key
    simp
    simp at key
    rw [key]
    simp [Matrix.one_apply, eB.symm.injective.eq_iff]

/-- **The Distinguish protocol** built from `P` (one extra Bell pair, the messages of `P`). -/
noncomputable def distinguishProtocol (eA : P.EA ≃ P.RA) (eB : P.EB ≃ P.RB) (mA₀ : P.MA)
    (mB₀ : P.MB) : ControlledNLQC Unit Unit QA QB (Fin 2) (Fin 2) where
  RA := P.RA × Fin 2
  RB := P.RB × Fin 2
  KA := Fin 2 × ((P.KA × P.MB) ⊕ (QA × P.EA))
  KB := Fin 2 × ((P.KB × P.MA) ⊕ (QB × P.EB))
  MA := P.MA
  MB := P.MB
  EA := ((P.KA × P.MB) ⊕ (QA × P.EA)) × P.MB
  EB := ((P.KB × P.MA) ⊕ (QB × P.EB)) × P.MA
  resource r := P.resource (r.1.1, r.2.1) * bellRes (r.1.2, r.2.2)
  resource_unit := isUnitVector_prod P.resource_unit isUnitVector_bellRes
  encA _ := distEncA P eA mA₀ mB₀
  encB _ := distEncB P eB mA₀ mB₀
  decA _ _ := distDec P.KA P.MB (QA × P.EA)
  decB _ _ := distDec P.KB P.MA (QB × P.EB)
  encA_isometry _ := isIsometry_distEncA P eA mA₀ mB₀
  encB_isometry _ := isIsometry_distEncB P eB mA₀ mB₀
  decA_isometry _ _ := isIsometry_distDec _ _ _
  decB_isometry _ _ := isIsometry_distDec _ _ _

/-- **Resources**: the resource of `P` and one Bell pair. -/
theorem resourcePlus_distinguishProtocol {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    (h : ResourcePlus P.resource η n bellRes m) (eA : P.EA ≃ P.RA) (eB : P.EB ≃ P.RB)
    (mA₀ : P.MA) (mB₀ : P.MB) :
    ResourcePlus (distinguishProtocol P eA eB mA₀ mB₀).resource η n bellRes (m + 1) := by
  have := h.prod (ResourcePlus.extra (η := η))
  rwa [Nat.add_zero] at this

/-! ### The state after the exchange -/

theorem encodedState_mulVec {ιA ιB ρA ρB κA κB μA μB : Type} [Fintype ιA] [Fintype ιB]
    [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq κA] [DecidableEq κB] [DecidableEq μA]
    [DecidableEq μB] (η : ρA × ρB → ℂ) (VA : Matrix (κA × μA) (ιA × ρA) ℂ)
    (VB : Matrix (κB × μB) (ιB × ρB) ℂ) (φ : ιA × ιB → ℂ) (kA : κA) (mB : μB) (kB : κB)
    (mA : μA) :
    (encodedState η VA VB *ᵥ φ) ((kA, mB), (kB, mA)) =
      ∑ qA, ∑ rA, ∑ qB, ∑ rB, VA (kA, mA) (qA, rA) * VB (kB, mB) (qB, rB) *
        (φ (qA, qB) * η (rA, rB)) := by
  simp only [encodedState, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ((kA, mA), (kB, mB))]
  · simp only [exchangeMatrix_apply, exchangeEquiv_apply, ↓reduceIte, one_mul]
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, insertResource_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun qA _ => Finset.sum_congr rfl fun rA _ =>
      Finset.sum_congr rfl fun qB _ => Finset.sum_congr rfl fun rB _ => ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single qA (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single qB (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [↓reduceIte]
    ring
  · intro p _ hp
    rw [exchangeMatrix_apply, ite_eq_right (fun h => hp h.symm), zero_mul]
  · simp

variable (eA : P.EA ≃ P.RA) (eB : P.EB ≃ P.RB) (mA₀ : P.MA) (mB₀ : P.MB)

/-- The state after the exchange of the Distinguish protocol. -/
noncomputable abbrev distState :
    Matrix (((Fin 2 × ((P.KA × P.MB) ⊕ (QA × P.EA))) × P.MB) ×
      ((Fin 2 × ((P.KB × P.MA) ⊕ (QB × P.EB))) × P.MA)) (QA × QB) ℂ :=
  encodedState (fun r : (P.RA × Fin 2) × (P.RB × Fin 2) =>
      P.resource (r.1.1, r.2.1) * bellRes (r.1.2, r.2.2))
    (distEncA P eA mA₀ mB₀) (distEncB P eB mA₀ mB₀)

/-- **Branch `0`**: `P`'s state after the exchange, with the dummy slots. -/
theorem distState_zero (φ : QA × QB → ℂ) (k : P.KA) (m mb : P.MB) (k' : P.KB) (m' ma : P.MA) :
    (distState P eA eB mA₀ mB₀ *ᵥ φ) (((0, Sum.inl (k, m)), mb), ((0, Sum.inl (k', m')), ma)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (if m = mB₀ ∧ m' = mA₀ then 1 else 0) *
        (postEx P *ᵥ φ) ((k, mb), (k', ma)) := by
  rw [encodedState_mulVec, encodedState_mulVec]
  simp only [distEncA, distEncB, bellRes, Matrix.of_apply, Fintype.sum_prod_type, Sum.elim_inl,
    Fin.sum_univ_two]
  simp
  by_cases h1 : m = mB₀ <;> by_cases h2 : m' = mA₀ <;> simp only [h1, h2, and_self, and_false,
    false_and, ↓reduceIte]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- `D_A†` completed by the junk projector: `κ ↦ inl (D_A† κ) + inr ((1 - D_A D_A†) κ)`. -/
noncomputable abbrev jMat {Q E K M : Type} [Fintype K] [Fintype M] [DecidableEq Q]
    [DecidableEq E] (D : Matrix (Q × E) (K × M) ℂ) : Matrix ((K × M) ⊕ (Q × E)) (Q × E) ℂ :=
  Matrix.fromRows Dᴴ (junkProj D)

/-- The catalyst-returned target vector `φ ⊗ η`, with the environments relabelled. -/
def withCatalyst (φ : QA × QB → ℂ) : (QA × P.EA) × (QB × P.EB) → ℂ :=
  fun p => φ (p.1.1, p.2.1) * P.resource (eA p.1.2, eB p.2.2)

/-- **Branch `1`**: `D_A† ⊗ D_B†` (completed) applied to `φ ⊗ η`, with the dummy messages. -/
theorem distState_one (φ : QA × QB → ℂ) (κ : (P.KA × P.MB) ⊕ (QA × P.EA)) (mb : P.MB)
    (κ' : (P.KB × P.MA) ⊕ (QB × P.EB)) (ma : P.MA) :
    (distState P eA eB mA₀ mB₀ *ᵥ φ) (((1, κ), mb), ((1, κ'), ma)) =
      (Real.sqrt 2 : ℂ)⁻¹ * (if ma = mA₀ ∧ mb = mB₀ then 1 else 0) *
        ((jMat (P.decA () ()) ⊗ₖ jMat (P.decB () ())) *ᵥ withCatalyst P eA eB φ) (κ, κ') := by
  rw [encodedState_mulVec]
  simp only [distEncA, distEncB, bellRes, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp
  by_cases h1 : ma = mA₀ <;> by_cases h2 : mb = mB₀ <;> simp only [h1, h2, and_self, and_false,
    false_and, ↓reduceIte]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, withCatalyst, Finset.mul_sum,
    kroneckerMap_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp eA]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [← Equiv.sum_comp eB]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hA : eA.symm (eA e) = e := eA.symm_apply_apply e
  have hB : eB.symm (eB e') = e' := eB.symm_apply_apply e'
  rw [hA, hB]
  rcases κ with km | j <;> rcases κ' with km' | j' <;>
    simp [jMat, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.conjTranspose_apply,
      junkProj] <;> ring

theorem distState_ne (φ : QA × QB → ℂ) {t t' : Fin 2} (ht : t ≠ t') (κ : (P.KA × P.MB) ⊕ (QA × P.EA))
    (mb : P.MB) (κ' : (P.KB × P.MA) ⊕ (QB × P.EB)) (ma : P.MA) :
    (distState P eA eB mA₀ mB₀ *ᵥ φ) (((t, κ), mb), ((t', κ'), ma)) = 0 := by
  rw [encodedState_mulVec]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero
    fun q' _ => Finset.sum_eq_zero fun r' _ => ?_
  simp only [distEncA, distEncB, bellRes, Matrix.of_apply]
  by_cases h1 : t = r.2 <;> by_cases h2 : t' = r'.2 <;> simp only [h1, h2, ↓reduceIte, zero_mul,
    mul_zero]
  have : r.2 ≠ r'.2 := by rw [← h1, ← h2]; exact ht
  simp [this]

theorem distState_inr_left (φ : QA × QB → ℂ) (j : QA × P.EA) (mb : P.MB)
    (κ' : (P.KB × P.MA) ⊕ (QB × P.EB)) (ma : P.MA) :
    (distState P eA eB mA₀ mB₀ *ᵥ φ) (((0, Sum.inr j), mb), ((0, κ'), ma)) = 0 := by
  rw [encodedState_mulVec]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero
    fun q' _ => Finset.sum_eq_zero fun r' _ => ?_
  simp only [distEncA, Matrix.of_apply, Sum.elim_inr]
  split_ifs <;> simp_all

theorem distState_inr_right (φ : QA × QB → ℂ) (κ : (P.KA × P.MB) ⊕ (QA × P.EA)) (mb : P.MB)
    (j' : QB × P.EB) (ma : P.MA) :
    (distState P eA eB mA₀ mB₀ *ᵥ φ) (((0, κ), mb), ((0, Sum.inr j'), ma)) = 0 := by
  rw [encodedState_mulVec]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero
    fun q' _ => Finset.sum_eq_zero fun r' _ => ?_
  simp only [distEncB, Matrix.of_apply, Sum.elim_inr]
  split_ifs <;> simp_all

/-! ### The catalytic identity -/

/-- The Fourier states `φ_c = (ψ₀ + (-1)^c ψ₁)/√2`. -/
noncomputable def fourierState (ψ : Fin 2 → QA × QB → ℂ) (c : Fin 2) : QA × QB → ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ψ 0 + sgnC (decide (c = 1)) • ψ 1)

theorem junkProj_mul {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {D : Matrix m n ℂ} (hD : IsIsometry D) : junkProj D * D = 0 := by
  have hD' : Dᴴ * D = 1 := hD
  rw [junkProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hD', Matrix.mul_one, sub_self]

theorem jMat_mul {Q E K M : Type} [Fintype Q] [Fintype E] [Fintype K] [Fintype M]
    [DecidableEq Q] [DecidableEq E] [DecidableEq K] [DecidableEq M]
    {D : Matrix (Q × E) (K × M) ℂ} (hD : IsIsometry D) :
    jMat D * D = Matrix.fromRows 1 0 := by
  rw [jMat, Matrix.fromRows_mul, hD.conjTranspose_mul_self, junkProj_mul hD]

theorem withCatalyst_add_smul (φ φ' : QA × QB → ℂ) (a b : ℂ) :
    withCatalyst P eA eB (a • φ + b • φ') =
      a • withCatalyst P eA eB φ + b • withCatalyst P eA eB φ' := by
  funext p
  simp only [withCatalyst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The catalytic identity**: `(D_A† ⊗ D_B†)` (completed) maps `φ_c ⊗ η` to `(-1)^c` times
the embedded state after the exchange on `φ_c`, with no junk component. -/
theorem jMat_withCatalyst {ψ : Fin 2 → QA × QB → ℂ} (hcat : IsCatalyticInterchange P ψ eA eB)
    (c : Fin 2) :
    (jMat (P.decA () ()) ⊗ₖ jMat (P.decB () ())) *ᵥ withCatalyst P eA eB (fourierState ψ c) =
      sgnC (decide (c = 1)) • ((Matrix.fromRows (1 : Matrix (P.KA × P.MB) (P.KA × P.MB) ℂ) 0 ⊗ₖ
        Matrix.fromRows (1 : Matrix (P.KB × P.MA) (P.KB × P.MA) ℂ) 0) *ᵥ
          (postEx P *ᵥ fourierState ψ c)) := by
  set s := sgnC (decide (c = 1))
  have hs : s * s = 1 := by simp only [s]; cases decide (c = 1) <;> simp [sgnC]
  have h0 := hcat 0
  have h1 := hcat 1
  simp only [zero_add] at h0
  rw [show (1 : Fin 2) + 1 = 0 from rfl] at h1
  have hw : withCatalyst P eA eB (fourierState ψ c) =
      decBoth P *ᵥ (postEx P *ᵥ (s • fourierState ψ c)) := by
    have e1 : fourierState ψ c = ((Real.sqrt 2 : ℂ)⁻¹) • ψ 0 + ((Real.sqrt 2 : ℂ)⁻¹ * s) • ψ 1 := by
      simp only [fourierState, smul_add, smul_smul]
      rfl
    have e2 : s • fourierState ψ c = ((Real.sqrt 2 : ℂ)⁻¹) • ψ 1 + ((Real.sqrt 2 : ℂ)⁻¹ * s) • ψ 0
        := by
      simp only [fourierState, smul_add, smul_smul]
      rw [show s * ((Real.sqrt 2 : ℂ)⁻¹ * s) = (Real.sqrt 2 : ℂ)⁻¹ by
        rw [mul_comm, mul_assoc, hs, mul_one]]
      rw [add_comm, mul_comm]
    rw [e2, e1, withCatalyst_add_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    unfold withCatalyst
    rw [h0, h1]
  rw [hw, Matrix.mulVec_mulVec, decBoth, ← Matrix.mul_kronecker_mul,
    jMat_mul (P.decA_isometry () ()), jMat_mul (P.decB_isometry () ()), Matrix.mulVec_smul,
    Matrix.mulVec_smul]

/-! ### The output parity -/

theorem sum_distDec_mul {K M J : Type} [Fintype K] [Fintype M] [Fintype J] [DecidableEq K]
    [DecidableEq M] [DecidableEq J] (a : Fin 2) (env : ((K × M) ⊕ J) × M)
    (g : (Fin 2 × ((K × M) ⊕ J)) × M → ℂ) :
    ∑ p, distDec K M J (a, env) p * g p =
      ∑ t, hadVec t a * g ((t, (alignT t env).1), (alignT t env).2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Fintype.sum_prod_type' (f := fun κ mb => distDec K M J (a, env) ((t, κ), mb) *
    g ((t, κ), mb))]
  rw [Finset.sum_eq_single (alignT t env)]
  · simp [distDec, alignT_alignT]
  · intro p _ hp
    have : env ≠ alignT t (p.1, p.2) := by
      intro h
      apply hp
      rw [h, alignT_alignT]
    simp [distDec, this]
  · simp

theorem had_bracket {a b c : Fin 2} (hab : a + b ≠ c) :
    hadVec 0 a * hadVec 0 b + sgnC (decide (c = 1)) * (hadVec 1 a * hadVec 1 b) = 0 := by
  have h := sqrt_two_inv_mul_self
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [hadVec, sgnC]

theorem embed_mulVec {K K' J J' : Type} [Fintype K] [Fintype K'] [DecidableEq K]
    [DecidableEq K'] (v : K × K' → ℂ) (x : K ⊕ J) (y : K' ⊕ J') :
    ((Matrix.fromRows (1 : Matrix K K ℂ) (0 : Matrix J K ℂ) ⊗ₖ
      Matrix.fromRows (1 : Matrix K' K' ℂ) (0 : Matrix J' K' ℂ)) *ᵥ v) (x, y) =
      Sum.elim (fun k => Sum.elim (fun k' => v (k, k')) (fun _ => 0) y) (fun _ => 0) x := by
  rcases x with k | j <;> rcases y with k' | j' <;>
    simp [Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- **The amplitudes with the wrong parity vanish.** -/
theorem amplitude_wrong_parity {ψ : Fin 2 → QA × QB → ℂ} (hcat : IsCatalyticInterchange P ψ eA eB)
    {a b c : Fin 2} (hab : a + b ≠ c) (envA : ((P.KA × P.MB) ⊕ (QA × P.EA)) × P.MB)
    (envB : ((P.KB × P.MA) ⊕ (QB × P.EB)) × P.MA) :
    ((distDec P.KA P.MB (QA × P.EA) ⊗ₖ distDec P.KB P.MA (QB × P.EB)) *ᵥ
      (distState P eA eB mA₀ mB₀ *ᵥ fourierState ψ c)) ((a, envA), (b, envB)) = 0 := by
  set G := distState P eA eB mA₀ mB₀ *ᵥ fourierState ψ c
  have hG : ((distDec P.KA P.MB (QA × P.EA) ⊗ₖ distDec P.KB P.MA (QB × P.EB)) *ᵥ G)
      ((a, envA), (b, envB)) = ∑ t, ∑ t', hadVec t a * hadVec t' b *
        G (((t, (alignT t envA).1), (alignT t envA).2),
          ((t', (alignT t' envB).1), (alignT t' envB).2)) := by
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun p1 _ => (show ∑ p2, distDec P.KA P.MB (QA × P.EA) (a, envA) p1 *
      distDec P.KB P.MA (QB × P.EB) (b, envB) p2 * G (p1, p2) =
        distDec P.KA P.MB (QA × P.EA) (a, envA) p1 *
          ∑ p2, distDec P.KB P.MA (QB × P.EB) (b, envB) p2 * G (p1, p2) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)]
    rw [sum_distDec_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sum_distDec_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hG]
  obtain ⟨κA, xA⟩ := envA
  obtain ⟨κB, xB⟩ := envB
  simp only [Fin.sum_univ_two, alignT, ↓reduceIte, one_ne_zero, G]
  rw [distState_ne P eA eB mA₀ mB₀ _ zero_ne_one, distState_ne P eA eB mA₀ mB₀ _ one_ne_zero,
    mul_zero, mul_zero, add_zero, zero_add]
  have hb := had_bracket hab
  rcases κA with ⟨k, m⟩ | j <;> rcases κB with ⟨k', m'⟩ | j'
  · simp only [align0]
    rw [distState_zero, distState_one, jMat_withCatalyst P eA eB hcat c, Pi.smul_apply,
      embed_mulVec]
    simp only [Sum.elim_inl, smul_eq_mul]
    simp only [and_comm (a := xB = mA₀)]
    linear_combination ((Real.sqrt 2 : ℂ)⁻¹ * (if xA = mB₀ ∧ xB = mA₀ then 1 else 0) *
      (postEx P *ᵥ fourierState ψ c) ((k, m), (k', m'))) * hb
  · simp only [align0]
    rw [distState_inr_right, distState_one, jMat_withCatalyst P eA eB hcat c, Pi.smul_apply,
      embed_mulVec]
    simp
  · simp only [align0]
    rw [distState_inr_left, distState_one, jMat_withCatalyst P eA eB hcat c, Pi.smul_apply,
      embed_mulVec]
    simp
  · simp only [align0]
    rw [distState_inr_left, distState_one, jMat_withCatalyst P eA eB hcat c, Pi.smul_apply,
      embed_mulVec]
    simp

omit [DecidableEq QA] [DecidableEq QB] in
theorem norm_fourierState {ψ : Fin 2 → QA × QB → ℂ}
    (hψ : ∀ i j, ∑ q, star (ψ i q) * ψ j q = if i = j then 1 else 0) (c : Fin 2) :
    ∑ q, fourierState ψ c q * star (fourierState ψ c q) = 1 := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  have h00 := hψ 0 0
  have h11 := hψ 1 1
  have h01 := hψ 0 1
  have h10 := hψ 1 0
  simp only [↓reduceIte, one_ne_zero, zero_ne_one] at h00 h11 h01 h10
  have hsg : star (sgnC (decide (c = 1))) * sgnC (decide (c = 1)) = 1 := by
    cases decide (c = 1) <;> simp [sgnC]
  have e : ∀ q, fourierState ψ c q * star (fourierState ψ c q) =
      (1 / 2 : ℂ) * (star (ψ 0 q) * ψ 0 q + star (sgnC (decide (c = 1))) *
        (star (ψ 1 q) * ψ 0 q) + sgnC (decide (c = 1)) * (star (ψ 0 q) * ψ 1 q) +
          star (sgnC (decide (c = 1))) * sgnC (decide (c = 1)) * (star (ψ 1 q) * ψ 1 q)) := by
    intro q
    simp only [fourierState, Pi.smul_apply, Pi.add_apply, smul_eq_mul, star_mul', star_add, hs]
    rw [← h]
    ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h10, h01, hsg, h00, h11]
  norm_num

/-- **Interchange implies Distinguish** (the theorem of Section 4.4, corrected): if `P` is a
catalytic interchange of orthonormal `ψ₀, ψ₁`, the one-round protocol `distinguishProtocol`
(resource of `P` and one Bell pair, the messages of `P`) distinguishes the Fourier states
`φ_c = (ψ₀ + (-1)^c ψ₁)/√2` exactly: Alice's and Bob's output bits satisfy `a + b = c` with
probability one. -/
theorem distinguish_success {ψ : Fin 2 → QA × QB → ℂ} (hcat : IsCatalyticInterchange P ψ eA eB)
    (hψ : ∀ i j, ∑ q, star (ψ i q) * ψ j q = if i = j then 1 else 0) (c : Fin 2) :
    ∑ a, ∑ b, (if a + b = c then ((distinguishProtocol P eA eB mA₀ mB₀).channel () ()
      (vecMulVec (fourierState ψ c) (star (fourierState ψ c)))) (a, b) (a, b) else 0) = 1 := by
  set D := distinguishProtocol P eA eB mA₀ mB₀
  set Y := D.channel () () (vecMulVec (fourierState ψ c) (star (fourierState ψ c)))
  have hzero : ∀ a b, a + b ≠ c → Y (a, b) (a, b) = 0 := by
    intro a b hab
    change channelOf (globalIsometryRegrouped D.resource (D.encA ()) (D.encB ()) (D.decA () ())
      (D.decB () ())) _ (a, b) (a, b) = 0
    rw [channelOf_vecMulVec_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h0 : ∑ i, globalIsometryRegrouped D.resource (D.encA ()) (D.encB ()) (D.decA () ())
        (D.decB () ()) ((a, b), e) i * fourierState ψ c i = 0 := by
      have := amplitude_wrong_parity P eA eB mA₀ mB₀ hcat hab e.1 e.2
      rw [Matrix.mulVec_mulVec] at this
      exact this
    rw [h0, zero_mul]
  have htr : trace Y = 1 := by
    rw [(D.isChannel_channel () ()).trace_eq, trace_vecMulVec]
    simp only [dotProduct, Pi.star_apply]
    exact norm_fourierState hψ c
  rw [← htr, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a + b = c
  · simp [h]
  · simp only [h, ↓reduceIte, Matrix.diag_apply, hzero a b h]

end NLQC.Papers.BluhmComplexity
