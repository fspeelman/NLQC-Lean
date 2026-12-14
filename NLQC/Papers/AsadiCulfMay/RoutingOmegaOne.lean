module

public import NLQC.Core.Entropy.Continuity
public import NLQC.Core.Entropy.ReferenceStates
public import NLQC.Core.CDQS.RouteRank
public import NLQC.Papers.CleveMay.ControllableCorrelation
public import NLQC.Papers.AsadiCulfMay.Appendix

@[expose] public section

/-!
# Constant entanglement lower bounds for `f`-routing (Asadi–Culf–May, Appendix)
-/

namespace NLQC.Entropy

open Matrix hiding vonNeumannEntropy
open NLQC NLQC.Math
open scoped Kronecker ComplexOrder

section General

variable {q a r : Type*} [Fintype q] [DecidableEq q] [Fintype a] [DecidableEq a] [Fintype r]
  [DecidableEq r]

omit [DecidableEq q] [DecidableEq a] [Fintype r] [DecidableEq r] in
/-- The state of the last factor `R` of `q × (a × r)`. -/
theorem ptraceA_ptraceB_assoc (ρ : Matrix (q × (a × r)) (q × (a × r)) ℂ) :
    ptraceA (q × a) r (ρ.submatrix (Equiv.prodAssoc q a r) (Equiv.prodAssoc q a r)) =
      ptraceA a r (ptraceA q (a × r) ρ) := by
  ext i j
  simp only [ptraceA_apply, submatrix_apply, Equiv.prodAssoc_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **`I(Q : AR) ≤ I(Q : A) + 2 S(R)`**, from subadditivity `S(AR) ≤ S(A) + S(R)` and
Araki–Lieb `S(QA) ≤ S(R) + S(QAR)`. -/
theorem qmi_le_qmi_traceLast_add {ρ : Matrix (q × (a × r)) (q × (a × r)) ℂ} (h : IsDensity ρ) :
    qmi ρ ≤ qmi (traceLast ρ) + 2 * vonNeumannEntropy (ptraceA a r (ptraceA q (a × r) ρ)) := by
  have hAR := h.ptraceA (m := q) (n := a × r)
  have h1 := vonNeumannEntropy_subadditive hAR
  have hρ' := h.submatrix (Equiv.prodAssoc q a r)
  have h2 := vonNeumannEntropy_arakiLieb hρ'
  rw [abs_le] at h2
  have e1 : ptraceB (q × a) r (ρ.submatrix (Equiv.prodAssoc q a r) (Equiv.prodAssoc q a r)) =
      traceLast ρ := rfl
  rw [e1, ptraceA_ptraceB_assoc, vonNeumannEntropy_submatrix h] at h2
  unfold qmi
  rw [ptraceB_traceLast, ptraceA_traceLast]
  linarith [h2.1]

/-- The relabelling `q × (b × a) → q × (a × b)`. -/
def swapLast (q a b : Type*) : q × (b × a) ≃ q × (a × b) :=
  Equiv.prodCongr (Equiv.refl q) (Equiv.prodComm b a)

omit [Fintype q] [DecidableEq q] [Fintype a] [DecidableEq a] in
theorem submatrix_vecMulVec {m : Type*} (v : q × a → ℂ) (e : m ≃ q × a) :
    (vecMulVec v (star v)).submatrix e e = vecMulVec (v ∘ e) (star (v ∘ e)) := by
  ext i j
  simp only [submatrix_apply, vecMulVec_apply, Function.comp_apply, Pi.star_apply]

omit [DecidableEq q] [DecidableEq a] in
theorem isUnitVector_comp {m : Type*} [Fintype m] {v : q × a → ℂ} (hv : IsUnitVector v)
    (e : m ≃ q × a) : IsUnitVector (v ∘ e) := by
  unfold IsUnitVector at hv ⊢
  rw [← hv]
  exact e.sum_comp (fun p => Complex.normSq (v p))

/-- **Pure states**: for a unit vector on `Q × (A × B)`, `I(Q : A) + I(Q : B) = 2 S(Q)`. -/
theorem qmi_add_qmi_eq_of_pure {b : Type*} [Fintype b] [DecidableEq b] {v : q × (a × b) → ℂ}
    (hv : IsUnitVector v) :
    qmi (traceLast (vecMulVec v (star v))) +
      qmi (traceLast ((vecMulVec v (star v)).submatrix (swapLast q a b) (swapLast q a b))) =
        2 * vonNeumannEntropy (ptraceB q (a × b) (vecMulVec v (star v))) := by
  set ρ := vecMulVec v (star v) with hρ
  have hdens : IsDensity ρ := IsDensity.vecMulVec hv
  set ρ' := ρ.submatrix (swapLast q a b) (swapLast q a b) with hρ'
  -- `S(QA) = S(B)` and `S(QB) = S(A)` by purity
  have hp₁ : vonNeumannEntropy (traceLast ρ) =
      vonNeumannEntropy (ptraceA a b (ptraceA q (a × b) ρ)) := by
    have h := vonNeumannEntropy_ptraceA_pure (isUnitVector_comp hv (Equiv.prodAssoc q a b))
    rw [← submatrix_vecMulVec, ← hρ, ptraceA_ptraceB_assoc] at h
    exact h.symm
  have hv' : IsUnitVector (v ∘ swapLast q a b) := isUnitVector_comp hv _
  have hρ'v : ρ' = vecMulVec (v ∘ swapLast q a b) (star (v ∘ swapLast q a b)) :=
    submatrix_vecMulVec v (swapLast q a b)
  have hp₂ : vonNeumannEntropy (traceLast ρ') =
      vonNeumannEntropy (ptraceA b a (ptraceA q (b × a) ρ')) := by
    have h := vonNeumannEntropy_ptraceA_pure
      (isUnitVector_comp hv' (Equiv.prodAssoc q b a))
    rw [← submatrix_vecMulVec, ← hρ'v, ptraceA_ptraceB_assoc] at h
    exact h.symm
  -- the marginals of `ρ'`
  have hQ2 : ptraceB q (b × a) ρ' = ptraceB q (a × b) ρ := by
    ext i j
    simp only [hρ', ptraceB_apply, submatrix_apply, swapLast, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodComm_apply, Fintype.sum_prod_type,
      Prod.swap_prod_mk]
    exact Finset.sum_comm
  have hA2 : ptraceB b a (ptraceA q (b × a) ρ') = ptraceA a b (ptraceA q (a × b) ρ) := by
    ext i j
    simp only [hρ', ptraceA_apply, ptraceB_apply, submatrix_apply, swapLast,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodComm_apply,
      Prod.swap_prod_mk]
  have hB2 : ptraceA b a (ptraceA q (b × a) ρ') = ptraceB a b (ptraceA q (a × b) ρ) := by
    ext i j
    simp only [hρ', ptraceA_apply, ptraceB_apply, submatrix_apply, swapLast,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodComm_apply,
      Prod.swap_prod_mk]
  unfold qmi
  rw [ptraceB_traceLast, ptraceA_traceLast, ptraceB_traceLast, ptraceA_traceLast, hQ2, hA2,
    hp₁, hp₂, hB2]
  ring

end General

/-! ### States with a maximally entangled reference -/

section Ref

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- `1/√d`. -/
noncomputable def invSqrtCard (Q : Type*) [Fintype Q] : ℂ := ((√(Fintype.card Q : ℝ))⁻¹ : ℝ)

/-- The vector `(1 ⊗ W)|Φ⟩` on `Q̄ × M`, `|Φ⟩ = d^{-1/2} Σ_a |a⟩|a⟩`. -/
noncomputable def refVec {M : Type*} (W : Matrix M Q ℂ) : Q × M → ℂ :=
  fun p => W p.2 p.1 * invSqrtCard Q

/-- The state `(1 ⊗ W) Φ (1 ⊗ W)†` on `Q̄ × M`. -/
noncomputable def refState {M : Type*} (W : Matrix M Q ℂ) : Matrix (Q × M) (Q × M) ℂ :=
  vecMulVec (refVec W) (star (refVec W))

omit [DecidableEq Q] in
theorem star_invSqrtCard : star (invSqrtCard Q) = invSqrtCard Q := by
  simp [invSqrtCard, Complex.conj_ofReal]

omit [DecidableEq Q] in
theorem invSqrtCard_mul_self [Nonempty Q] :
    invSqrtCard Q * invSqrtCard Q = ((Fintype.card Q : ℝ)⁻¹ : ℝ) := by
  have hd : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  rw [invSqrtCard, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd.le]

omit [DecidableEq Q] in
theorem refState_apply {M : Type*} (W : Matrix M Q ℂ) (p p' : Q × M) :
    refState W p p' = ((Fintype.card Q : ℝ)⁻¹ : ℝ) * (W p.2 p.1 * star (W p'.2 p'.1)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact (hQ.false p.1).elim
  simp only [refState, refVec, vecMulVec_apply, Pi.star_apply, star_mul', star_invSqrtCard]
  rw [← invSqrtCard_mul_self]
  ring

theorem isUnitVector_refVec [Nonempty Q] {M : Type*} [Fintype M] {W : Matrix M Q ℂ}
    (hW : IsIsometry W) : IsUnitVector (refVec W) := by
  unfold IsUnitVector
  have hd : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hdiag : ∀ a, ∑ m, Complex.normSq (W m a) = 1 := by
    intro a
    have h := congrFun (congrFun hW a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have h' : ((∑ m, Complex.normSq (W m a) : ℝ) : ℂ) = 1 := by
      rw [← h]; push_cast
      exact Finset.sum_congr rfl fun m _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl
    exact_mod_cast h'
  have e : ∀ p : Q × M, Complex.normSq (refVec W p) =
      Complex.normSq (W p.2 p.1) * (Fintype.card Q : ℝ)⁻¹ := by
    intro p
    simp only [refVec, invSqrtCard, map_mul, Complex.normSq_ofReal]
    rw [← mul_inv, Real.mul_self_sqrt hd.le]
  simp only [e, Fintype.sum_prod_type, ← Finset.sum_mul, hdiag, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

theorem isDensity_refState [Nonempty Q] {M : Type*} [Fintype M] [DecidableEq M]
    {W : Matrix M Q ℂ} (hW : IsIsometry W) : IsDensity (refState W) :=
  IsDensity.vecMulVec (isUnitVector_refVec hW)

omit [DecidableEq Q] in
theorem refState_submatrix {M M' : Type*} (W : Matrix M Q ℂ) (e : M' ≃ M) :
    refState (W.submatrix e id) = (refState W).submatrix (Prod.map id e) (Prod.map id e) := by
  ext p p'
  simp [refState_apply]

omit [DecidableEq Q] in
/-- Permuting the traced last factor does not change `traceLast`. -/
theorem traceLast_refState_env {K E E' : Type*} [Fintype K] [DecidableEq K] [Fintype E]
    [DecidableEq E] [Fintype E'] [DecidableEq E'] (W : Matrix (K × E) Q ℂ) (e : E' ≃ E) :
    traceLast (refState (W.submatrix (Prod.map id e) id)) = traceLast (refState W) := by
  ext p p'
  simp only [traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply, refState_apply,
    Prod.map_apply, id_eq]
  exact e.sum_comp (fun x => ((Fintype.card Q : ℝ)⁻¹ : ℝ) *
    (W (p.2, x) p.1 * star (W (p'.2, x) p'.1)))

/-- **Composition**: `traceLast` of the reference state of `stineComp G F` is `G` applied to
the reduced state of `F`. -/
theorem traceLast_refState_stineComp {K N D E : Type*} [Fintype K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (G : Matrix (N × D) K ℂ) (F : Matrix (K × E) Q ℂ) :
    traceLast (refState (NLQC.Core.stineComp G F)) =
      traceLast (refConj G (traceLast (refState F))) := by
  ext ⟨a, n⟩ ⟨a', n'⟩
  simp only [traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply, refState_apply,
    refConj, Matrix.mul_apply, Matrix.conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply, NLQC.Core.stineComp, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply,
    id_eq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single a' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  rw [Finset.sum_congr rfl fun k' _ =>
    Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [↓reduceIte]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ =>
    Finset.sum_congr rfl fun e _ => by ring

/-- **The Choi state** of `channelOf F`, with the reference first, is the reduced reference
state of `F`. -/
theorem choiMatrix_channelOf_swap {K E : Type*} [Fintype K] [DecidableEq K] [Fintype E]
    [DecidableEq E] (F : Matrix (K × E) Q ℂ) :
    (choiMatrix (channelOf F)).submatrix (Equiv.prodComm Q K) (Equiv.prodComm Q K) =
      traceLast (refState F) := by
  ext ⟨a, k⟩ ⟨a', k'⟩
  simp only [submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, choiMatrix_apply,
    channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply, traceLast, Equiv.prodAssoc_apply, refState_apply, ite_and, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by push_cast; ring

omit [DecidableEq Q] in
/-- Tracing two factors in turn. -/
theorem traceLast_traceLast_refState {A R E : Type*} [Fintype A] [DecidableEq A] [Fintype R]
    [DecidableEq R] [Fintype E] [DecidableEq E] (W : Matrix ((A × R) × E) Q ℂ) :
    traceLast (traceLast (refState W)) =
      traceLast (refState (W.submatrix (Equiv.prodAssoc A R E).symm id)) := by
  ext p p'
  simp only [traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, refState_apply, id_eq, Fintype.sum_prod_type]

/-- The reference marginal is maximally mixed. -/
theorem ptraceB_refState [Nonempty Q] {M : Type*} [Fintype M] {W : Matrix M Q ℂ}
    (hW : IsIsometry W) :
    ptraceB Q M (refState W) = Matrix.diagonal fun _ => (((Fintype.card Q : ℝ)⁻¹ : ℝ) : ℂ) := by
  ext a a'
  have h := congrFun (congrFun hW a') a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  simp only [ptraceB_apply, refState_apply, Matrix.diagonal_apply, ← Finset.mul_sum]
  have e : ∑ m, W m a * star (W m a') = ∑ m, star (W m a') * W m a :=
    Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [e, h]
  by_cases haa : a' = a
  · subst haa; simp
  · simp [haa, Ne.symm haa]

theorem vonNeumannEntropy_maximallyMixed [Nonempty Q] :
    vonNeumannEntropy (Matrix.diagonal fun _ : Q => (((Fintype.card Q : ℝ)⁻¹ : ℝ) : ℂ)) =
      Real.logb 2 (Fintype.card Q) := by
  have hd : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  rw [vonNeumannEntropy_diagonal (fun _ => by positivity) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv, Real.logb]
  field_simp

theorem vonNeumannEntropy_ptraceB_refState [Nonempty Q] {M : Type*} [Fintype M]
    {W : Matrix M Q ℂ} (hW : IsIsometry W) :
    vonNeumannEntropy (ptraceB Q M (refState W)) = Real.logb 2 (Fintype.card Q) := by
  rw [ptraceB_refState hW, vonNeumannEntropy_maximallyMixed]

/-- The maximally entangled state has `I(Q̄ : Q) = 2 log₂ d`. -/
theorem qmi_refState_one [Nonempty Q] :
    qmi (refState (1 : Matrix Q Q ℂ)) = 2 * Real.logb 2 (Fintype.card Q) := by
  have hpure : vonNeumannEntropy (refState (1 : Matrix Q Q ℂ)) = 0 :=
    vonNeumannEntropy_pure (isUnitVector_refVec isIsometry_one)
  have hA : ptraceA Q Q (refState (1 : Matrix Q Q ℂ)) =
      ptraceB Q Q (refState (1 : Matrix Q Q ℂ)) := by
    ext a a'
    simp only [ptraceA_apply, ptraceB_apply, refState_apply, Matrix.one_apply]
    by_cases h : a = a' <;> simp [h, eq_comm]
  unfold qmi
  rw [hpure, hA, vonNeumannEntropy_ptraceB_refState isIsometry_one]
  ring

/-- The Choi state of the identity, reference first, is the maximally entangled state. -/
theorem choiMatrix_id_swap :
    (choiMatrix (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ)).submatrix
      (Equiv.prodComm Q Q) (Equiv.prodComm Q Q) = refState (1 : Matrix Q Q ℂ) := by
  ext ⟨a, k⟩ ⟨a', k'⟩
  simp only [submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, choiMatrix_apply,
    LinearMap.id_apply, Matrix.single_apply, refState_apply, Matrix.one_apply]
  by_cases h1 : a = k <;> by_cases h2 : a' = k' <;> simp [h1, h2, eq_comm]

end Ref

/-! ### Data processing for reference states -/

section DataProcessing

variable {Q : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- **Data processing**: post-processing by an isometry and a partial trace does not increase
the mutual information with the reference. -/
theorem qmi_traceLast_refState_stineComp_le {K N D E : Type*} [Fintype K] [DecidableEq K]
    [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {G : Matrix (N × D) K ℂ} {F : Matrix (K × E) Q ℂ} (hG : IsIsometry G) (hF : IsIsometry F) :
    qmi (traceLast (refState (NLQC.Core.stineComp G F))) ≤ qmi (traceLast (refState F)) := by
  rw [traceLast_refState_stineComp]
  have hτ : IsDensity (traceLast (refState F)) := (isDensity_refState hF).traceLast
  have hσ : IsDensity (refConj G (traceLast (refState F))) := hτ.refConj hG
  refine (qmi_traceLast_le hσ).trans (le_of_eq ?_)
  exact qmi_conj hτ (by simp) hG

end DataProcessing

/-! ### The protocol -/

section Protocol

open NLQC.Core

variable {X Y Q : Type} [Fintype Q] [DecidableEq Q] (P : ControlledNLQC X Y Q Unit Q Q)

/-- Alice's first-round state, Bob's resource half untouched:
`Q → (K_A × M_A) × (Unit × R_B)`. -/
noncomputable def aliceRound (x : X) : Matrix ((P.KA × P.MA) × (Unit × P.RB)) Q ℂ :=
  ((P.encA x ⊗ₖ (1 : Matrix (Unit × P.RB) (Unit × P.RB) ℂ)) *
    insertResource Q Unit P.resource).submatrix id (Equiv.prodUnique Q Unit).symm

theorem isIsometry_aliceRound (x : X) : IsIsometry (aliceRound P x) :=
  (((P.encA_isometry x).kronecker isIsometry_one).mul
    (isIsometry_insertResource _ P.resource_unit)).submatrix_equiv (Equiv.refl _) _

/-- The first round factors through Alice's: `V_A ⊗ V_B = (1 ⊗ V_B)(V_A ⊗ 1)`. -/
theorem firstRound_eq (x : X) (y : Y) :
    P.firstRound x y = ((1 : Matrix (P.KA × P.MA) (P.KA × P.MA) ℂ) ⊗ₖ P.encB y) *
      aliceRound P x := by
  have h : P.encA x ⊗ₖ P.encB y = ((1 : Matrix (P.KA × P.MA) (P.KA × P.MA) ℂ) ⊗ₖ P.encB y) *
      (P.encA x ⊗ₖ (1 : Matrix (Unit × P.RB) (Unit × P.RB) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  unfold ControlledNLQC.firstRound aliceRound
  rw [h, Matrix.mul_assoc]
  ext i j
  simp [Matrix.mul_apply]

/-- `(K × M) × K' ≃ K × (K' × M)`. -/
def regroupKMK (K M K' : Type*) : (K × M) × K' ≃ K × (K' × M) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun p := ((p.1, p.2.2), p.2.1)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl

/-- `(K' × M) × N ≃ M × (K' × N)`. -/
def regroupKMN (K' M N : Type*) : (K' × M) × N ≃ M × (K' × N) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun p := ((p.2.1, p.1), p.2.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl

/-- `(K × R) × M ≃ (K × M) × R`. -/
def regroupKRM (K R M : Type*) : (K × R) × M ≃ (K × M) × R where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- `(M × R) × K ≃ (K × M) × R`. -/
def regroupMRK (K M R : Type*) : (M × R) × K ≃ (K × M) × R where
  toFun p := ((p.2, p.1.1), p.1.2)
  invFun p := ((p.1.2, p.2), p.1.1)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- Bob's first round on `R_B`, Alice's kept register `K_A` carried along. -/
noncomputable def bobOnKA (y : Y) : Matrix ((P.KA × P.MB) × P.KB) (P.KA × (Unit × P.RB)) ℂ :=
  ((1 : Matrix P.KA P.KA ℂ) ⊗ₖ P.encB y).submatrix (regroupKMK P.KA P.MB P.KB) id

/-- Bob's first round on `R_B`, Alice's message `M_A` carried along. -/
noncomputable def bobOnMA (y : Y) : Matrix ((P.KB × P.MA) × P.MB) (P.MA × (Unit × P.RB)) ℂ :=
  ((1 : Matrix P.MA P.MA ℂ) ⊗ₖ P.encB y).submatrix (regroupKMN P.KB P.MA P.MB) id

theorem isIsometry_bobOnKA (y : Y) : IsIsometry (bobOnKA P y) :=
  (isIsometry_one.kronecker (P.encB_isometry y)).submatrix_equiv _ (Equiv.refl _)

theorem isIsometry_bobOnMA (y : Y) : IsIsometry (bobOnMA P y) :=
  (isIsometry_one.kronecker (P.encB_isometry y)).submatrix_equiv _ (Equiv.refl _)

/-- Alice's round regrouped: `K_A R_B` kept, `M_A` traced. -/
noncomputable def roundKR (x : X) : Matrix ((P.KA × (Unit × P.RB)) × P.MA) Q ℂ :=
  (aliceRound P x).submatrix (regroupKRM P.KA (Unit × P.RB) P.MA) id

/-- Alice's round regrouped: `M_A R_B` kept, `K_A` traced. -/
noncomputable def roundMR (x : X) : Matrix ((P.MA × (Unit × P.RB)) × P.KA) Q ℂ :=
  (aliceRound P x).submatrix (regroupMRK P.KA P.MA (Unit × P.RB)) id

/-- Alice's round regrouped: `K_A` first. -/
noncomputable def roundK (x : X) : Matrix (P.KA × (P.MA × (Unit × P.RB))) Q ℂ :=
  (aliceRound P x).submatrix (Equiv.prodAssoc _ _ _).symm id

/-- **Alice's holding after the exchange** is Bob's first round applied to `K_A R_B`. -/
theorem aliceMid_eq (x : X) (y : Y) :
    P.aliceMid x y = stineComp (bobOnKA P y) (roundKR P x) := by
  ext ⟨⟨ka, mb⟩, ⟨kb, ma⟩⟩ a
  simp only [ControlledNLQC.aliceMid, submatrix_apply, exchangeEquiv_apply, firstRound_eq,
    stineComp, bobOnKA, roundKR, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, regroupKMK, regroupKRM, Equiv.coe_fn_mk,
    id_eq, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  conv_lhs => rw [Finset.sum_eq_single ka (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  conv_lhs => rw [Finset.sum_eq_single ma (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  conv_rhs => rw [Finset.sum_eq_single ka (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **Bob's holding after the exchange** is Bob's first round applied to `M_A R_B`. -/
theorem bobMid_eq (x : X) (y : Y) :
    P.bobMid x y = (stineComp (bobOnMA P y) (roundMR P x)).submatrix
      (Prod.map id (Equiv.prodComm P.KA P.MB)) id := by
  ext ⟨⟨kb, ma⟩, ⟨ka, mb⟩⟩ a
  simp only [ControlledNLQC.bobMid, ControlledNLQC.aliceMid, submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.map_apply, id_eq, exchangeEquiv_apply,
    firstRound_eq, stineComp, bobOnMA, roundMR, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, regroupKMN, regroupMRK,
    Equiv.coe_fn_mk, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  conv_lhs => rw [Finset.sum_eq_single ka (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  conv_lhs => rw [Finset.sum_eq_single ma (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  conv_rhs => rw [Finset.sum_eq_single ma (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- An isometry preserves inner products: `Σ_m (A x)_m conj (A y)_m = Σ_i x_i conj y_i`, in
the form needed for a fixed reference index `a`. -/
theorem sum_isometry_contract {M R S : Type} [Fintype M] [Fintype R] [DecidableEq R]
    {A : Matrix M (Q × R) ℂ} (hA : IsIsometry A) (η : R × S → ℂ) (a : Q) (s s' : S) :
    ∑ m, (∑ r, A m (a, r) * η (r, s)) * star (∑ r, A m (a, r) * η (r, s')) =
      ∑ r, η (r, s) * star (η (r, s')) := by
  set x : Q × R → ℂ := fun p => if p.1 = a then η (p.2, s) else 0
  set z : Q × R → ℂ := fun p => if p.1 = a then η (p.2, s') else 0
  have hx : ∀ m, ∑ r, A m (a, r) * η (r, s) = (A *ᵥ x) m := fun m => by
    simp [x, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hz : ∀ m, ∑ r, A m (a, r) * η (r, s') = (A *ᵥ z) m := fun m => by
    simp [z, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hx, hz]
  have key : ∑ m, (A *ᵥ x) m * star ((A *ᵥ z) m) = star z ⬝ᵥ x := by
    have h1 : ∑ m, (A *ᵥ x) m * star ((A *ᵥ z) m) = star (A *ᵥ z) ⬝ᵥ (A *ᵥ x) := by
      simp only [dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hA,
      Matrix.one_mulVec]
  rw [key]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [x, z, hb]) (by simp)]
  simp only [x, z, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem aliceRound_apply (x : X) (ka : P.KA) (ma : P.MA) (u : Unit) (rb : P.RB) (a : Q) :
    aliceRound P x ((ka, ma), (u, rb)) a =
      ∑ ra, P.encA x (ka, ma) (a, ra) * P.resource (ra, rb) := by
  simp only [aliceRound, submatrix_apply, id_eq, Matrix.mul_apply, kroneckerMap_apply,
    Matrix.one_apply, insertResource, Matrix.of_apply, Fintype.sum_prod_type,
    Equiv.prodUnique_symm_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun ra _ => ?_
  rw [Finset.sum_eq_single u (fun b _ hb => absurd (Subsingleton.elim b u) hb) (by simp)]
  rw [Finset.sum_eq_single rb (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The two-step marginal on `Q̄ K_A` from `roundKR` is that of `roundK`. -/
theorem traceLast_traceLast_roundKR (x : X) :
    traceLast (traceLast (refState (roundKR P x))) = traceLast (refState (roundK P x)) := by
  rw [traceLast_traceLast_refState]
  have h : (roundKR P x).submatrix (Equiv.prodAssoc P.KA (Unit × P.RB) P.MA).symm id =
      (roundK P x).submatrix (Prod.map id (Equiv.prodComm (Unit × P.RB) P.MA)) id := by
    ext p a; rfl
  rw [h, traceLast_refState_env]

/-- The `M_A R_B` side of the pure state of `roundK`. -/
theorem traceLast_swapLast_roundK (x : X) :
    traceLast ((refState (roundK P x)).submatrix (swapLast Q P.KA (P.MA × (Unit × P.RB)))
      (swapLast Q P.KA (P.MA × (Unit × P.RB)))) = traceLast (refState (roundMR P x)) := by
  have h1 : ⇑(swapLast Q P.KA (P.MA × (Unit × P.RB))) =
      Prod.map id (Equiv.prodComm (P.MA × (Unit × P.RB)) P.KA) := by
    funext p; rfl
  have h2 : roundMR P x = (roundK P x).submatrix
      (Equiv.prodComm (P.MA × (Unit × P.RB)) P.KA) id := by
    ext p a; rfl
  rw [h1, ← refState_submatrix, ← h2]

/-- **Bob's resource marginal** of Alice's round is the resource marginal on `R_B`. -/
theorem marginal_roundKR [Nonempty Q] (x : X) :
    ptraceA P.KA (Unit × P.RB) (ptraceA Q (P.KA × (Unit × P.RB))
      (traceLast (refState (roundKR P x)))) =
      (ptraceA P.RA P.RB (vecMulVec P.resource (star P.resource))).submatrix
        (Equiv.uniqueProd P.RB Unit) (Equiv.uniqueProd P.RB Unit) := by
  ext ⟨u, rb⟩ ⟨u', rb'⟩
  have hd : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  simp only [ptraceA_apply, traceLast, ptraceB_apply, submatrix_apply, Equiv.prodAssoc_apply,
    refState_apply, roundKR, regroupKRM, Equiv.coe_fn_mk, aliceRound_apply, vecMulVec_apply,
    Pi.star_apply, Equiv.uniqueProd_apply, id_eq, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ a : Q, ∑ ka : P.KA, ∑ ma : P.MA,
      (∑ ra, P.encA x (ka, ma) (a, ra) * P.resource (ra, rb)) *
        star (∑ ra, P.encA x (ka, ma) (a, ra) * P.resource (ra, rb')) =
      ∑ ra, P.resource (ra, rb) * star (P.resource (ra, rb')) := fun a => by
    rw [← sum_isometry_contract (P.encA_isometry x) P.resource a rb rb', Fintype.sum_prod_type]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hd' : (Fintype.card Q : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [inv_mul_cancel₀ hd', one_mul]

theorem isIsometry_roundKR (x : X) : IsIsometry (roundKR P x) :=
  (isIsometry_aliceRound P x).submatrix_equiv _ (Equiv.refl _)

theorem isIsometry_roundMR (x : X) : IsIsometry (roundMR P x) :=
  (isIsometry_aliceRound P x).submatrix_equiv _ (Equiv.refl _)

theorem isIsometry_roundK (x : X) : IsIsometry (roundK P x) :=
  (isIsometry_aliceRound P x).submatrix_equiv _ (Equiv.refl _)

/-- **Continuity**: a routed output within diamond error `ε` of the identity keeps
`I(Q̄ : out) ≥ 2 log₂ d - (3 ε log₂ d + 2 g(ε))`. -/
theorem qmi_choi_ge [Nonempty Q] {N : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ}
    (hN : IsDensity ((choiMatrix N).submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q)))
    {ε : ℝ} (hε : diamondError N LinearMap.id ≤ ε) :
    2 * Real.logb 2 (Fintype.card Q) - (3 * ε * Real.logb 2 (Fintype.card Q) + 2 * afwG ε) ≤
      qmi ((choiMatrix N).submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q)) := by
  have hΩ : IsDensity (refState (1 : Matrix Q Q ℂ)) := isDensity_refState isIsometry_one
  have ht : NLQC.traceNorm ((choiMatrix N).submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q) -
      refState (1 : Matrix Q Q ℂ)) / 2 ≤ ε := by
    rw [← choiMatrix_id_swap]
    have e : (choiMatrix N).submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q) -
        (choiMatrix (LinearMap.id : Matrix Q Q ℂ →ₗ[ℂ] Matrix Q Q ℂ)).submatrix
          (Equiv.prodComm Q Q) (Equiv.prodComm Q Q) =
        (choiMatrix N - choiMatrix LinearMap.id).submatrix (Equiv.prodComm Q Q)
          (Equiv.prodComm Q Q) := by
      ext i j; rfl
    rw [e, traceNorm_submatrix_equiv]
    exact (half_traceNorm_choi_sub_le_diamondError N LinearMap.id).trans hε
  have h := abs_qmi_sub_le hN hΩ ht
  rw [qmi_refState_one] at h
  have e : Real.log (Fintype.card Q) / Real.log 2 = Real.logb 2 (Fintype.card Q) := rfl
  rw [e] at h
  rw [abs_le] at h
  linarith [h.1]

/-- The routed outputs are within diamond error `ε`. -/
theorem diamondError_routeOutput_le_of_isRouteErr {f : X → Y → Bool} {ε : ℝ}
    (hP : ControlledNLQC.IsRouteErr P f ε ε) (x : X) (y : Y) :
    diamondError (P.routeOutput (f x y) x y) LinearMap.id ≤ ε := by
  have h := (P.diamondError_routeOutput_le (f x y) x y).trans (hP x y)
  simpa using h

/-- Alice's decoded output, reference first. -/
theorem choi_routeOutput_false (x : X) (y : Y) :
    (choiMatrix (P.routeOutput false x y)).submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q) =
      traceLast (refState (stineComp (P.decA x y) (P.aliceMid x y))) := by
  rw [ControlledNLQC.routeOutput_false, channelOf_comp_channelOf, choiMatrix_channelOf_swap]

/-- Bob's decoded output, reference first. -/
theorem choi_routeOutput_true (x : X) (y : Y) :
    (choiMatrix (P.routeOutput true x y)).submatrix (Equiv.prodComm Q Q) (Equiv.prodComm Q Q) =
      traceLast (refState (stineComp (P.decB x y) (P.bobMid x y))) := by
  rw [ControlledNLQC.routeOutput_true, channelOf_comp_channelOf, choiMatrix_channelOf_swap]

/-- **Alice's information** about `Q̄` is at most `I(Q̄ : K_A R_B)` of Alice's round. -/
theorem qmi_alice_le [Nonempty Q] (x : X) (y : Y) :
    qmi (traceLast (refState (stineComp (P.decA x y) (P.aliceMid x y)))) ≤
      qmi (traceLast (refState (roundKR P x))) := by
  refine (qmi_traceLast_refState_stineComp_le (P.decA_isometry x y)
    (P.isIsometry_aliceMid x y)).trans ?_
  rw [aliceMid_eq]
  exact qmi_traceLast_refState_stineComp_le (isIsometry_bobOnKA P y) (isIsometry_roundKR P x)

/-- **Bob's information** about `Q̄` is at most `I(Q̄ : M_A R_B)` of Alice's round. -/
theorem qmi_bob_le [Nonempty Q] (x : X) (y : Y) :
    qmi (traceLast (refState (stineComp (P.decB x y) (P.bobMid x y)))) ≤
      qmi (traceLast (refState (roundMR P x))) := by
  refine (qmi_traceLast_refState_stineComp_le (P.decB_isometry x y)
    (P.isIsometry_bobMid x y)).trans ?_
  rw [bobMid_eq, traceLast_refState_env]
  exact qmi_traceLast_refState_stineComp_le (isIsometry_bobOnMA P y) (isIsometry_roundMR P x)

/-- **Asadi–Culf–May, Appendix** (robust form): if `f(x₀, y₀) = 0` and `f(x₀, y₁) = 1`, an
`f`-routing protocol with diamond error `ε` (half norm) has resource entropy
`S(R) ≥ log₂ d - (3 ε log₂ d + 2 g(ε))`. -/
theorem resourceEntropy_ge_of_isRouteErr [Nonempty Q] {f : X → Y → Bool} {ε : ℝ} {x₀ : X}
    {y₀ y₁ : Y} (h0 : f x₀ y₀ = false) (h1 : f x₀ y₁ = true)
    (hP : ControlledNLQC.IsRouteErr P f ε ε) :
    Real.logb 2 (Fintype.card Q) - (3 * ε * Real.logb 2 (Fintype.card Q) + 2 * afwG ε) ≤
      resourceEntropy P.resource := by
  -- Alice recovers on `(x₀, y₀)`
  have hA0 := diamondError_routeOutput_le_of_isRouteErr P hP x₀ y₀
  rw [h0] at hA0
  have hdA : IsDensity ((choiMatrix (P.routeOutput false x₀ y₀)).submatrix (Equiv.prodComm Q Q)
      (Equiv.prodComm Q Q)) := by
    rw [choi_routeOutput_false]
    exact (isDensity_refState (isIsometry_stineComp (P.decA_isometry x₀ y₀)
      (P.isIsometry_aliceMid x₀ y₀))).traceLast
  have hA := qmi_choi_ge hdA hA0
  rw [choi_routeOutput_false] at hA
  have hKR := (qmi_alice_le P x₀ y₀)
  -- Bob recovers on `(x₀, y₁)`
  have hB0 := diamondError_routeOutput_le_of_isRouteErr P hP x₀ y₁
  rw [h1] at hB0
  have hdB : IsDensity ((choiMatrix (P.routeOutput true x₀ y₁)).submatrix (Equiv.prodComm Q Q)
      (Equiv.prodComm Q Q)) := by
    rw [choi_routeOutput_true]
    exact (isDensity_refState (isIsometry_stineComp (P.decB_isometry x₀ y₁)
      (P.isIsometry_bobMid x₀ y₁))).traceLast
  have hB := qmi_choi_ge hdB hB0
  rw [choi_routeOutput_true] at hB
  have hMR := qmi_bob_le P x₀ y₁
  -- purity of Alice's round: `I(Q̄ : K_A) + I(Q̄ : M_A R_B) = 2 log₂ d`
  have hpure := qmi_add_qmi_eq_of_pure (isUnitVector_refVec (isIsometry_roundK P x₀))
  have hpure' : qmi (traceLast (refState (roundK P x₀))) +
      qmi (traceLast (refState (roundMR P x₀))) = 2 * Real.logb 2 (Fintype.card Q) := by
    rw [← traceLast_swapLast_roundK, ← vonNeumannEntropy_ptraceB_refState
      (isIsometry_roundK P x₀)]
    exact hpure
  -- `I(Q̄ : K_A R_B) ≤ I(Q̄ : K_A) + 2 S(R_B)`
  have hρ : IsDensity (traceLast (refState (roundKR P x₀))) :=
    (isDensity_refState (isIsometry_roundKR P x₀)).traceLast
  have hssa := qmi_le_qmi_traceLast_add hρ
  rw [traceLast_traceLast_roundKR, marginal_roundKR] at hssa
  have hη : IsDensity (vecMulVec P.resource (star P.resource)) :=
    IsDensity.vecMulVec P.resource_unit
  rw [vonNeumannEntropy_submatrix hη.ptraceA, vonNeumannEntropy_ptraceA_pure P.resource_unit,
    NLQC.Papers.CleveMay.vonNeumannEntropy_ptraceB_eq_resourceEntropy] at hssa
  linarith

/-- **Exact routing** (the paper's perfect case): `S(R) ≥ log₂ d`. -/
theorem resourceEntropy_ge_of_isRoute [Nonempty Q] {f : X → Y → Bool} {x₀ : X} {y₀ y₁ : Y}
    (h0 : f x₀ y₀ = false) (h1 : f x₀ y₁ = true) (hP : ControlledNLQC.IsRouteErr P f 0 0) :
    Real.logb 2 (Fintype.card Q) ≤ resourceEntropy P.resource := by
  have h := resourceEntropy_ge_of_isRouteErr P h0 h1 hP
  simpa [afwG_zero] using h

end Protocol

/-- **Asadi–Culf–May, Appendix** (`NLQC.Papers.AsadiCulfMay.appendixOmegaOne`). -/
theorem appendixOmegaOne_holds : NLQC.Papers.AsadiCulfMay.appendixOmegaOne := by
  intro X Y Q _ _ _ P f ε x₀ y₀ y₁ _ h0 h1 hP
  have h := resourceEntropy_ge_of_isRouteErr P h0 h1 hP
  have e : NLQC.Papers.AsadiCulfMay.afwError (Fintype.card Q) ε =
      3 * ε * Real.logb 2 (Fintype.card Q) + 2 * afwG ε := rfl
  rw [e]
  exact h

end NLQC.Entropy
