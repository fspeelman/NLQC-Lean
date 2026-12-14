module

public import NLQC.Core.Workspace.ParallelBB84Workspace

@[expose] public section

/-!
# The committed parallel BB84 game: acceptance operator and monogamy on a tested subset
-/

namespace NLQC.Core.CommittedBB84

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core.DecoderScore
  NLQC.Core.BB84Game
open scoped ComplexOrder Kronecker

/-! ### Accepted pairs of answers -/

section Pairs

variable {α β A B : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [DecidableEq α] [DecidableEq β] in
/-- `Σ_{(a,b)} P_a ⊗ Q_b = 1`. -/
theorem sum_prod_kron_eq_one (P : FinitePOVM A α) (Q : FinitePOVM B β) :
    ∑ ab : α × β, P.effect ab.1 ⊗ₖ Q.effect ab.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← NLQC.Core.kronecker_sum, Q.normalized, ← NLQC.Core.sum_kronecker, P.normalized,
    one_kronecker_one]

/-- **A set of accepted answer pairs is an effect**: `0 ≤ Σ_{(a,b) ∈ S} P_a ⊗ Q_b ≤ 1`. -/
theorem isEffect_sum_pairs (P : FinitePOVM A α) (Q : FinitePOVM B β) (S : Finset (α × β)) :
    IsEffect (∑ ab ∈ S, P.effect ab.1 ⊗ₖ Q.effect ab.2) := by
  refine ⟨posSemidef_sum _ fun ab _ => (P.positive _).kronecker (Q.positive _), ?_⟩
  have h : 1 - ∑ ab ∈ S, P.effect ab.1 ⊗ₖ Q.effect ab.2 =
      ∑ ab ∈ Sᶜ, P.effect ab.1 ⊗ₖ Q.effect ab.2 := by
    rw [← sum_prod_kron_eq_one P Q, ← Finset.sum_add_sum_compl S]
    abel
  rw [h]
  exact posSemidef_sum _ fun ab _ => (P.positive _).kronecker (Q.positive _)

end Pairs

variable {m : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Accepted answer pairs** for the commitment `C`, error parameter `γ` and verifier outcome
`v`: the two answers agree on `C` and differ from `v` in at most `γ |C|` positions of `C`. -/
noncomputable def acceptPairs (C : Finset (Fin m)) (γ : ℝ) (v : Fin m → Fin 2) :
    Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) :=
  open Classical in
  Finset.univ.filter fun ab => (∀ i ∈ C, ab.1 i = ab.2 i) ∧
    (((C.filter fun i => ab.1 i ≠ v i).card : ℕ) : ℝ) ≤ γ * C.card

/-- **The acceptance operator** `A_{C,z}(P, Q)` (`eq:branch-effect`): the verifier measures `V`
in the basis string `z`, the attackers measure `P`, `Q`, and the outcome is accepted on the
tested positions `C`. -/
noncomputable def commitAcceptOp (C : Finset (Fin m)) (γ : ℝ) (z : Fin m → Bool)
    (P : FinitePOVM A (Fin m → Fin 2)) (Q : FinitePOVM B (Fin m → Fin 2)) :
    Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ :=
  ∑ v, (∑ ab ∈ acceptPairs C γ v, P.effect ab.1 ⊗ₖ Q.effect ab.2) ⊗ₖ
    pureState (parallelBB84Vec z v)

/-- `0 ≤ A_{C,z}(P, Q) ≤ 1` (`eq:acceptance-operator-bound`). -/
theorem isEffect_commitAcceptOp (C : Finset (Fin m)) (γ : ℝ) (z : Fin m → Bool)
    (P : FinitePOVM A (Fin m → Fin 2)) (Q : FinitePOVM B (Fin m → Fin 2)) :
    IsEffect (commitAcceptOp C γ z P Q) :=
  isEffect_sum_kron_of_isEffect (fun _ => isEffect_sum_pairs P Q _) (parallelBB84POVM z)

variable (m) in
/-- **The committed test** of the decoder pair `d` (`eq:G` before the supremum). -/
noncomputable def commitTest (C : Finset (Fin m)) (γ : ℝ) (z : Fin m → Bool)
    (d : ParallelDecoder A B m)
    (ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ) : ℝ :=
  effectScore (commitAcceptOp C γ z d.1 d.2) ρ

theorem isDecoderTest_commitTest (C : Finset (Fin m)) (γ : ℝ) (z : Fin m → Bool) :
    IsDecoderTest (commitTest (A := A) (B := B) m C γ z) :=
  fun d => ⟨_, isEffect_commitAcceptOp C γ z d.1 d.2, fun _ => rfl⟩

/-! ### Splitting the verifier register along the tested set -/

section Split

variable (C : Finset (Fin m))

/-- `{0,1}^m = {0,1}^C × {0,1}^{C̄}`, the tested positions enumerated by `Fin |C|`. -/
noncomputable def splitEquivC (α : Type) : (Fin m → α) ≃ (Fin C.card → α) × ({i // i ∉ C} → α) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ C) (fun _ => α)).trans
    (Equiv.prodCongr (C.equivFin.arrowCongr (Equiv.refl α)) (Equiv.refl _))

theorem splitEquivC_fst {α : Type} (a : Fin m → α) (t : Fin C.card) :
    (splitEquivC C α a).1 t = a (C.equivFin.symm t) := rfl

theorem splitEquivC_snd {α : Type} (a : Fin m → α) (i : {i // i ∉ C}) :
    (splitEquivC C α a).2 i = a i := rfl

/-- `∏_{i ∈ [m]} g_i = (∏_{t < |C|} g_{e(t)}) (∏_{i ∉ C} g_i)`. -/
theorem prod_eq_splitC {M : Type} [CommMonoid M] (g : Fin m → M) :
    ∏ i, g i = (∏ t : Fin C.card, g (C.equivFin.symm t)) * ∏ i : {i // i ∉ C}, g i := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ C) g]
  congr 1
  convert (C.equivFin.symm.prod_comp fun x : {x // x ∈ C} => g x).symm using 2
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

theorem splitEquivC_symm_apply_compl {α : Type} (u : Fin C.card → α) (w : {i // i ∉ C} → α)
    (i : {i // i ∉ C}) : (splitEquivC C α).symm (u, w) i = w i := by
  have := congrArg (fun p => p.2 i) ((splitEquivC C α).apply_symm_apply (u, w))
  simpa only [splitEquivC_snd] using this

/-- **The BB84 vector factorizes** along `V = V_C × V_{C̄}`. -/
theorem parallelBB84Vec_eq_splitC (z : Fin m → Bool) (v r : Fin m → Fin 2) :
    parallelBB84Vec z v r = parallelBB84Vec (splitEquivC C Bool z).1 (splitEquivC C (Fin 2) v).1
        (splitEquivC C (Fin 2) r).1 *
      prodVec (fun i : {i // i ∉ C} => qubitBasis (z i) ((splitEquivC C (Fin 2) v).2 i))
        (splitEquivC C (Fin 2) r).2 := by
  simp only [parallelBB84Vec, prodVec]
  rw [prod_eq_splitC C]
  rfl

/-- **Completeness of a product BB84 basis** on any finite set of positions. -/
theorem sum_prodVec_qubitBasis_mul_star {ι : Type} [Fintype ι] [DecidableEq ι] (θ : ι → Bool)
    (r s : ι → Fin 2) :
    ∑ x : ι → Fin 2, prodVec (fun i => qubitBasis (θ i) (x i)) r *
      star (prodVec (fun i => qubitBasis (θ i) (x i)) s) = if r = s then 1 else 0 := by
  have h : ∀ i, ∑ a, qubitBasis (θ i) a (r i) * star (qubitBasis (θ i) a (s i)) =
      if r i = s i then 1 else 0 := fun i => by
    have := congrFun (congrFun (pureState_qubitBasis_sum (θ i)) (r i)) (s i)
    simpa [Matrix.sum_apply, pureState, vecMulVec_apply, Matrix.one_apply] using this
  simp only [prodVec, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => qubitBasis (θ i) a (r i) * star (qubitBasis (θ i) a (s i)))]
  simp only [h]
  by_cases hrs : r = s
  · subst hrs
    simp
  · simp only [hrs, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hrs
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

/-- The coarse-grained POVM `P'_u = Σ_{a_C = u} P_a` on the tested positions. -/
noncomputable def restrictPOVMC (P : FinitePOVM A (Fin m → Fin 2)) :
    FinitePOVM A (Fin C.card → Fin 2) where
  effect u := ∑ a ∈ Finset.univ.filter (fun a => (splitEquivC C (Fin 2) a).1 = u), P.effect a
  positive u := posSemidef_sum _ fun a _ => P.positive a
  normalized := by
    rw [Finset.sum_fiberwise]
    exact P.normalized

/-- A POVM tensored with the identity on an extra register `W`. -/
def padPOVMC (W : Type) [Fintype W] [DecidableEq W] {X : Type} [Fintype X]
    (P : FinitePOVM A X) : FinitePOVM (A × W) X where
  effect x := P.effect x ⊗ₖ (1 : Matrix W W ℂ)
  positive x := (P.positive x).kronecker PosSemidef.one
  normalized := by
    rw [← NLQC.Core.sum_kronecker, P.normalized, one_kronecker_one]

variable (A B) in
/-- `(A × B) × V ≃ ((A × V_{C̄}) × B) × V_C`: the untested verifier qubits join the first
attacker. -/
noncomputable def stateEquivC : (A × B) × (Fin m → Fin 2) ≃
    ((A × ({i // i ∉ C} → Fin 2)) × B) × (Fin C.card → Fin 2) where
  toFun x := (((x.1.1, (splitEquivC C (Fin 2) x.2).2), x.1.2), (splitEquivC C (Fin 2) x.2).1)
  invFun y := ((y.1.1.1, y.1.2), (splitEquivC C (Fin 2)).symm (y.2, y.1.1.2))
  left_inv x := by simp
  right_inv y := by simp

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem stateEquivC_symm_apply
    (y : ((A × ({i // i ∉ C} → Fin 2)) × B) × (Fin C.card → Fin 2)) :
    (stateEquivC A B C).symm y = ((y.1.1.1, y.1.2), (splitEquivC C (Fin 2)).symm (y.2, y.1.1.2)) :=
  rfl

/-- **Accepted pairs through the coarse-graining** (the first step of `lem:monogamy`): for
`γ ≥ 0`, `Σ_{(a,b) accepted for v} P_a ⊗ Q_b = Σ_{d_H(v_C, u) ≤ ⌊γ|C|⌋} P'_u ⊗ Q'_u`. -/
theorem sum_acceptPairs_eq {γ : ℝ} (hγ : 0 ≤ γ) (P : FinitePOVM A (Fin m → Fin 2))
    (Q : FinitePOVM B (Fin m → Fin 2)) (v : Fin m → Fin 2) :
    ∑ ab ∈ acceptPairs C γ v, P.effect ab.1 ⊗ₖ Q.effect ab.2 =
      ∑ u ∈ Finset.univ.filter (fun u => hammingDist (splitEquivC C (Fin 2) v).1 u ≤
        ⌊γ * C.card⌋₊), (restrictPOVMC C P).effect u ⊗ₖ (restrictPOVMC C Q).effect u := by
  classical
  set rC := fun a : Fin m → Fin 2 => (splitEquivC C (Fin 2) a).1
  -- the acceptance condition in terms of the restrictions
  have hagree : ∀ a b : Fin m → Fin 2, (∀ i ∈ C, a i = b i) ↔ rC a = rC b := by
    intro a b
    constructor
    · intro h
      funext t
      exact h _ (C.equivFin.symm t).2
    · intro h i hi
      have := congrFun h (C.equivFin ⟨i, hi⟩)
      simpa [rC, splitEquivC_fst] using this
  have hcard : ∀ a : Fin m → Fin 2,
      (C.filter fun i => a i ≠ v i).card = hammingDist (rC v) (rC a) := by
    intro a
    rw [hammingDist]
    refine Finset.card_bij' (fun i hi => C.equivFin ⟨i, (Finset.mem_filter.mp hi).1⟩)
      (fun t _ => (C.equivFin.symm t : Fin m)) ?_ ?_ ?_ ?_
    · intro i hi
      have := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [rC, splitEquivC_fst] using Ne.symm this
    · intro t ht
      have := (Finset.mem_filter.mp ht).2
      simp only [rC, splitEquivC_fst] at this
      exact Finset.mem_filter.mpr ⟨(C.equivFin.symm t).2, Ne.symm this⟩
    · intro i hi
      simp
    · intro t ht
      simp
  have hfloor : ∀ n : ℕ, ((n : ℝ) ≤ γ * C.card ↔ n ≤ ⌊γ * C.card⌋₊) := fun n =>
    (Nat.le_floor_iff (mul_nonneg hγ (Nat.cast_nonneg _))).symm
  -- rewrite both sides as sums over all pairs
  have hL : ∑ ab ∈ acceptPairs C γ v, P.effect ab.1 ⊗ₖ Q.effect ab.2 =
      ∑ a, ∑ b, if rC a = rC b ∧ hammingDist (rC v) (rC a) ≤ ⌊γ * C.card⌋₊ then
        P.effect a ⊗ₖ Q.effect b else 0 := by
    rw [acceptPairs, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hagree, hcard, hfloor]
  have hR : ∑ u ∈ Finset.univ.filter (fun u => hammingDist (rC v) u ≤ ⌊γ * C.card⌋₊),
      (restrictPOVMC C P).effect u ⊗ₖ (restrictPOVMC C Q).effect u =
      ∑ a, ∑ b, if rC a = rC b ∧ hammingDist (rC v) (rC a) ≤ ⌊γ * C.card⌋₊ then
        P.effect a ⊗ₖ Q.effect b else 0 := by
    symm
    calc (∑ a, ∑ b, if rC a = rC b ∧ hammingDist (rC v) (rC a) ≤ ⌊γ * C.card⌋₊ then
          P.effect a ⊗ₖ Q.effect b else 0)
        = ∑ u, ∑ a ∈ Finset.univ.filter (fun a => rC a = u), ∑ b,
            if rC a = rC b ∧ hammingDist (rC v) (rC a) ≤ ⌊γ * C.card⌋₊ then
              P.effect a ⊗ₖ Q.effect b else 0 :=
          (Finset.sum_fiberwise Finset.univ rC _).symm
      _ = ∑ u, if hammingDist (rC v) u ≤ ⌊γ * C.card⌋₊ then
            (restrictPOVMC C P).effect u ⊗ₖ (restrictPOVMC C Q).effect u else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [restrictPOVMC]
          rw [NLQC.Core.sum_kronecker]
          simp only [NLQC.Core.kronecker_sum]
          by_cases hu : hammingDist (rC v) u ≤ ⌊γ * C.card⌋₊
          · simp only [hu, ↓reduceIte]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha' : rC a = u := (Finset.mem_filter.mp ha).2
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : rC b = u
            · have : rC a = rC b := ha'.trans hb.symm
              have hb' : (splitEquivC C (Fin 2) b).1 = u := hb
              have hc : rC a = rC b ∧ hammingDist (rC v) (rC a) ≤ ⌊γ * C.card⌋₊ :=
                ⟨this, ha' ▸ hu⟩
              split_ifs
              rfl
            · have : ¬ rC a = rC b := fun h => hb (h.symm.trans ha')
              have hb' : ¬ (splitEquivC C (Fin 2) b).1 = u := hb
              simp only [this, false_and, hb', ↓reduceIte]
          · simp only [hu, ↓reduceIte]
            refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
            have ha' : rC a = u := (Finset.mem_filter.mp ha).2
            simp only [ha', hu, and_false, ↓reduceIte]
      _ = _ := by rw [Finset.sum_filter]
  rw [hL, hR]

variable {W X : Type} [Fintype W] [DecidableEq W]

variable (W) in
/-- `M ↦ M ⊗ 1_W`, with `W` placed next to the first attacker: `((A × W) × B)`. -/
def liftWC (M : Matrix (A × B) (A × B) ℂ) : Matrix ((A × W) × B) ((A × W) × B) ℂ :=
  Matrix.of fun x y => M (x.1.1, x.2) (y.1.1, y.2) * (1 : Matrix W W ℂ) x.1.2 y.1.2

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] in
theorem liftWC_sum_kron (s : Finset X) (P : X → Matrix A A ℂ) (Q : X → Matrix B B ℂ) :
    liftWC W (∑ x ∈ s, P x ⊗ₖ Q x) = ∑ x ∈ s, (P x ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ Q x := by
  ext ⟨⟨a, w⟩, b⟩ ⟨⟨a', w'⟩, b'⟩
  simp only [liftWC, Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- **Reindexing the verifier register** (the second step of `lem:monogamy`): an operator
`Σ_v N(v_C) ⊗ |v^z⟩⟨v^z|` that reads only the tested outcomes becomes, after
`stateEquivC`, `Σ_u (N(u) ⊗ 1_{V_{C̄}}) ⊗ |u^{z_C}⟩⟨u^{z_C}|`: the untested qubits are traced
against a complete basis. -/
theorem sum_kron_pureState_submatrix (N : (Fin C.card → Fin 2) → Matrix (A × B) (A × B) ℂ)
    (z : Fin m → Bool) :
    (∑ v, N (splitEquivC C (Fin 2) v).1 ⊗ₖ pureState (parallelBB84Vec z v)).submatrix
        (stateEquivC A B C).symm (stateEquivC A B C).symm =
      ∑ u, liftWC ({i // i ∉ C} → Fin 2) (N u) ⊗ₖ
        pureState (parallelBB84Vec (splitEquivC C Bool z).1 u) := by
  ext ⟨⟨⟨a, w⟩, b⟩, t⟩ ⟨⟨⟨a', w'⟩, b'⟩, t'⟩
  simp only [Matrix.submatrix_apply, stateEquivC_symm_apply, Matrix.sum_apply,
    kroneckerMap_apply, pureState, vecMulVec_apply, Pi.star_apply, liftWC, Matrix.of_apply]
  rw [← (splitEquivC C (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [parallelBB84Vec_eq_splitC C z, Equiv.apply_symm_apply, star_mul']
  have hc := sum_prodVec_qubitBasis_mul_star (fun i : {i // i ∉ C} => z i) w w'
  calc ∑ v2 : {i // i ∉ C} → Fin 2, N u (a, b) (a', b') *
        (parallelBB84Vec (splitEquivC C Bool z).1 u t *
            prodVec (fun i : {i // i ∉ C} => qubitBasis (z i) (v2 i)) w *
          (star (parallelBB84Vec (splitEquivC C Bool z).1 u t') *
            star (prodVec (fun i : {i // i ∉ C} => qubitBasis (z i) (v2 i)) w')))
      = N u (a, b) (a', b') * (parallelBB84Vec (splitEquivC C Bool z).1 u t *
          star (parallelBB84Vec (splitEquivC C Bool z).1 u t')) *
        ∑ v2 : {i // i ∉ C} → Fin 2, prodVec (fun i : {i // i ∉ C} => qubitBasis (z i) (v2 i)) w *
          star (prodVec (fun i : {i // i ∉ C} => qubitBasis (z i) (v2 i)) w') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [hc, Matrix.one_apply]
        ring

/-- `Re Tr(E ρ)` is invariant under a simultaneous relabelling of the indices. -/
theorem effectScore_submatrix_equivC {ι κ : Type} [Fintype ι] [Fintype κ]
    (E ρ : Matrix ι ι ℂ) (e : κ ≃ ι) :
    effectScore (E.submatrix e e) (ρ.submatrix e e) = effectScore E ρ := by
  rw [effectScore, effectScore, submatrix_mul_equiv]
  congr 1
  simp only [trace, diag, Matrix.submatrix_apply]
  exact e.sum_comp fun i => (E * ρ) i i

theorem trace_submatrix_equivC {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℂ)
    (e : κ ≃ ι) : trace (M.submatrix e e) = trace M := by
  simp only [trace, diag, Matrix.submatrix_apply]
  exact e.sum_comp fun i => M i i

/-- **The committed acceptance operator is TFKW's common-answer operator on the tested
qubits**, for the coarse-grained POVMs and with the untested verifier qubits given to the first
attacker. -/
theorem commitAcceptOp_submatrix {γ : ℝ} (hγ : 0 ≤ γ) (z : Fin m → Bool)
    (P : FinitePOVM A (Fin m → Fin 2)) (Q : FinitePOVM B (Fin m → Fin 2)) :
    (commitAcceptOp C γ z P Q).submatrix (stateEquivC A B C).symm (stateEquivC A B C).symm =
      sameAnswerBB84GuessOp (splitEquivC C Bool z).1
        (padPOVMC ({i // i ∉ C} → Fin 2) (restrictPOVMC C P)) (restrictPOVMC C Q)
        ⌊γ * C.card⌋₊ := by
  rw [commitAcceptOp]
  simp only [sum_acceptPairs_eq C hγ]
  rw [sum_kron_pureState_submatrix C (fun u0 => ∑ u ∈ Finset.univ.filter
    (fun u => hammingDist u0 u ≤ ⌊γ * C.card⌋₊),
      (restrictPOVMC C P).effect u ⊗ₖ (restrictPOVMC C Q).effect u) z]
  simp only [liftWC_sum_kron]
  rfl

theorem card_compl_subtypeC : Fintype.card {i // i ∉ C} = m - C.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

end Split

/-! ### Monogamy on the tested set -/

section Monogamy

variable (C : Finset (Fin m))

/-- **`lem:monogamy`, sum form.** For every density matrix on `(A × B) × V`, every `γ ≥ 0` and
every choice of decoder pairs `g z` for the basis strings, the committed acceptance probabilities
satisfy `Σ_z Tr(A_{C,z}(g z) ρ) ≤ 2^{m - |C|} |B_r| (1 + 1/√2)^{|C|}`, `r = ⌊γ|C|⌋`. -/
theorem commitTest_sum_le {γ : ℝ} (hγ : 0 ≤ γ)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (g : (Fin m → Bool) → ParallelDecoder A B m) :
    ∑ z, commitTest m C γ z (g z) ρ ≤
      2 ^ (m - C.card) * ((errorPatterns C.card ⌊γ * C.card⌋₊).card *
        (1 + (Real.sqrt 2)⁻¹) ^ C.card) := by
  set ρ' := ρ.submatrix (stateEquivC A B C).symm (stateEquivC A B C).symm
  have hρ' : ρ'.PosSemidef := hρ.submatrix _
  have hρ'1 : trace ρ' = 1 := by rw [trace_submatrix_equivC]; exact hρ1
  have key : ∀ z, commitTest m C γ z (g z) ρ =
      effectScore (sameAnswerBB84GuessOp (splitEquivC C Bool z).1
        (padPOVMC ({i // i ∉ C} → Fin 2) (restrictPOVMC C (g z).1)) (restrictPOVMC C (g z).2)
        ⌊γ * C.card⌋₊) ρ' := fun z => by
    rw [commitTest, ← effectScore_submatrix_equivC _ _ (stateEquivC A B C).symm,
      commitAcceptOp_submatrix C hγ]
  simp only [key]
  rw [← (splitEquivC C Bool).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ w : {i // i ∉ C} → Bool, ∑ θ : Fin C.card → Bool,
        effectScore (sameAnswerBB84GuessOp (splitEquivC C Bool ((splitEquivC C Bool).symm (θ, w))).1
          (padPOVMC ({i // i ∉ C} → Fin 2)
            (restrictPOVMC C (g ((splitEquivC C Bool).symm (θ, w))).1))
          (restrictPOVMC C (g ((splitEquivC C Bool).symm (θ, w))).2) ⌊γ * C.card⌋₊) ρ'
      ≤ ∑ _w : {i // i ∉ C} → Bool, (errorPatterns C.card ⌊γ * C.card⌋₊).card *
          (1 + (Real.sqrt 2)⁻¹) ^ C.card := Finset.sum_le_sum fun w _ => by
        simp only [Equiv.apply_symm_apply]
        exact sameAnswerBB84Score_sum_le hρ' hρ'1
          (fun θ => padPOVMC ({i // i ∉ C} → Fin 2)
            (restrictPOVMC C (g ((splitEquivC C Bool).symm (θ, w))).1))
          (fun θ => restrictPOVMC C (g ((splitEquivC C Bool).symm (θ, w))).2) _
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_bool, card_compl_subtypeC]
        push_cast
        ring

/-- **`lem:monogamy`** ([EFSS26, Lem. monogamy], general tested set `C` and `γ ≥ 0`): the
optimized committed scores `G_C(z, ρ)` satisfy `2^{-m} Σ_z G_C(z, ρ) ≤ |B_r| β^{|C|}` for every
density matrix, `r = ⌊γ|C|⌋` (TFKW's error-tolerant bound on the `|C|` tested qubits). -/
theorem isLabelGameBound_commitTest {γ : ℝ} (hγ : 0 ≤ γ) :
    IsLabelGameBound (commitTest (A := A) (B := B) m C γ)
      ((errorPatterns C.card ⌊γ * C.card⌋₊).card * beta ^ C.card) := by
  have hb : 0 ≤ beta := (half_lt_beta.le.trans' (by norm_num))
  refine IsLabelGameBound.of_forall (isDecoderTest_commitTest C γ)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _)) fun ρ hρ hρ1 g => ?_
  have hcm : C.card ≤ m := by simpa using C.card_le_univ
  have h := commitTest_sum_le C hγ hρ hρ1 g
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, beta_pow_eq]
  have h2 : (2 : ℝ) ^ m = 2 ^ (m - C.card) * 2 ^ C.card := by
    rw [← pow_add, Nat.sub_add_cancel hcm]
  push_cast
  rw [h2, div_le_iff₀ (by positivity)]
  calc ∑ z, commitTest m C γ z (g z) ρ ≤ _ := h
    _ = _ := by field_simp

end Monogamy

/-! ### `λ_γ` and the committed game family -/

/-- **`λ_γ = 2^{h₂(γ)} (1/2 + 1/(2√2))`** (`eq:lambda_gamma`), written with the binary entropy
in nats: `e^{h(γ)} β`. -/
noncomputable def lambdaGamma (γ : ℝ) : ℝ := Real.exp (Real.binEntropy γ) * beta

/-- The base-two form of `lambdaGamma`. -/
theorem lambdaGamma_eq_rpow (γ : ℝ) :
    lambdaGamma γ = (2 : ℝ) ^ (Real.binEntropy γ / Real.log 2) * beta := by
  rw [lambdaGamma, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

theorem lambdaGamma_nonneg (γ : ℝ) : 0 ≤ lambdaGamma γ :=
  mul_nonneg (Real.exp_pos _).le (half_lt_beta.le.trans' (by norm_num))

theorem lambdaGamma_zero : lambdaGamma 0 = beta := by
  simp [lambdaGamma]

/-- `λ_γ ≥ λ_0 = β` for `γ ∈ [0, 1]`. -/
theorem beta_le_lambdaGamma {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : beta ≤ lambdaGamma γ := by
  have hb : 0 ≤ beta := (half_lt_beta.le.trans' (by norm_num))
  have h := Real.binEntropy_nonneg hγ0 hγ1
  rw [lambdaGamma]
  nlinarith [Real.add_one_le_exp (Real.binEntropy γ)]

/-- **`λ_0^4 = (17 + 12√2)/64 > 1/2`** (used for `ε ≥ 2^{-k/4}` in `thm:main`). -/
theorem beta_pow_four : beta ^ 4 = (17 + 12 * Real.sqrt 2) / 64 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [beta_eq]
  ring_nf
  have h4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [h2]
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith [h2]
  rw [h4, h3, h2]
  ring

theorem half_lt_beta_pow_four : 1 / 2 < beta ^ 4 := by
  rw [beta_pow_four]
  have : (5 : ℝ) / 4 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- **`|B_r| β^c ≤ λ_γ^c`** for `0 ≤ γ ≤ 1/2` and `r = ⌊γ c⌋` (TFKW `eq:error`). -/
theorem card_errorPatterns_mul_beta_pow_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2) (c : ℕ) :
    ((errorPatterns c ⌊γ * c⌋₊).card : ℝ) * beta ^ c ≤ lambdaGamma γ ^ c := by
  have hb : 0 ≤ beta := (half_lt_beta.le.trans' (by norm_num))
  rcases hγ0.eq_or_lt with h0 | hpos
  · subst h0
    simp [errorPatterns_zero, lambdaGamma_zero]
  · have h := card_errorPatterns_le_exp_binEntropy hpos hγ (r := ⌊γ * c⌋₊) (n := c)
      (Nat.floor_le (mul_nonneg hγ0 (Nat.cast_nonneg _)))
    rw [lambdaGamma, mul_pow, ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg hb _)

variable (m) in
/-- **The test of a branch with announced commitments `C_A`, `C_B`** (`eq:H`): the committed
test on `C_A` if the commitments agree and `|C_A| ≥ k`, and `0` otherwise (rejected before the
final measurements). -/
noncomputable def committedTest (k : ℕ) (γ : ℝ) (CA CB : Finset (Fin m)) (z : Fin m → Bool)
    (d : ParallelDecoder A B m)
    (ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ) : ℝ :=
  open Classical in
  if CA = CB ∧ k ≤ CA.card then commitTest m CA γ z d ρ else 0

theorem isDecoderTest_committedTest (k : ℕ) (γ : ℝ) (CA CB : Finset (Fin m))
    (z : Fin m → Bool) : IsDecoderTest (committedTest (A := A) (B := B) m k γ CA CB z) := by
  classical
  intro d
  by_cases h : CA = CB ∧ k ≤ CA.card
  · exact ⟨_, isEffect_commitAcceptOp CA γ z d.1 d.2, fun ρ => by
      rw [committedTest, ite_eq_left_of_eq_true _ _ (eq_true h)]
      rfl⟩
  · refine ⟨0, ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩, fun ρ => ?_⟩
    rw [committedTest, ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [effectScore, Matrix.zero_mul, trace_zero, Complex.zero_re]

/-- **The committed label-game bound** (`lem:monogamy` with `eq:mean`): for `0 ≤ γ ≤ 1/2` and
`λ_γ ≤ 1`, every branch test has label-game bound `ε = λ_γ^k`: admissible branches have
`|C| ≥ k`, so `|B_r| β^{|C|} ≤ λ_γ^{|C|} ≤ λ_γ^k`; rejected branches score `0`. -/
theorem isLabelGameBound_committedTest {k : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hlam : lambdaGamma γ ≤ 1) (CA CB : Finset (Fin m)) :
    IsLabelGameBound (committedTest (A := A) (B := B) m k γ CA CB) (lambdaGamma γ ^ k) := by
  classical
  by_cases h : CA = CB ∧ k ≤ CA.card
  · have he : committedTest (A := A) (B := B) m k γ CA CB = commitTest m CA γ := by
      funext z d ρ
      rw [committedTest, ite_eq_left_of_eq_true _ _ (eq_true h)]
    rw [he]
    refine (isLabelGameBound_commitTest CA hγ0).mono ?_
    exact (card_errorPatterns_mul_beta_pow_le hγ0 hγ _).trans
      (pow_le_pow_of_le_one (lambdaGamma_nonneg γ) hlam h.2)
  · refine IsLabelGameBound.of_forall (isDecoderTest_committedTest k γ CA CB)
      (pow_nonneg (lambdaGamma_nonneg γ) _) fun ρ _ _ g => ?_
    simp only [committedTest, ite_eq_right_of_eq_false _ _ (eq_false h), Finset.sum_const_zero,
      zero_div]
    exact pow_nonneg (lambdaGamma_nonneg γ) _

end NLQC.Core.CommittedBB84
