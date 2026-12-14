module

public import NLQC.Core.PBT.PortBasedCovariance
public import NLQC.Core.Protocols.Teleportation
public import NLQC.Core.Protocols.ErrorBasisPi
public import NLQC.Core.Protocols.Suffix

@[expose] public section

/-!
# The Beigi–König LOSCC protocol from port-based teleportation
-/

namespace NLQC.Core.PortBased

open Matrix NLQC NLQC.Math ClassicalCommunication
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Port selection -/

section Select

variable {γ : Type} [Fintype γ] [DecidableEq γ] {N : ℕ}

/-- Port `i` and, labelled by `i`, the other ports. -/
def portSel (i : Fin N) (m : Fin N → γ) : γ × (Σ j : Fin N, Rest γ N j) := (m i, ⟨i, rest i m⟩)

omit [Fintype γ] [DecidableEq γ] in
theorem portSel_injective (i : Fin N) : Function.Injective (portSel (γ := γ) i) := by
  intro m m' h
  simp only [portSel, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  rw [← join_rest i m, ← join_rest i m', h.1, h.2]

/-- **Port selection**: keep port `i`; the other ports go to the environment. -/
def portSelect (i : Fin N) : Matrix (γ × (Σ j : Fin N, Rest γ N j)) (Fin N → γ) ℂ :=
  of fun p m => if p = portSel i m then 1 else 0

omit [Fintype γ] in
theorem portSelect_apply_self (i : Fin N) (c : γ) (w : Rest γ N i) (m : Fin N → γ) :
    portSelect i (c, ⟨i, w⟩) m = if m = join i c w then 1 else 0 := by
  simp only [portSelect, portSel, of_apply, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq,
    true_and, join_eq_iff]
  congr 1
  exact propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

omit [Fintype γ] in
theorem portSelect_apply_of_ne {i j : Fin N} (h : j ≠ i) (c : γ) (w : Rest γ N j)
    (m : Fin N → γ) : portSelect i (c, ⟨j, w⟩) m = 0 := by
  simp only [portSelect, of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro h'
  simp only [portSel, Prod.mk.injEq, Sigma.mk.inj_iff] at h'
  exact h h'.2.1

theorem isIsometry_portSelect (i : Fin N) : IsIsometry (portSelect (γ := γ) i) := by
  unfold IsIsometry
  ext m m'
  simp only [Matrix.mul_apply, conjTranspose_apply, portSelect, of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.one_apply, (portSel_injective i).eq_iff]

end Select

/-! ### The local operations -/

variable {α β S : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype S] [DecidableEq S] {N : ℕ}

/-- Alice's registers: her input `a`, her half `b'` of `Φ_β` and her port halves `P`, regrouped
as the input `(a, b')` of port-based teleportation of `α × β` and the ports. -/
abbrev bkAliceEquiv (α β : Type) (N : ℕ) :
    α × (β × (Fin N → α × β)) ≃ Alice (α × β) N :=
  (Equiv.prodAssoc α β (Fin N → α × β)).symm

/-- **Alice's measurement** (step 1(b)): the port-based teleportation POVM `{Eᵢ}` on her input,
her half of `Φ_β` and her port halves, with Kraus operators `⟨y|√Eᵢ` (outcome `(i, y)`). -/
noncomputable def bkKrausA (E : Fin N → Matrix (Alice (α × β) N) (Alice (α × β) N) ℂ)
    (x : Fin N × Alice (α × β) N) : Matrix (Unit × Unit) (α × (β × (Fin N → α × β))) ℂ :=
  of fun _ q => msqrt (E x.1) x.2 (bkAliceEquiv α β N q)

theorem bkKrausA_normalized {E : Fin N → Matrix (Alice (α × β) N) (Alice (α × β) N) ℂ}
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    ∑ x, ∑ _e : Unit, (bkKrausA E x)ᴴ * bkKrausA E x = 1 := by
  ext q q'
  calc (∑ x, ∑ _e : Unit, (bkKrausA E x)ᴴ * bkKrausA E x) q q'
      = ∑ i, ∑ y, star (msqrt (E i) y (bkAliceEquiv α β N q)) *
          msqrt (E i) y (bkAliceEquiv α β N q') := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_unique, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
          bkKrausA, of_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
        simp
    _ = ∑ i, E i (bkAliceEquiv α β N q) (bkAliceEquiv α β N q') := by
        simp only [sum_star_msqrt_mul (hE _)]
    _ = (1 : Matrix _ _ ℂ) q q' := by
        have h := congrFun (congrFun hsum (bkAliceEquiv α β N q)) (bkAliceEquiv α β N q')
        simp only [Matrix.sum_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
        rw [h, Matrix.one_apply]

/-- Bob's port operation `G_t = U (𝟙 ⊗ W_t†)` (step 1(c)). -/
noncomputable def bkGate (E₁ : UnitaryErrorBasis β S) (U : Matrix (α × β) (α × β) ℂ) (t : S) :
    Matrix (α × β) (α × β) ℂ :=
  U * ((1 : Matrix α α ℂ) ⊗ₖ (E₁.W t)ᴴ)

/-- The twist `V_t = 𝟙 ⊗ W_t` left by Bob's uncorrected teleportation (step 1(a)). -/
def bkTwist (E₁ : UnitaryErrorBasis β S) (t : S) : Matrix (α × β) (α × β) ℂ :=
  (1 : Matrix α α ℂ) ⊗ₖ E₁.W t

theorem bkTwist_mem (E₁ : UnitaryErrorBasis β S) (t : S) :
    bkTwist (α := α) E₁ t ∈ unitaryGroup (α × β) ℂ :=
  kronecker_mem_unitaryGroup (one_mem _) (E₁.mem t)

theorem bkGate_mem (E₁ : UnitaryErrorBasis β S) {U : Matrix (α × β) (α × β) ℂ}
    (hU : U ∈ unitaryGroup (α × β) ℂ) (t : S) : bkGate E₁ U t ∈ unitaryGroup (α × β) ℂ :=
  mul_mem hU (kronecker_mem_unitaryGroup (one_mem _)
    (by rw [← star_eq_conjTranspose]; exact Unitary.star_mem (E₁.mem t)))

/-- **Bob's operations** (steps 1(a) and 1(c) before the second teleportation): the Bell
measurement `⟨β_t|` of his input `b` and his half `b'` of `Φ_β`, then `G_t` on every port. He
keeps the `B`-parts `k` and sends the `A`-parts `m` of the ports. -/
noncomputable def bkKrausB (E₁ : UnitaryErrorBasis β S) (U : Matrix (α × β) (α × β) ℂ) (t : S) :
    Matrix ((Fin N → β) × (Fin N → α)) (β × (β × (Fin N → α × β))) ℂ :=
  of fun p q => E₁.W t q.2.1 q.1 * invSqrtCard β * ∏ j, bkGate E₁ U t (p.2 j, p.1 j) (q.2.2 j)

theorem sum_prod_star_mul_unitary {G : Matrix (α × β) (α × β) ℂ}
    (hG : G ∈ unitaryGroup (α × β) ℂ) (P P' : Fin N → α × β) :
    ∑ p : (Fin N → β) × (Fin N → α), ∏ j, star (G (p.2 j, p.1 j) (P j)) * G (p.2 j, p.1 j) (P' j)
      = if P = P' then 1 else 0 := by
  rw [Fintype.sum_prod_type,
    sum_sum_prod_pi fun j b a => star (G (a, b) (P j)) * G (a, b) (P' j)]
  have h : ∀ j, ∑ b, ∑ a, star (G (a, b) (P j)) * G (a, b) (P' j) =
      if P j = P' j then 1 else 0 := fun j => by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (fun a b => star (G (a, b) (P j)) *
      G (a, b) (P' j)), sum_star_mul_unitary hG]
  simp only [h, Finset.prod_boole, Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem bkKrausB_normalized [Nonempty β] (E₁ : UnitaryErrorBasis β S)
    {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ unitaryGroup (α × β) ℂ) :
    ∑ t, ∑ _e : Unit, (bkKrausB (N := N) E₁ U t)ᴴ * bkKrausB E₁ U t = 1 := by
  ext q q'
  simp only [Fintype.sum_unique, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, bkKrausB,
    of_apply, star_mul', star_prod, star_invSqrtCard]
  have e : ∀ t, ∑ p : (Fin N → β) × (Fin N → α),
      star (E₁.W t q.2.1 q.1) * invSqrtCard β *
        (∏ j, star (bkGate E₁ U t (p.2 j, p.1 j) (q.2.2 j))) *
        (E₁.W t q'.2.1 q'.1 * invSqrtCard β * ∏ j, bkGate E₁ U t (p.2 j, p.1 j) (q'.2.2 j)) =
      star (E₁.W t q.2.1 q.1) * E₁.W t q'.2.1 q'.1 * (invSqrtCard β : ℂ) ^ 2 *
        (if q.2.2 = q'.2.2 then 1 else 0) := fun t => by
    rw [← sum_prod_star_mul_unitary (bkGate_mem E₁ hU t), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp only [e, ← Finset.sum_mul]
  have hc := E₁.complete q'.2.1 q'.1 q.2.1 q.1
  rw [show ∑ t, star (E₁.W t q.2.1 q.1) * E₁.W t q'.2.1 q'.1 =
    ∑ t, E₁.W t q'.2.1 q'.1 * star (E₁.W t q.2.1 q.1) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, hc]
  have h1 := invSqrtCard_sq_complex (A := β)
  obtain ⟨q₁, q₂, P⟩ := q
  obtain ⟨q₁', q₂', P'⟩ := q'
  simp only [Matrix.one_apply, Prod.mk.injEq]
  rcases eq_or_ne q₂' q₂ with rfl | ha <;> rcases eq_or_ne q₁' q₁ with rfl | hb <;>
    rcases eq_or_ne P P' with rfl | hc <;>
    simp_all [mul_comm (Fintype.card β : ℂ), Ne.symm]

/-! ### The protocol -/

variable [Nonempty α] [Nonempty β]

/-- `π_N(U)` before the second teleportation layer: Bob sends the `A`-parts `m` of the ports to
Alice as a quantum message. Resource `Φ_β ⊗ Φ_{α×β}^{⊗N}`; the decoders keep port `i`. -/
noncomputable def bkInner (E : Fin N → Matrix (Alice (α × β) N) (Alice (α × β) N) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) (E₁ : UnitaryErrorBasis β S)
    {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ unitaryGroup (α × β) ℂ) :
    FiniteClassicalProtocol α β (β × (Fin N → α × β)) (β × (Fin N → α × β)) Unit (Fin N → β)
      Unit (Fin N → α) (Fin N × Alice (α × β) N) S Unit Unit α β (Σ j : Fin N, Rest α N j)
      (Σ j : Fin N, Rest β N j) where
  resource := prodResource (maxEntangled β) (maxEntangled (Fin N → α × β))
  resource_unit := isUnitVector_prodResource isUnitVector_maxEntangled'
    isUnitVector_maxEntangled'
  instrumentA := ⟨fun x _ => bkKrausA E x, bkKrausA_normalized hE hsum⟩
  instrumentB := ⟨fun t _ => bkKrausB E₁ U t, bkKrausB_normalized E₁ hU⟩
  decA x _ := (portSelect x.1).submatrix (Equiv.refl _) (Equiv.punitProd (Fin N → α))
  decB x _ := (portSelect x.1).submatrix (Equiv.refl _) (Equiv.prodPUnit (Fin N → β))
  decA_isometry x _ := (isIsometry_portSelect x.1).submatrix_equiv _ _
  decB_isometry x _ := (isIsometry_portSelect x.1).submatrix_equiv _ _

variable {E : Fin N → Matrix (Alice (α × β) N) (Alice (α × β) N) ℂ}
  {hE : ∀ i, (E i).PosSemidef} {hsum : ∑ i, E i = 1} {E₁ : UnitaryErrorBasis β S}
  {U : Matrix (α × β) (α × β) ℂ} {hU : U ∈ unitaryGroup (α × β) ℂ}

/-- The branch amplitudes of `bkInner`, before the decoders are evaluated. -/
theorem bkInner_branchAmplitude_apply (x : Fin N × Alice (α × β) N) (t : S)
    (o : (α × (Σ j : Fin N, Rest α N j)) × (β × (Σ j : Fin N, Rest β N j))) (q : α × β) :
    (bkInner E hE hsum E₁ hU).branchAmplitude x t () () o q =
      ∑ m : Fin N → α, ∑ k : Fin N → β, portSelect x.1 o.1 m * portSelect x.1 o.2 k *
        ((invSqrtCard β : ℂ) * invSqrtCard (Fin N → α × β) * ∑ b', ∑ P : Fin N → α × β,
          msqrt (E x.1) x.2 ((q.1, b'), P) *
            (E₁.W t b' q.2 * invSqrtCard β * ∏ j, bkGate E₁ U t (m j, k j) (P j))) := by
  rw [FiniteClassicalProtocol.branchAmplitude, globalIsometry_entry]
  simp only [bkInner, Fintype.sum_unique, submatrix_apply, Equiv.refl_apply,
    Equiv.punitProd_apply, Equiv.prodPUnit_apply, prodResource, maxEntangled,
    Fintype.sum_prod_type, bkKrausA, bkKrausB, of_apply]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_eq_single b' (fun c _ hc => by simp [Ne.symm hc]) (by simp),
    Finset.sum_eq_single P (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [↓reduceIte, bkAliceEquiv, Equiv.prodAssoc_symm_apply]
  ring

omit [Nonempty α] [Nonempty β] in
theorem invSqrtCard_fun_complex (γ : Type) [Fintype γ] [DecidableEq γ] :
    (invSqrtCard (Fin N → γ) : ℂ) = (((√((Fintype.card γ : ℝ) ^ N))⁻¹ : ℝ) : ℂ) := by
  simp only [invSqrtCard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Zip the other ports of the two halves. -/
def restZip (i : Fin N) : Rest α N i × Rest β N i ≃ Rest (α × β) N i :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => α) (fun _ => β)).symm

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α] [Nonempty β] in
theorem join_restZip (i : Fin N) (a : α) (b : β) (wa : Rest α N i) (wb : Rest β N i)
    (j : Fin N) : join i (a, b) (restZip i (wa, wb)) j = (join i a wa j, join i b wb j) := by
  by_cases h : j = i
  · subst h; simp [join_apply_self]
  · simp [join_apply_of_ne _ _ _ h, restZip, Equiv.arrowProdEquivProdArrow]

omit [Nonempty α] [Nonempty β] in
/-- The entries of `G (krausOp E i w y) V_t`. -/
theorem gate_mul_krausOp_mul_twist_apply (G : Matrix (α × β) (α × β) ℂ) (i : Fin N)
    (w : Rest (α × β) N i) (y : Alice (α × β) N) (t : S) (o q : α × β) :
    (G * krausOp E i w y * bkTwist (α := α) E₁ t) o q =
      (((√((Fintype.card (α × β) : ℝ) ^ N))⁻¹ : ℝ) : ℂ) * ∑ b', E₁.W t b' q.2 *
        ∑ x, G o x * msqrt (E i) y ((q.1, b'), join i x w) := by
  simp only [Matrix.mul_apply, krausOp, stine, of_apply, bkTwist, kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1 (fun c _ hc => by simp [hc]) (by simp)]
  simp only [↓reduceIte, one_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **The slices of `bkInner`**: in the environment block of port `i`, the branch `(i, y)`, `t`
is `|β|⁻¹ (U V_t†)(krausOp E i w' y) V_t`, mixed over `w'` by the unitary `G_t^{⊗(N-1)}` that
Bob applied to the discarded ports. -/
theorem bkInner_branchAmplitude_slice (i : Fin N) (y : Alice (α × β) N) (t : S) (ao : α)
    (bo : β) (wa : Rest α N i) (wb : Rest β N i) (a : α) (b : β) :
    (bkInner E hE hsum E₁ hU).branchAmplitude (i, y) t () () ((ao, ⟨i, wa⟩), (bo, ⟨i, wb⟩))
      (a, b) = (invSqrtCard β : ℂ) ^ 2 * ∑ w' : Rest (α × β) N i,
        restPow (bkGate E₁ U t) i (restZip i (wa, wb)) w' *
          (bkGate E₁ U t * krausOp E i w' y * bkTwist (α := α) E₁ t) (ao, bo) (a, b) := by
  set G := bkGate E₁ U t
  set s : ℂ := (((√((Fintype.card (α × β) : ℝ) ^ N))⁻¹ : ℝ) : ℂ) with hs
  rw [bkInner_branchAmplitude_apply]
  simp only [portSelect_apply_self]
  rw [Finset.sum_eq_single (join i ao wa) (fun c _ hc => by simp [hc]) (by simp),
    Finset.sum_eq_single (join i bo wb) (fun c _ hc => by simp [hc]) (by simp)]
  simp only [↓reduceIte, one_mul, gate_mul_krausOp_mul_twist_apply, invSqrtCard_fun_complex]
  have hJ : ∀ (x : α × β) (w' : Rest (α × β) N i),
      restPow G i (restZip i (wa, wb)) w' * G (ao, bo) x =
        ∏ j, G (join i ao wa j, join i bo wb j) (join i x w' j) := fun x w' => by
    rw [prod_eq_mul_prod_ne i, join_apply_self, join_apply_self, join_apply_self, mul_comm]
    congr 1
    simp only [restPow, kroneckerPi_apply]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [join_apply_of_ne _ _ _ m.2, join_apply_of_ne _ _ _ m.2, join_apply_of_ne _ _ _ m.2]
    rfl
  have key : ∀ b', ∑ w' : Rest (α × β) N i, restPow G i (restZip i (wa, wb)) w' *
      ∑ x, G (ao, bo) x * msqrt (E i) y ((a, b'), join i x w') =
      ∑ P : Fin N → α × β, (∏ j, G (join i ao wa j, join i bo wb j) (P j)) *
        msqrt (E i) y ((a, b'), P) := fun b' => by
    rw [← sum_join i]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w' _ => ?_
    rw [← hJ, mul_assoc]
  calc (invSqrtCard β : ℂ) * s * ∑ b', ∑ P : Fin N → α × β, msqrt (E i) y ((a, b'), P) *
        (E₁.W t b' b * invSqrtCard β * ∏ j, G (join i ao wa j, join i bo wb j) (P j))
      = (invSqrtCard β : ℂ) ^ 2 * (s * ∑ b', E₁.W t b' b *
          ∑ P : Fin N → α × β, (∏ j, G (join i ao wa j, join i bo wb j) (P j)) *
            msqrt (E i) y ((a, b'), P)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun P _ => ?_
        ring
    _ = _ := by
        simp only [← key, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun b' _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hs]
        ring

theorem bkInner_branchAmplitude_of_ne_left {i j : Fin N} (h : j ≠ i) (y : Alice (α × β) N)
    (t : S) (ao : α) (wa : Rest α N j) (o₂ : β × (Σ j : Fin N, Rest β N j)) (q : α × β) :
    (bkInner E hE hsum E₁ hU).branchAmplitude (i, y) t () () ((ao, ⟨j, wa⟩), o₂) q = 0 := by
  rw [bkInner_branchAmplitude_apply]
  simp [portSelect_apply_of_ne h]

theorem bkInner_branchAmplitude_of_ne_right {i j : Fin N} (h : j ≠ i) (y : Alice (α × β) N)
    (t : S) (o₁ : α × (Σ j : Fin N, Rest α N j)) (bo : β) (wb : Rest β N j) (q : α × β) :
    (bkInner E hE hsum E₁ hU).branchAmplitude (i, y) t () () (o₁, (bo, ⟨j, wb⟩)) q = 0 := by
  rw [bkInner_branchAmplitude_apply]
  simp [portSelect_apply_of_ne h]

/-- The Kraus operator of `bkInner` at environment `e`, branch `x`, `t`. -/
noncomputable def bkInnerKraus (P : FiniteClassicalProtocol α β (β × (Fin N → α × β))
      (β × (Fin N → α × β)) Unit (Fin N → β) Unit (Fin N → α) (Fin N × Alice (α × β) N) S Unit
      Unit α β (Σ j : Fin N, Rest α N j) (Σ j : Fin N, Rest β N j))
    (x : Fin N × Alice (α × β) N) (t : S)
    (e : (Σ j : Fin N, Rest α N j) × (Σ j : Fin N, Rest β N j)) : Matrix (α × β) (α × β) ℂ :=
  of fun o q => P.branchAmplitude x t () () ((o.1, e.1), (o.2, e.2)) q

theorem bkInnerKraus_slice (i : Fin N) (y : Alice (α × β) N) (t : S) (wa : Rest α N i)
    (wb : Rest β N i) :
    bkInnerKraus (bkInner E hE hsum E₁ hU) (i, y) t (⟨i, wa⟩, ⟨i, wb⟩) =
      ∑ w', restPow (bkGate E₁ U t) i (restZip i (wa, wb)) w' •
        ((invSqrtCard β : ℂ) ^ 2 • (bkGate E₁ U t * krausOp E i w' y * bkTwist E₁ t)) := by
  ext ⟨ao, bo⟩ ⟨a, b⟩
  simp only [bkInnerKraus, of_apply, bkInner_branchAmplitude_slice, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  ring

/-- **The channel of one branch of `bkInner`**: `|β|⁻² ∑_{w} Ad_{G_t K_{i,w,y} V_t}`. -/
theorem channelOf_bkInner_branch (i : Fin N) (y : Alice (α × β) N) (t : S)
    (X : Matrix (α × β) (α × β) ℂ) :
    channelOf (((bkInner E hE hsum E₁ hU).branchAmplitude (i, y) t () ()).submatrix
        (outputRegroup α β (Σ j : Fin N, Rest α N j) (Σ j : Fin N, Rest β N j)) id) X =
      ∑ w : Rest (α × β) N i,
        ((invSqrtCard β : ℂ) ^ 2 • (bkGate E₁ U t * krausOp E i w y * bkTwist E₁ t)) * X *
          ((invSqrtCard β : ℂ) ^ 2 • (bkGate E₁ U t * krausOp E i w y * bkTwist E₁ t))ᴴ := by
  set P := bkInner E hE hsum E₁ hU
  rw [channelOf_eq_krausSum, krausSum_apply]
  change ∑ e, bkInnerKraus P (i, y) t e * X * (bkInnerKraus P (i, y) t e)ᴴ = _
  have h0l : ∀ (j : Fin N), j ≠ i → ∀ (wa : Rest α N j) (e₂ : Σ j : Fin N, Rest β N j),
      bkInnerKraus P (i, y) t (⟨j, wa⟩, e₂) = 0 := fun j hj wa e₂ => by
    ext o q
    exact bkInner_branchAmplitude_of_ne_left hj y t o.1 wa (o.2, e₂) q
  have h0r : ∀ (wa : Rest α N i) (j : Fin N), j ≠ i → ∀ (wb : Rest β N j),
      bkInnerKraus P (i, y) t (⟨i, wa⟩, ⟨j, wb⟩) = 0 := fun wa j hj wb => by
    ext o q
    exact bkInner_branchAmplitude_of_ne_right hj y t (o.1, ⟨i, wa⟩) o.2 wb q
  rw [Fintype.sum_prod_type, Fintype.sum_sigma,
    Finset.sum_eq_single i (fun j _ hj => by simp [h0l j hj]) (by simp)]
  simp only [Fintype.sum_sigma]
  rw [show (∑ wa : Rest α N i, ∑ j : Fin N, ∑ wb : Rest β N j,
      bkInnerKraus P (i, y) t (⟨i, wa⟩, ⟨j, wb⟩) * X *
        (bkInnerKraus P (i, y) t (⟨i, wa⟩, ⟨j, wb⟩))ᴴ) =
      ∑ wa : Rest α N i, ∑ wb : Rest β N i, bkInnerKraus P (i, y) t (⟨i, wa⟩, ⟨i, wb⟩) * X *
        (bkInnerKraus P (i, y) t (⟨i, wa⟩, ⟨i, wb⟩))ᴴ from
    Finset.sum_congr rfl fun wa _ =>
      Finset.sum_eq_single i (fun j _ hj => by simp [h0r wa j hj]) (by simp)]
  rw [← Fintype.sum_prod_type', ← (restZip (α := α) (β := β) i).symm.sum_comp]
  have hV : restPow (bkGate E₁ U t) i ∈ unitaryGroup (Rest (α × β) N i) ℂ :=
    kroneckerPi_mem_unitaryGroup fun _ => bkGate_mem E₁ hU t
  refine sum_mul_mul_conjTranspose_eq_of_mix _ _ hV (fun w => ?_) X
  rw [bkInnerKraus_slice, Prod.mk.eta, Equiv.apply_symm_apply]

omit [DecidableEq β] [Nonempty α] in
theorem invSqrtCard_sq_mul_star :
    (invSqrtCard β : ℂ) ^ 2 * star ((invSqrtCard β : ℂ) ^ 2) = ((Fintype.card β : ℂ) ^ 2)⁻¹ := by
  have h' : (invSqrtCard β : ℂ) ^ 2 = (Fintype.card β : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (invSqrtCard_sq_complex (A := β))
  rw [star_pow, star_invSqrtCard, ← pow_two, h', inv_pow]

/-- **The channel of `π_N(U)` with a quantum message**: the uniform mixture over Bob's outcome
`t` of `Ad_{U (𝟙 ⊗ W_t†)} ∘ 𝓔 ∘ Ad_{𝟙 ⊗ W_t}`, `𝓔 = channel E` (port-based teleportation of
`α × β`). -/
theorem operationalChannel_bkInner :
    (bkInner E hE hsum E₁ hU).operationalChannel =
      ((Fintype.card β : ℂ) ^ 2)⁻¹ • ∑ t, (adConj (bkGate E₁ U t)).comp
        ((channel E).comp (adConj (bkTwist E₁ t))) := by
  apply LinearMap.ext
  intro X
  have hsm : ∀ A : Matrix (α × β) (α × β) ℂ, ((invSqrtCard β : ℂ) ^ 2 • A) * X *
      ((invSqrtCard β : ℂ) ^ 2 • A)ᴴ = ((Fintype.card β : ℂ) ^ 2)⁻¹ • (A * X * Aᴴ) := fun A => by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      invSqrtCard_sq_mul_star]
  set f : S → (i : Fin N) → Rest (α × β) N i → Alice (α × β) N → Matrix (α × β) (α × β) ℂ :=
    fun t i w y => ((Fintype.card β : ℂ) ^ 2)⁻¹ •
      ((bkGate E₁ U t * krausOp E i w y * bkTwist E₁ t) * X *
        (bkGate E₁ U t * krausOp E i w y * bkTwist E₁ t)ᴴ) with hf
  calc (bkInner E hE hsum E₁ hU).operationalChannel X
      = ∑ i, ∑ y, ∑ t, ∑ w : Rest (α × β) N i, f t i w y := by
        simp only [FiniteClassicalProtocol.operationalChannel, LinearMap.sum_apply,
          Fintype.sum_unique, PUnit.default_eq_unit]
        rw [Fintype.sum_prod_type]
        simp only [channelOf_bkInner_branch, hsm, hf]
    _ = ∑ i, ∑ t, ∑ w : Rest (α × β) N i, ∑ y, f t i w y :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ t, ∑ i, ∑ w : Rest (α × β) N i, ∑ y, f t i w y := Finset.sum_comm
    _ = _ := by
        simp only [hf, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          adConj_apply, channel_eq_sum_krausOp, Matrix.mul_sum, Matrix.sum_mul,
          conjTranspose_mul, Matrix.mul_assoc, Finset.smul_sum, Fintype.sum_prod_type]

/-- **Beigi–König's protocol `π_N(U)`** as an actual LOSCC protocol (`Unit` messages): the
`A`-parts of the ports are teleported port by port (`E₂.pi (Fin N)`), Alice corrects them and
keeps port `i`. Resource `Φ_{α}^{⊗N} ⊗ Φ_β ⊗ Φ_{α×β}^{⊗N}`. -/
noncomputable def bkProtocol {S₂ : Type} [Fintype S₂] [DecidableEq S₂]
    (E : Fin N → Matrix (Alice (α × β) N) (Alice (α × β) N) ℂ) (hE : ∀ i, (E i).PosSemidef)
    (hsum : ∑ i, E i = 1) (E₁ : UnitaryErrorBasis β S) (E₂ : UnitaryErrorBasis α S₂)
    {U : Matrix (α × β) (α × β) ℂ} (hU : U ∈ unitaryGroup (α × β) ℂ) :=
  teleport UnitaryErrorBasis.unit (E₂.pi (Fin N)) (bkInner E hE hsum E₁ hU)

variable {S₂ : Type} [Fintype S₂] [DecidableEq S₂] {E₂ : UnitaryErrorBasis α S₂}

/-- **The channel of `π_N(U)`**, for arbitrary finite references: the mixture over `t` of
`Ad_{U(𝟙 ⊗ W_t†)} ∘ 𝓔 ∘ Ad_{𝟙 ⊗ W_t}`. -/
theorem operationalChannel_bkProtocol :
    (bkProtocol E hE hsum E₁ E₂ hU).operationalChannel =
      ((Fintype.card β : ℂ) ^ 2)⁻¹ • ∑ t, (adConj (bkGate E₁ U t)).comp
        ((channel E).comp (adConj (bkTwist E₁ t))) := by
  rw [bkProtocol, operationalChannel_teleport, operationalChannel_bkInner]

omit [Nonempty α] [Nonempty β] in
theorem bkGate_mul_bkTwist (t : S) : bkGate E₁ U t * bkTwist E₁ t = U := by
  rw [bkGate, bkTwist, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    show (E₁.W t)ᴴ * E₁.W t = 1 by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (E₁.mem t),
    one_kronecker_one, Matrix.mul_one]

/-- **The error of `π_N(U)` is at most that of port-based teleportation**, for every POVM `E`
and every unitary `U`. -/
theorem diamondError_bkProtocol_le :
    diamondError (bkProtocol E hE hsum E₁ E₂ hU).operationalChannel (adConj U) ≤
      diamondError (channel E) (adConj (1 : Matrix (α × β) (α × β) ℂ)) := by
  have hS : (Fintype.card S : ℂ) = (Fintype.card β : ℂ) ^ 2 := card_errorBasis E₁
  have hb : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set c : ℂ := ((Fintype.card β : ℂ) ^ 2)⁻¹ with hc
  have hU' : adConj U = c • ∑ t, (adConj (bkGate E₁ U t)).comp
      ((adConj (1 : Matrix (α × β) (α × β) ℂ)).comp (adConj (bkTwist E₁ t))) := by
    have h1 : ∀ t, (adConj (bkGate E₁ U t)).comp
        ((adConj (1 : Matrix (α × β) (α × β) ℂ)).comp (adConj (bkTwist E₁ t))) = adConj U :=
      fun t => by
        rw [adConj_comp_adConj, adConj_comp_adConj, Matrix.one_mul, bkGate_mul_bkTwist]
    simp only [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      hS, hc, inv_mul_cancel₀ (pow_ne_zero 2 hb), one_smul]
  have key : ∀ A B : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix (α × β) (α × β) ℂ,
      c • A - c • B = c • (A - B) := fun A B => (smul_sub c A B).symm
  rw [operationalChannel_bkProtocol, ← hc, hU', diamondError, diamondError]
  erw [key]
  rw [← Finset.sum_sub_distrib]
  simp only [← LinearMap.comp_sub, ← LinearMap.sub_comp]
  rw [diamondNorm_smul]
  have hterm : ∀ t, diamondNorm ((adConj (bkGate E₁ U t)).comp ((channel E -
      adConj (1 : Matrix (α × β) (α × β) ℂ)).comp (adConj (bkTwist E₁ t)))) ≤
        diamondNorm (channel E - adConj (1 : Matrix (α × β) (α × β) ℂ)) := fun t =>
    (diamondNorm_channel_comp_le (isChannel_adConj (SharedMeasurement.isIsometry_of_mem_unitaryGroup
      (bkGate_mem E₁ hU t))) _).trans (diamondNorm_comp_channel_le (isChannel_adConj
        (SharedMeasurement.isIsometry_of_mem_unitaryGroup (bkTwist_mem E₁ t))) _)
  have hsumle := (diamondNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun t _ => hterm t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumle
  have hnc : ‖c‖ * Fintype.card S = 1 := by
    have : (Fintype.card S : ℝ) = (Fintype.card β : ℝ) ^ 2 := by exact_mod_cast hS
    rw [hc, norm_inv, norm_pow, Complex.norm_natCast, this,
      inv_mul_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hb))]
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  calc ‖c‖ * diamondNorm (∑ t, (adConj (bkGate E₁ U t)).comp ((channel E -
        adConj (1 : Matrix (α × β) (α × β) ℂ)).comp (adConj (bkTwist E₁ t)))) / 2
      ≤ ‖c‖ * (Fintype.card S * diamondNorm (channel E - adConj 1)) / 2 := by gcongr
    _ = diamondNorm (channel E - adConj 1) / 2 := by rw [← mul_assoc, hnc, one_mul]

/-- **Resource**: Schmidt rank at most `|α|^N |β| (|α||β|)^N`: `n(1 + 3N)` ebits for `n + n`
qubits; both quantum messages are trivial. -/
theorem hasQuantumFootprint_bkProtocol :
    (bkProtocol E hE hsum E₁ E₂ hU).HasQuantumFootprint
      (Fintype.card α ^ N * Fintype.card β * (Fintype.card α * Fintype.card β) ^ N) := by
  rw [FiniteClassicalProtocol.HasQuantumFootprint, hasFootprint_iff]
  simp only [Fintype.card_unit, mul_one]
  refine (schmidtRank_le_card_left _).trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fun, Fintype.card_fin, one_mul,
    mul_assoc]

/-! ### The pretty good measurement -/

/-- **With the pretty good measurement, `π_N(U)` implements exactly `Ad_U ∘ 𝓔`**: port-based
teleportation is covariant, so the twist `𝟙 ⊗ W_t` cancels. -/
theorem operationalChannel_bkProtocol_pgm [NeZero N] :
    (bkProtocol pgm posSemidef_pgm (sum_pgm (α := α × β) (N := N)) E₁ E₂ hU).operationalChannel =
      (adConj U).comp (channel (pgm (α := α × β) (N := N))) := by
  rw [operationalChannel_bkProtocol]
  have hb : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ t, (adConj (bkGate E₁ U t)).comp ((channel (pgm (α := α × β) (N := N))).comp
      (adConj (bkTwist E₁ t))) = (adConj U).comp (channel (pgm (α := α × β) (N := N))) :=
    fun t => by
      apply LinearMap.ext
      intro X
      simp only [LinearMap.comp_apply, adConj_apply]
      rw [channel_covariant (bkTwist_mem E₁ t) (fun i => commute_aliceConj_msqrt_pgm
        (bkTwist_mem E₁ t) i)]
      calc bkGate E₁ U t * (bkTwist E₁ t * channel pgm X * (bkTwist E₁ t)ᴴ) *
            (bkGate E₁ U t)ᴴ
          = (bkGate E₁ U t * bkTwist E₁ t) * channel pgm X *
              (bkGate E₁ U t * bkTwist E₁ t)ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
            rfl
        _ = U * channel pgm X * Uᴴ := by rw [bkGate_mul_bkTwist]
  simp only [h1, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    card_errorBasis E₁, inv_mul_cancel₀ (pow_ne_zero 2 hb), one_smul]

/-- **The error of `π_N(U)` with the pretty good measurement** (`d = |α||β|`):
`½‖𝓔_{π} − U‖⋄ ≤ d²/√N`. -/
theorem diamondError_bkProtocol_pgm_le [NeZero N] :
    diamondError
      (bkProtocol pgm posSemidef_pgm (sum_pgm (α := α × β) (N := N)) E₁ E₂ hU).operationalChannel
        (adConj U) ≤ ((Fintype.card α * Fintype.card β : ℕ) : ℝ) ^ 2 / √N := by
  refine diamondError_bkProtocol_le.trans ?_
  have h := diamondError_pgm_le_sq_div_sqrt (α := α × β) (N := N) (Nat.pos_of_ne_zero
    (NeZero.ne N))
  rwa [Fintype.card_prod] at h

end NLQC.Core.PortBased

namespace NLQC.Core

open Matrix NLQC PortBased

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty α]
  [Nonempty β]

/-- **Every unitary on `α ⊗ β` by Beigi–König's protocol with `N` ports**: an actual LOSCC
protocol (final environments discarded) with Schmidt rank `|α|^N |β| (|α||β|)^N` and normalized
diamond error `≤ d²/√N`, `d = |α||β|`. -/
theorem hasApproxLOSCCEnv_portBased {U : Matrix (α × β) (α × β) ℂ}
    (hU : U ∈ unitaryGroup (α × β) ℂ) {N : ℕ} (hN : 0 < N) :
    HasApproxLOSCCEnv U (Fintype.card α ^ N * Fintype.card β *
      (Fintype.card α * Fintype.card β) ^ N)
      (((Fintype.card α * Fintype.card β : ℕ) : ℝ) ^ 2 / √N) := by
  have : NeZero N := ⟨hN.ne'⟩
  exact ⟨_, _, _, _, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    bkProtocol pgm posSemidef_pgm (sum_pgm (α := α × β) (N := N)) (stdErrorBasis β)
      (stdErrorBasis α) hU,
    diamondError_bkProtocol_pgm_le, hasQuantumFootprint_bkProtocol⟩

end NLQC.Core
