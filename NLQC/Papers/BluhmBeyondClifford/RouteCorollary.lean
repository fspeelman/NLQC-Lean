module

public import NLQC.Papers.BluhmBeyondClifford.CliffordUnitary

@[expose] public section

/-!
# `f`-measure`(I, H)` implies `f`-route
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y : Type}

/-! ### Merging Bob's trivial inputs -/

theorem ptraceB_comp_adConj_bobUnit {Q : Type} [Fintype Q] [DecidableEq Q] :
    (ptraceB Q (Unit × Unit)).comp (adConj ((1 : Matrix Q Q ℂ) ⊗ₖ bobUnit)) = ptraceB Q Unit := by
  ext Z i j
  simp [ptraceB_apply, adConj_apply, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, bobUnit]

/-- An `f`-Bell protocol whose Bob input is `Unit × Unit`, read with Bob input `Unit`. -/
noncomputable def bellUnitBob
    (P : ControlledNLQC X Y (Fin 2 × Fin 2) (Unit × Unit) (Fin 2 × Fin 2) (Fin 2 × Fin 2)) :
    ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  P.pre (fun _ => 1) (fun _ => bobUnit) (fun _ => isIsometry_one) (fun _ => isIsometry_bobUnit)

theorem bellUnitBob_implements
    {P : ControlledNLQC X Y (Fin 2 × Fin 2) (Unit × Unit) (Fin 2 × Fin 2) (Fin 2 × Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hP : ImplementsControlled P f (measureBell (Unit × Unit)) δ) :
    ImplementsControlled (bellUnitBob P) f (measureBell Unit) δ := by
  intro x y
  rw [bellUnitBob, ControlledNLQC.channel_pre]
  have e : measureBell Unit (f x y) =
      (measureBell (Unit × Unit) (f x y)).comp (adConj ((1 : Matrix (Fin 2 × Fin 2)
        (Fin 2 × Fin 2) ℂ) ⊗ₖ bobUnit)) := by
    rw [measureBell, measureBell, LinearMap.comp_assoc, ptraceB_comp_adConj_bobUnit]
  rw [e]
  exact (diamondError_comp_channel_le (isChannel_adConj (isIsometry_one.kronecker
    isIsometry_bobUnit)) _ _).trans (hP x y)

/-! ### Routing through `f`-unitary`(I, SWAP)` -/

/-- The two qubits of `f`-unitary`(I, SWAP)`: Alice's (`inl`) and Bob's (`inr`). -/
abbrev Q2 := Qb Unit Unit

/-- `I`, as the identity permutation of the qubits. -/
noncomputable def routeC₀ : Matrix (Q2 → Fin 2) (Q2 → Fin 2) ℂ := qubitPerm (Equiv.refl Q2)

/-- `SWAP`, the exchange of the two qubits. -/
noncomputable def routeC₁ : Matrix (Q2 → Fin 2) (Q2 → Fin 2) ℂ :=
  qubitPerm (Equiv.sumComm Unit Unit)

theorem isClifford_routeC₀ : IsClifford routeC₀ := isClifford_qubitPerm _

theorem isClifford_routeC₁ : IsClifford routeC₁ := isClifford_qubitPerm _

/-- Alice's embedding `|q⟩ ↦ |q⟩_{inl} |0⟩_{inr}`. -/
def routeIn : Matrix (Q2 → Fin 2) (Fin 2) ℂ :=
  fun p q => if p (Sum.inl ()) = q ∧ p (Sum.inr ()) = 0 then 1 else 0

theorem isIsometry_routeIn : IsIsometry routeIn := by
  ext q q'
  have h : ∀ q : Fin 2, ∑ p : Q2 → Fin 2,
      (if p (Sum.inl ()) = q ∧ p (Sum.inr ()) = 0 then (1 : ℂ) else 0) = 1 := fun q => by
    rw [Finset.sum_eq_single (fun i : Q2 => Sum.elim (fun _ => q) (fun _ => 0) i)
      (fun p _ hp => ?_) (by simp)]
    · simp
    · refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ => absurd ?_ hp
      exact (funext fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> simpa)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, routeIn, Matrix.one_apply, star_ite',
    star_one, star_zero, mul_ite, mul_one, mul_zero]
  by_cases hq : q = q'
  · subst hq
    simp only [↓reduceIte]
    convert h q using 2
    split_ifs <;> simp_all
  · simp only [hq, ↓reduceIte]
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2 <;> simp_all

/-- The classical relabelling `(Unit → Fin 2) ≃ Fin 2` of a one-qubit register. -/
abbrev oneQubit : (Unit → Fin 2) ≃ Fin 2 := Equiv.funUnique Unit (Fin 2)

/-- **The construction of `cor:routereducedtomeasureH`**, around an `f`-unitary`(I, SWAP)`
protocol `U`. -/
noncomputable def routeOfUnitary (U : ControlledNLQC X Y (Q2 → Fin 2) Unit (Unit → Fin 2)
    (Unit → Fin 2)) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  (U.pre (fun _ => routeIn) (fun _ => 1) (fun _ => isIsometry_routeIn)
    (fun _ => isIsometry_one)).post (fun _ _ => relabelStine oneQubit)
    (fun _ _ => relabelStine oneQubit) (fun _ _ => isIsometry_relabelStine _)
    (fun _ _ => isIsometry_relabelStine _)

/-- The local operations around the `f`-unitary oracle. -/
noncomputable def routeCtx
    (Φ : Matrix ((Q2 → Fin 2) × Unit) ((Q2 → Fin 2) × Unit) ℂ →ₗ[ℂ]
      Matrix ((Unit → Fin 2) × (Unit → Fin 2)) ((Unit → Fin 2) × (Unit → Fin 2)) ℂ) :
    Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (reindexMap (Equiv.prodCongr oneQubit oneQubit)).comp
    (Φ.comp (adConj (routeIn ⊗ₖ (1 : Matrix Unit Unit ℂ))))

theorem channel_routeOfUnitary (U : ControlledNLQC X Y (Q2 → Fin 2) Unit (Unit → Fin 2)
    (Unit → Fin 2)) (x : X) (y : Y) :
    (routeOfUnitary U).channel x y = routeCtx (U.channel x y) := by
  rw [routeOfUnitary, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    channelOf_relabelStine, kronMap_reindexMap]
  rfl

/-- **Exactness**: around the ideal `f`-unitary`(I, SWAP)` the construction is clean routing. -/
theorem routeExact (b : Bool) :
    routeCtx (unitaryTarget routeC₀ routeC₁ b) = routeTarget Unit (0 : Fin 2) b := by
  rw [routeCtx, unitaryTarget_eq, adConj_comp_adConj, reindexMap_comp_adConj, routeTarget,
    ptraceB_unit_eq_adConj, adConj_comp_adConj]
  congr 1
  ext ⟨a, c⟩ ⟨q, u⟩
  cases u
  cases b <;>
  simp [Matrix.mul_apply, Fintype.sum_prod_type, routeC₀, routeC₁, qubitPerm, routeIn, dropUnit,
    Matrix.one_apply, routeEmb, keepStine, resetStine, kroneckerMap_apply]
  · rw [Finset.sum_eq_single ((sumSplit Unit Unit).symm (uniqueElim a, uniqueElim c))
      (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  · rw [Finset.sum_eq_single (((Equiv.sumComm Unit Unit).arrowCongr (Equiv.refl (Fin 2)))
      ((sumSplit Unit Unit).symm (uniqueElim a, uniqueElim c)))
      (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [and_comm]

/-- **`f`-unitary`(I, SWAP)` ⇒ clean routing**: error preserved, one oracle use. -/
theorem unitary_to_route {U : ControlledNLQC X Y (Q2 → Fin 2) Unit (Unit → Fin 2) (Unit → Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (hU : ImplementsControlled U f (unitaryTarget routeC₀ routeC₁) δ) :
    ImplementsControlled (routeOfUnitary U) f (routeTarget Unit (0 : Fin 2)) δ := by
  intro x y
  rw [channel_routeOfUnitary, ← routeExact, routeCtx, routeCtx]
  exact (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
    ((diamondError_comp_channel_le (isChannel_adConj (isIsometry_routeIn.kronecker
      isIsometry_one)) _ _).trans (hU x y))

/-- The protocol of `cor:routereducedtomeasureH` built from an `f`-measure`(I, H)` protocol `P`
(six copies of `P`). -/
noncomputable def routeOfFBB84 (f : X → Y → Bool)
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  routeOfUnitary (cliffUnitary isClifford_routeC₀ isClifford_routeC₁
    (cliffMeasure isClifford_bellSwitch0 isClifford_bellSwitch1
      (bellFamily (ι := Kb Unit Unit) (bellUnitBob (fBellOfMeasure f P))) f) f)

/-- **`cor:routereducedtomeasureH` (`f`-measure`(I, H)` ⇒ `f`-route)**, clean form: six copies
of an `f`-measure`(I, H)` protocol with error `δ` implement the ideal clean-routing channels of
one qubit (the party not receiving it holds `|0⟩`) with error `6δ`. -/
theorem fBB84_to_cleanRoute (f : X → Y → Bool) {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {δ : ℝ} (hP : ImplementsControlled P f (measureIH Unit) δ) :
    ImplementsControlled (routeOfFBB84 f P) f (routeTarget Unit (0 : Fin 2)) (6 * δ) := by
  have h := unitary_to_route (fBell_to_cliffordUnitary isClifford_routeC₀ isClifford_routeC₁
    (bellUnitBob_implements (fBB84_to_fBell f P hP)))
  have hk : (3 * (Fintype.card Unit + Fintype.card Unit) : ℝ) = 6 := by
    simp only [Fintype.card_unit]
    norm_num
  rwa [hk] at h

/-- **`cor:routereducedtomeasureH` (`f`-measure`(I, H)` ⇒ `f`-route)**: six copies of an
`f`-measure`(I, H)` protocol with error `δ` give an `f`-routing protocol for one qubit with
error `6δ`. -/
theorem fBB84_to_route (f : X → Y → Bool) {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {δ : ℝ} (hP : ImplementsControlled P f (measureIH Unit) δ) :
    IsRoute (routeOfFBB84 f P) f (6 * δ) :=
  (fBB84_to_cleanRoute f hP).isRoute 0

end NLQC.Papers.BluhmBeyondClifford
