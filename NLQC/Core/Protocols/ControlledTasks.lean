module

public import NLQC.Core.Protocols.ControlledNLQC
public import NLQC.Core.Localization.MeasureCopy

@[expose] public section

/-!
# Classically controlled tasks

Tasks of Bluhm–Höfer–May–Stasiuk–Verduyn Lunel–Yuen (arXiv:2505.23893v3) and
Bluhm–Höfer–May–Speelman–Verduyn Lunel (arXiv:2606.26354v2), stated for
`ControlledNLQC` protocols. Errors are `NLQC.diamondError`, half the diamond norm: a
paper's `ε`-correct (full norm) is `diamondError ≤ ε / 2` (`fullDiamondError_le_iff`).

* `ImplementsControlled P f T δ`: on inputs `(x, y)` the protocol is `δ`-close to the channel
  `T (f x y)` (an `f`-controlled task, `def:f-measure`, `def:f-unitary`, `def:fBell`).
* `IsRoute P f δ`: `f`-routing (`def:frouting`): the input is recovered by Alice when
  `f x y = false` and by Bob when `f x y = true`. `IsRoute.swapRoles`: the role swap of an
  `f`-routing protocol routes `¬f` with the same resource.
* `aliceLocal V`: Alice applies an isometry `V^x` to her input, keeps one output, sends another
  to Bob, and discards an environment. No resource. `channel_aliceLocal`.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

variable {X Y QA QB OA OB : Type} [Fintype QA] [Fintype QB] [Fintype OA] [Fintype OB]
  [DecidableEq QA] [DecidableEq QB] [DecidableEq OA] [DecidableEq OB]

/-! ### Task predicates -/

/-- **An `f`-controlled task**: on inputs `(x, y)` the protocol implements `T (f x y)` up to
diamond error `δ`. -/
def ImplementsControlled (P : ControlledNLQC X Y QA QB OA OB) (f : X → Y → Bool)
    (T : Bool → Matrix (QA × QB) (QA × QB) ℂ →ₗ[ℂ] Matrix (OA × OB) (OA × OB) ℂ) (δ : ℝ) :
    Prop :=
  ∀ x y, diamondError (P.channel x y) (T (f x y)) ≤ δ

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **`f`-routing** of a system `Q` given to Alice: Alice recovers it (her output) when
`f x y = false`, Bob when `f x y = true`, up to diamond error `δ`. Bob's quantum input is
ignored (`ptraceB`). -/
def IsRoute (P : ControlledNLQC X Y Q QB Q Q) (f : X → Y → Bool) (δ : ℝ) : Prop :=
  ∀ x y, diamondError ((if f x y then ptraceA Q Q else ptraceB Q Q).comp (P.channel x y))
    (ptraceB Q QB) ≤ δ

omit [DecidableEq Q] in
theorem ptraceA_comp_reindex_swap :
    (ptraceA Q Q).comp (reindexMap (Equiv.prodComm Q Q)) = ptraceB Q Q := by
  ext X a b
  simp

omit [DecidableEq Q] in
theorem ptraceB_comp_reindex_swap :
    (ptraceB Q Q).comp (reindexMap (Equiv.prodComm Q Q)) = ptraceA Q Q := by
  ext X a b
  simp

/-- **Negating the function**: the role swap of an `f`-routing protocol routes `¬f`, with the
same resource (arXiv:2505.23893v3, footnote to `lem:frouteTOfmeasure`). -/
theorem IsRoute.swapRoles {P : ControlledNLQC X Y Q QB Q Q} {f : X → Y → Bool} {δ : ℝ}
    (h : IsRoute P f δ) : IsRoute P.swapRoles (fun x y => !f x y) δ := by
  intro x y
  have := h x y
  rw [ControlledNLQC.channel_swapRoles, ← LinearMap.comp_assoc]
  cases hf : f x y <;> simp only [hf, Bool.not_false, Bool.not_true, ite_true,
    Bool.false_eq_true, ite_false] at this ⊢
  · rwa [ptraceA_comp_reindex_swap]
  · rwa [ptraceB_comp_reindex_swap]

/-! ### Resource-free local protocols -/

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Alice's register shuffle `((O_A, E), O_B) ≃ (O_A, (O_B, E))`. -/
def aliceLocalEquiv (OA OB E : Type) : (OA × E) × OB ≃ OA × (OB × E) where
  toFun k := (k.1.1, (k.2, k.1.2))
  invFun o := ((o.1, o.2.2), o.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Alice acts locally**: she applies `V^x : Q_A → O_A ⊗ (O_B ⊗ E)`, keeps `O_A`, sends `O_B`
to Bob, who outputs it, and keeps `E` as environment. No resource; Bob's input is discarded. -/
def aliceLocal (V : X → Matrix (OA × (OB × E)) QA ℂ) (hV : ∀ x, IsIsometry (V x)) :
    ControlledNLQC X Y QA Unit OA OB where
  RA := Unit
  RB := Unit
  KA := OA × E
  KB := Unit
  MA := OB
  MB := Unit
  EA := E
  EB := Unit
  resource _ := 1
  resource_unit := by simp [IsUnitVector]
  encA x := (V x).submatrix (aliceLocalEquiv OA OB E) (Equiv.prodUnique QA Unit)
  encB _ := 1
  decA _ _ := (1 : Matrix (OA × E) (OA × E) ℂ).submatrix id (Equiv.prodUnique (OA × E) Unit)
  decB _ _ := (1 : Matrix OB OB ℂ).submatrix (Equiv.prodUnique OB Unit) (Equiv.uniqueProd OB Unit)
  encA_isometry x := (hV x).submatrix_equiv _ _
  encB_isometry _ := isIsometry_one
  decA_isometry _ _ := isIsometry_one.submatrix_equiv (Equiv.refl _) _
  decB_isometry _ _ := isIsometry_one.submatrix_equiv _ _

/-- The Stinespring matrix of `aliceLocal V` for Alice's input `x`, outputs grouped by
laboratory. -/
def aliceLocalStine (V : Matrix (OA × (OB × E)) QA ℂ) : Matrix ((OA × OB) × E) QA ℂ :=
  fun r q => V (r.1.1, (r.1.2, r.2)) q

theorem ptraceB_unit_eq_reindex {Q' : Type} [Fintype Q'] :
    ptraceB Q' Unit = reindexMap (Equiv.prodUnique Q' Unit) := by
  ext X a b
  simp

/-- **The channel of `aliceLocal`**: discard Bob's input and apply Alice's isometry. -/
theorem channel_aliceLocal (V : X → Matrix (OA × (OB × E)) QA ℂ) (hV : ∀ x, IsIsometry (V x))
    (x : X) (y : Y) :
    (aliceLocal V hV).channel x y =
      (channelOf (aliceLocalStine (V x))).comp (ptraceB QA Unit) := by
  have hG : globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ))
      ((V x).submatrix (aliceLocalEquiv OA OB E) (Equiv.prodUnique QA Unit))
      (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
      ((1 : Matrix (OA × E) (OA × E) ℂ).submatrix id (Equiv.prodUnique (OA × E) Unit))
      ((1 : Matrix OB OB ℂ).submatrix (Equiv.prodUnique OB Unit) (Equiv.uniqueProd OB Unit)) =
      ((aliceLocalStine (V x)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique E Unit)) id).submatrix id
        (Equiv.prodUnique QA Unit) := by
    ext ⟨⟨a, b⟩, ⟨e, u⟩⟩ ⟨q, u'⟩
    simp [globalIsometryRegrouped, globalIsometry, decoder, encodedState, Matrix.mul_apply,
      insertResource_apply, kroneckerMap_apply, Fintype.sum_prod_type, aliceLocalStine,
      aliceLocalEquiv, Matrix.one_apply, Matrix.submatrix_apply, exchangeMatrix_apply]
  rw [ControlledNLQC.channel, operationalChannel]
  change channelOf (globalIsometryRegrouped (fun _ : Unit × Unit => (1 : ℂ))
      ((V x).submatrix (aliceLocalEquiv OA OB E) (Equiv.prodUnique QA Unit))
      (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
      ((1 : Matrix (OA × E) (OA × E) ℂ).submatrix id (Equiv.prodUnique (OA × E) Unit))
      ((1 : Matrix OB OB ℂ).submatrix (Equiv.prodUnique OB Unit) (Equiv.uniqueProd OB Unit))) = _
  rw [hG, channelOf_submatrix_right, channelOf_submatrix_env, ptraceB_unit_eq_reindex]

/-! ### Relabelling classical outputs and measuring locally -/

/-- The Stinespring matrix of relabelling a basis along `σ : I ≃ J` (no environment). -/
def relabelStine {I J : Type} [DecidableEq J] (σ : I ≃ J) : Matrix (J × Unit) I ℂ :=
  fun r i => if σ i = r.1 then 1 else 0

theorem isIsometry_relabelStine {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (σ : I ≃ J) : IsIsometry (relabelStine σ) := by
  have h : relabelStine σ =
      (1 : Matrix J J ℂ).submatrix (Equiv.prodUnique J Unit) σ := by
    ext ⟨j, u⟩ i
    simp [relabelStine, Matrix.one_apply, eq_comm]
  rw [h]
  exact isIsometry_one.submatrix_equiv _ _

theorem channelOf_relabelStine {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (σ : I ≃ J) : channelOf (relabelStine σ) = reindexMap σ := by
  have h : relabelStine σ =
      ((1 : Matrix J J ℂ).submatrix (Equiv.prodUnique J Unit) id).submatrix id σ := by
    ext ⟨j, u⟩ i
    simp [relabelStine, Matrix.one_apply, eq_comm]
  rw [h, channelOf_submatrix_right, ← adConj_eq_channelOf]
  ext X j j'
  simp

/-- The measure-and-copy Stinespring matrix with Alice's environment last
(the shape used by `aliceLocal`). -/
def measureCopyLocal {I : Type} [DecidableEq I] (v : I → Q → ℂ) : Matrix (I × (I × I)) Q ℂ :=
  fun r q => if r.1 = r.2.2 ∧ r.2.1 = r.2.2 then star (v r.2.2 q) else 0

omit [Fintype Q] [DecidableEq Q] in
theorem aliceLocalStine_measureCopyLocal {I : Type} [DecidableEq I] (v : I → Q → ℂ) :
    aliceLocalStine (measureCopyLocal v) = measureCopyStine v := rfl

theorem isIsometry_measureCopyLocal {I : Type} [Fintype I] [DecidableEq I] {v : I → Q → ℂ}
    (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0) :
    IsIsometry (measureCopyLocal v) :=
  (isIsometry_measureCopyStine hv).submatrix_equiv (Equiv.prodAssoc I I I).symm (Equiv.refl Q)

/-- **Alice measures and broadcasts**: the resource-free protocol whose channel is the
measure-and-copy channel of the basis `v` (Bob's input discarded). -/
def measureLocal {I : Type} [Fintype I] [DecidableEq I] (v : I → Q → ℂ)
    (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0) :
    ControlledNLQC X Y Q Unit I I :=
  aliceLocal (fun _ => measureCopyLocal v) (fun _ => isIsometry_measureCopyLocal hv)

theorem channel_measureLocal {I : Type} [Fintype I] [DecidableEq I] (v : I → Q → ℂ)
    (hv : ∀ q q', ∑ i, v i q * star (v i q') = if q = q' then 1 else 0) (x : X) (y : Y) :
    (measureLocal (X := X) (Y := Y) v hv).channel x y = (measureCopy v).comp (ptraceB Q Unit) := by
  rw [measureLocal, channel_aliceLocal, aliceLocalStine_measureCopyLocal,
    ← measureCopy_eq_channelOf]

/-! ### Clean routing -/

section CleanRoute

variable {QB : Type} [Fintype QB] [DecidableEq QB]

/-- Keep a register; the environment starts in `|q₀⟩`. -/
def keepStine (q₀ : Q) : Matrix (Q × Q) Q ℂ := fun r q => if r.1 = q ∧ r.2 = q₀ then 1 else 0

/-- Reset a register to `|q₀⟩`, moving its content to the environment. -/
def resetStine (q₀ : Q) : Matrix (Q × Q) Q ℂ := fun r q => if r.1 = q₀ ∧ r.2 = q then 1 else 0

omit [Fintype Q] in
theorem isIsometry_keepStine [Fintype Q] (q₀ : Q) : IsIsometry (keepStine q₀) := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, keepStine, Fintype.sum_prod_type,
    Matrix.one_apply]
  by_cases h : q = q' <;> simp [h, ite_and, eq_comm]

omit [Fintype Q] in
theorem isIsometry_resetStine [Fintype Q] (q₀ : Q) : IsIsometry (resetStine q₀) := by
  ext q q'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, resetStine, Fintype.sum_prod_type,
    Matrix.one_apply]
  by_cases h : q = q' <;> simp [h, ite_and, eq_comm]

/-- The ideal output of clean routing: the routed register goes to Alice (`false`) or Bob
(`true`), and the other party holds `|q₀⟩`. -/
def routeEmb (q₀ : Q) (b : Bool) : Matrix (Q × Q) Q ℂ :=
  if b then resetStine q₀ else keepStine q₀

theorem isIsometry_routeEmb (q₀ : Q) (b : Bool) : IsIsometry (routeEmb q₀ b) := by
  cases b
  · exact isIsometry_keepStine q₀
  · exact isIsometry_resetStine q₀

theorem kronMap_keep_reset (q₀ : Q) :
    kronMap (channelOf (keepStine q₀)) (channelOf (resetStine q₀)) =
      (adConj (routeEmb q₀ false)).comp (ptraceB Q Q) := by
  apply linearMap_ext_kronecker
  intro A B
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kronMap_kronecker, kroneckerMap_apply, channelOf_apply, ptraceB_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, keepStine, resetStine, routeEmb,
    LinearMap.comp_apply, adConj_apply, Bool.false_eq_true, ↓reduceIte]
  simp [ite_and, Finset.mul_sum, Finset.sum_mul]
  by_cases hb : b = q₀ <;> by_cases hb' : b' = q₀ <;> simp [hb, hb']

theorem kronMap_reset_keep (q₀ : Q) :
    kronMap (channelOf (resetStine q₀)) (channelOf (keepStine q₀)) =
      (adConj (routeEmb q₀ true)).comp (ptraceA Q Q) := by
  apply linearMap_ext_kronecker
  intro A B
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kronMap_kronecker, kroneckerMap_apply, channelOf_apply, ptraceB_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, keepStine, resetStine, routeEmb,
    LinearMap.comp_apply, adConj_apply, ↓reduceIte]
  simp [ite_and, Finset.mul_sum, Finset.sum_mul]
  by_cases ha : a = q₀ <;> by_cases ha' : a' = q₀ <;> simp [ha, ha', mul_comm]

/-- **Clean routing**: after an `f`-routing protocol, the party that does not receive the
system resets its output to `|q₀⟩`. -/
def cleanRoute (P : ControlledNLQC X Y Q QB Q Q) (f : X → Y → Bool) (q₀ : Q) :
    ControlledNLQC X Y Q QB Q Q :=
  P.post (fun x y => if f x y then resetStine q₀ else keepStine q₀)
    (fun x y => if f x y then keepStine q₀ else resetStine q₀)
    (fun x y => by split_ifs; exacts [isIsometry_resetStine q₀, isIsometry_keepStine q₀])
    (fun x y => by split_ifs; exacts [isIsometry_keepStine q₀, isIsometry_resetStine q₀])

theorem channel_cleanRoute (P : ControlledNLQC X Y Q QB Q Q) (f : X → Y → Bool) (q₀ : Q)
    (x : X) (y : Y) :
    (cleanRoute P f q₀).channel x y = (adConj (routeEmb q₀ (f x y))).comp
      ((if f x y then ptraceA Q Q else ptraceB Q Q).comp (P.channel x y)) := by
  rw [cleanRoute, ControlledNLQC.channel_post, ← LinearMap.comp_assoc]
  congr 1
  cases f x y
  · exact kronMap_keep_reset q₀
  · exact kronMap_reset_keep q₀

/-- The ideal clean-routing channels. -/
noncomputable def routeTarget (QB : Type) [Fintype QB] (q₀ : Q) (b : Bool) :
    Matrix (Q × QB) (Q × QB) ℂ →ₗ[ℂ] Matrix (Q × Q) (Q × Q) ℂ :=
  (adConj (routeEmb q₀ b)).comp (ptraceB Q QB)

theorem isChannel_routeTarget (q₀ : Q) (b : Bool) : IsChannel (routeTarget QB q₀ b) := by
  rw [routeTarget, ptraceB_eq_channelOf]
  exact (isChannel_adConj (isIsometry_routeEmb q₀ b)).comp (isChannel_channelOf isIsometry_one)

/-- **Clean routing implements the ideal routing channels** with the routing error. -/
theorem IsRoute.cleanRoute {P : ControlledNLQC X Y Q QB Q Q} {f : X → Y → Bool} {δ : ℝ}
    (h : IsRoute P f δ) (q₀ : Q) :
    ImplementsControlled (NLQC.Core.cleanRoute P f q₀) f (routeTarget QB q₀) δ := by
  intro x y
  rw [channel_cleanRoute, routeTarget]
  exact (diamondError_channel_comp_le (isChannel_adConj (isIsometry_routeEmb q₀ _)) _ _).trans
    (h x y)

omit [DecidableEq QB] in
/-- The receiving party's marginal of the ideal clean-routing channel is the identity. -/
theorem ptrace_comp_routeTarget (q₀ : Q) (b : Bool) :
    (if b then ptraceA Q Q else ptraceB Q Q).comp (routeTarget QB q₀ b) = ptraceB Q QB := by
  ext X i j
  cases b <;>
  simp [routeTarget, routeEmb, keepStine, resetStine, Matrix.mul_apply, ite_and]

theorem isChannel_routeMarginal (b : Bool) :
    IsChannel (if b then ptraceA Q Q else ptraceB Q Q) := by
  have hB : IsChannel (ptraceB Q Q) := by
    rw [ptraceB_eq_channelOf]
    exact isChannel_channelOf isIsometry_one
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hB
  · simp only [↓reduceIte]
    rw [← ptraceB_comp_reindex_swap]
    exact hB.comp (isChannel_reindexMap _)

/-- **Clean routing is routing**: an implementation of the ideal clean-routing channels with
error `δ` is an `f`-routing protocol with error `δ`. -/
theorem ImplementsControlled.isRoute {P : ControlledNLQC X Y Q QB Q Q} {f : X → Y → Bool}
    {δ : ℝ} (q₀ : Q) (h : ImplementsControlled P f (routeTarget QB q₀) δ) : IsRoute P f δ := by
  intro x y
  have e := diamondError_channel_comp_le (isChannel_routeMarginal (Q := Q) (f x y))
    (P.channel x y) (routeTarget QB q₀ (f x y))
  rw [ptrace_comp_routeTarget] at e
  exact e.trans (h x y)

end CleanRoute

end NLQC.Core
