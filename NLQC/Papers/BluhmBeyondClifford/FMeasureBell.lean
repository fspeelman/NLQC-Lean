module

public import NLQC.Core.Protocols.QubitBases

@[expose] public section

/-!
# `f`-measure`(I, H)` implies `f`-Bell
-/

namespace NLQC.Papers.BluhmBeyondClifford

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y : Type}

/-- The CNOT relabelling `(a, b) ↦ (a, a + b)` (an involution). -/
def cnotEquiv : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.1 + p.2)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> rfl
  right_inv p := by
    obtain ⟨a, b⟩ := p
    fin_cases a <;> fin_cases b <;> rfl

/-- The second-round relabelling of the pair of outcomes. -/
def bellRelabel (b : Bool) : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
  if b then Equiv.prodComm _ _ else cnotEquiv

/-- The `f`-Bell targets `𝓑⁰`, `𝓑¹`: measure-and-copy in the computational (`false`) or Bell
(`true`) basis of two qubits. Bob's quantum input `QB` is discarded. -/
noncomputable def measureBell (QB : Type) [Fintype QB] (b : Bool) :
    Matrix ((Fin 2 × Fin 2) × QB) ((Fin 2 × Fin 2) × QB) ℂ →ₗ[ℂ]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (measureCopy (if b then bellVec else compVec₂)).comp (ptraceB (Fin 2 × Fin 2) QB)

/-- **The construction of `lem:fBB84tofBell`.** -/
noncomputable def fBellOfMeasure (f : X → Y → Bool)
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) :
    ControlledNLQC X Y (Fin 2 × Fin 2) (Unit × Unit) (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  ((P.par (measureLocal compVec compVec_complete)).pre (fun _ => cnot) (fun _ => 1)
    (fun _ => isIsometry_cnot) (fun _ => isIsometry_one)).post
    (fun x y => relabelStine (bellRelabel (f x y))) (fun x y => relabelStine (bellRelabel (f x y)))
    (fun _ _ => isIsometry_relabelStine _) (fun _ _ => isIsometry_relabelStine _)

/-- The construction around an arbitrary oracle channel `N`. -/
noncomputable def bellContext (b : Bool)
    (N : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix ((Fin 2 × Fin 2) × (Unit × Unit)) ((Fin 2 × Fin 2) × (Unit × Unit)) ℂ →ₗ[ℂ]
      Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  (kronMap (reindexMap (bellRelabel b)) (reindexMap (bellRelabel b))).comp
    (((reindexMap (medialEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))).comp
      ((kronMap N ((measureCopy compVec).comp (ptraceB (Fin 2) Unit))).comp
        (reindexMap (medialEquiv (Fin 2) (Fin 2) Unit Unit)))).comp
      (adConj (cnot ⊗ₖ (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ))))

theorem channel_fBellOfMeasure (f : X → Y → Bool)
    (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)) (x : X) (y : Y) :
    (fBellOfMeasure f P).channel x y = bellContext (f x y) (P.channel x y) := by
  rw [fBellOfMeasure, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    ControlledNLQC.channel_par, channel_measureLocal, channelOf_relabelStine]
  rfl

/-- After the CNOT and relabelling, the product basis is the target basis up to phases. -/
theorem relabel_basis (b : Bool) :
    measureCopy (fun j => cnotᴴ *ᵥ fun q : Fin 2 × Fin 2 =>
        (if b then hadVec else compVec) ((bellRelabel b).symm j).1 q.1 *
          compVec ((bellRelabel b).symm j).2 q.2) =
      measureCopy (if b then bellVec else compVec₂) := by
  rw [cnot_conjTranspose]
  cases b
  · refine measureCopy_congr_phase (fun _ => 1) (fun _ => by simp) fun j q => ?_
    obtain ⟨i, k⟩ := j
    obtain ⟨a, c⟩ := q
    fin_cases i <;> fin_cases k <;> fin_cases a <;> fin_cases c <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cnot, compVec, compVec₂,
        bellRelabel, cnotEquiv]
  · refine measureCopy_congr_phase (fun j => if j.1 = 1 ∧ j.2 = 1 then -1 else 1)
      (fun j => by split_ifs <;> simp) fun j q => ?_
    obtain ⟨i, k⟩ := j
    obtain ⟨a, c⟩ := q
    fin_cases i <;> fin_cases k <;> fin_cases a <;> fin_cases c <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, cnot, compVec,
        hadVec, bellVec, bellRelabel]

/-- **Exactness**: with an exact `f`-measure`(I, H)` oracle the construction is exactly the
`f`-Bell measure-and-copy channel. -/
theorem fBell_exact (b : Bool) :
    bellContext b (measureIH Unit b) = measureBell (Unit × Unit) b := by
  have h1 : (kronMap (measureIH Unit b) ((measureCopy compVec).comp (ptraceB (Fin 2) Unit))).comp
      (reindexMap (medialEquiv (Fin 2) (Fin 2) Unit Unit)) =
      (kronMap (measureCopy (if b then hadVec else compVec)) (measureCopy compVec)).comp
        (ptraceB (Fin 2 × Fin 2) (Unit × Unit)) := by
    rw [measureIH, kronMap_comp, kronMap_ptraceB, LinearMap.comp_assoc, LinearMap.comp_assoc,
      reindexMap_comp_reindexMap, reindexMap_self_eq_id (fun _ => rfl), LinearMap.comp_id]
  rw [bellContext, h1]
  simp only [LinearMap.comp_assoc]
  rw [ptraceB_comp_adConj_kronecker_one, kronMap_reindexMap,
    ← LinearMap.comp_assoc _ (kronMap _ _)
      (reindexMap (medialEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))),
    measureCopy_kron, ← LinearMap.comp_assoc _ (adConj cnot) (measureCopy _),
    measureCopy_comp_adConj, ← LinearMap.comp_assoc _ (measureCopy _) (reindexMap _),
    reindex_comp_measureCopy, relabel_basis, measureBell]

/-- **`lem:fBB84tofBell`**: an implementation of `f`-measure`(I, H)` with diamond error `δ`
gives an implementation of `f`-Bell with diamond error `δ`, using the oracle once and no
additional resource (the resource of `fBellOfMeasure f P` is that of `P` tensored with the
trivial one-dimensional resource of `measureLocal`). -/
theorem fBB84_to_fBell (f : X → Y → Bool) (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    {δ : ℝ} (hP : ImplementsControlled P f (measureIH Unit) δ) :
    ImplementsControlled (fBellOfMeasure f P) f (measureBell (Unit × Unit)) δ := by
  intro x y
  rw [channel_fBellOfMeasure, ← fBell_exact]
  have hS : IsChannel ((measureCopy compVec).comp (ptraceB (Fin 2) Unit)) :=
    (isChannel_measureCopy compVec_complete).comp
      (by rw [ptraceB_eq_channelOf]; exact isChannel_channelOf isIsometry_one)
  have hI : IsChannel (measureIH Unit (f x y)) := by
    rw [measureIH]
    refine IsChannel.comp ?_
      (by rw [ptraceB_eq_channelOf]; exact isChannel_channelOf isIsometry_one)
    cases f x y
    · exact isChannel_measureCopy compVec_complete
    · exact isChannel_measureCopy hadVec_complete
  refine (diamondError_channel_comp_le ((isChannel_reindexMap _).kronMap
    (isChannel_reindexMap _)) _ _).trans ?_
  refine (diamondError_comp_channel_le (isChannel_adConj (isIsometry_cnot.kronecker
    isIsometry_one)) _ _).trans ?_
  refine (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans ?_
  refine (diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans ?_
  refine (diamondError_kronMap_le hS hI).trans ?_
  rw [diamondError_self, add_zero]
  exact hP x y

/-! ### The reverse adapter `lem:fBelltofmeasure` -/

/-- The copy isometry `|q⟩ ↦ CNOT |q⟩|0⟩ = |q, q⟩`. -/
def copyIso : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun p q => if p.1 = q ∧ p.2 = q then 1 else 0

theorem isIsometry_copyIso : IsIsometry copyIso := by
  unfold IsIsometry
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [copyIso, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Keep the second bit and discard the first: `|a, b⟩ ↦ |b⟩` with environment `|a⟩`. -/
def dropFirst : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix (Equiv.prodComm (Fin 2) (Fin 2)) id

theorem isIsometry_dropFirst : IsIsometry dropFirst :=
  isIsometry_one.submatrix_equiv _ (Equiv.refl _)

theorem channelOf_dropFirst :
    channelOf dropFirst = (ptraceB (Fin 2) (Fin 2)).comp
      (reindexMap (Equiv.prodComm (Fin 2) (Fin 2)).symm) := by
  rw [channelOf_eq_comp, dropFirst, adConj_submatrix_left]
  ext X i j
  simp

/-- **The construction of `lem:fBelltofmeasure`**, with the second-round rule corrected:
Alice copies her qubit into an ancilla (`CNOT |q⟩|0⟩`), both run the `f`-Bell protocol, and both
output the **second** bit of its outcome for either value of `f` (the source outputs the first
bit when `f = 1`, which is constant under its labelling `Ψ_{ij} = X^i Z^j Ψ_{00}`). -/
noncomputable def fMeasureOfBell {QB : Type} [Fintype QB] [DecidableEq QB]
    (P : ControlledNLQC X Y (Fin 2 × Fin 2) QB (Fin 2 × Fin 2) (Fin 2 × Fin 2)) :
    ControlledNLQC X Y (Fin 2) QB (Fin 2) (Fin 2) :=
  (P.pre (fun _ => copyIso) (fun _ => (1 : Matrix QB QB ℂ)) (fun _ => isIsometry_copyIso)
    (fun _ => isIsometry_one)).post (fun _ _ => dropFirst) (fun _ _ => dropFirst)
    (fun _ _ => isIsometry_dropFirst) (fun _ _ => isIsometry_dropFirst)

theorem sum_qform_single {K : Type} [Fintype K] [DecidableEq K] {Q : Type} [Fintype Q]
    (u : K → Q → ℂ) (v : Q → ℂ) (k₀ : K) (h : ∀ k, u k = if k = k₀ then v else 0)
    (X : Matrix Q Q ℂ) : ∑ k, qform (u k) X = qform v X := by
  rw [Finset.sum_eq_single k₀]
  · simp [h k₀]
  · intro k _ hk
    simp [h k, hk, qform]
  · simp

theorem measureBell_drop (QB : Type) [Fintype QB] [DecidableEq QB] (b : Bool) :
    (kronMap (channelOf dropFirst) (channelOf dropFirst)).comp
      ((measureBell QB b).comp (adConj (copyIso ⊗ₖ (1 : Matrix QB QB ℂ)))) = measureIH QB b := by
  rw [measureBell]
  simp only [LinearMap.comp_assoc]
  rw [ptraceB_comp_adConj_kronecker_one, ← LinearMap.comp_assoc _ (adConj copyIso) (measureCopy _),
    measureCopy_comp_adConj, channelOf_dropFirst, kronMap_comp, kronMap_ptraceB,
    kronMap_reindexMap]
  simp only [LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ (measureCopy _) (reindexMap _), reindex_comp_measureCopy,
    ← LinearMap.comp_assoc _ (measureCopy _) (reindexMap _),
    ← LinearMap.comp_assoc _ _ (ptraceB _ _),
    ptraceB_comp_measureCopy _ (if b then hadVec else compVec), measureIH]
  intro i X
  refine sum_qform_single _ _ (if b then 0 else i) (fun k => ?_) X
  funext q
  cases b <;> fin_cases i <;> fin_cases k <;> fin_cases q <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, copyIso, compVec, compVec₂, bellVec,
      hadVec]

/-- **`lem:fBelltofmeasure`** (corrected): an implementation of `f`-Bell with diamond error `δ`
gives an implementation of `f`-measure`(I, H)` with diamond error `δ`, using the oracle once
and no additional resource. -/
theorem fBell_to_fBB84 {QB : Type} [Fintype QB] [DecidableEq QB] (f : X → Y → Bool)
    (P : ControlledNLQC X Y (Fin 2 × Fin 2) QB (Fin 2 × Fin 2) (Fin 2 × Fin 2)) {δ : ℝ}
    (hP : ImplementsControlled P f (measureBell QB) δ) :
    ImplementsControlled (fMeasureOfBell P) f (measureIH QB) δ := by
  intro x y
  rw [fMeasureOfBell, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    ← measureBell_drop]
  refine (diamondError_channel_comp_le ((isChannel_channelOf isIsometry_dropFirst).kronMap
    (isChannel_channelOf isIsometry_dropFirst)) _ _).trans ?_
  refine (diamondError_comp_channel_le (isChannel_adConj (isIsometry_copyIso.kronecker
    isIsometry_one)) _ _).trans ?_
  exact hP x y

end NLQC.Papers.BluhmBeyondClifford
