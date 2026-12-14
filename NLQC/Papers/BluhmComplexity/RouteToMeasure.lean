module

public import NLQC.Core.Protocols.QubitBases

@[expose] public section

/-!
# `f`-route implies `f`-measure
-/

namespace NLQC.Papers.BluhmComplexity

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {X Y : Type}

/-! ### The components -/

/-- **The encoder** `|q⟩ ↦ |Φ_q⟩_{AB} |Φ_q⟩_{CD}`, `Φ_q = (|0q⟩ + |1,1+q⟩)/√2`, with the
registers ordered `((A, D), B), C`: amplitude `1/2` on `|a, d, b, c⟩` with `a + b = c + d = q`. -/
noncomputable def routeEncoder : Matrix (((Fin 2 × Fin 2) × Fin 2) × Fin 2) (Fin 2) ℂ :=
  fun r q => if r.1.1.1 + r.1.2 = q ∧ r.2 + r.1.1.2 = q then 1 / 2 else 0

theorem isIsometry_routeEncoder : IsIsometry routeEncoder := by
  ext q q'
  fin_cases q <;> fin_cases q' <;>
    simp [routeEncoder, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat] <;>
    norm_num

/-- Alice keeps `A` and sends `D` to Bob. -/
def midStine : Matrix (Fin 2 × (Fin 2 × Unit)) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).submatrix
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique (Fin 2) Unit)) id

theorem isIsometry_midStine : IsIsometry midStine :=
  isIsometry_one.submatrix_equiv _ (Equiv.refl _)

/-- The resource-free protocol in which Alice keeps `A` and sends `D`. -/
def routeMid : ControlledNLQC X Y (Fin 2 × Fin 2) Unit (Fin 2) (Fin 2) :=
  aliceLocal (fun _ => midStine) (fun _ => isIsometry_midStine)

theorem channel_routeMid (x : X) (y : Y) :
    (routeMid (X := X) (Y := Y)).channel x y = adConj (dropUnit (Fin 2 × Fin 2)) := by
  rw [routeMid, channel_aliceLocal]
  ext Z i j
  simp [aliceLocalStine, midStine, dropUnit, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

/-- Bob's (trivial) inputs to the three sub-protocols. -/
def bobPrep : Matrix ((Unit × Unit) × Unit) Unit ℂ := fun _ _ => 1

theorem isIsometry_bobPrep : IsIsometry bobPrep := by
  ext
  simp [bobPrep, Matrix.mul_apply]

/-- The registers before the final measurements: Alice `((A, B_A), C_A)`, Bob
`((D, B_B), C_B)`. -/
abbrev Regs := ((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)

/-- **Assembling the protocol** from the two routing channels `Φ` (system `B`) and `Ψ`
(system `C`): encode, keep `A`, send `D`, route `B` and `C`. -/
noncomputable def assemble (Φ Ψ : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ] Matrix Regs Regs ℂ :=
  ((reindexMap (medialEquiv (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2) (Fin 2))).comp
    ((kronMap ((reindexMap (medialEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))).comp
      ((kronMap (adConj (dropUnit (Fin 2 × Fin 2))) Φ).comp
        (reindexMap (medialEquiv (Fin 2 × Fin 2) (Fin 2) Unit Unit)))) Ψ).comp
      (reindexMap (medialEquiv ((Fin 2 × Fin 2) × Fin 2) (Fin 2) (Unit × Unit) Unit)))).comp
    (adConj (routeEncoder ⊗ₖ bobPrep))

/-- The ideal state after routing: for `f = 0` Alice holds `A, B` and Bob `C, D`; for `f = 1`
Alice holds `A, C` and Bob `B, D`. The other registers hold `|0⟩`. -/
noncomputable def idealIso (b : Bool) : Matrix Regs (Fin 2 × Unit) ℂ :=
  fun o q => if b then
      (if o.1.1.2 = 0 ∧ o.2.2 = 0 then routeEncoder (((o.1.1.1, o.2.1.1), o.2.1.2), o.1.2) q.1
        else 0)
    else (if o.2.1.2 = 0 ∧ o.1.2 = 0 then routeEncoder (((o.1.1.1, o.2.1.1), o.1.1.2), o.2.2) q.1
        else 0)

theorem routeTarget_unit (b : Bool) :
    routeTarget Unit (0 : Fin 2) b = adConj (routeEmb (0 : Fin 2) b * dropUnit (Fin 2)) := by
  rw [routeTarget, ptraceB_unit_eq_adConj, adConj_comp_adConj]

theorem assemble_ideal (b : Bool) :
    assemble (routeTarget Unit 0 b) (routeTarget Unit 0 (!b)) = adConj (idealIso b) := by
  rw [assemble, routeTarget_unit, routeTarget_unit, kronMap_adConj, reindex_adConj_reindex,
    kronMap_adConj, reindex_adConj_reindex, adConj_comp_adConj]
  congr 1
  ext ⟨⟨⟨a, bA⟩, cA⟩, ⟨⟨d, bB⟩, cB⟩⟩ ⟨q, u⟩
  cases b <;>
  simp [idealIso, routeEmb, keepStine, resetStine, dropUnit, bobPrep, Matrix.mul_apply,
    Matrix.one_apply, Fintype.sum_prod_type, kroneckerMap_apply] <;>
  fin_cases a <;> fin_cases bA <;> fin_cases cA <;> fin_cases d <;> fin_cases bB <;>
    fin_cases cB <;> simp

/-! ### The final measurements -/

/-- Alice measures `(A, B_A, C_A)` in the bases `(I, I, I)` (`f = 0`) or `(H, I, H)` (`f = 1`). -/
noncomputable def aliceBasis (b : Bool) : (Fin 2 × Fin 2) × Fin 2 → (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun l q => qubitBasis b l.1.1 q.1.1 * compVec l.1.2 q.1.2 * qubitBasis b l.2 q.2

/-- Alice outputs `a + b` (`f = 0`) or `a + c` (`f = 1`). -/
def aliceLabel (b : Bool) (l : (Fin 2 × Fin 2) × Fin 2) : Fin 2 :=
  if b then l.1.1 + l.2 else l.1.1 + l.1.2

/-- Bob measures `(D, B_B, C_B)` in the bases `(I, I, I)` (`f = 0`) or `(H, H, I)` (`f = 1`). -/
noncomputable def bobBasis (b : Bool) : (Fin 2 × Fin 2) × Fin 2 → (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun l q => qubitBasis b l.1.1 q.1.1 * qubitBasis b l.1.2 q.1.2 * compVec l.2 q.2

/-- Bob outputs `d + c` (`f = 0`) or `d + b` (`f = 1`). -/
def bobLabel (b : Bool) (l : (Fin 2 × Fin 2) × Fin 2) : Fin 2 :=
  if b then l.1.1 + l.1.2 else l.1.1 + l.2

theorem aliceBasis_complete (b : Bool) (q q' : (Fin 2 × Fin 2) × Fin 2) :
    ∑ l, aliceBasis b l q * star (aliceBasis b l q') = if q = q' then 1 else 0 :=
  complete_prod (complete_prod (qubitBasis_complete b) compVec_complete)
    (qubitBasis_complete b) q q'

theorem bobBasis_complete (b : Bool) (q q' : (Fin 2 × Fin 2) × Fin 2) :
    ∑ l, bobBasis b l q * star (bobBasis b l q') = if q = q' then 1 else 0 :=
  complete_prod (complete_prod (qubitBasis_complete b) (qubitBasis_complete b))
    compVec_complete q q'

/-- Where the four encoded qubits end up after ideal routing. -/
def embReg (b : Bool) (r : ((Fin 2 × Fin 2) × Fin 2) × Fin 2) : Regs :=
  if b then (((r.1.1.1, 0), r.2), ((r.1.1.2, r.1.2), 0))
    else (((r.1.1.1, r.1.2), 0), ((r.1.1.2, 0), r.2))

/-- The four encoded qubits `((A, D), B), C` read off from the registers. -/
def coreOf (b : Bool) (o : Regs) : ((Fin 2 × Fin 2) × Fin 2) × Fin 2 :=
  if b then (((o.1.1.1, o.2.1.1), o.2.1.2), o.1.2) else (((o.1.1.1, o.2.1.1), o.1.1.2), o.2.2)

/-- The registers that hold `|0⟩` after ideal routing are `0`. -/
def junkFree (b : Bool) (o : Regs) : Prop :=
  if b then o.1.1.2 = 0 ∧ o.2.2 = 0 else o.2.1.2 = 0 ∧ o.1.2 = 0

instance (b : Bool) (o : Regs) : Decidable (junkFree b o) := by
  unfold junkFree
  infer_instance

theorem eq_embReg_iff (b : Bool) (o : Regs) (r : ((Fin 2 × Fin 2) × Fin 2) × Fin 2) :
    o = embReg b r ↔ junkFree b o ∧ r = coreOf b o := by
  obtain ⟨⟨⟨a, bA⟩, cA⟩, ⟨⟨d, bB⟩, cB⟩⟩ := o
  obtain ⟨⟨⟨a', d'⟩, b'⟩, c'⟩ := r
  cases b <;> simp [embReg, junkFree, coreOf] <;> tauto

theorem idealIso_apply (b : Bool) (o : Regs) (q : Fin 2 × Unit) :
    idealIso b o q = if junkFree b o then routeEncoder (coreOf b o) q.1 else 0 := by
  cases b <;> rfl

/-- The placement isometry of `embReg`. -/
def place (b : Bool) : Matrix Regs (((Fin 2 × Fin 2) × Fin 2) × Fin 2) ℂ :=
  fun o r => if o = embReg b r then 1 else 0

theorem idealIso_eq (b : Bool) : idealIso b = place b * routeEncoder * dropUnit (Fin 2) := by
  ext o ⟨q, u⟩
  simp only [idealIso_apply, Matrix.mul_apply, place, eq_embReg_iff, ite_and, ite_mul, one_mul,
    zero_mul, dropUnit, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodUnique_apply, id_eq]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero]
  split_ifs <;> fin_cases q <;> simp

theorem place_conjTranspose_mulVec (b : Bool) (u : Regs → ℂ) :
    (place b)ᴴ *ᵥ u = fun r => u (embReg b r) := by
  ext r
  simp [place, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- The measurement bases on the four encoded qubits `((A, D), B), C`. -/
noncomputable def coreBasis (b : Bool) (la lb lc ld : Fin 2)
    (r : ((Fin 2 × Fin 2) × Fin 2) × Fin 2) : ℂ :=
  qubitBasis b la r.1.1.1 * qubitBasis b ld r.1.1.2 * qubitBasis b lb r.1.2 * qubitBasis b lc r.2

/-- The weight of the outcome `(la, lb, lc, ld)` on the encoded state. -/
noncomputable def coreCoef (b : Bool) (la lb lc ld : Fin 2) : ℂ :=
  if b then (if la = lb ∧ lc = ld then ((Real.sqrt 2)⁻¹ : ℂ) else 0)
    else (if la + lb = lc + ld then 1 / 2 else 0)

/-- **The four-qubit computation**: measuring the encoded state in the computational basis
gives `a + b = c + d = q`; in the Hadamard basis it gives `a = b`, `c = d` and `a + c = q`. -/
theorem routeEncoder_coreBasis_false (la lb lc ld q : Fin 2) :
    ∑ r, star (routeEncoder r q) * coreBasis false la lb lc ld r =
      coreCoef false la lb lc ld * qubitBasis false (la + lb) q := by
  fin_cases la <;> fin_cases lb <;> fin_cases lc <;> fin_cases ld <;> fin_cases q <;>
    simp [routeEncoder, coreBasis, coreCoef, qubitBasis, compVec, Fintype.sum_prod_type,
      map_ofNat]

theorem sum_routeEncoder (q : Fin 2) (F : ((Fin 2 × Fin 2) × Fin 2) × Fin 2 → ℂ) :
    ∑ r, star (routeEncoder r q) * F r = 1 / 2 * ∑ a, ∑ c, F (((a, c + q), a + q), c) := by
  fin_cases q <;> simp [routeEncoder, Fintype.sum_prod_type, map_ofNat] <;> ring

theorem sum_hadVec_mul_hadVec (x y q : Fin 2) :
    ∑ a, hadVec x a * hadVec y (a + q) =
      if x = y then (if y = 1 ∧ q = 1 then -1 else 1) else 0 := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by rw [sq]; exact sqrt_two_inv_mul_self
  fin_cases x <;> fin_cases y <;> fin_cases q <;> simp [hadVec] <;> ring_nf <;> simp only [h2] <;>
    norm_num

theorem routeEncoder_coreBasis_true (la lb lc ld q : Fin 2) :
    ∑ r, star (routeEncoder r q) * coreBasis true la lb lc ld r =
      coreCoef true la lb lc ld * qubitBasis true (la + lc) q := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by rw [sq]; exact sqrt_two_inv_mul_self
  rw [sum_routeEncoder]
  have hs : ∑ a, ∑ c, coreBasis true la lb lc ld (((a, c + q), a + q), c) =
      (∑ a, hadVec la a * hadVec lb (a + q)) * ∑ c, hadVec lc c * hadVec ld (c + q) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [coreBasis, qubitBasis, ↓reduceIte]
    ring
  rw [hs, sum_hadVec_mul_hadVec, sum_hadVec_mul_hadVec]
  fin_cases la <;> fin_cases lb <;> fin_cases lc <;> fin_cases ld <;> fin_cases q <;>
    simp [coreCoef, qubitBasis, hadVec] <;> ring_nf <;> simp only [h2]

/-- The weight of the outcome `l` of the final measurements on the ideal state: the reset
registers give `0`, and the rest is `coreCoef`. -/
noncomputable def outcomeCoef (b : Bool)
    (l : ((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)) : ℂ :=
  if b then compVec l.1.1.2 0 * compVec l.2.2 0 * coreCoef true l.1.1.1 l.2.1.2 l.1.2 l.2.1.1
    else compVec l.1.2 0 * compVec l.2.1.2 0 * coreCoef false l.1.1.1 l.1.1.2 l.2.2 l.2.1.1

theorem basis_embReg (b : Bool) (l : ((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2))
    (r : ((Fin 2 × Fin 2) × Fin 2) × Fin 2) :
    aliceBasis b l.1 (embReg b r).1 * bobBasis b l.2 (embReg b r).2 =
      (if b then compVec l.1.1.2 0 * compVec l.2.2 0 *
          coreBasis true l.1.1.1 l.2.1.2 l.1.2 l.2.1.1 r
        else compVec l.1.2 0 * compVec l.2.1.2 0 *
          coreBasis false l.1.1.1 l.1.1.2 l.2.2 l.2.1.1 r) := by
  cases b <;> simp only [aliceBasis, bobBasis, embReg, coreBasis, qubitBasis, Bool.false_eq_true,
    ↓reduceIte] <;> ring

/-- **The final measurements on the ideal state**: each outcome `l` leaves the input in a
multiple of the basis vector labelled by Alice's output. -/
theorem idealIso_mulVec (b : Bool) (l : ((Fin 2 × Fin 2) × Fin 2) × ((Fin 2 × Fin 2) × Fin 2)) :
    (idealIso b)ᴴ *ᵥ (fun o => aliceBasis b l.1 o.1 * bobBasis b l.2 o.2) =
      outcomeCoef b l • ((dropUnit (Fin 2))ᴴ *ᵥ qubitBasis b (aliceLabel b l.1)) := by
  rw [idealIso_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, place_conjTranspose_mulVec, dropUnit_conjTranspose_mulVec,
    dropUnit_conjTranspose_mulVec]
  ext ⟨q, u⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.smul_apply, smul_eq_mul,
    basis_embReg]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, outcomeCoef, aliceLabel]
    simp_rw [mul_left_comm (star _) (compVec _ _ * compVec _ _), ← Finset.mul_sum,
      routeEncoder_coreBasis_false, mul_assoc]
  · simp only [↓reduceIte, outcomeCoef, aliceLabel]
    simp_rw [mul_left_comm (star _) (compVec _ _ * compVec _ _), ← Finset.mul_sum,
      routeEncoder_coreBasis_true, mul_assoc]

/-- **Counting outcomes**: the outcome weights add up to the measure-and-copy channel. -/
theorem sum_outcomeCoef (b : Bool) (F : Fin 2 → ℂ) (o : Fin 2 × Fin 2) :
    (∑ l, if (aliceLabel b l.1, bobLabel b l.2) = o then
        star (outcomeCoef b l) * outcomeCoef b l * F (aliceLabel b l.1) else 0) =
      ∑ i, if (i, i) = o then F i else 0 := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by rw [sq]; exact sqrt_two_inv_mul_self
  obtain ⟨o₁, o₂⟩ := o
  cases b <;> fin_cases o₁ <;> fin_cases o₂ <;>
    simp [outcomeCoef, coreCoef, compVec, aliceLabel, bobLabel, Fintype.sum_prod_type,
      map_ofNat] <;> ring_nf <;> simp only [h2] <;> ring

/-- The final measurements of both parties. -/
noncomputable def finalMeasure (b : Bool) :
    Matrix Regs Regs ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMap (measureMap (aliceBasis b) (aliceLabel b)) (measureMap (bobBasis b) (bobLabel b))

/-- **Exactness with ideal routing**: measuring the ideal state gives `f`-measure`(I, H)`. -/
theorem finalMeasure_ideal (b : Bool) :
    (finalMeasure b).comp (adConj (idealIso b)) = measureIH Unit b := by
  rw [finalMeasure, kronMap_measureMap, measureMap_comp_adConj, measureIH,
    ptraceB_unit_eq_adConj, measureCopy_eq_measureMap, measureMap_comp_adConj]
  apply measureMap_congr
  intro o Z
  simp only [idealIso_mulVec, qform_smul_vec]
  exact sum_outcomeCoef b (fun i => qform ((dropUnit (Fin 2))ᴴ *ᵥ qubitBasis b i) Z) o

theorem isChannel_finalMeasure (b : Bool) : IsChannel (finalMeasure b) :=
  (isChannel_measureMap _ (aliceBasis_complete b)).kronMap
    (isChannel_measureMap _ (bobBasis_complete b))

/-- **Errors add**: the assembled channels are `ε_Φ + ε_Ψ` apart. -/
theorem diamondError_assemble {Φ Φ' Ψ Ψ' : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ →ₗ[ℂ]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΦ : IsChannel Φ) (hΦ' : IsChannel Φ')
    (hΨ : IsChannel Ψ) :
    diamondError (assemble Φ Ψ) (assemble Φ' Ψ') ≤ diamondError Φ Φ' + diamondError Ψ Ψ' := by
  have hD := isChannel_adConj (isIsometry_dropUnit (Fin 2 × Fin 2))
  have hinner : diamondError
      ((reindexMap (medialEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))).comp
        ((kronMap (adConj (dropUnit (Fin 2 × Fin 2))) Φ).comp
          (reindexMap (medialEquiv (Fin 2 × Fin 2) (Fin 2) Unit Unit))))
      ((reindexMap (medialEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))).comp
        ((kronMap (adConj (dropUnit (Fin 2 × Fin 2))) Φ').comp
          (reindexMap (medialEquiv (Fin 2 × Fin 2) (Fin 2) Unit Unit)))) ≤
      diamondError Φ Φ' := by
    refine (diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
      ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
        ((diamondError_kronMap_le hΦ hD).trans ?_))
    rw [diamondError_self, zero_add]
  have hΦ'' : IsChannel ((reindexMap (medialEquiv (Fin 2) (Fin 2) (Fin 2) (Fin 2))).comp
      ((kronMap (adConj (dropUnit (Fin 2 × Fin 2))) Φ').comp
        (reindexMap (medialEquiv (Fin 2 × Fin 2) (Fin 2) Unit Unit)))) :=
    (isChannel_reindexMap _).comp ((hD.kronMap hΦ').comp (isChannel_reindexMap _))
  unfold assemble
  exact (diamondError_comp_channel_le
    (isChannel_adConj (isIsometry_routeEncoder.kronecker isIsometry_bobPrep)) _ _).trans
    ((diamondError_channel_comp_le (isChannel_reindexMap _) _ _).trans
      ((diamondError_comp_channel_le (isChannel_reindexMap _) _ _).trans
        ((diamondError_kronMap_le hΨ hΦ'').trans (add_le_add hinner le_rfl))))

/-! ### The protocol -/

/-- **The construction of `lem:frouteTOfmeasure`.** Alice encodes `|q⟩ ↦ |Φ_q⟩_{AB}|Φ_q⟩_{CD}`,
keeps `A`, sends `D`, routes `B` with the `f`-routing protocol `P` and `C` with its role swap
(which routes `¬f`); the party not receiving a routed system resets its copy to `|0⟩`. In the
second round both parties measure their registers in the computational (`f = 0`) or Hadamard
(`f = 1`) basis and output the parity of the two relevant outcomes. -/
noncomputable def routeToMeasure (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2) :=
  ((((routeMid (X := X) (Y := Y)).par (cleanRoute P f 0)).par
      (cleanRoute P.swapRoles (fun x y => !f x y) 0)).pre (fun _ => routeEncoder)
      (fun _ => bobPrep) (fun _ => isIsometry_routeEncoder) (fun _ => isIsometry_bobPrep)).post
    (fun x y => measureMapStine (aliceBasis (f x y)) (aliceLabel (f x y)))
    (fun x y => measureMapStine (bobBasis (f x y)) (bobLabel (f x y)))
    (fun x y => isIsometry_measureMapStine _ (aliceBasis_complete (f x y)))
    (fun x y => isIsometry_measureMapStine _ (bobBasis_complete (f x y)))

theorem channel_routeToMeasure (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) (x : X) (y : Y) :
    (routeToMeasure P f).channel x y = (finalMeasure (f x y)).comp
      (assemble ((cleanRoute P f 0).channel x y)
        ((cleanRoute P.swapRoles (fun x y => !f x y) 0).channel x y)) := by
  rw [routeToMeasure, ControlledNLQC.channel_post, ControlledNLQC.channel_pre,
    ControlledNLQC.channel_par, ControlledNLQC.channel_par, channel_routeMid,
    ← measureMap_eq_channelOf, ← measureMap_eq_channelOf]
  rfl

/-- **`f`-route ⇒ `f`-measure** (`lem:frouteTOfmeasure` of arXiv:2505.23893v3): an `f`-routing
protocol with diamond error `δ` gives an `f`-measure`(I, H)` protocol with diamond error `2δ`,
using the routing protocol twice (`routeToMeasure_resource`). -/
theorem routing_to_measurement {P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2)}
    {f : X → Y → Bool} {δ : ℝ} (h : IsRoute P f δ) :
    ImplementsControlled (routeToMeasure P f) f (measureIH Unit) (2 * δ) := by
  intro x y
  have h1 := h.cleanRoute (0 : Fin 2) x y
  have h2 := h.swapRoles.cleanRoute (0 : Fin 2) x y
  rw [channel_routeToMeasure, ← finalMeasure_ideal, ← assemble_ideal]
  calc _ ≤ diamondError (assemble ((cleanRoute P f 0).channel x y)
        ((cleanRoute P.swapRoles (fun x y => !f x y) 0).channel x y))
        (assemble (routeTarget Unit 0 (f x y)) (routeTarget Unit 0 (!f x y))) :=
        diamondError_channel_comp_le (isChannel_finalMeasure _) _ _
    _ ≤ δ + δ := (diamondError_assemble (ControlledNLQC.isChannel_channel _ x y)
        (isChannel_routeTarget 0 _) (ControlledNLQC.isChannel_channel _ x y)).trans
        (add_le_add h1 h2)
    _ = 2 * δ := by ring

/-- The resource of `routeToMeasure P f` is two copies of the resource of `P`. -/
theorem routeToMeasure_resource (P : ControlledNLQC X Y (Fin 2) Unit (Fin 2) (Fin 2))
    (f : X → Y → Bool) (r : ((Unit × P.RA) × P.RA) × ((Unit × P.RB) × P.RB)) :
    (routeToMeasure P f).resource r =
      P.resource (r.1.1.2, r.2.1.2) * P.resource (r.1.2, r.2.2) := by
  simp [routeToMeasure, ControlledNLQC.post, ControlledNLQC.pre, ControlledNLQC.par, cleanRoute,
    ControlledNLQC.swapRoles, routeMid, aliceLocal]

end NLQC.Papers.BluhmComplexity
