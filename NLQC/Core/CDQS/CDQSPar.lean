module

public import NLQC.Core.CDQS.CDQS
public import NLQC.Core.Protocols.StateTests
public import NLQC.Core.Games.QPVBounds

@[expose] public section

/-!
# Parallel composition of CDQS' protocols

`CDQS.par C C'`: run two CDQS protocols side by side with the product resource; the secret is
the pair. For classical secrets: `secretState_par` (the messages are the tensor product),
`CDQS.CorrectC.par` (failure probabilities add) and `CDQS.SecureC.par` (trace distances add,
`traceDist_kronecker_le`). Used for the two CDQS' instances of `thm:CDQS'toCDQS` in
arXiv:2505.23893v3.
-/

namespace NLQC.Core

open Matrix NLQC NLQC.Core.Broadcast
open scoped Kronecker ComplexOrder

namespace CDQS

variable {X Y S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

/-- **Parallel composition** with the product resource and the pair as secret. -/
@[reducible] def par (C : CDQS X Y S) (C' : CDQS X Y S') : CDQS X Y (S × S') where
  RA := C.RA × C'.RA
  RB := C.RB × C'.RB
  MA := C.MA × C'.MA
  MB := C.MB × C'.MB
  EA := C.EA × C'.EA
  EB := C.EB × C'.EB
  resource r := C.resource (r.1.1, r.2.1) * C'.resource (r.1.2, r.2.2)
  resource_unit := ControlledNLQC.isUnitVector_prod C.resource_unit C'.resource_unit
  encA x := (C.encA x ⊗ₖ C'.encA x).submatrix (medialEquiv C.MA C'.MA C.EA C'.EA)
    (medialEquiv S S' C.RA C'.RA)
  encB y := (C.encB y ⊗ₖ C'.encB y).submatrix (medialEquiv C.MB C'.MB C.EB C'.EB) id
  encA_isometry x := ((C.encA_isometry x).kronecker (C'.encA_isometry x)).submatrix_equiv _ _
  encB_isometry y :=
    ((C.encB_isometry y).kronecker (C'.encB_isometry y)).submatrix_equiv _ (Equiv.refl _)

variable (C : CDQS X Y S) (C' : CDQS X Y S')

theorem par_stine_apply (x : X) (y : Y) (ma : C.MA) (ma' : C'.MA) (mb : C.MB) (mb' : C'.MB)
    (ea : C.EA) (ea' : C'.EA) (eb : C.EB) (eb' : C'.EB) (s : S) (s' : S') :
    (C.par C').stine x y (((ma, ma'), (mb, mb')), ((ea, ea'), (eb, eb'))) (s, s') =
      C.stine x y ((ma, mb), (ea, eb)) s * C'.stine x y ((ma', mb'), (ea', eb')) s' := by
  rw [stine_apply]
  change ∑ ra : C.RA × C'.RA, ∑ rb : C.RB × C'.RB,
      (C.encA x ⊗ₖ C'.encA x) ((ma, ea), (ma', ea')) ((s, ra.1), (s', ra.2)) *
      (C.encB y ⊗ₖ C'.encB y) ((mb, eb), (mb', eb')) rb *
      (C.resource (ra.1, rb.1) * C'.resource (ra.2, rb.2)) = _
  rw [stine_apply C, stine_apply C', Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun ra' _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rb _ => Finset.sum_congr rfl fun rb' _ => ?_
  simp only [kroneckerMap_apply]
  ring

theorem secretState_apply (C : CDQS X Y S) (x : X) (y : Y) (s : S) (m m' : C.MA × C.MB) :
    C.secretState x y s m m' = ∑ e, C.stine x y (m, e) s * star (C.stine x y (m', e) s) := by
  simp only [secretState, channel, channelOf_apply, ptraceB_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [ite_and, Finset.sum_ite_eq]

/-- The regrouping of the messages of a parallel composition. -/
abbrev parMsgEquiv : ((C.MA × C'.MA) × (C.MB × C'.MB)) ≃ ((C.MA × C.MB) × (C'.MA × C'.MB)) :=
  medialEquiv C.MA C'.MA C.MB C'.MB

/-- **The messages of a parallel composition** are the tensor product. -/
theorem secretState_par (x : X) (y : Y) (s : S) (s' : S') :
    (C.par C').secretState x y (s, s') =
      reindexMap (parMsgEquiv C C').symm (C.secretState x y s ⊗ₖ C'.secretState x y s') := by
  ext ⟨⟨ma1, ma1'⟩, ⟨mb1, mb1'⟩⟩ ⟨⟨ma2, ma2'⟩, ⟨mb2, mb2'⟩⟩
  rw [secretState_apply (C.par C')]
  simp only [reindexMap_apply, Matrix.submatrix_apply, Equiv.symm_symm, kroneckerMap_apply,
    secretState_apply, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ea _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun eb _ => Finset.sum_congr rfl fun ea' _ =>
    Finset.sum_congr rfl fun eb' _ => ?_
  rw [par_stine_apply, par_stine_apply, star_mul']
  simp only [parMsgEquiv, medialEquiv, Equiv.prodProdProdComm_apply]
  ring

variable {C C'}

/-- **Correctness of a parallel composition**: failure probabilities add. -/
theorem CorrectC.par {f : X → Y → Bool} {ε ε' : ℝ} (h : C.CorrectC f ε)
    (h' : C'.CorrectC f ε') : (C.par C').CorrectC f (ε + ε') := by
  intro x y hf
  obtain ⟨D, hD, hs⟩ := h x y hf
  obtain ⟨D', hD', hs'⟩ := h' x y hf
  refine ⟨(kronMap D D').comp (reindexMap (parMsgEquiv C C')),
    (hD.kronMap hD').comp (isChannel_reindexMap _), fun ⟨s, s'⟩ => ?_⟩
  have hρ := fun t => (C.isChannel_channel x y).posSemidef (posSemidef_single (ι := S) t)
  rw [LinearMap.comp_apply, secretState_par]
  have e : reindexMap (parMsgEquiv C C') (reindexMap (parMsgEquiv C C').symm
      (C.secretState x y s ⊗ₖ C'.secretState x y s')) =
        C.secretState x y s ⊗ₖ C'.secretState x y s' := by
    ext p q; simp
  rw [e, kronMap_kronecker, kroneckerMap_apply]
  have hρs : (C.secretState x y s).PosSemidef :=
    (C.isChannel_channel x y).posSemidef (posSemidef_single s)
  have hρs' : (C'.secretState x y s').PosSemidef :=
    (C'.isChannel_channel x y).posSemidef (posSemidef_single s')
  have hd := re_diag_le_one (hD.posSemidef hρs) (by rw [hD.trace_eq, secretState,
    (C.isChannel_channel x y).trace_eq, trace_single_eq_same]) s
  have hd' := re_diag_le_one (hD'.posSemidef hρs') (by rw [hD'.trace_eq, secretState,
    (C'.isChannel_channel x y).trace_eq, trace_single_eq_same]) s'
  have h1 := hs s
  have h2 := hs' s'
  change 1 - (ε + ε') ≤ (D (C.secretState x y s) s s * D' (C'.secretState x y s') s' s').re
  rw [Complex.mul_re, hd.2.2, hd'.2.2, mul_zero, sub_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr hd.2.1) (sub_nonneg.mpr hd'.2.1)]

/-- **Security of a parallel composition**: trace distances add. -/
theorem SecureC.par {f : X → Y → Bool} {δ δ' : ℝ} (h : C.SecureC f δ)
    (h' : C'.SecureC f δ') : (C.par C').SecureC f (δ + δ') := by
  intro x y hf
  obtain ⟨σ, hσ, hσ1, hd⟩ := h x y hf
  obtain ⟨σ', hσ', hσ1', hd'⟩ := h' x y hf
  refine ⟨reindexMap (parMsgEquiv C C').symm (σ ⊗ₖ σ'), (hσ.kronecker hσ').submatrix _, ?_,
    fun ⟨s, s'⟩ => ?_⟩
  · rw [trace_reindexMap, trace_kronecker, hσ1, hσ1', one_mul]
  · rw [secretState_par]
    have hr : ∀ A B : Matrix ((C.MA × C.MB) × (C'.MA × C'.MB))
        ((C.MA × C.MB) × (C'.MA × C'.MB)) ℂ,
        traceDist (reindexMap (parMsgEquiv C C').symm A) (reindexMap (parMsgEquiv C C').symm B) =
          traceDist A B := fun A B => by
      unfold traceDist
      rw [← map_sub, reindexMap_apply, traceNorm_submatrix_equiv]
    rw [hr]
    have hρ := (C.isChannel_channel x y).posSemidef (posSemidef_single s)
    have hρ1 : trace (C.secretState x y s) = 1 := by
      rw [secretState, (C.isChannel_channel x y).trace_eq, trace_single_eq_same]
    exact (traceDist_kronecker_le hρ hσ' hρ1 hσ1').trans (add_le_add (hd s) (hd' s'))

end CDQS

end NLQC.Core
