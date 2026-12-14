module

public import NLQC.Core.Protocols.HermitianInvolution

@[expose] public section

/-!
# Tensor products of matrix families (`piMat`) and parallel two-qubit gates (`parallelGate`)
-/

namespace NLQC.Core

open Matrix Complex
open scoped Kronecker

section PiMat

variable {ι : Type} [Fintype ι] {n : Type}

/-- The tensor product `⊗ᵢ Mᵢ` of a finite family of square matrices. -/
def piMat (M : ι → Matrix n n ℂ) : Matrix (ι → n) (ι → n) ℂ :=
  Matrix.of fun p q => ∏ i, M i (p i) (q i)

theorem piMat_apply (M : ι → Matrix n n ℂ) (p q : ι → n) :
    piMat M p q = ∏ i, M i (p i) (q i) := rfl

theorem piMat_mul [DecidableEq ι] [Fintype n] (M N : ι → Matrix n n ℂ) :
    piMat (M * N) = piMat M * piMat N := by
  ext p q
  simp only [piMat_apply, Pi.mul_apply, Matrix.mul_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

theorem piMat_one [DecidableEq n] : piMat (1 : ι → Matrix n n ℂ) = 1 := by
  ext p q
  simp only [piMat_apply, Pi.one_apply, Matrix.one_apply]
  by_cases h : p = q
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [h]

/-- `piMat` as a monoid hom on the product monoid. -/
def piMatHom [DecidableEq ι] [Fintype n] [DecidableEq n] :
    (ι → Matrix n n ℂ) →* Matrix (ι → n) (ι → n) ℂ where
  toFun := piMat
  map_one' := piMat_one
  map_mul' := piMat_mul

theorem conjTranspose_piMat (M : ι → Matrix n n ℂ) :
    (piMat M)ᴴ = piMat fun i => (M i)ᴴ := by
  ext p q
  simp [piMat_apply, conjTranspose_apply]

/-- A tensor product of unitaries is unitary. -/
theorem piMat_mem_unitaryGroup [DecidableEq ι] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n ℂ} (hM : ∀ i, M i ∈ unitaryGroup n ℂ) :
    piMat M ∈ unitaryGroup (ι → n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_piMat, ← piMat_mul]
  convert piMat_one (ι := ι) (n := n) using 2
  funext i
  have := mem_unitaryGroup_iff'.mp (hM i)
  rwa [star_eq_conjTranspose] at this

/-- The operator `σ` on qubit `i` of a party, identity on its other qubits. -/
def siteOp [DecidableEq ι] (i : ι) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  piMat (Pi.mulSingle i σ)

theorem siteOp_isHermitianInvolution [DecidableEq ι] (i : ι) {σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : IsHermitianInvolution σ) : IsHermitianInvolution (siteOp i σ) where
  isHermitian := by
    rw [IsHermitian, siteOp, conjTranspose_piMat]
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp [hσ.isHermitian.eq]
    · simp [Pi.mulSingle_eq_of_ne h]
  mul_self := by
    rw [siteOp, ← piMat_mul, ← Pi.mulSingle_mul, hσ.mul_self, Pi.mulSingle_one, piMat_one]

end PiMat

section Parallel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The reindexing `(ι → Fin 2 × Fin 2) ≃ (ι → Fin 2) × (ι → Fin 2)`: Alice's and
Bob's qubits of all pairs. -/
abbrev pairEquiv (ι : Type) : (ι → Fin 2 × Fin 2) ≃ (ι → Fin 2) × (ι → Fin 2) :=
  Equiv.arrowProdEquivProdArrow ι (fun _ => Fin 2) (fun _ => Fin 2)

/-- The parallel gate `⊗ᵢ Uᵢ`, with `Uᵢ` acting on the pair `(a_i, b_i)`. -/
def parallelGate (U : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2)) ℂ :=
  Matrix.of fun p q => ∏ i, U i (p.1 i, p.2 i) (q.1 i, q.2 i)

theorem parallelGate_eq_reindex (U : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    parallelGate U = reindexAlgEquiv ℂ ℂ (pairEquiv ι) (piMat U) := by
  ext p q
  simp [parallelGate, piMat_apply, reindex_apply]

/-- `parallelGate` as a monoid hom on the product monoid. -/
def parallelGateHom : (ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) →*
    Matrix ((ι → Fin 2) × (ι → Fin 2)) ((ι → Fin 2) × (ι → Fin 2)) ℂ :=
  (reindexAlgEquiv ℂ ℂ (pairEquiv ι)).toRingEquiv.toMonoidHom.comp piMatHom

theorem parallelGateHom_apply (U : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    parallelGateHom U = parallelGate U :=
  (parallelGate_eq_reindex U).symm

theorem parallelGate_mul (U V : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    parallelGate (fun i => U i * V i) = parallelGate U * parallelGate V := by
  rw [← parallelGateHom_apply, ← parallelGateHom_apply, ← parallelGateHom_apply, ← map_mul]
  rfl

omit [DecidableEq ι] in
theorem parallelGate_smul (c : ι → ℂ)
    (U : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    parallelGate (fun i => c i • U i) = (∏ i, c i) • parallelGate U := by
  ext p q
  simp [parallelGate, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- Local tensor products: `⊗ᵢ (Aᵢ ⊗ Bᵢ) = (⊗ᵢ Aᵢ) ⊗ (⊗ᵢ Bᵢ)`. -/
theorem parallelGate_kronecker (A B : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    parallelGate (fun i => A i ⊗ₖ B i) = piMat A ⊗ₖ piMat B := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp [parallelGate, piMat_apply, Finset.prod_mul_distrib]

end Parallel

end NLQC.Core
