module

public import NLQC.Core.Channels.ChoiParallel
public import NLQC.Core.Protocols.ParallelOps

@[expose] public section

/-!
# Choi entropy of `k` parallel two-qubit gates

For `U : Fin k → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`, the parallel gate
`parallelGate U = ⊗ᵢ Uᵢ` (Alice holds the first qubit of every pair) has
`S(Choi(⊗ᵢ Uᵢ)) = ∑ᵢ S(Choi(Uᵢ))` (`choiEntropy_parallelGate`), by induction
on `k`: splitting off the first pair, `parallelGate U` is `U₀ ⊗ parallelGate U'`
up to a local reindexing (`parallelGate_succ`), the Choi entropy is invariant
under local reindexings (`choiEntropy_submatrix_prodCongr`) and additive over
`tensorGate` (`choiEntropy_tensorGate`).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

section Reindex

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A]
  [DecidableEq B] [DecidableEq A'] [DecidableEq B']

omit [DecidableEq B] in
/-- The Choi entropy is invariant under local relabelings of both parties. -/
theorem choiEntropy_submatrix_prodCongr (eA : A ≃ A') (eB : B ≃ B')
    (W : Matrix (A' × B') (A' × B') ℂ) :
    choiEntropy (W.submatrix (eA.prodCongr eB) (eA.prodCongr eB)) = choiEntropy W := by
  have hA : invSqrtCard A = invSqrtCard A' := by
    rw [invSqrtCard, invSqrtCard, Fintype.card_congr eA]
  have hB : invSqrtCard B = invSqrtCard B' := by
    rw [invSqrtCard, invSqrtCard, Fintype.card_congr eB]
  have h : choiVector (W.submatrix (eA.prodCongr eB) (eA.prodCongr eB)) =
      fun p => choiVector W ((eA.prodCongr eA) p.1, (eB.prodCongr eB) p.2) := by
    funext ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
    simp only [choiVector, submatrix_apply, Equiv.prodCongr_apply, Prod.map, hA, hB]
  unfold choiEntropy
  rw [h, resourceEntropy_reindex]

end Reindex

/-- The Choi entropy of the identity gate is zero. -/
theorem choiEntropy_one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] : choiEntropy (1 : Matrix (A × B) (A × B) ℂ) = 0 := by
  have hX : ∀ k l : Unit, ∑ i, ∑ j, star ((1 : Matrix A A ℂ) i j) * (1 : Matrix A A ℂ) i j =
      if k = l then (Fintype.card A : ℂ) else 0 := fun _ _ => by
    simp [Matrix.one_apply]
  have hY : ∀ k l : Unit, ∑ i, ∑ j, star ((1 : Matrix B B ℂ) i j) * (1 : Matrix B B ℂ) i j =
      if k = l then (Fintype.card B : ℂ) else 0 := fun _ _ => by
    simp [Matrix.one_apply]
  rw [choiEntropy_of_decomp (fun _ : Unit => (1 : Matrix A A ℂ)) (fun _ => (1 : Matrix B B ℂ))
    hX hY (fun _ => 1) (by simp)]
  simp

/-- Splitting off the first pair: `⊗ᵢ Uᵢ = U₀ ⊗ (⊗_{i ≥ 1} Uᵢ)` up to a local
reindexing. -/
theorem parallelGate_succ {k : ℕ} (U : Fin (k + 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    parallelGate U = (tensorGate (U 0) (parallelGate fun i : Fin k => U i.succ)).submatrix
      ((Fin.consEquiv fun _ => Fin 2).symm.prodCongr (Fin.consEquiv fun _ => Fin 2).symm)
      ((Fin.consEquiv fun _ => Fin 2).symm.prodCongr (Fin.consEquiv fun _ => Fin 2).symm) := by
  ext p q
  simp only [parallelGate, of_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    tensorGate_apply, Fin.prod_univ_succ]
  rfl

theorem parallelGate_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) :
    parallelGate U ∈ unitaryGroup ((ι → Fin 2) × (ι → Fin 2)) ℂ := by
  rw [parallelGate_eq_reindex, coe_reindexAlgEquiv, reindex_apply, mem_unitaryGroup_iff']
  exact IsIsometry.submatrix_equiv
    (show IsIsometry (piMat U) from mem_unitaryGroup_iff'.mp (piMat_mem_unitaryGroup hU)) _ _

/-- **Additivity over parallel two-qubit gates**: `S(Choi(⊗ᵢ Uᵢ)) = ∑ᵢ S(Choi(Uᵢ))`. -/
theorem choiEntropy_parallelGate {k : ℕ}
    (U : Fin k → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : ∀ i, U i ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) :
    choiEntropy (parallelGate U) = ∑ i, choiEntropy (U i) := by
  induction k with
  | zero =>
    have h1 : parallelGate U = 1 := by
      ext p q
      have hp : p = q := Subsingleton.elim _ _
      subst hp
      simp [parallelGate]
    rw [h1, choiEntropy_one, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    have hU' : parallelGate (fun i : Fin k => U i.succ) ∈
        unitaryGroup ((Fin k → Fin 2) × (Fin k → Fin 2)) ℂ :=
      parallelGate_mem_unitaryGroup (U := fun i : Fin k => U i.succ) fun i => hU i.succ
    rw [parallelGate_succ, choiEntropy_submatrix_prodCongr (Fin.consEquiv fun _ => Fin 2).symm
      (Fin.consEquiv fun _ => Fin 2).symm]
    rw [choiEntropy_tensorGate (hU 0) hU', ih (fun i => U i.succ) (fun i => hU i.succ),
      Fin.sum_univ_succ]

end NLQC.Core
