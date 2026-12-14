module

public import NLQC.Core.Localization.BasisEquivalence

@[expose] public section

/-!
# Localizability is invariant under basis equivalence

Source: Pauwels, Pozas-Kerstjens, Del Santo and Gisin, arXiv:2408.00831v2, `def:equivalence`
and the remark after it: equivalent measurements have the same entanglement cost of
localization.

For the corrected equivalence `M' = (U_A ⊗ U_B) S^s M Q` (`BasisEquiv`) and a maximally
entangled resource, a localization protocol for the PVM of `M` gives one for the PVM of `M'`:
the monomial `Q` relabels and rephases the basis vectors (the projectors only see the
relabelling), the local unitaries are applied by the parties (`IsLocalizable.of_isLUEquivalent`),
and the swap exchanges the laboratories (`LocalizesPOVM.swap`; `Φ⁺` is swap symmetric).
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

theorem pureState_smul_of_norm {c : ℂ} (hc : ‖c‖ = 1) (x : Q2 → ℂ) :
    pureState (c • x) = pureState x := by
  have h1 : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  ext i j
  simp only [pureState_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  linear_combination (x i * star (x j)) * h1

theorem pvmColumn_mul (A N : Matrix Q2 Q2 ℂ) (c : Q2) :
    pvmColumn (A * N) c = A *ᵥ pvmColumn N c := by
  funext p
  simp only [pvmColumn_apply, Matrix.mul_apply, mulVec, dotProduct]

theorem pvmColumn_mul_monomial {N Q : Matrix Q2 Q2 ℂ} {f : Q2 → Q2}
    (hQ : ∀ j m, m ≠ f j → Q m j = 0) (c : Q2) :
    pvmColumn (N * Q) c = Q (f c) c • pvmColumn N (f c) := by
  funext p
  simp only [pvmColumn_apply, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (f c) (fun m _ hm => by rw [hQ c m hm, mul_zero]) (by simp)]
  ring

theorem isLUEquivalent_of_basisEquiv {N : Matrix Q2 Q2 ℂ} {UA UB : Matrix (Fin 2) (Fin 2) ℂ}
    {Q : Matrix Q2 Q2 ℂ} (hA : UA ∈ unitaryGroup (Fin 2) ℂ) (hB : UB ∈ unitaryGroup (Fin 2) ℂ)
    (hQ : IsMonomialUnitary Q) :
    IsLUEquivalent (pvmColumn N) (pvmColumn ((UA ⊗ₖ UB) * N * Q)) := by
  obtain ⟨f, hf⟩ := hQ.exists_perm
  refine ⟨UA, hA, UB, hB, f, fun c => ?_⟩
  rw [pvmColumn_mul_monomial (fun j m hm => (hf j).2 m hm), pureState_smul_of_norm (hf c).1,
    pvmColumn_mul, pureState_mulVec_eq]

theorem pvmProj_swapGate (N : Matrix Q2 Q2 ℂ) (c : Q2) :
    pvmProj (swapGate (Fin 2) * N) c = (pvmProj N c).submatrix Prod.swap Prod.swap := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [pvmProj, pvmColumn, swapGate, Matrix.mul_apply, Fintype.sum_prod_type, ite_and]

theorem maxEntangled_swap (ρ : Type) [Fintype ρ] [DecidableEq ρ] :
    (fun q : ρ × ρ => maxEntangled ρ (q.2, q.1)) = maxEntangled ρ := by
  funext q
  simp only [maxEntangled, eq_comm]

theorem IsLocalizable.swap_maxEntangled {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    {E : Q2 → Matrix Q2 Q2 ℂ} (h : IsLocalizable (maxEntangled ρ) E) :
    IsLocalizable (maxEntangled ρ) fun k => (E k).submatrix Prod.swap Prod.swap := by
  obtain ⟨σA, σB, _, _, L, hL⟩ := h
  have h' := hL.swap
  rw [maxEntangled_swap] at h'
  exact ⟨σB, σA, _, _, swapScheme L, h'⟩

/-- **Equivalent bases have the same cost** (maximally entangled resources). -/
theorem IsLocalizable.of_basisEquiv {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    {M M' : Matrix Q2 Q2 ℂ} (h : IsLocalizable (maxEntangled ρ) (pvmProj M))
    (he : BasisEquiv M M') : IsLocalizable (maxEntangled ρ) (pvmProj M') := by
  obtain ⟨UA, UB, s, Q, hA, hB, hQ, rfl⟩ := he
  have hs : IsLocalizable (maxEntangled ρ) (pvmProj (swapIf s * M)) := by
    cases s
    · simpa [swapIf] using h
    · have e : pvmProj (swapIf true * M) = fun k => (pvmProj M k).submatrix Prod.swap Prod.swap :=
        funext (pvmProj_swapGate M)
      rw [e]
      exact h.swap_maxEntangled
  rw [Matrix.mul_assoc (UA ⊗ₖ UB)]
  exact IsLocalizable.of_isLUEquivalent hs (isLUEquivalent_of_basisEquiv hA hB hQ)

theorem IsLocalizableWithMaxEnt.of_basisEquiv {M M' : Matrix Q2 Q2 ℂ} {n : ℕ}
    (h : IsLocalizableWithMaxEnt (pvmProj M) n) (he : BasisEquiv M M') :
    IsLocalizableWithMaxEnt (pvmProj M') n := by
  obtain ⟨ρ, _, _, hne, hcard, hL⟩ := h
  exact ⟨ρ, _, _, hne, hcard, hL.of_basisEquiv he⟩

end NLQC.Core
