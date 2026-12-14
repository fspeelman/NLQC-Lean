module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.TFAE

@[expose] public section

/-!
# Nice error bases up to local unitaries

Source: Akibue–Miyazaki, arXiv:2601.02660v2, Theorem 1 (`thm:equivalence_to_nice`).

A family of unitaries `V_s` is **nice** if it is closed under products up to scalars,
`V_s V_t ∈ ℂ V_{K(s,t)}`. For a family of unitaries `U_s` that is orthogonal in the
Hilbert–Schmidt inner product (`Tr(U_t† U_s) = 0` for `s ≠ t`; for instance a unitary error
basis), the following are equivalent (`isLUNice_tfae`):

1. `U` is LU-equivalent to a nice family: `c_s W₁ U_s W₂` is nice for some unitaries `W₁`,
   `W₂` and nonzero scalars `c_s`;
2. `{U_j† U_i}_i` is nice for some `j`;
3. `{U_j† U_i}_i` is nice for every `j`.

The proof of (1) ⇒ (3) is the paper's: niceness gives `U_i W U_k ∈ ℂ^× U_{K(i,k)}` with
`W = W₂ W₁`; orthogonality makes `k ↦ K(j, k)` injective, hence bijective; writing
`U_{i₂} ∝ U_j W U_m` gives `(U_j† U_{i₁})(U_j† U_{i₂}) ∝ U_j† U_{K(i₁, m)}`.
-/

namespace NLQC.Math

open Matrix

variable {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]

/-- A family closed under products up to scalars. -/
def IsNice (V : S → Matrix Q Q ℂ) : Prop :=
  ∀ s t, ∃ u, ∃ c : ℂ, V s * V t = c • V u

/-- LU-equivalence to a nice family: `c_s W₁ U_s W₂` is nice for unitaries `W₁, W₂` and
nonzero scalars `c_s`. -/
def IsLUNice (U : S → Matrix Q Q ℂ) : Prop :=
  ∃ W₁ ∈ unitaryGroup Q ℂ, ∃ W₂ ∈ unitaryGroup Q ℂ, ∃ c : S → ℂ, (∀ s, c s ≠ 0) ∧
    IsNice fun s => c s • (W₁ * U s * W₂)

section

variable {U : S → Matrix Q Q ℂ}

theorem unitary_ne_zero [Nonempty Q] {V : Matrix Q Q ℂ} (hV : V ∈ unitaryGroup Q ℂ) : V ≠ 0 := by
  intro h0
  have h1 : star V * V = 1 := (mem_unitaryGroup_iff').mp hV
  rw [h0, star_zero, zero_mul] at h1
  obtain ⟨q⟩ := ‹Nonempty Q›
  have := congrFun (congrFun h1 q) q
  simp at this

omit [Fintype S] [DecidableEq S] in
/-- Niceness up to local unitaries gives `U_i W U_k = κ U_{K(i,k)}` with `κ ≠ 0`. -/
theorem exists_twisted_products [Nonempty Q] (hU : ∀ s, U s ∈ unitaryGroup Q ℂ)
    (h : IsLUNice U) : ∃ W ∈ unitaryGroup Q ℂ, ∀ i k, ∃ l, ∃ κ : ℂ, κ ≠ 0 ∧
      U i * W * U k = κ • U l := by
  obtain ⟨W₁, hW₁, W₂, hW₂, c, hc, hnice⟩ := h
  have h1 : star W₁ * W₁ = 1 := (mem_unitaryGroup_iff').mp hW₁
  have h2 : W₂ * star W₂ = 1 := (mem_unitaryGroup_iff).mp hW₂
  refine ⟨W₂ * W₁, Submonoid.mul_mem _ hW₂ hW₁, fun i k => ?_⟩
  obtain ⟨l, e, he⟩ := hnice i k
  have hcl : c i * c k ≠ 0 := mul_ne_zero (hc i) (hc k)
  have key : (c i * c k) • (U i * (W₂ * W₁) * U k) = (e * c l) • U l := by
    have := congrArg (fun X => star W₁ * X * star W₂) he
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
    have hL : star W₁ * (W₁ * U i * W₂ * (W₁ * U k * W₂)) * star W₂ =
        U i * (W₂ * W₁) * U k := by
      simp only [← Matrix.mul_assoc]
      rw [h1, Matrix.one_mul, Matrix.mul_assoc _ W₂ (star W₂), h2, Matrix.mul_one]
    have hR : star W₁ * (W₁ * U l * W₂) * star W₂ = U l := by
      simp only [← Matrix.mul_assoc]
      rw [h1, Matrix.one_mul, Matrix.mul_assoc _ W₂ (star W₂), h2, Matrix.mul_one]
    rw [hL, hR] at this
    simpa only [mul_comm (c k) (c i)] using this
  have hprod : U i * (W₂ * W₁) * U k = ((c i * c k)⁻¹ * (e * c l)) • U l := by
    have := congrArg (fun X => (c i * c k)⁻¹ • X) key
    simp only [smul_smul, inv_mul_cancel₀ hcl, one_smul] at this
    exact this
  refine ⟨l, (c i * c k)⁻¹ * (e * c l), fun h0 => ?_, hprod⟩
  rw [h0, zero_smul] at hprod
  exact unitary_ne_zero (Submonoid.mul_mem _ (Submonoid.mul_mem _ (hU i)
    (Submonoid.mul_mem _ hW₂ hW₁)) (hU k)) hprod

omit [Fintype S] in
/-- Orthogonality makes `U_j W U_m ∝ U_k` determine `m`. -/
theorem eq_of_twisted_eq [Nonempty Q] (hU : ∀ s, U s ∈ unitaryGroup Q ℂ)
    (horth : ∀ s t, s ≠ t → trace (star (U t) * U s) = 0) {W : Matrix Q Q ℂ}
    (hW : W ∈ unitaryGroup Q ℂ) {j m m' k : S} {κ κ' : ℂ} (hκ' : κ' ≠ 0)
    (h : U j * W * U m = κ • U k) (h' : U j * W * U m' = κ' • U k) : m = m' := by
  by_contra hne
  have hJ : star (U j * W) * (U j * W) = 1 :=
    (mem_unitaryGroup_iff').mp (Submonoid.mul_mem _ (hU j) hW)
  have hm : U m = κ • (star (U j * W) * U k) := by
    have := congrArg (fun X => star (U j * W) * X) h
    simp only [Matrix.mul_smul] at this
    rwa [← Matrix.mul_assoc, hJ, Matrix.one_mul] at this
  have hm' : U m' = κ' • (star (U j * W) * U k) := by
    have := congrArg (fun X => star (U j * W) * X) h'
    simp only [Matrix.mul_smul] at this
    rwa [← Matrix.mul_assoc, hJ, Matrix.one_mul] at this
  have hrel : U m = (κ / κ') • U m' := by
    rw [hm, hm', smul_smul, div_mul_cancel₀ _ hκ']
  have h0 := horth m m' hne
  rw [hrel, Matrix.mul_smul, trace_smul, (mem_unitaryGroup_iff').mp (hU m'), trace_one,
    smul_eq_mul] at h0
  have hcard : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rcases mul_eq_zero.mp h0 with h0 | h0
  · -- `κ = 0` would make `U m = 0`.
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact unitary_ne_zero (hU m) (by rw [hm, h0, zero_smul])
    · exact hκ' h0
  · exact hcard h0

/-- **Theorem 1** (`thm:equivalence_to_nice`). -/
theorem isLUNice_tfae [Nonempty Q] [Nonempty S] (hU : ∀ s, U s ∈ unitaryGroup Q ℂ)
    (horth : ∀ s t, s ≠ t → trace (star (U t) * U s) = 0) :
    List.TFAE [IsLUNice U, ∃ j, IsNice fun i => star (U j) * U i,
      ∀ j, IsNice fun i => star (U j) * U i] := by
  tfae_have 3 → 2 := fun h => ⟨Classical.arbitrary S, h _⟩
  tfae_have 2 → 1 := by
    rintro ⟨j, hj⟩
    refine ⟨star (U j), Unitary.star_mem (hU j), 1, Submonoid.one_mem _, fun _ => 1,
      fun _ => one_ne_zero, fun s t => ?_⟩
    obtain ⟨u, c, hc⟩ := hj s t
    exact ⟨u, c, by simpa only [one_smul, Matrix.mul_one] using hc⟩
  tfae_have 1 → 3 := by
    intro h j i₁ i₂
    obtain ⟨W, hW, hK⟩ := exists_twisted_products hU h
    choose K κ hκ hKe using hK
    -- `m ↦ K j m` is injective, hence surjective.
    have hinj : Function.Injective (K j) := fun m m' hmm' =>
      eq_of_twisted_eq hU horth hW (hκ j m') (hKe j m) (hmm' ▸ hKe j m')
    obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.mp hinj) i₂
    have hJ : star (U j) * U j = 1 := (mem_unitaryGroup_iff').mp (hU j)
    -- `U_j† U_{i₂} = κ⁻¹ W U_m`.
    have h2 : star (U j) * U i₂ = (κ j m)⁻¹ • (W * U m) := by
      have := congrArg (fun X => (κ j m)⁻¹ • (star (U j) * X)) (hKe j m)
      simp only [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hκ j m), one_smul, hm] at this
      rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
    refine ⟨K i₁ m, (κ j m)⁻¹ * κ i₁ m, ?_⟩
    dsimp only
    rw [h2, Matrix.mul_smul, ← smul_smul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U i₁), hKe i₁ m, Matrix.mul_smul]
  tfae_finish

end

end NLQC.Math
