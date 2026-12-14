module

public import NLQC.Core.Protocols.QubitLOSCC

@[expose] public section

/-!
# LOSQC and LOSCC discrimination of classical-quantum product ensembles
-/

namespace NLQC.Papers.GeorgeOrthogonalityBroadcasting

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Core NLQC.Core.Broadcast

/-- The classical label `0` or `1` of `K⁰ ⊕ K¹`. -/
def twoCls {K₀ K₁ : Type} : K₀ ⊕ K₁ → Fin 2 := Sum.elim (fun _ => 0) fun _ => 1

/-- **`lem:C2-Cd-LOSQC-to-LOSCC-reduction`**: if `{|0⟩|b⁰_i⟩}_{i ∈ K⁰} ∪ {|1⟩|b¹_j⟩}_{j ∈ K¹}`
is perfectly distinguishable by LOSQC, it is perfectly distinguishable by LOSCC. -/
theorem C2_Cd_LOSQC_to_LOSCC_reduction {K₀ K₁ ιB : Type} [Fintype K₀] [DecidableEq K₀]
    [Fintype K₁] [DecidableEq K₁] [Fintype ιB] [DecidableEq ιB] {b₀ : K₀ → ιB → ℂ}
    {b₁ : K₁ → ιB → ℂ} (h₀ : ∀ i, star (b₀ i) ⬝ᵥ b₀ i = 1) (h₁ : ∀ j, star (b₁ j) ⬝ᵥ b₁ j = 1)
    (h : LOSQCDistinguishable (fun k => (Pi.single (twoCls k) 1 : Fin 2 → ℂ)) (Sum.elim b₀ b₁)) :
    LOSCCDistinguishable (fun k => (Pi.single (twoCls k) 1 : Fin 2 → ℂ)) (Sum.elim b₀ b₁) :=
  losccDistinguishable_of_losqc (by simp) twoCls (fun k => by cases k <;> simp [h₀, h₁]) h

/-- **`cor:LOSQC-claims-from-ortho-broadcast`**, with Bob's input classical as in the source:
`Pr_LOSCC[S] = P_c-bc[S_Θ] = P_p-i[S_Θ]`, and for at most two classical values
`Pr_LOSQC[S] = Pr_LOSCC[S]`. -/
theorem LOSQC_claims_from_ortho_broadcast {Z K ιA : Type} [Fintype Z] [DecidableEq Z]
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype ιA] [DecidableEq ιA] (cls : K → Z)
    {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (a : K → ιA → ℂ) :
    (losccValue p a (fun k => (Pi.single (cls k) 1 : Z → ℂ)) =
        cbcValue (classPrior cls p) (fun _ k => pureState (a k)) ∧
      cbcValue (classPrior cls p) (fun _ k => pureState (a k)) =
        piValue (classPrior cls p) fun _ k => pureState (a k)) ∧
    (Fintype.card Z ≤ 2 →
      losqcValue p a (fun k => (Pi.single (cls k) 1 : Z → ℂ)) =
        losccValue p a fun k => (Pi.single (cls k) 1 : Z → ℂ)) := by
  refine ⟨⟨?_, cbcValue_eq_piValue _ _⟩, fun hZ => ?_⟩
  · rw [← losccValue_swap]
    exact losccValue_eq_cbcValue cls hp a
  · rw [← losqcValue_swap, ← losccValue_swap]
    exact losqcValue_eq_losccValue hZ cls hp a

section C2Cd

variable {K ιB : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype ιB] [DecidableEq ιB]

/-- **`thm:C2-Cd-LOSCC`**, equivalence: a globally orthogonal product set
`{|a_k⟩|b_k⟩} ⊂ ℂ² ⊗ ℂ^d` is perfectly distinguishable by LOSCC iff by LOSQC. -/
theorem C2_Cd_LOSCC {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (hGOP : ∀ k l, k ≠ l → (star (a k) ⬝ᵥ a l) * (star (b k) ⬝ᵥ b l) = 0) :
    LOSCCDistinguishable a b ↔ LOSQCDistinguishable a b :=
  qubit_loscc_iff_losqc ha hb hGOP

/-- **`thm:C2-Cd-LOSCC`**, the form (`eq:C2-Cd-LOSCC-form`) is necessary. -/
theorem C2_Cd_LOSCC_form {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (hGOP : ∀ k l, k ≠ l → (star (a k) ⬝ᵥ a l) * (star (b k) ⬝ᵥ b l) = 0)
    (h : LOSQCDistinguishable a b) :
    ∃ (r : Fin 2 → Fin 2 → ℂ) (T : Finset K) (θ : K → Fin 2) (Y : Type) (_ : Fintype Y)
      (M : FinitePOVM ιB Y) (g : Fin 2 → Y → K),
      (∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0) ∧
      (∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0) ∧
      (∀ s ∉ T, ‖star (r (θ s)) ⬝ᵥ a s‖ = 1) ∧
      (∀ s ∉ T, ∑ y, (if g (θ s) y = s then 1 else 0) *
        (trace (M.effect y * pureState (b s))).re = 1) :=
  qubit_structure_of_losqc ha hb hGOP h

omit [Nonempty K] in
/-- **`thm:C2-Cd-LOSCC`**, the form is sufficient. -/
theorem C2_Cd_LOSCC_of_form {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    {r : Fin 2 → Fin 2 → ℂ} (hr : ∀ x y, star (r x) ⬝ᵥ r y = if x = y then 1 else 0)
    (T : Finset K) (hT : ∀ t ∈ T, ∀ l, l ≠ t → star (b t) ⬝ᵥ b l = 0) (θ : K → Fin 2)
    (hθ : ∀ s ∉ T, ‖star (r (θ s)) ⬝ᵥ a s‖ = 1) {Y : Type} [Fintype Y] (M : FinitePOVM ιB Y)
    (g : Fin 2 → Y → K)
    (hg : ∀ s ∉ T, ∑ y, (if g (θ s) y = s then 1 else 0) *
      (trace (M.effect y * pureState (b s))).re = 1) :
    LOSCCDistinguishable a b ∧ LOSQCDistinguishable a b :=
  have h := losccDistinguishable_of_structure ha hb hr T hT θ hθ M g hg
  ⟨h, losqcDistinguishable_of_loscc h⟩

omit [Nonempty K] in
/-- **`lem:dim-reduc-part-1`** (the step that uses the uncertainty relation): under perfect LOSQC
discrimination, if `⟨b_s|b_l⟩ ≠ 0` and `⟨b_{s'}|b_{l'}⟩ ≠ 0`, then `|a_{s'}⟩` lies along `|a_s⟩`
or `|a_l⟩` (all overlapping pairs share one Alice basis). -/
theorem dim_reduc_part_1 {a : K → Fin 2 → ℂ} {b : K → ιB → ℂ}
    (ha : ∀ k, star (a k) ⬝ᵥ a k = 1) (hb : ∀ k, star (b k) ⬝ᵥ b k = 1)
    (hGOP : ∀ k l, k ≠ l → (star (a k) ⬝ᵥ a l) * (star (b k) ⬝ᵥ b l) = 0)
    (h : LOSQCDistinguishable a b) {s l s' l' : K} (hsl : s ≠ l) (hbl : star (b s) ⬝ᵥ b l ≠ 0)
    (hsl' : s' ≠ l') (hbl' : star (b s') ⬝ᵥ b l' ≠ 0) :
    star (a s) ⬝ᵥ a s' = 0 ∨ star (a l) ⬝ᵥ a s' = 0 := by
  obtain ⟨A₀, B₁, B₀, A₁, _, _, _, _, _, _, _, _, S, hS⟩ := h
  have horth : ∀ s l, s ≠ l → star (b s) ⬝ᵥ b l ≠ 0 → star (a s) ⬝ᵥ a l = 0 :=
    fun s l hsl hb' => (mul_eq_zero.mp (hGOP s l hsl)).resolve_right hb'
  have hr := orthonormal_pair (ha s) (ha l) (horth s l hsl hbl)
  have hq := orthonormal_pair (ha s') (ha l') (horth s' l' hsl' hbl')
  have hX := (S.rootFidelity_eq_zero_of_perfect hsl (ha s) (ha l) (hb s) (hb l) (hS s) (hS l)
    hbl).1
  have hY := (S.rootFidelity_eq_zero_of_perfect hsl' (ha s') (ha l') (hb s') (hb l') (hS s')
    (hS l') hbl').2
  by_contra hcon
  push Not at hcon
  exact qubit_two_bases_no_go S.U_isometry hr hq hcon.1 hcon.2 hX hY

end C2Cd

end NLQC.Papers.GeorgeOrthogonalityBroadcasting
