module

public import NLQC.Core.Localization.VaidmanLevelOneData

@[expose] public section

/-!
# Classification of the first level of the finite Vaidman hierarchy

Source: Pauwels et al., arXiv:2408.00831v2, Theorem 1 and `app:vaidman` (`eq:app:1ebit`).

For `M ∈ V₁` both `N_X = M† (I ⊗ X) M` and `N_Z` are monomial unitaries, so they have
computational-basis shapes (`exists_compShape`). The generated certificates of
`NLQC.Core.LevelOneData` cover all pairs of such shapes (`levelOneOK`), and every leaf targets
one of the representatives `0, 1, 2` (product basis, Bell basis, twisted basis). Hence every
`M ∈ V₁` is equivalent to one of them (`vaidman_one_classified`).
-/

namespace NLQC.Core

open Matrix NLQC.Math VaidmanData LevelOneData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-- The state index of `|r⟩`. -/
def compIdx (r : Q2) : ℕ := compIdxList.getD (q2idx r) 0

theorem stabEntry_compIdx : ∀ t r : Q2, stabEntry (compIdx t) r = if r = t then 1 else 0 := by
  decide

theorem classOf_compIdx : ∀ t : Q2, classOf (compIdx t) = 1 := by decide

theorem stabC_compIdx (t r : Q2) : stabC (compIdx t) r = if r = t then 1 else 0 := by
  rw [stabC, stabEntry_compIdx, classOf_compIdx]
  split_ifs <;> simp [sqrtClass]

theorem compShape_mem : ∀ a b c d : Q2, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    [compIdx a, compIdx b, compIdx c, compIdx d] ∈ compShapes := by
  have h : ∀ a1 a2 b1 b2 c1 c2 d1 d2 : Fin 2,
      (a1, a2) ≠ (b1, b2) → (a1, a2) ≠ (c1, c2) → (a1, a2) ≠ (d1, d2) →
      (b1, b2) ≠ (c1, c2) → (b1, b2) ≠ (d1, d2) → (c1, c2) ≠ (d1, d2) →
      ([compIdx (a1, a2), compIdx (b1, b2), compIdx (c1, c2), compIdx (d1, d2)] ∈ compShapes) := by
    decide +kernel
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ ⟨d1, d2⟩
  exact h a1 a2 b1 b2 c1 c2 d1 d2

/-- A monomial unitary has a computational-basis shape. -/
theorem exists_compShape {N : Matrix Q2 Q2 ℂ} (hN : IsMonomialUnitary N) :
    ∃ j ∈ compShapes, ∃ q : Q2 → ℂ, (∀ c, ‖q c‖ = 1) ∧ N = shapeMat j q := by
  obtain ⟨f, hf⟩ := hN.exists_perm
  have hinj : ∀ a b, a ≠ b → f a ≠ f b := fun a b h h' => h (f.injective h')
  refine ⟨[compIdx (f (0, 0)), compIdx (f (0, 1)), compIdx (f (1, 0)), compIdx (f (1, 1))],
    compShape_mem _ _ _ _ (hinj _ _ (by decide)) (hinj _ _ (by decide)) (hinj _ _ (by decide))
      (hinj _ _ (by decide)) (hinj _ _ (by decide)) (hinj _ _ (by decide)),
    fun c => N (f c) c, fun c => (hf c).1, ?_⟩
  have hcol : ∀ c, shapeCol [compIdx (f (0, 0)), compIdx (f (0, 1)), compIdx (f (1, 0)),
      compIdx (f (1, 1))] c = compIdx (f c) := by
    intro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  ext r c
  simp only [shapeMat, of_apply, hcol, stabC_compIdx]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero, (hf c).2 r h]

/-- The certificates for `N_X` of shape `compShapes[i]` cover all shapes of `N_Z`, with
representatives `< 3`. -/
def levelOneRowOK (i : ℕ) : Bool :=
  (List.range 24).all fun k =>
    pairCheck (compShapes.getD i []) (compShapes.getD k [])
        (certs.getD (24 * i + k) (.kill 0, [])).1 (certs.getD (24 * i + k) (.kill 0, [])).2 &&
      (certs.getD (24 * i + k) (.kill 0, [])).2.all fun L => L.tgt.valid && decide (L.tgt.rep < 3)

set_option maxRecDepth 100000 in
theorem rowOK_0 : levelOneRowOK 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_1 : levelOneRowOK 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_2 : levelOneRowOK 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_3 : levelOneRowOK 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_4 : levelOneRowOK 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_5 : levelOneRowOK 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_6 : levelOneRowOK 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_7 : levelOneRowOK 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_8 : levelOneRowOK 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_9 : levelOneRowOK 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_10 : levelOneRowOK 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_11 : levelOneRowOK 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_12 : levelOneRowOK 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_13 : levelOneRowOK 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_14 : levelOneRowOK 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_15 : levelOneRowOK 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_16 : levelOneRowOK 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_17 : levelOneRowOK 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_18 : levelOneRowOK 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_19 : levelOneRowOK 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_20 : levelOneRowOK 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_21 : levelOneRowOK 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_22 : levelOneRowOK 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rowOK_23 : levelOneRowOK 23 = true := by decide +kernel

theorem levelOneRowOK_all : ∀ i < 24, levelOneRowOK i = true := by
  intro i hi
  interval_cases i
  exacts [rowOK_0, rowOK_1, rowOK_2, rowOK_3, rowOK_4, rowOK_5, rowOK_6, rowOK_7, rowOK_8,
    rowOK_9, rowOK_10, rowOK_11, rowOK_12, rowOK_13, rowOK_14, rowOK_15, rowOK_16, rowOK_17,
    rowOK_18, rowOK_19, rowOK_20, rowOK_21, rowOK_22, rowOK_23]

theorem mem_vaidman_one_monomial {M : Matrix Q2 Q2 ℂ} (hM : M ∈ vaidman pauliBasis 1)
    (b : Fin 2 × Fin 2) : IsMonomialUnitary (bobN M (pauliW b)) :=
  (hM.2 b)

/-- **Every basis of the first level is equivalent to the product, Bell or twisted basis.** -/
theorem vaidman_one_classified {M : Matrix Q2 Q2 ℂ} (hM : M ∈ vaidman pauliBasis 1) :
    ∃ i < 3, BasisEquiv (repC i) M := by
  obtain ⟨jX, hjX, q, hq, hX⟩ := exists_compShape (mem_vaidman_one_monomial hM (1, 0))
  obtain ⟨jZ, hjZ, s, hs, hZ⟩ := exists_compShape (mem_vaidman_one_monomial hM (0, 1))
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hjX
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hjZ
  have h24 : compShapes.length = 24 := rfl
  have hOK := levelOneRowOK_all i (h24 ▸ hi)
  simp only [levelOneRowOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hOK
  obtain ⟨hpair, hleaves⟩ := hOK k (h24 ▸ hk)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hpair
  obtain ⟨L, hL, hequiv⟩ := classify_pair hpair hM.1 hq hs hX hZ
  obtain ⟨hval, hrep⟩ := hleaves L hL
  exact ⟨L.tgt.rep, hrep, (Target.basisEquiv hval).trans hequiv⟩

end NLQC.Core
