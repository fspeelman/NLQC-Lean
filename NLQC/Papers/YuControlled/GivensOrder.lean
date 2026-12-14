module

public import NLQC.Papers.YuControlled.SectionFour
public import NLQC.Math.GivensDecomposition

@[expose] public section

/-!
# Yu, Lemma 1 with the corrected order of `R_m`
-/

namespace NLQC.Papers.YuControlled

open Matrix NLQC NLQC.Core NLQC.Math
open scoped Matrix.Norms.L2Operator

/-! ## The printed and the corrected two-level factors -/

/-- The factor `β_{j+2}` of [Yu, `eqn60`] (`twoLevel`) is the two-level unitary
`NLQC.Math.adjTwoLevel` on the coordinates `j, j + 1`. -/
theorem twoLevel_eq_adjTwoLevel {d j : ℕ} (h : j + 2 ≤ d) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevel d j U = adjTwoLevel d j U := by
  have hj0 : j < d := by omega
  have hj1 : j + 1 < d := by omega
  ext a b
  have hcol : adjTwoLevel d j U a b = (adjTwoLevel d j U *ᵥ Pi.single b 1) a := by
    rw [mulVec_single_one, col_apply]
  rw [hcol]
  by_cases hb : b.val < j ∨ j + 2 ≤ b.val
  · rw [adjTwoLevel_mulVec_single_of_notMem _ hb]
    have hc : ¬ (j ≤ a.val ∧ a.val < j + 2 ∧ j ≤ b.val ∧ b.val < j + 2) := by omega
    simp only [twoLevel, of_apply, hc, ↓reduceDIte]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · have hb' : b.val = j ∨ b.val = j + 1 := by omega
    have hout : ∀ a : Fin d, ¬ (a.val = j ∨ a.val = j + 1) →
        a ≠ ⟨j, hj0⟩ ∧ a ≠ ⟨j + 1, hj1⟩ := fun a ha =>
      ⟨fun h' => ha (Or.inl (by rw [h'])), fun h' => ha (Or.inr (by rw [h']))⟩
    rcases hb' with hb' | hb'
    · have : b = ⟨j, hj0⟩ := Fin.ext hb'
      subst this
      rw [adjTwoLevel_mulVec_single_left h]
      by_cases ha : a.val = j ∨ a.val = j + 1
      · rcases ha with ha | ha
        · have : a = ⟨j, hj0⟩ := Fin.ext ha
          subst this
          simp [twoLevel]
        · have : a = ⟨j + 1, hj1⟩ := Fin.ext ha
          subst this
          simp [twoLevel, Fin.ext_iff]
      · have hc : ¬ (j ≤ a.val ∧ a.val < j + 2 ∧ j ≤ j ∧ j < j + 2) := by omega
        obtain ⟨h1, h2⟩ := hout a ha
        simp only [twoLevel, of_apply, hc, ↓reduceDIte]
        simp [h1, h2]
    · have : b = ⟨j + 1, hj1⟩ := Fin.ext hb'
      subst this
      rw [adjTwoLevel_mulVec_single_right h]
      by_cases ha : a.val = j ∨ a.val = j + 1
      · rcases ha with ha | ha
        · have : a = ⟨j, hj0⟩ := Fin.ext ha
          subst this
          simp [twoLevel, Fin.ext_iff]
        · have : a = ⟨j + 1, hj1⟩ := Fin.ext ha
          subst this
          simp [twoLevel]
      · have hc : ¬ (j ≤ a.val ∧ a.val < j + 2 ∧ j ≤ j + 1 ∧ j + 1 < j + 2) := by omega
        obtain ⟨h1, h2⟩ := hout a ha
        simp only [twoLevel, of_apply, hc, ↓reduceDIte]
        simp [h1, h2]

/-- **The corrected product** `∏_{i=1}^{d-1} ∏_{j=d}^{i+1} β_j(G^i_j)`: `printedProduct` with the
inner list reversed (decreasing `j`); with indices from `0`, the factor for `(i, j)` is
`twoLevel d j (G i j)` for `0 ≤ i ≤ j ≤ d − 2`. -/
def correctedProduct (d : ℕ) (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((List.range (d - 1)).map fun i =>
    ((List.range' i (d - 1 - i)).reverse.map fun j => twoLevel d j (G i j)).prod).prod

theorem correctedProduct_eq_givensProduct (d : ℕ) (G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    correctedProduct d G = givensProduct d G := by
  rw [correctedProduct, givensProduct]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [givensChain]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_reverse, List.mem_range'_1] at hj
  exact twoLevel_eq_adjTwoLevel (by omega) _

/-- **Corrected-order decomposition** (the reading [Yu, App. C] needs of [HRC, Lemma 3]):
every `U ∈ SU(d)` is a corrected product with all `d(d − 1)/2` blocks in `SU(2)`. -/
theorem exists_correctedProduct_eq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin d) ℂ) :
    ∃ G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, G i j ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
      correctedProduct d G = U := by
  obtain ⟨G, hG, h⟩ := exists_givensProduct_eq hU
  exact ⟨G, hG, by rw [correctedProduct_eq_givensProduct, h]⟩

/-- The corrected products with `SU(2)` blocks are exactly `SU(d)`. -/
theorem range_correctedProduct (d : ℕ) :
    {U | ∃ G : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, G i j ∈ specialUnitaryGroup (Fin 2) ℂ) ∧ correctedProduct d G = U} =
      specialUnitaryGroup (Fin d) ℂ := by
  simp_rw [correctedProduct_eq_givensProduct]
  exact range_givensProduct d

/-! ## Words in the LPS gates and the corrected sets `R_m` -/

theorem lpsGen_mem_specialUnitaryGroup (a : Fin 6) :
    lpsGen a ∈ specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨h1, h2, h3⟩ := lpsV_mem_specialUnitaryGroup
  have hs : ∀ {V : Matrix (Fin 2) (Fin 2) ℂ}, V ∈ specialUnitaryGroup (Fin 2) ℂ →
      star V ∈ specialUnitaryGroup (Fin 2) ℂ := fun {V} hV =>
    (star (⟨V, hV⟩ : specialUnitaryGroup (Fin 2) ℂ)).2
  fin_cases a
  exacts [h1, h2, h3, hs h1, hs h2, hs h3]

theorem lpsWord_mem_specialUnitaryGroup {m : ℕ} (w : Fin m → Fin 6) :
    lpsWord w ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
  exact lpsGen_mem_specialUnitaryGroup _

/-- `R_m` in the corrected order: corrected products with every block in `W_m(𝒢₂)`. -/
def yuCorrRm (d m : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {U | ∃ w : ℕ → ℕ → Fin m → Fin 6, U = correctedProduct d fun i j => lpsWord (w i j)}

/-- `R̃_m = R_m ∪ R_m⁻¹` in the corrected order. -/
def yuCorrTRm (d m : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {U | U ∈ yuCorrRm d m ∨ star U ∈ yuCorrRm d m}

/-- [Yu, Lemma 1] (`eqn36`) for the corrected `R̃_m`: every `U ∈ SU(d)` is within `ζ` of an
element of `R̃_m`. -/
def LemmaOneCorrected (d m : ℕ) (ζ : ℝ) : Prop :=
  ∀ U ∈ specialUnitaryGroup (Fin d) ℂ, ∃ V ∈ yuCorrTRm d m, opNorm (U - V) < ζ

/-- **[Yu, App. C], corrected order**: an `ε`-net of `SU(2)` by words of length `m` gives the
`d(d − 1)ε/2`-net `R_m` of `SU(d)` (`d ≥ 2`). -/
theorem lemmaOneCorrected_of_net {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hnet : ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ w : Fin m → Fin 6,
      opNorm (U - lpsWord w) < ε) :
    LemmaOneCorrected d m (((d * (d - 1) / 2 : ℕ) : ℝ) * ε) := by
  intro U hU
  have hS : Set.range (lpsWord (m := m)) ⊆ unitaryGroup (Fin 2) ℂ := by
    rintro _ ⟨w, rfl⟩
    exact (mem_specialUnitaryGroup_iff.mp (lpsWord_mem_specialUnitaryGroup w)).1
  obtain ⟨H, hHS, hH⟩ := exists_givensProduct_near hd hS
    (fun V hV => by
      obtain ⟨w, hw⟩ := hnet V hV
      exact ⟨_, ⟨w, rfl⟩, hw⟩) hU
  choose w hw using hHS
  refine ⟨correctedProduct d fun i j => lpsWord (w i j), Or.inl ⟨w, rfl⟩, ?_⟩
  rw [correctedProduct_eq_givensProduct]
  simp_rw [hw]
  exact hH

/-- The `SU(2)` input of [Yu, App. C] (`eqn64`–`eqn65`): [HRC, Theorem 1] for the LPS gates
`𝒢₂` of `eqn59`, with constants `c₀, c₁`: for every `ε > 0` and every word length
`m > c₀ + c₁ log(1/ε)`, every `U ∈ SU(2)` is within `ε` of a word of length `m` in
`V₁^{±1}, V₂^{±1}, V₃^{±1}`. [HRC] derive it from `Λ(𝒢₂) = √5/3` (Lubotzky–Phillips–Sarnak,
[HRC, Lemma 2]) and the Haar-ball volume bound [HRC, Eq. (9)]; not proved here. -/
def HRCTheoremOneLPS (c₀ c₁ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, c₀ + c₁ * Real.log (1 / ε) < m →
    ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ w : Fin m → Fin 6, opNorm (U - lpsWord w) < ε

theorem one_le_givensCount {d : ℕ} (hd : 2 ≤ d) : 1 ≤ d * (d - 1) / 2 := by
  have h2 : 2 * 1 ≤ d * (d - 1) := Nat.mul_le_mul hd (by omega)
  omega

theorem givensCount_le_sq (d : ℕ) : d * (d - 1) / 2 ≤ d ^ 2 :=
  (Nat.div_le_self _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- **[Yu, Lemma 1], corrected order, conditional on the `SU(2)` input**: with
`HRCTheoremOneLPS c₀ c₁` (`c₁ ≥ 0`), every `m > c₀ + 2c₁ log d + c₁ log(1/ζ)` gives
`LemmaOneCorrected d m ζ` for `d ≥ 2` and `ζ > 0` (App. C with `ε = ζ / (d(d−1)/2)`). -/
theorem lemmaOneCorrected_of_hrc {c₀ c₁ : ℝ} (hhrc : HRCTheoremOneLPS c₀ c₁) (hc₁ : 0 ≤ c₁)
    {d m : ℕ} (hd : 2 ≤ d) {ζ : ℝ} (hζ : 0 < ζ)
    (hm : c₀ + 2 * c₁ * Real.log d + c₁ * Real.log (1 / ζ) < m) :
    LemmaOneCorrected d m ζ := by
  set r : ℕ := d * (d - 1) / 2 with hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast one_le_givensCount hd
  have hr0 : (0 : ℝ) < r := by linarith
  have hε : 0 < ζ / r := div_pos hζ hr0
  have hlog : Real.log (1 / (ζ / r)) ≤ 2 * Real.log d + Real.log (1 / ζ) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hrd : (r : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast givensCount_le_sq d
    rw [one_div_div, Real.log_div hr0.ne' hζ.ne', one_div, Real.log_inv]
    have := Real.log_le_log hr0 hrd
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hm' : c₀ + c₁ * Real.log (1 / (ζ / r)) < m := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hc₁]
  have h := lemmaOneCorrected_of_net (m := m) hd (ε := ζ / r) fun U hU =>
    hhrc _ hε m hm' U hU
  rwa [← hr, mul_div_cancel₀ _ hr0.ne'] at h

/-- **[Yu, Lemma 1] in the paper's form, corrected order**: from [HRC, Theorem 1] for `𝒢₂`
with positive constants, there are positive `c₀, c₁, c₂` such that for every `d > 1`,
`0 < ζ < 1` and `m > c₀ + c₁ log d + c₂ log(1/ζ)`, every `U ∈ SU(d)` is within `ζ` of an element
of the corrected `R̃_m`. -/
theorem lemmaOne_corrected {c₀ c₁ : ℝ} (hhrc : HRCTheoremOneLPS c₀ c₁) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    ∃ a₀ a₁ a₂ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ ∀ d : ℕ, 1 < d → ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
      ∀ m : ℕ, a₀ + a₁ * Real.log d + a₂ * Real.log (1 / ζ) < m → LemmaOneCorrected d m ζ :=
  ⟨c₀, 2 * c₁, c₁, hc₀, by positivity, hc₁, fun _ hd _ hζ _ _ hm =>
    lemmaOneCorrected_of_hrc hhrc hc₁.le hd hζ hm⟩

/-! ## `R̃_m` as an indexed family and the connection to Theorem 2 -/

/-- Index set of `R̃_m` ([Yu, App. B]): a sign (`true` for the inverse) and one word of length
`m` for each of the `d(d − 1)/2` factors, in the order of `NLQC.Math.givensIndex d`. -/
abbrev YuCorrIndex (d m : ℕ) : Type := Bool × (Fin (givensIndex d).length → Fin m → Fin 6)

/-- The corrected product with words `w t` at the factors `t` of `givensIndex d`. -/
noncomputable def yuCorrProduct {d m : ℕ} (w : Fin (givensIndex d).length → Fin m → Fin 6) :
    Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn fun t => adjTwoLevel d ((givensIndex d).get t).2 (lpsWord (w t))).prod

/-- `R̃_m` as an indexed family (duplicates counted, as in [Yu, App. B]). -/
noncomputable def yuCorrFamily (d m : ℕ) (k : YuCorrIndex d m) : Matrix (Fin d) (Fin d) ℂ :=
  if k.1 then star (yuCorrProduct k.2) else yuCorrProduct k.2

/-- `|R̃_m| = 2 · 6^{m d(d−1)/2}` ([Yu, App. B], `eqn41`). -/
theorem card_yuCorrIndex (d m : ℕ) :
    Fintype.card (YuCorrIndex d m) = 2 * 6 ^ (m * (d * (d - 1) / 2)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, length_givensIndex, ← pow_mul]

theorem yuCorrProduct_eq_givensProduct {d m : ℕ} (w : ℕ → ℕ → Fin m → Fin 6) :
    yuCorrProduct (fun t => w ((givensIndex d).get t).1 ((givensIndex d).get t).2) =
      givensProduct d fun i j => lpsWord (w i j) := by
  have key : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Matrix (Fin d) (Fin d) ℂ),
      (List.ofFn fun t => f (l.get t)) = l.map f := fun l f =>
    calc (List.ofFn fun t => f (l.get t)) = (List.ofFn l.get).map f := List.map_ofFn.symm
      _ = l.map f := by rw [List.ofFn_get]
  rw [yuCorrProduct, givensProduct_eq_prod_givensIndex,
    key _ fun p => adjTwoLevel d p.2 (lpsWord (w p.1 p.2))]

theorem yuCorrProduct_mem_specialUnitaryGroup {d m : ℕ}
    (w : Fin (givensIndex d).length → Fin m → Fin 6) :
    yuCorrProduct w ∈ specialUnitaryGroup (Fin d) ℂ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hM
  exact adjTwoLevel_mem_specialUnitaryGroup (mem_givensIndex (List.get_mem _ _)).2
    (lpsWord_mem_specialUnitaryGroup _)

theorem yuCorrFamily_mem_specialUnitaryGroup {d m : ℕ} (k : YuCorrIndex d m) :
    yuCorrFamily d m k ∈ specialUnitaryGroup (Fin d) ℂ := by
  have h := yuCorrProduct_mem_specialUnitaryGroup k.2
  unfold yuCorrFamily
  split_ifs
  · exact (star (⟨_, h⟩ : specialUnitaryGroup (Fin d) ℂ)).2
  · exact h

theorem yuCorrFamily_mem_unitaryGroup {d m : ℕ} (k : YuCorrIndex d m) :
    yuCorrFamily d m k ∈ unitaryGroup (Fin d) ℂ :=
  (mem_specialUnitaryGroup_iff.mp (yuCorrFamily_mem_specialUnitaryGroup k)).1

/-- [Yu, Lemma 1] for the family `yuCorrFamily` (corrected order), from an `ε`-net of words. -/
theorem exists_yuCorrFamily_near {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hnet : ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ w : Fin m → Fin 6,
      opNorm (U - lpsWord w) < ε)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ specialUnitaryGroup (Fin d) ℂ) :
    ∃ k : YuCorrIndex d m, opNorm (U - yuCorrFamily d m k) < ((d * (d - 1) / 2 : ℕ) : ℝ) * ε := by
  have hS : Set.range (lpsWord (m := m)) ⊆ unitaryGroup (Fin 2) ℂ := by
    rintro _ ⟨w, rfl⟩
    exact (mem_specialUnitaryGroup_iff.mp (lpsWord_mem_specialUnitaryGroup w)).1
  obtain ⟨H, hHS, hH⟩ := exists_givensProduct_near hd hS
    (fun V hV => by
      obtain ⟨w, hw⟩ := hnet V hV
      exact ⟨_, ⟨w, rfl⟩, hw⟩) hU
  choose w hw using hHS
  refine ⟨(false, fun t => w ((givensIndex d).get t).1 ((givensIndex d).get t).2), ?_⟩
  simp only [yuCorrFamily, Bool.false_eq_true, ↓reduceIte]
  rw [yuCorrProduct_eq_givensProduct]
  simp_rw [hw]
  exact hH

/-- **[Yu, Lemma 3 and `eqn41`] for the corrected `R̃_m`, conditional on Lemma 2**: if every
`U ∈ SU(2)` is within `ε` of a word of length `m` and `yuCorrFamily d m` is an
`(η, δ)`-approximate unitary representation of a right quasigroup, every controlled gate
`∑ᵢ Pᵢ ⊗ Wᵢ` with `Wᵢ ∈ SU(d)` has an approximate LOSCC protocol with Schmidt rank
`2 · 6^{m d(d−1)/2}` and normalized diamond error `d(d − 1)ε/2 + √(η² + 4δ)`. For `d = 3` the
representation hypothesis fails whenever `2η + δ < 1/10`
(`yuCorrFamily_three_rep_bound`). -/
theorem hasApproxLOSCC_yuCorrFamily {d m : ℕ} (hd : 2 ≤ d) {ε η δ : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ w : Fin m → Fin 6,
      opNorm (U - lpsWord w) < ε)
    (q : RightQuasigroup (YuCorrIndex d m)) (hrep : IsApproxUnitaryRep q (yuCorrFamily d m) η δ)
    {ι ιA : Type} [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA]
    (P : ProjectiveResolution ι ιA) {W : ι → Matrix (Fin d) (Fin d) ℂ}
    (hW : ∀ i, W i ∈ specialUnitaryGroup (Fin d) ℂ) :
    HasApproxLOSCC (controlledGate P W) (2 * 6 ^ (m * (d * (d - 1) / 2)))
      (((d * (d - 1) / 2 : ℕ) : ℝ) * ε + √(η ^ 2 + 4 * δ)) := by
  choose k hk using fun i => exists_yuCorrFamily_near (m := m) hd hnet (hW i)
  rw [← card_yuCorrIndex]
  exact hasApproxLOSCC_controlledQuasigroup_approx q _ yuCorrFamily_mem_unitaryGroup P k
    (fun i => (mem_specialUnitaryGroup_iff.mp (hW i)).1) (by positivity)
    (fun i => (hk i).le) hrep

end NLQC.Papers.YuControlled
