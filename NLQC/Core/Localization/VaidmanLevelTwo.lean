module

public import NLQC.Core.Localization.VaidmanLevelTwoCore
public import NLQC.Core.Localization.VaidmanLevelTwoChecksA
public import NLQC.Core.Localization.VaidmanLevelTwoChecksB
public import NLQC.Core.Localization.VaidmanLevelTwoChecksC

@[expose] public section

/-!
# Classification of the second level of the finite Vaidman hierarchy
-/

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData LevelTwoData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

theorem pairOK_all : ∀ t < 150, pairOK t = true := by
  intro t ht
  interval_cases t
  exacts [
    pairOK_0, pairOK_1, pairOK_2, pairOK_3, pairOK_4, pairOK_5, pairOK_6, pairOK_7, pairOK_8,
    pairOK_9, pairOK_10, pairOK_11, pairOK_12, pairOK_13, pairOK_14, pairOK_15, pairOK_16,
    pairOK_17, pairOK_18, pairOK_19, pairOK_20, pairOK_21, pairOK_22, pairOK_23, pairOK_24,
    pairOK_25, pairOK_26, pairOK_27, pairOK_28, pairOK_29, pairOK_30, pairOK_31, pairOK_32,
    pairOK_33, pairOK_34, pairOK_35, pairOK_36, pairOK_37, pairOK_38, pairOK_39, pairOK_40,
    pairOK_41, pairOK_42, pairOK_43, pairOK_44, pairOK_45, pairOK_46, pairOK_47, pairOK_48,
    pairOK_49, pairOK_50, pairOK_51, pairOK_52, pairOK_53, pairOK_54, pairOK_55, pairOK_56,
    pairOK_57, pairOK_58, pairOK_59, pairOK_60, pairOK_61, pairOK_62, pairOK_63, pairOK_64,
    pairOK_65, pairOK_66, pairOK_67, pairOK_68, pairOK_69, pairOK_70, pairOK_71, pairOK_72,
    pairOK_73, pairOK_74, pairOK_75, pairOK_76, pairOK_77, pairOK_78, pairOK_79, pairOK_80,
    pairOK_81, pairOK_82, pairOK_83, pairOK_84, pairOK_85, pairOK_86, pairOK_87, pairOK_88,
    pairOK_89, pairOK_90, pairOK_91, pairOK_92, pairOK_93, pairOK_94, pairOK_95, pairOK_96,
    pairOK_97, pairOK_98, pairOK_99, pairOK_100, pairOK_101, pairOK_102, pairOK_103, pairOK_104,
    pairOK_105, pairOK_106, pairOK_107, pairOK_108, pairOK_109, pairOK_110, pairOK_111, pairOK_112,
    pairOK_113, pairOK_114, pairOK_115, pairOK_116, pairOK_117, pairOK_118, pairOK_119, pairOK_120,
    pairOK_121, pairOK_122, pairOK_123, pairOK_124, pairOK_125, pairOK_126, pairOK_127, pairOK_128,
    pairOK_129, pairOK_130, pairOK_131, pairOK_132, pairOK_133, pairOK_134, pairOK_135, pairOK_136,
    pairOK_137, pairOK_138, pairOK_139, pairOK_140, pairOK_141, pairOK_142, pairOK_143, pairOK_144,
    pairOK_145, pairOK_146, pairOK_147, pairOK_148, pairOK_149]

/-! ### Assembly -/

theorem goodPair_canon {t : ℕ} (h : pairOK t = true) :
    GoodPair (shapeAt (canonPairs.getD t (0, 0)).1) (shapeAt (canonPairs.getD t (0, 0)).2) := by
  intro M hM q s hq hs hX hZ
  simp only [pairOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpair, hleaves⟩ := h
  obtain ⟨L, hL, hequiv⟩ := classify_pair hpair hM hq hs hX hZ
  obtain ⟨hval, hrep⟩ := hleaves L hL
  exact ⟨L.tgt.rep, hrep, (Target.basisEquiv hval).trans hequiv⟩

theorem stageX_at {a : ℕ} (ha : a < 360) :
    (∀ i, singleKills.getD a none = some i → singleCheck (shapeAt a) i = true) ∧
    (singleKills.getD a none = none → (∀ g ∈ (wordsX.getD a ([], 0)).1, g < 27) ∧
      (wordsX.getD a ([], 0)).2 < 8 ∧
      actWord (wordsX.getD a ([], 0)).1 (shapeAt a) =
        shapeAt (canonX.getD (wordsX.getD a ([], 0)).2 0)) := by
  have h := stageXOK_eq
  simp only [stageXOK, List.all_eq_true, List.mem_range] at h
  have ha' := h a ha
  constructor
  · intro i hi
    simpa only [hi] using ha'
  · intro hi
    simpa only [hi, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
      and_assoc] using ha'

theorem goodPair_canonX {k : ℕ} (hk : k < 8) {b : ℕ} (hb : b < 360) :
    GoodPair (shapeAt (canonX.getD k 0)) (shapeAt b) := by
  rcases hs : singleKills.getD b none with _ | i
  · have h := stageXZOK_all k hk
    simp only [stageXZOK, List.all_eq_true, List.mem_range] at h
    have hb' := h b hb
    simp only [hs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hb'
    obtain ⟨⟨hw, ht⟩, happ⟩ := hb'
    refine goodPair_of_word _ hw (shapeAt (canonX.getD k 0), shapeAt b)
      (valid_shapeAt (indices_lt.1 k hk)) (valid_shapeAt hb) ?_
    rw [happ]
    exact goodPair_canon (pairOK_all _ ht)
  · exact goodPair_of_kill_right ((stageX_at hb).1 i hs)

theorem goodPair_all {a : ℕ} (ha : a < 360) {b : ℕ} (hb : b < 360) :
    GoodPair (shapeAt a) (shapeAt b) := by
  rcases hs : singleKills.getD a none with _ | i
  · obtain ⟨hw, hk, hact⟩ := (stageX_at ha).2 hs
    refine goodPair_of_word _ (fun g hg => (hw g hg).le) (shapeAt a, shapeAt b)
      (valid_shapeAt ha) (valid_shapeAt hb) ?_
    rw [applyWord_of_lt _ hw]
    obtain ⟨b', hb', he⟩ :=
      exists_index ((ValidShape.actWord _ hw (valid_shapeAt hb)).mem_allShapes)
    simp only
    rw [hact, ← he]
    exact goodPair_canonX hk hb'
  · exact goodPair_of_kill_left ((stageX_at ha).1 i hs)

/-- **Every basis of the second level is equivalent to one of the eight representatives.** -/
theorem vaidman_two_classified {M : Matrix Q2 Q2 ℂ} (hM : M ∈ vaidman pauliBasis 2) :
    ∃ i < 8, BasisEquiv (repC i) M := by
  have hX : bobN M pX ∈ vbar pauliBasis 1 := hM.2 (1, 0)
  have hZ : bobN M pZ ∈ vbar pauliBasis 1 := hM.2 (0, 1)
  obtain ⟨jX, hjX, q, hq, eX⟩ := exists_allShape hX
  obtain ⟨jZ, hjZ, s, hs, eZ⟩ := exists_allShape hZ
  obtain ⟨a, ha, rfl⟩ := exists_index hjX
  obtain ⟨b, hb, rfl⟩ := exists_index hjZ
  exact goodPair_all ha hb M hM.1 q s hq hs eX eZ

end NLQC.Core
