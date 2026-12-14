module

public import NLQC.Core.Localization.VaidmanSymmetry
public import NLQC.Core.Localization.VaidmanLevelTwoData

@[expose] public section

/-!
# Classification of the second level of the finite Vaidman hierarchy
-/

set_option Elab.async false

namespace NLQC.Core

open Matrix NLQC.Math NLQC.Math.ZOmega VaidmanData LevelTwoData
open scoped Kronecker

local notation "Q2" => Fin 2 × Fin 2

/-- Shape number `a`. -/
def shapeAt (a : ℕ) : List ℕ := allShapes.getD a []

/-! ### Shapes that cannot be Hermitian -/

/-- Equation `i` of `A = A†` reduces to one nonzero term. -/
def singleCheck (j : List ℕ) (i : ℕ) : Bool :=
  uniformClass j (classOf (shapeCol j (0, 0))) &&
    Cert.check ((shapeSym j 0).sub (shapeSym j 0).ct).entries (fun _ _ => false) [] (.kill i)

theorem not_hermitian_of_singleCheck {j : List ℕ} {i : ℕ} (h : singleCheck j i = true)
    {q : Q2 → ℂ} (hq : ∀ c, ‖q c‖ = 1) : (shapeMat j q)ᴴ ≠ shapeMat j q := by
  intro hH
  simp only [singleCheck, Bool.and_eq_true] at h
  obtain ⟨hk, hc⟩ := h
  set x := pairVar q q
  have hx : ∀ k, ‖x k‖ = 1 := norm_pairVar hq hq
  have hA : (shapeSym j 0).eval x = toC (sqrtClass (classOf (shapeCol j (0, 0)))) • shapeMat j q :=
    eval_shapeSym (by norm_num) hk (fun c => pairVar_left q q c)
  have hzero : ((shapeSym j 0).sub (shapeSym j 0).ct).eval x = 0 := by
    rw [SMat.eval_sub, SMat.eval_ct hx, hA, conjTranspose_smul, conj_sqrtClass, hH, sub_self]
  obtain ⟨_, _, _, h⟩ := Cert.check_sound hx _ _ (SMat.eval_entries_eq_zero hzero) _ []
    (by simp) hc
  exact Bool.false_ne_true h

theorem goodPair_of_kill_left {jX jZ : List ℕ} {i : ℕ} (h : singleCheck jX i = true) :
    GoodPair jX jZ := fun M _ q _ hq _ hX _ =>
  absurd (by rw [← hX]; exact bobN_ct pX_ct) (not_hermitian_of_singleCheck h hq)

theorem goodPair_of_kill_right {jX jZ : List ℕ} {i : ℕ} (h : singleCheck jZ i = true) :
    GoodPair jX jZ := fun M _ _ s _ hs _ hZ =>
  absurd (by rw [← hZ]; exact bobN_ct pZ_ct) (not_hermitian_of_singleCheck h hs)

/-! ### Valid shapes -/

/-- A Boolean test of `ValidShape`. -/
def validB (j : List ℕ) : Bool :=
  j.length == 4 && decide (shapeCol j (0, 0) / 4 < 15) &&
    (allQ2.all fun c => shapeCol j c / 4 == shapeCol j (0, 0) / 4) &&
    allQ2.all fun c => allQ2.all fun c' => c == c' || shapeCol j c != shapeCol j c'

theorem validB_spec {j : List ℕ} (h : validB j = true) : ValidShape j := by
  simp only [validB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allQ2_all, Bool.or_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨⟨hlen, hL⟩, hblock⟩, hdist⟩ := h
  refine ⟨hlen, ⟨_, hL, hblock⟩, fun c c' hne => ?_⟩
  rcases hdist c c' with h | h
  · exact absurd h hne
  · exact h

set_option maxRecDepth 100000 in
theorem allShapes_length : allShapes.length = 360 := by decide +kernel

set_option maxRecDepth 100000 in
theorem shapes_valid : ∀ a < 360, validB (shapeAt a) = true := by decide +kernel

theorem valid_shapeAt {a : ℕ} (ha : a < 360) : ValidShape (shapeAt a) :=
  validB_spec (shapes_valid a ha)

theorem exists_index {j : List ℕ} (h : j ∈ allShapes) : ∃ a < 360, shapeAt a = j := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨a, allShapes_length ▸ ha, ?_⟩
  rw [shapeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]

/-! ### Words of monomial Cliffords -/

/-- The action of a word on one shape. -/
def actWord (w : List ℕ) (j : List ℕ) : List ℕ := w.foldl (fun j g => actShape g j) j

theorem applyWord_of_lt : ∀ (w : List ℕ), (∀ g ∈ w, g < 27) → ∀ a b : List ℕ,
    applyWord w (a, b) = (actWord w a, actWord w b)
  | [], _, _, _ => rfl
  | g :: w, hw, a, b => by
    have hg : g ≠ 27 := by have := hw g (by simp); omega
    simp only [applyWord, applyGen, hg, ↓reduceIte, actWord, List.foldl_cons]
    exact applyWord_of_lt w (fun g' hg' => hw g' (by simp [hg'])) _ _

theorem ValidShape.actWord : ∀ (w : List ℕ), (∀ g ∈ w, g < 27) → ∀ {j : List ℕ},
    ValidShape j → ValidShape (actWord w j)
  | [], _, _, h => h
  | g :: w, hw, _, h => by
    simp only [NLQC.Core.actWord, List.foldl_cons]
    exact ValidShape.actWord w (fun g' hg' => hw g' (by simp [hg']))
      (h.act (genAt_all g (hw g (by simp))))

/-! ### The checks -/

/-- First stage: kill or canonicalize the shape of `N_X`. -/
def stageXOK : Bool :=
  (List.range 360).all fun a =>
    match singleKills.getD a none with
    | some i => singleCheck (shapeAt a) i
    | none => (wordsX.getD a ([], 0)).1.all (· < 27) && decide ((wordsX.getD a ([], 0)).2 < 8) &&
        actWord (wordsX.getD a ([], 0)).1 (shapeAt a) ==
          shapeAt (canonX.getD (wordsX.getD a ([], 0)).2 0)

/-- Second stage: words from (canonical `N_X`, Hermitian `N_Z`) to canonical pairs. -/
def stageXZOK (k : ℕ) : Bool :=
  (List.range 360).all fun b =>
    match singleKills.getD b none with
    | some _ => true
    | none => ((wordsXZ.getD k []).getD b ([], 0)).1.all (· ≤ 27) &&
        decide (((wordsXZ.getD k []).getD b ([], 0)).2 < 150) &&
        applyWord ((wordsXZ.getD k []).getD b ([], 0)).1 (shapeAt (canonX.getD k 0), shapeAt b) ==
          (shapeAt (canonPairs.getD ((wordsXZ.getD k []).getD b ([], 0)).2 (0, 0)).1,
            shapeAt (canonPairs.getD ((wordsXZ.getD k []).getD b ([], 0)).2 (0, 0)).2)

/-- The certificate of canonical pair `t`. -/
def pairOK (t : ℕ) : Bool :=
  pairCheck (shapeAt (canonPairs.getD t (0, 0)).1) (shapeAt (canonPairs.getD t (0, 0)).2)
      (pairCerts.getD t (.kill 0, [])).1 (pairCerts.getD t (.kill 0, [])).2 &&
    (pairCerts.getD t (.kill 0, [])).2.all fun L => L.tgt.valid && decide (L.tgt.rep < 8)

theorem indices_lt : (∀ k < 8, canonX.getD k 0 < 360) ∧
    ∀ t < 150, (canonPairs.getD t (0, 0)).1 < 360 ∧ (canonPairs.getD t (0, 0)).2 < 360 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem stageXOK_eq : stageXOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_0 : stageXZOK 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_1 : stageXZOK 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_2 : stageXZOK 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_3 : stageXZOK 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_4 : stageXZOK 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_5 : stageXZOK 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_6 : stageXZOK 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem stageXZOK_7 : stageXZOK 7 = true := by decide +kernel

theorem stageXZOK_all : ∀ k < 8, stageXZOK k = true := by
  intro k hk
  interval_cases k
  exacts [stageXZOK_0, stageXZOK_1, stageXZOK_2, stageXZOK_3, stageXZOK_4, stageXZOK_5,
    stageXZOK_6, stageXZOK_7]

end NLQC.Core
