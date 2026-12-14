/-
Derived from sundogcert (https://github.com/humiliati/sundogcert) at commit
c5c8d2b21cc118a2f1be1138b9800a991b57e084, licensed under Apache-2.0
(see NLQC/Vendor/Sundog/LICENSE).
Modified for NLQC: imports, module visibility, comments and Lean compatibility.
See NLQC/Vendor/Sundog/README.md.
-/

module

public import NLQC.Vendor.Sundog.DiagramDescent

@[expose] public section

namespace Sundog.TarskiQE

open Polynomial

variable {n : ℕ}

/-! ### The sample read -/

/-- Index of the first `zero` among the first `m` entries. -/
def readZeroIdx : ℕ → List SignType → Option ℕ
  | 0, _ => none
  | _ + 1, [] => none
  | m + 1, s :: rest =>
      if s = SignType.zero then some 0 else (readZeroIdx m rest).map (· + 1)

theorem readZeroIdx_spec :
    ∀ (m : ℕ) (c : List SignType) (i : ℕ), readZeroIdx m c = some i →
      i < m ∧ c[i]? = some SignType.zero := by
  intro m
  induction m with
  | zero =>
    intro c i h
    simp [readZeroIdx] at h
  | succ m ih =>
    intro c i h
    match c with
    | [] => simp [readZeroIdx] at h
    | s :: rest =>
      simp only [readZeroIdx] at h
      by_cases hs : s = SignType.zero
      · rw [ite_eq_left hs] at h
        have h0 : (0 : ℕ) = i := Option.some_injective _ h
        subst h0
        refine ⟨Nat.succ_pos m, ?_⟩
        rw [hs]
        rfl
      · rw [ite_eq_right hs] at h
        match hr : readZeroIdx m rest with
        | none =>
          rw [hr] at h
          simp at h
        | some j =>
          rw [hr] at h
          have hj1 : j + 1 = i := Option.some_injective _ h
          subst hj1
          obtain ⟨hjm, hj⟩ := ih rest j hr
          exact ⟨by omega, by simpa using hj⟩

theorem readZeroIdx_isSome :
    ∀ (m : ℕ) (c : List SignType), SignType.zero ∈ c.take m →
      ∃ i : ℕ, readZeroIdx m c = some i := by
  intro m
  induction m with
  | zero =>
    intro c h
    simp at h
  | succ m ih =>
    intro c h
    match c with
    | [] => simp at h
    | s :: rest =>
      rw [List.take_succ_cons] at h
      by_cases hs : s = SignType.zero
      · exact ⟨0, by simp only [readZeroIdx]; rw [ite_eq_left hs]⟩
      · rcases List.mem_cons.mp h with heq | hmem
        · exact absurd heq.symm hs
        · obtain ⟨j, hj⟩ := ih rest hmem
          refine ⟨j + 1, ?_⟩
          simp only [readZeroIdx]
          rw [ite_eq_right hs, hj]
          rfl

/-- The sample read: the remainder entry paired to the first base-prefix zero. -/
def readPtSign (m : ℕ) (c : List SignType) : SignType :=
  match readZeroIdx m c with
  | some i => (c[m + i]?).getD 0
  | none => 0

/-- **The sample read is `P`'s sign.** On a full point column of the derived family
(layout `base ++ base.map (emod · P)`, live base leads) with a base-prefix zero, the
read equals `P`'s sign at the sample. -/
theorem readPtSign_correct (g : Fin n → ℝ)
    {base : List (Polynomial (MvPolynomial (Fin n) ℝ))}
    (P : Polynomial (MvPolynomial (Fin n) ℝ)) {x : ℝ}
    (hlive : ∀ q ∈ base, MvPolynomial.eval g q.leadingCoeff ≠ 0)
    (hz : SignType.zero ∈
      (signVec (base ++ base.map fun r => emod r P) g x).take base.length) :
    readPtSign base.length (signVec (base ++ base.map fun r => emod r P) g x)
      = SignType.sign ((spec g P).eval x) := by
  obtain ⟨i, hi⟩ := readZeroIdx_isSome base.length _ hz
  obtain ⟨him, hci⟩ := readZeroIdx_spec base.length _ i hi
  have hq : base[i]? = some base[i] := List.getElem?_eq_getElem him
  have hread : readPtSign base.length (signVec (base ++ base.map fun r => emod r P) g x)
      = ((signVec (base ++ base.map fun r => emod r P) g x)[base.length + i]?).getD 0 := by
    unfold readPtSign
    rw [hi]
  rw [hread, column_reads_sample_sign g P hlive hq hci]
  rfl

/-! ### The gap read -/

/-- With the family `Pd`-headed, the derivative's gap sign is `headD` of the column. -/
theorem headD_reads_gap_sign (g : Fin n → ℝ)
    (Pd : Polynomial (MvPolynomial (Fin n) ℝ))
    (F₁ : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    {c : List SignType} {y : ℝ} (hcol : signVec (Pd :: F₁) g y = c) :
    SignType.sign ((spec g Pd).eval y) = c.headD 0 := by
  rw [← hcol, signVec_cons, List.headD_cons]

/-! ### The walk functions -/

/-- Project-and-merge: keep point columns with a base-prefix zero (projected to the
base), merge the rest away; the emitted gap column is the one adjacent to the closing
kept sample. -/
def baseDrop (m : ℕ) : List (List SignType) → List (List SignType)
  | [] => []
  | [c] => [c.take m]
  | c :: cpt :: rest =>
      if SignType.zero ∈ cpt.take m then c.take m :: cpt.take m :: baseDrop m rest
      else
        match rest with
        | [] => [c.take m]
        | _ :: _ => baseDrop m rest

/-- The annotation read off the full diagram: sample reads at kept point columns,
`readPlan`s from the adjacent gap reads, the carried left flank `sa`, and the end tag
`εp`. -/
def readAnnot (m : ℕ) (εp : SignType) : SignType → List (List SignType) →
    List SignType × List GapPlan
  | _, [] => ([], [])
  | sa, [c] => ([], [readPlan (c.headD 0) sa εp])
  | sa, c :: cpt :: rest =>
      if SignType.zero ∈ cpt.take m then
        (readPtSign m cpt :: (readAnnot m εp (readPtSign m cpt) rest).1,
          readPlan (c.headD 0) sa (readPtSign m cpt)
            :: (readAnnot m εp (readPtSign m cpt) rest).2)
      else
        match rest with
        | [] => ([], [readPlan (c.headD 0) sa εp])
        | _ :: _ => readAnnot m εp sa rest

/-! ### Barrier widening -/

/-- A `ColsFrom` from an inner barrier extends to an outer one, given the gap
equation on the added stretch. -/
theorem colsFrom_widen (g : Fin n → ℝ)
    (F : List (Polynomial (MvPolynomial (Fin n) ℝ)))
    {lo : Option ℝ} {x : ℝ} {ξ : List ℝ} {b : List SignType}
    {cols : List (List SignType)}
    (h : ColsFrom g F (some x) ξ (b :: cols))
    (hlo : ∀ l ∈ lo, l < x)
    (hext : ∀ y : ℝ, (∀ l ∈ lo, l < y) → y ≤ x → signVec F g y = b) :
    ColsFrom g F lo ξ (b :: cols) := by
  match ξ, cols, h with
  | [], [], hray =>
    change ∀ y : ℝ, (∀ l ∈ lo, l < y) → signVec F g y = b
    intro y hy
    rcases le_or_gt y x with hyx | hxy
    · exact hext y hy hyx
    · exact hray y (some_mem_lt hxy)
  | [], _ :: _, h => exact h.elim
  | x₂ :: xs, cpt :: rest, ⟨hbar, hgap, hpt, hrest⟩ =>
    have hxx₂ : x < x₂ := hbar x rfl
    refine ⟨fun l hl => lt_trans (hlo l hl) hxx₂, ?_, hpt, hrest⟩
    intro y hy hyx₂
    rcases le_or_gt y x with hyx | hxy
    · exact hext y hy hyx
    · exact hgap y (some_mem_lt hxy) hyx₂

end Sundog.TarskiQE
