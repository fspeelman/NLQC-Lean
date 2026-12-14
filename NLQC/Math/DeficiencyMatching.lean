module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Sum
public import NLQC.Math.RightQuasigroup

@[expose] public section

/-!
# Matchings with deficiency and right quasigroups from matchings

* `exists_partial_matching_of_deficiency`: **Hall's theorem with deficiency** (König–Ore):
  if every finite set `s` of left vertices has `|s| ≤ |N(s)| + D`, there is a matching that
  covers all but at most `D` left vertices. Obtained from Hall's marriage theorem
  (`Finset.all_card_le_biUnion_card_iff_exists_injective`) by adding `D` right vertices
  adjacent to every left vertex.
* `exists_perm_eq_on_of_injOn`: an injection on a subset of a finite type extends to a
  permutation.
* `RightQuasigroup.ofLdiv`: the right quasigroup whose left divisions `l(j, k)` are given
  permutations `σ k`, i.e. `l * k = (σ k)⁻¹ l`.
* `exists_rightQuasigroup_of_deficiency`: if for every `k` the bipartite graph `adj k` on
  `Q × Q` satisfies Hall's condition with deficiency `D`, there is a right quasigroup on `Q`
  with `adj k j (l(j, k))` for at least `|Q| − D` values of `j`, for every `k`.

The last statement is the combinatorial step of L. Yu, arXiv:1112.0307v3, Appendix D (proof of
Lemma 2, with the matching theorem cited there as Theorem 4).
-/

namespace NLQC.Math

open Finset

/-- **Hall's theorem with deficiency**: if `|s| ≤ |⋃_{i ∈ s} t i| + D` for every finite set
`s`, then some set `S` of at least `|ι| − D` indices has an injective choice
`f i ∈ t i`. -/
theorem exists_partial_matching_of_deficiency {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [Nonempty α] (t : ι → Finset α) (D : ℕ)
    (h : ∀ s : Finset ι, #s ≤ #(s.biUnion t) + D) :
    ∃ (S : Finset ι) (f : ι → α), Fintype.card ι ≤ #S + D ∧ Set.InjOn f S ∧
      ∀ i ∈ S, f i ∈ t i := by
  classical
  set t' : ι → Finset (α ⊕ Fin D) := fun i =>
    (t i).map Function.Embedding.inl ∪ (univ : Finset (Fin D)).map Function.Embedding.inr
  have hU : ∀ s : Finset ι, s.Nonempty → s.biUnion t' =
      (s.biUnion t).map Function.Embedding.inl ∪
        (univ : Finset (Fin D)).map Function.Embedding.inr := by
    intro s hs
    ext x
    simp only [mem_biUnion, mem_union, mem_map, t', Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, (⟨a, ha, rfl⟩ | ⟨b, rfl⟩)⟩
      · exact Or.inl ⟨a, ⟨i, hi, ha⟩, rfl⟩
      · exact Or.inr ⟨b, rfl⟩
    · rintro (⟨a, ⟨i, hi, ha⟩, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨i, hi, Or.inl ⟨a, ha, rfl⟩⟩
      · obtain ⟨i, hi⟩ := hs
        exact ⟨i, hi, Or.inr ⟨b, rfl⟩⟩
  have hHall : ∀ s : Finset ι, #s ≤ #(s.biUnion t') := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rw [hU s hs, card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
    · exact h s
    · rw [disjoint_left]
      rintro x hx hx'
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx
      obtain ⟨b, -, hb⟩ := mem_map.mp hx'
      exact Sum.inr_ne_inl hb
  obtain ⟨f', hinj, hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective t').mp hHall
  obtain ⟨a₀⟩ := ‹Nonempty α›
  set S : Finset ι := univ.filter fun i => (f' i).isLeft
  set f : ι → α := fun i => Sum.elim id (fun _ => a₀) (f' i)
  refine ⟨S, f, ?_, ?_, ?_⟩
  · -- the uncovered indices inject into `Fin D`
    have hc : #(univ.filter fun i => ¬ (f' i).isLeft) ≤ D := by
      have hmaps : ∀ i ∈ univ.filter (fun i => ¬ (f' i).isLeft),
          (f' i).getRight? ∈ (univ : Finset (Fin D)).map Function.Embedding.some := by
        intro i hi
        rcases hfi : f' i with a | b
        · simp [hfi] at hi
        · simp
      calc #(univ.filter fun i => ¬ (f' i).isLeft)
          ≤ #((univ : Finset (Fin D)).map Function.Embedding.some) := by
            refine card_le_card_of_injOn (fun i => (f' i).getRight?) hmaps ?_
            intro i hi j hj hij
            have hi' := (mem_filter.mp hi).2
            have hj' := (mem_filter.mp hj).2
            rcases hfi : f' i with a | b
            · simp [hfi] at hi'
            rcases hfj : f' j with c | d
            · simp [hfj] at hj'
            simp only [hfi, hfj, Sum.getRight?_inr, Option.some.injEq] at hij
            exact hinj (by rw [hfi, hfj, hij])
        _ = D := by rw [card_map, card_univ, Fintype.card_fin]
    have hsplit : #S + #(univ.filter fun i => ¬ (f' i).isLeft) = Fintype.card ι := by
      rw [← card_univ]
      exact card_filter_add_card_filter_not _
    omega
  · intro i hi j hj hij
    have hi' : (f' i).isLeft := (mem_filter.mp hi).2
    have hj' : (f' j).isLeft := (mem_filter.mp hj).2
    rcases hfi : f' i with a | b
    · rcases hfj : f' j with c | d
      · simp only [f, hfi, hfj, Sum.elim_inl, id] at hij
        exact hinj (by rw [hfi, hfj, hij])
      · simp [hfj] at hj'
    · simp [hfi] at hi'
  · intro i hi
    have hi' : (f' i).isLeft := (mem_filter.mp hi).2
    have hmem := hf' i
    rcases hfi : f' i with a | b
    · rw [hfi] at hmem
      simp only [t', mem_union, mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply, mem_univ, true_and] at hmem
      rcases hmem with ⟨a', ha', h⟩ | ⟨b, h⟩
      · simp only [f, hfi, Sum.elim_inl, id]
        rw [← Sum.inl.inj h]
        exact ha'
      · exact absurd h Sum.inr_ne_inl
    · simp [hfi] at hi'

/-- An injection on a subset of a finite type extends to a permutation. -/
theorem exists_perm_eq_on_of_injOn {Q : Type*} [Fintype Q] [DecidableEq Q] {S : Finset Q}
    {f : Q → Q} (hf : Set.InjOn f S) : ∃ σ : Equiv.Perm Q, ∀ i ∈ S, σ i = f i := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset Q))
    (by rw [card_univ]) (by intro x _; exact mem_univ x) hf
  refine ⟨g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x), fun i hi => ?_⟩
  rw [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  exact hg i hi

namespace RightQuasigroup

variable {Q : Type*}

/-- The right quasigroup with prescribed left divisions: `l * k = (σ k)⁻¹ l`, so that
`l(j, k) = σ k j`. -/
def ofLdiv (σ : Q → Equiv.Perm Q) : RightQuasigroup Q where
  mul l k := (σ k).symm l
  bijective_mul_right k := (σ k).symm.bijective

theorem ofLdiv_ldiv (σ : Q → Equiv.Perm Q) (j k : Q) : (ofLdiv σ).ldiv j k = σ k j := by
  rw [ldiv_eq_iff]
  exact (σ k).symm_apply_apply j

end RightQuasigroup

/-- **Right quasigroups from matchings with deficiency** ([Yu, App. D]): if for every `k` the
bipartite graph `adj k` (an edge `j — l` when `adj k j l`) satisfies Hall's condition with
deficiency `D`, then some right quasigroup has `adj k j (l(j, k))` for at least `|Q| − D`
values of `j`, for every `k`. -/
theorem exists_rightQuasigroup_of_deficiency {Q : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (adj : Q → Q → Q → Prop) [∀ k j l, Decidable (adj k j l)] (D : ℕ)
    (h : ∀ k (s : Finset Q), #s ≤ #(s.biUnion fun j => univ.filter (adj k j)) + D) :
    ∃ q : RightQuasigroup Q, ∀ k,
      Fintype.card Q ≤ #(univ.filter fun j => adj k j (q.ldiv j k)) + D := by
  have hm : ∀ k, ∃ σ : Equiv.Perm Q,
      Fintype.card Q ≤ #(univ.filter fun j => adj k j (σ j)) + D := by
    intro k
    obtain ⟨S, f, hcard, hinj, hadj⟩ := exists_partial_matching_of_deficiency
      (fun j => univ.filter (adj k j)) D (h k)
    obtain ⟨σ, hσ⟩ := exists_perm_eq_on_of_injOn hinj
    refine ⟨σ, hcard.trans (Nat.add_le_add_right (card_le_card fun j hj => ?_) D)⟩
    rw [mem_filter, hσ j hj]
    exact ⟨mem_univ j, (mem_filter.mp (hadj j hj)).2⟩
  choose σ hσ using hm
  refine ⟨RightQuasigroup.ofLdiv σ, fun k => ?_⟩
  simp only [RightQuasigroup.ofLdiv_ldiv]
  exact hσ k

end NLQC.Math
