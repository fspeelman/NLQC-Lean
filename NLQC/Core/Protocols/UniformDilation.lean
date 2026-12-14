module

public import NLQC.Core.Channels.ChannelAlgebra

@[expose] public section

/-!
# Stinespring dilations with a common environment

A finite family of channels has Stinespring isometries with one common environment `Fin N`
(`exists_uniform_stinespring`): pad each environment along an embedding (`padEmb`). Needed to
assemble input-dependent decoders into one `ControlledNLQC`, whose environment types do not
depend on the inputs. Also: environments of the form `ε ⊕ ε'` (`padInl`, `padInr`).
-/

namespace NLQC.Core

open Matrix NLQC

variable {ι κ ε ε' : Type} [Fintype ι] [Fintype κ] [Fintype ε] [Fintype ε']

/-- Pad the environment of a Stinespring matrix along an embedding. -/
def padEmb (F : Matrix (κ × ε) ι ℂ) (e : ε ↪ ε') [DecidableEq ε'] : Matrix (κ × ε') ι ℂ :=
  Matrix.of fun r i => ∑ a, if e a = r.2 then F (r.1, a) i else 0

omit [Fintype ι] [Fintype κ] [Fintype ε'] in
theorem padEmb_apply_emb [DecidableEq ε'] (F : Matrix (κ × ε) ι ℂ) (e : ε ↪ ε') (k : κ) (a : ε)
    (i : ι) : padEmb F e (k, e a) i = F (k, a) i := by
  simp only [padEmb, Matrix.of_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [e.injective.ne hb]) (by simp)]
  simp

omit [Fintype ι] [Fintype κ] [Fintype ε'] in
theorem padEmb_apply_not [DecidableEq ε'] (F : Matrix (κ × ε) ι ℂ) (e : ε ↪ ε') (k : κ) (j : ε')
    (hj : ∀ a, e a ≠ j) (i : ι) : padEmb F e (k, j) i = 0 := by
  simp [padEmb, hj]

omit [Fintype ι] [Fintype κ] [Fintype ε] in
theorem sum_eq_sum_emb (e : ε ↪ ε') [Fintype ε] (h : ε' → ℂ)
    (hz : ∀ j, (∀ a, e a ≠ j) → h j = 0) :
    ∑ j, h j = ∑ a, h (e a) := by
  classical
  rw [← Finset.sum_map Finset.univ e h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hz j fun a ha => hj ?_).symm
  exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩

omit [Fintype ι] in
theorem isIsometry_padEmb [DecidableEq ι] [DecidableEq ε'] {F : Matrix (κ × ε) ι ℂ}
    (hF : IsIsometry F) (e : ε ↪ ε') : IsIsometry (padEmb F e) := by
  unfold IsIsometry at hF ⊢
  rw [← hF]
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_eq_sum_emb e _ fun j hj => by simp [padEmb_apply_not F e k j hj]]
  simp only [padEmb_apply_emb]

omit [Fintype κ] in
theorem channelOf_padEmb [DecidableEq ε'] (F : Matrix (κ × ε) ι ℂ) (e : ε ↪ ε') :
    channelOf (padEmb F e) = channelOf F := by
  ext X k l
  simp only [channelOf_apply, ptraceB_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_eq_sum_emb e _ fun j hj => by simp [padEmb_apply_not F e _ j hj]]
  simp only [padEmb_apply_emb]

/-- **A common environment for finitely many channels.** -/
theorem exists_uniform_stinespring {I : Type} [Fintype I] [DecidableEq ι]
    (Φ : I → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (h : ∀ i, IsChannel (Φ i)) :
    ∃ N : ℕ, ∃ F : I → Matrix (κ × Fin N) ι ℂ, (∀ i, IsIsometry (F i)) ∧
      ∀ i, Φ i = channelOf (F i) := by
  choose n G hG hΦ using h
  refine ⟨Finset.univ.sup n, fun i => padEmb (G i) (Fin.castLEEmb (Finset.le_sup
    (Finset.mem_univ i))), fun i => isIsometry_padEmb (hG i) _, fun i => ?_⟩
  rw [channelOf_padEmb, hΦ i]

/-- Use the left summand of the environment. -/
def padInl [DecidableEq ε] [DecidableEq ε'] (F : Matrix (κ × ε) ι ℂ) :
    Matrix (κ × (ε ⊕ ε')) ι ℂ :=
  padEmb F ⟨Sum.inl, Sum.inl_injective⟩

/-- Use the right summand of the environment. -/
def padInr [DecidableEq ε] [DecidableEq ε'] (F : Matrix (κ × ε') ι ℂ) :
    Matrix (κ × (ε ⊕ ε')) ι ℂ :=
  padEmb F ⟨Sum.inr, Sum.inr_injective⟩

end NLQC.Core
