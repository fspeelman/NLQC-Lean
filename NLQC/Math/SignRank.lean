module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Sign rank

For a Boolean matrix `f : X → Y → Bool`, a real matrix `A` **sign-represents** `f` if
`A_{xy} > 0` where `f` is true and `A_{xy} < 0` where it is false (strict signs, the sign
matrix `S_f = 2f - 1`). The **sign rank** of `f` is the least rank of such a matrix; it is
well defined for all finite `X`, `Y`, including empty and constant `f`, since `S_f` itself
sign-represents `f` (`signRepresents_signMatrix`).

* `rank_add_le`: `rank (A + B) ≤ rank A + rank B`;
* `signRank_le_rank_add_one`: if `G` vanishes where `f` is false and is positive where `f` is
  true, then `signRank f ≤ rank G + 1`: `G - τ J` with `0 < τ` below every positive entry of
  `G` sign-represents `f` (Hasegawa–Mataraarachchi, arXiv:2609.24291v1, proof of
  `thm:main`). No minimum over the positive entries is needed, so an all-false `f` is
  covered;
* `signRank_not`: negating `f` does not change the sign rank.
-/

namespace NLQC.Math

open Matrix

variable {X Y : Type*} [Fintype Y]

/-- Subadditivity of matrix rank. -/
theorem rank_add_le {R : Type*} [Field R] (A B : Matrix X Y R) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  calc Module.finrank R (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank R (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule R (X → R)) := Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rank_neg {R : Type*} [Field R] (A : Matrix X Y R) : (-A).rank = A.rank := by
  rw [← neg_one_smul R A]
  exact rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by norm_num))

/-- `A` sign-represents `f`: positive entries where `f` is true, negative where it is
false. -/
def SignRepresents (f : X → Y → Bool) (A : Matrix X Y ℝ) : Prop :=
  ∀ x y, (f x y = true → 0 < A x y) ∧ (f x y = false → A x y < 0)

/-- The sign matrix `S_f = 2f - 1`. -/
def signMatrix (f : X → Y → Bool) : Matrix X Y ℝ := of fun x y => if f x y then 1 else -1

omit [Fintype Y] in
theorem signRepresents_signMatrix (f : X → Y → Bool) : SignRepresents f (signMatrix f) :=
  fun x y => ⟨fun h => by simp [signMatrix, h], fun h => by simp [signMatrix, h]⟩

/-- The sign rank of `f`: the least rank of a real matrix sign-representing `f`. -/
noncomputable def signRank (f : X → Y → Bool) : ℕ :=
  sInf {r | ∃ A : Matrix X Y ℝ, SignRepresents f A ∧ A.rank = r}

theorem signRank_le {f : X → Y → Bool} {A : Matrix X Y ℝ} (h : SignRepresents f A) :
    signRank f ≤ A.rank :=
  Nat.sInf_le ⟨A, h, rfl⟩

theorem exists_signRank (f : X → Y → Bool) :
    ∃ A : Matrix X Y ℝ, SignRepresents f A ∧ A.rank = signRank f :=
  Nat.sInf_mem (s := {r | ∃ A : Matrix X Y ℝ, SignRepresents f A ∧ A.rank = r})
    ⟨_, signMatrix f, signRepresents_signMatrix f, rfl⟩

theorem signRank_le_card_width (f : X → Y → Bool) : signRank f ≤ Fintype.card Y :=
  (signRank_le (signRepresents_signMatrix f)).trans (rank_le_card_width _)

omit [Fintype Y] in
theorem SignRepresents.neg {f : X → Y → Bool} {A : Matrix X Y ℝ} (h : SignRepresents f A) :
    SignRepresents (fun x y => !f x y) (-A) := by
  intro x y
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · simp only [Bool.not_eq_true'] at hf
    simpa using (h x y).2 hf
  · simp only [Bool.not_eq_false'] at hf
    simpa using (h x y).1 hf

/-- Negating a Boolean matrix does not change its sign rank (`S_{1-f} = -S_f`). -/
theorem signRank_not (f : X → Y → Bool) : signRank (fun x y => !f x y) = signRank f := by
  apply le_antisymm
  · obtain ⟨A, hA, hr⟩ := exists_signRank f
    exact (signRank_le hA.neg).trans (by rw [rank_neg, hr])
  · obtain ⟨A, hA, hr⟩ := exists_signRank (fun x y => !f x y)
    have h := signRank_le hA.neg
    simp only [Bool.not_not, rank_neg] at h
    exact h.trans hr.le

/-- A positive number below every positive value of a function on a finite type. -/
theorem exists_pos_lt_of_finite {ι : Type*} [Finite ι] (P : ι → Prop) (g : ι → ℝ)
    (hg : ∀ i, P i → 0 < g i) : ∃ τ : ℝ, 0 < τ ∧ ∀ i, P i → τ < g i := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  set h : ι → ℝ := fun i => if P i then g i else 1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min h
  have hpos : 0 < h i₀ := by
    simp only [h]; split_ifs with hp
    · exact hg i₀ hp
    · exact one_pos
  refine ⟨h i₀ / 2, half_pos hpos, fun i hi => ?_⟩
  have := hi₀ i
  simp only [h, hi, ↓reduceIte] at this
  linarith

/-- **Sign rank from a support certificate** (Hasegawa–Mataraarachchi, `thm:main`): if `G`
is zero where `f` is false and positive where `f` is true, then
`signRank f ≤ rank G + 1`. -/
theorem signRank_le_rank_add_one [Fintype X] (f : X → Y → Bool) (G : Matrix X Y ℝ)
    (h0 : ∀ x y, f x y = false → G x y = 0) (h1 : ∀ x y, f x y = true → 0 < G x y) :
    signRank f ≤ G.rank + 1 := by
  obtain ⟨τ, hτ, hτG⟩ := exists_pos_lt_of_finite (fun p : X × Y => f p.1 p.2 = true)
    (fun p => G p.1 p.2) fun p hp => h1 p.1 p.2 hp
  have hA : SignRepresents f (G + (-τ) • Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)) := by
    intro x y
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · have := hτG (x, y) hf
      simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one]
      linarith
    · simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one, h0 x y hf]
      linarith
  refine (signRank_le hA).trans ((rank_add_le _ _).trans (Nat.add_le_add_left ?_ _))
  have hJ : (Matrix.of fun (_ : X) (_ : Y) => (1 : ℝ)) = vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext x y; simp [vecMulVec]
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by linarith)), hJ]
  exact rank_vecMulVec_le _ _

/-- The symmetric form: `G` zero where `f` is true and positive where `f` is false. -/
theorem signRank_le_rank_add_one' [Fintype X] (f : X → Y → Bool) (G : Matrix X Y ℝ)
    (h0 : ∀ x y, f x y = true → G x y = 0) (h1 : ∀ x y, f x y = false → 0 < G x y) :
    signRank f ≤ G.rank + 1 := by
  rw [← signRank_not]
  exact signRank_le_rank_add_one _ G (fun x y h => h0 x y (by simpa using h))
    fun x y h => h1 x y (by simpa using h)

end NLQC.Math
