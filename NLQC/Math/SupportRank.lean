module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import NLQC.Math.SignRank
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# Rank factorizations, real and complex rank, and support ranks

* `exists_eq_mul_rank`: every matrix over a field factors as `A = U V` through `Fin (rank A)`;
* `rank_map_ofReal`: a real matrix has the same rank over `ℝ` and over `ℂ`;
* `rank_normSq_sum_le`: the real matrix `G x y = ∑_{u,v} |∑_{s ∈ S} A_s(x)_u B_s(y)_v|²` has
  rank at most `|S|²` (expand the square: `∑_{s,t} ⟨A_s(x), A_t(x)⟩ ⟨B_s(y), B_t(y)⟩`);
* `nondetRank`: the least rank of a complex matrix whose support is exactly the true set of a
  Boolean matrix (de Wolf's nondeterministic rank `nrank`);
* `signRank_le_nondetRank_sq_add_one`: `signrank(S_f) ≤ nrank(f)² + 1`
  (Hasegawa–Mataraarachchi, arXiv:2609.24291v1, `lem:nrank-signrank`).
-/

namespace NLQC.Math

open Matrix

section Factorization

variable {K : Type*} [Field K] {m n : Type*} [Fintype n]

/-- **Rank factorization**: `A = U V` with inner dimension `rank A`. -/
theorem exists_eq_mul_rank (A : Matrix m n K) :
    ∃ (U : Matrix m (Fin A.rank) K) (V : Matrix (Fin A.rank) n K), A = U * V := by
  classical
  let S := LinearMap.range A.mulVecLin
  let b : Module.Basis (Fin A.rank) K S := Module.finBasisOfFinrankEq K S rfl
  let c : n → S := fun j => ⟨A.col j, by
    rw [← Matrix.mulVec_single_one]; exact LinearMap.mem_range_self A.mulVecLin _⟩
  refine ⟨Matrix.of fun i k => (b k : m → K) i, Matrix.of fun k j => b.repr (c j) k, ?_⟩
  ext i j
  have h := congrArg (fun v : S => (v : m → K) i) (b.sum_repr (c j))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [Matrix.mul_apply]
  exact h.symm.trans (Finset.sum_congr rfl fun k _ => by rw [mul_comm]; rfl)

/-- A matrix of rank at most `N` is a sum of `N` separated products. -/
theorem exists_eq_mul_of_rank_le {A : Matrix m n K} {N : ℕ} (h : A.rank ≤ N) :
    ∃ (U : Matrix m (Fin N) K) (V : Matrix (Fin N) n K), A = U * V := by
  classical
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank A
  refine ⟨Matrix.of fun i k => if hk : k.val < A.rank then U i ⟨k, hk⟩ else 0,
    Matrix.of fun k j => if hk : k.val < A.rank then V ⟨k, hk⟩ j else 0, ?_⟩
  ext i j
  rw [show A i j = (U * V) i j from congrFun (congrFun hUV i) j, Matrix.mul_apply,
    Matrix.mul_apply]
  let g : ℕ → K := fun k => if hk : k < A.rank then U i ⟨k, hk⟩ * V ⟨k, hk⟩ j else 0
  have hL : ∑ k : Fin A.rank, U i k * V k j = ∑ k : Fin A.rank, g k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, k.isLt]
  have hR : ∑ k : Fin N, Matrix.of (fun i (k : Fin N) =>
      if hk : k.val < A.rank then U i ⟨k, hk⟩ else 0) i k *
      Matrix.of (fun (k : Fin N) j => if hk : k.val < A.rank then V ⟨k, hk⟩ j else 0) k j =
      ∑ k : Fin N, g k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.of_apply, g]
    split_ifs <;> simp
  rw [hL, hR, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g,
    ← Finset.sum_range_add_sum_Ico g h]
  have hz : ∑ k ∈ Finset.Ico A.rank N, g k = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [g, not_lt.mpr (Finset.mem_Ico.mp hk).1]
  rw [hz, add_zero]

/-- A matrix of rank zero vanishes. -/
theorem eq_zero_of_rank_eq_zero {A : Matrix m n K} (h : A.rank = 0) : A = 0 := by
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank A
  ext i j
  rw [hUV, Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => absurd k.isLt (by omega)

/-- An upper triangular matrix with nonzero diagonal has full rank. -/
theorem rank_eq_card_of_upperTriangular [Fintype m] [DecidableEq m] [LinearOrder m]
    {G : Matrix m m K} (h : ∀ i j, j < i → G i j = 0) (hd : ∀ i, G i i ≠ 0) :
    G.rank = Fintype.card m := by
  have hdet : G.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => h i j hij)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  exact rank_of_isUnit G ((isUnit_iff_isUnit_det G).mpr (Ne.isUnit hdet))

end Factorization

section RealComplex

variable {m n : Type*} [Fintype n]

/-- Real vectors that are linearly independent over `ℝ` stay independent over `ℂ`. -/
theorem linearIndependent_ofReal {κ : Type*} [Fintype κ] {v : κ → m → ℝ}
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun k i => (v k i : ℂ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg k
  have hre : ∑ k, (g k).re • v k = 0 := by
    ext i
    have := congrArg (fun w : m → ℂ => (w i).re) hg
    simpa [Finset.sum_apply, Complex.re_sum] using this
  have him : ∑ k, (g k).im • v k = 0 := by
    ext i
    have := congrArg (fun w : m → ℂ => (w i).im) hg
    simpa [Finset.sum_apply, Complex.im_sum] using this
  exact Complex.ext (by simpa using hv _ hre k) (by simpa using hv _ him k)

/-- **Real/complex rank bridge**: a real matrix has the same rank over `ℂ`. -/
theorem rank_map_ofReal (A : Matrix m n ℝ) :
    (A.map ((↑) : ℝ → ℂ)).rank = A.rank := by
  classical
  apply le_antisymm
  · obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank A
    have h : A.map ((↑) : ℝ → ℂ) = U.map Complex.ofRealHom * V.map Complex.ofRealHom := by
      rw [← Matrix.map_mul, ← hUV]
      rfl
    rw [h]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp))
  · obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
    have : Finite κ := Finite.of_injective a ha
    have := Fintype.ofFinite κ
    have hR : A.rank = Fintype.card κ := by
      rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
    have hli' := linearIndependent_ofReal hli
    have hC : Fintype.card κ ≤ (A.map ((↑) : ℝ → ℂ)).rank := by
      have : Module.Finite ℂ (Submodule.span ℂ (Set.range (A.map ((↑) : ℝ → ℂ)).col)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      rw [rank_eq_finrank_span_cols, ← finrank_span_eq_card hli']
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨k, rfl⟩
      exact ⟨a k, by ext i; simp⟩
    omega

end RealComplex

section NormSq

/-- Exchanging two pairs of nested finite sums. -/
theorem sum_comm_pairs {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

variable {S X Y U V : Type*} [Fintype S] [Fintype Y] [Fintype U] [Fintype V]

omit [Fintype Y] in
theorem sum_normSq_sum_mul (A : S → U → ℂ) (B : S → V → ℂ) :
    ((∑ u, ∑ v, Complex.normSq (∑ s, A s u * B s v) : ℝ) : ℂ) =
      ∑ p : S × S, (∑ u, A p.1 u * star (A p.2 u)) * (∑ v, B p.1 v * star (B p.2 v)) := by
  have key : ∀ u v, ((Complex.normSq (∑ s, A s u * B s v) : ℝ) : ℂ) =
      ∑ s, ∑ t, (A s u * star (A t u)) * (B s v * star (B t v)) := by
    intro u v
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, Complex.star_def]
    ring
  simp only [Complex.ofReal_sum, key, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_comm_pairs _

/-- **Rank of squared norms of a rank-`|S|` family**: the real matrix
`G x y = ∑_{u,v} |∑_s A_s(x)_u B_s(y)_v|²` has rank at most `|S|²`. -/
theorem rank_normSq_sum_le (A : S → X → U → ℂ) (B : S → Y → V → ℂ) :
    (Matrix.of fun x y => ∑ u, ∑ v, Complex.normSq (∑ s, A s x u * B s y v)).rank ≤
      Fintype.card S ^ 2 := by
  rw [← rank_map_ofReal]
  have h : (Matrix.of fun x y => ∑ u, ∑ v, Complex.normSq (∑ s, A s x u * B s y v)).map
      ((↑) : ℝ → ℂ) =
      (Matrix.of fun x (p : S × S) => ∑ u, A p.1 x u * star (A p.2 x u)) *
        Matrix.of fun (p : S × S) y => ∑ v, B p.1 y v * star (B p.2 y v) := by
    ext x y
    rw [Matrix.map_apply, Matrix.of_apply, sum_normSq_sum_mul, Matrix.mul_apply]
    rfl
  rw [h]
  refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
  rw [Fintype.card_prod, sq]

end NormSq

section NondetRank

variable {X Y : Type*} [Fintype Y]

/-- `M` is a nondeterministic matrix for `f`: nonzero exactly where `f` is true. -/
def NondetRepresents (f : X → Y → Bool) (M : Matrix X Y ℂ) : Prop :=
  ∀ x y, M x y ≠ 0 ↔ f x y = true

/-- The **nondeterministic rank** `nrank f` (de Wolf): the least rank of a complex matrix
whose support is the true set of `f`. -/
noncomputable def nondetRank (f : X → Y → Bool) : ℕ :=
  sInf {r | ∃ M : Matrix X Y ℂ, NondetRepresents f M ∧ M.rank = r}

theorem nondetRank_le {f : X → Y → Bool} {M : Matrix X Y ℂ} (h : NondetRepresents f M) :
    nondetRank f ≤ M.rank :=
  Nat.sInf_le ⟨M, h, rfl⟩

omit [Fintype Y] in
theorem nondetRepresents_indicator (f : X → Y → Bool) :
    NondetRepresents f (Matrix.of fun x y => if f x y then (1 : ℂ) else 0) := fun x y => by
  cases h : f x y <;> simp [h]

theorem exists_nondetRank (f : X → Y → Bool) :
    ∃ M : Matrix X Y ℂ, NondetRepresents f M ∧ M.rank = nondetRank f :=
  Nat.sInf_mem (s := {r | ∃ M : Matrix X Y ℂ, NondetRepresents f M ∧ M.rank = r})
    ⟨_, _, nondetRepresents_indicator f, rfl⟩

/-- **`signrank(S_f) ≤ nrank(f)² + 1`** (`lem:nrank-signrank`): the entrywise squared modulus
`|M_{xy}|²` of a nondeterministic matrix is zero on the `0`-inputs, positive on the
`1`-inputs, and has rank at most `rank(M)²`. -/
theorem signRank_le_nondetRank_sq_add_one [Fintype X] (f : X → Y → Bool) :
    signRank f ≤ nondetRank f ^ 2 + 1 := by
  obtain ⟨M, hM, hr⟩ := exists_nondetRank f
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_rank M
  have hB : (Matrix.of fun x y => Complex.normSq (M x y)) = Matrix.of fun x y =>
      ∑ _u : Unit, ∑ _v : Unit, Complex.normSq (∑ s, U x s * V s y) := by
    ext x y
    simp [hUV, Matrix.mul_apply]
  refine (signRank_le_rank_add_one f (Matrix.of fun x y => Complex.normSq (M x y))
    (fun x y hf => ?_) fun x y hf => ?_).trans (Nat.add_le_add_right ?_ 1)
  · have : M x y = 0 := by
      by_contra h
      exact Bool.false_ne_true (hf ▸ (hM x y).mp h)
    simp [this]
  · exact Complex.normSq_pos.mpr ((hM x y).mpr hf)
  · rw [hB]
    refine (rank_normSq_sum_le (fun s x (_ : Unit) => U x s)
      (fun s y (_ : Unit) => V s y)).trans (le_of_eq ?_)
    rw [Fintype.card_fin, hr]

end NondetRank

end NLQC.Math
