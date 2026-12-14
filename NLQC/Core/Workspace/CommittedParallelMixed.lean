module

public import NLQC.Core.Workspace.CommittedParallelRandom
public import NLQC.Math.HermitianRankOneSum

@[expose] public section

/-!
# Committed parallel attacks with mixed initial states

Escolà-Farràs–Škorić–Speelman, arXiv:2606.25037v2, appendix `app:strategy-form` (first step):
an attack whose initial state on `(W_A × W_B) × V` is a density matrix `ρ` is matched or
outperformed by the same attack started from one of the pure states of a spectral decomposition
of `ρ`, since the acceptance probability is linear in `ρ`.

* `branchOp S x y j l`: the operator `(K_j ⊗ L_l) ⊗ 1_V` with the outputs assigned to their
  recipients; `branchVec = branchOp ψ` (`branchVec_eq_mulVec`).
* `outcomeProbMixed`, `acceptProbMixed S ρ k γ f`: outcome and acceptance probabilities for the
  initial density matrix `ρ` (the strategy's own pure state is ignored); additive and
  real-homogeneous in `ρ`; for `ρ = |φ⟩⟨φ|` they are those of `S.withState φ`
  (`acceptProbMixed_pure`).
* `exists_acceptProbMixed_le`: for every density matrix `ρ` some unit vector `φ` has
  `acceptProbMixed S ρ ≤ (S.withState φ).acceptProb`
  (`NLQC.Math.PosSemidef.exists_sum_smul_vecMulVec`).
-/

namespace NLQC.Core

open Matrix NLQC BoundedWorkspace DecoderScore CommittedBB84 BB84Game
open scoped Kronecker ComplexOrder

namespace CommittedParallelStrategy

variable {X Y WA WB SA SB : Type} {KA MA : SA → Type} {KB MB : SB → Type} {m : ℕ}
  [Fintype WA] [Fintype WB] [DecidableEq WA] [DecidableEq WB] [∀ s, Fintype (KA s)]
  [∀ s, Fintype (MA s)] [∀ s, Fintype (KB s)] [∀ s, Fintype (MB s)] [∀ s, DecidableEq (KA s)]
  [∀ s, DecidableEq (MA s)] [∀ s, DecidableEq (KB s)] [∀ s, DecidableEq (MB s)]

variable (S : CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m)

/-- The attack with its initial state replaced by the unit vector `φ`. -/
def withState (φ : (WA × WB) × (Fin m → Fin 2) → ℂ) (hφ : IsUnitVector φ) :
    CommittedParallelStrategy X Y WA WB SA SB KA MA KB MB m :=
  { S with state := φ, state_unit := hφ }

/-- **The branch operator** `(K_j ⊗ L_l) ⊗ 1_V`, outputs assigned to their recipients. -/
def branchOp (x : X) (y : Y) (j : S.JA) (l : S.JB) :
    Matrix (((KA (S.splitA x j) × MB (S.splitB y l)) × (KB (S.splitB y l) × MA (S.splitA x j))) ×
      (Fin m → Fin 2)) ((WA × WB) × (Fin m → Fin 2)) ℂ :=
  Matrix.of fun i w => S.krausA x j (i.1.1.1, i.1.2.2) w.1.1 *
    S.krausB y l (i.1.2.1, i.1.1.2) w.1.2 *
    if i.2 = w.2 then 1 else 0

theorem branchVec_eq_mulVec (x : X) (y : Y) (j : S.JA) (l : S.JB) :
    S.branchVec x y j l = S.branchOp x y j l *ᵥ S.state := by
  funext ⟨⟨⟨ka, mb⟩, ⟨kb, ma⟩⟩, r⟩
  rw [branchVec_apply]
  simp only [branchOp, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Outcome probabilities for a mixed initial state** `ρ`. -/
noncomputable def outcomeProbMixed (ρ : Matrix ((WA × WB) × (Fin m → Fin 2))
    ((WA × WB) × (Fin m → Fin 2)) ℂ) (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB)
    (v a b : Fin m → Fin 2) : ℝ :=
  effectScore (((S.povmA x y j l).effect a ⊗ₖ (S.povmB x y j l).effect b) ⊗ₖ
    pureState (parallelBB84Vec z v)) (S.branchOp x y j l * ρ * (S.branchOp x y j l)ᴴ)

/-- **The acceptance probability for a mixed initial state** `ρ`. -/
noncomputable def acceptProbMixed [Fintype X] [Fintype Y]
    (ρ : Matrix ((WA × WB) × (Fin m → Fin 2)) ((WA × WB) × (Fin m → Fin 2)) ℂ) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) : ℝ :=
  open Classical in
  inputAverage fun x y => ∑ j, ∑ l, ∑ v, ∑ a, ∑ b,
    if Accepts k γ (S.commitA x j) (S.commitB y l) v a b then
      S.outcomeProbMixed ρ (f (x, y)) x y j l v a b else 0

theorem outcomeProbMixed_add (ρ σ : Matrix ((WA × WB) × (Fin m → Fin 2))
    ((WA × WB) × (Fin m → Fin 2)) ℂ) (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB)
    (v a b : Fin m → Fin 2) :
    S.outcomeProbMixed (ρ + σ) z x y j l v a b =
      S.outcomeProbMixed ρ z x y j l v a b + S.outcomeProbMixed σ z x y j l v a b := by
  simp only [outcomeProbMixed, effectScore, Matrix.mul_add, Matrix.add_mul, trace_add,
    Complex.add_re]

theorem outcomeProbMixed_smul (r : ℝ) (ρ : Matrix ((WA × WB) × (Fin m → Fin 2))
    ((WA × WB) × (Fin m → Fin 2)) ℂ) (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB)
    (v a b : Fin m → Fin 2) :
    S.outcomeProbMixed ((r : ℂ) • ρ) z x y j l v a b =
      r * S.outcomeProbMixed ρ z x y j l v a b := by
  simp only [outcomeProbMixed, effectScore, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul]

/-- **Pure initial states**: `ρ = |φ⟩⟨φ|` gives the outcome probabilities of `S.withState φ`. -/
theorem outcomeProbMixed_pure {φ : (WA × WB) × (Fin m → Fin 2) → ℂ} (hφ : IsUnitVector φ)
    (z : Fin m → Bool) (x : X) (y : Y) (j : S.JA) (l : S.JB) (v a b : Fin m → Fin 2) :
    S.outcomeProbMixed (vecMulVec φ (star φ)) z x y j l v a b =
      (S.withState φ hφ).outcomeProb z x y j l v a b := by
  have h : (S.withState φ hφ).branchVec x y j l = S.branchOp x y j l *ᵥ φ :=
    (S.withState φ hφ).branchVec_eq_mulVec x y j l
  unfold outcomeProbMixed outcomeProb
  rw [mul_vecMulVec_mul_conjTranspose, ← h]
  rfl

theorem acceptProbMixed_add [Fintype X] [Fintype Y] (ρ σ : Matrix ((WA × WB) × (Fin m → Fin 2))
    ((WA × WB) × (Fin m → Fin 2)) ℂ) (k : ℕ) (γ : ℝ) (f : X × Y → (Fin m → Bool)) :
    S.acceptProbMixed (ρ + σ) k γ f = S.acceptProbMixed ρ k γ f + S.acceptProbMixed σ k γ f := by
  classical
  simp only [acceptProbMixed, inputAverage, outcomeProbMixed_add, ite_add_zero,
    Finset.sum_add_distrib, mul_add]

theorem acceptProbMixed_smul [Fintype X] [Fintype Y] (r : ℝ)
    (ρ : Matrix ((WA × WB) × (Fin m → Fin 2)) ((WA × WB) × (Fin m → Fin 2)) ℂ) (k : ℕ) (γ : ℝ)
    (f : X × Y → (Fin m → Bool)) :
    S.acceptProbMixed ((r : ℂ) • ρ) k γ f = r * S.acceptProbMixed ρ k γ f := by
  classical
  simp only [acceptProbMixed, inputAverage, outcomeProbMixed_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl
    fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

theorem acceptProbMixed_sum [Fintype X] [Fintype Y] {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (M : ι → Matrix ((WA × WB) × (Fin m → Fin 2)) ((WA × WB) × (Fin m → Fin 2)) ℂ) (k : ℕ)
    (γ : ℝ) (f : X × Y → (Fin m → Bool)) :
    S.acceptProbMixed (∑ i ∈ s, (w i : ℂ) • M i) k γ f =
      ∑ i ∈ s, w i * S.acceptProbMixed (M i) k γ f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := S.acceptProbMixed_smul 0 0 k γ f
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, acceptProbMixed_add, acceptProbMixed_smul, ih]

/-- **Mixed initial states reduce to pure ones** (`app:strategy-form`): for every density
matrix `ρ` there is a unit vector `φ` with `acceptProbMixed S ρ ≤ (S.withState φ).acceptProb`. -/
theorem exists_acceptProbMixed_le [Fintype X] [Fintype Y]
    {ρ : Matrix ((WA × WB) × (Fin m → Fin 2)) ((WA × WB) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) (k : ℕ) (γ : ℝ) (f : X × Y → (Fin m → Bool)) :
    ∃ (φ : (WA × WB) × (Fin m → Fin 2) → ℂ) (hφ : IsUnitVector φ),
      S.acceptProbMixed ρ k γ f ≤ (S.withState φ hφ).acceptProb k γ f := by
  classical
  obtain ⟨w, u, hw0, hw1, hu, hρeq⟩ := NLQC.Math.PosSemidef.exists_sum_smul_vecMulVec hρ hρ1
  have huv : ∀ i, IsUnitVector (u i) := fun i =>
    (isUnitVector_iff_star_dotProduct_self _).mpr (hu i)
  have hne : (Finset.univ : Finset ((WA × WB) × (Fin m → Fin 2))).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hw1
    exact zero_ne_one hw1
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => (S.withState (u i) (huv i)).acceptProb k γ f) hne
  refine ⟨u i₀, huv i₀, ?_⟩
  have hpure : ∀ i, S.acceptProbMixed (vecMulVec (u i) (star (u i))) k γ f =
      (S.withState (u i) (huv i)).acceptProb k γ f := fun i => by
    unfold acceptProbMixed acceptProb
    simp only [S.outcomeProbMixed_pure (huv i)]
    rfl
  rw [hρeq, acceptProbMixed_sum]
  simp only [hpure]
  calc ∑ i, w i * (S.withState (u i) (huv i)).acceptProb k γ f ≤
      ∑ i, w i * (S.withState (u i₀) (huv i₀)).acceptProb k γ f :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ _))
          (hw0 i)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

end CommittedParallelStrategy

end NLQC.Core
