module

public import NLQC.Core.Games.BroadcastReductions
public import NLQC.Math.TwoProjectors

@[expose] public section

/-!
# Upper bounds on post-information discrimination
-/

namespace NLQC.Core.Broadcast

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math
open scoped ComplexOrder

section Transversal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `re Tr(M A) ≤ C re Tr M` for `M ≥ 0` and `A ≤ C I`. -/
theorem re_trace_mul_le_of_psd {M A : Matrix ι ι ℂ} (hM : M.PosSemidef) {C : ℝ}
    (hA : ((C : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef) :
    (trace (M * A)).re ≤ C * (trace M).re := by
  have h := trace_mul_re_nonneg hM hA
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul] at h
  linarith

variable {Θ K X : Type} [Fintype Θ] [Fintype K] [DecidableEq K] [Fintype X]

omit [Fintype X] in
/-- For each class `θ`, at most the label `g θ x` is decoded from the outcome `x`. -/
theorem sum_ite_decode_eq [DecidableEq Θ] (cls : K → Θ) (g : Θ → X → K) (x : X)
    (f : K → ℝ) :
    ∑ k, (if g (cls k) x = k then 1 else 0) * f k =
      ∑ θ, if cls (g θ x) = θ then f (g θ x) else 0 := by
  calc ∑ k, (if g (cls k) x = k then 1 else 0) * f k
      = ∑ k, ∑ θ, if cls k = θ then (if g θ x = k then f k else 0) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_ite_eq]
        simp [ite_mul]
    _ = ∑ θ, ∑ k, if g θ x = k then (if cls k = θ then f k else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> rfl
    _ = ∑ θ, if cls (g θ x) = θ then f (g θ x) else 0 := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Finset.sum_ite_eq]
        simp

/-- **Deterministic post-information decoders and transversal sums**: if every transversal sum
`Σ_θ p(s θ) ρ_{s θ}` (with `cls (s θ) = θ`) is at most `C I`, every POVM `M` and deterministic
decoder `g` score at most `C d` on the ensemble `ρ` with prior `classPrior cls p`. -/
theorem score_classPrior_detProb_le [DecidableEq Θ] (cls : K → Θ)
    (hcls : Function.Surjective cls) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ρ : K → Matrix ι ι ℂ} (hρ : ∀ k, (ρ k).PosSemidef) {C : ℝ}
    (hC : ∀ s : Θ → K, (∀ θ, cls (s θ) = θ) →
      ((C : ℂ) • (1 : Matrix ι ι ℂ) - ∑ θ, ((p (s θ) : ℝ) : ℂ) • ρ (s θ)).PosSemidef)
    (M : FinitePOVM ι X) (g : Θ → X → K) :
    score (classPrior cls p) (detProb M g fun _ k => ρ k) ≤ C * Fintype.card ι := by
  choose r hr using hcls
  set t : X → K → ℝ := fun x k => (trace (M.effect x * ρ k)).re
  have ht : ∀ x k, 0 ≤ t x k := fun x k => trace_mul_re_nonneg (M.positive x) (hρ k)
  have e1 : score (classPrior cls p) (detProb M g fun _ k => ρ k) =
      ∑ x, ∑ k, (if g (cls k) x = k then 1 else 0) * (p k * t x k) := by
    rw [score_classPrior, Finset.sum_comm]
    simp only [detProb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
  rw [e1]
  have hx : ∀ x, ∑ k, (if g (cls k) x = k then 1 else 0) * (p k * t x k) ≤
      C * (trace (M.effect x)).re := by
    intro x
    rw [sum_ite_decode_eq cls g x fun k => p k * t x k]
    set s : Θ → K := fun θ => if cls (g θ x) = θ then g θ x else r θ
    have hs : ∀ θ, cls (s θ) = θ := fun θ => by
      by_cases h : cls (g θ x) = θ
      · simp only [s, h, ↓reduceIte]
      · simp only [s, h, ↓reduceIte, hr]
    calc ∑ θ, (if cls (g θ x) = θ then p (g θ x) * t x (g θ x) else 0)
        ≤ ∑ θ, p (s θ) * t x (s θ) := Finset.sum_le_sum fun θ _ => by
          by_cases h : cls (g θ x) = θ
          · simp only [s, h, ↓reduceIte, le_refl]
          · simp only [h, ↓reduceIte]
            exact mul_nonneg (hp _) (ht _ _)
      _ = (trace (M.effect x * ∑ θ, ((p (s θ) : ℝ) : ℂ) • ρ (s θ))).re := by
          simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
            Complex.re_sum, Complex.re_ofReal_mul, t]
      _ ≤ C * (trace (M.effect x)).re := re_trace_mul_le_of_psd (M.positive x) (hC s hs)
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_sum, M.normalized, trace_one,
    Complex.natCast_re]

/-- **Post-information value and transversal sums**: under the hypothesis of
`score_classPrior_detProb_le`, `P_{p-i} ≤ C d` for all finite POVMs and stochastic decoders. -/
theorem piValue_classPrior_le [DecidableEq Θ] [Nonempty K] (cls : K → Θ)
    (hcls : Function.Surjective cls) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    {ρ : K → Matrix ι ι ℂ} (hρ : ∀ k, (ρ k).PosSemidef) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : Θ → K, (∀ θ, cls (s θ) = θ) →
      ((C : ℂ) • (1 : Matrix ι ι ℂ) - ∑ θ, ((p (s θ) : ℝ) : ℂ) • ρ (s θ)).PosSemidef) :
    piValue (classPrior cls p) (fun _ k => ρ k) ≤ C * Fintype.card ι := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨Y, _, _, T, rfl⟩
  obtain ⟨g, hg⟩ := T.exists_det_ge (classPrior cls p) fun _ k => ρ k
  exact hg.trans (score_classPrior_detProb_le cls hcls hp hρ hC T.povm g)

end Transversal

section Values

variable {Θ K ιB : Type} [Fintype Θ] [DecidableEq Θ] [Fintype K] [DecidableEq K] [Fintype ιB]
  [DecidableEq ιB]

/-- **`Pr_LOSCC` and transversal sums**: for `{|cls k⟩|b_k⟩}` with prior `p`, if every
transversal sum `Σ_θ p(s θ) |b_{s θ}⟩⟨b_{s θ}|` is at most `C I`, then `Pr_LOSCC ≤ C d`. -/
theorem losccValue_le_of_transversal [Nonempty K] (cls : K → Θ)
    (hcls : Function.Surjective cls) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (b : K → ιB → ℂ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : Θ → K, (∀ θ, cls (s θ) = θ) →
      ((C : ℂ) • (1 : Matrix ιB ιB ℂ) -
        ∑ θ, ((p (s θ) : ℝ) : ℂ) • pureState (b (s θ))).PosSemidef) :
    losccValue p (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b ≤ C * Fintype.card ιB := by
  rw [losccValue_eq_piValue cls hp]
  exact piValue_classPrior_le cls hcls hp (fun k => posSemidef_vecMulVec_self_star (b k)) hC0 hC

/-- **`Pr_LOSQC` and transversal sums**, for at most two classes. -/
theorem losqcValue_le_of_transversal [Nonempty K] (hΘ : Fintype.card Θ ≤ 2) (cls : K → Θ)
    (hcls : Function.Surjective cls) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (b : K → ιB → ℂ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s : Θ → K, (∀ θ, cls (s θ) = θ) →
      ((C : ℂ) • (1 : Matrix ιB ιB ℂ) -
        ∑ θ, ((p (s θ) : ℝ) : ℂ) • pureState (b (s θ))).PosSemidef) :
    losqcValue p (fun k => (Pi.single (cls k) 1 : Θ → ℂ)) b ≤ C * Fintype.card ιB := by
  rw [losqcValue_eq_losccValue hΘ cls hp]
  exact losccValue_le_of_transversal cls hcls hp b hC0 hC

end Values

section TwoProjectors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Two weighted pure states**: if `|⟨u|v⟩| ≤ c` for unit vectors `u, v` and `q ≥ 0`, then
`q |u⟩⟨u| + q |v⟩⟨v| ≤ q (1 + c) I`. -/
theorem vecMulVec_add_le {u v : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) {c q : ℝ}
    (hc : ‖star u ⬝ᵥ v‖ ≤ c) (hq : 0 ≤ q) :
    (((q * (1 + c) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      ((q : ℂ) • pureState u + (q : ℂ) • pureState v)).PosSemidef := by
  have h := posSemidef_smul_one_sub_vecMulVec_add hu hv
  have hd : (((q * (c - ‖star u ⬝ᵥ v‖) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
    refine PosSemidef.one.smul ?_
    exact Complex.zero_le_real.mpr (mul_nonneg hq (by linarith))
  have hsum := hd.add (h.smul (Complex.zero_le_real.mpr hq))
  convert hsum using 1
  simp only [pureState, smul_sub, smul_add, smul_smul]
  push_cast
  module

end TwoProjectors

end NLQC.Core.Broadcast
