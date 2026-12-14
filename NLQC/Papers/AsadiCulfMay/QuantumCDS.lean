module

public import NLQC.Papers.AsadiCulfMay.Applications
public import NLQC.Core.CDQS.CDSRoute

@[expose] public section

/-!
# Schmidt-rank lower bounds for disclosure of a qubit

Apply the routing structure matrix directly to quantum CDS. Perfect privacy gives
zero entries on the false inputs, while correctness error below one half makes
the other entries positive. No bound on either message dimension is required.
-/

namespace NLQC.Papers.AsadiCulfMay

open Matrix NLQC NLQC.Core

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A perfectly private disclosure protocol yields a nonnegative matrix with
support exactly on the true inputs and rank at most the fourth power of the
resource Schmidt rank. The correctness error is half the diamond norm. -/
theorem cdqs_support_matrix {C : CDQS X Y (Fin 2)} {f : X → Y → Bool} {ε : ℝ}
    (hc : C.Correct f ε) (hs : C.Secure f 0) (hε : ε < 1 / 2) :
    ∃ G : Matrix X Y ℝ, (∀ x y, f x y = false → G x y = 0) ∧
      (∀ x y, f x y = true → 0 < G x y) ∧ G.rank ≤ schmidtRank C.resource ^ 4 := by
  obtain ⟨P, eA, eB, he, hP⟩ := CDQS.exists_isRouteErr hc hs
  simp only [mul_zero, Real.sqrt_zero] at hP
  have hf := hP.isRouteFidelity
  have hlt : ε < 1 - 1 / (Fintype.card (Fin 2) : ℝ) := by
    rw [Fintype.card_fin]; push_cast; linarith
  refine ⟨P.routeStructureMatrix, fun _ _ h => hf.routeStructure_eq_zero h,
    fun _ _ h => hf.routeStructure_pos hlt h, ?_⟩
  rw [← CDS.schmidtRank_congr eA eB he]
  exact P.rank_routeStructureMatrix_le

private theorem linear_bound {n d : ℕ} (h : 2 ^ n ≤ d ^ 4) :
    (n : ℝ) / 4 ≤ Real.logb 2 d := by
  have hl := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity : 0 < (2 : ℝ) ^ n)
    (show (2 : ℝ) ^ n ≤ (d : ℝ) ^ 4 by exact_mod_cast h)
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hl
  push_cast at hl
  linarith

/-- Disclosing a qubit on equality of two n-bit strings needs log Schmidt
rank at least n/4, even allowing correctness error strictly below 1/2. -/
theorem cdqs_eq_bits {n : ℕ} {C : CDQS (Fin n → Fin 2) (Fin n → Fin 2) (Fin 2)} {ε : ℝ}
    (hc : C.Correct (eqFn _) ε) (hs : C.Secure (eqFn _) 0) (hε : ε < 1 / 2) :
    (n : ℝ) / 4 ≤ Real.logb 2 (schmidtRank C.resource) := by
  obtain ⟨G, h0, h1, hr⟩ := cdqs_support_matrix hc hs hε
  rw [rank_eqPattern h0 h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hr
  exact linear_bound hr

/-- The same linear lower bound holds for disjointness of two n-bit sets. -/
theorem cdqs_disjointness {n : ℕ} {C : CDQS (Fin n → Fin 2) (Fin n → Fin 2) (Fin 2)} {ε : ℝ}
    (hc : C.Correct (disjFn n) ε) (hs : C.Secure (disjFn n) 0) (hε : ε < 1 / 2) :
    (n : ℝ) / 4 ≤ Real.logb 2 (schmidtRank C.resource) := by
  obtain ⟨G, h0, h1, hr⟩ := cdqs_support_matrix hc hs hε
  rw [rank_disjPattern h0 h1] at hr
  exact linear_bound hr

end NLQC.Papers.AsadiCulfMay
