module

public import NLQC.Core.Entropy.ChoiRobust
public import NLQC.Papers.WakakuwaSoedaMurao.Asymptotic

@[expose] public section

/-!
# Wakakuwa–Soeda–Murao: the asymptotic converse and the cost of Clifford gates
-/

namespace NLQC.Entropy

open Matrix NLQC NLQC.Core NLQC.Papers.WakakuwaSoedaMurao

/-- **[WSM]'s converse, asymptotic one-round form**: every achievable rate of every unitary
is at least `K(U) = S(Choi(U))`. -/
theorem asymptoticChoiLowerBound : AsymptoticChoiLowerBound := by
  classical
  intro A B _ _ _ _ _ _ U hU E hE
  refine le_of_not_gt fun hlt => ?_
  set K := choiEntropy U
  set δ := (K - E) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set L := Real.logb 2 (Fintype.card A)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  set t := δ / (3 * (L + 1)) with htdef
  have ht : 0 < t := div_pos hδ (by positivity)
  set ε := t ^ 2 / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hsqrt : Real.sqrt (2 * ε) = t := by
    rw [hεdef, show 2 * (t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq ht.le]
  have hsmall : 3 * t * L ≤ δ := by
    rw [htdef]
    have h3 : (0 : ℝ) < 3 * (L + 1) := by positivity
    rw [show 3 * (δ / (3 * (L + 1))) * L = δ * (L / (L + 1)) by field_simp]
    have : L / (L + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  obtain ⟨n₀, hn₀⟩ := hE δ hδ ε hε
  set G := afwG t
  set n := max n₀ (⌈G / δ⌉₊ + 1)
  obtain ⟨R, ρA, ρB, σA, σB, _, _, _, _, _, _, P, herr, _, hS⟩ :=
    hn₀ n (le_max_left _ _)
  have hconv := choiEntropy_sub_le P (wsmPow_mem_unitaryGroup hU n) herr
  rw [choiEntropy_wsmPow hU, card_wsmPowType, Nat.cast_pow, Real.logb_pow, hsqrt] at hconv
  have hn : G / δ < n := by
    have h1 : G / δ ≤ ⌈G / δ⌉₊ := Nat.le_ceil _
    have h2 : (⌈G / δ⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast le_max_right n₀ (⌈G / δ⌉₊ + 1)
    linarith
  have hn' : G < n * δ := by rwa [div_lt_iff₀ hδ] at hn
  have hK : K = E + 3 * δ := by rw [hδdef]; ring
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have key : (n : ℝ) * K - 3 * t * (n * L) - G ≤ n * (E + δ) := hconv.trans hS
  rw [hK] at key
  nlinarith [mul_le_mul_of_nonneg_left hsmall hn0]

/-- **[WSM]'s converse for the cost, every unitary**: `K(U) ≤ E_LOSCC(U)` in `EReal`. This is
sound without knowing that `U` has a finite achievable rate (then both sides of a real-valued
`sInf` statement would disagree: the real infimum of the empty set is `0`). -/
theorem asymptoticCostLOSCC_ge_choiEntropy {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ unitaryGroup (A × B) ℂ) : (choiEntropy U : EReal) ≤ asymptoticCostLOSCC U :=
  choiEntropy_le_asymptoticCostLOSCC asymptoticChoiLowerBound hU

/-- **[WSM], "Unitaries with No Trade-off", one-round version**: a generalized Clifford gate
has asymptotic LOSCC entanglement cost exactly `K(U) = S(Choi(U))` (in particular finite). -/
theorem asymptoticCostLOSCC_cliffordForm {A B SA SB : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] [Fintype SA] [DecidableEq SA]
    [Fintype SB] [DecidableEq SB] (EA : UnitaryErrorBasis A SA) (EB : UnitaryErrorBasis B SB)
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ unitaryGroup (A × B) ℂ)
    (h : IsCliffordForm EA EB U) : asymptoticCostLOSCC U = choiEntropy U :=
  asymptoticCostLOSCC_eq_choiEntropy asymptoticChoiLowerBound EA EB hU h

end NLQC.Entropy
