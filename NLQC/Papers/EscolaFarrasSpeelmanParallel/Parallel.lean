module

public import NLQC.Core.Workspace.ParallelBB84Workspace
public import NLQC.Core.Games.ParallelRoutingWorkspace

@[expose] public section

/-!
# Escolà-Farràs–Speelman: parallel f-BB84 and f-routing
-/

namespace NLQC.Papers.EscolaFarrasSpeelmanParallel

open Matrix NLQC NLQC.ClassicalCommunication NLQC.Math NLQC.Core NLQC.Core.BB84Game
  NLQC.Core.DecoderScore NLQC.Core.ParallelWorkspace NLQC.Core.CloningGame
open scoped ComplexOrder

variable {X Y A B : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype A]
  [DecidableEq A] [Fintype B] [DecidableEq B] {m : ℕ}

/-- **The FIS acceptance probability** for `m` rounds with error radius `r`: fixed state `ρ`,
POVM decoders `d (x, y)` (both attackers answer a string), uniform inputs. -/
noncomputable def fisAccept (r : ℕ) (f : X × Y → (Fin m → Bool))
    (d : X × Y → ParallelDecoder A B m)
    (ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ) : ℝ :=
  (∑ i, sameAnswerTest m r (f i) (d i) ρ) / Fintype.card (X × Y)

/-- `f` reproduces a uniform distribution over the basis strings. -/
def IsBalanced (f : X × Y → (Fin m → Bool)) : Prop :=
  ∀ z, ((Finset.univ.filter fun i => f i = z).card : ℝ) = Fintype.card (X × Y) / 2 ^ m

omit [DecidableEq X] [DecidableEq Y] in
/-- **`lemma:w_FS` and `coro:w_psi<=...`**: for balanced `f`, every FIS strategy satisfies
`ω ≤ |B_r| β^m`, and `ω ≤ λ_γ^m = (e^{h(γ)} β)^m` when `r ≤ γ m`, `0 < γ ≤ 1/2`. -/
theorem lemma_w_FS (r : ℕ) {f : X × Y → (Fin m → Bool)} (hf : IsBalanced f)
    (d : X × Y → ParallelDecoder A B m)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    fisAccept r f d ρ ≤ (errorPatterns m r).card * beta ^ m := by
  refine (isLabelGameBound_sameAnswerTest r).avg_le_of_balanced f (fun z => ?_) d hρ hρ1
  rw [hf z, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem lemma_w_FS_lambda {r : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    (hr : (r : ℝ) ≤ γ * m) {f : X × Y → (Fin m → Bool)} (hf : IsBalanced f)
    (d : X × Y → ParallelDecoder A B m)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    fisAccept r f d ρ ≤ (Real.exp (Real.binEntropy γ) * beta) ^ m := by
  refine (lemma_w_FS r hf d hρ hρ1).trans ?_
  have hb : 0 ≤ beta ^ m := pow_nonneg (half_lt_beta.le.trans' (by norm_num)) m
  rw [mul_pow, ← Real.exp_nat_mul]
  gcongr
  exact card_errorPatterns_le_exp_binEntropy hγ0 hγ hr

omit [DecidableEq X] [DecidableEq Y] in
/-- **`lem:bound w_psi for f in F`**: if `|q_f(z) - 2^{-m}| ≤ ε` for every `z`, every FIS
strategy satisfies `ω ≤ |B_r| β^m (1 + 2^m ε)`. -/
theorem lem_bound_w_psi [Nonempty X] [Nonempty Y] (r : ℕ) {f : X × Y → (Fin m → Bool)} {ε : ℝ}
    (hf : ∀ z, |((Finset.univ.filter fun i => f i = z).card : ℝ) / Fintype.card (X × Y) -
      1 / 2 ^ m| ≤ ε) (d : X × Y → ParallelDecoder A B m)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    fisAccept r f d ρ ≤ (errorPatterns m r).card * beta ^ m * (1 + 2 ^ m * ε) := by
  have h := (isLabelGameBound_sameAnswerTest (A := A) (B := B) (n := m) r).avg_le_of_deviation
    f (ε := ε) (fun z => by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      exact hf z) d hρ hρ1
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  push_cast at h
  exact h

omit [DecidableEq X] [DecidableEq Y] in
/-- **`rmk:Breidbart_attack`**: the product Breidbart state with both attackers answering
`0…0` is accepted (error-free) with probability `β^m` for every `f`. -/
theorem rmk_Breidbart_attack [Nonempty X] [Nonempty Y] (f : X × Y → (Fin m → Bool)) :
    fisAccept 0 f (fun _ => (constStringPOVM Unit, constStringPOVM Unit))
      parallelBreidbartState = beta ^ m := by
  have hN : (Fintype.card (X × Y) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ i, sameAnswerTest m 0 (f i) (constStringPOVM Unit, constStringPOVM Unit)
      parallelBreidbartState = beta ^ m := fun i => by
    rw [sameAnswerTest, sameAnswerBB84GuessOp_zero]
    exact effectScore_parallelBB84GuessOp_breidbart (f i)
  rw [fisAccept]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **`lem:number_z`, corrected**: for every state on `(A' × B') × V` and `t > 0`, at most
`2^m |B_r| β^m / t` basis strings `z` admit decoders with acceptance probability `≥ t`
(optimized score). No property of `f` is needed. -/
theorem lem_number_z_corrected (r : ℕ)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun z => t ≤ optScore (sameAnswerTest (A := A) (B := B) m r z) ρ).card :
      ℝ) ≤ 2 ^ m * ((errorPatterns m r).card * beta ^ m) / t := by
  have h := (isLabelGameBound_sameAnswerTest (A := A) (B := B) (n := m) r).card_le_of_le_optScore
    hρ hρ1 ht
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  push_cast at h
  exact h

/-- **The FIS acceptance probability for parallel f-routing**: unitary decoders `d (x, y)` on
fresh output registers, error radius `r`. -/
noncomputable def fisRoutingAccept (r : ℕ) (f : X × Y → (Fin m → Bool))
    (d : X × Y → RoutingDecoder (Fin 2) m A B)
    (ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ) : ℝ :=
  (∑ i, routingTest (Fin 2) m r (f i) (d i) ρ) / Fintype.card (X × Y)

omit [DecidableEq X] [DecidableEq Y] in
/-- **`lemma:w_FS_routing_with_error`, sharpened**: for balanced `f`, every FIS routing strategy
with at most `r` failed rounds satisfies `ω ≤ Σ_{|a| ≤ r} β^{m - |a|} ≤ |B_r| β^{m - r}`, and
`ω ≤ μ_γ^m = (e^{h(γ)} 2^γ β)^m` for `r ≤ γ m`. -/
theorem lemma_w_FS_routing_with_error (r : ℕ) {f : X × Y → (Fin m → Bool)} (hf : IsBalanced f)
    (d : X × Y → RoutingDecoder (Fin 2) m A B)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    fisRoutingAccept r f d ρ ≤ routingBound (Fin 2) m r ∧
      routingBound (Fin 2) m r ≤ (ParallelStrategy.failurePatterns m r).card *
        beta ^ (m - r) := by
  refine ⟨(isLabelGameBound_routingTest r).avg_le_of_balanced f (fun z => ?_) d hρ hρ1, ?_⟩
  · rw [hf z, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  · have h := routingBound_le_card (Q := Fin 2) (m := m) r
    have hβ : (1 + (Real.sqrt (Fintype.card (Fin 2)))⁻¹) / 2 = beta := by simp [beta]
    rwa [hβ] at h

omit [DecidableEq X] [DecidableEq Y] in
theorem lemma_w_FS_routing_with_error_mu {r : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2)
    (hr : (r : ℝ) ≤ γ * m) {f : X × Y → (Fin m → Bool)} (hf : IsBalanced f)
    (d : X × Y → RoutingDecoder (Fin 2) m A B)
    {ρ : Matrix ((A × B) × (Fin m → Fin 2)) ((A × B) × (Fin m → Fin 2)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : trace ρ = 1) :
    fisRoutingAccept r f d ρ ≤ (Real.exp (Real.binEntropy γ) * (2 : ℝ) ^ γ * beta) ^ m :=
  (lemma_w_FS_routing_with_error r hf d hρ hρ1).1.trans (routingBound_le_mu hγ0 hγ hr)

/-- **`thm:main_bb84_parallel_soundess`, direct score proof**: for a uniformly random
`f : X × Y → {0,1}^m`, `|X| = |Y| = 2^n`, `b = |B_r| β^m`, `e² b ≤ t ≤ 1`, `m ≤ n`,
`2q + k ≤ n`, `14 ln(1 + 6/t)/t ≤ 2^k`: except for a fraction `exp(-4^n t/2)` of the
functions, every `q`-qubit strategy is accepted with probability at most `2t`. -/
theorem thm_main_bb84_parallel_direct {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q r k : ℕ) (hmn : m ≤ n) (hq : 2 * q + k ≤ n) {t : ℝ}
    (ht1 : t ≤ 1) (htb : Real.exp 2 * ((errorPatterns m r).card * beta ^ m) ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    labelFunctionProb (fun f => ParallelBB84Beats (X := X) (Y := Y) q m r f (2 * t)) ≤
      Real.exp (-(4 ^ n * t / 2)) :=
  labelFunctionProb_parallelBB84Beats_le_of_pow hX hY q m r k hmn hq ht1 htb hk

/-- **`thm:main_routing_parallel_soundess`, direct score proof**, with
`b = Σ_{|a| ≤ r} β^{m - |a|}`. -/
theorem thm_main_routing_parallel_direct {n : ℕ} (hX : Fintype.card X = 2 ^ n)
    (hY : Fintype.card Y = 2 ^ n) (q r k : ℕ) (hmn : m ≤ n) (hq : 2 * q + k ≤ n) {t : ℝ}
    (ht1 : t ≤ 1) (htb : Real.exp 2 * routingBound (Fin 2) m r ≤ t)
    (hk : 14 * Real.log (1 + 6 / t) / t ≤ 2 ^ k) :
    labelFunctionProb (fun f => ParallelRoutingBeats (X := X) (Y := Y) q m r f (2 * t)) ≤
      Real.exp (-(4 ^ n * t / 2)) :=
  labelFunctionProb_parallelRoutingBeats_le_of_pow hX hY q m r k hmn hq ht1 htb hk

/-- **Erratum in `lem:q_bounded_in_rounding`**: the covering count for one fixed set `B` does not
bound the functions covered on *some* set of `β N` inputs. With one description, the constant
set `g ≡ {false}`, `N = 4` inputs and `β N = 1`: `15` functions are covered on at least one
input, while the printed count is `1 · 1^1 · 2^3 = 8`. -/
theorem rounding_count_step_fails :
    (Finset.univ.filter fun f : Fin 4 → Bool =>
        1 ≤ (Finset.univ.filter fun i => f i = false).card).card = 15 ∧
      1 * 1 ^ 1 * 2 ^ 3 < 15 := by
  decide

end NLQC.Papers.EscolaFarrasSpeelmanParallel
