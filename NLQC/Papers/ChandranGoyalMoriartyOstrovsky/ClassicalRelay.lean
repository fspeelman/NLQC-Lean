module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Classical position verification by timed messages

Signals travel at unit speed in a real normed space. Each verifier and
the claimed position are fixed. Messages can be copied, stored and relayed
without processing delay. Fixing the prover's random tape makes each reply
a function of the time and of the incoming history up to that time.
-/

namespace NLQC.Papers.ChandranGoyalMoriartyOstrovsky

variable {I C R E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A stream indexed by sender and emission time. Silence is represented by
`none`. With fixed known delays the receiver can recover the emission time. -/
abbrev Stream (I C : Type) := I → ℝ → Option C

/-- Only messages already received at time `t` can affect a reply. -/
noncomputable def received (delay : I → ℝ) (t : ℝ) (s : Stream I C) : Stream I C :=
  fun i u => if u + delay i ≤ t then s i u else none

/-- Verifier `i`'s incoming stream from a prover at `p`. The prover can
compute a different message for each verifier from the entire history. -/
noncomputable def honest (v : I → E) (p : E)
    (reply : ℝ → Stream I C → I → Option R) (s : Stream I C) : Stream I R :=
  fun i t =>
    let u := t - dist p (v i)
    reply u (received (fun j => dist (v j) p) u s) i

/-- The agent at `a j` copies each challenge from verifier `j` to every
other agent. Agent `i` uses only messages that reached it by its own send
time. It discards early information outside the simulated prover's past. -/
noncomputable def relayed (v : I → E) (p : E) (a : I → E) (r : ℝ)
    (reply : ℝ → Stream I C → I → Option R) (s : Stream I C) : Stream I R :=
  fun i t =>
    let u := t - dist (a i) (v i)
    let localHistory := received (fun j => dist (v j) (a j) + dist (a j) (a i)) u s
    reply (u - r) (received (fun j => dist (v j) p) (u - r) localHistory) i

/-- Intercept each incoming path at the same positive radius. -/
theorem relay_positions [Fintype I] [Nonempty I] (v : I → E) (p : E)
    (hv : ∀ i, v i ≠ p) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : I → E, ∀ i,
      dist (a i) p = r ∧ dist (v i) (a i) = dist (v i) p - r ∧ a i ≠ v i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => dist (v i) p)
    Finset.univ_nonempty
  let r := dist (v j) p / 2
  have hr : 0 < r := half_pos (dist_pos.mpr (hv j))
  refine ⟨r, hr, fun i => (r / dist (v i) p) • (v i - p) + p, fun i => ?_⟩
  have hi : r < dist (v i) p := lt_of_lt_of_le (half_lt_self (dist_pos.mpr (hv j)))
    (hj i (Finset.mem_univ _))
  have hd : 0 < dist (v i) p := hr.trans hi
  have hdiv : r / dist (v i) p < 1 := (div_lt_one hd).mpr hi
  have he : dist (v i) ((r / dist (v i) p) • (v i - p) + p) = dist (v i) p - r := by
    rw [dist_eq_norm, ← sub_sub, sub_right_comm, ← show (1 - r / dist (v i) p) • (v i - p) =
      (v i - p) - (r / dist (v i) p) • (v i - p) by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hdiv), ← dist_eq_norm,
      sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  refine ⟨?_, he, (dist_pos.mp (he.symm ▸ sub_pos.mpr hi)).symm⟩
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hd), ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']

/-- The classical attack reproduces every verifier's complete incoming
stream, including arrival times. One placement works for all tapes, reply
rules and challenge streams, including streams chosen adaptively. -/
theorem classical_relay [Fintype I] [Nonempty I] (v : I → E) (p : E)
    (hv : ∀ i, v i ≠ p) :
    ∃ r : ℝ, 0 < r ∧ ∃ a : I → E, (∀ i, dist (a i) p = r ∧ a i ≠ v i) ∧
      ∀ (reply : ℝ → Stream I C → I → Option R), relayed v p a r reply = honest v p reply := by
  obtain ⟨r, hr, a, ha⟩ := relay_positions v p hv
  refine ⟨r, hr, a, fun i => ⟨(ha i).1, (ha i).2.2⟩, ?_⟩
  intro reply
  funext s i t
  have ht : t - dist (a i) (v i) - r = t - dist p (v i) := by
    rw [dist_comm (a i), (ha i).2.1, dist_comm p]
    ring
  unfold relayed honest
  dsimp only
  rw [ht]
  congr 1
  funext j u
  have hdist : dist (a j) (a i) ≤ r + r := by
    simpa only [(ha j).1, dist_comm p (a i), (ha i).1] using dist_triangle (a j) p (a i)
  by_cases h : u + dist (v j) p ≤ t - dist p (v i)
  · have harr : u + (dist (v j) (a j) + dist (a j) (a i)) ≤ t - dist (a i) (v i) := by
      rw [(ha j).2.1]
      linarith
    simp [received, h, harr]
  · simp [received, h]

end NLQC.Papers.ChandranGoyalMoriartyOstrovsky
