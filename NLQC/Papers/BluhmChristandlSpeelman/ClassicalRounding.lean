module

public import NLQC.Core.CDQS.RoutePrepareMeasure
public import NLQC.Papers.BluhmChristandlSpeelman.RandomBB84
public import NLQC.Math.DistributionalSMP

@[expose] public section

/-!
# Bluhm–Christandl–Speelman: classical roundings and Hamming-ball counting
-/

namespace NLQC.Papers.BluhmChristandlSpeelman

open NLQC.Core NLQC.Core.BoundedWorkspace NLQC.Math Real
open scoped Finset

/-! ### Hamming balls (`eq:entropy_estimate`) -/

/-- **`V(n, a)` is the volume of a Hamming ball** of radius `a` in `{0,1}^n`. -/
theorem card_hammingBall_bits (n a : ℕ) (x : Fin n → Bool) :
    #{y : Fin n → Bool | hammingDist x y ≤ a} = hammingBallVolume n a := by
  rw [card_hammingBall, Fintype.card_fin]

/-- **`eq:entropy_estimate`** (MacWilliams–Sloane): `V(N, r) ≤ 2^(N h₂(r/N))` whenever
`r/N ≤ 1/2`, with `h₂` the binary entropy in bits. -/
theorem eq_entropy_estimate {N r : ℕ} (h2r : 2 * r ≤ N) :
    (hammingBallVolume N r : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (Real.binEntropy (r / N) / Real.log 2)) :=
  hammingBallVolume_le_two_rpow h2r

/-! ### Counting the rounded tables (`lem:stable_E4`) -/

/-- The input pairs on which `g(f_A x, f_B y, λ)` equals `f(x, y)`. -/
def agreeCount {n k : ℕ} (g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool)
    (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool) (f : Bits n → Bits n → Bool) : ℕ :=
  #{xy : Bits n × Bits n | g (fA xy.1) (fB xy.2) lam = f xy.1 xy.2}

/-- **The counting step of `lem:stable_E4`**, for any rounding function `g` of size `k` and any
radius `r`: the probability that some `(f_A, f_B, λ)` matches `f` on all but at most `r` of the
`4^n` input pairs is at most `2^((2^(n+1)+1)k) V(4^n, r) / 2^(4^n)` (there are
`2^((2^(n+1)+1)k)` choices of `(f_A, f_B, λ)` and each Hamming ball has `V(4^n, r)` points). -/
theorem lem_stable_E4_count {n k : ℕ}
    (g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool) (r : ℕ) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool), 4 ^ n ≤ agreeCount g fA fB lam f + r) ≤
      (2 : ℝ) ^ ((2 * 2 ^ n + 1) * k) * hammingBallVolume (4 ^ n) r / 2 ^ (4 ^ n) := by
  classical
  let κ := (Bits n → Fin k → Bool) × (Bits n → Fin k → Bool) × (Fin k → Bool)
  let T : κ → Bits n × Bits n → Bool := fun t xy => g (t.1 xy.1) (t.2.1 xy.2) t.2.2
  have hN : Fintype.card (Bits n × Bits n) = 4 ^ n := by
    rw [Fintype.card_prod, card_bits_eq_two_pow, ← mul_pow]
    norm_num
  have hsub : ∀ f : Bits n → Bits n → Bool,
      (∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool),
        4 ^ n ≤ agreeCount g fA fB lam f + r) →
      ∃ t : κ, hammingDist (Function.uncurry f) (T t) ≤ r := by
    rintro f ⟨fA, fB, lam, h⟩
    refine ⟨(fA, fB, lam), ?_⟩
    rw [hammingDist_comm]
    refine hammingDist_le_of_card_agree ?_
    rw [hN]
    exact h
  refine (uniformFunctionProb_le_of_uncurry (P := fun g' => ∃ t : κ, hammingDist g' (T t) ≤ r)
    hsub).trans ?_
  have hc := card_filter_exists_hammingDist_le T r
  rw [hN] at hc
  have hκ : Fintype.card κ = 2 ^ ((2 * 2 ^ n + 1) * k) := by
    simp only [κ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hκ] at hc
  rw [Fintype.card_fun, hN, Fintype.card_bool]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hc

theorem four_pow_eq_sixteen_mul {n : ℕ} (hn : 2 ≤ n) : 4 ^ n = 16 * 4 ^ (n - 2) := by
  conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
  ring

/-- `V(4^n, 4^(n-1)) ≤ 2^(13 · 4^(n-2))` (`h(1/4) ≤ 13/16` bits): from
`V(N, r) ≤ 4^r (4/3)^(N-r)` and `3^12 ≥ 2^19`. -/
theorem hammingBallVolume_quarter_le {n : ℕ} (hn : 2 ≤ n) :
    (hammingBallVolume (4 ^ n) (4 ^ (n - 1)) : ℝ) ≤ (2 : ℝ) ^ (13 * 4 ^ (n - 2)) := by
  set m := 4 ^ (n - 2)
  have hr : 4 ^ (n - 1) = 4 * m := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
  have hN : 4 ^ n = 16 * m := four_pow_eq_sixteen_mul hn
  have h := hammingBallVolume_le_inv_pow (N := 4 ^ n) (r := 4 ^ (n - 1)) (by rw [hr, hN]; omega)
    (p := 1 / 4) (by norm_num) (by norm_num)
  refine h.trans ?_
  rw [hr, hN, show 16 * m - 4 * m = 12 * m by omega, pow_mul, pow_mul, ← mul_pow, ← inv_pow,
    pow_mul]
  refine pow_le_pow_left₀ (by norm_num) ?_ m
  norm_num

/-- **The arithmetic of `lem:stable_E4`** (with the partition count): for `2q + 10 ≤ n` and
`k ≤ 10 · 4^(q+1)`, `(q+1)² 2^((2^(n+1)+1)k) 2^(13 · 4^(n-2)) 2^(2^n) ≤ 2^(4^n)`. -/
theorem stableE4_arith {n q k : ℕ} (hq : 2 * q + 10 ≤ n) (hk : k ≤ 10 * 4 ^ (q + 1)) :
    (q + 1) ^ 2 * 2 ^ ((2 * 2 ^ n + 1) * k) * 2 ^ (13 * 4 ^ (n - 2)) * 2 ^ (2 ^ n) ≤
      2 ^ (4 ^ n) := by
  set a := 2 ^ n with ha_def
  set m := 4 ^ (n - 2) with hm_def
  have hq1 : (q + 1) ^ 2 ≤ 2 ^ (2 * q) := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, show (4 : ℕ) ^ q = (2 ^ q) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) 2
  have h4q : 1024 * 4 ^ q ≤ a := by
    have : 2 ^ (2 * q + 10) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hq
    rw [pow_add, pow_mul] at this
    norm_num at this
    linarith
  have ha : 1024 ≤ a := by
    have : 2 ^ 10 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [ha_def] using this
  have h4n : 4 ^ n = 16 * m := four_pow_eq_sixteen_mul (by omega)
  have hmA : 16 * m = a * a := by
    rw [← h4n, ha_def, ← mul_pow]
    norm_num
  have hqa : q ≤ a := (Nat.lt_two_pow_self (n := q)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk' : k ≤ 40 * 4 ^ q := by rw [pow_succ] at hk; linarith
  have hkA : 1024 * ((2 * a + 1) * k) ≤ 40 * ((2 * a + 1) * a) := by
    calc 1024 * ((2 * a + 1) * k) ≤ 1024 * ((2 * a + 1) * (40 * 4 ^ q)) := by gcongr
      _ = 40 * ((2 * a + 1) * (1024 * 4 ^ q)) := by ring
      _ ≤ 40 * ((2 * a + 1) * a) := by gcongr
  have hexp : 2 * q + (2 * a + 1) * k + 13 * m + a ≤ 4 ^ n := by
    rw [h4n]
    nlinarith
  calc (q + 1) ^ 2 * 2 ^ ((2 * a + 1) * k) * 2 ^ (13 * m) * 2 ^ a
      ≤ 2 ^ (2 * q) * 2 ^ ((2 * a + 1) * k) * 2 ^ (13 * m) * 2 ^ a := by gcongr
    _ = 2 ^ (2 * q + (2 * a + 1) * k + 13 * m + a) := by rw [pow_add, pow_add, pow_add]
    _ ≤ 2 ^ (4 ^ n) := Nat.pow_le_pow_right (by norm_num) hexp

/-- **`lem:stable_E4` with the partition count.** For any rounding function `g` of size
`k ≤ 10 · 4^(q+1)` (BCS: `k = ⌈log₂(927) · 2^(2q+2)⌉ ≤ 10 · 4^(q+1)`) and `q ≤ n/2 - 5`:
`(q + 1)² · Pr_f[some (f_A, f_B, λ) agrees with f on ≥ 3/4 of the pairs] ≤ 2^(-2^n)`. -/
theorem lem_stable_E4_partitions {n q k : ℕ} (hq : 2 * q + 10 ≤ n) (hk : k ≤ 10 * 4 ^ (q + 1))
    (g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool) :
    ((q + 1) ^ 2 : ℝ) * uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool),
          3 * 4 ^ n ≤ 4 * agreeCount g fA fB lam f) ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  have h4 : 4 ^ n = 4 * 4 ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hmono := uniformFunctionProb_mono (X := Bits n) (Y := Bits n)
    (E := fun f => ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool),
      3 * 4 ^ n ≤ 4 * agreeCount g fA fB lam f)
    (E' := fun f => ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool),
      4 ^ n ≤ agreeCount g fA fB lam f + 4 ^ (n - 1))
    fun f ⟨fA, fB, lam, h⟩ => ⟨fA, fB, lam, by omega⟩
  have hcount := lem_stable_E4_count (n := n) g (4 ^ (n - 1))
  have hV := hammingBallVolume_quarter_le (n := n) (by omega)
  have harith : ((q + 1) ^ 2 * 2 ^ ((2 * 2 ^ n + 1) * k) * 2 ^ (13 * 4 ^ (n - 2)) *
      2 ^ (2 ^ n) : ℕ) ≤ (2 ^ (4 ^ n) : ℕ) := stableE4_arith hq hk
  have harith' : ((q + 1) ^ 2 : ℝ) * 2 ^ ((2 * 2 ^ n + 1) * k) * 2 ^ (13 * 4 ^ (n - 2)) *
      2 ^ (2 ^ n) ≤ 2 ^ (4 ^ n) := by exact_mod_cast harith
  have hpos : (0 : ℝ) < 2 ^ (4 ^ n) := by positivity
  have hpos' : (0 : ℝ) < 2 ^ (2 ^ n) := by positivity
  calc ((q + 1) ^ 2 : ℝ) * uniformFunctionProb _
      ≤ ((q + 1) ^ 2 : ℝ) * ((2 : ℝ) ^ ((2 * 2 ^ n + 1) * k) *
          hammingBallVolume (4 ^ n) (4 ^ (n - 1)) / 2 ^ (4 ^ n)) := by
        gcongr
        exact hmono.trans hcount
    _ ≤ ((q + 1) ^ 2 : ℝ) * ((2 : ℝ) ^ ((2 * 2 ^ n + 1) * k) *
          2 ^ (13 * 4 ^ (n - 2)) / 2 ^ (4 ^ n)) := by gcongr
    _ ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
        rw [← mul_div_assoc, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hpos']
        linarith

/-- **`lem:stable_E4`.** Let `n ≥ 10` (implied), `q ≤ n/2 - 5` and fix a rounding function `g` of
size `k ≤ 10 · 4^(q+1)` (the source's `k = log₂(927) · 2^(2q+2)`, rounded up). Then a uniformly
random `f` has, with probability at least `1 - 2^(-2^n)`, the property that for every
`(f_A, f_B, λ)` the equality `g(f_A x, f_B y, λ) = f(x, y)` holds on less than `3/4` of the
pairs: the exceptional probability is `≤ 2^(-2^n)`. -/
theorem lem_stable_E4 {n q k : ℕ} (hq : 2 * q + 10 ≤ n) (hk : k ≤ 10 * 4 ^ (q + 1))
    (g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool),
          3 * 4 ^ n ≤ 4 * agreeCount g fA fB lam f) ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  have h := lem_stable_E4_partitions hq hk g
  have h1 : (1 : ℝ) ≤ (q + 1) ^ 2 := by
    have : (1 : ℝ) ≤ q + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    nlinarith
  have h0 := uniformFunctionProb_nonneg (X := Bits n) (Y := Bits n)
    (fun f : Bits n → Bits n → Bool => ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool),
      3 * 4 ^ n ≤ 4 * agreeCount g fA fB lam f)
  nlinarith

/-! ### Classical roundings (`def:classical-rounding`, `lem:classical_compression`) -/

/-- **`def:classical-rounding`** (for the success functional `v`, message partition `p` and
`n`-bit inputs): `g : {0,1}^k × {0,1}^k × {0,1}^k → {0,1}` is an `(ε, q)`-classical rounding of
size `k` if for every `f`, every `q`-qubit strategy `S` and every set of input pairs on which `S`
is caught with probability at most `ε²` (success `≥ 1 - ε²`), some `f_A, f_B : {0,1}^n → {0,1}^k`
and `λ ∈ {0,1}^k` make `g(f_A x, f_B y, λ) = f(x, y)` on at least as many pairs. -/
def IsClassicalRounding (n q : ℕ) (p : BoundedWorkspacePartition q)
    (v : QubitStrategy n q p → (Bits n → Bits n → Bool) → Bits n → Bits n → ℝ) (ε : ℝ) (k : ℕ)
    (g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool) : Prop :=
  ∀ (f : Bits n → Bits n → Bool) (S : QubitStrategy n q p) (A : Finset (Bits n × Bits n)),
    (∀ xy ∈ A, 1 - ε ^ 2 ≤ v S f xy.1 xy.2) →
    ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool), A.card ≤ agreeCount g fA fB lam f

/-- A classical rounding in the `(ε, l)`-perfect form of the source. -/
theorem IsClassicalRounding.exists_of_isPerfectRoute {n q : ℕ} {p : BoundedWorkspacePartition q}
    {ε : ℝ} {k : ℕ} {g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool}
    (hg : IsClassicalRounding n q p (fun S f => S.routeSuccess f) ε k g)
    {f : Bits n → Bits n → Bool} {S : QubitStrategy n q p} {l : ℕ}
    (h : IsPerfectRoute S f ε l) :
    ∃ (fA fB : Bits n → Fin k → Bool) (lam : Fin k → Bool), l ≤ agreeCount g fA fB lam f := by
  obtain ⟨A, hA, hgood⟩ := h
  obtain ⟨fA, fB, lam, h⟩ := hg f S A hgood
  exact ⟨fA, fB, lam, hA ▸ h⟩

/-- **Classical rounding from a two-target game bound.** For the strategies with partition `p`, a
two-target game `s` with bound `b` on the pre-decoding register dominating the success `v`, a net
radius `δ > 0` with `ε² + 3δ < 1 - b`, and `k` with `(1 + 2/δ)^(4^(q+1)) ≤ 2^k`, there is an
`(ε, q)`-classical rounding of size `k`. The rounding is the target of larger optimized score of
the net centre's pre-decoding state (`NLQC.Core.BoundedWorkspace.exists_workspaceRounding`). -/
theorem exists_isClassicalRounding {n q : ℕ} (p : BoundedWorkspacePartition q) {D : Type}
    {s : Bool → D → Matrix (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2)
      (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.2 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.1 : ℕ)))) × Fin 2) ℂ → ℝ} {b : ℝ}
    (hs : DecoderScore.IsTwoTargetGameBound s b)
    (v : QubitStrategy n q p → (Bits n → Bits n → Bool) → Bits n → Bits n → ℝ)
    (hv : ∀ S f x y, v S f x y ≤ DecoderScore.optScore (s (f x y))
      (Matrix.vecMulVec (workspaceNetVec (S.encA x) (S.encB y) S.state)
        (star (workspaceNetVec (S.encA x) (S.encB y) S.state))))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ^ 2 + 3 * δ < 1 - b) {k : ℕ}
    (hk : (1 + 2 / δ) ^ (4 ^ (q + 1)) ≤ (2 : ℝ) ^ k) :
    ∃ g, IsClassicalRounding n q p v ε k g := by
  classical
  obtain ⟨FS, FA, FB, hS, hA, hB, hround⟩ := exists_workspaceRounding hs hδ
  have hr : (1 : ℝ) ≤ 1 + 2 / δ := by
    have : 0 < 2 / δ := by positivity
    linarith
  have hcardS : Fintype.card (((Fin (2 ^ (q - p.1)) × Fin (2 ^ (p.1 : ℕ))) ×
      (Fin (2 ^ (q - p.2)) × Fin (2 ^ (p.2 : ℕ)))) × Fin 2) = 2 ^ (2 * q + 1) :=
    defi_strategy_card q p
  have h4 : 2 * 2 ^ (2 * q + 1) = 4 ^ (q + 1) := by
    rw [← pow_succ', show 4 ^ (q + 1) = (2 ^ 2) ^ (q + 1) by norm_num, ← pow_mul]
    ring_nf
  have hdA : 2 * (2 ^ q * 2 ^ q) ≤ 4 ^ (q + 1) := by
    have h22 : 2 ^ q * 2 ^ q = 4 ^ q := by rw [← mul_pow]; norm_num
    rw [h22, pow_succ]
    omega
  have hle : ∀ m : ℕ, m ≤ 4 ^ (q + 1) → (1 + 2 / δ) ^ m ≤ (2 : ℝ) ^ k := fun m hm =>
    (pow_le_pow_right₀ hr hm).trans hk
  have hcS : FS.card ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h := hS.trans (hle _ (by rw [hcardS, h4]))
    exact_mod_cast h
  have hcA : FA.card ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h := hA.trans (hle _ (by rw [card_boundedWorkspaceA_atBudget, sq]; exact hdA))
    exact_mod_cast h
  have hcB : FB.card ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h := hB.trans (hle _ (by rw [card_boundedWorkspaceB_atBudget, sq]; exact hdA))
    exact_mod_cast h
  obtain ⟨eS⟩ := Function.Embedding.nonempty_of_card_le (α := FS) (β := Fin k → Bool)
    (by rw [Fintype.card_coe]; exact hcS)
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (α := FA) (β := Fin k → Bool)
    (by rw [Fintype.card_coe]; exact hcA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (α := FB) (β := Fin k → Bool)
    (by rw [Fintype.card_coe]; exact hcB)
  let e : FA × FB × FS → (Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool) :=
    fun t => (eA t.1, eB t.2.1, eS t.2.2)
  have he : Function.Injective e := by
    intro t t' h
    simp only [e, Prod.mk.injEq] at h
    exact Prod.ext (eA.injective h.1) (Prod.ext (eB.injective h.2.1) (eS.injective h.2.2))
  let g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool := fun a b' c =>
    Function.extend e (fun t => workspaceRound s t.1.1 t.2.1.1 t.2.2.1) (fun _ => true) (a, b', c)
  refine ⟨g, fun f S A hA => ?_⟩
  obtain ⟨ψ, hψ, fA, hfA, fB, hfB, h⟩ := hround S
  refine ⟨fun x => eA ⟨fA x, hfA x⟩, fun y => eB ⟨fB y, hfB y⟩, eS ⟨ψ, hψ⟩,
    Finset.card_le_card fun xy hxy => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hg : g (eA ⟨fA xy.1, hfA xy.1⟩) (eB ⟨fB xy.2, hfB xy.2⟩) (eS ⟨ψ, hψ⟩) =
      workspaceRound s (fA xy.1) (fB xy.2) ψ :=
    he.extend_apply _ _ (⟨fA xy.1, hfA xy.1⟩, ⟨fB xy.2, hfB xy.2⟩, ⟨ψ, hψ⟩)
  rw [hg]
  exact (h xy.1 xy.2 (f xy.1 xy.2)).1 (ε ^ 2) hε ((hA xy hxy).trans (hv S f xy.1 xy.2))

/-- `1 + 2/δ ≤ 927` for the source's net radius `δ = 0.00216`. -/
theorem one_add_two_div_bcsDelta_le : 1 + 2 / (216 / 100000 : ℝ) ≤ 927 := by norm_num

/-- **The source's rounding size**: `927^(4^(q+1)) ≤ 2^k` for `k = ⌈log₂(927) · 2^(2q+2)⌉`, and this
`k` is at most `10 · 4^(q+1)` (the printed size `log₂(927) · 2^(2q+2)` is not an integer). -/
theorem bcs_rounding_size (q : ℕ) :
    (927 : ℝ) ^ (4 ^ (q + 1)) ≤ 2 ^ ⌈(4 ^ (q + 1) : ℝ) * Real.logb 2 927⌉₊ ∧
      ⌈(4 ^ (q + 1) : ℝ) * Real.logb 2 927⌉₊ ≤ 10 * 4 ^ (q + 1) := by
  have hlog : Real.logb 2 927 ≤ 10 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  constructor
  · have h927 : (927 : ℝ) = 2 ^ Real.logb 2 927 := (Real.rpow_logb (by norm_num) (by norm_num)
      (by norm_num)).symm
    calc (927 : ℝ) ^ (4 ^ (q + 1)) = (2 : ℝ) ^ ((4 ^ (q + 1) : ℝ) * Real.logb 2 927) := by
          conv_lhs => rw [h927]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
          push_cast
          ring_nf
      _ ≤ (2 : ℝ) ^ (⌈(4 ^ (q + 1) : ℝ) * Real.logb 2 927⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  · refine Nat.ceil_le.mpr ?_
    push_cast
    nlinarith [(by positivity : (0 : ℝ) < 4 ^ (q + 1))]

/-- The size `10 · 4^(q+1)` used below: `927^(4^(q+1)) ≤ 2^(10 · 4^(q+1))` (`927 ≤ 2^10`). -/
theorem nine_hundred_twenty_seven_pow_le (q : ℕ) :
    (927 : ℝ) ^ (4 ^ (q + 1)) ≤ 2 ^ (10 * 4 ^ (q + 1)) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- **`lem:classical_compression`, routing.** For `0 ≤ ε ≤ 0.41`, the source's net radius
`δ = 0.00216` and any `k` with `927^(2^(2q+2)) ≤ 2^k` (e.g. `k = ⌈log₂(927) 2^(2q+2)⌉`), there is
an `(ε, q)`-classical rounding of size `k` for the entangled routing protocol `PV_route^f`.
Different proof: the separation `ε² + 3δ < 1/4` comes from the sharp cloning value `3/4`, not from
`prop:states-must-have-low-fidelity`. -/
theorem lem_classical_compression_route {n q : ℕ} (p : BoundedWorkspacePartition q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 41 / 100) {k : ℕ} (hk : (927 : ℝ) ^ (4 ^ (q + 1)) ≤ 2 ^ k) :
    ∃ g, IsClassicalRounding n q p (fun S f => S.routeSuccess f) ε k g := by
  refine exists_isClassicalRounding (n := n) p CloningGame.isTwoTargetGameBound_successTest_qubit
    (fun S f => S.routeSuccess f) (fun S f x y => S.routeSuccess_le_optSuccess f x y)
    (δ := 216 / 100000) (by norm_num) (by nlinarith) ?_
  exact (pow_le_pow_left₀ (by norm_num) one_add_two_div_bcsDelta_le _).trans hk

/-- **`lem:classical_compression`, measuring protocol.** For `0 ≤ ε ≤ 0.3`, `δ = 0.00216` and
`927^(2^(2q+2)) ≤ 2^k`, there is an `(ε, q)`-classical rounding of size `k` for `PV_BB84^f`.
Different proof: the separation `ε² + 3δ < 1 - β` comes from the sharp monogamy value
`β = (1 + 1/√2)/2`, not from the CIT relation and Alicki–Fannes–Winter
(`lem:states-must-have-low-fidelity-BB84`, `prop:entropycont`). -/
theorem lem_classical_compression_bb84 {n q : ℕ} (p : BoundedWorkspacePartition q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 3 / 10) {k : ℕ} (hk : (927 : ℝ) ^ (4 ^ (q + 1)) ≤ 2 ^ k) :
    ∃ g, IsClassicalRounding n q p (fun S f => S.bb84Success f) ε k g := by
  have hb := beta_le_853555
  refine exists_isClassicalRounding (n := n) p BB84Game.isTwoTargetGameBound_channelTest
    (fun S f => S.bb84Success f)
    (fun S f x y => S.bb84Success_le_optScore_workspaceNetVec f x y)
    (δ := 216 / 100000) (by norm_num) (by nlinarith) ?_
  exact (pow_le_pow_left₀ (by norm_num) one_add_two_div_bcsDelta_le _).trans hk

/-! ### No `(ε, 3/4 · 2^(2n))`-perfect strategies (`prop:after-embezzlement`,
`prop:no-perfect-strategies`) -/

/-- **From classical roundings to random functions.** If for every message partition there is an
`(ε, q)`-classical rounding of size `10 · 4^(q+1)` for the success `v`, then for `q ≤ n/2 - 5`,
except with probability `≤ 2^(-2^n)` over `f`, no `q`-qubit strategy (any partition) succeeds with
probability `≥ 1 - ε²` on `3/4` of the input pairs. The union over the `(q+1)²` partitions, which
the source does not mention, is absorbed by `lem_stable_E4_partitions`. -/
theorem uniformFunctionProb_exists_perfect_le_of_rounding {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    {ε : ℝ}
    (v : ∀ p : BoundedWorkspacePartition q,
      QubitStrategy n q p → (Bits n → Bits n → Bool) → Bits n → Bits n → ℝ)
    (hg : ∀ p, ∃ g, IsClassicalRounding n q p (v p) ε (10 * 4 ^ (q + 1)) g) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        ∃ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (A : Finset (Bits n × Bits n)),
          3 * 4 ^ n ≤ 4 * A.card ∧ ∀ xy ∈ A, 1 - ε ^ 2 ≤ v p S f xy.1 xy.2) ≤
      ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  choose g hg using hg
  have hsub := uniformFunctionProb_mono (X := Bits n) (Y := Bits n)
    (E := fun f => ∃ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p)
      (A : Finset (Bits n × Bits n)),
        3 * 4 ^ n ≤ 4 * A.card ∧ ∀ xy ∈ A, 1 - ε ^ 2 ≤ v p S f xy.1 xy.2)
    (E' := fun f => ∃ p : BoundedWorkspacePartition q,
      ∃ (fA fB : Bits n → Fin (10 * 4 ^ (q + 1)) → Bool) (lam : Fin (10 * 4 ^ (q + 1)) → Bool),
        3 * 4 ^ n ≤ 4 * agreeCount (g p) fA fB lam f)
    fun f ⟨p, S, A, hA, hgood⟩ => by
      obtain ⟨fA, fB, lam, h⟩ := hg p f S A hgood
      exact ⟨p, fA, fB, lam, by omega⟩
  refine hsub.trans ((uniformFunctionProb_exists_le _).trans ?_)
  have hq1 : (0 : ℝ) < (q + 1) ^ 2 := by positivity
  have hp : ∀ p, uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
      ∃ (fA fB : Bits n → Fin (10 * 4 ^ (q + 1)) → Bool) (lam : Fin (10 * 4 ^ (q + 1)) → Bool),
        3 * 4 ^ n ≤ 4 * agreeCount (g p) fA fB lam f) ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ / (q + 1) ^ 2 :=
    fun p => by
      rw [le_div_iff₀ hq1, mul_comm]
      exact lem_stable_E4_partitions hq le_rfl (g p)
  refine (Finset.sum_le_sum fun p _ => hp p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_boundedWorkspacePartition, nsmul_eq_mul,
    boundedWorkspacePartitionCount]
  push_cast
  field_simp

/-- **`prop:after-embezzlement`.** Let `0 ≤ ε ≤ 0.41` and `q ≤ n/2 - 5` (so `n ≥ 10`). A uniformly
random `f` has, with probability at least `1 - 2^(-2^n)`, the property that no
`(ε, 3/4 · 2^(2n))`-perfect `q`-qubit strategy for `PV_route^f` exists (any message
partition). -/
theorem prop_after_embezzlement {n q : ℕ} (hq : 2 * q + 10 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 41 / 100) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        ∃ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
          3 * 4 ^ n ≤ 4 * l ∧ IsPerfectRoute S f ε l) ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  refine (uniformFunctionProb_mono fun f ⟨p, S, l, hl, A, hA, hgood⟩ =>
    ⟨p, S, A, hA ▸ hl, hgood⟩).trans
    (uniformFunctionProb_exists_perfect_le_of_rounding hq (fun _ S f => S.routeSuccess f)
      fun p => lem_classical_compression_route p hε0 hε (nine_hundred_twenty_seven_pow_le q))

/-- **`prop:no-perfect-strategies`.** Let `0 ≤ ε ≤ 0.3` and `q ≤ n/2 - 5`. A uniformly random `f`
has, with probability at least `1 - 2^(-2^n)`, the property that no
`(ε, 3/4 · 2^(2n))`-perfect `q`-qubit strategy for `PV_BB84^f` exists (any partition). -/
theorem prop_no_perfect_strategies {n q : ℕ} (hq : 2 * q + 10 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 3 / 10) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool =>
        ∃ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
          3 * 4 ^ n ≤ 4 * l ∧ IsPerfectBB84 S f ε l) ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  refine (uniformFunctionProb_mono fun f ⟨p, S, l, hl, A, hA, hgood⟩ =>
    ⟨p, S, A, hA ▸ hl, hgood⟩).trans
    (uniformFunctionProb_exists_perfect_le_of_rounding hq (fun _ S f => S.bb84Success f)
      fun p => lem_classical_compression_bb84 p hε0 hε (nine_hundred_twenty_seven_pow_le q))

/-! ### From perfect strategies to caught probabilities (`thm:main-result`,
`thm:second-main-result`) -/

/-- **An average above `1 - e/4` forces `3/4` good pairs**: if `v ≤ 1` and the average of `v` over
the input pairs exceeds `1 - e/4` (`e ≥ 0`), then `v ≥ 1 - e` on at least `3/4` of the pairs. -/
theorem three_mul_le_four_mul_card_good {X Y : Type} [Fintype X] [Fintype Y] {v : X → Y → ℝ}
    {e : ℝ} (he : 0 ≤ e) (hv1 : ∀ x y, v x y ≤ 1) (havg : 1 - e / 4 < inputAverage v) :
    3 * (Fintype.card X * Fintype.card Y) ≤ 4 * #{xy : X × Y | 1 - e ≤ v xy.1 xy.2} := by
  classical
  by_contra hlt
  push Not at hlt
  set G := #{xy : X × Y | 1 - e ≤ v xy.1 xy.2}
  have hle := inputAverage_le_of_disagree (T := fun xy => decide (1 - e ≤ v xy.1 xy.2))
    (f := fun _ _ => true) (c := 1 - e) hv1 fun x y h => by
      simp only [ne_eq, decide_eq_true_eq] at h
      linarith
  have hcard : #{i : X × Y | decide (1 - e ≤ v i.1 i.2) ≠ true} + G =
      Fintype.card X * Fintype.card Y := by
    rw [← Fintype.card_prod, ← Finset.card_univ, add_comm]
    simp only [ne_eq, decide_eq_true_eq, G]
    exact Finset.card_filter_add_card_filter_not _
  have hN : (0 : ℝ) < Fintype.card X * Fintype.card Y := by
    have : 0 < Fintype.card X * Fintype.card Y := by omega
    exact_mod_cast this
  have hB : ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) / 4 ≤
      (#{i : X × Y | decide (1 - e ≤ v i.1 i.2) ≠ true} : ℝ) := by
    have : Fintype.card X * Fintype.card Y ≤ 4 * #{i : X × Y | decide (1 - e ≤ v i.1 i.2) ≠ true} :=
      by omega
    have h' : ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        4 * (#{i : X × Y | decide (1 - e ≤ v i.1 i.2) ≠ true} : ℝ) := by exact_mod_cast this
    linarith
  push_cast at hB
  have hfrac : 1 / 4 ≤ (#{i : X × Y | decide (1 - e ≤ v i.1 i.2) ≠ true} : ℝ) /
      (Fintype.card X * Fintype.card Y) := by
    rw [le_div_iff₀ hN]
    linarith
  have : (1 / 4) * e ≤ (#{i : X × Y | decide (1 - e ≤ v i.1 i.2) ≠ true} : ℝ) /
      (Fintype.card X * Fintype.card Y) * (1 - (1 - e)) := by
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right hfrac he
  linarith

theorem inputAverage_le_one {X Y : Type} [Fintype X] [Fintype Y] {v : X → Y → ℝ}
    (hv1 : ∀ x y, v x y ≤ 1) : inputAverage v ≤ 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [inputAverage]
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [inputAverage]
  have hN : (0 : ℝ) < Fintype.card X * Fintype.card Y := by positivity
  rw [inputAverage, inv_mul_le_iff₀ hN]
  calc ∑ x, ∑ y, v x y ≤ ∑ x : X, ∑ y : Y, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hv1 x y
    _ = _ := by simp

/-- Every routing success is at most `1`. -/
theorem routeSuccess_le_one {n q : ℕ} {p : BoundedWorkspacePartition q} (S : QubitStrategy n q p)
    (f : Bits n → Bits n → Bool) (x y : Bits n) : S.routeSuccess f x y ≤ 1 :=
  (S.routeSuccess_le_optSuccess f x y).trans (CloningGame.optSuccess_mem_Icc
    (vecMulVec_star_self_posSemidef _) (trace_vecMulVec_star_self_of_isUnitVector
      (isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y) S.state_unit)) _).2

/-- Every BB84 success is at most `1`. -/
theorem bb84Success_le_one {n q : ℕ} {p : BoundedWorkspacePartition q} (S : QubitStrategy n q p)
    (f : Bits n → Bits n → Bool) (x y : Bits n) : S.bb84Success f x y ≤ 1 :=
  (S.bb84Success_le_optScore_workspaceNetVec f x y).trans
    (BB84Game.isTwoTargetGameBound_channelTest.optScore_mem_Icc
      (vecMulVec_star_self_posSemidef _) (trace_vecMulVec_star_self_of_isUnitVector
        (isUnitVector_workspaceNetVec (S.encA_unitary x) (S.encB_unitary y) S.state_unit)) _).2

/-- **`thm:main-result`, per function, through the rounding.** If `q ≤ n/2 - 5`, then except with
probability `≤ 2^(-2^n)` over `f`, every `q`-qubit strategy (any partition) has average routing
success `≤ 1 - 0.41²/4 = 0.957975`. -/
theorem main_result_route_rounding {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RouteBeats q f (1 - 1681 / 40000)) ≤
      ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  classical
  refine (uniformFunctionProb_mono fun f ⟨p, S, hS⟩ => ⟨p, S,
    #{xy : Bits n × Bits n | 1 - (41 / 100 : ℝ) ^ 2 ≤ S.routeSuccess f xy.1 xy.2}, ?_⟩).trans
    (prop_after_embezzlement hq (ε := 41 / 100) (by norm_num) le_rfl)
  refine ⟨?_, _, rfl, fun xy hxy => (Finset.mem_filter.mp hxy).2⟩
  have h := three_mul_le_four_mul_card_good (v := S.routeSuccess f) (e := (41 / 100 : ℝ) ^ 2)
    (by positivity) (routeSuccess_le_one S f) (by
      have : (1 : ℝ) - (41 / 100) ^ 2 / 4 = 1 - 1681 / 40000 := by norm_num
      rw [this]
      exact hS)
  rwa [card_bits_eq_two_pow, ← mul_pow, show (2 : ℕ) * 2 = 4 by norm_num] at h

/-- **`thm:second-main-result` (one round), per function, through the rounding.** If
`q ≤ n/2 - 5`, then except with probability `≤ 2^(-2^n)` over `f`, every `q`-qubit strategy has
average BB84 success `≤ 1 - 0.3²/4 = 0.9775`. -/
theorem second_main_result_bb84_rounding {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (1 - 9 / 400)) ≤
      ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  classical
  refine (uniformFunctionProb_mono fun f ⟨p, S, hS⟩ => ⟨p, S,
    #{xy : Bits n × Bits n | 1 - (3 / 10 : ℝ) ^ 2 ≤ S.bb84Success f xy.1 xy.2}, ?_⟩).trans
    (prop_no_perfect_strategies hq (ε := 3 / 10) (by norm_num) le_rfl)
  refine ⟨?_, _, rfl, fun xy hxy => (Finset.mem_filter.mp hxy).2⟩
  have h := three_mul_le_four_mul_card_good (v := S.bb84Success f) (e := (3 / 10 : ℝ) ^ 2)
    (by positivity) (bb84Success_le_one S f) (by
      have : (1 : ℝ) - (3 / 10) ^ 2 / 4 = 1 - 9 / 400 := by norm_num
      rw [this]
      exact hS)
  rwa [card_bits_eq_two_pow, ← mul_pow, show (2 : ℕ) * 2 = 4 by norm_num] at h

/-! ### The printed theorems, averaged over `f` (`thm:main-result`, `thm:second-main-result`,
`cor:M2-repetitions` for one round) -/

/-- **Averaging over a random function**: if an event has probability `≤ η`, values are `≤ 1`, and
`≤ s₀ ≤ 1` outside the event, their average over all `f` is `≤ s₀ + η (1 - s₀)`. -/
theorem fAverage_le {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {E : (X → Y → Bool) → Prop} {val : (X → Y → Bool) → ℝ} {s₀ η : ℝ} (hs₀ : s₀ ≤ 1)
    (hE : uniformFunctionProb E ≤ η) (h1 : ∀ f, val f ≤ 1) (hgood : ∀ f, ¬ E f → val f ≤ s₀) :
    (Fintype.card (X → Y → Bool) : ℝ)⁻¹ * ∑ f, val f ≤ s₀ + η * (1 - s₀) := by
  classical
  have hM : (0 : ℝ) < Fintype.card (X → Y → Bool) := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ f, val f ≤ s₀ + (if E f then 1 - s₀ else 0) := fun f => by
    by_cases h : E f
    · simp only [h, ↓reduceIte]
      linarith [h1 f]
    · simp only [h, ↓reduceIte, add_zero]
      exact hgood f h
  have hsum : ∑ f, val f ≤ ∑ f : X → Y → Bool, (s₀ + if E f then 1 - s₀ else 0) :=
    Finset.sum_le_sum fun f _ => hpt f
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hprob : ((Finset.univ.filter E).card : ℝ) / Fintype.card (X → Y → Bool) ≤ η := by
    unfold uniformFunctionProb at hE
    convert hE
  rw [inv_mul_le_iff₀ hM]
  have hη : ((Finset.univ.filter E).card : ℝ) ≤ η * Fintype.card (X → Y → Bool) := by
    rwa [div_le_iff₀ hM] at hprob
  have h1s : 0 ≤ 1 - s₀ := by linarith
  nlinarith

/-- `2^(-2^n)` is tiny for `n ≥ 10`. -/
theorem two_pow_two_pow_inv_le {n : ℕ} (hn : 10 ≤ n) : ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ 1 / 1000 := by
  have h : (1000 : ℝ) ≤ 2 ^ (2 ^ n) := by
    have h10 : 10 ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le.trans' hn
    calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) h10
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  linarith

/-- **`thm:main-result`** (as printed: `f` uniformly random, then the attackers' strategy chosen
after `f`). If `q ≤ n/2 - 5`, then for every choice `σ(f)` of a `q`-qubit strategy (any partition)
for each `f`, the average over `f` of the average routing success is at most `1 - 4 · 10⁻²`: the
attackers are caught during `PV_route^f` with probability at least `4 · 10⁻²`. -/
theorem thm_main_result {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    (σ : (Bits n → Bits n → Bool) → Σ p : BoundedWorkspacePartition q, QubitStrategy n q p) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ * ∑ f, (σ f).2.avgRouteSuccess f ≤
      1 - 4 / 100 := by
  have h := fAverage_le (val := fun f => (σ f).2.avgRouteSuccess f) (s₀ := 1 - 1681 / 40000)
    (by norm_num) (main_result_route_rounding hq)
    (fun f => inputAverage_le_one (routeSuccess_le_one (σ f).2 f))
    (fun f hf => by
      by_contra hlt
      exact hf ⟨(σ f).1, (σ f).2, lt_of_not_ge hlt⟩)
  have hs := two_pow_two_pow_inv_le (n := n) (by omega)
  refine h.trans ?_
  nlinarith

/-- **`thm:second-main-result`, one round** (as printed, averaged over `f`): if `q ≤ n/2 - 5`,
the attackers are caught during `PV_BB84^f` with probability at least `2 · 10⁻²`. -/
theorem thm_second_main_result_one_round {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    (σ : (Bits n → Bits n → Bool) → Σ p : BoundedWorkspacePartition q, QubitStrategy n q p) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ * ∑ f, (σ f).2.avgBB84Success f ≤
      1 - 2 / 100 := by
  have h := fAverage_le (val := fun f => (σ f).2.avgBB84Success f) (s₀ := 1 - 9 / 400)
    (by norm_num) (second_main_result_bb84_rounding hq)
    (fun f => inputAverage_le_one (bb84Success_le_one (σ f).2 f))
    (fun f hf => by
      by_contra hlt
      exact hf ⟨(σ f).1, (σ f).2, lt_of_not_ge hlt⟩)
  have hs := two_pow_two_pow_inv_le (n := n) (by omega)
  refine h.trans ?_
  nlinarith

/-- **`cor:M2-repetitions`, one round** (as printed, averaged over `f`): for the
prepare-and-measure routing protocol `\widetilde{PV}_route^f`, attackers with `q ≤ n/2 - 5` qubits
are caught with probability at least `2 · 10⁻²`; by `prop:protocols-equivalent`
(`avgRoutePMSuccess_le`: success `≤ (1 + Bell-test success)/2`) and `thm_main_result`. -/
theorem cor_M2_repetitions_one_round {n q : ℕ} (hq : 2 * q + 10 ≤ n)
    (σ : (Bits n → Bits n → Bool) → Σ p : BoundedWorkspacePartition q, QubitStrategy n q p) :
    (Fintype.card (Bits n → Bits n → Bool) : ℝ)⁻¹ * ∑ f, (σ f).2.avgRoutePMSuccess f ≤
      1 - 2 / 100 := by
  have hM : (0 : ℝ) < Fintype.card (Bits n → Bits n → Bool) := by
    exact_mod_cast Fintype.card_pos
  have hsum : ∑ f, (σ f).2.avgRoutePMSuccess f ≤
      ∑ f, (1 + (σ f).2.avgRouteSuccess f) / 2 :=
    Finset.sum_le_sum fun f _ => (σ f).2.avgRoutePMSuccess_le f
  have hmain := thm_main_result hq σ
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  rw [inv_mul_le_iff₀ hM] at hmain ⊢
  linarith

/-! ### The introduction's statements: one good function exists (`thm:intro`, `thm:intro-2`) -/

/-- An event of probability `< 1` misses some function. -/
theorem exists_not_of_uniformFunctionProb_lt_one {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {E : (X → Y → Bool) → Prop} (h : uniformFunctionProb E < 1) :
    ∃ f, ¬ E f := by
  by_contra hall
  push Not at hall
  rw [uniformFunctionProb_eq_one hall] at h
  exact lt_irrefl _ h

/-- **`thm:intro`** (prepare-and-measure routing `\widetilde{PV}_route^f`): for `n ≥ 10` and
`q ≤ n/2 - 5`, attackers controlling `q` qubits each are caught with probability at least
`2 · 10⁻²` for every `f` outside a set of probability `≤ 2^(-2^n)`; in particular such an `f`
exists. -/
theorem thm_intro {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => RoutePMBeats q f (1 - 2 / 100)) ≤
        ((2 : ℝ) ^ (2 ^ n))⁻¹ ∧
      ∃ f : Bits n → Bits n → Bool, ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p),
        S.avgRoutePMSuccess f ≤ 1 - 2 / 100 := by
  have h : uniformFunctionProb (fun f : Bits n → Bits n → Bool => RoutePMBeats q f (1 - 2 / 100))
      ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ :=
    (uniformFunctionProb_mono fun f hf => by
      obtain ⟨p, S, hS⟩ := routeBeats_of_routePMBeats hf
      exact ⟨p, S, by linarith⟩).trans (main_result_route_rounding hq)
  refine ⟨h, ?_⟩
  obtain ⟨f, hf⟩ := exists_not_of_uniformFunctionProb_lt_one
    (h.trans_lt ((two_pow_two_pow_inv_le (n := n) (by omega)).trans_lt (by norm_num)))
  exact ⟨f, fun p S => le_of_not_gt fun hlt => hf ⟨p, S, hlt⟩⟩

/-- **`thm:intro-2`** (measuring protocol `PV_BB84^f`): for `q ≤ n/2 - 5`, attackers are caught
with probability at least `2 · 10⁻²` for every `f` outside a set of probability `≤ 2^(-2^n)`; such
an `f` exists. -/
theorem thm_intro_2 {n q : ℕ} (hq : 2 * q + 10 ≤ n) :
    uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (1 - 2 / 100)) ≤
        ((2 : ℝ) ^ (2 ^ n))⁻¹ ∧
      ∃ f : Bits n → Bits n → Bool, ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p),
        S.avgBB84Success f ≤ 1 - 2 / 100 := by
  have h : uniformFunctionProb (fun f : Bits n → Bits n → Bool => BB84Beats q f (1 - 2 / 100))
      ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ :=
    (uniformFunctionProb_mono fun f ⟨p, S, hS⟩ => ⟨p, S, by linarith⟩).trans
      (second_main_result_bb84_rounding hq)
  refine ⟨h, ?_⟩
  obtain ⟨f, hf⟩ := exists_not_of_uniformFunctionProb_lt_one
    (h.trans_lt ((two_pow_two_pow_inv_le (n := n) (by omega)).trans_lt (by norm_num)))
  exact ⟨f, fun p S => le_of_not_gt fun hlt => hf ⟨p, S, hlt⟩⟩

/-! ### Explicit functions through SMP complexity (`prop:CC-lower-bounds`, `thm:comm-complex`) -/

/-- **A classical rounding is an SMP protocol**: Alice sends `f_A(x)`, Bob `f_B(y)`, and the
referee outputs `g(f_A x, f_B y, λ)`; agreement on `3/4` of the pairs is error `≤ 1/4`. -/
theorem hasUniformSMPProtocol_of_agree {n k : ℕ}
    {g : (Fin k → Bool) → (Fin k → Bool) → (Fin k → Bool) → Bool} {fA fB : Bits n → Fin k → Bool}
    {lam : Fin k → Bool} {f : Bits n → Bits n → Bool} (h : 3 * 4 ^ n ≤ 4 * agreeCount g fA fB lam f) :
    HasUniformSMPProtocol f k (1 / 4) := by
  classical
  refine ⟨⟨k, k, fA, fB, fun a b => g a b lam⟩, le_rfl, le_rfl, ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Bits n × Bits n)))
    (fun xy => g (fA xy.1) (fB xy.2) lam = f xy.1 xy.2)
  rw [Finset.card_univ, Fintype.card_prod] at hsum
  have h4 : Fintype.card (Bits n) * Fintype.card (Bits n) = 4 ^ n := by
    rw [card_bits_eq_two_pow, ← mul_pow]
    norm_num
  have hc : 4 * #{xy : Bits n × Bits n | ¬ g (fA xy.1) (fB xy.2) lam = f xy.1 xy.2} ≤
      Fintype.card (Bits n) * Fintype.card (Bits n) := by
    unfold agreeCount at h
    omega
  have hc' : (4 : ℝ) * (#{xy : Bits n × Bits n | ¬ g (fA xy.1) (fB xy.2) lam = f xy.1 xy.2} : ℕ)
      ≤ (Fintype.card (Bits n) : ℝ) * Fintype.card (Bits n) := by exact_mod_cast hc
  change (#{xy : Bits n × Bits n | ¬ g (fA xy.1) (fB xy.2) lam = f xy.1 xy.2} : ℝ) ≤ _
  linarith

/-- **`prop:CC-lower-bounds`, sharp budget.** If `D^{∥,u}_{1/4}(f) ≥ k` and `10 · 4^(q+1) < k`
(implied by the printed `2^(2q+6) ≤ k`, `q ≤ (1/2) log₂ k - 3`; see `prop_CC_lower_bounds`),
then for `0 ≤ ε ≤ 0.41` no `(ε, 3/4 · 2^(2n))`-perfect `q`-qubit strategy for `PV_route^f`
exists, and for `0 ≤ ε ≤ 0.3` none for `PV_BB84^f` (any partition). The rounding of size
`10 · 4^(q+1) < 2^(2q+6)` would otherwise be an SMP protocol with error `≤ 1/4`. -/
theorem prop_CC_lower_bounds_of_lt {n q k : ℕ} {f : Bits n → Bits n → Bool}
    (hf : UniformSMPLowerBound f k (1 / 4)) (hk : 10 * 4 ^ (q + 1) < k) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (ε ≤ 41 / 100 → ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
      3 * 4 ^ n ≤ 4 * l → ¬ IsPerfectRoute S f ε l) ∧
    (ε ≤ 3 / 10 → ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
      3 * 4 ^ n ≤ 4 * l → ¬ IsPerfectBB84 S f ε l) := by
  constructor
  · intro hε p S l hl hperf
    obtain ⟨g, hg⟩ := lem_classical_compression_route (n := n) p hε0 hε
      (nine_hundred_twenty_seven_pow_le q)
    obtain ⟨fA, fB, lam, h⟩ := hg.exists_of_isPerfectRoute hperf
    exact hf _ hk (hasUniformSMPProtocol_of_agree (g := g) (fA := fA) (fB := fB) (lam := lam)
      (by omega))
  · intro hε p S l hl ⟨A, hA, hgood⟩
    obtain ⟨g, hg⟩ := lem_classical_compression_bb84 (n := n) p hε0 hε
      (nine_hundred_twenty_seven_pow_le q)
    obtain ⟨fA, fB, lam, h⟩ := hg f S A hgood
    exact hf _ hk (hasUniformSMPProtocol_of_agree (g := g) (fA := fA) (fB := fB) (lam := lam)
      (by omega))

/-- The rounding size `10 · 4^(q+1)` is below `2^(2q+6) = 64 · 4^q`. -/
theorem ten_mul_four_pow_succ_lt_two_pow (q : ℕ) : 10 * 4 ^ (q + 1) < 2 ^ (2 * q + 6) := by
  have h64 : 2 ^ (2 * q + 6) = 64 * 4 ^ q := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [h64, pow_succ]
  have : 0 < 4 ^ q := by positivity
  omega

/-- **`prop:CC-lower-bounds`** as printed: the budget `q ≤ (1/2) log₂ k - 3` (`2^(2q+6) ≤ k`). -/
theorem prop_CC_lower_bounds {n q k : ℕ} {f : Bits n → Bits n → Bool}
    (hf : UniformSMPLowerBound f k (1 / 4)) (hqk : 2 ^ (2 * q + 6) ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (ε ≤ 41 / 100 → ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
      3 * 4 ^ n ≤ 4 * l → ¬ IsPerfectRoute S f ε l) ∧
    (ε ≤ 3 / 10 → ∀ (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) (l : ℕ),
      3 * 4 ^ n ≤ 4 * l → ¬ IsPerfectBB84 S f ε l) :=
  prop_CC_lower_bounds_of_lt hf ((ten_mul_four_pow_succ_lt_two_pow q).trans_le hqk) hε0

/-- **`thm:comm-complex`, sharp budget.** If `D^{∥,u}_{1/4}(f) ≥ k` and `10 · 4^(q+1) < k` (implied
by the printed `q ≤ (1/2) log₂ k - 3`, `2^(2q+6) ≤ k`; see `thm_comm_complex`), then every
`q`-qubit strategy (any partition) has average prepare-and-measure routing success and average
BB84 success at most `1 - 2 · 10⁻²` (and average Bell-test success at most `1 - 0.41²/4`):
attackers are caught during `\widetilde{PV}_route^f` and `PV_BB84^f` with probability at least
`2 · 10⁻²`. This is a statement about a fixed explicit `f`; the lower bound on `D^{∥,u}_{1/4}(f)`
is its hypothesis. -/
theorem thm_comm_complex_of_lt {n q k : ℕ} {f : Bits n → Bits n → Bool}
    (hf : UniformSMPLowerBound f k (1 / 4)) (hk : 10 * 4 ^ (q + 1) < k)
    (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) :
    S.avgRouteSuccess f ≤ 1 - 1681 / 40000 ∧ S.avgRoutePMSuccess f ≤ 1 - 2 / 100 ∧
      S.avgBB84Success f ≤ 1 - 2 / 100 := by
  classical
  have hcc := prop_CC_lower_bounds_of_lt hf hk (ε := 41 / 100) (by norm_num)
  have hcc' := prop_CC_lower_bounds_of_lt hf hk (ε := 3 / 10) (by norm_num)
  have hN : Fintype.card (Bits n) * Fintype.card (Bits n) = 4 ^ n := by
    rw [card_bits_eq_two_pow, ← mul_pow]
    norm_num
  have hroute : S.avgRouteSuccess f ≤ 1 - 1681 / 40000 := by
    by_contra hlt
    have h := three_mul_le_four_mul_card_good (v := S.routeSuccess f) (e := (41 / 100 : ℝ) ^ 2)
      (by positivity) (routeSuccess_le_one S f) (by
        have : (1 : ℝ) - (41 / 100) ^ 2 / 4 = 1 - 1681 / 40000 := by norm_num
        rw [this]
        exact lt_of_not_ge hlt)
    rw [hN] at h
    exact hcc.1 (by norm_num) p S _ h ⟨_, rfl, fun xy hxy => (Finset.mem_filter.mp hxy).2⟩
  refine ⟨hroute, ?_, ?_⟩
  · have := S.avgRoutePMSuccess_le f
    linarith
  · by_contra hlt
    have h := three_mul_le_four_mul_card_good (v := S.bb84Success f) (e := (3 / 10 : ℝ) ^ 2)
      (by positivity) (bb84Success_le_one S f) (by
        have : (1 : ℝ) - (3 / 10) ^ 2 / 4 = 1 - 9 / 400 := by norm_num
        rw [this]
        have := lt_of_not_ge hlt
        simp only [BoundedWorkspaceStrategy.avgBB84Success] at this
        linarith)
    rw [hN] at h
    exact hcc'.2 (by norm_num) p S _ h ⟨_, rfl, fun xy hxy => (Finset.mem_filter.mp hxy).2⟩

/-- **`thm:comm-complex`** as printed: for `D^{∥,u}_{1/4}(f) ≥ k` and `q ≤ (1/2) log₂ k - 3`
(`2^(2q+6) ≤ k`), every `q`-qubit strategy has Bell-test success `≤ 1 - 0.41²/4` and
prepare-and-measure and BB84 success `≤ 1 - 2 · 10⁻²`. -/
theorem thm_comm_complex {n q k : ℕ} {f : Bits n → Bits n → Bool}
    (hf : UniformSMPLowerBound f k (1 / 4)) (hqk : 2 ^ (2 * q + 6) ≤ k)
    (p : BoundedWorkspacePartition q) (S : QubitStrategy n q p) :
    S.avgRouteSuccess f ≤ 1 - 1681 / 40000 ∧ S.avgRoutePMSuccess f ≤ 1 - 2 / 100 ∧
      S.avgBB84Success f ≤ 1 - 2 / 100 :=
  thm_comm_complex_of_lt hf ((ten_mul_four_pow_succ_lt_two_pow q).trans_le hqk) p S

end NLQC.Papers.BluhmChristandlSpeelman
