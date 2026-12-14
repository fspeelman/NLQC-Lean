module

public import NLQC.Math.EqualRankSpectralTetris

@[expose] public section

/-!
# Spectral tetris with the sharp colouring bound
-/

namespace NLQC.Math

open Matrix Finset

namespace SpectralTetris

variable {N M : ℕ}

theorem copies_le_div (hM : 0 < M) (i : ℕ) : copies N M i ≤ N / M :=
  Nat.div_le_div_right (residual_le hM i)

/-- **After a pair the next block has fewer copies**: if block `i` ends with a pair, then
`⌊r_{i+1}⌋ + 1 ≤ ⌊λ⌋`. -/
theorem copies_succ_add_one_le (hM : 0 < M) (hN : 2 * M ≤ N) {i : ℕ} (hp : pair N M i = 1) :
    copies N M (i + 1) + 1 ≤ N / M := by
  have hf : frac N M i ≠ 0 := by
    intro h
    simp [pair, h] at hp
  have hlt := frac_lt (N := N) hM i
  have hr : residual N M (i + 1) = N + frac N M i - 2 * M := by
    rw [residual_succ, ite_eq_right_iff.mpr (fun h => absurd h hf)]
  have hle : residual N M (i + 1) + M ≤ N := by omega
  have h := Nat.div_le_div_right (c := M) hle
  rwa [Nat.add_div_right _ hM] at h

/-- **The sharp support/colouring invariant**: two listed vectors meeting a common coordinate have
list indices less than `K` apart, when `N + 2M < K M`. -/
theorem index_lt_add_of_common_sharp {K : ℕ} (hM : 0 < M) (hN : 2 * M ≤ N)
    (hK : N + 2 * M < K * M) {i o i' o' j : ℕ} (ho : o < blockLen N M i)
    (ho' : o' < blockLen N M i') (h : Meets N M i o j) (h' : Meets N M i' o' j) :
    start N M i' + o' < start N M i + o + K := by
  have hdiv : N / M + 3 ≤ K := by
    have h1 : (N + 2 * M) / M < K := (Nat.div_lt_iff_lt_mul hM).mpr hK
    rw [Nat.add_mul_div_right _ _ hM] at h1
    omega
  have hK3 : 3 ≤ K := le_trans (Nat.le_add_left 3 _) hdiv
  rcases h with rfl | ⟨rfl, hc⟩ <;> rcases h' with h1 | ⟨h1, hc'⟩
  · subst h1
    have := copies_le_div (N := N) hM j
    have := pair_le_one (N := N) (M := M) j
    unfold blockLen at ho ho'
    omega
  · subst h1
    have := start_succ (N := N) (M := M) i'
    omega
  · subst h1
    have hp : pair N M i = 1 := by
      have := pair_le_one (N := N) (M := M) i
      unfold blockLen at ho
      omega
    have := copies_succ_add_one_le hM hN hp
    have := start_succ (N := N) (M := M) i
    have := pair_le_one (N := N) (M := M) (i + 1)
    unfold blockLen at *
    omega
  · have hii : i' = i := by omega
    subst hii
    have := pair_le_one (N := N) (M := M) i'
    unfold blockLen at ho ho'
    omega

/-- **The sharp hypotheses**: `0 < M`, `2M ≤ KL`, `KL + 2M < KM`. -/
structure AdmissibleSharp (K L M : ℕ) : Prop where
  pos : 0 < M
  two_mul_le : 2 * M ≤ K * L
  add_two_mul_lt : K * L + 2 * M < K * M

variable {K L : ℕ}

theorem AdmissibleSharp.card_eq_sum_blockLen (h : AdmissibleSharp K L M) :
    L * K = ∑ i : Fin M, blockLen (K * L) M i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => blockLen (K * L) M i) M,
    sum_blockLen h.pos h.two_mul_le, Nat.mul_comm]

/-- The list, in the order `n = k + K j`: colour `k`, position `j` in the colour class. -/
def AdmissibleSharp.listEquivSharp (h : AdmissibleSharp K L M) :
    Fin L × Fin K ≃ Idx (K * L) M :=
  (finProdFinEquiv.trans (finCongr h.card_eq_sum_blockLen)).trans finSigmaFinEquiv.symm

theorem AdmissibleSharp.index_listEquivSharp (h : AdmissibleSharp K L M) (j : Fin L)
    (k : Fin K) :
    start (K * L) M (h.listEquivSharp (j, k)).1 + (h.listEquivSharp (j, k)).2 = k + K * j := by
  rw [← finSigmaFinEquiv_val, AdmissibleSharp.listEquivSharp]
  simp

/-- The `j`-th vector of colour `k`, `φ_{k + K j}`. -/
noncomputable def AdmissibleSharp.colourVecSharp (h : AdmissibleSharp K L M) (k : Fin K)
    (j : Fin L) :
    Fin M → ℝ :=
  frameVec (h.listEquivSharp (j, k))

/-- **Each colour class is orthonormal** (the sharp colouring invariant). -/
theorem AdmissibleSharp.orthonormal_sharp (h : AdmissibleSharp K L M) (k : Fin K)
    (j j' : Fin L) :
    h.colourVecSharp k j ⬝ᵥ h.colourVecSharp k j' = if j = j' then 1 else 0 := by
  have hM := h.pos
  have hN := h.two_mul_le
  have e1 := h.index_listEquivSharp j k
  have e2 := h.index_listEquivSharp j' k
  set v := h.listEquivSharp (j, k)
  set v' := h.listEquivSharp (j', k)
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte, colourVecSharp, dotProduct, frameVec]
    exact sum_vec_mul_self hM hN v.1.2 v.2.2
  · simp only [hjj, ↓reduceIte, colourVecSharp, dotProduct, frameVec]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_contra hne
    have h1 := vec_ne_zero (left_ne_zero_of_mul hne)
    have h2 := vec_ne_zero (right_ne_zero_of_mul hne)
    have a := index_lt_add_of_common_sharp hM hN h.add_two_mul_lt v.2.2 v'.2.2 h1 h2
    have b := index_lt_add_of_common_sharp hM hN h.add_two_mul_lt v'.2.2 v.2.2 h2 h1
    have a' : K * j' < K * (j + 1) := by rw [mul_add]; omega
    have b' : K * j < K * (j' + 1) := by rw [mul_add]; omega
    have := Nat.lt_of_mul_lt_mul_left a'
    have := Nat.lt_of_mul_lt_mul_left b'
    exact hjj (Fin.ext (by omega))

/-- **The projection of colour `k`**: `g_k = ∑ⱼ φ_{k + K j} φ_{k + K j}ᵀ`. -/
noncomputable def AdmissibleSharp.projSharp (h : AdmissibleSharp K L M) (k : Fin K) :
    Matrix (Fin M) (Fin M) ℝ :=
  ∑ j, vecMulVec (h.colourVecSharp k j) (h.colourVecSharp k j)

theorem AdmissibleSharp.projSharp_transpose (h : AdmissibleSharp K L M) (k : Fin K) :
    (h.projSharp k)ᵀ = h.projSharp k :=
  transpose_sum_vecMulVec_self _

theorem AdmissibleSharp.projSharp_mul_self (h : AdmissibleSharp K L M) (k : Fin K) :
    h.projSharp k * h.projSharp k = h.projSharp k :=
  sum_vecMulVec_self_mul_self (h.orthonormal_sharp k)

theorem AdmissibleSharp.projSharp_trace (h : AdmissibleSharp K L M) (k : Fin K) :
    (h.projSharp k).trace = L := by
  rw [AdmissibleSharp.projSharp, trace_sum_vecMulVec_self (h.orthonormal_sharp k),
    Fintype.card_fin]

/-- **The projections sum to `(K L / M) I`.** -/
theorem AdmissibleSharp.sum_projSharp (h : AdmissibleSharp K L M) :
    ∑ k, h.projSharp k = ((K * L : ℝ) / M) • (1 : Matrix (Fin M) (Fin M) ℝ) := by
  have e : ∑ k, h.projSharp k = ∑ v : Idx (K * L) M, vecMulVec (frameVec v) (frameVec v) := by
    simp only [AdmissibleSharp.projSharp, AdmissibleSharp.colourVecSharp]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact h.listEquivSharp.sum_comp (fun v => vecMulVec (frameVec v) (frameVec v))
  rw [e, frameOperator_eq h.pos h.two_mul_le]
  push_cast
  rfl

/-- The sharp range in ratio form: `2/K ≤ L/M < 1 - 2/K`. -/
theorem admissibleSharp_iff_ratio (hK : 0 < K) (hM : 0 < M) :
    AdmissibleSharp K L M ↔ (2 : ℝ) / K ≤ (L : ℝ) / M ∧ (L : ℝ) / M < 1 - 2 / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (1 : ℝ) - 2 / K = (K - 2) / K := by field_simp
  constructor
  · rintro ⟨-, h1, h2⟩
    have h1' : (2 * M : ℝ) ≤ K * L := by exact_mod_cast h1
    have h2' : (K * L + 2 * M : ℝ) < K * M := by exact_mod_cast h2
    constructor
    · rw [div_le_div_iff₀ hK' hM']; linarith
    · rw [e, div_lt_div_iff₀ hM' hK']; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨hM, ?_, ?_⟩
    · rw [div_le_div_iff₀ hK' hM'] at h1
      exact_mod_cast (by linarith : (2 * M : ℝ) ≤ K * L)
    · rw [e, div_lt_div_iff₀ hM' hK'] at h2
      exact_mod_cast (by linarith : (K * L + 2 * M : ℝ) < K * M)

end SpectralTetris

/-- **Sharp spectral tetris**: `K` real rank-`L` projections on `ℝ^M` summing to `(K L / M) I`,
for `0 < M`, `2M ≤ KL`, `KL + 2M < KM` (scalar `KL/M ∈ [2, K - 2)`). -/
noncomputable def EqualRankProjections.spectralTetrisSharp {K L M : ℕ}
    (h : SpectralTetris.AdmissibleSharp K L M) : EqualRankProjections K L M where
  g := h.projSharp
  transpose_eq := h.projSharp_transpose
  mul_self := h.projSharp_mul_self
  trace_eq := h.projSharp_trace
  sum_eq := h.sum_projSharp

end NLQC.Math
