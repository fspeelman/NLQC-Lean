module

public import NLQC.Core.Games.ConstrainedMoEGames
public import NLQC.Math.HermitianRealBlock
public import NLQC.Math.PsdCertificate

@[expose] public section

/-!
# The first-level relaxation of the lossy six-state game and its dual certificates
-/

namespace NLQC.Core.SixStateLevelOne

open Matrix NLQC.Math NLQC.Core.ConstrainedGame NLQC.Core.LossMultiBasis NLQC.Core.DecoderScore
  NLQC.Core.LossBB84
open scoped ComplexOrder

/-! ### The relaxation -/

/-- **First-level letters** of the six-state game: `ε`, `(x, a)`, `(y, b)`, `a, b ∈ {0, 1, ⊥}`. -/
abbrev Let1 : Type := Letter (Fin 3) (Fin 3) Answer Answer

/-- Alice's letter `(x, a)`. -/
abbrev la (x : Fin 3) (a : Answer) : Let1 := some (Sum.inl (x, a))

/-- Bob's letter `(y, b)`. -/
abbrev lb (y : Fin 3) (b : Answer) : Let1 := some (Sum.inr (y, b))

/-- **The source's first-level SDP** for `G^{3-bases}_η` (feasible points). -/
structure Admissible (M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ) (η : ℝ) : Prop where
  /-- `M ≥ 0`. -/
  psd : M.PosSemidef
  /-- `Σ_r M(ε r, ε r) = 1` (`eq:trM=1`). -/
  trace_one : ∑ r, M (none, r) (none, r) = 1
  /-- Completeness of Alice's measurements, right index (`eq:admissible1`). -/
  sum_right_a : ∀ i x r, ∑ a, M i (la x a, r) = M i (none, r)
  /-- Completeness of Alice's measurements, left index. -/
  sum_left_a : ∀ j x r, ∑ a, M (la x a, r) j = M (none, r) j
  /-- Completeness of Bob's measurements, right index. -/
  sum_right_b : ∀ i y r, ∑ b, M i (lb y b, r) = M i (none, r)
  /-- Completeness of Bob's measurements, left index. -/
  sum_left_b : ∀ j y r, ∑ b, M (lb y b, r) j = M (none, r) j
  /-- Orthogonality and idempotence of Alice's measurements (`eq:admissible2`, `…3`). -/
  proj_a : ∀ x a a' r r', M (la x a, r) (la x a', r') =
    if a = a' then M (none, r) (la x a, r') else 0
  /-- `M((x,a), ε) = M(ε, (x,a))`. -/
  proj_a' : ∀ x a r r', M (la x a, r) (none, r') = M (none, r) (la x a, r')
  /-- Orthogonality and idempotence of Bob's measurements. -/
  proj_b : ∀ y b b' r r', M (lb y b, r) (lb y b', r') =
    if b = b' then M (none, r) (lb y b, r') else 0
  /-- `M((y,b), ε) = M(ε, (y,b))`. -/
  proj_b' : ∀ y b r r', M (lb y b, r) (none, r') = M (none, r) (lb y b, r')
  /-- Alice's and Bob's letters commute (`eq:admissible3`). -/
  comm : ∀ x a y b r r', M (la x a, r) (lb y b, r') = M (lb y b, r) (la x a, r')
  /-- The response condition `eq:tr_eta`: the mean probability of `(⊥, ⊥)` is `1 - η`. -/
  loss : (∑ x, ∑ r, M (la x none, r) (lb x none, r)) / 3 = ((1 - η : ℝ) : ℂ)

/-- **The objective**: the mean Correct probability `(1/3) Σ_x Σ_v Re Tr(V^x_v M((x,v),(x,v)))`. -/
noncomputable def objective (M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ) : ℝ :=
  (∑ x : Fin 3, ∑ v : Fin 2,
    (∑ r, ∑ r', sixState x v r r' * M (la x (some v), r) (lb x (some v), r')).re) / 3

/-- **The mismatch** `(1/3) Σ_x Σ_{a ≠ b} Re Σ_r M((x,a) r, (x,b) r)` (the source's constraint `C`
of `G^{3-bases}_{C,η}` is `mismatch = 0`). -/
noncomputable def mismatch (M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ) : ℝ :=
  (∑ x : Fin 3, ∑ a : Answer, ∑ b : Answer,
    if a = b then 0 else (∑ r, M (la x a, r) (lb x b, r)).re) / 3

/-! ### Reduced letters and the classes of entries -/

/-- **Reduced letters**: `ε`, `(x, a)`, `(y, b)` with `a, b ∈ {0, 1}`. -/
abbrev RL : Type := Option ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2))

/-- The letter of a reduced letter. -/
def ι : RL → Let1
  | none => none
  | some (Sum.inl (x, a)) => la x (some a)
  | some (Sum.inr (y, b)) => lb y (some b)

/-- **The representative** of the class of the entries `M(s r, t r')`: `none` for entries that
vanish (orthogonality), otherwise a pair `(s₀, t₀)` with `M(s r, t r') = M(s₀ r, t₀ r')`. -/
def repW : RL → RL → Option (RL × RL)
  | none, t => some (none, t)
  | some (Sum.inl p), none => some (none, some (Sum.inl p))
  | some (Sum.inr p), none => some (none, some (Sum.inr p))
  | some (Sum.inl (x, a)), some (Sum.inl (x', a')) =>
    if x = x' then (if a = a' then some (none, some (Sum.inl (x, a))) else none)
    else some (some (Sum.inl (x, a)), some (Sum.inl (x', a')))
  | some (Sum.inr (y, b)), some (Sum.inr (y', b')) =>
    if y = y' then (if b = b' then some (none, some (Sum.inr (y, b))) else none)
    else some (some (Sum.inr (y, b)), some (Sum.inr (y', b')))
  | some (Sum.inl p), some (Sum.inr q) => some (some (Sum.inl p), some (Sum.inr q))
  | some (Sum.inr q), some (Sum.inl p) => some (some (Sum.inl p), some (Sum.inr q))

/-- Decidable equality of classes (instance search does not find it within its limits). -/
instance instDecidableEqOptionRLRL : DecidableEq (Option (RL × RL)) := Option.instDecidableEq

/-- The value of a class. -/
def canonW (M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ) : Option (RL × RL) → Fin 2 → Fin 2 → ℂ
  | none, _, _ => 0
  | some (s, t), r, r' => M (ι s, r) (ι t, r')

variable {M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ} {η : ℝ}

/-- **Every entry is the value of its class.** -/
theorem entry_eq_canonW (h : Admissible M η) (s t : RL) (r r' : Fin 2) :
    M (ι s, r) (ι t, r') = canonW M (repW s t) r r' := by
  rcases s with _ | ⟨⟨x, a⟩⟩ | ⟨⟨y, b⟩⟩ <;> rcases t with _ | ⟨⟨x', a'⟩⟩ | ⟨⟨y', b'⟩⟩ <;>
    simp only [repW, canonW, ι]
  · exact h.proj_a' x (some a) r r'
  · by_cases hx : x = x'
    · subst hx
      rw [h.proj_a x (some a) (some a') r r']
      by_cases ha : a = a' <;> simp [ha]
    · simp [hx]
  · exact h.proj_b' y (some b) r r'
  · exact (h.comm x' (some a') y (some b) r r').symm
  · by_cases hy : y = y'
    · subst hy
      rw [h.proj_b y (some b) (some b') r r']
      by_cases hb : b = b' <;> simp [hb]
    · simp [hy]

/-! ### Pairing with dual matrices -/

/-- The first-level index of a reduced index. -/
def ιI (p : RL × Fin 2) : Let1 × Fin 2 := (ι p.1, p.2)

/-- **The pairing** `Σ_{p,q} Z_pq M_qp` of a matrix on reduced indices with `M`. -/
def pair (Z : Matrix (RL × Fin 2) (RL × Fin 2) ℂ) (M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ) :
    ℂ :=
  ∑ p, ∑ q, Z p q * M (ιI q) (ιI p)

/-- **Weak duality**: a positive semidefinite `Z` pairs nonnegatively with every admissible `M`. -/
theorem re_pair_nonneg (h : Admissible M η) {Z : Matrix (RL × Fin 2) (RL × Fin 2) ℂ}
    (hZ : Z.PosSemidef) : 0 ≤ (pair Z M).re := by
  have h0 := cg_zero_le_trace_mul hZ (h.psd.submatrix ιI)
  have e : trace (Z * M.submatrix ιI ιI) = pair Z M := by
    simp only [trace, diag, Matrix.mul_apply, submatrix_apply, pair]
  rw [e] at h0
  exact (Complex.nonneg_iff.mp h0).1

theorem pair_sub (Z T : Matrix (RL × Fin 2) (RL × Fin 2) ℂ)
    (M : Matrix (Let1 × Fin 2) (Let1 × Fin 2) ℂ) : pair (Z - T) M = pair Z M - pair T M := by
  simp only [pair, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `Σ_x g x * h (f x) = Σ_y (Σ_{x : f x = y} g x) * h y`. -/
theorem sum_mul_comp_eq_sum_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (g : α → ℂ) (h : β → ℂ) :
    ∑ x, g x * h (f x) = ∑ y, (∑ x, if f x = y then g x else 0) * h y := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **Pairings only see class sums**: if the entries of `Δ` sum to zero over every class of
nonvanishing entries, then `Δ` pairs to zero with every admissible `M`. -/
theorem pair_eq_zero_of_fiber (h : Admissible M η) {Δ : Matrix (RL × Fin 2) (RL × Fin 2) ℂ}
    (hΔ : ∀ s₀ t₀ : RL, ∀ r r' : Fin 2,
      ∑ s, ∑ t, (if repW s t = some (s₀, t₀) then Δ (t, r') (s, r) else 0) = 0) :
    pair Δ M = 0 := by
  have hslice : ∀ r r' : Fin 2,
      ∑ t : RL, ∑ s : RL, Δ (t, r') (s, r) * canonW M (repW s t) r r' = 0 := by
    intro r r'
    rw [← Fintype.sum_prod_type' (f := fun t s => Δ (t, r') (s, r) * canonW M (repW s t) r r')]
    refine (sum_mul_comp_eq_sum_fiber (β := Option (RL × RL))
      (fun ts : RL × RL => repW ts.2 ts.1)
      (fun ts => Δ (ts.1, r') (ts.2, r)) (fun w => canonW M w r r')).trans ?_
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases w with _ | ⟨s₀, t₀⟩
    · simp [canonW]
    · have hf : (∑ ts : RL × RL, if repW ts.2 ts.1 = some (s₀, t₀) then
          Δ (ts.1, r') (ts.2, r) else 0) =
          ∑ s, ∑ t, (if repW s t = some (s₀, t₀) then Δ (t, r') (s, r) else 0) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hf, hΔ, zero_mul]
  simp only [pair, Fintype.sum_prod_type, ιI, entry_eq_canonW h]
  calc ∑ t : RL, ∑ r' : Fin 2, ∑ s : RL, ∑ r : Fin 2,
        Δ (t, r') (s, r) * canonW M (repW s t) r r'
      = ∑ r' : Fin 2, ∑ t : RL, ∑ s : RL, ∑ r : Fin 2,
        Δ (t, r') (s, r) * canonW M (repW s t) r r' := Finset.sum_comm
    _ = ∑ r' : Fin 2, ∑ t : RL, ∑ r : Fin 2, ∑ s : RL,
        Δ (t, r') (s, r) * canonW M (repW s t) r r' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r' : Fin 2, ∑ r : Fin 2, ∑ t : RL, ∑ s : RL,
        Δ (t, r') (s, r) * canonW M (repW s t) r r' :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = 0 := by simp only [hslice, Finset.sum_const_zero]

/-! ### The target matrix -/

/-- Twice the real parts of the six-state effects (Lean bases `X, Y, Z`). -/
def v2r : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℤ
  | 0, a, r, r' => if r = r' then 1 else (if a = 0 then 1 else -1)
  | 1, _, r, r' => if r = r' then 1 else 0
  | 2, a, r, r' => if r = r' then (if r = 0 then (if a = 0 then 2 else 0)
      else (if a = 0 then 0 else 2)) else 0

/-- Twice the imaginary parts of the six-state effects. -/
def v2i : Fin 3 → Fin 2 → Fin 2 → Fin 2 → ℤ
  | 1, a, r, r' => if r = r' then 0 else
      (if r = 0 then (if a = 0 then -1 else 1) else (if a = 0 then 1 else -1))
  | _, _, _, _ => 0

/-- **The six-state effects are Gaussian rationals**: `V^x_a = (v2r + i v2i)/2`. -/
theorem sixState_apply (x : Fin 3) (a r r' : Fin 2) :
    sixState x a r r' = ((v2r x a r r' : ℂ) + (v2i x a r r' : ℂ) * Complex.I) / 2 := by
  fin_cases x <;> fin_cases a <;> fin_cases r <;> fin_cases r' <;>
    simp [sixState, blochBasis, blochEffect, blochMatrix, sixStateBloch, basisSign, v2r, v2i,
      Complex.ext_iff] <;> norm_num

/-- **The target matrix** of multipliers `κ`, `λ`: paired with `M` it gives
`κ Tr M(ε,ε) - Σ V M - λ Σ M(⊥,⊥)` (`pair_tgt`). Index order `p = (t, r')`, `q = (s, r)`. -/
noncomputable def tgt (κ lam : ℂ) : Matrix (RL × Fin 2) (RL × Fin 2) ℂ := fun p q =>
  match q.1, p.1 with
  | none, none => if q.2 = p.2 then κ - 3 * lam else 0
  | none, some _ => if q.2 = p.2 then lam else 0
  | some (Sum.inl (x, a)), some (Sum.inr (y, b)) =>
    if x = y then (if q.2 = p.2 then -lam else 0) - (if a = b then sixState x a q.2 p.2 else 0)
    else 0
  | _, _ => 0

/-- The mean `(⊥, ⊥)` entry in terms of reduced letters. -/
theorem bot_bot_eq (h : Admissible M η) (x : Fin 3) (r r' : Fin 2) :
    M (la x none, r) (lb x none, r') = M (none, r) (none, r') -
      ∑ b : Fin 2, M (none, r) (lb x (some b), r') - ∑ a : Fin 2, M (none, r) (la x (some a), r') +
      ∑ a : Fin 2, ∑ b : Fin 2, M (la x (some a), r) (lb x (some b), r') := by
  have h1 := h.sum_left_a (lb x none, r') x r
  have h2 := h.sum_right_b (none, r) x r'
  have h3 := fun a => h.sum_right_b (la x (some a), r) x r'
  have h4 := fun a => h.proj_a' x (some a) r r'
  simp only [Fintype.sum_option, Fin.sum_univ_two] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - h3 0 - h3 1 - h4 0 - h4 1

/-- **Pairing with the target.** -/
theorem pair_tgt (h : Admissible M η) (κ lam : ℂ) :
    pair (tgt κ lam) M = κ * ∑ r, M (none, r) (none, r) -
      lam * ∑ x : Fin 3, ∑ r, M (la x none, r) (lb x none, r) -
      ∑ x : Fin 3, ∑ v : Fin 2, ∑ r, ∑ r',
        sixState x v r r' * M (la x (some v), r) (lb x (some v), r') := by
  simp only [bot_bot_eq h]
  simp only [pair, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type, ιI, ι, tgt,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp
  ring

/-- **The real part of the target pairing**: `κ - λ · 3(1 - η) - 3 · objective`. -/
theorem re_pair_tgt (h : Admissible M η) (κ lam : ℝ) :
    (pair (tgt κ lam) M).re = κ - lam * (3 * (1 - η)) - 3 * objective M := by
  have hl : ∑ x : Fin 3, ∑ r, M (la x none, r) (lb x none, r) = ((3 * (1 - η) : ℝ) : ℂ) := by
    have := h.loss
    push_cast at this ⊢
    linear_combination 3 * this
  rw [pair_tgt h, h.trace_one, hl, objective]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_sum, mul_zero, sub_zero, mul_one]
  ring

/-! ### Certificates with integer data -/

/-- The code `0, …, 12` of a reduced letter. -/
def codeRL : RL → ℕ
  | none => 0
  | some (Sum.inl (x, a)) => 1 + 2 * x.val + a.val
  | some (Sum.inr (y, b)) => 7 + 2 * y.val + b.val

/-- The code `0, …, 25` of a reduced index. -/
def enc (p : RL × Fin 2) : ℕ := 2 * codeRL p.1 + p.2.val

theorem enc_lt (p : RL × Fin 2) : enc p < 26 := by
  obtain ⟨s, r⟩ := p
  rcases s with _ | ⟨⟨x, a⟩⟩ | ⟨⟨x, a⟩⟩ <;> simp only [enc, codeRL] <;> omega

/-- **A dual certificate**: denominator `2 · half`, multipliers `κ = kap / den`, `λ = lam / den`,
and the matrix `Z = (zr + i zi) / den` on the codes of reduced indices. -/
structure Cert where
  /-- Half the common denominator. -/
  half : ℕ
  /-- `den · κ`. -/
  kap : ℤ
  /-- `den · λ`. -/
  lam : ℤ
  /-- `den · Re Z`. -/
  zr : ℕ → ℕ → ℤ
  /-- `den · Im Z`. -/
  zi : ℕ → ℕ → ℤ

/-- The common denominator. -/
def Cert.den (C : Cert) : ℕ := 2 * C.half

/-- The dual matrix. -/
noncomputable def Cert.Z (C : Cert) : Matrix (RL × Fin 2) (RL × Fin 2) ℂ := fun p q =>
  ((C.zr (enc p) (enc q) : ℂ) + (C.zi (enc p) (enc q) : ℂ) * Complex.I) / (C.den : ℂ)

/-- **The target, scaled by the denominator**, as a pair of integers (real, imaginary part). -/
def tgtZ (kap lam half : ℤ) (p q : RL × Fin 2) : ℤ × ℤ :=
  match q.1, p.1 with
  | none, none => if q.2 = p.2 then (kap - 3 * lam, 0) else (0, 0)
  | none, some _ => if q.2 = p.2 then (lam, 0) else (0, 0)
  | some (Sum.inl (x, a)), some (Sum.inr (y, b)) =>
    if x = y then ((if q.2 = p.2 then -lam else 0) - (if a = b then half * v2r x a q.2 p.2 else 0),
      -(if a = b then half * v2i x a q.2 p.2 else 0)) else (0, 0)
  | _, _ => (0, 0)

theorem tgtZ_spec (kap lam : ℤ) {half : ℕ} (hh : 0 < half) (p q : RL × Fin 2) :
    ((tgtZ kap lam half p q).1 : ℂ) + ((tgtZ kap lam half p q).2 : ℂ) * Complex.I =
      ((2 * half : ℕ) : ℂ) * tgt (((kap : ℝ) / (2 * half : ℕ) : ℝ) : ℂ)
        (((lam : ℝ) / (2 * half : ℕ) : ℝ) : ℂ) p q := by
  have hh' : ((half : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨t, r'⟩ := p
  obtain ⟨s, r⟩ := q
  rcases s with _ | ⟨⟨x, a⟩⟩ | ⟨⟨x, a⟩⟩ <;> rcases t with _ | ⟨⟨y, b⟩⟩ | ⟨⟨y, b⟩⟩ <;>
    simp only [tgtZ, tgt]
  all_goals (try split_ifs)
  all_goals (push_cast; (try simp only [sixState_apply]); field_simp; ring)

/-- **The certificate check** (a finite integer computation): over every class of nonvanishing
entries, the entries of `den · Z` sum to those of the scaled target. -/
def Cert.Check (C : Cert) : Prop :=
  ∀ s₀ t₀ : RL, ∀ r r' : Fin 2,
    (∑ s : RL, ∑ t : RL, if repW s t = some (s₀, t₀) then
      C.zr (enc (t, r')) (enc (s, r)) - (tgtZ C.kap C.lam C.half (t, r') (s, r)).1 else 0) = 0 ∧
    (∑ s : RL, ∑ t : RL, if repW s t = some (s₀, t₀) then
      C.zi (enc (t, r')) (enc (s, r)) - (tgtZ C.kap C.lam C.half (t, r') (s, r)).2 else 0) = 0

instance (C : Cert) : Decidable C.Check := by
  unfold Cert.Check
  infer_instance

theorem sum_sum_ite_gauss {α β : Type*} [Fintype α] [Fintype β] (c : α → β → Prop)
    [∀ x y, Decidable (c x y)] (a b : α → β → ℤ) :
    ∑ x, ∑ y, (if c x y then ((a x y : ℂ) + (b x y : ℂ) * Complex.I) else 0) =
      (((∑ x, ∑ y, if c x y then a x y else 0 : ℤ)) : ℂ) +
        (((∑ x, ∑ y, if c x y then b x y else 0 : ℤ)) : ℂ) * Complex.I := by
  push_cast
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- **Soundness of certificates**: every admissible `M` has
`objective M ≤ κ/3 - λ (1 - η)`. -/
theorem Cert.objective_le (C : Cert) (hh : 0 < C.half) (hlam : 0 ≤ C.lam) (hC : C.Check)
    (hZ : C.Z.PosSemidef) (h : Admissible M η) :
    objective M ≤ (C.kap : ℝ) / C.den / 3 - (C.lam : ℝ) / C.den * (1 - η) := by
  set κ : ℝ := (C.kap : ℝ) / C.den
  set lam : ℝ := (C.lam : ℝ) / C.den
  have hden : ((C.den : ℕ) : ℂ) ≠ 0 := by
    simp only [Cert.den]
    exact_mod_cast (by omega : 2 * C.half ≠ 0)
  have key : ∀ p q, (C.Z - tgt κ lam) p q =
      ((((C.zr (enc p) (enc q) - (tgtZ C.kap C.lam C.half p q).1 : ℤ)) : ℂ) +
        (((C.zi (enc p) (enc q) - (tgtZ C.kap C.lam C.half p q).2 : ℤ)) : ℂ) * Complex.I) /
          (C.den : ℂ) := by
    intro p q
    have ht := tgtZ_spec C.kap C.lam hh p q
    rw [Matrix.sub_apply, Cert.Z, eq_div_iff hden]
    rw [sub_mul, div_mul_cancel₀ _ hden]
    have e : tgt κ lam p q * (C.den : ℂ) =
        ((tgtZ C.kap C.lam C.half p q).1 : ℂ) + ((tgtZ C.kap C.lam C.half p q).2 : ℂ) *
          Complex.I := by
      rw [ht, mul_comm]
      rfl
    rw [e]
    push_cast
    ring
  have hfib : pair (C.Z - tgt κ lam) M = 0 := by
    refine pair_eq_zero_of_fiber h fun s₀ t₀ r r' => ?_
    have e2 : ∀ s t, (if repW s t = some (s₀, t₀) then (C.Z - tgt κ lam) (t, r') (s, r) else 0) =
        (if repW s t = some (s₀, t₀) then
          ((((C.zr (enc (t, r')) (enc (s, r)) - (tgtZ C.kap C.lam C.half (t, r') (s, r)).1 :
            ℤ)) : ℂ) + (((C.zi (enc (t, r')) (enc (s, r)) -
              (tgtZ C.kap C.lam C.half (t, r') (s, r)).2 : ℤ)) : ℂ) * Complex.I) else 0) /
          (C.den : ℂ) := by
      intro s t
      split_ifs <;> simp [key]
    simp only [e2, ← Finset.sum_div]
    rw [sum_sum_ite_gauss, (hC s₀ t₀ r r').1, (hC s₀ t₀ r r').2]
    simp
  have hp : pair C.Z M = pair (tgt κ lam) M := by
    have := pair_sub C.Z (tgt κ lam) M
    rw [hfib] at this
    exact (sub_eq_zero.mp this.symm)
  have h0 := re_pair_nonneg h hZ
  rw [hp, re_pair_tgt h] at h0
  have hl : 0 ≤ lam := div_nonneg (by exact_mod_cast hlam) (by positivity)
  linarith

/-! ### Positive semidefiniteness of the dual matrix from its real block form -/

/-- **`Z ≥ 0` from its real block form** (`NLQC.Math.realBlockN`, checked by `NLQC.Math.PsdCert`). -/
theorem Cert.posSemidef_Z (C : Cert)
    (h : (Matrix.of fun i j : Fin (2 * 26) => (realBlockN 26 C.zr C.zi i j : ℂ)).PosSemidef) :
    C.Z.PosSemidef := by
  have h3 := posSemidef_of_realBlockN enc enc_lt C.zr C.zi h
  have hc : (0 : ℂ) ≤ ((1 / (C.den : ℝ) : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (by positivity)
  convert h3.smul hc using 1
  ext p q
  simp [Cert.Z]
  ring

end NLQC.Core.SixStateLevelOne
