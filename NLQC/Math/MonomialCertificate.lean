module

public import NLQC.Math.CyclotomicEight

public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Certificates for monomial equations in unit complex numbers

Laurent polynomials with coefficients in `ℤ[ζ₈]` (`ZOmega`) in variables `x₀, x₁, …` are
lists of terms `(c, e)` with exponent lists `e` (`Poly`, value `Poly.eval x`). For unit
variables, `normalize`, products (`Poly.mul`) and conjugation (`Poly.conj`) are computed
exactly and preserve the value (`eval_normalize`, `eval_mul`, `eval_conj`).

A **rule** `u xᵃ = v` (`Rule`, `Rule.Sound`) rewrites terms: `reduceTerm` removes the exponent
of the rule's pivot variable, tracking the value as a fraction `n/d · xᴱ`. A list of
equations `p = 0` is processed by a **certificate** (`Cert`): `rel` turns an equation that
reduces to two terms `c₁ xᵉ¹ + c₂ xᵉ² = 0` into the rule `c₁ x^{e₁ - e₂} = -c₂`; `kill`
closes a branch whose equation reduces to one nonzero term; `split` uses
`x^{d b} = w^d` (`d ∣ 8`) to branch on the `d` values `x^b = w ω^{8m/d}`; `done ℓ` hands the
current rules to a leaf test. `Cert.check` is a Boolean function, so a certificate is
checked by evaluation, and `Cert.check_sound` gives a branch whose rules are all true at `x`
and whose leaf test succeeds.
-/

namespace NLQC.Math

open ZOmega

/-! ### Exponents and monomials -/

/-- Exponent vectors. -/
abbrev Expo := List ℤ

/-- Componentwise sum (the shorter list is padded with zeros). -/
def eadd : Expo → Expo → Expo
  | [], f => f
  | a :: e, [] => a :: e
  | a :: e, b :: f => (a + b) :: eadd e f

/-- Scaling. -/
def escale (m : ℤ) (e : Expo) : Expo := e.map (m * ·)

/-- Difference. -/
def esub (e f : Expo) : Expo := eadd e (escale (-1) f)

/-- The `p`-th exponent (zero beyond the list). -/
def eget (e : Expo) (p : ℕ) : ℤ := e.getD p 0

/-- `xᵉ = ∏ₖ x_{k+o}^{e_k}`. -/
noncomputable def monoExpo (x : ℕ → ℂ) : Expo → ℕ → ℂ
  | [], _ => 1
  | a :: e, k => x k ^ a * monoExpo x e (k + 1)

section Mono

variable {x : ℕ → ℂ}

theorem mono_ne_zero (hx : ∀ k, x k ≠ 0) : ∀ (e : Expo) (k : ℕ), monoExpo x e k ≠ 0
  | [], _ => one_ne_zero
  | _ :: e, k => mul_ne_zero (zpow_ne_zero _ (hx k)) (mono_ne_zero hx e (k + 1))

theorem mono_eadd (hx : ∀ k, x k ≠ 0) :
    ∀ (e f : Expo) (k : ℕ), monoExpo x (eadd e f) k = monoExpo x e k * monoExpo x f k
  | [], f, k => by simp [eadd, monoExpo]
  | _ :: _, [], k => by simp [eadd, monoExpo]
  | a :: e, b :: f, k => by
    simp only [eadd, monoExpo, mono_eadd hx e f (k + 1), zpow_add₀ (hx k)]
    ring

theorem mono_escale (hx : ∀ k, x k ≠ 0) (m : ℤ) :
    ∀ (e : Expo) (k : ℕ), monoExpo x (escale m e) k = monoExpo x e k ^ m
  | [], k => by simp [escale, monoExpo]
  | a :: e, k => by
    have := mono_escale hx m e (k + 1)
    simp only [escale, List.map_cons, monoExpo] at this ⊢
    rw [this, mul_zpow, ← zpow_mul, mul_comm a m]

theorem mono_esub (hx : ∀ k, x k ≠ 0) (e f : Expo) (k : ℕ) :
    monoExpo x (esub e f) k = monoExpo x e k / monoExpo x f k := by
  rw [esub, mono_eadd hx, mono_escale hx, zpow_neg_one, div_eq_mul_inv]

theorem star_mono (hx : ∀ k, ‖x k‖ = 1) :
    ∀ (e : Expo) (k : ℕ), star (monoExpo x e k) = monoExpo x (escale (-1) e) k
  | [], k => by simp [escale, monoExpo]
  | a :: e, k => by
    have h := star_mono hx e (k + 1)
    have hk : star (x k) = (x k)⁻¹ := by
      have hne : x k ≠ 0 := fun h0 => by have := hx k; rw [h0, norm_zero] at this; simp at this
      rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hx k]
      simp
    simp only [escale, List.map_cons, monoExpo] at h ⊢
    rw [star_mul', star_zpow₀, h, hk, inv_zpow', neg_one_mul]

end Mono

/-! ### Laurent polynomials -/

/-- A Laurent polynomial: a list of terms `c xᵉ`. -/
abbrev Poly := List (ZOmega × Expo)

/-- Its value. -/
noncomputable def Poly.eval (x : ℕ → ℂ) (p : Poly) : ℂ :=
  (p.map fun t => toC t.1 * monoExpo x t.2 0).sum

/-- Insert a term, merging with a term of the same exponent. -/
def insertTerm (t : ZOmega × Expo) : Poly → Poly
  | [] => [t]
  | s :: p => if s.2 = t.2 then (s.1 + t.1, s.2) :: p else s :: insertTerm t p

/-- Collect like terms and drop zero coefficients. -/
def normalize (p : Poly) : Poly := (p.foldr insertTerm []).filter fun t => t.1 != 0

/-- Product. -/
def Poly.mul (p q : Poly) : Poly := p.flatMap fun t => q.map fun s => (t.1 * s.1, eadd t.2 s.2)

/-- Negation. -/
def Poly.neg (p : Poly) : Poly := p.map fun t => (-t.1, t.2)

/-- Complex conjugation (for unit variables). -/
def Poly.conj (p : Poly) : Poly := p.map fun t => (ZOmega.conj t.1, escale (-1) t.2)

section Eval

variable (x : ℕ → ℂ)

@[simp] theorem eval_nil : Poly.eval x [] = 0 := rfl

theorem eval_cons (t : ZOmega × Expo) (p : Poly) :
    Poly.eval x (t :: p) = toC t.1 * monoExpo x t.2 0 + Poly.eval x p := by
  simp [Poly.eval]

theorem eval_append (p q : Poly) : Poly.eval x (p ++ q) = Poly.eval x p + Poly.eval x q := by
  simp [Poly.eval]

theorem eval_insertTerm (t : ZOmega × Expo) :
    ∀ p : Poly, Poly.eval x (insertTerm t p) = toC t.1 * monoExpo x t.2 0 + Poly.eval x p
  | [] => by simp [insertTerm, eval_cons]
  | s :: p => by
    by_cases h : s.2 = t.2
    · simp only [insertTerm, h, ↓reduceIte, eval_cons, toC_add]; ring
    · simp only [insertTerm, h, ↓reduceIte, eval_cons, eval_insertTerm t p]; ring

theorem eval_filter_ne_zero (p : Poly) :
    Poly.eval x (p.filter fun t => t.1 != 0) = Poly.eval x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : t.1 = 0
    · simp [h, eval_cons, ih]
    · simp [h, eval_cons, ih]

theorem eval_normalize (p : Poly) : Poly.eval x (normalize p) = Poly.eval x p := by
  rw [normalize, eval_filter_ne_zero]
  induction p with
  | nil => rfl
  | cons t p ih => rw [List.foldr_cons, eval_insertTerm, ih, eval_cons]

theorem eval_neg (p : Poly) : Poly.eval x p.neg = -Poly.eval x p := by
  induction p with
  | nil => simp [Poly.neg]
  | cons t p ih =>
    simp only [Poly.neg, List.map_cons] at ih ⊢
    rw [eval_cons, eval_cons, ih, toC_neg]; ring

theorem eval_map_term (hx : ∀ k, x k ≠ 0) (t : ZOmega × Expo) (q : Poly) :
    Poly.eval x (q.map fun s => (t.1 * s.1, eadd t.2 s.2)) =
      toC t.1 * monoExpo x t.2 0 * Poly.eval x q := by
  induction q with
  | nil => simp
  | cons s q ihq =>
    simp only [List.map_cons, eval_cons] at ihq ⊢
    rw [ihq, toC_mul, mono_eadd hx]; ring

theorem eval_mul (hx : ∀ k, x k ≠ 0) (p q : Poly) :
    Poly.eval x (p.mul q) = Poly.eval x p * Poly.eval x q := by
  induction p with
  | nil => simp [Poly.mul]
  | cons t p ih =>
    simp only [Poly.mul, List.flatMap_cons] at ih ⊢
    rw [eval_append, ih, eval_cons, add_mul, eval_map_term x hx]

theorem eval_conj (hx : ∀ k, ‖x k‖ = 1) (p : Poly) :
    Poly.eval x p.conj = star (Poly.eval x p) := by
  induction p with
  | nil => simp [Poly.conj]
  | cons t p ih =>
    simp only [Poly.conj, List.map_cons] at ih ⊢
    rw [eval_cons, eval_cons, ih, star_add, star_mul', toC_conj, star_mono hx]

end Eval

/-! ### Rules and reduction -/

/-- A rule `u xᵃ = v`, used to eliminate the pivot variable `p`. -/
structure Rule where
  u : ZOmega
  v : ZOmega
  a : Expo
  p : ℕ

/-- A rule is sound at `x` if it holds there with nonzero constants. -/
def Rule.Sound (x : ℕ → ℂ) (r : Rule) : Prop :=
  toC r.u * monoExpo x r.a 0 = toC r.v ∧ r.u ≠ 0 ∧ r.v ≠ 0

theorem ZOmega.mul_ne_zero' {a b : ZOmega} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  have := congrArg toC h
  rw [toC_mul, toC_zero] at this
  exact mul_ne_zero (toC_ne_zero ha) (toC_ne_zero hb) this

theorem ZOmega.npow_ne_zero' {a : ZOmega} (ha : a ≠ 0) (n : ℕ) : npow a n ≠ 0 := fun h => by
  have := congrArg toC h
  rw [toC_npow, toC_zero] at this
  exact pow_ne_zero n (toC_ne_zero ha) this

theorem ZOmega.neg_ne_zero' {a : ZOmega} (ha : a ≠ 0) : -a ≠ 0 := fun h => by
  have := congrArg toC h
  rw [toC_neg, toC_zero, neg_eq_zero] at this
  exact toC_ne_zero ha this

/-- A fraction `n / d · xᴱ`. -/
abbrev Frac := ZOmega × ZOmega × Expo

/-- The value of a fraction. -/
noncomputable def Frac.eval (x : ℕ → ℂ) (t : Frac) : ℂ := toC t.1 / toC t.2.1 * monoExpo x t.2.2 0

/-- Remove the pivot exponent of a term with one rule. -/
def applyRule (r : Rule) (t : Frac) : Frac :=
  let m := eget t.2.2 r.p * eget r.a r.p
  if m = 0 then t
  else if 0 < m then (t.1 * npow r.v m.toNat, t.2.1 * npow r.u m.toNat, esub t.2.2 (escale m r.a))
  else (t.1 * npow r.u (-m).toNat, t.2.1 * npow r.v (-m).toNat, esub t.2.2 (escale m r.a))

/-- Reduce a term with a list of rules, in order. -/
def reduceTerm (rs : List Rule) (t : Frac) : Frac := rs.foldl (fun t r => applyRule r t) t

section Reduce

variable {x : ℕ → ℂ}

theorem applyRule_sound (hx : ∀ k, x k ≠ 0) {r : Rule} (hr : r.Sound x) (t : Frac)
    (ht : t.2.1 ≠ 0) : (applyRule r t).2.1 ≠ 0 ∧ (applyRule r t).eval x = t.eval x := by
  obtain ⟨hr, hu, hv⟩ := hr
  have hu' := toC_ne_zero hu
  have hv' := toC_ne_zero hv
  have hX : monoExpo x r.a 0 = toC r.v / toC r.u := by rw [← hr]; field_simp
  have hd' := toC_ne_zero ht
  have hsplit : ∀ m : ℤ, monoExpo x t.2.2 0 =
      monoExpo x (esub t.2.2 (escale m r.a)) 0 * (toC r.v / toC r.u) ^ m := fun m => by
    rw [mono_esub hx, mono_escale hx, hX]
    have : (toC r.v / toC r.u) ^ m ≠ 0 := zpow_ne_zero _ (div_ne_zero hv' hu')
    field_simp
  simp only [applyRule]
  split_ifs with h0 hpos
  · exact ⟨ht, rfl⟩
  · refine ⟨ZOmega.mul_ne_zero' ht (ZOmega.npow_ne_zero' hu _), ?_⟩
    · simp only [Frac.eval, toC_mul, toC_npow]
      rw [hsplit (eget t.2.2 r.p * eget r.a r.p), ← zpow_natCast, ← zpow_natCast,
        Int.toNat_of_nonneg hpos.le, div_zpow]
      field_simp
  · refine ⟨ZOmega.mul_ne_zero' ht (ZOmega.npow_ne_zero' hv _), ?_⟩
    · have hneg : 0 ≤ -(eget t.2.2 r.p * eget r.a r.p) := by omega
      simp only [Frac.eval, toC_mul, toC_npow]
      rw [hsplit (eget t.2.2 r.p * eget r.a r.p), ← zpow_natCast, ← zpow_natCast,
        Int.toNat_of_nonneg hneg]
      simp only [zpow_neg, div_zpow]
      field_simp

theorem reduceTerm_sound (hx : ∀ k, x k ≠ 0) :
    ∀ (rs : List Rule), (∀ r ∈ rs, r.Sound x) → ∀ t : Frac, t.2.1 ≠ 0 →
      (reduceTerm rs t).2.1 ≠ 0 ∧ (reduceTerm rs t).eval x = t.eval x
  | [], _, t, ht => ⟨ht, rfl⟩
  | r :: rs, hrs, t, ht => by
    have h1 := applyRule_sound hx (hrs r (by simp)) t ht
    have h2 := reduceTerm_sound hx rs (fun r' hr' => hrs r' (by simp [hr'])) _ h1.1
    simp only [reduceTerm, List.foldl_cons] at h2 ⊢
    exact ⟨h2.1, h2.2.trans h1.2⟩

end Reduce

/-- The product of the denominators. -/
def denProd : List Frac → ZOmega
  | [] => 1
  | t :: l => t.2.1 * denProd l

/-- Clear denominators: `∑ nₜ ∏_{s ≠ t} d_s xᴱᵗ`. -/
def clearDen : List Frac → Poly
  | [] => []
  | t :: l => (t.1 * denProd l, t.2.2) :: (clearDen l).map fun s => (s.1 * t.2.1, s.2)

theorem eval_map_mul (x : ℕ → ℂ) (c : ZOmega) (p : Poly) :
    Poly.eval x (p.map fun s => (s.1 * c, s.2)) = Poly.eval x p * toC c := by
  induction p with
  | nil => simp
  | cons s p ih =>
    simp only [List.map_cons, eval_cons] at ih ⊢
    rw [ih, toC_mul]; ring

theorem eval_clearDen (x : ℕ → ℂ) :
    ∀ l : List Frac, (∀ t ∈ l, t.2.1 ≠ 0) →
      Poly.eval x (clearDen l) = toC (denProd l) * (l.map (Frac.eval x)).sum
  | [], _ => by simp [clearDen, denProd]
  | t :: l, hl => by
    have hd := toC_ne_zero (hl t (by simp))
    rw [clearDen, eval_cons, eval_map_mul, eval_clearDen x l (fun s hs => hl s (by simp [hs]))]
    simp only [denProd, toC_mul, List.map_cons, List.sum_cons, Frac.eval]
    field_simp

/-- Reduce an equation with the rules and clear denominators. -/
def reduceEq (rs : List Rule) (p : Poly) : Poly :=
  normalize (clearDen (p.map fun t => reduceTerm rs (t.1, 1, t.2)))

theorem reduceEq_eval_zero {x : ℕ → ℂ} (hx : ∀ k, x k ≠ 0) {rs : List Rule}
    (hrs : ∀ r ∈ rs, r.Sound x) {p : Poly} (hp : Poly.eval x p = 0) :
    Poly.eval x (reduceEq rs p) = 0 := by
  have h1 : (1 : ZOmega) ≠ 0 := by decide
  have hred : ∀ t ∈ p.map (fun t => reduceTerm rs (t.1, 1, t.2)), t.2.1 ≠ 0 := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    exact (reduceTerm_sound hx rs hrs _ h1).1
  rw [reduceEq, eval_normalize, eval_clearDen x _ hred]
  have : ((p.map fun t => reduceTerm rs (t.1, 1, t.2)).map (Frac.eval x)).sum =
      Poly.eval x p := by
    rw [Poly.eval, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    have := (reduceTerm_sound hx rs hrs (s.1, 1, s.2) h1).2
    rw [Function.comp_apply, this]
    simp [Frac.eval]
  rw [this, hp, mul_zero]

/-! ### Roots of unity of order dividing eight -/

theorem omegaC_eq_exp : omegaC = Complex.exp (Real.pi / 4 * Complex.I) := by
  rw [omegaC_eq, show (Real.pi : ℂ) / 4 * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- For `d ∣ 8`, every `d`-th root of unity is `ω^{(8/d) m}` with `m < d`. -/
theorem exists_omegaPow_of_pow_eq_one {d : ℕ} (hd : d ∣ 8) (hd0 : 0 < d) {z : ℂ}
    (hz : z ^ d = 1) : ∃ m < d, z = omegaC ^ (8 / d * m) := by
  have : NeZero d := ⟨hd0.ne'⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_pow hd0.ne'] at hz; exact zero_ne_one hz
  have hu : (Units.mk0 z hz0) ∈ rootsOfUnity d ℂ := by
    rw [mem_rootsOfUnity]; ext; simp [hz]
  rw [Complex.mem_rootsOfUnity] at hu
  obtain ⟨m, hm, hexp⟩ := hu
  refine ⟨m, hm, ?_⟩
  have hz' : z = Complex.exp (2 * Real.pi * Complex.I * (m / d)) := by
    rw [hexp, Units.val_mk0]
  rw [hz', omegaC_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  obtain ⟨k, hk⟩ := hd
  have hk0 : (k : ℂ) ≠ 0 := by
    rintro h; norm_cast at h; subst h; omega
  have hdk : (8 / d : ℕ) = k := by rw [hk]; exact Nat.mul_div_cancel_left k hd0
  rw [hdk]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have h8 : (8 : ℂ) = d * k := by exact_mod_cast hk
  push_cast
  field_simp
  linear_combination (m : ℂ) * h8

/-! ### Certificates -/

/-- A certificate for a list of equations. -/
inductive Cert
  | kill (i : ℕ)
  | rel (i p : ℕ) (next : Cert)
  | split (i p d : ℕ) (w : ZOmega) (branches : List Cert)
  | done (leaf : ℕ)

/-- The exact quotient of an exponent by `d`. -/
def ediv (d : ℕ) (e : Expo) : Expo := e.map (· / (d : ℤ))

mutual
/-- Check a certificate against equations `eqs`, with leaf test `leaf`. -/
def Cert.check (eqs : List Poly) (leaf : List Rule → ℕ → Bool) : List Rule → Cert → Bool
  | rs, .kill i =>
    match reduceEq rs (eqs.getD i []) with
    | [(c, _)] => c != 0
    | _ => false
  | rs, .rel i p next =>
    match reduceEq rs (eqs.getD i []) with
    | [(c₁, e₁), (c₂, e₂)] =>
      c₁ != 0 && c₂ != 0 && Cert.check eqs leaf (rs ++ [⟨c₁, -c₂, esub e₁ e₂, p⟩]) next
    | _ => false
  | rs, .split i p d w bs =>
    match reduceEq rs (eqs.getD i []) with
    | [(c₁, e₁), (c₂, e₂)] =>
      c₁ != 0 && c₂ != 0 && w != 0 && decide (d ∣ 8) && decide (0 < d) &&
        escale d (ediv d (esub e₁ e₂)) == esub e₁ e₂ && c₁ * npow w d == -c₂ &&
        bs.length == d && Cert.checkBranches eqs leaf rs p d w (ediv d (esub e₁ e₂)) 0 bs
    | _ => false
  | rs, .done ℓ => leaf rs ℓ
/-- Check the branches `x^b = w ω^{(8/d) m}`, `m = m₀, m₀ + 1, …`. -/
def Cert.checkBranches (eqs : List Poly) (leaf : List Rule → ℕ → Bool) (rs : List Rule)
    (p d : ℕ) (w : ZOmega) (b : Expo) : ℕ → List Cert → Bool
  | _, [] => true
  | m, c :: cs => Cert.check eqs leaf (rs ++ [⟨1, w * omegaPow (8 / d * m), b, p⟩]) c &&
      Cert.checkBranches eqs leaf rs p d w b (m + 1) cs
end

section Soundness

variable {x : ℕ → ℂ}

theorem rel_of_two_terms (hx : ∀ k, x k ≠ 0) {c₁ c₂ : ZOmega} {e₁ e₂ : Expo}
    (h : Poly.eval x [(c₁, e₁), (c₂, e₂)] = 0) :
    toC c₁ * monoExpo x (esub e₁ e₂) 0 = toC (-c₂) := by
  simp only [eval_cons, eval_nil, add_zero] at h
  rw [mono_esub hx, toC_neg]
  have h2 := mono_ne_zero hx e₂ 0
  field_simp
  linear_combination h

theorem bne_iff_ne' {c : ZOmega} : (c != 0) = true ↔ c ≠ 0 := by simp

/-- **Soundness of certificates**: if all equations vanish at unit `x` and the rules hold,
a successful check yields a branch of true rules whose leaf test succeeds. -/
theorem Cert.check_sound (hx : ∀ k, ‖x k‖ = 1) (eqs : List Poly) (leaf : List Rule → ℕ → Bool)
    (heqs : ∀ p ∈ eqs, Poly.eval x p = 0) :
    ∀ (c : Cert) (rs : List Rule), (∀ r ∈ rs, r.Sound x) → Cert.check eqs leaf rs c = true →
      ∃ rs' : List Rule, ∃ ℓ, (∀ r ∈ rs', r.Sound x) ∧ leaf rs' ℓ = true := by
  have hx0 : ∀ k, x k ≠ 0 := fun k h0 => by have := hx k; rw [h0, norm_zero] at this; simp at this
  have hget : ∀ i, Poly.eval x (eqs.getD i []) = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases h : eqs[i]? with
    | none => rfl
    | some p => exact heqs p (List.mem_of_getElem? h)
  intro c
  induction c using Cert.rec
    (motive_2 := fun bs => ∀ (rs : List Rule) (p d : ℕ) (w : ZOmega) (b : Expo) (m : ℕ),
      (∀ r ∈ rs, r.Sound x) → w ≠ 0 → 0 < d → d ∣ 8 →
      (∃ m' < d, m ≤ m' ∧ m' < m + bs.length ∧
        Rule.Sound x ⟨1, w * omegaPow (8 / d * m'), b, p⟩) →
      Cert.checkBranches eqs leaf rs p d w b m bs = true →
      ∃ rs' : List Rule, ∃ ℓ, (∀ r ∈ rs', r.Sound x) ∧ leaf rs' ℓ = true) with
  | kill i =>
    intro rs hrs hc
    have h0 := reduceEq_eval_zero hx0 hrs (hget i)
    simp only [Cert.check] at hc
    split at hc
    · rename_i c e heq
      rw [heq, eval_cons, eval_nil, add_zero] at h0
      have := mul_ne_zero (toC_ne_zero (bne_iff_ne'.mp hc)) (mono_ne_zero hx0 e 0)
      exact absurd h0 this
    · simp at hc
  | rel i p next ih =>
    intro rs hrs hc
    have h0 := reduceEq_eval_zero hx0 hrs (hget i)
    simp only [Cert.check] at hc
    split at hc
    · rename_i c₁ e₁ c₂ e₂ heq
      simp only [Bool.and_eq_true, bne_iff_ne'] at hc
      obtain ⟨⟨h1, h2⟩, hc⟩ := hc
      rw [heq] at h0
      refine ih _ (fun r hr => ?_) hc
      rcases List.mem_append.mp hr with hr | hr
      · exact hrs r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨rel_of_two_terms hx0 h0, h1, ZOmega.neg_ne_zero' h2⟩
    · simp at hc
  | split i p d w bs ih =>
    intro rs hrs hc
    have h0 := reduceEq_eval_zero hx0 hrs (hget i)
    simp only [Cert.check] at hc
    split at hc
    · rename_i c₁ e₁ c₂ e₂ heq
      simp only [Bool.and_eq_true, bne_iff_ne', decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hw⟩, hd8⟩, hd0⟩, hdiv⟩, hpow⟩, hlen⟩, hc⟩ := hc
      rw [heq] at h0
      have hrel := rel_of_two_terms hx0 h0
      set b := ediv d (esub e₁ e₂)
      -- `(x^b / w)^d = 1`
      have hwC := toC_ne_zero hw
      have hb : (monoExpo x b 0 / toC w) ^ d = 1 := by
        have hmb : monoExpo x (esub e₁ e₂) 0 = monoExpo x b 0 ^ (d : ℤ) := by
          rw [← hdiv, mono_escale hx0]
        have hc1 := toC_ne_zero h1
        have hpw : toC c₁ * toC w ^ d = toC (-c₂) := by rw [← toC_npow, ← toC_mul, hpow]
        rw [hmb, zpow_natCast] at hrel
        rw [div_pow]
        have : toC w ^ d ≠ 0 := pow_ne_zero _ hwC
        field_simp
        have := hrel.trans hpw.symm
        exact mul_left_cancel₀ hc1 this
      obtain ⟨m, hm, hz⟩ := exists_omegaPow_of_pow_eq_one hd8 hd0 hb
      exact ih rs p d w b 0 hrs hw hd0 hd8 ⟨m, hm, Nat.zero_le _, by omega, by
        refine ⟨?_, (by decide : (1 : ZOmega) ≠ 0), ?_⟩
        · rw [toC_one, one_mul, toC_mul, toC_omegaPow, ← hz]; field_simp
        · exact ZOmega.mul_ne_zero' hw (ZOmega.npow_ne_zero' (by decide) _)⟩ hc
    · simp at hc
  | done ℓ =>
    intro rs hrs hc
    exact ⟨rs, ℓ, hrs, hc⟩
  | nil =>
    rename_i rs p d w b m _ _ _ _ hex _
    obtain ⟨m', _, h1, h2, _⟩ := hex
    simp at h2; omega
  | cons c cs ihc ihcs =>
    rename_i rs p d w b m hrs hw hd0 hd8 hex hc
    simp only [Cert.checkBranches, Bool.and_eq_true] at hc
    obtain ⟨m', hm', h1, h2, hsound⟩ := hex
    by_cases hmm : m' = m
    · subst hmm
      refine ihc _ (fun r hr => ?_) hc.1
      rcases List.mem_append.mp hr with hr | hr
      · exact hrs r hr
      · simp only [List.mem_singleton] at hr; subst hr; exact hsound
    · exact ihcs rs p d w b (m + 1) hrs hw hd0 hd8
        ⟨m', hm', by omega, by simp at h2 ⊢; omega, hsound⟩ hc.2

end Soundness

end NLQC.Math
