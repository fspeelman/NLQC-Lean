module

public import NLQC.Core.Protocols.LabStage
public import NLQC.Core.Protocols.GateTeleportation

@[expose] public section

/-!
# Gonzales–Chitambar: the rounds of the angle-doubling protocol
-/

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {A S : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype S] [DecidableEq S]

/-- `κ = |A|^{-1/2}`. -/
local notation "κ" => ((invSqrtCard A : ℝ) : ℂ)

omit [Nonempty A] in
/-- Bell orthogonality for `M_a = W_a W`: `∑_a M̄_a(i,j) M_a(k,l) = |A| δ_ik δ_jl`. -/
theorem sum_star_errorBasis_mul_apply (E : UnitaryErrorBasis A S) {W : Matrix A A ℂ}
    (hW : W ∈ unitaryGroup A ℂ) (i j k l : A) :
    ∑ a, star ((E.W a * W) i j) * (E.W a * W) k l =
      if i = k ∧ j = l then (Fintype.card A : ℂ) else 0 := by
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  simp only [Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have h : ∀ a g g', star (E.W a i g) * star (W g j) * (E.W a k g' * W g' l) =
      star (W g j) * W g' l * (E.W a k g' * star (E.W a i g)) := fun _ _ _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun g _ => Finset.sum_comm).trans ?_
  simp only [← Finset.mul_sum, E.complete]
  by_cases hik : i = k
  · subst hik
    simp only [true_and, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have := congrFun (congrFun hWW j) l
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
    rw [← Finset.sum_mul, this]
    by_cases hjl : j = l <;> simp [hjl]
  · simp [hik, Ne.symm hik]

/-! ### Kraus families -/

section Kraus

/-- Bell measurement after `M_b`: keep `p.2.2`, measure `p.1` with `p.2.1`. -/
noncomputable def gcSendKeepKraus (M : S → Matrix A A ℂ) (b : S) : Matrix A (A × (A × A)) ℂ :=
  of fun k p => if k = p.2.2 then M b p.2.1 p.1 * κ else 0

/-- Bell measurement after `M_b` of `p.1` with `p.2`, nothing kept. -/
noncomputable def gcSendKraus (M : S → Matrix A A ℂ) (b : S) : Matrix Unit (A × A) ℂ :=
  of fun _ p => M b p.2 p.1 * κ

/-- Alice teleports: reset `T_A = p.1` (outcome `t₀`) to `|a₀⟩`, Bell-measure `p.2.1`
with `p.2.2` after `M_a`. -/
noncomputable def gcPassKraus (M : S → Matrix A A ℂ) (a₀ : A) (o : S × A) :
    Matrix A (A × (A × A)) ℂ :=
  of fun t' p => if t' = a₀ ∧ p.1 = o.2 then M o.1 p.2.2 p.2.1 * κ else 0

/-- Alice keeps: measure `T_A` (outcome `t₀`) and `p.2.2` (outcome `x`), keep `W p.2.1`. -/
def gcHoldKraus (W : Matrix A A ℂ) (o : A × A) : Matrix A (A × (A × A)) ℂ :=
  of fun t' p => if p.1 = o.2 ∧ p.2.2 = o.1 then W t' p.2.1 else 0

/-- Alice idles: measure `p.2.1` (outcome `y`) and `p.2.2` (outcome `x`), apply `F y`. -/
def gcIdleKraus (F : A → Matrix A A ℂ) (o : A × A) : Matrix A (A × (A × A)) ℂ :=
  of fun t' p => if p.2.1 = o.1 ∧ p.2.2 = o.2 then F o.1 t' p.1 else 0

/-- Alice's last step after halting in Step 2: measure `p.2.1` (outcome `y`), apply
`F y` to `T_A`, teleport it with `p.2.2` (outcome `a`); `T_A` becomes `|a₀⟩`. Here
`N y a = W_a F_y`. -/
noncomputable def gcIdleSendKraus' (N : A → S → Matrix A A ℂ) (a₀ : A) (o : A × S) :
    Matrix A (A × (A × A)) ℂ :=
  of fun t' p => if t' = a₀ ∧ p.2.1 = o.1 then N o.1 o.2 p.2.2 p.1 * κ else 0

/-- Alice keeps the last teleported register: measure `T_A` (outcome `t₀`), keep
`W p.2`. -/
def gcKeepKraus (W : Matrix A A ℂ) (t₀ : A) : Matrix A (A × A) ℂ :=
  of fun t' p => if p.1 = t₀ then W t' p.2 else 0

/-- Alice ignores the last teleported register: measure it (outcome `y`), keep `T_A`. -/
def gcIdleKeepKraus (y : A) : Matrix A (A × A) ℂ :=
  of fun t' p => if p.2 = y ∧ t' = p.1 then 1 else 0

omit [DecidableEq S]
variable (M : S → Matrix A A ℂ)
  (hM : ∀ i j k l, ∑ a, star (M a i j) * M a k l =
    if i = k ∧ j = l then (Fintype.card A : ℂ) else 0)
include hM

theorem gcSendKeepKraus_normalized : ∑ b, (gcSendKeepKraus M b)ᴴ * gcSendKeepKraus M b = 1 := by
  ext ⟨β, q1, q2⟩ ⟨β', q1', q2'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcSendKeepKraus, of_apply,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  have h : ∀ b, ∑ k : A, (if k = q2' then (if k = q2 then star (M b q1 β * κ) * (M b q1' β' * κ)
      else 0) else 0) = if q2 = q2' then star (M b q1 β) * M b q1' β' * κ ^ 2 else 0 := by
    intro b
    rw [Finset.sum_ite_eq']
    by_cases h : q2 = q2'
    · subst h; simp [star_invSqrtCard]; ring
    · simp [Ne.symm h, h]
  simp only [h]
  by_cases h2 : q2 = q2'
  · subst h2
    simp only [ite_true, ← Finset.sum_mul, hM, Matrix.one_apply, Prod.mk.injEq, and_true]
    by_cases h3 : q1 = q1' <;> by_cases h4 : β = β' <;> simp [h3, h4]
    rw [mul_comm]; exact invSqrtCard_sq_complex
  · simp [h2]

theorem gcSendKraus_normalized : ∑ b, (gcSendKraus M b)ᴴ * gcSendKraus M b = 1 := by
  ext ⟨β, q1⟩ ⟨β', q1'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcSendKraus, of_apply,
    Finset.univ_unique, Finset.sum_singleton, star_mul', star_invSqrtCard]
  have h : ∀ b, star (M b q1 β) * κ * (M b q1' β' * κ) = star (M b q1 β) * M b q1' β' * κ ^ 2 :=
    fun b => by ring
  simp only [h, ← Finset.sum_mul, hM, Matrix.one_apply, Prod.mk.injEq]
  by_cases h3 : q1 = q1' <;> by_cases h4 : β = β' <;> simp [h3, h4]
  rw [mul_comm]; exact invSqrtCard_sq_complex

theorem gcPassKraus_normalized (a₀ : A) :
    ∑ o, (gcPassKraus M a₀ o)ᴴ * gcPassKraus M a₀ o = 1 := by
  ext ⟨t, p1, p2⟩ ⟨t', p1', p2'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcPassKraus, of_apply,
    Fintype.sum_prod_type]
  have h : ∀ a t₀, ∑ k : A, star (if k = a₀ ∧ t = t₀ then M a p2 p1 * κ
      else 0) * (if k = a₀ ∧ t' = t₀ then M a p2' p1' * κ else 0) =
      if t = t₀ ∧ t' = t₀ then star (M a p2 p1) * M a p2' p1' * κ ^ 2 else 0 := by
    intro a t₀
    rw [Finset.sum_eq_single a₀ (fun k _ hk => by simp [hk]) (by simp)]
    by_cases h1 : t = t₀ <;> by_cases h2 : t' = t₀ <;> simp [h1, h2, star_invSqrtCard]
    ring
  simp only [h]
  have h2 : ∀ a, ∑ t₀ : A, (if t = t₀ ∧ t' = t₀ then star (M a p2 p1) *
      M a p2' p1' * κ ^ 2 else 0) =
      if t = t' then star (M a p2 p1) * M a p2' p1' * κ ^ 2 else 0 := by
    intro a
    rw [Finset.sum_eq_single t (fun t₀ _ ht => by simp [Ne.symm ht]) (by simp)]
    rcases eq_or_ne t t' with rfl | ht
    · simp
    · simp [ht, ht.symm]
  simp only [h2]
  by_cases ht : t = t'
  · subst ht
    simp only [ite_true, ← Finset.sum_mul, hM, Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases h3 : p2 = p2' <;> by_cases h4 : p1 = p1' <;> simp [h3, h4]
    rw [mul_comm]; exact invSqrtCard_sq_complex
  · simp [ht]

omit hM in
theorem gcIdleSendKraus_normalized (a₀ : A) (N : A → S → Matrix A A ℂ)
    (hN : ∀ y i j k l, ∑ a, star (N y a i j) * N y a k l =
      if i = k ∧ j = l then (Fintype.card A : ℂ) else 0) :
    ∑ o, (gcIdleSendKraus' N a₀ o)ᴴ * gcIdleSendKraus' N a₀ o = 1 := by
  ext ⟨t, p1, p2⟩ ⟨t', p1', p2'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcIdleSendKraus', of_apply,
    Fintype.sum_prod_type]
  have h : ∀ y a, ∑ k : A, star (if k = a₀ ∧ p1 = y then N y a p2 t * κ
      else 0) * (if k = a₀ ∧ p1' = y then N y a p2' t' * κ else 0) =
      if p1 = y ∧ p1' = y then star (N y a p2 t) * N y a p2' t' * κ ^ 2 else 0 := by
    intro y a
    rw [Finset.sum_eq_single a₀ (fun k _ hk => by simp [hk]) (by simp)]
    by_cases h1 : p1 = y <;> by_cases h2 : p1' = y <;> simp [h1, h2, star_invSqrtCard]
    ring
  simp only [h]
  rw [Finset.sum_eq_single p1 (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  by_cases hp : p1 = p1'
  · subst hp
    simp only [and_self, ite_true, ← Finset.sum_mul, hN, Matrix.one_apply, Prod.mk.injEq]
    by_cases h3 : p2 = p2' <;> by_cases h4 : t = t' <;> simp [h3, h4]
    rw [mul_comm]; exact invSqrtCard_sq_complex
  · simp [hp, Ne.symm hp]

end Kraus

section KrausUnitary

omit [Nonempty A]

theorem gcHoldKraus_normalized {W : Matrix A A ℂ} (hW : W ∈ unitaryGroup A ℂ) :
    ∑ o, (gcHoldKraus W o)ᴴ * gcHoldKraus W o = 1 := by
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  ext ⟨t, p1, p2⟩ ⟨t', p1', p2'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcHoldKraus, of_apply,
    Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single p2 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single t (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  have := congrFun (congrFun hWW p1) p1'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
  by_cases h1 : t = t' <;> by_cases h2 : p2 = p2' <;>
    simp_all [Matrix.one_apply, Prod.ext_iff, @eq_comm _ t' t, @eq_comm _ p2' p2]

theorem gcIdleKraus_normalized {F : A → Matrix A A ℂ} (hF : ∀ y, F y ∈ unitaryGroup A ℂ) :
    ∑ o, (gcIdleKraus F o)ᴴ * gcIdleKraus F o = 1 := by
  ext ⟨t, p1, p2⟩ ⟨t', p1', p2'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcIdleKraus, of_apply,
    Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single p1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single p2 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  have := congrFun (congrFun (mem_unitaryGroup_iff'.mp (hF p1)) t) t'
  simp only [Matrix.mul_apply, Matrix.one_apply] at this
  by_cases h1 : p1 = p1' <;> by_cases h2 : p2 = p2' <;>
    simp_all [Matrix.one_apply, Prod.ext_iff, @eq_comm _ p2' p2, @eq_comm _ p1' p1]

theorem gcKeepKraus_normalized {W : Matrix A A ℂ} (hW : W ∈ unitaryGroup A ℂ) :
    ∑ o, (gcKeepKraus W o)ᴴ * gcKeepKraus W o = 1 := by
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.mp hW
  ext ⟨t, p1⟩ ⟨t', p1'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcKeepKraus, of_apply,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single t (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  have := congrFun (congrFun hWW p1) p1'
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at this
  by_cases h1 : t = t' <;> simp_all [Matrix.one_apply, Prod.ext_iff, @eq_comm _ t' t]

theorem gcIdleKeepKraus_normalized :
    ∑ y, (gcIdleKeepKraus (A := A) y)ᴴ * gcIdleKeepKraus y = 1 := by
  ext ⟨t, p1⟩ ⟨t', p1'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, gcIdleKeepKraus, of_apply,
    apply_ite star, star_zero, star_one, ite_mul, mul_ite, zero_mul, mul_zero, one_mul]
  rw [Finset.sum_eq_single p1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  by_cases h1 : t = t' <;> by_cases h2 : p1 = p1' <;>
    simp_all [Matrix.one_apply, Prod.ext_iff, @eq_comm _ t' t, @eq_comm _ p1' p1]

end KrausUnitary

end NLQC.Papers.GonzalesChitambar

namespace NLQC.Papers.GonzalesChitambar

open Matrix NLQC NLQC.Core
open scoped Kronecker

variable {A S : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype S] [DecidableEq S]

local notation "κ" => ((invSqrtCard A : ℝ) : ℂ)

/-! ### Alice's modes and the round stages -/

/-- Alice's choice in a round, a function of her local record: teleport the data back
after `W` (`pass`), keep it after `W` (`hold`), or, after halting, measure the
received half and apply `F y` to the kept data (`idle`). -/
inductive GCMode (A : Type) [Fintype A] [DecidableEq A]
  | pass (W : unitaryGroup A ℂ)
  | hold (W : unitaryGroup A ℂ)
  | idle (F : A → unitaryGroup A ℂ)

/-- Alice's Kraus operators in a middle round. -/
noncomputable def gcRoundKrausA (E : UnitaryErrorBasis A S) (a₀ : A) :
    GCMode A → (S × A) ⊕ (A × A) → Matrix A (A × (A × A)) ℂ
  | .pass W, .inl o => gcPassKraus (fun a => E.W a * (W : Matrix A A ℂ)) a₀ o
  | .hold W, .inr o => gcHoldKraus (W : Matrix A A ℂ) o
  | .idle F, .inr o => gcIdleKraus (fun y => (F y : Matrix A A ℂ)) o
  | _, _ => 0

theorem gcRoundKrausA_normalized (E : UnitaryErrorBasis A S) (a₀ : A) (m : GCMode A) :
    ∑ o, (gcRoundKrausA E a₀ m o)ᴴ * gcRoundKrausA E a₀ m o = 1 := by
  rw [Fintype.sum_sum_type]
  cases m with
  | pass W =>
    simp only [gcRoundKrausA, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      add_zero]
    exact gcPassKraus_normalized _ (sum_star_errorBasis_mul_apply E W.2) a₀
  | hold W =>
    simp only [gcRoundKrausA, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      zero_add]
    exact gcHoldKraus_normalized W.2
  | idle F =>
    simp only [gcRoundKrausA, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      zero_add]
    exact gcIdleKraus_normalized fun y => (F y).2

/-- Two maximally entangled pairs `Φ_A ⊗ Φ_A`; Alice holds `(p₁, p₂)`, Bob `(q₁, q₂)`. -/
noncomputable def gcPairs (A : Type) [Fintype A] [DecidableEq A] : (A × A) × (A × A) → ℂ :=
  prodResource (maxEntangled A) (maxEntangled A)

theorem isUnitVector_gcPairs : IsUnitVector (gcPairs A) :=
  isUnitVector_prodResource isUnitVector_maxEntangled' isUnitVector_maxEntangled'

/-- **A middle round** of angle doubling: Bob applies `op` (from his record) and
teleports his register to Alice; Alice acts by her mode (from her record). -/
noncomputable def gcRound {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) :
    LabStage SA SB A A A A (A × A) (A × A) ((S × A) ⊕ (A × A)) S where
  resource := gcPairs A
  resource_unit := isUnitVector_gcPairs
  krausA s o := gcRoundKrausA E a₀ (mode s) o
  krausB s b := gcSendKeepKraus (fun b => E.W b * (op s : Matrix A A ℂ)) b
  normalizedA s := gcRoundKrausA_normalized E a₀ (mode s)
  normalizedB s := gcSendKeepKraus_normalized _ (sum_star_errorBasis_mul_apply E (op s).2)

/-- Data at Bob, Alice's register reset to `|a₀⟩`. -/
def gcPassForm {I : Type} (a₀ : A) (k : ℂ) (G : Matrix A I ℂ) : Matrix (A × A) I ℂ :=
  of fun p i => if p.1 = a₀ then k * G p.2 i else 0

/-- Data at Alice, Bob's register the collapsed half `|x⟩`. -/
def gcHoldForm {I : Type} (k : ℂ) (G : Matrix A I ℂ) (x : A) : Matrix (A × A) I ℂ :=
  of fun p i => if p.2 = x then k * G p.1 i else 0

theorem gcRound_branch {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) (s : SA) (s' : SB) (o) (b : S)
    (p q : A × A) :
    (gcRound E a₀ mode op).branch s s' o b p q = ∑ p₁, ∑ p₂,
      gcRoundKrausA E a₀ (mode s) o p.1 (q.1, (p₁, p₂)) *
        (if p.2 = p₂ then (E.W b * (op s' : Matrix A A ℂ)) p₁ q.2 * κ else 0) * κ ^ 2 := by
  rw [LabStage.branch_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  simp only [gcRound, gcSendKeepKraus, gcPairs, prodResource, maxEntangled, of_apply]
  rw [Finset.sum_eq_single p₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single p₂ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  ring

theorem gcRound_branch_pass {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {W : unitaryGroup A ℂ}
    (hm : mode s = .pass W) (s' : SB) (a : S) (t₀ : A) (b : S) :
    (gcRound E a₀ mode op).branch s s' (.inl (a, t₀)) b = of fun p q =>
      if p.1 = a₀ ∧ q.1 = t₀ then
        κ ^ 4 * ((E.W a * (W : Matrix A A ℂ)) * (E.W b * (op s' : Matrix A A ℂ))) p.2 q.2
      else 0 := by
  ext p q
  rw [gcRound_branch]
  simp only [hm, gcRoundKrausA, gcPassKraus, of_apply]
  set M := E.W a * (W : Matrix A A ℂ)
  set N := E.W b * (op s' : Matrix A A ℂ)
  by_cases h : p.1 = a₀ ∧ q.1 = t₀
  · simp only [h, and_self, ite_true]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single p.2 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [ite_true]
    ring
  · simp [h]

theorem gcRound_branch_hold {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {W : unitaryGroup A ℂ}
    (hm : mode s = .hold W) (s' : SB) (x t₀ : A) (b : S) :
    (gcRound E a₀ mode op).branch s s' (.inr (x, t₀)) b = of fun p q =>
      if q.1 = t₀ ∧ p.2 = x then
        κ ^ 3 * ((W : Matrix A A ℂ) * (E.W b * (op s' : Matrix A A ℂ))) p.1 q.2
      else 0 := by
  ext p q
  rw [gcRound_branch]
  simp only [hm, gcRoundKrausA, gcHoldKraus, of_apply]
  set N := E.W b * (op s' : Matrix A A ℂ)
  by_cases h : q.1 = t₀ ∧ p.2 = x
  · obtain ⟨h1, h2⟩ := h
    simp only [h1, h2, true_and, and_self, ite_true]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
    simp only [ite_true]
    ring
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun p₂ _ => ?_
    by_cases h1 : q.1 = t₀
    · by_cases h2 : p₂ = x
      · subst h2
        have : p.2 ≠ p₂ := fun h' => h ⟨h1, h'⟩
        simp [this]
      · simp [h2]
    · simp [h1]

theorem gcRound_branch_idle {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {F : A → unitaryGroup A ℂ}
    (hm : mode s = .idle F) (s' : SB) (y x : A) (b : S) :
    (gcRound E a₀ mode op).branch s s' (.inr (y, x)) b = of fun p q =>
      if p.2 = x then
        κ ^ 3 * ((F y : Matrix A A ℂ) p.1 q.1 * (E.W b * (op s' : Matrix A A ℂ)) y q.2)
      else 0 := by
  ext p q
  rw [gcRound_branch]
  simp only [hm, gcRoundKrausA, gcIdleKraus, of_apply]
  set N := E.W b * (op s' : Matrix A A ℂ)
  rw [Finset.sum_eq_single y (fun z _ hz => Finset.sum_eq_zero fun _ _ => by simp [hz])
    (by simp)]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
  by_cases h : p.2 = x
  · simp only [h, and_self, ite_true]
    ring
  · simp [h]

theorem gcRound_branch_eq_zero {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) (s : SA) (s' : SB) (o) (b : S)
    (h : gcRoundKrausA E a₀ (mode s) o = 0) :
    (gcRound E a₀ mode op).branch s s' o b = 0 := by
  ext p q
  rw [gcRound_branch, h]
  simp

omit [Nonempty A] in
theorem passShape_mul_passForm {I : Type} (a₀ t₀ : A) (c k : ℂ) (P : Matrix A A ℂ)
    (G : Matrix A I ℂ) :
    (of fun (p q : A × A) => if p.1 = a₀ ∧ q.1 = t₀ then c * P p.2 q.2 else 0) *
      gcPassForm a₀ k G = gcPassForm a₀ (k * (if t₀ = a₀ then 1 else 0) * c) (P * G) := by
  ext ⟨t', k'⟩ i
  simp only [Matrix.mul_apply, gcPassForm, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t₀ (fun x _ hx => by simp [hx]) (by simp)]
  by_cases h1 : t' = a₀ <;> by_cases h2 : t₀ = a₀ <;> simp [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty A] in
theorem holdShape_mul_passForm {I : Type} (a₀ t₀ x : A) (c k : ℂ) (P : Matrix A A ℂ)
    (G : Matrix A I ℂ) :
    (of fun (p q : A × A) => if q.1 = t₀ ∧ p.2 = x then c * P p.1 q.2 else 0) *
      gcPassForm a₀ k G = gcHoldForm (k * (if t₀ = a₀ then 1 else 0) * c) (P * G) x := by
  ext ⟨t', k'⟩ i
  simp only [Matrix.mul_apply, gcPassForm, gcHoldForm, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t₀ (fun z _ hz => by simp [hz]) (by simp)]
  by_cases h1 : k' = x <;> by_cases h2 : t₀ = a₀ <;> simp [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty A] in
theorem idleShape_mul_holdForm {I : Type} (x x' : A) (c k : ℂ) (F : Matrix A A ℂ) (n : A → ℂ)
    (G : Matrix A I ℂ) :
    (of fun (p q : A × A) => if p.2 = x' then c * (F p.1 q.1 * n q.2) else 0) *
      gcHoldForm k G x = gcHoldForm (k * c * n x) (F * G) x' := by
  ext ⟨t', k'⟩ i
  simp only [Matrix.mul_apply, gcHoldForm, of_apply, Fintype.sum_prod_type]
  by_cases h1 : k' = x'
  · simp only [h1, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp only [ite_true]
    ring
  · simp [h1]

/-! ### The last round of Step 2: Alice always teleports to Bob -/

/-- Alice's Kraus operators in the last round of Step 2. -/
noncomputable def gcLastSendKrausA (E : UnitaryErrorBasis A S) (a₀ : A) :
    GCMode A → (S × A) ⊕ (A × S) → Matrix A (A × (A × A)) ℂ
  | .pass W, .inl o => gcPassKraus (fun a => E.W a * (W : Matrix A A ℂ)) a₀ o
  | .hold W, .inl o => gcPassKraus (fun a => E.W a * (W : Matrix A A ℂ)) a₀ o
  | .idle F, .inr o => gcIdleSendKraus' (fun y a => E.W a * (F y : Matrix A A ℂ)) a₀ o
  | _, _ => 0

theorem gcLastSendKrausA_normalized (E : UnitaryErrorBasis A S) (a₀ : A) (m : GCMode A) :
    ∑ o, (gcLastSendKrausA E a₀ m o)ᴴ * gcLastSendKrausA E a₀ m o = 1 := by
  rw [Fintype.sum_sum_type]
  cases m with
  | pass W =>
    simp only [gcLastSendKrausA, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      add_zero]
    exact gcPassKraus_normalized _ (sum_star_errorBasis_mul_apply E W.2) a₀
  | hold W =>
    simp only [gcLastSendKrausA, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      add_zero]
    exact gcPassKraus_normalized _ (sum_star_errorBasis_mul_apply E W.2) a₀
  | idle F =>
    simp only [gcLastSendKrausA, conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
      zero_add]
    exact gcIdleSendKraus_normalized a₀ _ fun y => sum_star_errorBasis_mul_apply E (F y).2

/-- **The last round of Step 2**: as a middle round, but Alice always ends by
teleporting the data to Bob (after halting: `T_A`, with the halting subroutine's
last correction). -/
noncomputable def gcLastSend {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) :
    LabStage SA SB A A A A (A × A) (A × A) ((S × A) ⊕ (A × S)) S where
  resource := gcPairs A
  resource_unit := isUnitVector_gcPairs
  krausA s o := gcLastSendKrausA E a₀ (mode s) o
  krausB s b := gcSendKeepKraus (fun b => E.W b * (op s : Matrix A A ℂ)) b
  normalizedA s := gcLastSendKrausA_normalized E a₀ (mode s)
  normalizedB s := gcSendKeepKraus_normalized _ (sum_star_errorBasis_mul_apply E (op s).2)

theorem gcLastSend_branch {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) (s : SA) (s' : SB) (o) (b : S)
    (p q : A × A) :
    (gcLastSend E a₀ mode op).branch s s' o b p q = ∑ p₁, ∑ p₂,
      gcLastSendKrausA E a₀ (mode s) o p.1 (q.1, (p₁, p₂)) *
        (if p.2 = p₂ then (E.W b * (op s' : Matrix A A ℂ)) p₁ q.2 * κ else 0) * κ ^ 2 := by
  rw [LabStage.branch_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  simp only [gcLastSend, gcSendKeepKraus, gcPairs, prodResource, maxEntangled, of_apply]
  rw [Finset.sum_eq_single p₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single p₂ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  ring

theorem gcLastSend_branch_pass {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {W : unitaryGroup A ℂ}
    (hm : mode s = .pass W ∨ mode s = .hold W) (s' : SB) (a : S) (t₀ : A) (b : S) :
    (gcLastSend E a₀ mode op).branch s s' (.inl (a, t₀)) b = of fun p q =>
      if p.1 = a₀ ∧ q.1 = t₀ then
        κ ^ 4 * ((E.W a * (W : Matrix A A ℂ)) * (E.W b * (op s' : Matrix A A ℂ))) p.2 q.2
      else 0 := by
  ext p q
  rw [gcLastSend_branch]
  have hk : gcLastSendKrausA E a₀ (mode s) (.inl (a, t₀)) =
      gcPassKraus (fun a => E.W a * (W : Matrix A A ℂ)) a₀ (a, t₀) := by
    rcases hm with hm | hm <;> rw [hm] <;> rfl
  simp only [hk, gcPassKraus, of_apply]
  set M := E.W a * (W : Matrix A A ℂ)
  set N := E.W b * (op s' : Matrix A A ℂ)
  by_cases h : p.1 = a₀ ∧ q.1 = t₀
  · simp only [h, and_self, ite_true]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_eq_single p.2 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [ite_true]
    ring
  · simp [h]

theorem gcLastSend_branch_idle {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {F : A → unitaryGroup A ℂ}
    (hm : mode s = .idle F) (s' : SB) (y : A) (a b : S) :
    (gcLastSend E a₀ mode op).branch s s' (.inr (y, a)) b = of fun p q =>
      if p.1 = a₀ then
        κ ^ 4 * ((E.W a * (F y : Matrix A A ℂ)) p.2 q.1 *
          (E.W b * (op s' : Matrix A A ℂ)) y q.2)
      else 0 := by
  ext p q
  rw [gcLastSend_branch]
  simp only [hm, gcLastSendKrausA, gcIdleSendKraus', of_apply]
  set M := E.W a * (F y : Matrix A A ℂ)
  set N := E.W b * (op s' : Matrix A A ℂ)
  rw [Finset.sum_eq_single y (fun z _ hz => Finset.sum_eq_zero fun _ _ => by simp [hz])
    (by simp)]
  rw [Finset.sum_eq_single p.2 (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  by_cases h : p.1 = a₀
  · simp only [h, and_self, ite_true]
    ring
  · simp [h]

theorem gcLastSend_branch_eq_zero {SA SB : Type} (E : UnitaryErrorBasis A S) (a₀ : A)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) (s : SA) (s' : SB) (o) (b : S)
    (h : gcLastSendKrausA E a₀ (mode s) o = 0) :
    (gcLastSend E a₀ mode op).branch s s' o b = 0 := by
  ext p q
  rw [gcLastSend_branch, h]
  simp

omit [Nonempty A] in
theorem idleSendShape_mul_holdForm {I : Type} (a₀ x : A) (c k : ℂ) (P : Matrix A A ℂ)
    (n : A → ℂ) (G : Matrix A I ℂ) :
    (of fun (p q : A × A) => if p.1 = a₀ then c * (P p.2 q.1 * n q.2) else 0) *
      gcHoldForm k G x = gcPassForm a₀ (k * c * n x) (P * G) := by
  ext ⟨t', k'⟩ i
  simp only [Matrix.mul_apply, gcHoldForm, gcPassForm, of_apply, Fintype.sum_prod_type]
  by_cases h1 : t' = a₀
  · simp only [h1, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
    simp only [ite_true]
    ring
  · simp [h1]

/-! ### The last half-round of Step 4: Bob teleports, Alice keeps -/

/-- Alice's Kraus operators in the last half-round of Step 4 (one pair). -/
def gcLastKeepKrausA : GCMode A → A → Matrix A (A × A) ℂ
  | .pass W, t₀ => gcKeepKraus (W : Matrix A A ℂ) t₀
  | .hold W, t₀ => gcKeepKraus (W : Matrix A A ℂ) t₀
  | .idle _, y => gcIdleKeepKraus y

omit [Nonempty A] in
theorem gcLastKeepKrausA_normalized (m : GCMode A) :
    ∑ o, (gcLastKeepKrausA m o)ᴴ * gcLastKeepKrausA m o = 1 := by
  cases m with
  | pass W => exact gcKeepKraus_normalized W.2
  | hold W => exact gcKeepKraus_normalized W.2
  | idle F => exact gcIdleKeepKraus_normalized

/-- **The last half-round of Step 4**: Bob applies `op` and teleports both data
qubits to Alice with one pair `Φ_A`; Alice keeps them after `W` (or, after halting,
measures the received half). -/
noncomputable def gcLastKeep {SA SB : Type} (E : UnitaryErrorBasis A S)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) :
    LabStage SA SB A A A Unit A A A S where
  resource := maxEntangled A
  resource_unit := isUnitVector_maxEntangled'
  krausA s o := gcLastKeepKrausA (mode s) o
  krausB s b := gcSendKraus (fun b => E.W b * (op s : Matrix A A ℂ)) b
  normalizedA s := gcLastKeepKrausA_normalized (mode s)
  normalizedB s := gcSendKraus_normalized _ (sum_star_errorBasis_mul_apply E (op s).2)

/-- Data at Alice, nothing at Bob. -/
def gcOutForm {I : Type} (k : ℂ) (G : Matrix A I ℂ) : Matrix (A × Unit) I ℂ :=
  of fun p i => k * G p.1 i

theorem gcLastKeep_branch {SA SB : Type} (E : UnitaryErrorBasis A S)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) (s : SA) (s' : SB) (o : A) (b : S)
    (p : A × Unit) (q : A × A) :
    (gcLastKeep E mode op).branch s s' o b p q = ∑ p₁,
      gcLastKeepKrausA (mode s) o p.1 (q.1, p₁) *
        ((E.W b * (op s' : Matrix A A ℂ)) p₁ q.2 * κ) * κ := by
  rw [LabStage.branch_apply]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  simp only [gcLastKeep, gcSendKraus, maxEntangled, of_apply]
  rw [Finset.sum_eq_single p₁ (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]

theorem gcLastKeep_branch_keep {SA SB : Type} (E : UnitaryErrorBasis A S)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {W : unitaryGroup A ℂ}
    (hm : mode s = .pass W ∨ mode s = .hold W) (s' : SB) (t₀ : A) (b : S) :
    (gcLastKeep E mode op).branch s s' t₀ b = of fun p q =>
      if q.1 = t₀ then
        κ ^ 2 * ((W : Matrix A A ℂ) * (E.W b * (op s' : Matrix A A ℂ))) p.1 q.2
      else 0 := by
  ext p q
  rw [gcLastKeep_branch]
  have hk : gcLastKeepKrausA (mode s) t₀ = gcKeepKraus (W : Matrix A A ℂ) t₀ := by
    rcases hm with hm | hm <;> rw [hm] <;> rfl
  simp only [hk, gcKeepKraus, of_apply]
  set N := E.W b * (op s' : Matrix A A ℂ)
  by_cases h : q.1 = t₀
  · simp only [h, ite_true]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    ring
  · simp [h]

theorem gcLastKeep_branch_idle {SA SB : Type} (E : UnitaryErrorBasis A S)
    (mode : SA → GCMode A) (op : SB → unitaryGroup A ℂ) {s : SA} {F : A → unitaryGroup A ℂ}
    (hm : mode s = .idle F) (s' : SB) (y : A) (b : S) :
    (gcLastKeep E mode op).branch s s' y b = of fun p q =>
      if p.1 = q.1 then κ ^ 2 * (E.W b * (op s' : Matrix A A ℂ)) y q.2 else 0 := by
  ext p q
  rw [gcLastKeep_branch]
  simp only [hm, gcLastKeepKrausA, gcIdleKeepKraus, of_apply]
  set N := E.W b * (op s' : Matrix A A ℂ)
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)]
  by_cases h : p.1 = q.1
  · simp only [h, and_self, ite_true]
    ring
  · simp [h]

omit [Nonempty A] in
theorem keepShape_mul_passForm {I : Type} (a₀ t₀ : A) (c k : ℂ) (P : Matrix A A ℂ)
    (G : Matrix A I ℂ) :
    (of fun (p : A × Unit) (q : A × A) => if q.1 = t₀ then c * P p.1 q.2 else 0) *
      gcPassForm a₀ k G = gcOutForm (k * (if t₀ = a₀ then 1 else 0) * c) (P * G) := by
  ext ⟨t', u⟩ i
  simp only [Matrix.mul_apply, gcPassForm, gcOutForm, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t₀ (fun z _ hz => by simp [hz]) (by simp)]
  by_cases h2 : t₀ = a₀ <;> simp [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

omit [Nonempty A] in
theorem idleKeepShape_mul_holdForm {I : Type} (x : A) (c k : ℂ) (n : A → ℂ)
    (G : Matrix A I ℂ) :
    (of fun (p : A × Unit) (q : A × A) => if p.1 = q.1 then c * n q.2 else 0) *
      gcHoldForm k G x = gcOutForm (k * c * n x) G := by
  ext ⟨t', u⟩ i
  simp only [Matrix.mul_apply, gcHoldForm, gcOutForm, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t' (fun z _ hz => Finset.sum_eq_zero fun _ _ => by
    simp [Ne.symm hz]) (by simp)]
  rw [Finset.sum_eq_single x (fun z _ hz => by simp [hz]) (by simp)]
  simp only [ite_true]
  ring

end NLQC.Papers.GonzalesChitambar
