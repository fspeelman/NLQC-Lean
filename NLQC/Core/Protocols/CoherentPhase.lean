module

public import NLQC.Core.Protocols.CoherentNLQC
public import NLQC.Core.Protocols.QubitBases

@[expose] public section

/-!
# Coherent phases

`cfPhase f = Σ_{x,y} (-1)^{f(x,y)} |x⟩⟨x| ⊗ |y⟩⟨y|` (arXiv:2505.23893v3, `def:coherent_phase`),
written as the controlled family `ctrlU (phaseFam f)` on one-point registers `A' = B' = Unit`.

* `rankOnePhase a b`: an exact protocol for the phase `(-1)^{a(x) ∧ b(y)}` with one Bell pair
  (`implementsUnitary_rankOnePhase`). Alice applies `X^{a(x)}` to her half of the pair and sends
  it; Bob applies `Z^{b(y)}`, then `H`, and sends it; each corrects with `Z` controlled on the
  received qubit and keeps it in the environment.
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

/-- The sign `(-1)^b`. -/
def sgnC (b : Bool) : ℂ := if b then -1 else 1

theorem sgnC_xor (b c : Bool) : sgnC (b ^^ c) = sgnC b * sgnC c := by
  cases b <;> cases c <;> simp [sgnC]

theorem norm_sgnC (b : Bool) : ‖sgnC b‖ = 1 := by cases b <;> simp [sgnC]

/-- A scalar family `c(x, y)` on one-point registers. -/
def scalarFam {X Y : Type} (c : X → Y → ℂ) : X → Y → Matrix (Unit × Unit) (Unit × Unit) ℂ :=
  fun x y => c x y • 1

/-- The phase family `(-1)^{f(x, y)}` on one-point registers. -/
abbrev phaseFam {X Y : Type} (f : X → Y → Bool) : X → Y → Matrix (Unit × Unit) (Unit × Unit) ℂ :=
  scalarFam fun x y => sgnC (f x y)

theorem isIsometry_scalarFam {X Y : Type} {c : X → Y → ℂ} (hc : ∀ x y, ‖c x y‖ = 1) (x : X)
    (y : Y) : IsIsometry (scalarFam c x y) := by
  have h := hc x y
  have e : (starRingEnd ℂ) (c x y) * c x y = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]; norm_num
  ext i j
  simp [scalarFam, Matrix.mul_apply, Matrix.one_apply, e]

/-- **`Cf-PHASE`** (`def:coherent_phase`) with trivial registers `A' = B' = Unit`. -/
abbrev cfPhase {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    Matrix ((X × Unit) × (Y × Unit)) ((X × Unit) × (Y × Unit)) ℂ :=
  ctrlU (phaseFam f)

theorem isIsometry_phaseFam {X Y : Type} (f : X → Y → Bool) (x : X) (y : Y) :
    IsIsometry (phaseFam f x y) :=
  isIsometry_scalarFam (fun x y => norm_sgnC (f x y)) x y

/-- The entries of `NLQC.globalIsometry`. -/
theorem globalIsometry_apply_sum {ιA ιB ρA ρB κA κB μA μB ιA' ιB' εA εB : Type} [Fintype ιA]
    [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype κA] [Fintype κB] [Fintype μA] [Fintype μB]
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq κA] [DecidableEq κB] [DecidableEq μA]
    [DecidableEq μB] (η : ρA × ρB → ℂ) (VA : Matrix (κA × μA) (ιA × ρA) ℂ)
    (VB : Matrix (κB × μB) (ιB × ρB) ℂ) (DA : Matrix (ιA' × εA) (κA × μB) ℂ)
    (DB : Matrix (ιB' × εB) (κB × μA) ℂ) (oA : ιA') (eA : εA) (oB : ιB') (eB : εB) (qA : ιA)
    (qB : ιB) :
    globalIsometry η VA VB DA DB ((oA, eA), (oB, eB)) (qA, qB) =
      ∑ kA : κA, ∑ mB : μB, ∑ kB : κB, ∑ mA : μA, DA (oA, eA) (kA, mB) * DB (oB, eB) (kB, mA) *
        ∑ rA : ρA, ∑ rB : ρB, VA (kA, mA) (qA, rA) * VB (kB, mB) (qB, rB) * η (rA, rB) := by
  rw [globalIsometry_eq, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro kA _
  refine Finset.sum_congr rfl ?_
  intro mB _
  refine Finset.sum_congr rfl ?_
  intro kB _
  refine Finset.sum_congr rfl ?_
  intro mA _
  rw [Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Finset.sum_eq_single (exchangeEquiv κA μA κB μB ((kA, mB), (kB, mA)))]
  · rw [exchangeMatrix_apply, ite_eq_left rfl, one_mul, exchangeEquiv_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, insertResource_apply, Fintype.sum_prod_type]
    congr 1
    rw [Finset.sum_eq_single qA (fun c _ hc => by simp [hc]) (by simp)]
    refine Finset.sum_congr rfl fun rA _ => ?_
    rw [Finset.sum_eq_single qB (fun c _ hc => by simp [hc]) (by simp)]
    simp
  · intro q _ hq
    rw [exchangeMatrix_apply, ite_eq_right (fun h => hq h.symm), zero_mul]
  · simp

namespace ControlledNLQC

/-! ### The rank-one phase with one Bell pair -/

section RankOne

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The Bell pair `(|00⟩ + |11⟩)/√2`. -/
noncomputable def bellRes : Fin 2 × Fin 2 → ℂ :=
  fun r => if r.1 = r.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem isUnitVector_bellRes : IsUnitVector bellRes := by
  have h : Complex.normSq ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.inv_re, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_ofReal, neg_zero, zero_div, mul_zero, add_zero]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  simp [IsUnitVector, bellRes, Fintype.sum_prod_type, Fin.sum_univ_two, h]
  norm_num

/-- Alice's first round: `X^{a(x)}` on her half, sent to Bob. -/
def rankOneEncA (a : X → Bool) : Matrix ((X × Unit) × Fin 2) ((X × Unit) × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ q.2 = p.2 + (if a q.1.1 then 1 else 0) then 1 else 0

/-- Bob's first round: `Z^{b(y)}`, then `H`, on his half, sent to Alice. -/
noncomputable def rankOneEncB (b : Y → Bool) : Matrix ((Y × Unit) × Fin 2) ((Y × Unit) × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then ((Real.sqrt 2)⁻¹ : ℂ) *
    (if b q.1.1 ∧ q.2 = 1 then -1 else 1) * (if p.2 = 1 ∧ q.2 = 1 then -1 else 1) else 0

/-- The second round: `Z^{c}` controlled on the received qubit, which is kept. -/
def rankOneDec {Z : Type} [DecidableEq Z] (c : Z → Bool) :
    Matrix ((Z × Unit) × Fin 2) ((Z × Unit) × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 then (if c q.1.1 ∧ q.2 = 1 then -1 else 1) else 0

theorem isIsometry_rankOneEncA (a : X → Bool) : IsIsometry (rankOneEncA a) := by
  ext ⟨⟨x, u⟩, e⟩ ⟨⟨x', u'⟩, e'⟩
  cases u; cases u'
  simp only [rankOneEncA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_one, star_zero, Prod.mk.injEq,
    and_true, Finset.univ_unique, Finset.sum_singleton]
  by_cases h : x = x'
  · subst h
    cases a x <;> fin_cases e <;> fin_cases e' <;> simp [ite_and]
  · simp [h, Ne.symm h, ite_and]

theorem isIsometry_rankOneEncB (b : Y → Bool) : IsIsometry (rankOneEncB b) := by
  have h := sqrt_two_inv_mul_self
  have hs := star_sqrt_two_inv
  ext ⟨⟨x, u⟩, e⟩ ⟨⟨x', u'⟩, e'⟩
  cases u; cases u'
  simp only [rankOneEncB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, star_mul', hs,
    Prod.mk.injEq, and_true, Finset.univ_unique, Finset.sum_singleton]
  by_cases hq : x = x'
  · subst hq
    cases b x <;> fin_cases e <;> fin_cases e' <;> simp [Fin.sum_univ_two] <;>
      linear_combination 2 * h
  · simp [hq, Ne.symm hq]

theorem isIsometry_rankOneDec {Z : Type} [Fintype Z] [DecidableEq Z] (c : Z → Bool) :
    IsIsometry (rankOneDec c) := by
  ext ⟨⟨x, u⟩, e⟩ ⟨⟨x', u'⟩, e'⟩
  cases u; cases u'
  simp only [rankOneDec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero, Prod.mk.injEq,
    and_true, Finset.univ_unique, Finset.sum_singleton]
  by_cases hq : x = x'
  · subst hq
    cases c x <;> fin_cases e <;> fin_cases e' <;> simp [Fin.sum_univ_two]
  · simp [hq, Ne.symm hq, ite_and]

/-- **The rank-one phase protocol** for `(-1)^{a(x) ∧ b(y)}`, one Bell pair. -/
noncomputable def rankOnePhase (a : X → Bool) (b : Y → Bool) :
    ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit) where
  RA := Fin 2
  RB := Fin 2
  KA := X × Unit
  KB := Y × Unit
  MA := Fin 2
  MB := Fin 2
  EA := Fin 2
  EB := Fin 2
  resource := bellRes
  resource_unit := isUnitVector_bellRes
  encA _ := rankOneEncA a
  encB _ := rankOneEncB b
  decA _ _ := rankOneDec a
  decB _ _ := rankOneDec b
  encA_isometry _ := isIsometry_rankOneEncA a
  encB_isometry _ := isIsometry_rankOneEncB b
  decA_isometry _ _ := isIsometry_rankOneDec a
  decB_isometry _ _ := isIsometry_rankOneDec b

theorem rankOnePhase_resource (a : X → Bool) (b : Y → Bool) :
    (rankOnePhase a b).resource = bellRes := rfl

/-- **The rank-one phase protocol is exact.** -/
theorem channel_rankOnePhase (a : X → Bool) (b : Y → Bool) :
    (rankOnePhase a b).channel () () = adConj (cfPhase fun x y => a x && b y) := by
  have h := sqrt_two_inv_mul_self
  change channelOf (globalIsometryRegrouped bellRes (rankOneEncA a) (rankOneEncB b)
    (rankOneDec a) (rankOneDec b)) = _
  refine channelOf_eq_adConj_of
    (v := fun e : Fin 2 × Fin 2 => (1 / 2 : ℂ) * (if e.1 = 1 ∧ e.2 = 1 then -1 else 1))
    (by simp [Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num) ?_
  rintro ⟨⟨x, u⟩, ⟨y, w⟩⟩ ⟨eA, eB⟩ ⟨⟨x', u'⟩, ⟨y', w'⟩⟩
  cases u; cases w; cases u'; cases w'
  rw [globalIsometryRegrouped, Matrix.submatrix_apply, outputRegroup_apply, id,
    globalIsometry_apply_sum]
  rw [Fintype.sum_eq_single (x, ()) (fun k hk => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp [rankOneDec, Ne.symm hk])]
  rw [Fintype.sum_eq_single eA (fun k hk => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [rankOneDec, Ne.symm hk])]
  rw [Fintype.sum_eq_single (y, ()) (fun k hk => Finset.sum_eq_zero fun _ _ => by
    simp [rankOneDec, Ne.symm hk])]
  rw [Fintype.sum_eq_single eB (fun k hk => by simp [rankOneDec, Ne.symm hk])]
  rw [Fintype.sum_eq_single (eB + if a x' then 1 else 0) (fun r hr =>
    Finset.sum_eq_zero fun _ _ => by simp [rankOneEncA, hr])]
  rw [Fintype.sum_eq_single (eB + if a x' then 1 else 0) (fun r hr => by
    simp [bellRes, Ne.symm hr])]
  simp only [rankOneEncA, rankOneEncB, rankOneDec, bellRes, ctrlU_apply, phaseFam, scalarFam,
    sgnC, Matrix.of_apply, Prod.mk.injEq, and_true, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, smul_eq_mul]
  by_cases hx : x = x' <;> by_cases hy : y = y'
  · subst hx hy
    simp only [and_self, ↓reduceIte, mul_one, one_mul]
    rcases Bool.eq_false_or_eq_true (a x) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b y) with hb | hb <;> fin_cases eA <;> fin_cases eB <;>
      simp [ha, hb] <;> linear_combination h
  all_goals simp [hx, hy]

end RankOne

/-! ### Products of scalar families, `thm:oplusphase` -/

section Compose

variable {X Y X₁ Y₁ X₂ Y₂ : Type} [Fintype X] [Fintype Y] [Fintype X₁] [Fintype Y₁]
  [Fintype X₂] [Fintype Y₂] [DecidableEq X] [DecidableEq Y] [DecidableEq X₁] [DecidableEq Y₁]
  [DecidableEq X₂] [DecidableEq Y₂]

/-- Two scalar-family protocols side by side, one-point registers merged. -/
def scalarPar {X0 Y0 : Type}
    (P : ControlledNLQC X0 Y0 (X₁ × Unit) (Y₁ × Unit) (X₁ × Unit) (Y₁ × Unit))
    (Q : ControlledNLQC X0 Y0 (X₂ × Unit) (Y₂ × Unit) (X₂ × Unit) (Y₂ × Unit)) :
    ControlledNLQC X0 Y0 ((X₁ × X₂) × Unit) ((Y₁ × Y₂) × Unit) ((X₁ × X₂) × Unit)
      ((Y₁ × Y₂) × Unit) :=
  (parCtrl P Q).relabel (Equiv.refl _) (Equiv.refl _) (Equiv.prodUnique Unit Unit)
    (Equiv.prodUnique Unit Unit)

theorem scalarPar_resource {X0 Y0 : Type}
    (P : ControlledNLQC X0 Y0 (X₁ × Unit) (Y₁ × Unit) (X₁ × Unit) (Y₁ × Unit))
    (Q : ControlledNLQC X0 Y0 (X₂ × Unit) (Y₂ × Unit) (X₂ × Unit) (Y₂ × Unit)) :
    (scalarPar P Q).resource = fun r : (P.RA × Q.RA) × (P.RB × Q.RB) =>
      P.resource (r.1.1, r.2.1) * Q.resource (r.1.2, r.2.2) := rfl

theorem _root_.NLQC.Core.ImplementsUnitary.of_eq {QA QB OA OB : Type} [Fintype QA] [Fintype QB]
    [Fintype OA] [Fintype OB] [DecidableEq QA] [DecidableEq QB] [DecidableEq OA]
    [DecidableEq OB] {P : ControlledNLQC Unit Unit QA QB OA OB} {W W' : Matrix (OA × OB) (QA × QB) ℂ}
    {ε : ℝ} (h : ImplementsUnitary P W ε) (e : W = W') : ImplementsUnitary P W' ε := e ▸ h

/-- **Parallel scalar families multiply.** -/
theorem _root_.NLQC.Core.ImplementsUnitary.scalarPar
    {P : ControlledNLQC Unit Unit (X₁ × Unit) (Y₁ × Unit) (X₁ × Unit) (Y₁ × Unit)}
    {Q : ControlledNLQC Unit Unit (X₂ × Unit) (Y₂ × Unit) (X₂ × Unit) (Y₂ × Unit)}
    {c₁ : X₁ → Y₁ → ℂ} {c₂ : X₂ → Y₂ → ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ImplementsUnitary P (ctrlU (scalarFam c₁)) ε₁)
    (h₂ : ImplementsUnitary Q (ctrlU (scalarFam c₂)) ε₂) (hc₁ : ∀ x y, ‖c₁ x y‖ = 1) :
    ImplementsUnitary (scalarPar P Q) (ctrlU (scalarFam fun x y => c₁ x.1 y.1 * c₂ x.2 y.2))
      (ε₁ + ε₂) := by
  refine ((h₁.parCtrl h₂ (isIsometry_scalarFam hc₁)).relabel _ _ _ _).of_eq ?_
  congr 1
  funext x y
  ext i j
  simp [scalarFam, pairKron, Matrix.one_apply, kroneckerMap_apply]

/-- **Products of scalar families** (`thm:oplusphase` for phases): the inputs are copied and
both protocols run on the copies. Resource `η₁ ⊗ η₂`, errors add. -/
def scalarMul [Inhabited X] [Inhabited Y]
    (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (Q : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)) :
    ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit) :=
  (scalarPar P Q).precomp (fun x => (x, x)) (fun y => (y, y)) default default

theorem scalarMul_resource [Inhabited X] [Inhabited Y]
    (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (Q : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)) :
    (scalarMul P Q).resource = fun r : (Unit × (P.RA × Q.RA)) × (Unit × (P.RB × Q.RB)) =>
      P.resource (r.1.2.1, r.2.2.1) * Q.resource (r.1.2.2, r.2.2.2) := by
  funext r
  exact one_mul _

theorem _root_.NLQC.Core.ImplementsUnitary.scalarMul [Inhabited X] [Inhabited Y]
    {P Q : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    {c₁ c₂ : X → Y → ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ImplementsUnitary P (ctrlU (scalarFam c₁)) ε₁)
    (h₂ : ImplementsUnitary Q (ctrlU (scalarFam c₂)) ε₂) (hc₁ : ∀ x y, ‖c₁ x y‖ = 1) :
    ImplementsUnitary (scalarMul P Q) (ctrlU (scalarFam fun x y => c₁ x y * c₂ x y))
      (ε₁ + ε₂) :=
  (h₁.scalarPar h₂ hc₁).precomp _ _ _ _

/-- **`thm:oplusphase`**: `Cf-PHASE` for `f₁` and for `f₂` give `Cf-PHASE` for `f₁ ⊕ f₂` with
resource `η₁ ⊗ η₂` and error `ε₁ + ε₂`. -/
theorem _root_.NLQC.Core.ImplementsUnitary.phaseXor [Inhabited X] [Inhabited Y]
    {P Q : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    {f₁ f₂ : X → Y → Bool} {ε₁ ε₂ : ℝ} (h₁ : ImplementsUnitary P (cfPhase f₁) ε₁)
    (h₂ : ImplementsUnitary Q (cfPhase f₂) ε₂) :
    ImplementsUnitary (scalarMul P Q) (cfPhase fun x y => f₁ x y ^^ f₂ x y) (ε₁ + ε₂) := by
  refine (h₁.scalarMul h₂ fun x y => norm_sgnC _).of_eq ?_
  simp only [cfPhase, phaseFam, sgnC_xor]

theorem resourcePlus_scalarMul [Inhabited X] [Inhabited Y] {RA RB SA SB : Type}
    {η : RA × RB → ℂ} {φ : SA × SB → ℂ} {n m n' m' : ℕ}
    {P Q : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    (hP : ResourcePlus P.resource η n φ m) (hQ : ResourcePlus Q.resource η n' φ m') :
    ResourcePlus (scalarMul P Q).resource η (n + n') φ (m + m') :=
  (hP.prod hQ).congr (Equiv.uniqueProd _ Unit) (Equiv.uniqueProd _ Unit)
    (fun r => congrFun (scalarMul_resource P Q) r)

theorem resourcePlus_rankOnePhase {RA RB : Type} {η : RA × RB → ℂ} (a : X → Bool)
    (b : Y → Bool) : ResourcePlus (rankOnePhase a b).resource η 0 bellRes 1 :=
  ResourcePlus.extra

theorem implementsUnitary_rankOnePhase (a : X → Bool) (b : Y → Bool) :
    ImplementsUnitary (rankOnePhase a b) (cfPhase fun x y => a x && b y) 0 := by
  unfold ImplementsUnitary
  rw [channel_rankOnePhase, diamondError_self]

end Compose

/-! ### `thm:PhaseANDclosure` -/

section AndClosure

variable {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [DecidableEq X]
  [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] [Inhabited X] [Inhabited Y] [Inhabited X']
  [Inhabited Y']

/-- `Cf-PHASE` for `f ∘ (α, β)` times the rank-one phase `a ∧ b`. Resource `η ⊗ Φ⁺`. -/
noncomputable def andCore (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (α : X' → X) (β : Y' → Y) (a : X' → Bool) (b : Y' → Bool) :
    ControlledNLQC Unit Unit (X' × Unit) (Y' × Unit) (X' × Unit) (Y' × Unit) :=
  scalarMul (P.precomp α β default default) (rankOnePhase a b)

theorem _root_.NLQC.Core.ImplementsUnitary.andCore
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    {f : X → Y → Bool} {ε : ℝ} (h : ImplementsUnitary P (cfPhase f) ε) (α : X' → X)
    (β : Y' → Y) (a : X' → Bool) (b : Y' → Bool) :
    ImplementsUnitary (andCore P α β a b) (cfPhase fun x y => f (α x) (β y) ^^ (a x && b y))
      ε := by
  have := (h.precomp α β default default).phaseXor (implementsUnitary_rankOnePhase a b)
  rwa [add_zero] at this

theorem resourcePlus_andCore {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    (h : ResourcePlus P.resource η n bellRes m) (α : X' → X) (β : Y' → Y) (a : X' → Bool)
    (b : Y' → Bool) : ResourcePlus (andCore P α β a b).resource η n bellRes (m + 1) := by
  have := resourcePlus_scalarMul (resourcePlus_precomp h α β default default)
    (resourcePlus_rankOnePhase (η := η) a b)
  rwa [Nat.add_zero] at this

/-- **AND with a bit of Bob** (`thm:PhaseANDclosure`, generalized): `Cf-PHASE` for
`f(α x, β y) ∧ χ(y)` from `Cf-PHASE` for `f`, one extra Bell pair, same error. Uses
`f(α x, β y) ∧ χ(y) = f(α x, χ(y) ? β y : y₀) ⊕ (f(α x, y₀) ∧ ¬χ(y))`. -/
noncomputable def andBob (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (f : X → Y → Bool) (α : X' → X) (β : Y' → Y) (χ : Y' → Bool) :
    ControlledNLQC Unit Unit (X' × Unit) (Y' × Unit) (X' × Unit) (Y' × Unit) :=
  andCore P α (fun y => if χ y then β y else default) (fun x => f (α x) default) (fun y => !χ y)

/-- **AND with a bit of Alice**: `Cf-PHASE` for `f(α x, β y) ∧ χ(x)`. -/
noncomputable def andAlice (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (f : X → Y → Bool) (α : X' → X) (β : Y' → Y) (χ : X' → Bool) :
    ControlledNLQC Unit Unit (X' × Unit) (Y' × Unit) (X' × Unit) (Y' × Unit) :=
  andCore P (fun x => if χ x then α x else default) β (fun x => !χ x) (fun y => f default (β y))

theorem _root_.NLQC.Core.ImplementsUnitary.andBob
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    {f : X → Y → Bool} {ε : ℝ} (h : ImplementsUnitary P (cfPhase f) ε) (α : X' → X)
    (β : Y' → Y) (χ : Y' → Bool) :
    ImplementsUnitary (andBob P f α β χ) (cfPhase fun x y => f (α x) (β y) && χ y) ε := by
  refine (h.andCore _ _ _ _).of_eq ?_
  congr 2
  funext x y
  cases χ y <;> simp

theorem _root_.NLQC.Core.ImplementsUnitary.andAlice
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    {f : X → Y → Bool} {ε : ℝ} (h : ImplementsUnitary P (cfPhase f) ε) (α : X' → X)
    (β : Y' → Y) (χ : X' → Bool) :
    ImplementsUnitary (andAlice P f α β χ) (cfPhase fun x y => f (α x) (β y) && χ x) ε := by
  refine (h.andCore _ _ _ _).of_eq ?_
  congr 2
  funext x y
  cases χ x <;> simp

theorem resourcePlus_andBob {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    (h : ResourcePlus P.resource η n bellRes m) (f : X → Y → Bool) (α : X' → X) (β : Y' → Y)
    (χ : Y' → Bool) : ResourcePlus (andBob P f α β χ).resource η n bellRes (m + 1) :=
  resourcePlus_andCore h _ _ _ _

theorem resourcePlus_andAlice {RA RB : Type} {η : RA × RB → ℂ} {n m : ℕ}
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    (h : ResourcePlus P.resource η n bellRes m) (f : X → Y → Bool) (α : X' → X) (β : Y' → Y)
    (χ : X' → Bool) : ResourcePlus (andAlice P f α β χ).resource η n bellRes (m + 1) :=
  resourcePlus_andCore h _ _ _ _

end AndClosure

/-! ### `thm:phaseclosure`: AND with a function of rank `m` -/

section RankClosure

/-- `⊕_{i < m} h_i(k) ∧ h'_i(ℓ)`: a function of rank at most `m` (`def:rank`). -/
def rankSum {K L : Type} (h : ℕ → K → Bool) (h' : ℕ → L → Bool) : ℕ → K → L → Bool
  | 0, _, _ => false
  | m + 1, k, l => rankSum h h' m k l ^^ (h m k && h' m l)

variable {X Y K L : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X]
  [DecidableEq Y] [DecidableEq K] [DecidableEq L] [Inhabited X] [Inhabited Y] [Inhabited K]
  [Inhabited L]

theorem ctrlU_scalarFam_one {X' Y' : Type} [Fintype X'] [Fintype Y'] [DecidableEq X']
    [DecidableEq Y'] : ctrlU (scalarFam fun (_ : X') (_ : Y') => (1 : ℂ)) = 1 := by
  ext ⟨⟨x, a⟩, ⟨y, b⟩⟩ ⟨⟨x', a'⟩, ⟨y', b'⟩⟩
  simp [ctrlU_apply, scalarFam, Matrix.one_apply, Prod.ext_iff]

theorem implementsUnitary_idProtocol (X' Y' : Type) [Fintype X'] [Fintype Y'] [DecidableEq X']
    [DecidableEq Y'] :
    ImplementsUnitary (idProtocol (X := Unit) (Y := Unit) (X' × Unit) (Y' × Unit))
      (cfPhase fun (_ : X') (_ : Y') => false) 0 := by
  unfold ImplementsUnitary
  have e : cfPhase (fun (_ : X') (_ : Y') => false) = 1 := by
    simp only [cfPhase, phaseFam, sgnC]
    exact ctrlU_scalarFam_one
  rw [channel_idProtocol, e]
  have hid : (LinearMap.id : Matrix ((X' × Unit) × (Y' × Unit)) ((X' × Unit) × (Y' × Unit)) ℂ →ₗ[ℂ]
      Matrix ((X' × Unit) × (Y' × Unit)) ((X' × Unit) × (Y' × Unit)) ℂ) = adConj 1 := by
    ext Z i j; simp
  rw [hid, diamondError_self]

/-- The term `f(x, y) ∧ h_i(k) ∧ h'_i(ℓ)`: two AND closures, two extra Bell pairs. -/
noncomputable def rankTerm (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (f : X → Y → Bool) (hk : K → Bool) (hl : L → Bool) :
    ControlledNLQC Unit Unit ((X × K) × Unit) ((Y × L) × Unit) ((X × K) × Unit) ((Y × L) × Unit) :=
  andBob (andAlice P f Prod.fst Prod.fst fun xk : X × K => hk xk.2)
    (fun (xk : X × K) (yl : Y × L) => f xk.1 yl.1 && hk xk.2) id id fun yl => hl yl.2

/-- **The protocol of `thm:phaseclosure`**: `m` rank terms, combined by `thm:oplusphase`. -/
noncomputable def rankClosure (P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit))
    (f : X → Y → Bool) (h : ℕ → K → Bool) (h' : ℕ → L → Bool) :
    ℕ → ControlledNLQC Unit Unit ((X × K) × Unit) ((Y × L) × Unit) ((X × K) × Unit)
      ((Y × L) × Unit)
  | 0 => idProtocol ((X × K) × Unit) ((Y × L) × Unit)
  | m + 1 => scalarMul (rankClosure P f h h' m) (rankTerm P f (h m) (h' m))

/-- **`thm:phaseclosure`**: from an `ε`-implementation of `Cf-PHASE` for `f`, `m` copies of its
resource and `2m` Bell pairs implement `Cf-PHASE` for `f ∧ g` with `g` of rank `m`, error `mε`. -/
theorem implementsUnitary_rankClosure
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    {f : X → Y → Bool} {ε : ℝ} (hP : ImplementsUnitary P (cfPhase f) ε) (h : ℕ → K → Bool)
    (h' : ℕ → L → Bool) (m : ℕ) :
    ImplementsUnitary (rankClosure P f h h' m)
      (cfPhase fun (xk : X × K) (yl : Y × L) => f xk.1 yl.1 && rankSum h h' m xk.2 yl.2)
      (m * ε) := by
  induction m with
  | zero =>
    simp only [rankClosure, rankSum, Bool.and_false, CharP.cast_eq_zero, zero_mul]
    exact implementsUnitary_idProtocol _ _
  | succ m ih =>
    have ht : ImplementsUnitary (rankTerm P f (h m) (h' m))
        (cfPhase fun (xk : X × K) (yl : Y × L) => (f xk.1 yl.1 && h m xk.2) && h' m yl.2) ε :=
      (hP.andAlice Prod.fst Prod.fst _).andBob id id _
    have e : ((m + 1 : ℕ) : ℝ) * ε = m * ε + ε := by push_cast; ring
    rw [e]
    refine (ih.phaseXor ht).of_eq ?_
    congr 2
    funext xk yl
    simp only [rankSum]
    cases f xk.1 yl.1 <;> simp

theorem resourcePlus_rankClosure {RA RB : Type} {η : RA × RB → ℂ} {n k : ℕ}
    {P : ControlledNLQC Unit Unit (X × Unit) (Y × Unit) (X × Unit) (Y × Unit)}
    (hP : ResourcePlus P.resource η n bellRes k) (f : X → Y → Bool) (h : ℕ → K → Bool)
    (h' : ℕ → L → Bool) (m : ℕ) :
    ResourcePlus (rankClosure P f h h' m).resource η (m * n) bellRes (m * k + 2 * m) := by
  induction m with
  | zero =>
    simp only [zero_mul, mul_zero, add_zero]
    exact ResourcePlus.unit
  | succ m ih =>
    have ht : ResourcePlus (rankTerm P f (h m) (h' m)).resource η n bellRes (k + 1 + 1) :=
      resourcePlus_andBob (resourcePlus_andAlice hP _ _ _ _) _ _ _ _
    have := resourcePlus_scalarMul ih ht
    rw [show (m + 1) * n = m * n + n by ring,
      show (m + 1) * k + 2 * (m + 1) = m * k + 2 * m + (k + 1 + 1) by ring]
    exact this

end RankClosure

end ControlledNLQC

end NLQC.Core
