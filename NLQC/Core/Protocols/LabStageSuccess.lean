module

public import NLQC.Core.Protocols.LabStage
public import NLQC.Core.Channels.KrausMaps
public import NLQC.Core.Protocols.Truncation
public import NLQC.Core.Protocols.FiniteGroupDiagonal

@[expose] public section

/-!
# Heralded LOSCC protocols: exact on success, anything on failure
-/

namespace NLQC.Core

open Matrix NLQC
open scoped Kronecker

/-- **The branches of a stage are a complete Kraus family**, for all contexts. -/
theorem LabStage.sum_branch_gram {cA cB iA iB oA oB ρA ρB σA σB : Type}
    [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
    [DecidableEq ρB] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (c : cA) (d : cB) :
    ∑ x, ∑ y, (P.branch c d x y)ᴴ * P.branch c d x y = 1 := by
  have h : ∀ x y, (P.branch c d x y)ᴴ * P.branch c d x y =
      (insertResource iA iB P.resource)ᴴ *
        (((P.krausA c x)ᴴ * P.krausA c x) ⊗ₖ ((P.krausB d y)ᴴ * P.krausB d y)) *
          insertResource iA iB P.resource := by
    intro x y
    rw [LabStage.branch, conjTranspose_mul, conjTranspose_kronecker, mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  have h1 : (insertResource iA iB P.resource)ᴴ *
      ((∑ x, (P.krausA c x)ᴴ * P.krausA c x) ⊗ₖ (∑ y, (P.krausB d y)ᴴ * P.krausB d y)) *
        insertResource iA iB P.resource = 1 := by
    rw [P.normalizedA, P.normalizedB, one_kronecker_one, Matrix.mul_one]
    exact isIsometry_insertResource P.resource P.resource_unit
  rw [← h1, sum_kronecker, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kronecker_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun y _ => h x y

/-- **Summing out a later stage**: for histories selected by the records of the first stage
only, the total weight of `P.andThen Q` is that of `P`. -/
theorem LabStage.sum_andThen_gram {cA cB iA iB mA mB oA oB ρA ρB σA σB ρA₂ ρB₂ σA₂ σB₂ : Type}
    [Fintype iA] [Fintype iB] [Fintype mA] [Fintype mB] [Fintype oA] [Fintype oB] [Fintype ρA]
    [Fintype ρB] [Fintype σA] [Fintype σB] [Fintype ρA₂] [Fintype ρB₂] [Fintype σA₂]
    [Fintype σB₂] [DecidableEq iA] [DecidableEq iB] [DecidableEq mA] [DecidableEq mB]
    [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA₂] [DecidableEq ρB₂]
    (P : LabStage cA cB iA iB mA mB ρA ρB σA σB)
    (Q : LabStage (cA × σA) (cB × σB) mA mB oA oB ρA₂ ρB₂ σA₂ σB₂) (c : cA) (d : cB)
    (f : σA → σB → Prop) [∀ x y, Decidable (f x y)] :
    ∑ x, ∑ y, (if f x.1 y.1 then ((P.andThen Q).branch c d x y)ᴴ * (P.andThen Q).branch c d x y
      else 0) =
      ∑ x₁, ∑ y₁, (if f x₁ y₁ then (P.branch c d x₁ y₁)ᴴ * P.branch c d x₁ y₁ else 0) := by
  simp only [Fintype.sum_prod_type, LabStage.branch_andThen]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  by_cases h : f x₁ y₁
  · simp only [h, ↓reduceIte, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (Q.branch _ _ _ _)ᴴ, ← Matrix.mul_sum, ← Matrix.sum_mul]
    rw [Q.sum_branch_gram, Matrix.one_mul]
  · simp [h]

/-- **Weighted peeling**: if, for every first-stage record, the selected second-stage histories
have weight `w • 𝟙`, the selected histories of `P.andThen Q` have the weights of `P` times `w`. -/
theorem LabStage.sum_andThen_gram_weighted {cA cB iA iB mA mB oA oB ρA ρB σA σB ρA₂ ρB₂ σA₂
    σB₂ : Type} [Fintype iA] [Fintype iB] [Fintype mA] [Fintype mB] [Fintype oA] [Fintype oB]
    [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB] [Fintype ρA₂] [Fintype ρB₂]
    [Fintype σA₂] [Fintype σB₂] [DecidableEq iA] [DecidableEq iB] [DecidableEq mA]
    [DecidableEq mB] [DecidableEq ρA] [DecidableEq ρB] [DecidableEq ρA₂] [DecidableEq ρB₂]
    (P : LabStage cA cB iA iB mA mB ρA ρB σA σB)
    (Q : LabStage (cA × σA) (cB × σB) mA mB oA oB ρA₂ ρB₂ σA₂ σB₂) (c : cA) (d : cB)
    (S : σA × σA₂ → σB × σB₂ → Prop) [∀ x y, Decidable (S x y)]
    (f : σA → σB → Prop) [∀ x y, Decidable (f x y)]
    (g : σA → σB → σA₂ → σB₂ → Prop) [∀ x y x' y', Decidable (g x y x' y')]
    (hS : ∀ x y, S x y ↔ f x.1 y.1 ∧ g x.1 y.1 x.2 y.2) (v w : σA → σB → ℂ)
    (hw : ∀ x₁ y₁, ∑ x₂, ∑ y₂, (if g x₁ y₁ x₂ y₂ then
      (Q.branch (c, x₁) (d, y₁) x₂ y₂)ᴴ * Q.branch (c, x₁) (d, y₁) x₂ y₂ else 0) =
        w x₁ y₁ • (1 : Matrix (mA × mB) (mA × mB) ℂ)) :
    ∑ x, ∑ y, (if S x y then v x.1 y.1 • (((P.andThen Q).branch c d x y)ᴴ *
      (P.andThen Q).branch c d x y) else 0) =
      ∑ x₁, ∑ y₁, (if f x₁ y₁ then (v x₁ y₁ * w x₁ y₁) •
        ((P.branch c d x₁ y₁)ᴴ * P.branch c d x₁ y₁) else 0) := by
  simp only [Fintype.sum_prod_type, LabStage.branch_andThen]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  by_cases hf : f x₁ y₁
  · have e : ∀ x₂ y₂, (if S (x₁, x₂) (y₁, y₂) then v x₁ y₁ •
        ((Q.branch (c, x₁) (d, y₁) x₂ y₂ * P.branch c d x₁ y₁)ᴴ *
          (Q.branch (c, x₁) (d, y₁) x₂ y₂ * P.branch c d x₁ y₁)) else 0) =
        v x₁ y₁ • ((P.branch c d x₁ y₁)ᴴ * (if g x₁ y₁ x₂ y₂ then
          (Q.branch (c, x₁) (d, y₁) x₂ y₂)ᴴ * Q.branch (c, x₁) (d, y₁) x₂ y₂ else 0) *
            P.branch c d x₁ y₁) := fun x₂ y₂ => by
      by_cases hg : g x₁ y₁ x₂ y₂
      · simp only [(hS (x₁, x₂) (y₁, y₂)).mpr ⟨hf, hg⟩, hg, ↓reduceIte, conjTranspose_mul,
          Matrix.mul_assoc]
      · have : ¬ S (x₁, x₂) (y₁, y₂) := fun h => hg ((hS _ _).mp h).2
        simp [this, hg]
    simp only [e, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hw, hf, ↓reduceIte,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  · have : ∀ x₂ y₂, ¬ S (x₁, x₂) (y₁, y₂) := fun x₂ y₂ h => hf ((hS _ _).mp h).1
    simp [this, hf]

/-- **Complementary weights**: if the histories selected by `p` have weight `f • 𝟙`, the others
have weight `(1 - f) • 𝟙`. -/
theorem LabStage.sum_gram_not {cA cB iA iB oA oB ρA ρB σA σB : Type}
    [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
    [DecidableEq ρB] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (c : cA) (d : cB)
    (p : σA → σB → Prop) [∀ x y, Decidable (p x y)] {f : ℂ}
    (h : ∑ x, ∑ y, (if p x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) =
      f • (1 : Matrix (iA × iB) (iA × iB) ℂ)) :
    ∑ x, ∑ y, (if ¬ p x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) =
      (1 - f) • (1 : Matrix (iA × iB) (iA × iB) ℂ) := by
  have htot := P.sum_branch_gram c d
  have hs : ∀ x y, (P.branch c d x y)ᴴ * P.branch c d x y =
      (if p x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) +
        (if ¬ p x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) := fun x y => by
    by_cases hp : p x y <;> simp [hp]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => hs x y)] at htot
  simp only [Finset.sum_add_distrib, h] at htot
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq' htot

/-- Gram weights pass through an idle register. -/
theorem LabStage.sum_gram_idleA {cA cB iA iB oA oB ρA ρB σA σB : Type}
    [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
    [DecidableEq ρB] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (D : Type) [Fintype D]
    [DecidableEq D] (c : cA) (d : cB) (f : σA → σB → Prop) [∀ x y, Decidable (f x y)] {s : ℂ}
    (h : ∑ x, ∑ y, (if f x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) =
      s • (1 : Matrix (iA × iB) (iA × iB) ℂ)) :
    ∑ x, ∑ y, (if f x y then ((P.idleA D).branch c d x y)ᴴ * (P.idleA D).branch c d x y
      else 0) = s • (1 : Matrix ((D × iA) × iB) ((D × iA) × iB) ℂ) := by
  have hg : ∀ x y, ((P.idleA D).branch c d x y)ᴴ * (P.idleA D).branch c d x y =
      of fun (q q' : (D × iA) × iB) => (if q.1.1 = q'.1.1 then 1 else 0) *
        ((P.branch c d x y)ᴴ * P.branch c d x y) (q.1.2, q.2) (q'.1.2, q'.2) := fun x y => by
    ext ⟨⟨e, a⟩, b⟩ ⟨⟨e', a'⟩, b'⟩
    simp only [LabStage.branch_idleA, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single e (fun x _ hx => by simp [hx]) (by simp)]
    by_cases he : e = e'
    · subst he; simp
    · simp [he]
  ext ⟨⟨e, a⟩, b⟩ ⟨⟨e', a'⟩, b'⟩
  have h' := congrFun (congrFun h (a, b)) (a', b')
  simp only [Matrix.sum_apply] at h'
  have e1 : ∀ x y, (if f x y then ((P.idleA D).branch c d x y)ᴴ * (P.idleA D).branch c d x y
      else 0) ((e, a), b) ((e', a'), b') = (if e = e' then 1 else 0) *
        (if f x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) (a, b) (a', b') :=
    fun x y => by by_cases hf : f x y <;> simp [hf, hg]
  simp only [Matrix.sum_apply, e1, ← Finset.mul_sum, h', Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases he : e = e' <;> simp [he]

/-- Gram weights pass through a relabelling of the registers. -/
theorem LabStage.sum_gram_mapLab {cA cB iA iB oA oB ρA ρB σA σB iA' iB' oA' oB' : Type}
    [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
    [DecidableEq ρB] [Fintype iA'] [Fintype iB'] [Fintype oA'] [Fintype oB'] [DecidableEq iA']
    [DecidableEq iB'] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB)
    (eiA : iA' ≃ iA) (eiB : iB' ≃ iB) (eoA : oA' ≃ oA) (eoB : oB' ≃ oB) (c : cA) (d : cB)
    (f : σA → σB → Prop) [∀ x y, Decidable (f x y)] {s : ℂ}
    (h : ∑ x, ∑ y, (if f x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) =
      s • (1 : Matrix (iA × iB) (iA × iB) ℂ)) :
    ∑ x, ∑ y, (if f x y then ((P.mapLab eiA eiB eoA eoB).branch c d x y)ᴴ *
      (P.mapLab eiA eiB eoA eoB).branch c d x y else 0) =
        s • (1 : Matrix (iA' × iB') (iA' × iB') ℂ) := by
  have e1 : ∀ x y, (if f x y then ((P.mapLab eiA eiB eoA eoB).branch c d x y)ᴴ *
      (P.mapLab eiA eiB eoA eoB).branch c d x y else 0) =
        (if f x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0).submatrix
          (Prod.map eiA eiB) (Prod.map eiA eiB) := fun x y => by
    by_cases hf : f x y
    · simp only [hf, ↓reduceIte, LabStage.branch_mapLab, conjTranspose_submatrix]
      exact submatrix_mul_equiv _ _ _ (Equiv.prodCongr eoA eoB) _
    · simp [hf]
  simp only [e1, ← submatrix_sum, h]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.one_apply, eiA.injective.eq_iff, eiB.injective.eq_iff]

/-- Gram weights pass through exchanging the laboratories. -/
theorem LabStage.sum_gram_swap {cA cB iA iB oA oB ρA ρB σA σB : Type}
    [Fintype iA] [Fintype iB] [Fintype oA] [Fintype oB] [Fintype ρA] [Fintype ρB]
    [Fintype σA] [Fintype σB] [DecidableEq iA] [DecidableEq iB] [DecidableEq ρA]
    [DecidableEq ρB] (P : LabStage cA cB iA iB oA oB ρA ρB σA σB) (c : cA) (d : cB)
    (f : σA → σB → Prop) [∀ x y, Decidable (f x y)] {s : ℂ}
    (h : ∑ x, ∑ y, (if f x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0) =
      s • (1 : Matrix (iA × iB) (iA × iB) ℂ)) :
    ∑ y, ∑ x, (if f x y then (P.swap.branch d c y x)ᴴ * P.swap.branch d c y x else 0) =
      s • (1 : Matrix (iB × iA) (iB × iA) ℂ) := by
  have e1 : ∀ x y, (if f x y then (P.swap.branch d c y x)ᴴ * P.swap.branch d c y x else 0) =
      (if f x y then (P.branch c d x y)ᴴ * P.branch c d x y else 0).submatrix
        (Equiv.prodComm iB iA) (Equiv.prodComm iB iA) := fun x y => by
    by_cases hf : f x y
    · simp only [hf, ↓reduceIte, LabStage.branch_swap, conjTranspose_submatrix]
      exact submatrix_mul_equiv _ _ _ (Equiv.prodComm oB oA) _
    · simp [hf]
  rw [Finset.sum_comm]
  simp only [e1, ← submatrix_sum, h]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.one_apply, and_comm]

section Kraus

variable {K ι κ : Type} [Fintype K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq K]

/-- **A Kraus family of total weight `t`** has diamond norm at most `t`. -/
theorem diamondNorm_krausSum_le_of_gram (A : K → Matrix κ ι ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∑ k, (A k)ᴴ * A k = (t : ℂ) • (1 : Matrix ι ι ℂ)) : diamondNorm (krausSum A) ≤ t := by
  set F : Matrix (κ × K) ι ℂ := of fun p q => A p.2 p.1 q
  have hF : krausSum A = channelOf F := by
    rw [channelOf_eq_krausSum]
    congr 1
  have hFF : Fᴴ * F = (t : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [← hA]
    ext q q'
    simp only [Matrix.mul_apply, conjTranspose_apply, F, of_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hF]
  exact diamondNorm_channelOf_le_of_gram ht hFF

end Kraus

namespace SharedMeasurement

variable {ιA ιB ρA ρB σA σB : Type}
variable [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB] [Fintype σA] [Fintype σB]
variable [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- **Heralded success.** If every successful branch is `c (P_A ⊗ P_B) U` and the successful
branches have total weight `p` (`Σ_{succ} K† K = p 𝟙`), then inverting the byproducts on
success (and doing nothing on failure) gives normalized diamond error `≤ 1 - p`. -/
theorem hasApproxLOSCC_of_success [Nonempty ιA] [Nonempty ιB]
    (M : SharedMeasurement ιA ιB ρA ρB σA σB) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) (S : σA → σB → Prop) [∀ x y, Decidable (S x y)]
    (hS : ∀ x y, S x y → ∃ (c : ℂ) (PA : Matrix ιA ιA ℂ) (PB : Matrix ιB ιB ℂ),
      PA ∈ unitaryGroup ιA ℂ ∧ PB ∈ unitaryGroup ιB ℂ ∧ M.branch x y = c • ((PA ⊗ₖ PB) * U))
    {p : ℝ} (hp : ∑ x, ∑ y, (if S x y then (M.branch x y)ᴴ * M.branch x y else 0) =
      (p : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)) :
    HasApproxLOSCC U (Fintype.card ρA) (1 - p) := by
  classical
  choose c PA PB hPA hPB hB using hS
  set corrA : σA → σB → Matrix ιA ιA ℂ := fun x y => if h : S x y then star (PA x y h) else 1
  set corrB : σA → σB → Matrix ιB ιB ℂ := fun x y => if h : S x y then star (PB x y h) else 1
  have hcA : ∀ x y, corrA x y ∈ unitaryGroup ιA ℂ := fun x y => by
    simp only [corrA]; split_ifs with h
    · exact Unitary.star_mem (hPA x y h)
    · exact one_mem _
  have hcB : ∀ x y, corrB x y ∈ unitaryGroup ιB ℂ := fun x y => by
    simp only [corrB]; split_ifs with h
    · exact Unitary.star_mem (hPB x y h)
    · exact one_mem _
  refine ⟨ρA, ρB, σA, σB, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, M.toProtocol corrA corrB hcA hcB, ?_,
    (hasQuantumFootprint_toProtocol _).mpr (schmidtRank_le_card_left _)⟩
  have hUU : Uᴴ * U = 1 := isIsometry_of_mem_unitaryGroup hU
  -- successful branches
  have hsucc : ∀ x y (h : S x y), (corrA x y ⊗ₖ corrB x y) * M.branch x y = c x y h • U := by
    intro x y h
    simp only [corrA, corrB, h, ↓reduceDIte, hB x y h, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← mul_kronecker_mul, mem_unitaryGroup_iff'.mp (hPA x y h),
      mem_unitaryGroup_iff'.mp (hPB x y h), one_kronecker_one, Matrix.one_mul]
  have hfail : ∀ x y, ¬ S x y → (corrA x y ⊗ₖ corrB x y) * M.branch x y = M.branch x y := by
    intro x y h
    simp only [corrA, corrB, h, ↓reduceDIte, one_kronecker_one, Matrix.one_mul]
  have hgram : ∀ x y (h : S x y), (M.branch x y)ᴴ * M.branch x y =
      ((Complex.normSq (c x y h) : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
    intro x y h
    have hP : (PA x y h ⊗ₖ PB x y h)ᴴ * (PA x y h ⊗ₖ PB x y h) = 1 :=
      (isIsometry_of_mem_unitaryGroup (hPA x y h)).kronecker
        (isIsometry_of_mem_unitaryGroup (hPB x y h))
    rw [hB x y h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (PA x y h ⊗ₖ PB x y h)ᴴ, hP,
      Matrix.one_mul, hUU, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  -- the success weight
  set w : σA → σB → ℝ := fun x y => if h : S x y then Complex.normSq (c x y h) else 0
  have hw : ∑ x, ∑ y, w x y = p := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (ιA × ιB))
    have h := congrFun (congrFun hp i) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h
    have e : ∀ x y, (if S x y then (M.branch x y)ᴴ * M.branch x y else 0) i i = (w x y : ℂ) :=
      fun x y => by
        by_cases h : S x y
        · simp only [h, ↓reduceIte, hgram x y h, w, ↓reduceDIte, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one]
        · simp [h, w]
    simp only [e] at h
    exact_mod_cast h
  -- the failed part
  set A : σA × σB → Matrix (ιA × ιB) (ιA × ιB) ℂ := fun q => if S q.1 q.2 then 0 else
    M.branch q.1 q.2
  have hA : ∑ q, (A q)ᴴ * A q = ((1 - p : ℝ) : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) := by
    have htot := M.sum_conjTranspose_branch_mul_branch
    have hsplit : ∀ x y, (M.branch x y)ᴴ * M.branch x y =
        (if S x y then (M.branch x y)ᴴ * M.branch x y else 0) +
          (A (x, y))ᴴ * A (x, y) := fun x y => by
      by_cases h : S x y
      · simp only [A, h, ↓reduceIte, conjTranspose_zero, Matrix.zero_mul, add_zero]
      · simp only [A, h, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y)] at htot
    simp only [Finset.sum_add_distrib, hp] at htot
    rw [Fintype.sum_prod_type]
    have : ∑ x, ∑ y, (A (x, y))ᴴ * A (x, y) = 1 - (p : ℂ) • 1 := eq_sub_of_add_eq' htot
    rw [this, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hp1 : 0 ≤ 1 - p := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (ιA × ιB))
    have h := congrFun (congrFun hA i) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Matrix.mul_apply, conjTranspose_apply] at h
    have h' := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.re_sum] at h'
    rw [← h']
    refine Finset.sum_nonneg fun q _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hz : adConj (0 : Matrix (ιA × ιB) (ιA × ιB) ℂ) = 0 := by
    ext X i j; simp
  -- the channel
  have hch : (M.toProtocol corrA corrB hcA hcB).operationalChannel =
      (p : ℂ) • adConj U + krausSum A := by
    rw [operationalChannel_toProtocol, krausSum, Fintype.sum_prod_type]
    have e : ∀ x y, adConj ((corrA x y ⊗ₖ corrB x y) * M.branch x y) =
        ((w x y : ℝ) : ℂ) • adConj U + adConj (A (x, y)) := fun x y => by
      by_cases h : S x y
      · simp only [hsucc x y h, adConj_smul, w, ↓reduceDIte, A, h, ↓reduceIte, hz,
          add_zero]
      · simp only [hfail x y h, w, ↓reduceDIte, A, h, ↓reduceIte, Complex.ofReal_zero,
          zero_smul, zero_add]
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [show (∑ x, ∑ y, ((w x y : ℝ) : ℂ)) = (p : ℂ) by rw [← hw]; push_cast; rfl]
  have hK := diamondNorm_krausSum_le_of_gram A hp1 hA
  have hAd : diamondNorm (adConj U) ≤ 1 := diamondNorm_adConj_le_one hUU
  rw [hch, diamondError]
  set t : ℂ := ((1 - p : ℝ) : ℂ) with ht
  have e2 : (p : ℂ) • adConj U + krausSum A - adConj U = krausSum A + (-t) • adConj U := by
    rw [ht]
    ext X i j
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [e2]
  have h3 := diamondNorm_add_le (krausSum A) ((-t) • adConj U)
  rw [diamondNorm_smul, norm_neg, ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hp1] at h3
  nlinarith

end SharedMeasurement

section LabStage

variable {ιA ιB ρA ρB σA σB : Type} [Fintype ιA] [Fintype ιB] [Fintype ρA] [Fintype ρB]
  [Fintype σA] [Fintype σB] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ρA] [DecidableEq ρB]

/-- **Heralded success for a stage, with local unitaries before and after**: if the successful
branches of a context-free stage are `c (P_A ⊗ P_B) U` and have total weight `p`, then
`(V_A ⊗ V_B) U (W_A ⊗ W_B)` has an LOSCC protocol with Schmidt rank `|ρ_A|` and normalized
diamond error `≤ 1 - p`. -/
theorem LabStage.hasApproxLOSCC_local_of_success [Nonempty ιA] [Nonempty ιB]
    (P : LabStage Unit Unit ιA ιB ιA ιB ρA ρB σA σB) {U : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hU : U ∈ unitaryGroup (ιA × ιB) ℂ) (S : σA → σB → Prop) [∀ x y, Decidable (S x y)]
    (hS : ∀ x y, S x y → ∃ (c : ℂ) (PA : Matrix ιA ιA ℂ) (PB : Matrix ιB ιB ℂ),
      PA ∈ unitaryGroup ιA ℂ ∧ PB ∈ unitaryGroup ιB ℂ ∧
        P.branch () () x y = c • ((PA ⊗ₖ PB) * U))
    {p : ℝ} (hp : ∑ x, ∑ y, (if S x y then (P.branch () () x y)ᴴ * P.branch () () x y else 0) =
      (p : ℂ) • (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ))
    {VA WA : Matrix ιA ιA ℂ} {VB WB : Matrix ιB ιB ℂ} (hVA : VA ∈ unitaryGroup ιA ℂ)
    (hVB : VB ∈ unitaryGroup ιB ℂ) (hWA : WA ∈ unitaryGroup ιA ℂ) (hWB : WB ∈ unitaryGroup ιB ℂ) :
    HasApproxLOSCC ((VA ⊗ₖ VB) * U * (WA ⊗ₖ WB)) (Fintype.card ρA) (1 - p) := by
  let Q₀ : LabStage Unit Unit ιA ιB ιA ιB Unit Unit Unit Unit :=
    LabStage.noResource (fun _ _ => WA) (fun _ _ => WB)
      (fun _ => by rw [Fintype.sum_unique, ← star_eq_conjTranspose]
                   exact mem_unitaryGroup_iff'.mp hWA)
      (fun _ => by rw [Fintype.sum_unique, ← star_eq_conjTranspose]
                   exact mem_unitaryGroup_iff'.mp hWB)
  have hV : (VA ⊗ₖ VB) ∈ unitaryGroup (ιA × ιB) ℂ := kronecker_mem_unitaryGroup hVA hVB
  have hW : (WA ⊗ₖ WB) ∈ unitaryGroup (ιA × ιB) ℂ := kronecker_mem_unitaryGroup hWA hWB
  set Q := Q₀.andThen (P.comap Prod.fst Prod.fst)
  have hQ : ∀ x y, Q.branch () () x y = P.branch () () x.2 y.2 * (WA ⊗ₖ WB) := fun x y => by
    rw [LabStage.branch_andThen, LabStage.branch_comap, LabStage.branch_noResource]
  have hcard : Fintype.card (Unit × ρA) = Fintype.card ρA := by simp
  rw [← hcard]
  refine Q.toShared.hasApproxLOSCC_of_success (mul_mem (mul_mem hV hU) hW)
    (fun x y => S x.2 y.2) (fun x y hxy => ?_) ?_
  · obtain ⟨c, PA, PB, hPA, hPB, hc⟩ := hS x.2 y.2 hxy
    refine ⟨c, PA * star VA, PB * star VB, mul_mem hPA (Unitary.star_mem hVA),
      mul_mem hPB (Unitary.star_mem hVB), ?_⟩
    rw [LabStage.branch_toShared, hQ, hc, Matrix.smul_mul]
    congr 1
    have e : (star VA ⊗ₖ star VB) * (VA ⊗ₖ VB) = 1 := by
      rw [← mul_kronecker_mul, mem_unitaryGroup_iff'.mp hVA, mem_unitaryGroup_iff'.mp hVB,
        one_kronecker_one]
    rw [mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star VA ⊗ₖ star VB) (VA ⊗ₖ VB), e, Matrix.one_mul]
  · have hWW : (WA ⊗ₖ WB)ᴴ * (WA ⊗ₖ WB) = 1 :=
      SharedMeasurement.isIsometry_of_mem_unitaryGroup hW
    have e : ∀ x y, (if S x.2 y.2 then (Q.toShared.branch x y)ᴴ * Q.toShared.branch x y
        else 0) = (WA ⊗ₖ WB)ᴴ * (if S x.2 y.2 then (P.branch () () x.2 y.2)ᴴ *
          P.branch () () x.2 y.2 else 0) * (WA ⊗ₖ WB) := fun x y => by
      by_cases h : S x.2 y.2
      · simp only [h, ↓reduceIte, LabStage.branch_toShared, hQ, conjTranspose_mul,
          Matrix.mul_assoc]
      · simp only [h, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]
    simp only [e, Fintype.sum_prod_type, Fintype.sum_unique, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [hp, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hWW]

end LabStage

end NLQC.Core
