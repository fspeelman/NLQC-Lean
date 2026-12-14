module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# Weighted sums of keyed lists: sorting and grouping

Kernel-evaluable normal forms for formal sums `Σ_{e ∈ l} f e`. An entry `e` carries a numerical
key `code e`; a fuelled bottom-up merge sort (`KeyedSum.sort`) is a permutation
(`KeyedSum.sort_perm`), and merging adjacent entries with equal keys (`KeyedSum.group`) preserves
the sum whenever the weight `f` is additive along merges (`KeyedSum.sum_map_group`). Two formal
sums whose sorted and grouped forms agree therefore have the same value
(`KeyedSum.sum_map_eq_of_normal_eq`). All functions are structurally recursive, so `decide +kernel`
evaluates them.
-/

namespace NLQC.Math.KeyedSum

variable {E : Type*}

/-- Merge two lists (sorted by `code`), with fuel. -/
def merge (code : E → ℕ) : ℕ → List E → List E → List E
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | k + 1, x :: xs, y :: ys =>
    if code x ≤ code y then x :: merge code k xs (y :: ys) else y :: merge code k (x :: xs) ys

/-- Merge adjacent pairs of lists. -/
def pass (code : E → ℕ) : List (List E) → List (List E)
  | a :: b :: rest => merge code (a.length + b.length) a b :: pass code rest
  | l => l

/-- Iterate `pass` (with fuel) until at most one list is left, then flatten. -/
def rounds (code : E → ℕ) : ℕ → List (List E) → List E
  | 0, ls => ls.flatten
  | _ + 1, [] => []
  | _ + 1, [l] => l
  | k + 1, a :: b :: rest => rounds code k (pass code (a :: b :: rest))

/-- **Bottom-up merge sort** by `code` (`2^24` entries at most are fully sorted; longer lists are
only permuted). -/
def sort (code : E → ℕ) (l : List E) : List E :=
  rounds code 24 (l.map fun e => [e])

theorem merge_perm (code : E → ℕ) :
    ∀ (k : ℕ) (xs ys : List E), (merge code k xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [merge]
  | _ + 1, [], ys => by simp [merge]
  | _ + 1, x :: xs, [] => by simp [merge]
  | k + 1, x :: xs, y :: ys => by
    rw [merge]
    split_ifs
    · exact (merge_perm code k xs (y :: ys)).cons x
    · refine ((merge_perm code k (x :: xs) ys).cons y).trans ?_
      simpa using (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm

theorem pass_perm (code : E → ℕ) :
    ∀ ls : List (List E), (pass code ls).flatten.Perm ls.flatten
  | a :: b :: rest => by
    rw [pass, List.flatten_cons, List.flatten_cons, List.flatten_cons, ← List.append_assoc]
    exact (merge_perm code _ a b).append (pass_perm code rest)
  | [] => by simp [pass]
  | [_] => by simp [pass]

theorem rounds_perm (code : E → ℕ) :
    ∀ (k : ℕ) (ls : List (List E)), (rounds code k ls).Perm ls.flatten
  | 0, ls => by simp [rounds]
  | _ + 1, [] => by simp [rounds]
  | _ + 1, [l] => by simp [rounds]
  | k + 1, a :: b :: rest => by
    rw [rounds]
    exact (rounds_perm code k _).trans (pass_perm code _)

/-- **Sorting is a permutation.** -/
theorem sort_perm (code : E → ℕ) (l : List E) : (sort code l).Perm l := by
  refine (rounds_perm code 24 _).trans ?_
  have : (l.map fun e => [e]).flatten = l := by
    induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  rw [this]

/-- **Merge adjacent entries** for which `same` holds, combining them by `comb`. -/
def group (same : E → E → Bool) (comb : E → E → E) : List E → List E
  | [] => []
  | e :: rest =>
    match group same comb rest with
    | [] => [e]
    | f :: fs => if same e f then comb e f :: fs else e :: f :: fs

/-- **Grouping preserves additive weights.** -/
theorem sum_map_group {M : Type*} [AddCommMonoid M] (same : E → E → Bool) (comb : E → E → E)
    (f : E → M) (hf : ∀ a b, same a b = true → f (comb a b) = f a + f b) :
    ∀ l : List E, ((group same comb l).map f).sum = (l.map f).sum
  | [] => rfl
  | e :: rest => by
    have ih := sum_map_group same comb f hf rest
    simp only [group, List.map_cons, List.sum_cons]
    rcases h : group same comb rest with _ | ⟨g, gs⟩
    · rw [h] at ih
      simp only [List.map_nil, List.sum_nil] at ih
      simp [← ih]
    · rw [h] at ih
      simp only [List.map_cons, List.sum_cons] at ih
      by_cases hs : same e g = true
      · simp only [hs, ite_true, List.map_cons, List.sum_cons, hf e g hs, ← ih, add_assoc]
      · simp only [hs, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, ← ih]

/-- **The normal form**: sort, group, and drop the entries rejected by `keep`. -/
def normal (code : E → ℕ) (same : E → E → Bool) (comb : E → E → E) (keep : E → Bool)
    (l : List E) : List E :=
  (group same comb (sort code l)).filter keep

/-- **The normal form has the same sum**, for weights additive along merges and vanishing on the
dropped entries. -/
theorem sum_map_normal {M : Type*} [AddCommMonoid M] {code : E → ℕ}
    {same : E → E → Bool} {comb : E → E → E} {keep : E → Bool} (f : E → M)
    (hf : ∀ a b, same a b = true → f (comb a b) = f a + f b)
    (hk : ∀ a, keep a = false → f a = 0) (l : List E) :
    ((normal code same comb keep l).map f).sum = (l.map f).sum := by
  have hfilt : ∀ s : List E, ((s.filter keep).map f).sum = (s.map f).sum := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      by_cases ha : keep a = true
      · simp [ha, ih]
      · have : keep a = false := by simpa using ha
        simp [this, ih, hk a this]
  rw [normal, hfilt, sum_map_group same comb f hf]
  exact ((sort_perm code l).map f).sum_eq

/-- **Equal normal forms give equal sums**, for weights additive along merges and vanishing on
the dropped entries. -/
theorem sum_map_eq_of_normal_eq {M : Type*} [AddCommMonoid M] {code : E → ℕ}
    {same : E → E → Bool} {comb : E → E → E} {keep : E → Bool} (f : E → M)
    (hf : ∀ a b, same a b = true → f (comb a b) = f a + f b)
    (hk : ∀ a, keep a = false → f a = 0) {l l' : List E}
    (h : normal code same comb keep l = normal code same comb keep l') :
    (l.map f).sum = (l'.map f).sum := by
  rw [← sum_map_normal f hf hk l, h, sum_map_normal f hf hk l']

end NLQC.Math.KeyedSum
