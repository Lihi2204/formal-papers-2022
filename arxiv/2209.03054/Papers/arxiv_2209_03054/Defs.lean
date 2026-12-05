module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Hellerstein, Thomas Lidbetter, R. Teal
   Witter, "A Local Search Algorithm for the Min-Sum Submodular Cover Problem",
   arXiv:2209.03054, https://arxiv.org/abs/2209.03054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Min-Sum Submodular Cover: Core Definitions and Local Search Algorithm

This module formalizes the foundational definitions of Lisa Hellerstein, Thomas Lidbetter, and
R. Teal Witter, *A Local Search Algorithm for the Min-Sum Submodular Cover Problem*
(`arXiv:2209.03054`, Sections 1–3):

* Set function properties (`def:properties`, Section 2): monotonicity, submodularity (diminishing
  returns), second-order supermodularity, modularity, and subadditivity, building directly on
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, and `modularSum`.
* The Min-Sum Submodular Cover objective (`eq:mspp`, Section 1) over permutations of `Fin n`,
  including summation-by-parts and the two-term adjacent-swap update identity.
* Move neighbors, insertion pseudo-neighbors, local optimality, and the deterministic local search
  algorithm (`alg:local`, Section 3).

## Main definitions

* `Papers.arxiv_2209_03054.IsPointwiseMonotone`: pointwise monotonicity from Definition 1.
* `Papers.arxiv_2209_03054.IsDiminishingReturns`: diminishing returns from Definition 1.
* `Papers.arxiv_2209_03054.IsSecondOrderSupermodular`: second-order supermodularity from
  Definition 1.
* `Papers.arxiv_2209_03054.IsModular`, `Papers.arxiv_2209_03054.IsSubadditive`: modular and
  subadditive set functions.
* `Papers.arxiv_2209_03054.prefixSet`, `Papers.arxiv_2209_03054.objective`,
  `Papers.arxiv_2209_03054.IsApprox`: prefix sets, objective (`eq:mspp`), and approximation ratio.
* `Papers.arxiv_2209_03054.moveIdx`, `Papers.arxiv_2209_03054.movePerm`,
  `Papers.arxiv_2209_03054.pseudoObjective`: move neighbors and insertion pseudo-neighbors.
* `Papers.arxiv_2209_03054.IsMoveLocalOpt`, `Papers.arxiv_2209_03054.IsInsertionLocalOpt`,
  `Papers.arxiv_2209_03054.localSearchStep`, `Papers.arxiv_2209_03054.localSearch`,
  `Papers.arxiv_2209_03054.LocalSearchConverges`: Algorithm 1 (`alg:local`).

## Main results

* `Papers.arxiv_2209_03054.isPointwiseMonotone_iff_monotone`: equivalence with `Monotone`.
* `Papers.arxiv_2209_03054.isDiminishingReturns_iff`: equivalence with
  `Monotone f ∧ IsSubmodular f`.
* `Papers.arxiv_2209_03054.IsSecondOrderSupermodular.secondDiff_antitone`: subset antitonicity
  of second-order marginal differences.
* `Papers.arxiv_2209_03054.objective_movePerm_le_pseudoObjective`: each move neighbor has
  objective at most that of the corresponding insertion pseudo-neighbor.
* `Papers.arxiv_2209_03054.localSearchStep_eq_self_iff`: fixed-point characterization of local
  optimality in Algorithm 1.
-/

public section

namespace Papers.arxiv_2209_03054

open Cslib.Algorithms.Lean.Submodular

/-! ### Section 2: Set Function Properties (`def:properties`) -/

section SetFunctionProperties

variable {α : Type*} [DecidableEq α]

/-- Pointwise monotonicity from Definition 1 (`def:properties`): adding any element `i ∉ S` does
not decrease `f`. -/
def IsPointwiseMonotone (f : Finset α → ℝ) : Prop :=
  ∀ S : Finset α, ∀ i : α, i ∉ S → f S ≤ f (insert i S)

/-- Diminishing returns (submodularity) from Definition 1 (`def:properties`):
`f(i | S) ≥ f(i | S ∪ {j})` for all `S` and `i, j ∉ S`. -/
def IsDiminishingReturns (f : Finset α → ℝ) : Prop :=
  ∀ S : Finset α, ∀ i : α, i ∉ S → ∀ j : α, j ∉ S →
    marginalGain f (insert j S) i ≤ marginalGain f S i

/-- Second-order supermodularity from Definition 1 (`def:properties`):
`f(i | S) - f(i | S ∪ {j}) ≥ f(i | S ∪ {k}) - f(i | S ∪ {k, j})` for all `S` and `i, j, k ∉ S`. -/
def IsSecondOrderSupermodular (f : Finset α → ℝ) : Prop :=
  ∀ S : Finset α, ∀ i : α, i ∉ S → ∀ j : α, j ∉ S → ∀ k : α, k ∉ S →
    marginalGain f (insert k S) i - marginalGain f (insert j (insert k S)) i ≤
      marginalGain f S i - marginalGain f (insert j S) i

/-- A set function `c` is subadditive (Section 3, Remark after Theorem 3) if
`c(A ∪ B) ≤ c(A) + c(B)` for all `A, B`. -/
def IsSubadditive (c : Finset α → ℝ) : Prop :=
  ∀ A B : Finset α, c (A ∪ B) ≤ c A + c B

/-- Pointwise monotonicity is equivalent to Mathlib's `Monotone` on `Finset α`. -/
theorem isPointwiseMonotone_iff_monotone {f : Finset α → ℝ} :
    IsPointwiseMonotone f ↔ Monotone f := by
  constructor
  · intro hf A B hAB
    have hdiff : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
    rw [← hdiff]
    have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
    generalize B \ A = D at hdisj ⊢
    induction D using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.disjoint_insert_right] at hdisj
      rw [Finset.union_insert]
      exact (ih hdisj.2).trans (hf (A ∪ s) x (by simp [hdisj.1, hx]))
  · intro hmono S i _
    exact hmono (Finset.subset_insert i S)

/-- Definition 1's diminishing-returns condition (allowing `i = j ∉ S`) is equivalent to
monotonicity together with `Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
theorem isDiminishingReturns_iff {f : Finset α → ℝ} :
    IsDiminishingReturns f ↔ Monotone f ∧ IsSubmodular f := by
  constructor
  · intro h
    have hmono : Monotone f := by
      rw [← isPointwiseMonotone_iff_monotone]
      intro S i hi
      have h0 := h S i hi i hi
      rw [marginalGain_of_mem (Finset.mem_insert_self i S)] at h0
      exact sub_nonneg.mp h0
    have hsub : IsSubmodular f := by
      rw [isSubmodular_iff_marginalGain_le]
      intro A B x hAB hxB
      have hdiff : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
      rw [← hdiff] at hxB ⊢
      have hdisj : Disjoint A (B \ A) := Finset.disjoint_sdiff
      generalize B \ A = D at hdisj hxB ⊢
      induction D using Finset.induction with
      | empty => simp
      | insert y s hy ih =>
        rw [Finset.disjoint_insert_right] at hdisj
        rw [Finset.union_insert] at hxB ⊢
        have hxAs : x ∉ A ∪ s := fun hx => hxB (Finset.mem_insert_of_mem hx)
        have hyAs : y ∉ A ∪ s := by simp [hdisj.1, hy]
        exact (h (A ∪ s) x hxAs y hyAs).trans (ih hdisj.2 hxAs)
    exact ⟨hmono, hsub⟩
  · rintro ⟨hmono, hsub⟩ S i _ j _
    exact hsub.marginalGain_le_of_monotone hmono i (Finset.subset_insert j S)

/-- Algebraic symmetry of the second-order marginal difference:
`f(i | S) - f(i | S ∪ {j}) = f(j | S) - f(j | S ∪ {i})`. -/
theorem marginalGain_sub_insert_comm (f : Finset α → ℝ) (S : Finset α) (i j : α) :
    marginalGain f S i - marginalGain f (insert j S) i =
      marginalGain f S j - marginalGain f (insert i S) j := by
  simp only [marginalGain, Finset.insert_comm i j S]
  ring

/-- For a second-order supermodular function `f`, the second-order marginal difference inequality
holds for all `S` and all `i, j, k` without non-membership assumptions. -/
theorem IsSecondOrderSupermodular.secondDiff_insert_le {f : Finset α → ℝ}
    (hsup : IsSecondOrderSupermodular f) (S : Finset α) (i j k : α) :
    marginalGain f (insert k S) i - marginalGain f (insert j (insert k S)) i ≤
      marginalGain f S i - marginalGain f (insert j S) i := by
  by_cases hi : i ∈ S
  · simp [marginalGain_of_mem hi, marginalGain_of_mem (Finset.mem_insert_of_mem hi),
      marginalGain_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))]
  · by_cases hj : j ∈ S
    · have hj1 : insert j S = S := Finset.insert_eq_of_mem hj
      have hj2 : insert j (insert k S) = insert k S :=
        Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hj)
      rw [hj1, hj2, sub_self, sub_self]
    · by_cases hk : k ∈ S
      · rw [Finset.insert_eq_of_mem hk]
      · exact hsup S i hi j hj k hk

/-- For a second-order supermodular function `f`, the second-order marginal difference
`f(i | S) - f(i | S ∪ {j})` is antitone in `S`. -/
theorem IsSecondOrderSupermodular.secondDiff_antitone {f : Finset α → ℝ}
    (hsup : IsSecondOrderSupermodular f) {A B : Finset α} (hAB : A ⊆ B) (i j : α) :
    marginalGain f B i - marginalGain f (insert j B) i ≤
      marginalGain f A i - marginalGain f (insert j A) i := by
  have hdiff : A ∪ (B \ A) = B := Finset.union_sdiff_of_subset hAB
  rw [← hdiff]
  generalize B \ A = D
  induction D using Finset.induction with
  | empty => simp
  | insert k s _ ih =>
    rw [Finset.union_insert]
    exact (hsup.secondDiff_insert_le (A ∪ s) i j k).trans ih

/-- Conversely, antitonicity of second-order marginal differences implies
`IsSecondOrderSupermodular`. -/
theorem isSecondOrderSupermodular_of_secondDiff_antitone {f : Finset α → ℝ}
    (h : ∀ ⦃A B : Finset α⦄, A ⊆ B → ∀ i j : α,
      marginalGain f B i - marginalGain f (insert j B) i ≤
        marginalGain f A i - marginalGain f (insert j A) i) :
    IsSecondOrderSupermodular f :=
  fun S i _ j _ k _ => h (Finset.subset_insert k S) i j

/-- Any subadditive set function with `c ∅ = 0` satisfies `c S ≤ ∑ i ∈ S, c {i}`. -/
theorem IsSubadditive.le_sum_singleton {c : Finset α → ℝ}
    (hc0 : c ∅ = 0) (hsub : IsSubadditive c) (S : Finset α) :
    c S ≤ ∑ i ∈ S, c {i} := by
  induction S using Finset.induction with
  | empty => simp [hc0]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, ← Finset.singleton_union]
    exact (hsub {x} s).trans (add_le_add le_rfl ih)

/-- Elimination lemma for `IsSubadditive`. -/
theorem IsSubadditive.le_add {c : Finset α → ℝ} (hsub : IsSubadditive c) (A B : Finset α) :
    c (A ∪ B) ≤ c A + c B :=
  hsub A B

/-- Introduction lemma for `IsSubadditive`. -/
theorem isSubadditive_iff {c : Finset α → ℝ} :
    IsSubadditive c ↔ ∀ A B : Finset α, c (A ∪ B) ≤ c A + c B :=
  Iff.rfl

end SetFunctionProperties

section ModularFunctions

variable {α : Type*}

/-- A set function `c` is modular (Section 2) if `c(S) = ∑ i ∈ S, c({i})` for all `S`. -/
def IsModular (c : Finset α → ℝ) : Prop :=
  ∀ S : Finset α, c S = ∑ i ∈ S, c {i}

/-- Elimination lemma for `IsModular`. -/
theorem IsModular.eq_sum {c : Finset α → ℝ} (hc : IsModular c) (S : Finset α) :
    c S = ∑ i ∈ S, c {i} :=
  hc S

/-- A modular function equals `modularSum (fun i ↦ c {i})`. -/
theorem isModular_iff_eq_modularSum {c : Finset α → ℝ} :
    IsModular c ↔ c = modularSum (fun i => c {i}) := by
  constructor
  · intro hc
    funext S
    exact hc S
  · intro hc S
    rw [hc]
    simp [modularSum]

/-- Every modular set function is normalized: `c ∅ = 0`. -/
theorem IsModular.map_empty {c : Finset α → ℝ} (hc : IsModular c) : c ∅ = 0 := by
  simpa using hc ∅

/-- Modular insertion formula for `x ∉ S`: `c (insert x S) = c {x} + c S`. -/
theorem IsModular.insert_of_notMem [DecidableEq α] {c : Finset α → ℝ} (hc : IsModular c)
    {S : Finset α} {x : α} (hx : x ∉ S) :
    c (insert x S) = c {x} + c S := by
  rw [hc (insert x S), Finset.sum_insert hx, hc S]

/-- A modular set function with nonnegative singleton values is monotone. -/
theorem IsModular.monotone {c : Finset α → ℝ} (hc : IsModular c)
    (hc_nonneg : ∀ i : α, 0 ≤ c {i}) : Monotone c := by
  rw [isModular_iff_eq_modularSum.mp hc]
  exact monotone_modularSum hc_nonneg

/-- A modular set function with nonnegative values on all sets is monotone. -/
theorem IsModular.monotone_of_nonneg {c : Finset α → ℝ} (hc : IsModular c)
    (hc_nonneg : ∀ S : Finset α, 0 ≤ c S) : Monotone c :=
  hc.monotone (fun i => hc_nonneg {i})

/-- A modular set function with nonnegative singleton values is subadditive. -/
theorem IsModular.subadditive [DecidableEq α] {c : Finset α → ℝ} (hc : IsModular c)
    (hc_nonneg : ∀ i : α, 0 ≤ c {i}) : IsSubadditive c := by
  intro A B
  rw [hc (A ∪ B), hc A, hc B]
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun i => c {i})
  have hnonneg : 0 ≤ ∑ i ∈ A ∩ B, c {i} := Finset.sum_nonneg fun i _ => hc_nonneg i
  linarith

/-- `modularSum w` is modular. -/
theorem isModular_modularSum (w : α → ℝ) : IsModular (modularSum w) := by
  intro S
  simp [modularSum]

end ModularFunctions

/-! ### Section 1: Prefix Sets, Objective Function (`eq:mspp`), and Approximation Ratio -/

section Objective

variable {n : ℕ}

/-- `prefixSet π k` is the set of the first `k` elements of permutation `π`
(`{π(0), ..., π(k - 1)}` in 0-indexed coordinates). -/
def prefixSet (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun r : Fin n => r.1 < k).image π

/-- Membership characterization of `prefixSet`. -/
theorem mem_prefixSet_iff (π : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ prefixSet π k ↔ (π.symm x).1 < k := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro hx
    exact ⟨π.symm x, hx, by simp⟩

@[simp]
theorem prefixSet_zero (π : Equiv.Perm (Fin n)) : prefixSet π 0 = ∅ := by
  ext x
  simp [mem_prefixSet_iff]

/-- Adding the `k`-th element (`0`-indexed) extends `prefixSet π k` to `prefixSet π (k + 1)`. -/
theorem prefixSet_succ (π : Equiv.Perm (Fin n)) (k : Fin n) :
    prefixSet π (k.1 + 1) = insert (π k) (prefixSet π k.1) := by
  ext x
  simp only [mem_prefixSet_iff, Finset.mem_insert, Nat.lt_succ_iff]
  constructor
  · intro hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact Or.inr hlt
    · left
      have hsymm : π.symm x = k := Fin.ext heq
      rw [← hsymm, Equiv.apply_symm_apply]
  · rintro (rfl | hlt)
    · simp
    · exact le_of_lt hlt

/-- The element at position `k` does not appear in `prefixSet π k`. -/
theorem apply_notMem_prefixSet (π : Equiv.Perm (Fin n)) (k : Fin n) :
    π k ∉ prefixSet π k.1 := by
  simp [mem_prefixSet_iff]

/-- Every element at position `j < k` belongs to `prefixSet π k`. -/
theorem apply_mem_prefixSet_of_lt (π : Equiv.Perm (Fin n)) {j : Fin n} {k : ℕ}
    (hjk : j.1 < k) : π j ∈ prefixSet π k := by
  simpa [mem_prefixSet_iff] using hjk

/-- `prefixSet π` is monotone in the prefix length. -/
theorem prefixSet_mono (π : Equiv.Perm (Fin n)) {a b : ℕ} (hab : a ≤ b) :
    prefixSet π a ⊆ prefixSet π b := by
  intro x hx
  rw [mem_prefixSet_iff] at hx ⊢
  exact lt_of_lt_of_le hx hab

/-- After `n` steps, the prefix set is the entire ground set `Finset.univ`. -/
theorem prefixSet_eq_univ (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : n ≤ k) :
    prefixSet π k = Finset.univ := by
  ext x
  simp [mem_prefixSet_iff, lt_of_lt_of_le (π.symm x).2 hk]

/-- The cardinality of `prefixSet π k` is `min k n`. -/
theorem card_prefixSet (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (prefixSet π k).card = min k n := by
  induction k with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < n
    · have hsucc := prefixSet_succ π ⟨m, hm⟩
      rw [hsucc, Finset.card_insert_of_notMem (apply_notMem_prefixSet π ⟨m, hm⟩), ih]
      omega
    · have h1 : prefixSet π (m + 1) = Finset.univ := prefixSet_eq_univ π (by omega)
      rw [h1, Finset.card_univ, Fintype.card_fin]
      omega

/-- The Min-Sum Submodular Cover objective function (`eq:mspp`):
`∑_{i=1}^n c(S_i) (u(S_i) - u(S_{i-1}))`, indexed over `i : Fin n` with `S_i = prefixSet π i`. -/
def objective (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, c (prefixSet π (i.1 + 1)) * marginalGain u (prefixSet π i.1) (π i)

/-- Rewriting `objective` directly with `marginalGain`. -/
theorem objective_eq_sum_marginalGain (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    objective u c π =
      ∑ i : Fin n, c (prefixSet π (i.1 + 1)) * marginalGain u (prefixSet π i.1) (π i) := by
  unfold objective
  rfl

/-- Splitting `objective` at position `j : Fin n`. -/
theorem objective_split_at (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    objective u c π =
      (∑ r : Fin n with r.1 < j.1,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) +
      (∑ r : Fin n with j.1 ≤ r.1,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) := by
  rw [objective_eq_sum_marginalGain,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j.1)]
  congr 1
  exact Finset.sum_congr (by ext r; simp [not_lt]) fun _ _ => rfl

/-- Rewriting `objective` directly with `u (S_{i+1}) - u (S_i)`. -/
theorem objective_eq_sum_sub (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    objective u c π =
      ∑ i : Fin n, c (prefixSet π (i.1 + 1)) *
        (u (prefixSet π (i.1 + 1)) - u (prefixSet π i.1)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [marginalGain, ← prefixSet_succ π i]

/-- For monotone `u` and nonnegative `c`, the objective is nonnegative. -/
theorem objective_nonneg {u c : Finset (Fin n) → ℝ}
    (hu : Monotone u) (hc : ∀ S, 0 ≤ c S) (π : Equiv.Perm (Fin n)) :
    0 ≤ objective u c π :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hc _) (marginalGain_nonneg_of_monotone hu _ _)

/-- Telescoping sum of differences `∑_{i=a}^{b-1} (g (i + 1) - g i) = g b - g a`. -/
theorem sum_range_sub_eq {g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (g (i + 1) - g i) = g b - g a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a ≤ m := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hle, ih hle]
      ring

/-- Summation by parts on any finite chain of length `n` with `A 0 = 0`:
`∑_{i : Fin n} A(i + 1) (B(i + 1) - B(i)) = ∑_{j : Fin n} (A(j + 1) - A(j)) (B(n) - B(j))`. -/
theorem sum_chain_summation_by_parts (A B : ℕ → ℝ) (hA0 : A 0 = 0) :
    ∑ i : Fin n, A (i.1 + 1) * (B (i.1 + 1) - B i.1) =
      ∑ j : Fin n, (A (j.1 + 1) - A j.1) * (B n - B j.1) := by
  have h1 : ∀ i : Fin n, A (i.1 + 1) =
      ∑ j : Fin n with j.1 ≤ i.1, (A (j.1 + 1) - A j.1) := by
    intro i
    have hfin : ∑ j : Fin n with j.1 ≤ i.1, (A (j.1 + 1) - A j.1) =
        ∑ k ∈ Finset.Ico 0 (i.1 + 1), (A (k + 1) - A k) := by
      refine Finset.sum_nbij (fun j => j.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Ico]
        omega
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro _ _
        rfl
    rw [hfin, sum_range_sub_eq (Nat.zero_le _), hA0, sub_zero]
  have h2 : ∀ j : Fin n, B n - B j.1 =
      ∑ i : Fin n with j.1 ≤ i.1, (B (i.1 + 1) - B i.1) := by
    intro j
    have hfin : ∑ i : Fin n with j.1 ≤ i.1, (B (i.1 + 1) - B i.1) =
        ∑ k ∈ Finset.Ico j.1 n, (B (k + 1) - B k) := by
      refine Finset.sum_nbij (fun i => i.1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_Ico]
        exact ⟨hi, i.2⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk.1
      · intro _ _
        rfl
    rw [hfin, sum_range_sub_eq (le_of_lt j.2)]
  calc
    ∑ i : Fin n, A (i.1 + 1) * (B (i.1 + 1) - B i.1)
        = ∑ i : Fin n, (∑ j : Fin n with j.1 ≤ i.1, (A (j.1 + 1) - A j.1)) *
            (B (i.1 + 1) - B i.1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [h1 i]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (if j.1 ≤ i.1 then (A (j.1 + 1) - A j.1) * (B (i.1 + 1) - B i.1) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ j : Fin n, ∑ i : Fin n,
          (if j.1 ≤ i.1 then (A (j.1 + 1) - A j.1) * (B (i.1 + 1) - B i.1) else 0) :=
          Finset.sum_comm
    _ = ∑ j : Fin n, (A (j.1 + 1) - A j.1) *
          (∑ i : Fin n with j.1 ≤ i.1, (B (i.1 + 1) - B i.1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    _ = ∑ j : Fin n, (A (j.1 + 1) - A j.1) * (B n - B j.1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← h2 j]

/-- Summation-by-parts form of `objective` when `c ∅ = 0`:
`objective u c π = ∑ j, (c (S_{j+1}) - c (S_j)) * (u (univ) - u (S_j))`. -/
theorem objective_summation_by_parts {u c : Finset (Fin n) → ℝ} (hc0 : c ∅ = 0)
    (π : Equiv.Perm (Fin n)) :
    objective u c π =
      ∑ j : Fin n, (c (prefixSet π (j.1 + 1)) - c (prefixSet π j.1)) *
        (u Finset.univ - u (prefixSet π j.1)) := by
  rw [objective_eq_sum_sub]
  have h := sum_chain_summation_by_parts (n := n)
    (fun k => c (prefixSet π k)) (fun k => u (prefixSet π k)) (by simp [hc0])
  simpa [prefixSet_eq_univ π le_rfl] using h

/-- Swapping two adjacent positions `k` and `k + 1` changes `prefixSet` only at index `k + 1`. -/
theorem prefixSet_swap_adjacent (π : Equiv.Perm (Fin n))
    (k k1 : Fin n) (hk : k1.1 = k.1 + 1) (m : ℕ) (hm : m ≠ k.1 + 1) :
    prefixSet ((Equiv.swap k k1).trans π) m = prefixSet π m := by
  ext x
  simp only [mem_prefixSet_iff, Equiv.symm_trans_apply, Equiv.symm_swap]
  set r := π.symm x
  by_cases hrk : r = k
  · subst hrk
    rw [Equiv.swap_apply_left]
    omega
  · by_cases hrk1 : r = k1
    · subst hrk1
      rw [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hrk hrk1]

/-- Two-term incremental update formula for adjacent permutations (Proof of Theorem 2):
swapping adjacent positions `k` and `k + 1` changes only the `k`-th and `(k + 1)`-th terms of the
objective sum. -/
theorem objective_swap_adjacent (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n))
    (k k1 : Fin n) (hk : k1.1 = k.1 + 1) :
    objective u c ((Equiv.swap k k1).trans π) - objective u c π =
      (c (prefixSet ((Equiv.swap k k1).trans π) (k.1 + 1)) *
        (u (prefixSet ((Equiv.swap k k1).trans π) (k.1 + 1)) - u (prefixSet π k.1)) +
       c (prefixSet π (k1.1 + 1)) *
        (u (prefixSet π (k1.1 + 1)) - u (prefixSet ((Equiv.swap k k1).trans π) (k.1 + 1)))) -
      (c (prefixSet π (k.1 + 1)) * (u (prefixSet π (k.1 + 1)) - u (prefixSet π k.1)) +
       c (prefixSet π (k1.1 + 1)) * (u (prefixSet π (k1.1 + 1)) - u (prefixSet π k1.1))) := by
  set π' := (Equiv.swap k k1).trans π
  rw [objective_eq_sum_sub, objective_eq_sum_sub, ← Finset.sum_sub_distrib]
  have hne : k ≠ k1 := fun h => by have := congrArg Fin.val h; omega
  have hother : ∀ i ∈ Finset.univ, i ∉ ({k, k1} : Finset (Fin n)) →
      c (prefixSet π' (i.1 + 1)) * (u (prefixSet π' (i.1 + 1)) - u (prefixSet π' i.1)) -
      c (prefixSet π (i.1 + 1)) * (u (prefixSet π (i.1 + 1)) - u (prefixSet π i.1)) = 0 := by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h1 : i.1 + 1 ≠ k.1 + 1 := fun h => hi.1 (Fin.ext (by omega))
    have h2 : i.1 ≠ k.1 + 1 := fun h => hi.2 (Fin.ext (by omega))
    rw [prefixSet_swap_adjacent π k k1 hk (i.1 + 1) h1,
      prefixSet_swap_adjacent π k k1 hk i.1 h2, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ {k, k1}) hother,
    Finset.sum_pair hne]
  have hk0 : prefixSet π' k.1 = prefixSet π k.1 :=
    prefixSet_swap_adjacent π k k1 hk k.1 (by omega)
  have hk2 : prefixSet π' (k1.1 + 1) = prefixSet π (k1.1 + 1) :=
    prefixSet_swap_adjacent π k k1 hk (k1.1 + 1) (by omega)
  rw [hk0, hk2, hk]
  ring

/-- A permutation `π` is an `M`-approximation to Min-Sum Submodular Cover if its objective value
is at most `M` times the objective value of every permutation `σ`. -/
def IsApprox (u c : Finset (Fin n) → ℝ) (M : ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), objective u c π ≤ M * objective u c σ

/-- Characterization of `IsApprox`. -/
theorem isApprox_iff {u c : Finset (Fin n) → ℝ} {M : ℝ} {π : Equiv.Perm (Fin n)} :
    IsApprox u c M π ↔ ∀ σ : Equiv.Perm (Fin n), objective u c π ≤ M * objective u c σ :=
  Iff.rfl

/-- Elimination lemma for `IsApprox`. -/
theorem IsApprox.le {u c : Finset (Fin n) → ℝ} {M : ℝ} {π : Equiv.Perm (Fin n)}
    (h : IsApprox u c M π) (σ : Equiv.Perm (Fin n)) :
    objective u c π ≤ M * objective u c σ :=
  h σ

/-- Monotonicity of `IsApprox` in the approximation factor `M` when the objective is nonnegative. -/
theorem IsApprox.mono {u c : Finset (Fin n) → ℝ} {M₁ M₂ : ℝ} {π : Equiv.Perm (Fin n)}
    (h : IsApprox u c M₁ π) (hM : M₁ ≤ M₂) (hu : Monotone u) (hc : ∀ S, 0 ≤ c S) :
    IsApprox u c M₂ π :=
  fun σ => (h σ).trans (mul_le_mul_of_nonneg_right hM (objective_nonneg hu hc σ))

/-- Any permutation with objective at most that of an `M`-approximation is also an
`M`-approximation. -/
theorem IsApprox.of_objective_le {u c : Finset (Fin n) → ℝ} {M : ℝ}
    {π₁ π₂ : Equiv.Perm (Fin n)} (h : IsApprox u c M π₁)
    (hle : objective u c π₂ ≤ objective u c π₁) :
    IsApprox u c M π₂ :=
  fun σ => hle.trans (h σ)

end Objective

/-! ### Section 3: Move Neighbors, Insertion Pseudo-Neighbors, and Algorithm 1 (`alg:local`) -/

section LocalSearch

variable {n : ℕ}

/-- Position-reindexing function moving the element at position `i` to position `j`:
for `k : Fin n`, `moveIdxFun i j k` is the old position whose element lands at new position `k`. -/
private def moveIdxFun (i j k : Fin n) : Fin n :=
  if j.1 ≤ i.1 then
    if k.1 = j.1 then i
    else if _ : j.1 < k.1 ∧ k.1 ≤ i.1 then ⟨k.1 - 1, by omega⟩
    else k
  else
    if k.1 = j.1 then i
    else if _ : i.1 ≤ k.1 ∧ k.1 < j.1 then ⟨k.1 + 1, by omega⟩
    else k

private theorem moveIdxFun_val (i j k : Fin n) :
    (moveIdxFun i j k).1 =
      if j.1 ≤ i.1 then
        if k.1 = j.1 then i.1
        else if j.1 < k.1 ∧ k.1 ≤ i.1 then k.1 - 1
        else k.1
      else
        if k.1 = j.1 then i.1
        else if i.1 ≤ k.1 ∧ k.1 < j.1 then k.1 + 1
        else k.1 := by
  unfold moveIdxFun
  split_ifs <;> rfl

private theorem moveIdxFun_left_inv (i j k : Fin n) :
    moveIdxFun j i (moveIdxFun i j k) = k := by
  apply Fin.ext
  rw [moveIdxFun_val, moveIdxFun_val]
  split_ifs <;> omega

/-- The index permutation moving position `i` to position `j`. -/
def moveIdx (i j : Fin n) : Equiv.Perm (Fin n) where
  toFun := moveIdxFun i j
  invFun := moveIdxFun j i
  left_inv := moveIdxFun_left_inv i j
  right_inv := moveIdxFun_left_inv j i

/-- `movePerm π i j` is the neighbor of `π` obtained by removing the element in position `i`
and reinserting it in position `j` (Section 3, `alg:local`). -/
def movePerm (π : Equiv.Perm (Fin n)) (i j : Fin n) : Equiv.Perm (Fin n) :=
  (moveIdx i j).trans π

@[simp]
theorem movePerm_self (π : Equiv.Perm (Fin n)) (i : Fin n) : movePerm π i i = π := by
  ext k
  have h : moveIdx i i k = k := by
    apply Fin.ext
    change (moveIdxFun i i k).1 = k.1
    rw [moveIdxFun_val]
    split_ifs <;> omega
  simp [movePerm, h]

/-- Value of `movePerm π i j` when `j < i`. -/
theorem movePerm_apply_of_lt (π : Equiv.Perm (Fin n)) {i j : Fin n} (hji : j < i) (k : Fin n) :
    movePerm π i j k =
      if k.1 = j.1 then π i
      else if j.1 < k.1 ∧ k.1 ≤ i.1 then π ⟨k.1 - 1, by omega⟩
      else π k := by
  have hle : j.1 ≤ i.1 := le_of_lt (Fin.lt_def.mp hji)
  simp only [movePerm, Equiv.trans_apply, moveIdx, Equiv.coe_fn_mk, moveIdxFun, hle, ↓reduceIte]
  split_ifs <;> rfl

/-- Prefix sets of `movePerm π i j` for `j < i` and `r ≤ j`. -/
theorem prefixSet_movePerm_le (π : Equiv.Perm (Fin n)) {i j : Fin n} (hji : j < i)
    {r : ℕ} (hr : r ≤ j.1) :
    prefixSet (movePerm π i j) r = prefixSet π r := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hkr, rfl⟩
    refine ⟨k, hkr, ?_⟩
    rw [movePerm_apply_of_lt π hji]
    split_ifs <;> [omega; omega; rfl]
  · rintro ⟨k, hkr, rfl⟩
    refine ⟨k, hkr, ?_⟩
    rw [movePerm_apply_of_lt π hji]
    split_ifs <;> [omega; omega; rfl]

/-- Prefix sets of `movePerm π i j` for `j < i` and `j < r ≤ i`. -/
theorem prefixSet_movePerm_between (π : Equiv.Perm (Fin n)) {i j : Fin n} (hji : j < i)
    {r : ℕ} (hjr : j.1 < r) (hri : r ≤ i.1) :
    prefixSet (movePerm π i j) r = insert (π i) (prefixSet π (r - 1)) := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨k, hkr, rfl⟩
    rw [movePerm_apply_of_lt π hji]
    split_ifs with h1 h2
    · exact Or.inl rfl
    · right
      exact ⟨⟨k.1 - 1, by omega⟩, by dsimp; omega, rfl⟩
    · right
      exact ⟨k, by omega, rfl⟩
  · rintro (rfl | ⟨k, hkr, rfl⟩)
    · refine ⟨j, hjr, ?_⟩
      rw [movePerm_apply_of_lt π hji]
      simp
    · by_cases hkj : k.1 < j.1
      · refine ⟨k, by omega, ?_⟩
        rw [movePerm_apply_of_lt π hji]
        split_ifs <;> [omega; omega; rfl]
      · refine ⟨⟨k.1 + 1, by omega⟩, by dsimp; omega, ?_⟩
        rw [movePerm_apply_of_lt π hji]
        dsimp only
        split_ifs
        · omega
        · simp
        · omega

/-- Prefix sets of `movePerm π i j` for `j < i` and `i < r`. -/
theorem prefixSet_movePerm_gt (π : Equiv.Perm (Fin n)) {i j : Fin n} (hji : j < i)
    {r : ℕ} (hir : i.1 < r) :
    prefixSet (movePerm π i j) r = prefixSet π r := by
  have hji' : j.1 < i.1 := Fin.lt_def.mp hji
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hkr, rfl⟩
    rw [movePerm_apply_of_lt π hji]
    split_ifs with h1 h2
    · exact ⟨i, hir, rfl⟩
    · exact ⟨⟨k.1 - 1, by omega⟩, by dsimp; omega, rfl⟩
    · exact ⟨k, hkr, rfl⟩
  · rintro ⟨k, hkr, rfl⟩
    by_cases hki : k.1 = i.1
    · refine ⟨j, by omega, ?_⟩
      rw [movePerm_apply_of_lt π hji]
      simp [Fin.ext hki]
    · by_cases hkj : k.1 < j.1
      · refine ⟨k, hkr, ?_⟩
        rw [movePerm_apply_of_lt π hji]
        split_ifs <;> [omega; omega; rfl]
      · by_cases hlt : k.1 < i.1
        · refine ⟨⟨k.1 + 1, by omega⟩, by dsimp; omega, ?_⟩
          rw [movePerm_apply_of_lt π hji]
          dsimp only
          split_ifs
          · omega
          · simp
          · omega
        · refine ⟨k, hkr, ?_⟩
          rw [movePerm_apply_of_lt π hji]
          split_ifs <;> [omega; omega; rfl]

/-- Objective value of the length-`(n + 1)` insertion pseudo-neighbor obtained by inserting a copy
of element `e` at position `j` of permutation `π` (Section 3, lines 475–476):
prefixes before `j` are unchanged, position `j` incurs cost `c({e}) + c(S_j)` and marginal gain
`u(e | S_j)`, and each subsequent element `π(r)` (`r ≥ j`) incurs cost `c({e}) + c(S_{r+1})` and
marginal gain `u(π(r) | S_r ∪ {e})`. -/
def pseudoObjective (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (e j : Fin n) : ℝ :=
  (∑ r : Fin n with r.1 < j.1,
      c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) +
    (c {e} + c (prefixSet π j.1)) * marginalGain u (prefixSet π j.1) e +
    ∑ r : Fin n with j.1 ≤ r.1,
      (c {e} + c (prefixSet π (r.1 + 1))) * marginalGain u (insert e (prefixSet π r.1)) (π r)

/-- Expanding `pseudoObjective` into its prefix sum, inserted element term, and tail sum. -/
theorem pseudoObjective_eq (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (e j : Fin n) :
    pseudoObjective u c π e j =
      (∑ r : Fin n with r.1 < j.1,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) +
        (c {e} + c (prefixSet π j.1)) * marginalGain u (prefixSet π j.1) e +
        ∑ r : Fin n with j.1 ≤ r.1,
          (c {e} + c (prefixSet π (r.1 + 1))) *
            marginalGain u (insert e (prefixSet π r.1)) (π r) := by
  unfold pseudoObjective
  rfl

/-- For `j < i`, the objective value of the move neighbor `movePerm π i j` is at most the
pseudo-objective value of inserting a copy of `π i` at position `j` (Section 3, lines 484–485). -/
theorem objective_movePerm_le_pseudoObjective {u c : Finset (Fin n) → ℝ}
    (hu : Monotone u) (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (hji : j < i) :
    objective u c (movePerm π i j) ≤ pseudoObjective u c π (π i) j := by
  have hji' : j.1 < i.1 := Fin.lt_def.mp hji
  set π' := movePerm π i j
  have hsplit : objective u c π' =
      (∑ r : Fin n with r.1 < j.1,
          c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))) +
      c (prefixSet π' (j.1 + 1)) * (u (prefixSet π' (j.1 + 1)) - u (prefixSet π' j.1)) +
      (∑ r : Fin n with j.1 < r.1 ∧ r.1 ≤ i.1,
          c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))) +
      (∑ r : Fin n with i.1 < r.1,
          c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))) := by
    rw [objective_eq_sum_sub]
    set g : Fin n → ℝ := fun r =>
      c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))
    have hpart1 : ∑ r : Fin n, g r =
        (∑ r : Fin n with r.1 < j.1, g r) + (∑ r : Fin n with j.1 ≤ r.1, g r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j.1)]
      congr 1
      exact Finset.sum_congr (by ext r; simp [not_lt]) fun _ _ => rfl
    have hpart2 : (∑ r : Fin n with j.1 ≤ r.1, g r) =
        g j + (∑ r : Fin n with j.1 < r.1, g r) := by
      have hjmem : j ∈ Finset.univ.filter (fun r : Fin n => j.1 ≤ r.1) := by simp
      rw [← Finset.add_sum_erase _ g hjmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩
        exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
      · intro hlt
        exact ⟨fun h => by subst h; omega, le_of_lt hlt⟩
    have hpart3 : (∑ r : Fin n with j.1 < r.1, g r) =
        (∑ r : Fin n with j.1 < r.1 ∧ r.1 ≤ i.1, g r) + (∑ r : Fin n with i.1 < r.1, g r) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun r : Fin n => j.1 < r.1))
        (fun r : Fin n => r.1 ≤ i.1)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact ⟨fun h => h.2, fun h => ⟨lt_trans hji' h, h⟩⟩
    linarith
  have hpiece1 : (∑ r : Fin n with r.1 < j.1,
      c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))) =
      ∑ r : Fin n with r.1 < j.1,
        c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [prefixSet_movePerm_le π hji (by omega), prefixSet_movePerm_le π hji (by omega),
      marginalGain, ← prefixSet_succ π r]
  have hpiece2 : c (prefixSet π' (j.1 + 1)) * (u (prefixSet π' (j.1 + 1)) - u (prefixSet π' j.1)) =
      (c {π i} + c (prefixSet π j.1)) * marginalGain u (prefixSet π j.1) (π i) := by
    rw [prefixSet_movePerm_between π hji (by omega) (by omega),
      Nat.add_sub_cancel, prefixSet_movePerm_le π hji le_rfl]
    have hnotMem : π i ∉ prefixSet π j.1 := by
      rw [mem_prefixSet_iff, Equiv.symm_apply_apply]
      exact not_lt.mpr (le_of_lt hji')
    rw [hc_mod.insert_of_notMem hnotMem, marginalGain]
  have hpiece3 : (∑ r : Fin n with j.1 < r.1 ∧ r.1 ≤ i.1,
      c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))) =
      ∑ r : Fin n with j.1 ≤ r.1 ∧ r.1 < i.1,
        (c {π i} + c (prefixSet π (r.1 + 1))) *
          marginalGain u (insert (π i) (prefixSet π r.1)) (π r) := by
    refine Finset.sum_nbij (fun r => ⟨r.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.1 + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; simp
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      set s : Fin n := ⟨r.1 - 1, by omega⟩
      have hs1 : s.1 + 1 = r.1 := by dsimp [s]; omega
      have h1 : prefixSet π' r.1 = insert (π i) (prefixSet π s.1) := by
        rw [prefixSet_movePerm_between π hji hr.1 hr.2]
      have h2 : prefixSet π' (r.1 + 1) = insert (π i) (prefixSet π (s.1 + 1)) := by
        by_cases hri : r.1 < i.1
        · rw [prefixSet_movePerm_between π hji (by omega) (by omega), Nat.add_sub_cancel, hs1]
        · have hreq : r.1 = i.1 := by omega
          rw [prefixSet_movePerm_gt π hji (by omega), hs1, hreq, prefixSet_succ π i]
      have h3 : insert (π s) (insert (π i) (prefixSet π s.1)) =
          insert (π i) (prefixSet π (s.1 + 1)) := by
        rw [prefixSet_succ π s, Finset.insert_comm]
      have hnotMem : π i ∉ prefixSet π (s.1 + 1) := by
        rw [mem_prefixSet_iff, Equiv.symm_apply_apply, hs1]
        exact not_lt.mpr hr.2
      rw [h2, h1, hc_mod.insert_of_notMem hnotMem, marginalGain, h3]
  have hpiece4 : (∑ r : Fin n with i.1 < r.1,
      c (prefixSet π' (r.1 + 1)) * (u (prefixSet π' (r.1 + 1)) - u (prefixSet π' r.1))) ≤
      ∑ r : Fin n with i.1 < r.1,
        (c {π i} + c (prefixSet π (r.1 + 1))) *
          marginalGain u (insert (π i) (prefixSet π r.1)) (π r) := by
    refine Finset.sum_le_sum fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [prefixSet_movePerm_gt π hji (by omega), prefixSet_movePerm_gt π hji hr]
    have hmem : π i ∈ prefixSet π r.1 := apply_mem_prefixSet_of_lt π hr
    rw [Finset.insert_eq_of_mem hmem, marginalGain, ← prefixSet_succ π r]
    have hgain : 0 ≤ u (prefixSet π (r.1 + 1)) - u (prefixSet π r.1) :=
      sub_nonneg.mpr (hu (prefixSet_mono π (Nat.le_succ _)))
    nlinarith [hc_nonneg {π i}]
  have htail : (∑ r : Fin n with j.1 ≤ r.1,
      (c {π i} + c (prefixSet π (r.1 + 1))) *
        marginalGain u (insert (π i) (prefixSet π r.1)) (π r)) =
      (∑ r : Fin n with j.1 ≤ r.1 ∧ r.1 < i.1,
        (c {π i} + c (prefixSet π (r.1 + 1))) *
          marginalGain u (insert (π i) (prefixSet π r.1)) (π r)) +
      (∑ r : Fin n with i.1 < r.1,
        (c {π i} + c (prefixSet π (r.1 + 1))) *
          marginalGain u (insert (π i) (prefixSet π r.1)) (π r)) := by
    set h : Fin n → ℝ := fun r =>
      (c {π i} + c (prefixSet π (r.1 + 1))) *
        marginalGain u (insert (π i) (prefixSet π r.1)) (π r)
    have hi_zero : h i = 0 := by simp [h]
    have himem : i ∈ Finset.univ.filter (fun r : Fin n => j.1 ≤ r.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_of_lt hji'
    change (Finset.univ.filter (fun r : Fin n => j.1 ≤ r.1)).sum h = _
    rw [← Finset.add_sum_erase _ h himem, hi_zero, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun r : Fin n => r.1 < i.1)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hjr⟩, hri⟩; exact ⟨hjr, hri⟩
      · rintro ⟨hjr, hri⟩; exact ⟨⟨fun h => by subst h; omega, hjr⟩, hri⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, not_lt]
      constructor
      · rintro ⟨⟨hne, _⟩, hir⟩
        exact lt_of_le_of_ne hir (fun h => hne (Fin.ext h.symm))
      · intro hir
        exact ⟨⟨fun h => by subst h; omega, by omega⟩, le_of_lt hir⟩
  unfold pseudoObjective
  linarith

/-- When `i ≤ j`, `objective u c π ≤ pseudoObjective u c π (π i) j` holds automatically without
any local-optimality hypothesis (for `i < j`, `π i` already belongs to `prefixSet π j`, and for
`i = j`, inserting `π j` at position `j` leaves the `j`-th term unchanged and zeros the duplicate).
-/
theorem objective_le_pseudoObjective_of_le {u c : Finset (Fin n) → ℝ}
    (hu : Monotone u) (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≤ j) :
    objective u c π ≤ pseudoObjective u c π (π i) j := by
  have hobj : objective u c π =
      (∑ r : Fin n with r.1 < j.1,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) +
      (∑ r : Fin n with j.1 ≤ r.1,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) := by
    unfold objective
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n => r.1 < j.1)]
    congr 1
    exact Finset.sum_congr (by ext r; simp [not_lt]) fun _ _ => rfl
  unfold pseudoObjective
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hjmem : i ∈ Finset.univ.filter (fun r : Fin n => i.1 ≤ r.1) := by simp
    have hL : (∑ r : Fin n with i.1 ≤ r.1,
        c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) =
        c (prefixSet π (i.1 + 1)) * marginalGain u (prefixSet π i.1) (π i) +
        ∑ r ∈ (Finset.univ.filter (fun r : Fin n => i.1 ≤ r.1)).erase i,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r) :=
      (Finset.add_sum_erase _ _ hjmem).symm
    have hR : (∑ r : Fin n with i.1 ≤ r.1,
        (c {π i} + c (prefixSet π (r.1 + 1))) *
          marginalGain u (insert (π i) (prefixSet π r.1)) (π r)) =
        (c {π i} + c (prefixSet π (i.1 + 1))) *
          marginalGain u (insert (π i) (prefixSet π i.1)) (π i) +
        ∑ r ∈ (Finset.univ.filter (fun r : Fin n => i.1 ≤ r.1)).erase i,
          (c {π i} + c (prefixSet π (r.1 + 1))) *
            marginalGain u (insert (π i) (prefixSet π r.1)) (π r) :=
      (Finset.add_sum_erase _ _ hjmem).symm
    have hhead : c (prefixSet π (i.1 + 1)) = c {π i} + c (prefixSet π i.1) := by
      rw [prefixSet_succ π i, hc_mod.insert_of_notMem (apply_notMem_prefixSet π i)]
    have hzero : marginalGain u (insert (π i) (prefixSet π i.1)) (π i) = 0 :=
      marginalGain_of_mem (Finset.mem_insert_self _ _)
    have htail_le :
        ∑ r ∈ (Finset.univ.filter (fun r : Fin n => i.1 ≤ r.1)).erase i,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r) ≤
        ∑ r ∈ (Finset.univ.filter (fun r : Fin n => i.1 ≤ r.1)).erase i,
          (c {π i} + c (prefixSet π (r.1 + 1))) *
            marginalGain u (insert (π i) (prefixSet π r.1)) (π r) := by
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hir : i.1 < r.1 := lt_of_le_of_ne hr.2 (fun h => hr.1 (Fin.ext h.symm))
      rw [Finset.insert_eq_of_mem (apply_mem_prefixSet_of_lt π hir)]
      have hgain := marginalGain_nonneg_of_monotone hu (prefixSet π r.1) (π r)
      nlinarith [hc_nonneg {π i}]
    rw [hobj, hL, hR, hhead, hzero, mul_zero, zero_add]
    linarith
  · have hlt' : i.1 < j.1 := Fin.lt_def.mp hlt
    have hhead_zero : marginalGain u (prefixSet π j.1) (π i) = 0 :=
      marginalGain_of_mem (apply_mem_prefixSet_of_lt π hlt')
    have htail_le :
        (∑ r : Fin n with j.1 ≤ r.1,
          c (prefixSet π (r.1 + 1)) * marginalGain u (prefixSet π r.1) (π r)) ≤
        ∑ r : Fin n with j.1 ≤ r.1,
          (c {π i} + c (prefixSet π (r.1 + 1))) *
            marginalGain u (insert (π i) (prefixSet π r.1)) (π r) := by
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hir : i.1 < r.1 := lt_of_lt_of_le hlt' hr
      rw [Finset.insert_eq_of_mem (apply_mem_prefixSet_of_lt π hir)]
      have hgain := marginalGain_nonneg_of_monotone hu (prefixSet π r.1) (π r)
      nlinarith [hc_nonneg {π i}]
    rw [hobj, hhead_zero, mul_zero, add_zero]
    linarith

/-- A permutation `π` is locally optimal with respect to moves if no move neighbor has strictly
smaller objective value (Section 3, `alg:local`). -/
def IsMoveLocalOpt (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, objective u c π ≤ objective u c (movePerm π i j)

/-- Characterization of `IsMoveLocalOpt`. -/
theorem isMoveLocalOpt_iff {u c : Finset (Fin n) → ℝ} {π : Equiv.Perm (Fin n)} :
    IsMoveLocalOpt u c π ↔ ∀ i j : Fin n, objective u c π ≤ objective u c (movePerm π i j) :=
  Iff.rfl

/-- A permutation `π` is locally optimal with respect to insertions if no insertion pseudo-neighbor
with `j < i` has strictly smaller pseudo-objective value (Section 3.1). -/
def IsInsertionLocalOpt (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j < i → objective u c π ≤ pseudoObjective u c π (π i) j

/-- Elimination lemma for `IsInsertionLocalOpt`. -/
theorem IsInsertionLocalOpt.le {u c : Finset (Fin n) → ℝ} {π : Equiv.Perm (Fin n)}
    (hopt : IsInsertionLocalOpt u c π) {i j : Fin n} (hji : j < i) :
    objective u c π ≤ pseudoObjective u c π (π i) j :=
  hopt i j hji

/-- Characterization of `IsInsertionLocalOpt`. -/
theorem isInsertionLocalOpt_iff {u c : Finset (Fin n) → ℝ} {π : Equiv.Perm (Fin n)} :
    IsInsertionLocalOpt u c π ↔
      ∀ i j : Fin n, j < i → objective u c π ≤ pseudoObjective u c π (π i) j :=
  Iff.rfl

/-- Every move-locally-optimal permutation is insertion-locally-optimal (Section 3, line 485). -/
theorem IsMoveLocalOpt.toInsertionLocalOpt {u c : Finset (Fin n) → ℝ}
    (hu : Monotone u) (hc_mod : IsModular c) (hc_nonneg : ∀ S, 0 ≤ c S)
    {π : Equiv.Perm (Fin n)} (hopt : IsMoveLocalOpt u c π) :
    IsInsertionLocalOpt u c π :=
  fun i j hji => (hopt i j).trans (objective_movePerm_le_pseudoObjective hu hc_mod hc_nonneg π hji)

/-- One round of Algorithm 1 (`alg:local`): scan all pairs `(i, j) : Fin n × Fin n` in list order,
updating the incumbent `π*` whenever `movePerm π i j` achieves a strictly smaller objective value.
-/
noncomputable def localSearchStep (u c : Finset (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  exact ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).foldl
    (fun best p =>
      let cand := movePerm π p.1 p.2
      if objective u c cand < objective u c best then cand else best)
    π

private theorem foldl_best_le_init (u c : Finset (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (ps : List (Fin n × Fin n)) (acc : Equiv.Perm (Fin n)) :
    objective u c (ps.foldl
      (fun best p =>
        let cand := movePerm π p.1 p.2
        if objective u c cand < objective u c best then cand else best) acc) ≤
      objective u c acc := by
  induction ps generalizing acc with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split_ifs with h
    · exact le_of_lt h
    · exact le_rfl

private theorem foldl_best_le_mem (u c : Finset (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (ps : List (Fin n × Fin n)) (acc : Equiv.Perm (Fin n))
    {p : Fin n × Fin n} (hp : p ∈ ps) :
    objective u c (ps.foldl
      (fun best p =>
        let cand := movePerm π p.1 p.2
        if objective u c cand < objective u c best then cand else best) acc) ≤
      objective u c (movePerm π p.1 p.2) := by
  induction ps generalizing acc with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine (foldl_best_le_init u c π qs _).trans ?_
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    · exact ih _ hmem

private theorem foldl_best_eq_of_forall_le (u c : Finset (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (ps : List (Fin n × Fin n)) (acc : Equiv.Perm (Fin n))
    (h : ∀ p ∈ ps, objective u c acc ≤ objective u c (movePerm π p.1 p.2)) :
    ps.foldl
      (fun best p =>
        let cand := movePerm π p.1 p.2
        if objective u c cand < objective u c best then cand else best) acc = acc := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    have hq : ¬ objective u c (movePerm π q.1 q.2) < objective u c acc :=
      not_lt.mpr (h q List.mem_cons_self)
    simp only [hq, ↓reduceIte]
    exact ih (fun p hp => h p (List.mem_cons_of_mem q hp))

/-- One round of Algorithm 1 never increases the objective value. -/
theorem objective_localSearchStep_le (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    objective u c (localSearchStep u c π) ≤ objective u c π := by
  classical
  simpa [localSearchStep] using foldl_best_le_init u c π _ π

/-- One round of Algorithm 1 finds a permutation with objective value at most that of every move
neighbor `movePerm π i j`. -/
theorem objective_localSearchStep_le_movePerm (u c : Finset (Fin n) → ℝ)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    objective u c (localSearchStep u c π) ≤ objective u c (movePerm π i j) := by
  classical
  have hmem : (i, j) ∈
      (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j) := by
    simp [List.mem_flatMap, List.mem_finRange]
  simpa [localSearchStep] using foldl_best_le_mem u c π _ π hmem

/-- Algorithm 1's stopping condition `π* = π` holds if and only if `π` is move-locally optimal. -/
theorem localSearchStep_eq_self_iff (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    localSearchStep u c π = π ↔ IsMoveLocalOpt u c π := by
  constructor
  · intro heq i j
    have h := objective_localSearchStep_le_movePerm u c π i j
    rwa [heq] at h
  · intro hopt
    classical
    simpa [localSearchStep] using foldl_best_eq_of_forall_le u c π _ π (fun p _ => hopt p.1 p.2)

/-- Algorithm 1 (`alg:local`) run for up to `T` iterations from initial permutation `π`.
Since `localSearchStep` fixes locally optimal permutations (`localSearchStep_eq_self_iff`),
returning early when `π* = π` produces the same output as iterating `localSearchStep` `T` times. -/
noncomputable def localSearch (u c : Finset (Fin n) → ℝ) :
    ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, π => π
  | T + 1, π =>
      let π' := localSearchStep u c π
      by
        classical
        exact if π' = π then π else localSearch u c T π'

@[simp]
theorem localSearch_zero (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) :
    localSearch u c 0 π = π := by
  unfold localSearch
  rfl

/-- Unfolding one step of `localSearch`:
`localSearch u c (T + 1) π = localSearch u c T (localSearchStep u c π)`. -/
theorem localSearch_succ (u c : Finset (Fin n) → ℝ) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    localSearch u c (T + 1) π = localSearch u c T (localSearchStep u c π) := by
  induction T generalizing π with
  | zero =>
    unfold localSearch
    dsimp only
    split_ifs with h
    · exact h.symm
    · rfl
  | succ m _ =>
    conv_lhs => unfold localSearch
    dsimp only
    split_ifs with h
    · rw [h]
      have hfix : ∀ k, localSearch u c k π = π := by
        intro k
        induction k with
        | zero => exact localSearch_zero u c π
        | succ k' _ =>
          unfold localSearch
          dsimp only
          simp [h]
      exact (hfix (m + 1)).symm
    · rfl

/-- `localSearch` is right-iterative:
`localSearch u c (T + 1) π = localSearchStep u c (localSearch u c T π)`. -/
theorem localSearch_succ_right (u c : Finset (Fin n) → ℝ) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    localSearch u c (T + 1) π = localSearchStep u c (localSearch u c T π) := by
  induction T generalizing π with
  | zero => simp [localSearch_succ]
  | succ m ih =>
    rw [localSearch_succ, ih, ← localSearch_succ]

/-- Once `localSearch` reaches a fixed point, further iterations leave it unchanged. -/
theorem localSearch_of_step_eq (u c : Finset (Fin n) → ℝ) {π : Equiv.Perm (Fin n)}
    (h : localSearchStep u c π = π) (T : ℕ) :
    localSearch u c T π = π := by
  induction T with
  | zero => exact localSearch_zero u c π
  | succ m ih => rw [localSearch_succ, h, ih]

/-- `localSearch` never increases the objective value across iterations. -/
theorem objective_localSearch_antitone (u c : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n))
    {s t : ℕ} (hst : s ≤ t) :
    objective u c (localSearch u c t π) ≤ objective u c (localSearch u c s π) := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [localSearch_succ_right]
    exact (objective_localSearchStep_le u c _).trans ih

/-- `localSearch` never increases the objective value relative to the initial permutation. -/
theorem objective_localSearch_le (u c : Finset (Fin n) → ℝ) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    objective u c (localSearch u c T π) ≤ objective u c π :=
  objective_localSearch_antitone u c π (Nat.zero_le T)

/-- Algorithm 1 (`alg:local`) converges before terminating within `T` iterations if at some
iteration `t < T` the inner search returns `π* = π`. -/
def LocalSearchConverges (u c : Finset (Fin n) → ℝ) (T : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ t : ℕ, t < T ∧ localSearchStep u c (localSearch u c t π) = localSearch u c t π

/-- Characterization of `LocalSearchConverges`. -/
theorem localSearchConverges_iff {u c : Finset (Fin n) → ℝ} {T : ℕ} {π : Equiv.Perm (Fin n)} :
    LocalSearchConverges u c T π ↔
      ∃ t : ℕ, t < T ∧ localSearchStep u c (localSearch u c t π) = localSearch u c t π :=
  Iff.rfl

/-- If Algorithm 1 converges before terminating within `T` iterations, its output is
move-locally optimal. -/
theorem isMoveLocalOpt_of_localSearchConverges {u c : Finset (Fin n) → ℝ} {T : ℕ}
    {π : Equiv.Perm (Fin n)} (hconv : LocalSearchConverges u c T π) :
    IsMoveLocalOpt u c (localSearch u c T π) := by
  rcases hconv with ⟨t, ht, hfix⟩
  have heq : localSearch u c T π = localSearch u c t π := by
    have hsplit : T = (T - t) + t := (Nat.sub_add_cancel (le_of_lt ht)).symm
    rw [hsplit]
    clear hsplit ht
    induction (T - t) with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, localSearch_succ_right, ih, hfix]
  rw [heq, ← localSearchStep_eq_self_iff]
  exact hfix

end LocalSearch

end Papers.arxiv_2209_03054
